import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s30039 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10470121500) (lf 57349) (lf 57349)) (node (lf 11879637157) (lf 94564443144236) (lf 11879637157) (lf 11879637157)) (node (lf 40136939708425) (lf 5682227753418909384712) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175128805) (lf 891813893100847152) (lf 16175128805) (lf 16175128805))) (node (node (lf 352267) (lf 1053952273028038728) (lf 352267) (lf 352267)) (node (lf 7449468971) (lf 8486403093894271664182) (lf 7449468971) (lf 7449468971)) (node (lf 112713566560397) (lf 765688905285664780) (lf 112713566560397) (lf 112713566560397)) (lf 16040943823)) (node (node (lf 14161240211) (lf 119858310889516) (lf 14161240211) (lf 14161240211)) (node (lf 12282388647) (lf 1116998268757917760) (lf 12282388647) (lf 12282388647)) (node (lf 14698586323) (lf 108863999754260) (lf 14698586323) (lf 14698586323)) (lf 2105583)) (node (node (lf 14966579351) (lf 15704342614) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 9150611993433217990732) (lf 14161633475) (lf 14161633475)) (node (lf 53332690034767) (lf 7453223284083444187168) (lf 53332690034767) (lf 53332690034767)) (lf 3227941))) (node (node (node (lf 1204357) (lf 15704612970) (lf 1204357) (lf 1204357)) (node (lf 828759099600830600) (lf 8043600170231632674868) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14564270279) (lf 7453160220494521352200) (lf 14564270279) (lf 14564270279)) (node (lf 1117024664420122824) (lf 909835988728627270) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 112710479093893) (lf 1117009263874179083) (lf 112710479093893) (lf 112710479093893)) (node (lf 1369155863667154990) (lf 9150539923744552026166) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 5302214727) (lf 828747003226963980) (lf 5302214727) (lf 5302214727)) (lf 9445818464107209818288)) (node (node (lf 819742003734659206) (lf 109963377180726) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3959832618) (lf 8412634141893413404744) (lf 3959832618) (lf 3959832618)) (node (lf 134154714497220) (lf 7305649325995941199894) (lf 134154714497220) (lf 134154714497220)) (lf 3219847)) (node (node (lf 864779649745649808) (lf 131956831289446) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 55531042021381) (lf 128649974775894) (lf 55531042021381) (lf 55531042021381)) (node (lf 53332622901328) (lf 7674737335355692335136) (lf 53332622901328) (lf 53332622901328)) (lf 3244337))) (node (node (node (lf 2483101701) (lf 1080958477897957420) (lf 2483101701) (lf 2483101701)) (node (lf 6862972516324592599178) (lf 9150485879449511854132) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 58829174317131) (lf 6494019600652427411464) (lf 58829174317131) (lf 58829174317131)) (node (lf 1062978719843958954) (lf 7969930297422576746566) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1302673) (lf 131950455947360) (lf 1302673) (lf 1302673)) (node (lf 1466419) (lf 9150639002936354357302) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 7305676342096147333132) (lf 1712209) (lf 1712209)) (lf 1859763)) (node (node (lf 8043492070650799079562) (lf 126456722931776) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12550856863) (lf 1035937872303800392) (lf 12550856863) (lf 12550856863)) (node (lf 53332287332425) (lf 7453376400973216923670) (lf 53332287332425) (lf 53332287332425)) (lf 3260685)) (node (node (lf 8338730055520019054755) (lf 9150539909450900865052) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840311429) (lf 1117018059967332448) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007363) (lf 7674755351953225105444) (lf 15504007363) (lf 15504007363)) (lf 3195211))) (node (node (node (lf 188423) (lf 1026922976333217803) (lf 188423) (lf 188423)) (node (lf 95119232770189) (lf 9150611980239078457396) (lf 95119232770189) (lf 95119232770189)) (node (lf 8634058124478226456714) (lf 7969876220142187741192) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 62129856929839)) (node (node (lf 10805715081) (lf 100066027552796) (lf 10805715081) (lf 10805715081)) (node (lf 29140480991253) (lf 1116994970223116346) (lf 29140480991253) (lf 29140480991253)) (node (lf 132505178579089) (lf 792718200033984532) (lf 132505178579089) (lf 132505178579089)) (lf 16712130743)) (node (node (lf 10738704524) (lf 119860458373196) (lf 10738704524) (lf 10738704524)) (node (lf 17248559281) (lf 8634103157169387765832) (lf 17248559281) (lf 17248559281)) (node (lf 50033349713947) (lf 7453232287984164061210) (lf 50033349713947) (lf 50033349713947)) (lf 3211543)) (node (node (lf 99517413499013) (lf 7822284272944942678060) (lf 99517413499013) (lf 99517413499013)) (node (lf 56630687948871) (lf 134703730999316) (lf 56630687948871) (lf 56630687948871)) (node (lf 61029808136231) (lf 7674737338654227218470) (lf 61029808136231) (lf 61029808136231)) (lf 3277151)))) (node (node (node (node (lf 548869) (lf 12483387450) (lf 548869) (lf 548869)) (node (lf 1515687) (lf 981879283209945132) (lf 1515687) (lf 1515687)) (node (lf 48933703852101) (lf 7453115184498247565320) (lf 48933703852101) (lf 48933703852101)) (node (lf 1974503) (lf 7453367408067613327408) (lf 1974503) (lf 1974503))) (node (node (lf 1400971) (lf 954875280517398604) (lf 1400971) (lf 1400971)) (node (lf 11745452199) (lf 7822338321638029361206) (lf 11745452199) (lf 11745452199)) (node (lf 130306155323533) (lf 891789696731086860) (lf 130306155323533) (lf 130306155323533)) (lf 1974385)) (node (node (lf 46732801122309) (lf 131952938975276) (lf 46732801122309) (lf 46732801122309)) (node (lf 9076626847213796245654) (lf 1053947873035288640) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14698569875) (lf 936857579513495572) (lf 14698569875) (lf 14698569875)) (lf 2023647)) (node (node (lf 53330676293663) (lf 125358956118106) (lf 53330676293663) (lf 53330676293663)) (node (lf 42336097181763) (lf 981901273039814740) (lf 42336097181763) (lf 42336097181763)) (node (lf 12913153249393756520526) (lf 7305676353091263610912) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3227943))) (node (node (node (lf 1335431) (lf 16644137080) (lf 1335431) (lf 1335431)) (node (lf 58827831894059) (lf 7379535397975390371892) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027399365) (lf 828747002958528520) (lf 14027399365) (lf 14027399365)) (node (lf 60480320978986) (lf 1071965575314260038) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 7527046280383705464964) (lf 126450683002891) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16174686383) (lf 1035927976699150390) (lf 16174686383) (lf 16174686383)) (node (lf 7449731143) (lf 7969687071156861091852) (lf 7449731143) (lf 7449731143)) (lf 811091)) (node (node (lf 50031738740763) (lf 126456051843126) (lf 50031738740763) (lf 50031738740763)) (node (lf 12550824091) (lf 9150503904843137646664) (lf 12550824091) (lf 12550824091)) (node (lf 48934106488855) (lf 7305658333195195957270) (lf 48934106488855) (lf 48934106488855)) (lf 3293443)) (node (node (lf 2617548835) (lf 136355548954736) (lf 2617548835) (lf 2617548835)) (node (lf 97926681115943860034904068) (lf 1080989262411497558) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1859683) (lf 8781559994178788212768) (lf 1859683) (lf 1859683)) (lf 3178821))) (node (node (node (lf 4630618117) (lf 98962489376779) (lf 4630618117) (lf 4630618117)) (node (lf 8633913991695749628042) (lf 954862083492184116) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 99740291179273090748661770) (lf 828759097586614280) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 15906726093)) (node (node (lf 1695883) (lf 1053967664244621323) (lf 1695883) (lf 1695883)) (node (lf 3959873587) (lf 7527172404258653405242) (lf 3959873587) (lf 3959873587)) (node (lf 62128917192783) (lf 882806691430170636) (lf 62128917192783) (lf 62128917192783)) (lf 2007269)) (node (node (lf 1286173) (lf 112163608428616) (lf 1286173) (lf 1286173)) (node (lf 1499311) (lf 981894676372734024) (lf 1499311) (lf 1499311)) (node (lf 12691792317210438565960) (lf 8781623039076013375510) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3211535)) (node (node (lf 55528894341157) (lf 7379508371979579588652) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412634141899923931268) (lf 1117024657037197408) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 828755801064947750) (lf 1876069) (lf 1876069)) (lf 3178833))) (node (node (node (lf 1237127) (lf 1026926274868150283) (lf 1237127) (lf 1237127)) (node (lf 130304007577741) (lf 7527136373262611120182) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388921925) (lf 7674755336560062316552) (lf 44535388921925) (lf 44535388921925)) (lf 13503521126143666995246)) (node (node (lf 14027071633) (lf 10469687324) (lf 14027071633) (lf 14027071633)) (node (lf 1098979476296319140) (lf 8043681241621995257920) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1080978823360118928) (lf 936833390257324052) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 2039929)) (node (node (lf 6375612447) (lf 136353133035596) (lf 6375612447) (lf 6375612447)) (node (lf 4765294659) (lf 9150620998433449492552) (lf 4765294659) (lf 4765294659)) (node (lf 50033282596890) (lf 882806692369694746) (lf 50033282596890) (lf 50033282596890)) (lf 3326231)) (node (node (lf 8412526040113556504708) (lf 8043681230626878980140) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768226848774) (lf 134702523793446) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15504007367) (lf 7453277332776530870314) (lf 15504007367) (lf 15504007367)) (lf 3244399)))) (node (node (node (node (lf 286731) (lf 1106006) (lf 286731) (lf 286731)) (node (lf 1450149) (lf 1116987273641721900) (lf 1450149) (lf 1450149)) (node (lf 396360752573235268) (lf 101164196724744) (lf 396360752573235268) (lf 396360752573235268)) (node (lf 16712081637) (lf 8781560002974881234992) (lf 16712081637) (lf 16712081637))) (node (node (lf 9887652997285959254020) (lf 1080976068271767563) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16040452263) (lf 8855355989767643299894) (lf 16040452263) (lf 16040452263)) (node (lf 1062963875027697804) (lf 999876089398591500) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 7583957040)) (node (node (lf 10256632915856606773254) (lf 109963242962996) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16711622839) (lf 9150611986836148224064) (lf 16711622839) (lf 16711622839)) (node (lf 46734814781461) (lf 999910174259494932) (lf 46734814781461) (lf 46734814781461)) (lf 2105585)) (node (node (lf 10625756967207516225564) (lf 15301640288) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 55531042021443) (lf 1026937269984690260) (lf 55531042021443) (lf 55531042021443)) (node (lf 12913148743045081579550) (lf 891813892027105312) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3162411))) (node (node (node (lf 1597579) (lf 810742494416699403) (lf 1597579) (lf 1597579)) (node (lf 90068884532267570048622602) (lf 7527172400960118521908) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13490495625) (lf 7305631303900850290696) (lf 13490495625) (lf 13490495625)) (node (lf 131407546245291) (lf 999913478834339920) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 385035) (lf 1117012562409111563) (lf 385035) (lf 385035)) (node (lf 16174686381) (lf 981884780768084022) (lf 16174686381) (lf 16174686381)) (node (lf 14966989007) (lf 7453205258689818394636) (lf 14966989007) (lf 14966989007)) (lf 2023669)) (node (node (lf 85232590957989897410068490) (lf 12483035194) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953542831) (lf 8412670170690432434248) (lf 12953542831) (lf 12953542831)) (node (lf 4353854988144777773078) (lf 7305703369191469744150) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 3211529)) (node (node (lf 11476967587) (lf 7822320292945868685340) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311491) (lf 1026940568519573594) (lf 125907840311491) (lf 125907840311491)) (node (lf 7181492323) (lf 828755800930730020) (lf 7181492323) (lf 7181492323)) (lf 3342661))) (node (node (node (lf 11074084997) (lf 900819985864507399) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 1116991671688151092) (lf 24741897609229) (lf 24741897609229)) (node (lf 129206509478091) (lf 891813890416492552) (lf 129206509478091) (lf 129206509478091)) (lf 16175177901)) (node (node (lf 1433759) (lf 1080990361923141643) (lf 1433759) (lf 1433759)) (node (lf 12148170899) (lf 900822186498523194) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192777) (lf 972878683977744396) (lf 62128917192777) (lf 62128917192777)) (lf 8121147495)) (node (node (lf 18143888187405) (lf 13422559304) (lf 18143888187405) (lf 18143888187405)) (node (lf 532528) (lf 8855419050058031251528) (lf 532528) (lf 532528)) (node (lf 136354006204616) (lf 828750302701420570) (lf 136354006204616) (lf 136354006204616)) (lf 3326223)) (node (node (lf 12148056227) (lf 7822239236948668891180) (lf 12148056227) (lf 12148056227)) (node (lf 1630279) (lf 9150666049822886068324) (lf 1630279) (lf 1630279)) (node (lf 55531914428452) (lf 882806693175001126) (lf 55531914428452) (lf 55531914428452)) (lf 3293521))) (node (node (node (lf 145136138895364) (lf 954873081494143048) (lf 145136138895364) (lf 145136138895364)) (node (lf 1062946280693907596) (lf 864791190456238134) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 43985633099844) (lf 8191291192222633558024) (lf 43985633099844) (lf 43985633099844)) (lf 13503516619794991923246)) (node (node (lf 1543675923) (lf 126454307012636) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 9150485886046581620800) (lf 1499191) (lf 1499191)) (node (lf 5839167571) (lf 891800691847462932) (lf 5839167571) (lf 5839167571)) (lf 991320)) (node (node (lf 10805829787) (lf 126458065109076) (lf 10805829787) (lf 10805829787)) (node (lf 3615931174303144902723) (lf 954875277631717452) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 120410684874907) (lf 999900282681540634) (lf 120410684874907) (lf 120410684874907)) (lf 3277083)) (node (node (lf 10846928735012479320070) (lf 8633977040986658373676) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 927851487757353094) (lf 134704134553680) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16040911015) (lf 936849888971980842) (lf 16040911015) (lf 16040911015)) (lf 3252619)))) (node (node (node (node (lf 548899) (lf 1106016) (lf 548899) (lf 548899)) (node (lf 12416589961) (lf 7379517383576880857140) (lf 12416589961) (lf 12416589961)) (node (lf 110514274869385) (lf 972852292208459784) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876169) (lf 936856486981271620) (lf 1876169) (lf 1876169))) (node (node (lf 95118293082253) (lf 1026937272601968724) (lf 95118293082253) (lf 95118293082253)) (node (lf 62126769446959) (lf 954863183003811894) (lf 62126769446959) (lf 62126769446959)) (node (lf 5436465227) (lf 7453160222693544607756) (lf 5436465227) (lf 5436465227)) (lf 132507191877809)) (node (node (lf 819742003734659206) (lf 125356405981236) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16711688377) (lf 7822338331533634011208) (lf 16711688377) (lf 16711688377)) (node (lf 48384216432660) (lf 7453178242589612261398) (lf 48384216432660) (lf 48384216432660)) (lf 17248952513)) (node (node (lf 106113677893777) (lf 16643981408) (lf 106113677893777) (lf 106113677893777)) (node (lf 55531042054213) (lf 8855473099850629562452) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332690018385) (lf 999900283084193824) (lf 53332690018385) (lf 53332690018385)) (lf 3309867))) (node (node (node (lf 7158066364012550996100) (lf 94567328907308) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129204227498147) (lf 900818887963639860) (lf 129204227498147) (lf 129204227498147)) (node (lf 14564270217) (lf 828753600028393480) (lf 14564270217) (lf 14564270217)) (node (lf 129207851638955) (lf 7969885260326791331908) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 647215) (lf 126452897726560) (lf 647215) (lf 647215)) (node (lf 12953460881) (lf 1116992771199860790) (lf 12953460881) (lf 12953460881)) (node (lf 16040714443) (lf 828753600296828940) (lf 16040714443) (lf 16040714443)) (lf 2023651)) (node (node (lf 120407060603027) (lf 116561118134336) (lf 120407060603027) (lf 120407060603027)) (node (lf 1581239) (lf 9150539933640156676168) (lf 1581239) (lf 1581239)) (node (lf 66526426882133) (lf 936849887629803542) (lf 66526426882133) (lf 66526426882133)) (lf 3326217)) (node (node (lf 12013854883) (lf 8412616103305648078876) (lf 12013854883) (lf 12013854883)) (node (lf 125908377215173) (lf 9150666044325327929434) (lf 125908377215173) (lf 125908377215173)) (node (lf 15772459235) (lf 972878685588357156) (lf 15772459235) (lf 15772459235)) (lf 3260743))) (node (node (node (lf 13221798021) (lf 981884783653765174) (lf 13221798021) (lf 13221798021)) (node (lf 24741830492172) (lf 1026919677798645812) (lf 24741830492172) (lf 24741830492172)) (node (lf 129207314800843) (lf 999900281473581064) (lf 129207314800843) (lf 129207314800843)) (lf 8855504637150434525356)) (node (node (lf 9731940489) (lf 1117021359777448042) (lf 9731940489) (lf 9731940489)) (node (lf 12550824099) (lf 8855337977568157040698) (lf 12550824099) (lf 12550824099)) (node (lf 12396716473473078771784) (lf 7674737324360576057356) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 7986798647)) (node (node (lf 87971467575436) (lf 131954818023496) (lf 87971467575436) (lf 87971467575436)) (node (lf 4362469408) (lf 1053952271081799752) (lf 4362469408) (lf 4362469408)) (node (lf 16644776136) (lf 7969714100451206758426) (lf 16644776136) (lf 16644776136)) (lf 3277077)) (node (node (lf 11611185285) (lf 9150404810258172526636) (lf 11611185285) (lf 11611185285)) (node (lf 56630151028807) (lf 1103490769484300296) (lf 56630151028807) (lf 56630151028807)) (node (lf 9003074083391570215076) (lf 972878685722574886) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3277145))) (node (node (node (lf 13490069641) (lf 109960223260744) (lf 13490069641) (lf 13490069641)) (node (lf 3288719403) (lf 900819986804178998) (lf 3288719403) (lf 3288719403)) (node (lf 114912724082885) (lf 693631310173995020) (lf 114912724082885) (lf 114912724082885)) (lf 132507192090799)) (node (node (lf 10403111059) (lf 105564659515436) (lf 10403111059) (lf 10403111059)) (node (lf 64874877435926) (lf 8486457142587358347328) (lf 64874877435926) (lf 64874877435926)) (node (lf 6107619411) (lf 101166210138132) (lf 6107619411) (lf 6107619411)) (lf 2105581)) (node (node (lf 10671579287) (lf 14630469718) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 1117004865827684428) (lf 15235326147) (lf 15235326147)) (node (lf 120410617757850) (lf 7674755346455666966554) (lf 120410617757850) (lf 120410617757850)) (lf 3244321)) (node (node (lf 12282290339) (lf 954857684774584364) (lf 12282290339) (lf 12282290339)) (node (lf 1035941177349128326) (lf 1103500669249847366) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 127008828350631) (lf 7674755355251759988778) (lf 127008828350631) (lf 127008828350631)) (lf 85771235328007))))) (node (node (node (node (node (lf 90117) (lf 11543863340) (lf 90117) (lf 90117)) (node (lf 1368229) (lf 1053936877918928940) (lf 1368229) (lf 1368229)) (node (lf 48933703852103) (lf 5903588682303826657288) (lf 48933703852103) (lf 48933703852103)) (node (lf 15504023753) (lf 909828291610361904) (lf 15504023753) (lf 15504023753))) (node (node (lf 614411) (lf 1117002666804314119) (lf 614411) (lf 614411)) (node (lf 7449468967) (lf 8633977046484216512566) (lf 7449468967) (lf 7449468967)) (node (lf 130305886871693) (lf 792710503452540940) (lf 130305886871693) (lf 130305886871693)) (lf 16040943791)) (node (node (lf 29139004465171) (lf 11543511084) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282388631) (lf 981890278326222912) (lf 12282388631) (lf 12282388631)) (node (lf 14295916739) (lf 111063023042580) (lf 14295916739) (lf 14295916739)) (lf 2105567)) (node (node (lf 1826975) (lf 16107044950) (lf 1826975) (lf 1826975)) (node (lf 15235375299) (lf 9150621000632472748108) (lf 15235375299) (lf 15235375299)) (node (lf 53332690034719) (lf 828753601639006240) (lf 53332690034719) (lf 53332690034719)) (lf 3309861))) (node (node (node (lf 1335429) (lf 16107233392) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 819754094670823476) (lf 1400875) (lf 1400875)) (node (lf 119310502125705) (lf 7674521149379438624776) (lf 119310502125705) (lf 119310502125705)) (node (lf 1925227) (lf 936857586492899398) (lf 1925227) (lf 1925227))) (node (node (lf 112711552966797) (lf 1117009265149542484) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702701) (lf 981884780365398070) (lf 11879702701) (lf 11879702701)) (node (lf 6375989323) (lf 7305604284502109274124) (lf 6375989323) (lf 6375989323)) (lf 974947)) (node (node (lf 1269787) (lf 116560447045686) (lf 1269787) (lf 1269787)) (node (lf 3959832602) (lf 8486421118188385828936) (lf 3959832602) (lf 3959832602)) (node (lf 134154915848388) (lf 7453223278585886048278) (lf 134154915848388) (lf 134154915848388)) (lf 3227907)) (node (node (lf 105563922088080) (lf 136354877866086) (lf 105563922088080) (lf 105563922088080)) (node (lf 97926090784102505085681668) (lf 131948912312406) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332622901280) (lf 7969885240535582031904) (lf 53332622901280) (lf 53332622901280)) (lf 3309873))) (node (node (node (lf 4630585349) (lf 1116987274916986924) (lf 4630585349) (lf 4630585349)) (node (lf 8633859947400709554314) (lf 918833286473154612) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 58829979623499) (lf 828755799051681800) (lf 58829979623499) (lf 58829979623499)) (node (lf 1071985919098699946) (lf 8191291226307494019142) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1433745) (lf 136348502524000) (lf 1433745) (lf 1433745)) (node (lf 3691421747) (lf 9150666024534118629430) (lf 3691421747) (lf 3691421747)) (node (lf 62127843434573) (lf 7453250294686092181516) (lf 62127843434573) (lf 62127843434573)) (lf 1728691)) (node (node (lf 8043618172539944263818) (lf 128655746220096) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1532087) (lf 1053952271081717832) (lf 1532087) (lf 1532087)) (node (lf 66526963769429) (lf 7674737329858134196246) (lf 66526963769429) (lf 66526963769429)) (lf 3293453)) (node (node (lf 1351717) (lf 85768350122012) (lf 1351717) (lf 1351717)) (node (lf 125908377182341) (lf 1117019159478976608) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772442819) (lf 7969903257133114802212) (lf 15772442819) (lf 15772442819)) (lf 3244363))) (node (node (node (lf 319495) (lf 900825483422728199) (lf 319495) (lf 319495)) (node (lf 130303739125925) (lf 9150639001836842729524) (lf 130303739125925) (lf 130303739125925)) (node (lf 8634058123378647646346) (lf 7674737322161552801800) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 62129856897071)) (node (node (lf 11879456905) (lf 102265050841116) (lf 11879456905) (lf 11879456905)) (node (lf 3557179428) (lf 7527172407557188288576) (lf 3557179428) (lf 3557179428)) (node (lf 1080978823360118984) (lf 101165404733460) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 2023655)) (node (node (lf 1302559) (lf 13690994764) (lf 1302559) (lf 1302559)) (node (lf 17248559265) (lf 8855464086054305038408) (lf 17248559265) (lf 17248559265)) (node (lf 51683154083914) (lf 7453250302382673575962) (lf 51683154083914) (lf 51683154083914)) (lf 3227927)) (node (node (lf 125906229502117) (lf 7527172396562072010796) (lf 125906229502117) (lf 125906229502117)) (node (lf 98530627489893313900199942) (lf 1103490770423824406) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 65427854647335) (lf 7969930279830390702118) (lf 65427854647335) (lf 65427854647335)) (lf 3318163)))) (node (node (node (node (lf 155655) (lf 13422878792) (lf 155655) (lf 155655)) (node (lf 1368201) (lf 9150566939844758159404) (lf 1368201) (lf 1368201)) (node (lf 44535120437257) (lf 693629111150739464) (lf 44535120437257) (lf 44535120437257)) (node (lf 16711999689) (lf 7453376415266868084784) (lf 16711999689) (lf 16711999689))) (node (node (lf 1663115) (lf 1026932871938015243) (lf 1663115) (lf 1663115)) (node (lf 1433771) (lf 918834385313693750) (lf 1433771) (lf 1433771)) (node (lf 130305886822541) (lf 909804095509004300) (lf 130305886822541) (lf 130305886822541)) (lf 62129856716849)) (node (node (lf 10182836931262867980292) (lf 136350985551916) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106115288719541) (lf 1116998268757999680) (lf 106115288719541) (lf 106115288719541)) (node (lf 981901281160872082) (lf 972886377069330452) (lf 981901281160872082) (lf 981901281160872082)) (lf 1958111)) (node (node (lf 53330676293661) (lf 126458467762266) (lf 53330676293661) (lf 53330676293661)) (node (lf 46734143692867) (lf 116554675699796) (lf 46734143692867) (lf 46734143692867)) (node (lf 105784551419033653416149022) (lf 7453250305681208459296) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3260711))) (node (node (node (lf 1597575) (lf 954848892238331932) (lf 1597575) (lf 1597575)) (node (lf 58827831861283) (lf 7379562419573154644020) (lf 58827831861283) (lf 58827831861283)) (node (lf 114912455598217) (lf 7305604282303086018568) (lf 114912455598217) (lf 114912455598217)) (node (lf 60480320782378) (lf 936859785516154954) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 7527046286980976582794) (lf 131950455947350) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 132504104607919) (lf 1053942375477067830) (lf 132504104607919) (lf 132504104607919)) (node (lf 7449862223) (lf 6272613637970259607564) (lf 7449862223) (lf 7449862223)) (lf 811059)) (node (node (lf 50031738707987) (lf 136351656640566) (lf 50031738707987) (lf 50031738707987)) (node (lf 12550758555) (lf 954873077937373256) (lf 12550758555) (lf 12550758555)) (node (lf 52232641470535) (lf 7453232285785140805654) (lf 52232641470535) (lf 52232641470535)) (lf 3318163)) (node (node (lf 2885984291) (lf 9150359765465805717532) (lf 2885984291) (lf 2885984291)) (node (lf 112713432342723) (lf 1117018059967332438) (lf 112713432342723) (lf 112713432342723)) (node (lf 6913040483) (lf 7969930276531855818784) (lf 6913040483) (lf 6913040483)) (lf 3195205))) (node (node (node (lf 2483200005) (lf 1026919677798285323) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 9150539922645040398388) (lf 1417261) (lf 1417261)) (node (lf 99740291233317385855918090) (lf 7305703361494888349704) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 15906726061)) (node (node (lf 1302663) (lf 1080989262411497483) (lf 1302663) (lf 1302663)) (node (lf 12282405043) (lf 7822320309438543102010) (lf 12282405043) (lf 12282405043)) (node (lf 53331750395977) (lf 891813890684928012) (lf 53331750395977) (lf 53331750395977)) (lf 2007253)) (node (node (lf 18143888236565) (lf 116561655005256) (lf 18143888236565) (lf 18143888236565)) (node (lf 1499295) (lf 8412697192288196706376) (lf 1499295) (lf 1499295)) (node (lf 12691900407449987498056) (lf 6051252716781923729434) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3244303)) (node (node (lf 10773132750418740527108) (lf 810742497369554988) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8412670170696942895236) (lf 8855473108646722584676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 55531981545509) (lf 7453250308979743342630) (lf 55531981545509) (lf 55531981545509)) (lf 3211601))) (node (node (node (lf 1368199) (lf 918844284206678088) (lf 1368199) (lf 1368199)) (node (lf 130303739076749) (lf 7822284278442500816950) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388921869) (lf 8191264170624869285896) (lf 44535388921869) (lf 44535388921869)) (lf 110620845065368920025317422)) (node (node (lf 14027202705) (lf 119857237147676) (lf 14027202705) (lf 14027202705)) (node (lf 134152768102578) (lf 900825485033406528) (lf 134152768102578) (lf 134152768102578)) (node (lf 1080978823360086160) (lf 972862187813158932) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 8121139288)) (node (node (lf 2080595991) (lf 14227783764) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 8855491107652069310536) (lf 5033730115) (lf 5033730115)) (node (lf 122610245066955) (lf 891813891624452122) (lf 122610245066955) (lf 122610245066955)) (lf 3162395)) (node (node (lf 1368103) (lf 900814489917128748) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 1103492971191943216) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504007335) (lf 882806693443436586) (lf 15504007335) (lf 15504007335)) (lf 3285391)))) (node (node (node (node (lf 548875) (lf 1138774) (lf 548875) (lf 548875)) (node (lf 12416491657) (lf 8486529189186280128556) (lf 12416491657) (lf 12416491657)) (node (lf 114912455614661) (lf 891787497707831304) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175112393) (lf 7969930285327948841008) (lf 16175112393) (lf 16175112393))) (node (node (lf 9887797112474035109892) (lf 1117004867103031372) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1958063) (lf 9150503894947532996662) (lf 1958063) (lf 1958063)) (node (lf 1062962225558880396) (lf 1071933684510261260) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16175194349)) (node (node (lf 10256777031044682629126) (lf 112162266251316) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953526453) (lf 9150620994035402981440) (lf 12953526453) (lf 12953526453)) (node (lf 48933972254741) (lf 1071967769371164692) (lf 48933972254741) (lf 48933972254741)) (lf 2105537)) (node (node (lf 1297089473536073758) (lf 15435874400) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 46734412161093) (lf 1035944469373648980) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070927) (lf 909828290536620064) (lf 14967070927) (lf 14967070927)) (lf 3195179))) (node (node (node (lf 1335443) (lf 918828887084204043) (lf 1335443) (lf 1335443)) (node (lf 90068884532267569981440010) (lf 7822320306140008218676) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14564335817) (lf 7453205256490795139080) (lf 14564335817) (lf 14564335817)) (node (lf 131407411962059) (lf 999917876880851032) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 385031) (lf 1117012563684425818) (lf 385031) (lf 385031)) (node (lf 106114751766673) (lf 9150566945342316298294) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040730831) (lf 7674566187574735667212) (lf 16040730831) (lf 16040730831)) (lf 2007267)) (node (node (lf 102815008792731) (lf 131953878499386) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953542815) (lf 8486457146985404858440) (lf 12953542815) (lf 12953542815)) (node (lf 1777753) (lf 7453277321781414592534) (lf 1777753) (lf 1777753)) (lf 3227913)) (node (node (lf 12013838499) (lf 900805693153017884) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182403) (lf 1117012562409160794) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913024067) (lf 7453277329477995986980) (lf 6913024067) (lf 6913024067)) (lf 3162439))) (node (node (node (lf 13221568645) (lf 900819985864507403) (lf 13221568645) (lf 13221568645)) (node (lf 26941055082509) (lf 981883681256456244) (lf 26941055082509) (lf 26941055082509)) (node (lf 129206375243971) (lf 909828288926007304) (lf 129206375243971) (lf 129206375243971)) (lf 15906676941)) (node (node (lf 1695903) (lf 1117019159478976523) (lf 1695903) (lf 1695903)) (node (lf 12550856883) (lf 8412616119798322495546) (lf 12550856883) (lf 12550856883)) (node (lf 12396644407632502292552) (lf 7453367388276404027404) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 8121147479)) (node (node (lf 17594132414484) (lf 125357748158536) (lf 17594132414484) (lf 17594132414484)) (node (lf 532512) (lf 9150566955237920948296) (lf 532512) (lf 532512)) (node (lf 14564360392) (lf 7305631313796454940698) (lf 14564360392) (lf 14564360392)) (lf 3178773)) (node (node (lf 125905692565667) (lf 819749695953223724) (lf 125905692565667) (lf 125905692565667)) (node (lf 47833655337027) (lf 9150666050922397696102) (lf 47833655337027) (lf 47833655337027)) (node (lf 6778552356) (lf 891813892429758502) (lf 6778552356) (lf 6778552356)) (lf 3342673))) (node (node (node (lf 1188989884648439812) (lf 109960223178824) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1062944631225090188) (lf 8633941017687197483062) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 43985633099788) (lf 8191327221019652587528) (lf 43985633099788) (lf 43985633099788)) (lf 132507192090855)) (node (node (lf 1812111379) (lf 131951865233436) (lf 1812111379) (lf 1812111379)) (node (lf 30239992635415) (lf 7822338327135587500096) (lf 30239992635415) (lf 30239992635415)) (node (lf 6107603027) (lf 936836688792256532) (lf 6107603027) (lf 6107603027)) (lf 16712130777)) (node (node (lf 10805829783) (lf 128657088397396) (lf 10805829783) (lf 10805829783)) (node (lf 13356277955) (lf 9150539935839179931724) (lf 13356277955) (lf 13356277955)) (node (lf 122060489244874) (lf 7305793443383040573466) (lf 122060489244874) (lf 122060489244874)) (lf 3326235)) (node (node (lf 10847144907794593103878) (lf 8855337969871575646252) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8486430125394151096454) (lf 134704671424600) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781959) (lf 972878685991010346) (lf 16577781959) (lf 16577781959)) (lf 3187075)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1138784) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1515697) (lf 7527091336166825705524) (lf 1515697) (lf 1515697)) (node (lf 119311039013063) (lf 1071931485487005704) (lf 119311039013063) (lf 119311039013063)) (node (lf 2040049) (lf 972885284000301124) (lf 2040049) (lf 2040049))) (node (node (lf 112710479126669) (lf 1035944469373550603) (lf 112710479126669) (lf 112710479126669)) (node (lf 62126769446957) (lf 8412670160794827784246) (lf 62126769446957) (lf 62126769446957)) (node (lf 5436465223) (lf 7969669056758351577100) (lf 5436465223) (lf 5436465223)) (lf 16175177937)) (node (node (lf 86871553228934) (lf 131953475846196) (lf 86871553228934) (lf 86871553228934)) (node (lf 1116998273120780468) (lf 918844280918343752) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 119311307530437) (lf 828750302432985110) (lf 119311307530437) (lf 119311307530437)) (lf 3162371)) (node (node (lf 864779649745649808) (lf 126459138850916) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 55531042086981) (lf 9150639019429028773972) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690018337) (lf 7305793446681575456800) (lf 53332690018337) (lf 53332690018337)) (lf 3326251))) (node (node (node (lf 1089541) (lf 1026915279751708683) (lf 1089541) (lf 1089541)) (node (lf 129205167038635) (lf 8412616116499787612212) (lf 129205167038635) (lf 129205167038635)) (node (lf 7969930299079227113608) (lf 7305658325498614562824) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1071986469458690250) (lf 8191246189211708604484) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 9961593105864873558022) (lf 126450683084811) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 16174817457) (lf 8486529194683838267446) (lf 16174817457) (lf 16174817457)) (node (lf 14966972615) (lf 7305658327697637818380) (lf 14966972615) (lf 14966972615)) (lf 2023635)) (node (node (lf 120409073885339) (lf 12885606464) (lf 120409073885339) (lf 120409073885339)) (node (lf 1581231) (lf 981894675970048072) (lf 1581231) (lf 1581231)) (node (lf 53332287348809) (lf 972878684648833046) (lf 53332287348809) (lf 53332287348809)) (lf 3178765)) (node (node (lf 15235080355) (lf 9150485866255372320796) (lf 15235080355) (lf 15235080355)) (node (lf 117111478853765) (lf 1035953265466703968) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369789635) (lf 7453367401470543560740) (lf 15369789635) (lf 15369789635)) (lf 3293511))) (node (node (node (lf 882795696314450053) (lf 100064618610742) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 26391299260428) (lf 1053941275965521972) (lf 26391299260428) (lf 26391299260428)) (node (lf 129207314768067) (lf 1071957875511640072) (lf 129207314768067) (lf 129207314768067)) (lf 1957999)) (node (node (lf 10805715085) (lf 1117024658043895920) (lf 10805715085) (lf 10805715085)) (node (lf 12550824083) (lf 9150485882748046737466) (lf 12550824083) (lf 12550824083)) (node (lf 114912858317001) (lf 909809593067159572) (lf 114912858317001) (lf 114912858317001)) (lf 7986667575)) (node (node (lf 10738704538) (lf 136352864600136) (lf 10738704538) (lf 10738704538)) (node (lf 12953526449) (lf 1080973869248675912) (lf 12953526449) (lf 12953526449)) (node (lf 136354006204616) (lf 7453223280784909303834) (lf 136354006204616) (lf 136354006204616)) (lf 3293461)) (node (node (lf 15369347237) (lf 7379535393577343860780) (lf 15369347237) (lf 15369347237)) (node (lf 56630687899719) (lf 1103500665089097736) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892455) (lf 999900283486847014) (lf 1892455) (lf 1892455)) (lf 3342681))) (node (node (node (lf 900799099506311300) (lf 109957605818379) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288719399) (lf 8043681236124437119030) (lf 3288719399) (lf 3288719399)) (node (lf 130306155323595) (lf 720652908340871180) (lf 130306155323595) (lf 130306155323595)) (lf 16175194343)) (node (node (lf 12013723795) (lf 109962706092076) (lf 12013723795) (lf 12013723795)) (node (lf 12416639143) (lf 8855392024062220468288) (lf 12416639143) (lf 12416639143)) (node (lf 5839151171) (lf 909818389160312852) (lf 5839151171) (lf 5839151171)) (lf 2007277)) (node (node (lf 1302683) (lf 786518) (lf 1302683) (lf 1302683)) (node (lf 13624729795) (lf 9150566957436944203852) (lf 13624729795) (lf 13624729795)) (node (lf 999919527894007962) (lf 8191264180520473935898) (lf 999919527894007962) (lf 999919527894007962)) (lf 3277089)) (node (node (lf 12282355879) (lf 954857685445673004) (lf 12282355879) (lf 12282355879)) (node (lf 1646665) (lf 1103496271471706186) (lf 1646665) (lf 1646665)) (node (lf 135805726941383) (lf 8191264189316566958122) (lf 135805726941383) (lf 135805726941383)) (lf 109960223064075))))) (node (node (node (node (node (lf 155653) (lf 12080734260) (lf 155653) (lf 155653)) (node (lf 1450151) (lf 1080958476085805100) (lf 1450151) (lf 1450151)) (node (lf 44535120453641) (lf 828739306377019400) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892581) (lf 936849889374634032) (lf 1892581) (lf 1892581))) (node (node (lf 1155211) (lf 1117002666804314123) (lf 1155211) (lf 1155211)) (node (lf 11879702699) (lf 8855337975369133785142) (lf 11879702699) (lf 11879702699)) (node (lf 130306155323589) (lf 101164465160204) (lf 130306155323589) (lf 130306155323589)) (lf 16040911055)) (node (node (lf 46732801122323) (lf 125355869110316) (lf 46732801122323) (lf 46732801122323)) (node (lf 12282290327) (lf 9150566950839874437184) (lf 12282290327) (lf 12282290327)) (node (lf 14295916691) (lf 114361557975060) (lf 14295916691) (lf 14295916691)) (lf 16577847519)) (node (node (lf 1318945) (lf 16643981398) (lf 1318945) (lf 1318945)) (node (lf 8338874188302428700867) (lf 9150639015030982262860) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690001999) (lf 7305658338692754096160) (lf 53332690001999) (lf 53332690001999)) (lf 3162407))) (node (node (node (lf 1597573) (lf 16644104312) (lf 1597573) (lf 1597573)) (node (lf 25841543503907) (lf 8633895980591412068404) (lf 25841543503907) (lf 25841543503907)) (node (lf 13490512009) (lf 7969669054559328321544) (lf 13490512009) (lf 13490512009)) (node (lf 61030076604459) (lf 972886383511928902) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 6346382602072256233604) (lf 119856096297046) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 106114751783085) (lf 100062001283126) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449731147) (lf 7453178237092054122508) (lf 7449731147) (lf 7449731147)) (lf 974931)) (node (node (lf 50031738724379) (lf 12214517814) (lf 50031738724379) (lf 50031738724379)) (node (lf 32438948806682) (lf 8633995070778330677320) (lf 32438948806682) (lf 32438948806682)) (node (lf 52232775721031) (lf 7969732112650693017622) (lf 52232775721031) (lf 52232775721031)) (lf 3252619)) (node (node (lf 105563922071696) (lf 131957099724906) (lf 105563922071696) (lf 105563922071696)) (node (lf 97926681079912863791333380) (lf 136347495694422) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332622835744) (lf 7674755349754201849888) (lf 53332622835744) (lf 53332622835744)) (lf 3326257))) (node (node (node (lf 1409392645) (lf 819754097556504628) (lf 1409392645) (lf 1409392645)) (node (lf 8633913991695816810634) (lf 9150503893848021368884) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 58829174300739) (lf 7305676339897124077576) (lf 58829174300739) (lf 58829174300739)) (node (lf 16175177963) (lf 8191327255104513048646) (lf 16175177963) (lf 16175177963))) (node (node (lf 1695889) (lf 136348770959456) (lf 1695889) (lf 1695889)) (node (lf 3959857203) (lf 7379562422871689527354) (lf 3959857203) (lf 3959857203)) (node (lf 53331750412361) (lf 7674611223571009454092) (lf 53331750412361) (lf 53331750412361)) (lf 1108019663920054450)) (node (node (lf 8043618171440365453450) (lf 131954281152576) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1532079) (lf 1080973869248593992) (lf 1532079) (lf 1532079)) (node (lf 66526426865737) (lf 7969885235038023893014) (lf 66526426865737) (lf 66526426865737)) (lf 3326221)) (node (node (lf 29140078338083) (lf 1116978477548617756) (lf 29140078338083) (lf 29140078338083)) (node (lf 8412670172896167502018) (lf 1080992560946430048) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15772442787) (lf 8191264186018032074788) (lf 15772442787) (lf 15772442787)) (lf 3293515))) (node (node (node (lf 581639) (lf 918839882200645643) (lf 581639) (lf 581639)) (node (lf 130303739125901) (lf 9150666023434607001652) (lf 130303739125901) (lf 130303739125901)) (node (lf 8634058124478159274122) (lf 7969885227341442498568) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 61030076833839)) (node (node (lf 14026940553) (lf 109961632350236) (lf 14026940553) (lf 14026940553)) (node (lf 3557179412) (lf 7822320312737077985344) (lf 3557179412) (lf 3557179412)) (node (lf 941365585509941392) (lf 891797393312530452) (lf 941365585509941392) (lf 941365585509941392)) (lf 2023607)) (node (node (lf 2214846491) (lf 125358016593996) (lf 2214846491) (lf 2214846491)) (node (lf 1153027619828400288) (lf 9150611991234194735176) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 51683154083866) (lf 7305703371390492999706) (lf 51683154083866) (lf 51683154083866)) (lf 3277079)) (node (node (lf 125905692565637) (lf 7822320301741961707564) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217785703672605851654) (lf 1103492969447112726) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 531485236082262086) (lf 828759099868315690) (lf 531485236082262086) (lf 531485236082262086)) (lf 3342687)))) (node (node (node (node (lf 548871) (lf 13691314252) (lf 548871) (lf 548871)) (node (lf 12416589989) (lf 1026915279752134700) (lf 12416589989) (lf 12416589989)) (node (lf 48933166948361) (lf 720650709317615624) (lf 48933166948361) (lf 48933166948361)) (node (lf 2040039) (lf 7674755358550294872112) (lf 2040039) (lf 2040039))) (node (node (lf 1155085) (lf 1035940071326973963) (lf 1155085) (lf 1155085)) (node (lf 16040452267) (lf 918834385984782390) (lf 16040452267) (lf 16040452267)) (node (lf 1062963875027697860) (lf 936825693675880460) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 7584202832)) (node (node (lf 10182981046450943836164) (lf 100067638165556) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12416639157) (lf 8634103152771341254720) (lf 12416639157) (lf 12416639157)) (node (lf 1744981) (lf 936859778536783892) (lf 1744981) (lf 1744981)) (lf 140753999085790)) (node (node (lf 1297071879269629980) (lf 131956025983066) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 46734412128323) (lf 1053958868151484500) (lf 46734412128323) (lf 46734412128323)) (node (lf 12913153249393756454942) (lf 7305703374689027883040) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3309863))) (node (node (node (lf 1204363) (lf 1026906486007955484) (lf 1204363) (lf 1204363)) (node (lf 90067113590792198824411146) (lf 7822284277342989189172) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14564270277) (lf 7453178234893030866952) (lf 14564270277) (lf 14564270277)) (node (lf 58830449360938) (lf 972888582535184458) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 7527046286980775231620) (lf 136348502523990) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12953460909) (lf 1080963973643943990) (lf 12953460909) (lf 12953460909)) (node (lf 14027448523) (lf 828750301761896460) (lf 14027448523) (lf 14027448523)) (lf 679987)) (node (node (lf 85231410240267290920763402) (lf 109963645616186) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 102816351084699) (lf 8043735289215570313288) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232641372183) (lf 7969741119849947774998) (lf 52232641372183) (lf 52232641372183)) (lf 3350935)) (node (node (lf 3422855203) (lf 7379508363183486566428) (lf 3422855203) (lf 3422855203)) (node (lf 117111478853827) (lf 1117021358502264918) (lf 117111478853827) (lf 117111478853827)) (node (lf 7181475939) (lf 828753601907441700) (lf 7181475939) (lf 7181475939)) (lf 3227973))) (node (node (node (lf 4630683653) (lf 1053941275965161483) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131685) (lf 98962489655348) (lf 26941055131685) (lf 26941055131685)) (node (lf 99740291233317385788735498) (lf 7453277314084833198088) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16175177957)) (node (node (lf 1433735) (lf 1117018061242564708) (lf 1433735) (lf 1433735)) (node (lf 12550840499) (lf 900822185827434554) (lf 12550840499) (lf 12550840499)) (node (lf 62127843418185) (lf 909828289194442764) (lf 62127843418185) (lf 62127843418185)) (lf 2007221)) (node (node (lf 18143888236557) (lf 13422477384) (lf 18143888236557) (lf 18143888236557)) (node (lf 864793395251757214) (lf 8486484168583169130568) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 12691900407449987481672) (lf 6272613645666841002010) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3260687)) (node (node (lf 10773348923200854310916) (lf 7379517379178834346028) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670172895966150788) (lf 9150621013826612281444) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778798148) (lf 828759099599880230) (lf 6778798148) (lf 6778798148)) (lf 3244369))) (node (node (node (lf 1630343) (lf 954873077803057159) (lf 1630343) (lf 1630343)) (node (lf 792728653582860428) (lf 864791189785149494) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 42336231399437) (lf 8781559980984648679432) (lf 42336231399437) (lf 42336231399437)) (lf 13503521126143666798638)) (node (node (lf 7674638256168252833928) (lf 10469769244) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 134152566751396) (lf 8412616123096857378880) (lf 134152566751396) (lf 134152566751396)) (node (lf 1080978823225868432) (lf 765699900402040852) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 991350)) (node (node (lf 6375596059) (lf 14227865684) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 9150639012831959007304) (lf 5033746499) (lf 5033746499)) (node (lf 122610245066907) (lf 909828290133966874) (lf 122610245066907) (lf 122610245066907)) (lf 3195163)) (node (node (lf 30239724199971) (lf 8412616112101741101100) (lf 30239724199971) (lf 30239724199971)) (node (lf 113812943986883) (lf 134703329247300) (lf 113812943986883) (lf 113812943986883)) (node (lf 16577847527) (lf 891813892698193962) (lf 16577847527) (lf 16577847527)) (lf 3309935)))) (node (node (node (node (lf 286739) (lf 14630838362) (lf 286739) (lf 286739)) (node (lf 1515685) (lf 9150611975841031946284) (lf 1515685) (lf 1515685)) (node (lf 119310502125765) (lf 909801896485748744) (lf 119310502125765) (lf 119310502125765)) (node (lf 1974501) (lf 891820490707484740) (lf 1974501) (lf 1974501))) (node (node (lf 9887797121270128132100) (lf 116557561380948) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1450033) (lf 954863182332723254) (lf 1450033) (lf 1450033)) (node (lf 1062963875027648652) (lf 828744804203675660) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 17248952559)) (node (node (lf 10256777044238822162438) (lf 12080300084) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 136902151184565) (lf 9150639008433912496192) (lf 136902151184565) (lf 136902151184565)) (node (lf 48384216547396) (lf 972891874627551252) (lf 48384216547396) (lf 48384216547396)) (lf 17249018097)) (node (node (lf 1297089473536073756) (lf 15704342624) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 55530505183301) (lf 1117009263874277460) (lf 55530505183301) (lf 55530505183301)) (node (lf 14967070879) (lf 936849888300892192) (lf 14967070879) (lf 14967070879)) (lf 3244331))) (node (node (node (lf 1597587) (lf 918828891312324652) (lf 1597587) (lf 1597587)) (node (lf 102816082665643) (lf 900818887292551220) (lf 102816082665643) (lf 102816082665643)) (node (lf 119311039013001) (lf 7969714090555602108424) (lf 119311039013001) (lf 119311039013001)) (node (lf 131407411962027) (lf 1071975470918910040) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 385055) (lf 125351037239303) (lf 385055) (lf 385055)) (node (lf 132504104607917) (lf 1026920777310273590) (lf 132504104607917) (lf 132504104607917)) (node (lf 13893198023) (lf 7969714092754625363980) (lf 13893198023) (lf 13893198023)) (lf 2007251)) (node (node (lf 120407194837147) (lf 136351925076026) (lf 120407194837147) (lf 120407194837147)) (node (lf 1581243) (lf 8634031099575349706824) (lf 1581243) (lf 1581243)) (node (lf 53332287348821) (lf 7969786155846221561878) (lf 53332287348821) (lf 53332287348821)) (lf 3260681)) (node (node (lf 15235063971) (lf 8043681221830785957916) (lf 15235063971) (lf 15235063971)) (node (lf 117111747322053) (lf 9150612001129799385178) (lf 117111747322053) (lf 117111747322053)) (node (lf 7181459523) (lf 909828290805055524) (lf 7181459523) (lf 7181459523)) (lf 3211591))) (node (node (node (lf 11074117765) (lf 954863185889493046) (lf 11074117765) (lf 11074117765)) (node (lf 26391299309604) (lf 8634058110177997701172) (lf 26391299309604) (lf 26391299309604)) (node (lf 129207314784459) (lf 936849886690279432) (lf 129207314784459) (lf 129207314784459)) (lf 15906676909)) (node (node (lf 1695919) (lf 1117019160754192486) (lf 1695919) (lf 1695919)) (node (lf 12282388643) (lf 8486403096093294919738) (lf 12282388643) (lf 12282388643)) (node (lf 12396716465226540220488) (lf 7674728317161321299980) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 8121147447)) (node (node (lf 17594132365324) (lf 126457259802696) (lf 17594132365324) (lf 17594132365324)) (node (lf 4362469408) (lf 1026930672914923592) (lf 4362469408) (lf 4362469408)) (node (lf 16644776148) (lf 7453205266386399789082) (lf 16644776148) (lf 16644776148)) (lf 3195157)) (node (node (lf 125906229436579) (lf 819749696624312364) (lf 125906229436579) (lf 125906229436579)) (node (lf 56629748359235) (lf 9150666053121420951658) (lf 56629748359235) (lf 56629748359235)) (node (lf 15906676933) (lf 909828290939273254) (lf 15906676933) (lf 15906676933)) (lf 3178841))) (node (node (node (lf 1188989884648439812) (lf 981894678989979720) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1062946280693858444) (lf 7527172402059630149686) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 42336164282380) (lf 8781623031379431981064) (lf 42336164282380) (lf 42336164282380)) (lf 16175194347)) (node (node (lf 3422724115) (lf 136349911810076) (lf 3422724115) (lf 3422724115)) (node (lf 65424633159703) (lf 9150503900445091135552) (lf 65424633159703) (lf 65424633159703)) (node (lf 5704933443) (lf 972865486348091412) (lf 5704933443) (lf 5704933443)) (lf 16711884985)) (node (node (lf 1319071) (lf 131955623329876) (lf 1319071) (lf 1319071)) (node (lf 13624713411) (lf 112156629188684) (lf 13624713411) (lf 13624713411)) (node (lf 122060489244826) (lf 7453376403172240179226) (lf 122060489244826) (lf 122060489244826)) (lf 3178785)) (node (node (lf 10847144912192639614982) (lf 9150485875051465343020) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1035937878814244998) (lf 1103490773510832196) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15503777959) (lf 7453376411968333201450) (lf 15503777959) (lf 15503777959)) (lf 3219847)))) (node (node (node (node (lf 1106053) (lf 15301959780) (lf 1106053) (lf 1106053)) (node (lf 1450121) (lf 7822239241346715402292) (lf 1450121) (lf 1450121)) (node (lf 14027399367) (lf 828744803935240200) (lf 14027399367) (lf 14027399367)) (node (lf 1974473) (lf 999906881764573252) (lf 1974473) (lf 1974473))) (node (node (lf 112711552868493) (lf 1053958870366240852) (lf 112711552868493) (lf 112711552868493)) (node (lf 1369129474381430828) (lf 8486457137089800208438) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 6376005711) (lf 6051225687487578062860) (lf 6376005711) (lf 6376005711)) (lf 17248952529)) (node (node (lf 100065692762246) (lf 136351522422836) (lf 100065692762246) (lf 100065692762246)) (node (lf 1531963) (lf 8043699260418551283784) (lf 1531963) (lf 1531963)) (node (lf 1098997070630109380) (lf 7305631311597431685142) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3187075)) (node (node (lf 88521290514576) (lf 131956697071716) (lf 88521290514576) (lf 88521290514576)) (node (lf 46734412128261) (lf 9150666041026793046100) (lf 46734412128261) (lf 46734412128261)) (node (lf 53332689952801) (lf 7674728328156437577760) (lf 53332689952801) (lf 53332689952801)) (lf 3178801))) (node (node (node (lf 872488965) (lf 1053936877918584843) (lf 872488965) (lf 872488965)) (node (lf 129205167055019) (lf 8486403092794760036404) (lf 129205167055019) (lf 129205167055019)) (node (lf 1663051) (lf 7453232278088559411208) (lf 1663051) (lf 1663051)) (node (lf 1071986469458690218) (lf 7969930296323065118788) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1187979) (lf 128651921014880) (lf 1187979) (lf 1187979)) (node (lf 132504104607889) (lf 9150611981338590085174) (lf 132504104607889) (lf 132504104607889)) (node (lf 16040714439) (lf 7453232280287582666764) (lf 16040714439) (lf 16040714439)) (lf 2023603)) (node (node (lf 120409073868947) (lf 12885688384) (lf 120409073868947) (lf 120409073868947)) (node (lf 1581215) (lf 109957605933128) (lf 1581215) (lf 1581215)) (node (lf 66526963769431) (lf 7305793441184017317910) (lf 66526963769431) (lf 66526963769431)) (lf 3195149)) (node (node (lf 12013887651) (lf 954848888681562140) (lf 12013887651) (lf 12013887651)) (node (lf 125908377247941) (lf 1053967664244621408) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789603) (lf 7453376408669798318116) (lf 15369789603) (lf 15369789603)) (lf 3342663))) (node (node (node (lf 1105927) (lf 100064887046198) (lf 1105927) (lf 1105927)) (node (lf 97318390292645) (lf 1080962874132398132) (lf 97318390292645) (lf 97318390292645)) (node (lf 8043708269824413548682) (lf 7305793433487435923464) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 62129856929895)) (node (node (lf 11879456909) (lf 1117024658312331376) (lf 11879456909) (lf 11879456909)) (node (lf 6863008549520194945170) (lf 9150503897146556252218) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 132505178595533) (lf 738675003700232212) (lf 132505178595533) (lf 132505178595533)) (lf 2040055)) (node (node (lf 87971467575436) (lf 116561923440716) (lf 87971467575436) (lf 87971467575436)) (node (lf 12953526433) (lf 1117002666804510792) (lf 12953526433) (lf 12953526433)) (node (lf 1794139) (lf 828753601236353050) (lf 1794139) (lf 1794139)) (lf 3326229)) (node (node (lf 12148056197) (lf 9150422824656682041388) (lf 12148056197) (lf 12148056197)) (node (lf 56630151012419) (lf 134699569807372) (lf 56630151012419) (lf 56630151012419)) (node (lf 56631493189671) (lf 1071957877524906022) (lf 56631493189671) (lf 56631493189671)) (lf 3162463))) (node (node (node (lf 106507) (lf 1026930672914726919) (lf 106507) (lf 106507)) (node (lf 7449485359) (lf 900819987475267638) (lf 7449485359) (lf 7449485359)) (node (lf 114912724082829) (lf 738667307118788620) (lf 114912724082829) (lf 114912724082829)) (lf 16040943847)) (node (node (lf 14161207443) (lf 116559775957036) (lf 14161207443) (lf 14161207443)) (node (lf 12416639127) (lf 9150539929242110165056) (lf 12416639127) (lf 12416639127)) (node (lf 5839151123) (lf 909820588183601172) (lf 5839151123) (lf 5839151123)) (lf 17181868268)) (node (node (lf 14966579355) (lf 15301640278) (lf 14966579355) (lf 14966579355)) (node (lf 14161600707) (lf 1026932871938179148) (lf 14161600707) (lf 14161600707)) (node (lf 1826911) (lf 8781559990880253329434) (lf 1826911) (lf 1826911)) (lf 3326241)) (node (node (lf 15503646887) (lf 8486457131592242069548) (lf 15503646887) (lf 15503646887)) (node (lf 44535120453701) (lf 1103503968053215306) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805189808295) (lf 8781559999676346351658) (lf 135805189808295) (lf 135805189808295)) (lf 112159246352395))))) (node (node (node (node (node (lf 286725) (lf 12214951990) (lf 286725) (lf 286725)) (node (lf 12416508041) (lf 1116987273641639980) (lf 12416508041) (lf 12416508041)) (node (lf 48933166964745) (lf 7305541231908302716936) (lf 48933166964745) (lf 48933166964745)) (node (lf 16712081639) (lf 972878686393663536) (lf 16712081639) (lf 16712081639))) (node (node (lf 1269899) (lf 1117002668079775816) (lf 1269899) (lf 1269899)) (node (lf 1450159) (lf 9150485880549023481910) (lf 1450159) (lf 1450159)) (node (lf 114912724033677) (lf 882782497342128140) (lf 114912724033677) (lf 114912724033677)) (lf 8855513644349823500462)) (node (node (lf 46732801187861) (lf 126455380754476) (lf 46732801187861) (lf 46732801187861)) (node (lf 16577388695) (lf 1026926274868412480) (lf 16577388695) (lf 16577388695)) (node (lf 14698569923) (lf 118759604551700) (lf 14698569923) (lf 14698569923)) (lf 2023663)) (node (node (lf 35736342749213) (lf 14630518874) (lf 35736342749213) (lf 35736342749213)) (node (lf 1613893) (lf 9150666036628746534988) (lf 1613893) (lf 1613893)) (node (lf 53332690001951) (lf 7453232291282698944544) (lf 53332690001951) (lf 53332690001951)) (lf 3211559))) (node (node (node (lf 1204359) (lf 16643981323) (lf 1204359) (lf 1204359)) (node (lf 58827831877675) (lf 8855256909476329340980) (lf 58827831877675) (lf 58827831877675)) (node (lf 119311039013061) (lf 5903651732698609958920) (lf 119311039013061) (lf 119311039013061)) (node (lf 60480320979018) (lf 999907981276201030) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 7526974222789667537028) (lf 9060483158) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 132503030849709) (lf 1026920777310191670) (lf 132503030849709) (lf 132503030849709)) (node (lf 6375989319) (lf 7674539165976971395084) (lf 6375989319) (lf 6375989319)) (lf 974899)) (node (node (lf 32437673615379) (lf 125356540198966) (lf 32437673615379) (lf 32437673615379)) (node (lf 12550824107) (lf 8855355999663247949896) (lf 12550824107) (lf 12550824107)) (node (lf 52232775720983) (lf 828753600967917590) (lf 52232775720983) (lf 52232775720983)) (lf 3260675)) (node (node (lf 1335331) (lf 136355146301546) (lf 1335331) (lf 1335331)) (node (lf 97926681115943859833552900) (lf 1053967664244621398) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 53332220182560) (lf 8191264183819008819232) (lf 53332220182560) (lf 53332220182560)) (lf 3350935))) (node (node (node (lf 2483134469) (lf 918833285130780683) (lf 2483134469) (lf 2483134469)) (node (lf 8633913990596238000266) (lf 954862082821095476) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99739700883462732043010058) (lf 7453250292487068925960) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906726117) (lf 8191327260602071187536) (lf 15906726117) (lf 15906726117))) (node (node (lf 1302667) (lf 1035953265466703883) (lf 1302667) (lf 1302667)) (node (lf 3557187603) (lf 9150449853951027707962) (lf 3557187603) (lf 3557187603)) (node (lf 62127843434569) (lf 7453277316283856453644) (lf 62127843434569) (lf 62127843434569)) (lf 2040053)) (node (node (lf 8043618172539877081226) (lf 136352327729216) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1532063) (lf 1117002666804428872) (lf 1532063) (lf 1532063)) (node (lf 66526963769417) (lf 7969930271034297679894) (lf 66526963769417) (lf 66526963769417)) (lf 3162383)) (node (node (lf 55528894275619) (lf 1116978477548699676) (lf 55528894275619) (lf 55528894275619)) (node (lf 7822338331541218279556) (lf 1117021358502264928) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8634112179769926238370) (lf 7969930278730879074340) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3342667))) (node (node (node (lf 1122439) (lf 105562176749632) (lf 1122439) (lf 1122439)) (node (lf 97318390243469) (lf 7379562420672666271798) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 8191246156226359771144) (lf 1679437) (lf 1679437)) (lf 13503521126143666995278)) (node (node (lf 11879587985) (lf 116558702215196) (lf 11879587985) (lf 11879587985)) (node (lf 3557064724) (lf 900825484362317888) (lf 3557064724) (lf 3557064724)) (node (lf 8855378520966094717072) (lf 909811792090447892) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 16577781943)) (node (node (lf 2214846487) (lf 131955086458956) (lf 2214846487) (lf 2214846487)) (node (lf 1597507) (lf 8634112164368642523208) (lf 1597507) (lf 1597507)) (node (lf 51683154018330) (lf 7453277323980437848090) (lf 51683154018330) (lf 51683154018330)) (lf 3293463)) (node (node (lf 125906229436549) (lf 900814489246040108) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217821732469624815622) (lf 134702523777060) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911075) (lf 7305703380186586021930) (lf 16040911075) (lf 16040911075)) (lf 3162479)))) (node (node (node (node (lf 155659) (lf 14228217940) (lf 155659) (lf 155659)) (node (lf 11879620745) (lf 1053936877919010860) (lf 11879620745) (lf 11879620745)) (node (lf 48933703852041) (lf 747672307484491784) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892553) (lf 8191264192615101841456) (lf 1892553) (lf 1892553))) (node (node (lf 42334217805837) (lf 1053954470104891403) (lf 42334217805837) (lf 42334217805837)) (node (lf 1433767) (lf 8486421108292781178934) (lf 1433767) (lf 1433767)) (node (lf 936861435992506508) (lf 972854491231715340) (lf 936861435992506508) (lf 936861435992506508)) (lf 7584202800)) (node (node (lf 10182981059645083369476) (lf 105565196386356) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 136901614297269) (lf 8855464081656258527296) (lf 136901614297269) (lf 136901614297269)) (node (lf 48933972369429) (lf 972888576092618772) (lf 48933972369429) (lf 48933972369429)) (lf 2105593)) (node (node (lf 1297089471455674396) (lf 136354072559706) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 55530505150531) (lf 9150566961834990714964) (lf 55530505150531) (lf 55530505150531)) (node (lf 12913153249393488019486) (lf 7453277327278972731424) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3326247))) (node (node (node (lf 1335435) (lf 1116978478823964700) (lf 1335435) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 864790090944610356) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119310502109321) (lf 828750301493461000) (lf 119310502109321) (lf 119310502109321)) (node (lf 131407546245323) (lf 972891881070067792) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 253963) (lf 1117012562409111559) (lf 253963) (lf 253963)) (node (lf 11879686289) (lf 1116992771199778870) (lf 11879686289) (lf 11879686289)) (node (lf 14027448519) (lf 7305631306099873546252) (lf 14027448519) (lf 14027448519)) (lf 64877763379250)) (node (node (lf 85232590831888008332066826) (lf 12482953274) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 102816283967642) (lf 954873078608461896) (lf 102816283967642) (lf 102816283967642)) (node (lf 4353854988144777773126) (lf 7453250300183650320406) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3178761)) (node (node (lf 2886000675) (lf 9150449837458353291292) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289283) (lf 1117024657037197398) (lf 117111747289283) (lf 117111747289283)) (node (lf 6778806339) (lf 7453232293481722200100) (lf 6778806339) (lf 6778806339)) (lf 3293509))) (node (node (node (lf 9463472261) (lf 1080962874132037643) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131661) (lf 1080962874132316212) (lf 26941055131661) (lf 26941055131661)) (node (lf 120410416455883) (lf 882806691161735176) (lf 120410416455883) (lf 120410416455883)) (lf 16175177933)) (node (node (lf 1695879) (lf 1053968763756265483) (lf 1695879) (lf 1695879)) (node (lf 12148170915) (lf 8043681238323460374586) (lf 12148170915) (lf 12148170915)) (node (lf 62128917192781) (lf 936849886958714892) (lf 62128917192781) (lf 62128917192781)) (lf 2023543)) (node (node (lf 15944730714125) (lf 119860189937736) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 8634058121173113978952) (lf 1581121) (lf 1581121)) (node (lf 136903762026697) (lf 6493974574551758274586) (lf 136903762026697) (lf 136903762026697)) (lf 3293455)) (node (node (lf 11611185315) (lf 7527091331768779194412) (lf 11611185315) (lf 11611185315)) (node (lf 8412670172896167501956) (lf 9150639028225121796196) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 6778798116) (lf 7453277330577507614758) (lf 6778798116) (lf 6778798116)) (lf 3260753))) (node (node (node (lf 1122313) (lf 954873077803057163) (lf 1122313) (lf 1122313)) (node (lf 1062946280693907620) (lf 8043645207327418089526) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 44535388872717) (lf 7969930263337716285448) (lf 44535388872717) (lf 44535388872717)) (lf 13503521126143398363182)) (node (node (lf 1204243) (lf 125354795368476) (lf 1204243) (lf 1204243)) (node (lf 134152768102564) (lf 8633977051981774651456) (lf 134152768102564) (lf 134152768102564)) (node (lf 1728595) (lf 101165807435796) (lf 1728595) (lf 1728595)) (lf 8121139288)) (node (node (lf 6375596055) (lf 125358553464916) (lf 6375596055) (lf 6375596055)) (node (lf 6644359235) (lf 9150666034429723279432) (lf 6644359235) (lf 6644359235)) (node (lf 122610245001371) (lf 936849887898239002) (lf 122610245001371) (lf 122610245001371)) (lf 3244315)) (node (node (lf 56628540203047) (lf 8486403088396713525292) (lf 56628540203047) (lf 56628540203047)) (node (lf 127007486173379) (lf 134703463465030) (lf 127007486173379) (lf 127007486173379)) (node (lf 16040911047) (lf 909828291207708714) (lf 16040911047) (lf 16040911047)) (lf 3342703)))) (node (node (node (node (lf 548883) (lf 14630871130) (lf 548883) (lf 548883)) (node (lf 1351817) (lf 9150638997438796218412) (lf 1351817) (lf 1351817)) (node (lf 13490512069) (lf 936823494652624904) (lf 13490512069) (lf 13490512069)) (node (lf 2040037) (lf 909834889216999492) (lf 2040037) (lf 2040037))) (node (node (lf 9887797121271134789642) (lf 116557561462868) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 35737416622125) (lf 8043735279319965663286) (lf 35737416622125) (lf 35737416622125)) (node (lf 1695823) (lf 7305586270103599759372) (lf 1695823) (lf 1695823)) (lf 16175194321)) (node (node (lf 84023517546408279781031942) (lf 12080382004) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16711622837) (lf 9150666030031676768320) (lf 16711622837) (lf 16711622837)) (node (lf 48384216547348) (lf 7305604289999667413014) (lf 48384216547348) (lf 48384216547348)) (lf 17249018049)) (node (node (lf 106113677910173) (lf 16107044960) (lf 106113677910173) (lf 106113677910173)) (node (lf 42336097181701) (lf 9150611997831264501844) (lf 42336097181701) (lf 42336097181701)) (node (lf 122610177917086) (lf 972878685319921696) (lf 122610177917086) (lf 122610177917086)) (lf 3260715))) (node (node (node (lf 1597603) (lf 94564442800139) (lf 1597603) (lf 1597603)) (node (lf 129204361732267) (lf 8043681235024925491252) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027399305) (lf 7453223270889304653832) (lf 14027399305) (lf 14027399305)) (node (lf 131407411765419) (lf 7674737355146901635140) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 647199) (lf 125351037239307) (lf 647199) (lf 647199)) (node (lf 132503030833297) (lf 1080963973644025910) (lf 132503030833297) (lf 132503030833297)) (node (lf 14966972619) (lf 7453223273088327909388) (lf 14966972619) (lf 14966972619)) (lf 2007219)) (node (node (lf 102814874558611) (lf 109964048269376) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953510063) (lf 8855392028460266979400) (lf 12953510063) (lf 12953510063)) (node (lf 48934106603593) (lf 891813891356016662) (lf 48934106603593) (lf 48934106603593)) (lf 3293449)) (node (node (lf 11476983971) (lf 900805693824106524) (lf 11476983971) (lf 11476983971)) (node (lf 125907840344261) (lf 9150639022727563657306) (lf 125907840344261) (lf 125907840344261)) (node (lf 7181459491) (lf 936849888569327652) (lf 7181459491) (lf 7181459491)) (lf 3227975))) (node (node (node (lf 13221601413) (lf 100064886964278) (lf 13221601413) (lf 13221601413)) (node (lf 26391299309580) (lf 9150566944242804670516) (lf 26391299309580) (lf 26391299309580)) (node (lf 129206509461699) (lf 972878683709308936) (lf 129206509461699) (lf 129206509461699)) (lf 15906480301)) (node (node (lf 7600842271574581133446) (lf 1080992560946429963) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12282388627) (lf 8633977048683239768122) (lf 12282388627) (lf 12282388627)) (node (lf 12396716473473078771788) (lf 7453376395475658784780) (lf 12396716473473078771788) (lf 12396716473473078771788)) (lf 7986798679)) (node (node (lf 88521223397517) (lf 128656283091016) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362469408) (lf 1035937872303882312) (lf 4362469408) (lf 4362469408)) (node (lf 136354006204616) (lf 7674566195271317061658) (lf 136354006204616) (lf 136354006204616)) (lf 3227925)) (node (node (lf 12148121765) (lf 8633895976193365557292) (lf 12148121765) (lf 12148121765)) (node (lf 47834058006599) (lf 134702523547656) (lf 47834058006599) (lf 47834058006599)) (node (lf 15369543845) (lf 936849888703545382) (lf 15369543845) (lf 15369543845)) (lf 3227993))) (node (node (node (lf 145140366778374) (lf 109957605818375) (lf 145140366778374) (lf 145140366778374)) (node (lf 1433647) (lf 7822320307239519846454) (lf 1433647) (lf 1433647)) (node (lf 43985633050636) (lf 675616911396077580) (lf 43985633050636) (lf 43985633050636)) (lf 132507192090831)) (node (node (lf 1812127763) (lf 98967589650476) (lf 1812127763) (lf 1812127763)) (node (lf 64874877435942) (lf 8412670166292385923136) (lf 64874877435942) (lf 64874877435942)) (node (lf 5704933395) (lf 909817289648668692) (lf 5704933395) (lf 5704933395)) (lf 9445854497302812229816)) (node (node (lf 14966595743) (lf 136353669906516) (lf 14966595743) (lf 14966595743)) (node (lf 14161584323) (lf 1080976068271849548) (lf 14161584323) (lf 14161584323)) (node (lf 122060489179290) (lf 7674737332057157451802) (lf 122060489179290) (lf 122060489179290)) (lf 3211553)) (node (node (lf 10847144912193109417990) (lf 9150503889449974857772) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1035941177416278150) (lf 1103500669115629636) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 131407143526599) (lf 7674737340853250474026) (lf 131407143526599) (lf 131407143526599)) (lf 1105931)))) (node (node (node (node (lf 1138821) (lf 15436144742) (lf 1138821) (lf 1138821)) (node (lf 1515657) (lf 819754093999734836) (lf 1515657) (lf 1515657)) (node (lf 114912455614601) (lf 7305586267904576503816) (lf 114912455614601) (lf 114912455614601)) (node (lf 2040009) (lf 1071964475802632260) (lf 2040009) (lf 2040009))) (node (node (lf 95118293049477) (lf 1117009263874179079) (lf 95118293049477) (lf 95118293049477)) (node (lf 1369155862660497452) (lf 8855392018564662329398) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 7449747535) (lf 6272586616372495335436) (lf 7449747535) (lf 7449747535)) (lf 16174948529)) (node (node (lf 100066162565254) (lf 105565330604086) (lf 100066162565254) (lf 100066162565254)) (node (lf 32439015923739) (lf 918844281589432392) (lf 32439015923739) (lf 32439015923739)) (node (lf 134154915848402) (lf 7453205264187376533526) (lf 134154915848402) (lf 134154915848402)) (lf 3195139)) (node (node (lf 105563922088092) (lf 136354743648356) (lf 105563922088092) (lf 105563922088092)) (node (lf 55530505150469) (lf 125351037239382) (lf 55530505150469) (lf 55530505150469)) (node (lf 53332287299617) (lf 7453376406470775062560) (lf 53332287299617) (lf 53332287299617)) (lf 3211569))) (node (node (node (lf 1409359877) (lf 1080958476085461003) (lf 1409359877) (lf 1409359877)) (node (lf 129205167022243) (lf 8855337974269622157364) (lf 129205167022243) (lf 129205167022243)) (node (lf 50033081294923) (lf 7969741112153366380552) (lf 50033081294923) (lf 50033081294923)) (node (lf 1071986469458493610) (lf 8781560015069509140550) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1187975) (lf 128649974775819) (lf 1187975) (lf 1187975)) (node (lf 8855301943827497320592) (lf 8855491097756464660534) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16040845519) (lf 828755799320117260) (lf 16040845519) (lf 16040845519)) (lf 1859795)) (node (node (lf 6862900449933387776138) (lf 125357211287616) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12550856879) (lf 1026930672914841672) (lf 12550856879) (lf 12550856879)) (node (lf 66526426882121) (lf 7969876227838769135638) (lf 66526426882121) (lf 66526426882121)) (lf 3244301)) (node (node (lf 15235113123) (lf 954848889352650780) (lf 15235113123) (lf 15235113123)) (node (lf 117111747289221) (lf 1080989262411497568) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772475619) (lf 7674737337554715590692) (lf 15772475619) (lf 15772475619)) (lf 3162443))) (node (node (node (lf 73735) (lf 918836583665713163) (lf 73735) (lf 73735)) (node (lf 97318390292621) (lf 1116991671688233012) (lf 97318390292621) (lf 97318390292621)) (node (lf 8634004080183119200394) (lf 7674728314962298044424) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 62129856929871)) (node (node (lf 14026940557) (lf 94568469331996) (lf 14026940557) (lf 14026940557)) (node (lf 1482805) (lf 9150539925943575281722) (lf 1482805) (lf 1482805)) (node (lf 114912724066449) (lf 765696601867108372) (lf 114912724066449) (lf 114912724066449)) (lf 16712130791)) (node (node (lf 10537353356) (lf 13690912844) (lf 10537353356) (lf 10537353356)) (node (lf 12953460897) (lf 8486529204579442917448) (lf 12953460897) (lf 12953460897)) (node (lf 52232909840411) (lf 7305658335394219212826) (lf 52232909840411) (lf 52232909840411)) (lf 3162391)) (node (node (lf 15369412773) (lf 7379562415175108132908) (lf 15369412773) (lf 15369412773)) (node (lf 56630687883331) (lf 1103490769752735756) (lf 56630687883331) (lf 56630687883331)) (node (lf 65428391780423) (lf 7305793449980110340134) (lf 65428391780423) (lf 65428391780423)) (lf 3244383))) (node (node (node (lf 221195) (lf 1026930672914726923) (lf 221195) (lf 221195)) (node (lf 3154468903) (lf 8412616117599299239990) (lf 3154468903) (lf 3154468903)) (node (lf 130305886871749) (lf 747674506507747340) (lf 130305886871749) (lf 130305886871749)) (lf 131407411994799)) (node (node (lf 12013756563) (lf 11543429164) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 105559559422016) (lf 101717107859607) (lf 101717107859607)) (node (lf 6107586627) (lf 909823886718533652) (lf 6107586627) (lf 6107586627)) (lf 2105591)) (node (node (lf 1302679) (lf 15435874390) (lf 1302679) (lf 1302679)) (node (lf 15235342531) (lf 1117004865827766348) (lf 15235342531) (lf 15235342531)) (node (lf 53332690034775) (lf 7305649331493499338784) (lf 53332690034775) (lf 53332690034775)) (lf 3195173)) (node (node (lf 8486322024707295297670) (lf 9150539918246993887276) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964805) (lf 630578715964833800) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870067985174806694) (lf 882806693846089776) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 9060483083))))))
set_option maxRecDepth 524288 in
private def p30039 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4fe043813e828b021c0a243f580da0fd21fbc06d07ed3a4e3668e929d1f0dec7474e7f80a639fa3c8c2931e551e163c8822e8ed705940d7807f04f6018c079814b007e3c6c39787f30e361dac3c2801b1f4a04bc7838ed30b6613fc18f86d90d5d3d0632986fc80e33d040384fa580fe03cc0a5812c9f47170c01c411d80d204727bac48709cd047e034811e8f3f036c0ce411980d205cc08c47998cae09ba3c9c22f0f261e643fa87e30f3e1d0c14e8091069e3dd27d0c06902e6047a7cfc21f1ba93e5e03f8f969b5f08546d74f9d80be01c27cdc69709d50f761b383dd0bb6125c7ccce0b07f301b41fc4f9782621dc41194f9587f63e4e37a85589e73192c13847719e721dc23e3c7a70f8d3e463f9876a9e6709ec769824f1e653e3e03e8253008e02427c6c0f102213e2e01a83cc9f1305cc06b4f87806e0f32735c0531cd53e162b086ae8e9b12ec2ff41f380c607ca05dc74d01753e0e07584af01ad3e060758f7f8962035a7becf0f01291d663f587589ef710147bcc68b09a93dde3d9872e8e5b017c041872d1ec13dd60a4819a9def3bdc05d4f7384fe3b4a3a3c0eb0e8d3dc63da87c18fea1f023a3c089050a035a230c08b08c101d602f80bb0e8e1fcc3978075000e3b5a15bc2b701ad3dbe073819c9edb04944004ef981763be40894465811611927b5c40b09a53da636d86ae9ecf00f404a4f658e661e527b0c49900be0db47b04f6380be3d8620283e49ebf1f2426a4f5d89c2035a3a8c75101753d6e05d87470fe61cbc03a4f5980be044a7abc625089939d62ce8e749eab1ccc3e64f53863e1aba7a8c747017514ae29586ae9daf3b5c0f94f3381221e36799878c9e9b017c7a64f4f8e661e8203bc05f00ed3d3602080709e97017c7774f038b3a1362773c05f1e061f8c3c681f1002a001c7734f0380be1cdc3b38f029def3bdc0fb4f498ec61dba3c5c01b01761e2c38f4f478fc61e627a2c0d509d53d0e034818102351eb63f887ac8f7b1e9c3de4f0f9e1e02ea3a4c749017539d605d84d91cea1d1a7a0cf2103193cfe02f809100e63cf6399873e9e7713e42bf8564845b02041164f398fd61e5a79bc7d30f4e1d1279ac7991e671f8c3a14f19810a03741338f188e571cac3e94f31883a139a3a7c74f01753a8e16282e48f231e44751829c9e5f0b1419247558eaa1fd43984f2d858a0c8a795c4b301ad3ca61ae80e103353c9e16282e29e4b1fcc3c84f238306035a3c4c7f10f113c863bc87338fe21cca78dc0631e35045e03080bb1df2045a78fc0e903453c7610a826e9dff1e4c77f829e9e3700fc038473d8fea1cf2767cecf053d3c6602a80a49e2f020403181af1e0e08bc3c38f158fea1e4a77bcef70f113c4e0318f069e2305940a680bb01263c3e3a387f30e753c36129829e9de7013c0af472d8f7a1cae05d872d0ea11c763c2878d0e3a1cac39787bb1de51d2e3a580ba9de73bcc03a47b78fe21eda785c17f1e1301a417e811e9e0f06bc0f94f0581ae00b408d4f0380e200140884f018e7a3bfe3fa879e9dfb022c77dc4ad01ad3bd677a80ba8ec71fc43b14ef98ec63bde3f8874a9deb1d3474b81108f471cac3d14ef380120f923afc7f30ebd1c8603087209de301840208eef80e23b3605d8ecd0e5d3bb63f587709dc73b8c3c24eeb82d60442774c7f30f091db63fa876c8f671fcc3d9478b8fea1d22392c775031d050e04381428e4303dc05d87470e921d2c38e87210e4a1dd43b68763031e04bc2bf81128ecb1d943f5878a9dcf04440388ee58ebe3b8e3f9872e9dc306340858edf8eee3b763fa87549dab022476a4edb8e561e3276cc5ad0c4d3b5e3c680bb0e561d3a76ac28b0489051e04381469da706bc0f8414781f2051a768c29d1d9f02ec3ce8ecd8fe61d1a765c4c109193b26043814683771b4437641b9837206ec3624ec789a21682762c09b09293b0e36886ea9d7b1b3475e46ef8a7a1bba760c4f10a2d3afe36b83db0a5d3af616582ea9d77062c1a94eb98e2e1b1c18c86f69d6f13843504eb581fe1b12759c0e906c90af675886c485570af415580d69d6300cc01a85c69d5f0a2c12044ed8ca60ef424644e389c603142764ead8a6e3aae27885149d530cbc04481b10516090a738c37b1ce13a9e04584b506f61192752c7851d471fcc3ce4ea1818203142cb4e9f8e261bf274ec0c501a606721f8c06d07e13a6e03380e100f53a663dc8e978fd61d9274ac3f30bd317a42f986c49d270b341744e918192033c01c41b5836606d43624e8f80da12d41f84e8d80ce03a421a807a9d1703840b9819a9d1312fc06b4e8789623a160bb85969d07126426b4e8181c205cc0ce4e7f81c2019c217807a8fbb1fcc3ee41a5817e032c0d0419f834a03040cf4e7d8d8e1b7437b4e7b896213aa73cc0d1034139de26987b31ceb1fcc3e44e738dba1b8c3104e71811612d422e4e6f82ee0672734c08b06ea39a2736c4af00da104c1b983f29ccb12bc7324e6b80ce0394215807a9cd311e4256845c9ccf12bc20f83f09ccb107c2754e638886158a0dbc1b70481398632b86fc9cbf110c2b44e5d8202050272dc6d50ddd396628185050071395e37786a705c5395614d86909ca70b241904e518afe393e27c85629c9b393429e853f15d53936573854715fd2bc65808b0b0a762bc2725c29b04a9392626684d116fd) (ReplayFast.packedGroup 6 0x3e0a68cc1751e1125ce4b9849b00da37d23c2c26b0df90e4610f8d190f0a036c1c88e109f8f3f7c3974f5f86e60fc27a4c037079138462d98d549a57103c03b4785843e1e1468ccc2d1f4e08546ad4ce785920c8a3c2cce7072338441c882151f4e1e140a58cf699cf38440d78279043e16cc6168d5502ea0d740cd814919ce3c2401f8d1901e23e9c6958f1a9c2330f46b04e0f893a38440c18e0e9c23125c24f80d705263842392c7e70e4925ce24e8973030637ea686c7e71ebd25ce24b849f01ae0a4c6fe47978a260432264c04f00f610dc02785b302ca061461e81af00c609e404084c90e9e3d1c117824b02b60292264c5b3010a019c686814b009e30f40d781650992092c12680a9042e25ca264c279045e3bfc3cb877b1c5613240c743918b660e4461e4dbb893a127c6dd45858b0a16040898f49025d3f060b287971e2a3bb43bd8749025e063c24b855d0b0231ac689c1830b2d34463f0866c9a1b125c686849d093e344468981831f813e7e17882fd0eca30827c6cfcb069930de3ac87268723087c60a814b01e60e4461b478186e60fe22d9cc3d035e02043c08f9f0f0216cc61e8fc7018606bc13c8fd91f193f867ce803d19993f660ba827906ba3f7c3978fd89fbf06bc7748f251fbb07c41198fdb85e20c741a64fd99e363e7401e8c8a9f8f1e042d98fc718793e36666824f007a3e327e3c175035e1e4c7e38ccc9faf176c1fc8cd68f2709e4040824f007a1e4a7eac55d029204ba7e9c17f023d1e063c085b31b263e9c10a8d808ee304b43b882329fa30c7409647818b661e0461e4fcf836a07a27e6c73300e53efe1b983f28f3f103c7d6478182ea1e047d381af04f21e7c68181491f7d1e160d782790f0a093467b8fbf81e63c6c01f8d2b8e5e1cc47928edd1eae08ca3c2c1af04f23ee41178cf70f2a1ccc78d45b3987a16cc0d780810f0a34ac60445b38b663efa7e5c2930e193f261b483e49f8f05d47e2c35d03453f0e18e8fab81aa0d327cfccb11a57093c7d547858f0a084c666824f1f3d1e160d78353010234ac3c2824f196d3efe7df8c329dff09e477f822e872306bc13c824d0fda0e441174fbf843e364a2d9c5b30f02314a61bc215186d370e32486fc8f030d743c04dbb98d61c2c636478181b605d40d14391835e1e543c087571e8e018c04083908b673efc126821f0b6525ce027807b1b7610e421884371b86148c24685130c9225ca3b2cf730eca3baa7e0c29301ad3efe7cf8c3c9b77013c03d8217086236ea2d9c2171b690e46025801b039a04342d983910b993e7e0d780811f55361e2eb83ca99f70c7465ec34f069930f665e8d871f3e33ec61e4fbd81223d8e7b1873e9f6f1ccc03b4cfb9f6e33ea7ddc0df090e02a27dcc1ab00823e327dbc05f02ca09e4040814b01e600fc7ce872f0e621cd47c887e71dba1dec097810d031e13cc7dac5810ac53ece02381ab1e6b024479a822e9a57020412681ab0f0932f66958cbc9b5f043429b8112997b375465e8daf049e061404081ab1f570d4c3c24d2b9f5634ac6ea437986f20ddc3624fb180aa09ac24580a89f5f05b43f34d2b85e20bf46958cfb043e30f401f8f9d1dca3baa7d5cfab1ba93eb6345849f09a939f63878e7c9f573e7c61e8fa719f60d7406d8175033605247d5811f1a553eae01f80f302d63e7439787310ebe3b74088810b1f530b0c1714fa784f2010412681ab1f1b08bc7b187949f073b3478d4f7d81d213927b3c4cd08e13d8e3998f9c9eb313cc1c985149eaf3c9c085472182da1c823c2c2790f093cce03e8f329ea301f47be4ed780c63b5a77bc0631ded3a560368e948e5b1284396471d80ca1c72778c1671de13c0e24e8f029e7f020c7ab4e4d80fa3cfa578ce4d15e13c5e0b38f8c8feb01b47c147f382ce3d623f8c49b1ec51fbe03e8f668fdb09fc78b407380be01ca096c07f025907c603181f0812b01f404a422f810208ba097c07f025d04c603f813087cf01941f343e580ca0f92048c07d01211126041844887c701941f143eb80ca0faa1f4c06507d107d603181f483ef018c0fb411380c2044a08ac061022904460308110888f020c223444b8106112a049c07d0125025e03e80968fd7133c2384233810208ca226c083089908c604082308e471fc439147d78fe21f5a3c0c7f10f011d5e3f887568fcf1fcc7a8471b8fe61c6a3f2c7f30fcd1efe3f987be8f4f1e9c3f747e38f4e1f923edc7a70fb51f4e3d387d28f631e9c3d847e18fc61fb23c1c7e30f051f663f587e08f571fac3ec477b8fd61dea38fc7f50e3d1dfe3fa87aa8e531fd43bf401b8e52006a393c72700351c8e391801a8e3f1c7c00d471b8e36006a038c05f00e13e9602f8165007e052c0384f7380c63dca775c0f700c23baa794c1651f493c1e0ba8f289d5f02247574e6780da399a732c0e51cc93b4e0748e7a88bb022c22e40ad810a02b2054c08501510bb636682ec88bf022c22f44638116118a0ffc06b03fd092604482488483022412042438112090a122c089048906de04481b6848f0224123451f8d96147a1f9c06d07e50486034812080f7019c03d40a7810a029a052c085014902ae04280aa823701a408d45d98d921762291c6cb0a451476365851c8a431b2c29042eb8d9a0baa177c6cd05dd0ba636682e88def1b1c37b4e5d810e39720a0c0870281)) (q (ReplayFast.packedGroup 6 0x2f866e08bfb1bf91d9606e808502da059405b8163050e09fc68f8da700d231b43a18db3097636a46d28d9f0bc2101438e8f1289ff05940b1828704fe3d343978fdf06be364a038c4ff0eca01c21f0c49d0fcd01c61f08295199a364c1a880708ecb13fc1f0828704fe0d7c0ba85859fbe1cbc7f043e1835e09fc60a8233063a0a1c1ad8f990eca08340d7827f182a08bc1f0808100c62f8439787350fce3f7c3bd81831b0230b469185851b890f8613f80810082094464c8cb101ee0f825f0cf4d1f3a00f465b47659f320d6c143827f02ea3f7c1a6820d0e5e0bc47a687651a4513fe5f0821b1b2613fc6814c6d80d205fc06b4585831e03dc2c24be1850e09fc1af81751f8e3d347ce821b007e36d45f08dfc98d708bc1288d5b041a35b2634c03d081611bc619c0731e7a024a616ccb7029a3602610c1810241305613f808100c61e5478a87330f121d247ce80771e26125c021803d07f60f642ed8cd31f7e335a390c6490c8113fe13f81af0102018c079803f02963e7439787351f221c6c3bd812f031e13fc70142199b9e00ec390821898131a043864771895612746be86991af11c8613f81af0e42030407180dd01ce03ac6048c3318d205340b28c2d1842314c7cc8c15063a03cc3b84c2d82ca0a1c13f81af0102018c07b8771063a30b41a682f11dd63a5c6dd80ba985b0d6c6294721843a1c846108f0b18a51c86629835b01ee05ac143827f035e02040318c2d18663c1c3b8831d1f8208bc12582bf1f3e0d340c18c6b0e4212ac24e8c6d0d3231a2783c35b1e0e30b6616814902ea06827ccc17f050e0d6c17e834c9f1319147c0c6750c7d347e0b2816b1a3d3cd613f81af0102018c3a5874f0f123d1c7ee4c2d82ea0d7c143827f035e05ac07b8771063a0d341788764843330b410c8d6c9e1301a47c44f079866052c60a4e8988ce024a736c5ab0ba13846140874a9c1b03542724e0b8c9e1bf2704c1830699380e02f8fb50fcd37f61af828701ba015413380a9057e37e63278de98e221bf26e7cdd51b97086c01d43338666035a6d9c28703063e026d7c1830e85363e2cf84d283370da41f1403b8076066c7014d8b8f4e1e3a3c8c17f00d21e426b3c5db07e5358e08d803507e135860c780931a671cf43bb419b8076066c6f74d1986f20f2a038c03d029a01c2663c30706061b125f5c4bb07f11d0e1498e888b6712ec1fb44c38b7219021c8c7570e7d066e01d8d6d033606bc13d8391049e08bc7a387430102018c01d85b302ca05345f5874f1a66025c0248c531c2e39ac71584c31dfd0e4601d83911ad9132603b8f5509a50e4601d8ccd0b66066c01d83910992314a626cf21031d30f61b9876b89760fc2264c76b1a050e4606c84c9007700ec1c88dcf1ace37a46638d191ac2313461e8cfe9ac3331c6e7827f1ace363c0a68d61042636ca6b0c2511f6534666f481af04fe331c1ae821f189a067c0a48d3304a234626aac7330eae1d8c6d780729a6700f479a4c3d829e03cc01e81af04fe3e7439787311e4a3b74117823304a23d5a1c8c03b033609ec1c88c3d1ac632940d7824f045e1e54399821f185a330e01e8f9c8f2705440228792987b30f46998cc3007a05347ce872f0e623e4476e8cfd01e637f2699c27b035e34cc01e8bea9a673e9c10a8cb6988f12bc7af43e1835e018c7ce872f0ebe3ba43f3871b0fe63c4c24b836707c23f5a61ecc3d043e311a697c46f012530f661e821f1812011460a4c3d835e09ec5f5821f18112fae0a68793849e3cd21c8c19b04f600ec1c88d63194a35540d7824f02ea08bc3ca8f470e661d0c5f58c2d007a01cc3f78eff099a1e4c0748d7897d7084c7838d5b02923eca1c8c19b007616cc66183911b1525ce1e383cb0ca612421c8c21f188e05d413d83911e1234ba1c8c03d1f3a1cbc1ae817500fe018c0b587e71c223c7c6fc419b9ac230f46e5403b843e0e446e78d671bd231340cd8d8f12e600ec70643dd895e0fc201dc16500fe09fc0d7803b1f3a1cbc7748f251ee63c4c11982c90db20be403f80f707b900ee06f827f035e018c01d80431c12121c054824b045e1fb43ca8f150bb61ccc3a48e6d00ee0f6470543dd84fe06bc0318f9d0e5e3ba43f3871b07ba3c4a4b9c165010a2fac699817f12e633fa707c59f031d25ce01f816500fe09fc7d28f9d069e1cbc4b980c31fbd2fae07b807f17d6010468cc2151b652fae13f81af00c63e743978ee90fce1c6c789849709360d9c5f5419b9ace37a468c8d3319fe00fc0cd43df82263a5c393419b80fe05ac70780f706ba05d413f81af00c61d94178819b00e61cbc3af8ee91fbe1c6c0898f1301aa0d9c1ef8beb8bb63e620cdc35d02ea2fac1fd819b02921dc47e18fd48337036c0cd4fd59f063f527ecc4af09c93f5606d84ea9f071a7434d86fc9c1f0d7406d8175010a38344b9c27f00c63e743978fdf0fce03347074391843e0e446e58c4719fa358c079803f12e6362c0a58f1b0e5e1cc47c88edd1bfb3ca40858dfb858a0c824b9c9731bf2037c6b180f300fe09ec031808502ea0d7468c8d2f02d63c6c3978f910fce3e0c6fe84ab1bf63a1c7ea81a09f07125c14980d700da1c2c6fa84a71bf525ce6b1807f04f6018c4b98d8b02ca3c6c39787e71c23127c24e8dfd0e1637ea4b9cd6300fe09ec031808501b625cc68c8d2f02d6) (ReplayFast.packedGroup 6 0x203e38b86f70c22032405e808b010a00c400f80890c3e13941e3880f1056225c4448871011e132c6628cd5044e0e5442a480f901e206a308c08b010a1844219842d091d184606480bd01160214018801f0c220f2c247869b89261a6c2754611819202f404580850ca6184483048418c362102407cff505d6203a42ec4e5078e132c1c98e1890032004655885c912b1b4c70148598c8a3e02422c39b0b992006422880090af110c7284801a0ee200242ac89d09862262422c845112a215483a8859024a3cec42b4895908a229472d853d1129229616490750646049472d853d114921162a18e5b0a861bac3698856900b33bc671814d1909200e18c8829100a2024422880299bb1b2c1da86fd0e3213aa422c2ad010a022413681c306261bb436a8f27108932ae36a86ec993b0b0c1724805901241dc40248218cde1f843a7480586ba2014400481d83923c9a402c01f0626092c0458085011200bc0438cab044e33b466e8ce11042201426181e9103a072464e4ced9956089c6a58ced1041352e092881699c3093c12881511a9e08346a54cdd810a021c63c824f04a233841068cdc99db022c044808719bf15e42bb86bf0e16190a655c08919be32ac0a6814f19d932ae66f8085011232040a58caa9dc7150c7715077810a021c0af50758116021c835480f90022014083880ea0e7041c17250718b5a089c221862ca0df0214043815ca0db070c793506b8a0215e2834c5e70d893536328827099bf02140448087193e35340a88cde9f03022c0448f80a0cf16b42e742f98daa0be2832c6cd0df9418e0928322a0c313ac248505f807a01cc79ecf3d0fdd417616482e4a0b7150c72d4ca782a2052c65350598cea1a8265ac14f1969415e02b80a8a0ab089c1905053837a06fc36250518d8a06fc1974f7189420db41f58f710899413e07584e8a09b018c0d4871aa09712941b685e107d5412604184a30fcd411e2cc858ea08b037412f80a8a08705ec195813ea083188c121503f81ce40f60ba80d6a077039c81cc17701ad40de70d840b1c5d40d625e83f6a0670a1412e903183620902817c175050e0d7c1a6405180a201ea816c3990ba540ae2798564a05316b42e8502788d611a4643502585360d42811cd1f07c5408607480db191930b63128c2ca03f00f42358092a03b157c223501b8c4a1122744c16b01ee04b26c0c03d1b0213940a48e888f2f01343cb501981120a2c06b50179d4e39c4324863ca02b144c2a45011881a144c8088072a02703c407b8c78a0231d54086500f891202a432884e8a01b03fc7644ef980c23be27b2cf650459402e1279009835e08b2803c5c10dce1b12802c279035609341174f019e020a7a801c68b054140060bc80f902413f8e25a8fe29fff05ec195828b06993ff61958eae9ff709a47fcc0dd01513fde05181609feb13c429a85169fe716ac3574ff18b56173a7f7c2ad06c93fb618b82ea9fd7075c1744fe98e2e1bf27f3c3b50a453f9632286fc9fc70dec1f94fe18e2a1bf27eec07d01020f3e0e48258878b0f1401283ce9faf0a6c26886909f8f037c0544fc38d8217627e0c5010a3d3efe166832e9f7314042904fb583c60bb27d9c2cd05d93e9e09d815e9f4b077c1774fa3877a17627cfc23b065d3e6629c85169eff16e431d4f0b88aa15ca783c71905760d9277fc7190df93b8e28b88d38d4a1baa45dc1d705d922a62de85bb00712236446870f11a622a436986ef11750ade2808572854f0a9c15b488d911a22ea701c5390dd537f631786fc913708ec31e488d911a1bf436586c71136234c4548dc18a86234636986ea919f1b2c37e488d911a370446848c78362090a446cdef111a192432988cf1b9e231a6f7c08300fa37126e7c083010236f26e5c31305dd1b3e36786ea9b8b133c2394dc1810602043268645118e233c6dec5ad0c5936ee27985689b6b018c3dd87b71db61d2c00881f29b53020c25287e69b4f021406d80d69b4b0dcc20a83f09b27015c0534d8181d206826bec73d0f6935ee25d81710ada165a6bcc17701d23dfa6b6c1510121356e2df863a9a67010c2008d2387ca347e7bb80729a07013c0534cdb81f2046266bc17901f204fa669c657092532de0488d33031d32c607f82cd027d0bce13f81af1e361cbc7748f251ee608cc1798322994b175c1e483cd085a147a64cc04908de0252261c647098531ae09f8143020215ca616c24d03563bfa60ac17f02352ff62e28fa28bf715742cb45f78bee17ec3624bfb8b8e1b125f2c0e703452f8606881a28ee30a1c15f437f86fe0df4362476582e6068a2c2cee303e513fe010811a843312bc1f9403b8076372c6f7412783523d3477181f080e30b2c174403b9b9e00ec10c8071024e329401e827f035e3e743978f2518d5049e0388d6d01ba0a1c13f835b041a356c7a681270e5e058c7ef4127850e09fc04080631f723d34125872f057e1f9c7ef8771030635ea038c07102da059413f81af0102018c27f85851962369c01e8f9d0e5e3ba47928f130466176c093871b0e160d9c6d485e117d6367a2c2c4ff043601c40b1828704fe0d7c2c244ff843601c40b5816d02c60a1c13f808509fe1d941af8fdf0e5e3e7403b803f17ca01a45fe8db317f62f825fecdc517fa37f25f2cdb517ca37f25fdc0dd010a0a1c2028cdb18da08446e284bb1b79))) (q (q (ReplayFast.packedGroup 6 0x307c0b380f102261d8c3bc87611e2a01ac61d80cb004e020413f81af1df208b4262831d031e04fc0a58c2a97b3033c05f8bd909d542f605f801d014a092c035806d00ce30ec12f8c4b04f60a7a85dc151012542e605f801d04c2029285bc081035e1c7a6c3c35d1b0d426e022814f0219423e3ab876e9ac305446b04d53808a0e425ecc06700da2f647c14d158d7e148240ac06700da20546284bed8a4e2f6e29d853f07b2230a40ac06700da0fec06580bf213631942ac83d9102a318c5ed908f18612f6e2ce8818902b01b4033909b18ca15641ec857d0aa6033c05f84e5103215fc40a85010ae611e429048ad87f622b47c980cf017e0fec5ed84eb17da019c5eb8f8297b72fb45ed806d00ce34546288c4f07fa3152620c27b04fe31025f6cd53115a0fec7c98bed07f601b45f790929aa7354c2058bed115a0fec0368f931c4542d66268f9c9c2b094c04a4d5397da2f6c456806d1f2a38525f6c40508022f6c45683fb1f260fec0368d5317da424a60dc52d1021303e60785e118351cae39584d697b72f6c68acf951159305e1138e5297b72f6c608c3fb214e424a5fbcc111a0210146824bdb9a0a2f6c03384051821163e3b487e30b1d2f6e0368d00915b305c45683fb019e02fc03684eb17b62fdc5fc8f8297ef0fec5ed80cf017e13ac2008bf71f05342e13d87e71df21cbc0028f9c97b70fec84d48ad87f6426c1fd806717b6424a455c3fb019e02fc27588a70d12151c45588ac982f01b460b8d151a16103c6844d15880e101468a4c1780da019c60b8c12a15701b485590b1a162101c859c4051c5d42c6712840f1c4542be0e482e697ef429c5fb50ad84fe3c4a855c06d00ce314462b840318a942a63c481f2a14f00ac00e86cb0d920f2a852cd95080a36426cecd9b080a3672850c6c91e811a9e35382e485eb0bd43754c198a52204260bcc190806305a788c07f1e21361e06580bf0345354e7118ca388023862613c02b003a361a1c8c1510721208e4118d53029e32ba411c1510296328a406cc27081e236c26883fb07b201b42ac8bf9104620346f44dab8baa1bf263ac4550c75309e1ec8c270a8e14ec4564c2780da236c0338c6507f6309a601c6570146125246dc4d107b2100c60186f111b530fe0d4907c98071c441fe840508060fec0338c0318c2309e1ec8558981b0db42234c0b89e61452601c02b003a0fec60186150795300e1fd90a1119d20860358067187e017463a8dab05062082600cc01181a2ffc0a68c0a98033004601814f184d30060a8814b1801428e0e485d2a14300ac00e864f0baa0f221c8c0930722043284fd09518a1348e00c80071a45427616188409c27010c03983a50efe1cc2406c8191c26132c327880ca12f06142d148ab8c3622aa84ac405081638526becd7d0125422632a8e9e87b30f646f1861b1c27206426888229bc7187c4054dc79e9a1cbc0f787e69a670da46994dab80da019c63a85e118c9207e7a7829e87b3422484b9095019e032c05f806d00d601a403381a30c3e086c10a860d0c3613ac84d8c6f1a8e378c7208dc71b56384c405827b0fee207c1ec8ef0a1372064405853b102142663bf83a2a12f0c6484ad0891cf9424e05f80cf21233e0c275508f8632068a846c01d0052194c32b81e8a11704343aac7551f3942262999084a10f19540f18fc39f860ba2842c5a11031420e36b8ff29f37033c05f8f9aa1031cd43dc840507c641fe0048072a0fb09ec76b471d8e3a07ca83dc6bf0d86070283cc17902353e2e1b483ff07c53e060d48f6d850607ca782c4d31c3f3f343e64e03809e036403d4d718f5a1f0a6a7ce9107e5352e25e83f299df034c06281a299db1204671c37508b9338613e874a99bb15b476441318abe04c266ac06102de1d3a662c3830d8932fe2b78e709233178404188dd835e3b5a46cc4b90c660e0c22f48d5923223bc083896e919b01a478248c5824a159233dc67b11671b8c38648a58dc20c4437b48a3873222762d685cc91330e542e648978b9e1a8e35186ec912705d480c45118d5214442e8488988aa124a443c5ab0b9921c62dc82370c79217616882ec90ab19742d8862684e3195c0518270908700847c5483980ae02b2417ce1f18b61004714481b987237442008dd2902737246ea86251bb920260e185ce9007200c3084807810a022432a81e304e5200e0428089055a075c136480183ae0bba308c611101116162c280728c2320043088803100e0b24409882f20ea22cc4218085010e206c4498085010e023c0928ca0905f032405e808b010a20bc46c864909263374248482f9086089c83a88b3010a021c19281251037057c41748139002184442188070592228c409881b1072415446c48418db216c435748398116022432486410b5216fc35786d911a9206e045808709de13cc2bc88b2902720043088803019202f4409881b0c3a13a241ac253197d206e40188010c22210c40988c51036187446e481b9126228c0458031003e0224267881b11b2130c46683cd0736386240dc2271be1204e44988a3118a032405e8031003e217444346118c22204a40bc4cd0d19184683b80c9018e18442cb8803106a205c2bf881a906b021c6b88f6d102d203e268868c8c231c5c401808b010e41d436e86f70a6615dc2bc857d0d8618444078839106a2104415c4cf0b41) (ReplayFast.packedGroup 6 0x3582066c3fb019a3e4c00e41ed8ade05020d2c2f11ffd03d60a8814b195103360658c1b019a0f6441240cd819a032c20386f0819b033460c80ca819b032c06683d71021033603380cd0fee30d41fd80f500ce30d440c8c6e81eb059c06780bf09d63e6c3448820819b361c00ec067003a01a460e80cb1836007403380cb019a3154855853300d630e4036806918b2236c07a885b0e161c2462d83090bc21b042ff88b881eb0f64461806700d2307403582f518710336033801d17ae205202ec0cf017e121c272401d915a00fc7ce8731019a03d40f6805d115a032c20280691a7203c41fd90a71dba1cf401f802b003a0e441e383c90a1a17540d2810c8723119c23f8481199e024c0d2c149034a0dc61b186fc80bb22b4065840500d234e4078806b1bae1cc476e872f007e0fec02e802b003a38ac041836d209a42dc6db8df1184e175c28683c9021a043c0a482df2172423424841ed9822033207ac1ed115a01a43fb872f0ebe1cc40658405007e01ac02e8d951a72375c78b816701e2044c1e983d701ea1c7a0f6c8ad00d20fec398873d0196101401f8407019e02fc2728467090e0dc40f6857d21090dc668d90bb192907b645687f70e5e1d7c06580f103da36641abc16f0a5a044a0f6c8ad01e21cbc3af8731007e032c035805d0fe63c5c0b383d30a5a0f5c38f8ddb01eb07b43f340cd819610040358dd1080a386439b87a30e5e1f9477483fb019e033405f806d00ce00a42758f9b0d121a7c4178dff0952178413e829f1e2619ac12590411bd5032e1fd80cf017e01b43b3837117de032c84a90911c45032e3b3837100da0fec456803f01ea01a469b83911c4601ac6e9806700ba00a41ab8e2702de12740658e0104f63c6c39787e7010201f403f8ded199635ac11082611ff9032e1b88767115a01a40368d3701e20fec01f80f509f6032c05f835f0342052434a850d21151a56015801d0796185c2a8435786e201b41fd8767115a00fc07a83911c4615f4406869500da38040c2835f06ae219a34ac767115a01b41b883fb007e03d41c88e2300d6374c0c2827b1e361cdc3d183530e16400c714439180da033c06580bf072213ac7cd8ccb0d121a7c7148f9d1c0209f439887370e7a1e8c150834f1b0113ee3b3806d06e22fbc1fd90932161131e23c8e69098b3f041e344459f063b4a1c8d0a7019e3f521c5c25301210dc66c380f485f305bc08842f38a661bc20c3c21505d903d603680f51b22061c10d8d8c830f22b403680f500d636146c887670196009c78d827b0e5e3c940c3814905e632bc4119043027e362418e900a85e722b43b380f500da36440c3814900d6361478d87370f4609ec05f801d014a092c1a9829c832b1c3c37e418780da01a468e80f100d6361478d872f0e621ca476e873d007e0fec086850d030e36840ca8d9b07260e2c0498caf042a35fc82680830ffa11f46cf419580da00ac00e83c708ce121c0498cae830f01ac0368d8507f602fc015801d005213042058d9d184e0f1c1e58d7f08ce17240d48093039a32bc125824d014a36247fe815a81eb22b43b3803f07f601b403580690722061c26382f3016a02dc0b38d371a52350c698840b081e30ac78d8d3d1a8a1cbc39887350e721bd47748edd0e521dec3e9819506e21434086801501ea07c417c882486e301a4036806b1a5200ac00e8c27078e0f2c69084670b9206a426b829b03990bce3b388ad007e0fec036806b00d20bcc6f08d4301e23c6c39787310ebe3b743f9810d17da14342a98e4085e71d9c456803f185642d20c3c3910ece22b406580bf00da01ac013801d029205440a581871bc233646bb80a5027e092c18e82f31e32097c6df8df71e9a06a413f8f6485e7009c065813f063a01b40358de117c63c6c3978f25208640246fb4187915a05440a4876700da02fc035806900ba00742058bd905e634dc6948c971a7a029c05284810496086c6a08d3117c6020c24c8f1b0e5e1cdc3f387a3030e0a72179c0270292032c456876708162f6409f815100da02fc035801d05e6374c65d8ddf014e0294245832b04363c72179c167115a03c40a480270ece102c5ec814b02a200fc036805d098a332c10d8be31e361cbc398875f20861fcc660808105e642dc3f384fb088a16d41b844c587221d9c45684c5098f086c41644c5898a2f8c05f801d014e032c0138141081601b4240856f1c76167424e87ff17bd13165f180bf003a029c05286570196009c09f806d07f6123485386fd17ea2f7c262849f0932131c71f869511812fd60408083065637d25f1c06d004e09ec13f90431bcd2f7e0b3803f00ba3bba5ecc14b029201b405f806b00d2017400e88231abe35ac68b8d73014e059c2408d750436020c24c8d651e3609ec766482d872201b471188199856206240ac3fb21250e463b388ad007e0fec06780bf09ca13ac23388151f060fec03680690d92429c5f18bf517be0584078815107220e644164815819e02fc1fd84eb09ca01b42438f830d961b1c5fa840d0aa22fe23b3c06700da01a460f88ad18a220546c38c3102ce03c408987630ef20fec5ec8c631856063c0a481510ece301a615c59d10191d9e033806d00d2307c0b380f102261d9c3d18e9700d630ec05f805d003a02941258c2b188a42f412f84d1098e312c3ff827b017530ae033806d00d2)) (q (ReplayFast.packedGroup 6 0xa6c5054b799cbe3cec5bc507997aa0a6c50b4ac195662abc5498ac10afe398a826d0a10e1e3e667cc8522892b125424950478926037c2754f1d866a403c78e8617179228448128b0aa0831b4c36a8aa4a07f03542cb5037821a3b7c0c74d6d9562397c5464ba196b235b45d0500f8d9219346f4500b877a40261ba845e9fd31b2416c85bd0d893f865e48b7f16ba3f762218f669f7b133c3464f9b8a66148a6b6c6d31ad93e6630c855884b70a6c12d4f9584b202340af4f9386b206140ad4e3b853638ea7bfc4cf011e11ca347c29b0d1d3dee26786909edb07247f84919899e24627b2c37508c53cfe7d48ac09e67048c2b44deb8e1e37aa78ec2f30a453c5e36986ec9a0713e436d8d0285530aa41104f1390ae2942771c1c90ba139b65598d9f14153936197828b048538ee0c583588ba338ec2e84e3f8a66147a71dc3870a4135663288d589c2b01642904c97992e090a4ebce5b0392275a6ffc39b18152c961cd83991649325e2de8c969beb01641e5484d856209c212dc35904b605441734029889e04ec42685750d7e1b0c75485d905161204121815d1bea00a44494df79572367c5084df58136057a353c1070d4d37be0c283589bd71b743864de783920b8a6f0c1c91cd9377e02a80ac9b9f07248334d9f83923ea2662c3811989367609185748c27184c1e349bd8a7a26f26cdc29504dd36662d68844984b30942ec4d8d895a12e43504d89811a09d26c3c4f11b0b0e6c28a4d8186f612d422f4d7f83b609ba60dc375183535de16184f90d5d270e29c89c29443396c5104d7582f605026b9c01d10f135b629f86ea9acb17fc3104d618dbe17fa6afc18b1321346e0c58d1a892b119425684949ab31b2c6f44d4b96da2f1c29d8bac9a931b2c74f4d47877e14826a2c53d1cb5350e2a38e5a9a830b148414d3f80663b2269ec3b71805137e26f80d6805700ac69e4bcd8c122f3269ec0cf08c934d6389870c9a631b2474f4d2d820e3a8a42dc85b0c5934a637185fe9a4b150c2a28b589a47180c5b74d2182f203e40a04d1d81d213aa68dc57f0b45289672d8a249a2f150c37846a78d4e1bb2681c5ab019505560c5815499bb1c443504cc18316168a65dd03718ad32d63638fe0995f13c47cc4ca98d8e3fa2652c2231bf51bbe36986ee99370f6c2f24c9783621762305c5ff0c160fc264ac2ad04e9316e20e83f09897041c7714c45876e176261dc059092930d60838c9c9863041c28b4c2b878207942ec4c2782e2035a29bc9510a6e25ea612c5a90c59308e0c285a69837076c2ec4c198316304626885a6980f150429a8ae697f3041c0c58cf497eb15042a18535168d2fbe2a0853512992fb6083851897c725dc5efc53d12d52f6e30e8820834305c40d042af855e09d25ecc5410a8629025ebc543123924660c585a691b709e448c48d780b23292465c0631e6520be026882e919301f467048c1872a221a45fc49d208d1e4e13c87929173127c7bd4743810a1d0a1ecc64b07b122b6079909a9157011c70a413182da04c244bc0df201d2246143903e911f01146b6488b894a3cfa438c03d1c991d9e24c876683db05f40f643d781ba0f5a434c0452175219e325887090c305cc08d483f81f241e241ec3131f4920c63238f7e8fff05f43ff467b8e2219ea0dbc289036d18ae41e886101510c9619286450c56191c46588310c9620fc0e4807d0102096441f486588c2117c28083750a41218601180250486035422f485f8bc21c7242dc6a90ad1213e09d8576909b04ec424c5750d860cba41ec0c3018a090c01b845e864b18ac418807d01020c9446b883d0c9a0f3c4644325906218ac19280830102182444688478b6218b2192c3251092119c32c8083010218b42d88846909712ec6d248498caa19446e788ca907b235c328883c906f072444b462b906218ac1928def106d20ee1cd8474906f01f404088bf0c96191c41b83cf116d20ce09d878c8c570c943158dcf106637bc45b48338caa37bc41b462b81060204315808300fa020412b868b08e50c96041807d01020c9432386550c9a194c4478891106618b435582570536219482a8848864b212c03e80811116195c32786491076232c4648257053621a403f8083010218b43558325066a2182425cfdd109a192c32b884a909b20cc3248dcf1079212e6e7888e90930cd442f48319062212a423c605111920c6041807d08e6216c4278831108e133c42448319062216c427868b01060204324862b1099212e42386530c92212a418c831109e216e322864d109721346e7884a906320c4426885b111a373c302884a90b720c4426808310a920c603e80810c96095c418482f8a26043a416cee500e50f9e1b483e6904312e414686370d0d1c76691871c90330e6c81440f581ea32d46ac4815865e0974754480d807a3ef23ffc10119b91d0e03380d90e851ff621a8e028fef0364681478d8a0215d23b3c36b08d2111a34ac5ef1a9513ee32485c308a618ea1ecc23b04dd0f5e12f83d380ae0292066c053086201ea065c2c30d5d01762f08f6c803b033c05f806b00d20fec45680cb003a03341e983d7080e00fc20084051a5a34fc6a3805d0436326c69a84e51f36119c6a485e1042a349470a878d1f010f5e0348067184a100c61188ab0a4a2f6a1c5c15107150f4e7ca801c8723055c05342f5808a) (ReplayFast.packedGroup 6 0xa683c80288c57196c2be8dea8c0312fc2cb45b781a613a22c1c57f1305159e21e8eca89ef3b743da44f58a7625aa231c8810883015c0af42978886397c2b386a90afa189c32d8dea82131974347402b852e02ea014c61708c600a4015861509ea04245228a4b14be29942678bd70c550426231802b0052185427a8583068616dc2a1844109ee04222dbca1d1a8a291a2c1c46309ea041452444f5866a13d227bc4cf0c5513d623180290056185409d84f50b060d0c2db860109ee2bd458084cf0a6a18aa27bc029005604ec231861509ea160c1a185b70c02213c267862b0a6a13dc503462b8276169c2d081850afa0574424862b0aed213e27b89f68c032f545c38ac3175e0b0c29a84f1108214545e983931a4516de4ff8afd09ee2e722c1c4f50056185409d8a11161613dc5e44547896e117a27bc29b1f2513d6015834308c600a430c80cf09ea11cc72d8a6914da299c1c98eac89eb11cc72d8a6a88e704ec0ad818506a511c62668e548883396c513438d8afa16821c4c65b0e19041644a8a4c8057186401540cb9f52012c16180cb0b6e398c3578e5f02da16d40798a72805700a40158463101604145228a4114963d6452b4105805600a423183431016041451081091eb2396c50c41099cb6286a082c02b08c60d0c4058e5b143900ae1a18029063a05242318389005611cc0828b5315662edc45788b114162dec2a083930996145428c8ead0b4e168423884f509ee04240b484410b2218043ef410588c605242a380cf09e60c7428b8c0b020a04241c9838d150e221444189f516da398c72f8583025a1dbc300c723038a3ea22a3c4f313ee2e145948a93058621045c18601170e392419a8e5515e911ce2a184730a8e396c2a18a7b0726234c28a454788e613cc2a1831d1816396c1ce8393071a214c4288a83139a145c72f8e63020a160c096876f1cae071439144738a86396c4e78a751d862a3c3008a9109a2395419a8a68805700ac5bf8b5d109e2ecc5e388730726398c58983978afa19ea015c8db0a8a34940158b1f169227ac43b887b08860b0c36a84f31b760b941718e630d5e03cc08481c502da16d4539438988c62a342a38aa1171e2ce45cd889f13fe22845b982c30996110c2388473072e0e2417282e3038a094442d80f3186e22b22a3ca8913a2151c6558a7693a3396c53b89d109963b0c54e8601066a2a7c72a8a6a95132a246a18b18951b2e546558a9894e704b4776872691b7396c5468a7d1eb22ac2440c15b02be036c0544879819e1bc243ac6d50da22a72439cab91786213c84e8bc6909f2ecc2798b949017202c5208a5f0a82292a405c80b17b2151c519480b94721514524402b9532151453e4029a14200ac38180288c07178483e40298ca600a44274495810a022c05e80c920c100ae01583b7092a0074405449587620f0483b90a108c63c7437f80330a163fa2067c873019d0d16043802f1c9902fe0748ec4805718648508713201e194c231802b092a16ec1a185d90636080c1088603068600d408e85bb08c615448508713201e194c3648345068e1bfc3818701192e29bc19486c506fe0e04249848d013613ac24b8873017d180e1a18035023a16ec231855121421c4c80786530d920d141a386ff0e061c0464b8a6f06521b141bf83810926123404d84eb092e033c05fce331c6a34ec7128dd91c0e37cc716816f11b500ae05f802a892b428437f8653092a180c04280a11fd23c72439cbf517c521ae79d8984819f2e8429b8b948057033c01584eb0919180e35f86c30a16176409b8ea888c7118c7cc86c914e5118e7cc860307860ee41d983bd08c60b3483b82ed03aa3c7400e886b110221e443a84431ca221ca231cf99077a0ee4301900f070e118c7ee8343211a41bc7894fdd94a6290c52d8a5d1fba28e2846d08d0a8e14ec528508d948214f451a4f998c2e3e62842c461210712dc25c8deaa0f30b340ef82eca0df287c3754f1394c6295c7898a44a09b16c432e8628a0832b0452f4a1f8daa1b4c50f500b8ab214726d5c5590a452de629d8914962f245c578c53d1229215e537856982ea056a231c56908c6180e28088330276164c805857888c715a43648a730c06118c2b483bd201e0ee41a183350ab2138c16f8af110ae0c6c58b8af5099e38ba231c5690d92118c539c70f1b55118e2b483b907660ef480786030ab2118c5398a8b8a7a151c4a6446386860b7c1a7831b0ab2118c7168a8b14e70d3c28f84ef16f20d1c5394a8b8dd61b543698aab1516110c55146038ad20ef41dc8387201e180c1a18b1317422b027f0c0bd018e068c8374f1d85b600e45dcc1371c992e864a8853f12f52c5682086ec96273f845d942db85b20b6c01c4ac1a0821baa4c0c6ab0c51180e5d08bc68ad33ee430b85211302180c2be83431e3a403c2778183066a15a442b8b15160a398c57a456994de048c2b449818c061c0c85046038a42185c30145698ad22404812898c8ad33cec2b489810886257a301c347068a413435d83350d7e13bc1a18f1d201e2ee456082c305c6070c29185d90ab21be4301870d0d0e03140d1815b02462de458a884116252ee61a18335209a3c745dc885790ae14f449d4bb9a01e1bc429e8983204a23fa539c12314df056c0af80db0345215e72d8a6f14d229b442b8a7296f30d4483c8b791772)))) (q (q (q (ReplayFast.packedGroup 6 0x15044ff49d785ae00e24eac4b109c9274e0318d0a921f243c53749cb90ba0bb4167803892d7028c24844f597de13d2487c17702b522f6265890e909314242ba43338b72192c11d863d066604ec3858848866722f4199490f8726150471e48bd8c9608ec05181db04e50cce11d85b90c96190431e84b918361172198c331066515162a2853913cd22d66928b350a7e2e32427c223109d220e129880c90a71a2c395484f887a18b2420c4691e091b3e1b983f48d570c4c78345d1941a0ba2082c39b0209172e32e8c9a8a7b3cdc26b42c3975a361c5c2410587322ca2065c39b07322c72014c105019600a44c840cb820a032c01482c3179e172c29e8ba68b970b0c0828029174e00a40658105058623445e743458a7a25f2161c2c300520414377897c85870cd416142e38afe25ac79d42c3820a032c0148a1505c62a1c5da8a61175613e416142e390a6041608282c1059a0b8c1a28a5b1bce283a1a2c2e3020a1b0c42083450a6614741c385cb0d56240a2e5c10505c60b3448b4345868a21042d682e3020a1b0c7718902868b041416682e3068a0b4c45a42e3820a1b0c4208e3f020a172c36785d105a60b044eb82e28ba31b3c2e580cb142e210408286c30ba11b3e2e58105059a032c53182d314491aae0e490288b9721041a285ad020a0b4c36185cb1dc6220c29e88fe8b97041416982cd068a287c58b86eb068b032c1a285ad020a0b4c35589d9140e1b6c2e58d771415172e42086c3106604ec2bc85930b951aae1a288410b5a04143618ee28b9714840af848110c90d1608282cd121d041608285cb06862c52082c0cb0b9604141a18df6820b0414355884f162d04162e589d5068a032c4e58a5b117a1b3c08249cb8b96272c06583432081272e2d6880905d922de1d785208d9f286c17646ab8b96032c52f85cb0196210417688c313aa0d1450d45cb8d9e172c45b853d0d56280c6cf834315551b3e2e588b70a7a1aac42088ff0a66072436790288efb1f4c3be48b78de2172a441c8d11cb6274a355c5cb0d56213c57846ab8686172c427906e8ba307242e843898afa0e222e8c2e30d5617422e5c3430b951b3e1c385228b9722dc065884f121e172c09188828b97157436789cb0392281c27c85ca8d9f1aa42d686cf1759272e2ae8fa91395220e065884f116e243c1978223144616b483381c913b2220c5034a2394e6285a487c0cb123922de1a180cb109e288c487813b116d243e42080cb121e39b2511c8410196295c09d890f8d9614044198709121d286e0ee81d1141a3964290851f14330eb42ac4a0d83a2077401c48738afa10f42b14841820a00a44398841172222545cf4873908200a408288730686150c72d88d1154d21ce65583431535210608280cb00522e5c19a80290196214c5308a15179e21cc5da84f305872c441a18abd204a0b0c5e88841179921ce2398b1090a700a40658bc110e62ed45d582cd1e76048c42949f99e6e134a45bce6d14ad22863df873a8d9f172c2d68f3b176d172e53688b6820b0cd436785cb0196216c4508105068622545008d9f1549041636785cb0196216c08288a0916b396c51148a181962f1c5d28a5f11420d0c55c48a189e216b4536485b972a3c5c5c545cb90b6345c42d86cf0196228445a85cb0a6a2eb450381c92052144c17345cb819622d41a18e6d13f2302c2d685cb1e7d27e673684f313f23ea453681c9140d27e655789cb0afe25ae091896a916b294452b8bd70afe168c457d02b030a21ae091815a90b7032c367885b0de214f45238b8d1b9e27e242dc9ff149607241a18fa915411b3e367885b10d60d0c56088778a7225ea435c6cf0196266242dc96d0d9f21cc36680cb10d61c4470586cf068621dc42d812320b6283479d892490ef263c4b489850a6a37fa367c87301960d0c4bb8bdf0d9e048c72d88b48d9f2f7c16686cd0d9e21da435c8af10e6032c42b8d1710d5283644a8aa290d7048c435898e93972abc45bcf3b156522d654b8f3b152922be49c88fd204a25d244fc4b10b2d032e19a8343113e22bc01489cb16fa2ef445b88b502920c7455a88a11762286c52c8b9f05860b9427c86db0195282618782ea939722bc014889f160e283450c9025177d227e19a80291396286444f49cb939622bc5848a0f204a2f124e5c335139527560198bb89397215c5438123068622bc54489cb145e27540e48fa905c61ab46b649d594a60a5c52149cb8b5a272c50489d511062802517ca19145e409455b8d9f14b928be2d68a7116062bfc4418a2e9513215c1948fec950f0cd44504a7383923e52536c2c31ed129a62a08ec694cb14d46c34a27899e169a50cc64f1969243e8288e4c915f0cd430f88af0e1e1b1c37e864f068600a44878a27143224244ce81c91f52373c55f4a19a04a2914268868d0cb637ac50c838c948b409447d4a27921e00a449f88f91443072450ec2e30d56173a487c8af0e1e1b1c37e864f1436246c487902511ed286e1668fec943314ec47f49d18b5a18a24e7c57d12d7425c0ad48db896e165a469c4b9198a119226fc4db09bd142e01b850a916304ec83548af8052227a450c13b10ad227e38786c70c36221632c86fc91070b0c27c8f6890ef3934197803310ed21ee1bf83f890ef00dc285905289eb13d44a548738276216e16688539d520bb2427c18705d5) (ReplayFast.packedGroup 6 0x641b4846708ea321a686c27d0d16126c337447584fa1a2c24d8dc70a8e15bc3118c7902d631dc23a8c7f0bc219ac6c581f288eb0c148404013802609f4345849b00ca34341b6836908e9425e641827d080a217c848cc7f211b0824642508182c6047a83ed00118f141e61bc8038a0df087c642506b8bc20da425483eaa0d317b48345061882e1a52637c09902c131866378c61080a38f2637c3fd080231ba650c651056209ba402cca1100923de47e88df020e23da828c49b0b3e100c26c504180b20f3281bc46917b218943e587c108912f662348bd89c3f103c70f84d8a0473cdc26a5011802e0f8a807c38108ba0b743624f3981fe04fa672c023006e0f2a559c653156503d607a8ce495670ef45594d4d810a022479c49d1844e2742401cfbf100532b604280891a99125606480c720ea165a1dbc653092a0edc5594823904632b2804c14d031d3efe04480871f7d400e7f1821909210b7601b803505b934561de8d15162135162bc8d450ae53fa6044808b098516f611d83d904e60b9606e80a6858f16f40e98b1084df075c1374103858e040c1724fdf8c1e3a3a7eec999099e25a27e5c0e100a124364868923020e2382527ca4f09a228d27ddc56f1d093d3e7a782a0822b03c408a41f5835207d27d1c7b30fa93c4e78989929f331a8c2e64f959eee2eba7c9c27b03e53e1e5978107136d3da63d987a89eb7121c6c94d7d975e11ac6be4f598e7a024a7a4c46b1e093cfe36386cb0d9a2ce45208f2b820e26ea791c91d0392267a790c121006607fa5d0c04d17413c7633e863c9b37394c1a882231b353c4e30689990dda1b4c4bd430186021b1277dc6cb14370c240bf8a1b02353bd60118f489dc703840ce4ecb8cfa37aa763c4bf096e356a60fc05f00c2019460f4ea980be09e405d429d853a3d326b8c0f102ce40da6a8c36b089235c41d24aaf809e2aba546c5bf151932867548d51194116be129801900121e1c39e8729115607342d7838f0b993b1618680708ce719cc6ad4ead81120a3455e4ea982a23282748ceaf0486298c41881e890bf12a442f4d438a522bd2678c28d049133ae25783f6866f0cdc6a14cad995a3222672cc8f19d6053467a4cad99e205346724ca1995a052c6504d51829e3542736c0310791395e01e80909c7f03dc0894dff81ee04ba6fbd0530481379e25b856f19c537962ae858c9bc726cc46889ba9b8f12dc6714db18aba05026c7d0531d5d0a767a7829c8827104c6234d8d86da12841f24d77807a01ca6b9c4ad201135b609f8d2f804234ba6a2c17d027d350e0c0811e993f020403f8c9e9a7f1db43bb4d2f806a0f22692c037006a0b741bc4d23810209e41268ed09a171ec43a24cd38c3e380a3b2c0e10ec932d607081a29937047c08e80c1004201ea64bc4b506f60fe261bc01300323b5a617c93b031623a2615c4031b1d306e1ba85469023191c4084671895619c25fac65104dd2f8e22a8578903f207c0394be180b23e1c0f44bd9893213525ebc05903d12f5635f85750af20e0c2a34bd3896e11725e8c649195128261658a088cef363433b863a979f138479149c383be0c2a4dfc9c3137d0c2e1858070979b12747684bc780b2297a5e2c55f1ab92f0e13d871c846b08f411a8028978305c404380e91df52efe0b8813e977b017c7ad47a5853e13543e987a49773298c7574bb7807e03cc0a5812f154e01ca5dac16f0a4e29725d9c4a71f152ec624d85291f150a26044828901ad2ebe250836d07c52eb62098c3c848b03cc0b2812e837f091412081bf0c752eae2cd8ba782d2063a5d2c03f20212e861b483ff114f144c1d1482581be12b423e80a7004a1172408c5b90c791bbe33a863c8a632044298801d1bc514c645386ef104913f607884fd0a612e3e21e863a971b10b42ac4b8b8c6e117a5c1c1251e7514be278852e91873c8403948a79186229a5bdcdd30a5a376a461cb7b11861b4c5bd86ed11852dfe216852096f7187c6b94b1f8a5a001217bc2c905ed226e325889a871701141c54b1784fa400a546c64515192c560518cd29627195c6154b118ca63e8a3a1c1830e852226324888895871c3c5614b0980c6371a581c0611de92bfe13f8fde95eb059c52e4af188161fce0218072800b42042028e970fe6005c0029022854b0acc15280d695871b747e54ac1852a1a4255fc65b0d192af60748f2a86ab0a6c1aa4ab9867a0cec06b4ab780ae056255ac63d036e17fa559c0850116124a558ce330a5a3892557c0d901512aae52f8578954f1db439848cb808a232a507c3c3141d2a8e28085051d91290e5218038953f030c5f04a9d82e23b2254dc2d71d912a660ba8158945f079c5174a97844e095254ac24d06a12a461d985030a412a36339863c906b379441a8db0951734fc1204a899be6381c1278cd094bf022c52f484982722122543c285048929ce142824094e301246974a6d8362091a531c2cd05d529860bd8ec894bf0dd401c4a5d81e2044a52dc28b04912966312822e87030e0422e4a57982a0c22529c4bb07e529468528c2e948f142409c8a471497151c2bc4a478ae615d422f81391d2104d609a8574948704dc42b4a2f942a0baa512c03f00e5288e5458ba094370c2450bc0fd0d8919e632086790481285616782d10071283e1d989ca93af0b544eb4a0380ae3eea4ecc9f51422)) (q (ReplayFast.packedGroup 6 0x17742f18131175e0c7c2955081835e125c07c8c790162008402e85e10f1e23743de816d212e32441b684b719153de617d8c81092e031412e8c7f01f231e4058802d095e1e442588c89192632442f0816d11b90bee17d8c8505fa420217dc49704ba31fc03180f918f201fc058802101761d3c3a587511dda3b6c3db87c705f6324c85884b5095a322464685e11ef2425e24b80c507ca1fc484b50b181f231e403f80b1092e097463f806301763bb43a887c705f6324c3a587b7018a03bc010803319162c7c124831d0262324425d84b1191232342f0836d1ec20f9484bcbff07f601ea58fcc8b1926125c03f80b100c61d443e3874b0e661edc3a787e10c4620c440a855f192212ec2588c89191a17841b6866b07ca13342244815892e00d4010844d08960db41b584671912321c1e483fb083242d217dc49701de00cc25e84bf097232246488c8b0abe04c41b682fa8e0b11341b687048e8f15d42324705a18232222fec63305ff1c14362425d85fe09722fcc5f90bfa1b1217dc44d063a42c213fd03b212d09760f7811e816309dc12e8c93006602c413f85f103fd09fe17d80b084bb42ec05840b9880a433a058c27701de00d40108027005a00cc0f78c7f050609ec13f8c931906320405890ab17fe097418e82db065631e405c8243102a0a9c63e870b0d0e32443a3850908ca322c7a68aa702611d1e5ee9068817331fc1418c9301720ace3858c90817331fc13f8c810506324c31b8c8b0c4609741958c79063a09ec64181ef005a09dc05890ab17fe02e407780350abe04c43b787730e661f1c226800906da322434a83fb00e5097663f827b190607bc0168277016242ac5ff8027112231ec06b8747191a09fc6408283192602e401a803317ba092475782b3069a0b5c38590130cfa324407e90c118ee2c7c64440b198fe0a0c64984b9191612f4644836d097e324413f8c8104f6320c05980b104ee03bc01986810486092412e831d065631f463c81a902621dbc3918041219d1d1e1418c9303de12cc3a350138e0e18d43624e758e1a1ae431d4c4782de05b463b8c7901f229660f7811a93a705a473a47f5893e12a42528c8d1912322c04587f4905b0a0452c41efa19e07bc4168c8d13a63224069840f0816430a45fc4231d1d07be4168c8d03de127462341ef905a32340b1817f02f6060c63b9013192207bc647852702261da43f188be83df07bc5ff89d31912108c06980c107e24356012807a83df43540ba8c7b105a32340f7908d18fe058c0c18075192209ec2ce80770e6a1dec862c351032507be2ed89d3191207bc5ff842513a6322406983f683df435c8468c7f03de436486250d78bb6274c64480d321ae1e0464350d78086435a4e9c9d302fe31da86dc3fd0335274e4e9852d188f060c64849d3905a32340ba8c7b09360014867482da19e423463f806302c605fc0bd818318ee31e48098c9100fe20b44e98c8921b6321410d8c471906321c13d80431ddd436e25584a31926437464549d382f631e403f8183192205fc63b9013211a31fc0b184a70a5a0d5c4e98e9719061cd47a690da905b0fec214841d190e3224021882d06ad43761bd8694a1b7084463e50d99dca01da86bd08d18fe018c0b18eef21ab01fc0bd8c78a1a7414c12450d1991e369464450c582fe05ec8628c7687cf0f9c64350cfa0de2ffa866c20918fd432e1be8520a193106c74750c7886613aa103c20717fd42ee13e90baa18b3bac63c50c3991e369464350c1897a0fe285fc0e71e1142f624c836b089142ee1028c82840f081c64250b999063a9610d8c8499f71a2c13b828f051631fc640909b18fa42b47528474942f03ec50b429d84f2093414e8cfb045942de29690a49ceb127473a50b580ee2ffa858c62304911fa63f48c7ca157019c07180d68e8f09ec13f8c830e8e3202853d02120fb126c24c849f1912322c64990278bde325a790c41d07b9336e1bd8e66919b03e408d47bb835209ec24d8065018a12fc25c8c911916020c3dd8c7b02d216743f387c9119a0ff40668c86919b126c26980cd204d1eee041849b00ca161c46687bb0f6e3b6c3a581f102de05b41788c7719b631e2009c58700ca320c02080730e5e3ba40098c7f04f606a476781f119260bc425f84b91922322c824816f02da41f463b40138b0e320c02080730e721f4c39787b30026176c84b8c93097e12e46488c8b175e14b463b83051e41004e24b8f61191612e4649868b00261362852c12118ed23361b684a1175e0f944668c930bc2082c63f48cda14a429c63b81731199429e294852d191e324473f84391d0a3ee42a948cd81c20a4c46650a581a612fc64885250a5a323c63b8439023642860108e9a8b0f101420183fd17fe323c73f8c8688eb093414f42ff85fe3212009c40509521fc47b083e90026322c2c3847519210bee17d8c848cd30c9c062828b04ba205415f86230d021a243348c9291bb020446e509d990241e67ff8c788adb01645ee816302d2059c0b28c9118ee31e42588069010e03e42cb90010e1215b418181b520f1426e7678d0c9ef3006402e4ecf8506101442f4d7388f235ca726c56f1d4d362e13d80631dae1d3c76781a7035e1f841258c810cd63ff47578623064e3932686cbff0fd3084c6424585800600442c24475893634343f487e50f6e1f241f28f7906ce) (ReplayFast.packedGroup 6 0x322c2b785fd08c9009e0138c9304920aca013c0111912081c63f85e10492324409e811704ba31dc0588027005a08340b38c7b20de35e413f8bfe827b045c1038c7f0022322409e829319261784143828b1906320467d90ad191a1e3c3de904b20d6322c7348c86827b161c03a8c79049232442b78c8b0aba045c1038c7f002232242f08f710c4a0a2c64041178022322412e8c77040e31fc1248c9100ea31e4013802d022e059c63d906f0e162ffc649813d1af209fe7678c8c827b030c06a8e85067604e40d04117840e31fc0088c89022e0a1c1458293190632046498081035e180a08bc117027a09fc649411784ba31dc08b82f10022322403080b10e961ccc19b820718fe01d463c825d18ee0184058803311ba3b5c64081a906563ff47ff8c7d2066092c1a78ed119050cde1ed85e2822f09246488117040e31fc0088c890162178477b827f802232241038c7f0bc2196c1248c9100ea31e401a8081010622346408c8b096e15bc23286391a51081e14782070022322412e8c77066e092464880b101de00cc2c8852b02ce31ec13f80c50492324403a8c79020203fc01981ef17ba1c2436285eb03fe0ce40d1427f802232243858c93004e00b413f45f9896e3eea2c8c249192201d463c81ef0106322c25b856f0b2d14ae0308b030ea23d2c17887bd001207fc2ed87f0866f0924648807518f204040088c8904ba31dc03080b1006a009c01681ef191a35e42588c7b01ae059c0728bff0b2e15742b78c8b01060db43a48f4b0f82010c0208447190e31f423388d6863f3ffc38988b284930924848413d80ea31e401a80330102020c640813d19150bee31b8cf085431784106424984ba31dc0b78011191214b403a8c79016200d4019820d0bc2324c150808101063204645828d027b12e431b8249027a1192150c25d18ee02c40b78011191214b40778ef8841b36d461b83ea822f1c2c649407580ea324c12e8c7702d601fc0088c8900c202c408b87510f7a083425c84bf0966322c6488c8d06da14b405c83e2841b097463b816b016201fc03081170ea21f8c03a8c930e1632440088c8904ba31dc2968075192605ac01a8bdd0e0216442ae855f191637f4232411780ea324c0088c89094e0aca03ac011191212a48468c7f04ba31dc0b5807f00c202c43a78edb00ea320c295805d17fe001e0038eee80eb097463b908d18fe32140088c89095205ac058807f00c21d3c76d85e1041a3e0463e401185f600442fa8c7e802341bc5ff82fb0bb6045c178825d18ee00d40088c8502de059c0b58c9118f631e425d835d1ffe32048568ee90e5e0cda008c03504ba31dc08b80b105f6176c2fc906f17fe18cc17881ef190a0044641835b069a018446e8c811ffe31e403f8ed700ea1d3c0d483fb0fc231f433483f0802341bc5ff85f905f6176c0588035002212f41f883fb0b0a01d2008c0b10bf20bec2ed88dd1902045c1788c930542362c008807f069e41e2150cc93006a1a2c18f40119b160a8400890a90f4118ce14588dd190117e62fc907d191917e601a849718b517de80c8c8085f700d41fc825d18ee02c40778497097612d46488c8b02de020c77c84af191a097463b8061092e12ec648816f016212d464580830fce1cbc01a852707ea323c20a8423190e2bc45ff411784ba31dc05880ef006a0bec24b84bb096a3244645816f0106045c2938c8f0bee10841fa45f785f612ec648825d18ee125c0b780b1096a322c04180610e9e3b6c2ed85f503ee31fa17dc03507e20fec17d8e970e6a178e83790b48bbb01cc00381f085f7097463b85e3016e05ac63c80ff02020bec63f85dd083a32322eec5dd190602c401a8bdd07f2176c2fb81f719261e3c34587a70cdd178e12e8c7701de04422eec28704ba31dc05880ef006a009c01681ef17ba035c85580e717fe31ec0b3811116063a5c03f80030e6a31e403980ff02020fec74a42fb84ba31dc01a8bdd02de059c0b58c9118f631e46bd80ff0bf20fe212ec25d05f6161e1498c9285f70bec63f828f04b914ae2f08c3f0fd10cde03b83fb07e10bee01a82fb093e12a46468f2119110bee86782fb01f231e403f80b104ba035401a81ef066e32242f08ef705e2047a19bc3f907e2176c1fd807485f7097406a80c301f231e407e80fb006a009c01681ef02da05946488c7b1b5e41bc1478c9317fe31fc17d8c891d9e323419b8f1e85f72f74295425d81fa03ec01a8bdd05f60974644852b8bd20fe218fcf2119190aae64585db192d09761558c93005a009c0f782fb01ae097463f80f918f202c42f084a90a5631ec0b2831e8a5741bc810858710be2ffa18fc07f1dee0bc47e94131863a04c2155c02d004e07bc17d825d18fe018c07c8c7900fe03f407d80b101de00d40198bdd0e0e1c2c3628c9102da0c7c64584a32092157c05d874f0ea21e747768edb0f8e04c418e852b0492320446e8f730bb60bc4343834d0d120d3c15582a1190514ae31185bf0e090c7e319874685f7097463f82fb190206bc24b806301f231e403f80fd016203bc0f7831f191212ec25a84bd192215ec6458c9302da157c6d486250e9e1d4458f872f1f2e3cd476d87c71ee6205441e905d14a90c7e7bc8c8d04ba31fc17d8c81035e125c03180f918f201fc05880ef2102324c25f84b91922322c0b680b901761d2c76b8eed0f6e))) (q (q (ReplayFast.packedGroup 6 0x15243ea87d70f661de41f180b7031d1e76253859b0a4a0f8c7d1854882ff05fc147834c8f0712b422e4781883a3f623a7c40d11862eaa3a3ce0f1dbe1e5a38ec0f317491c16251901c8cdf01540af46699a3e2eba31cc227209918ce3258ca88c070c5c7f545fd8ca2233a2fbc8a903c6081a2f5c37f07e9178e5278a4c8bbb190413984b919d916463248c748b0f00dc1208247051a13ea2c2c4551f1115b619587fe8a57192c11d82728957202403844758cae09d2232c6d312f1112e256847d08c10f9e04584b720710f46159899912ee14d44c2435b82fa236a19bc2d315350ace159887712d90ace2a18bde855731842058c64854316fc2dc8620853f194432b84e6853b03ac73d42078caa17620fbc71920c907ce3ab810c83e314e46c341ef8ab2147a0f0c64b047619020d2c4550e41049e0f082ec822f00e472c88b6815f195c4b54075852640f2036c17b153101ae1b5901a804f015c52f40118c92356a003d091190a001c13d821b1905001e0038011214e00448378075000e03b40358c8b00da009a035c4a5094601aa03ac011000e030c0f780eb0fea3234649849d056501b625484a700d70acc6494011a122045c63b8007018641bc5ff801103de01d463e81a9015e1cbc39a8f251dd21dec0f882f1190a01ac641829d190201b41a7835d18f6059c0c68ef1029201fc103406da0de2ffc0f7807518fa06a400380c3015e1cbc77481f105e23c940358c83053a32040f9811718ee01b47ff8b0902d631e2057c07518fa41bc7a68bfe80eb0854642406d822e31dc8378bff010201fc0578c8118f20694773406b822e31dc003906f17fe039c63d81671dce3214178835b00d6020403f909c80d7045c63b800701ce31ec0b380eb191a03148378bff00be1f9c777872f008601dc6958c87080a434200ec1111dca3d32003c0071912007403584bb188e3242035c007191242e48468c7f003a045c63b81ef02d631e4043806d02de32446d78c9300d632343459019190209ec03a87370f4611d4642821518f901d60358c8d000e32248378bff15e201dc64383fb1ebd00760358c8d003a001c64490b9211a31fc13d906f17fe01d4643804308162ef42c28083055501d600e8007191242e48468c7f04f641bc5ff805f06e601d43a580831916049c2ed8585035f0fec7474127800e32240418c8b096a1e0203ac007191201d41f8807500d6323400e8007191242e48468c7f097a12d46498c8b0d16020c1fa85db1b1501d68378bff07f63eda035c06b03ee001c644829f024e322c6498007191212bc0f7806d03ee0a8480c8c810c4a423463f81af003a42e413d8011215a1e1c3c78f150f821e9c119866b063a1a2427384670896157409480748543001c64484af003a01b485c908d18fe09ec0f782a111ba17da150c007191207dc14fc5db19d507de003841d1911049e003802780d2322200ec01d004e323200ec01d1922001c644806d093e12646498c8b011636ba013c0071912009c64984a5191601a620e8e8e804f00746488007191201b40138dae803b001c644806d03de127425584a3191a324c64582931df9004e2f79034800f00440f78013016e001a009c01103de004c17890a500d207bc0b38c7b1f8a3212009d08d18fe004c646801d20de2ffc85c827b03ee1e3c3d3806900d6324c38e8401190e0fec00881ef024e31f42b68c7b023631dc0b78c911da61a243374069802207bc003c11b000d00762f0801c800f004c6468007003b01ac6494007800e176c8378bff2172423463f8c770026323413d81ef10be12a4150801d11ba14b46408c9109624062003d0b9211a31fc13d906f17fe017c0348c930bc212a444680071dad01a6009806b1919004e1e890b9211a31fc13d906f17fe07bc7678013080a126c649871d0bb60cdc6408089051a035c0348c7707ce0a7c04187fb17b6322a19bd08d18fe41bc5ff90b91d9e324c1e8801305260cdc1f38c7718da021c63c816d05650f9e0b782b2866f423463f8081093641bc5ff8405217209ec14fc05f0fce1cbc03b429184960a7a144c7e10cdd09fe2028072849306a40208073039a1e0c39b40b989360ff47e44013991231fc05c8c7d0026324c76790ce817309ec0328497002207bc84d8c93097212fc6458c9101060db405c8c470e9e1f9c3a58edb0e5e1edc1f190b705e21774686401384f60a5425c8c8b097e324405c8083092e03540f787bb17fe01040098bbd02d231ea106c5b90bb101ae64290cd1d4a320c642806b18f61a5c0f7806304f6087c10a8bff18fa06a40938f4d05e21cbc7928ee903e60a4c2ed870b053a3244640802f1042322a103d04318f101ae12e8c8f01d21a5c2598207049232043978f25041a31fc148806a84bb03a434b84b3218d09268378bff096601dc2068407190e32242f78780841b07bc77490ad0bb60a4c1ae86870c462bfa103d06f17fe03a434b84b303de2f74044828d1d5a3c24036801d18ee32241068c8f0a5201dc7bb8206841b10cc8494207975e322c41086370bb635cc1f3406b83de01ac2f8828904061a1c6408c7d0c46401209ec37320c1045e0088a588163192c13a40759d9231e2017c1692091009e008802f003e00c40458c8b094232242f7841d1a9d00465ee80350022322403a8c7901fe040401384970952129c2508c931922) (ReplayFast.packedGroup 6 0x22ec73c8dfb1596345e5688d1715b539e6520880b1d8628f2736c8390a41041659c810516c9397648881c912a52ff62988bfc9caf3cac59c45d18a621742729c67d1165390633e86209c7f2b3429c8aca9c73192c37e4e378dba1c3c09a8f8c93031b8c386865b13020c82716ca9d02c1382e19581429ac31b9c1fc4a17942e046a0dbc5bf0c96190c0db8d609bfb154c73e45cb8b62172a6f8cffb02c136d61b483a29b1713e47f94d7f8e260d926bdc57d0cb634d26b9cfe5005133c667882ec9acb126c1f14d558aba04ba6a7c2151f6534ae17686c30a412a5654a8e5288eb028c23a4d1f8a42343636182ea8ca319448324d0b8b7e19f46944cfb8df218ea197c23f065d1ade3258f9f0d6e1b0437e870111351dae2808e5c865b1b141968df685431b8c150867d11661dac2ff4cf38b261e32678c6c30a3d33ae1018d6499bf2d8482a89ec998318ec320828d1bed2f7e1458bde996711ac3f74c27984e053c0a68cf2984f001c0a58cb293b3021c61345458a8a2762047c08f000d32f669a834c99630dcc20c80c507e115ae27c88c48acb15ac25b838087d312a41f444658dd61a942b28464993f126423584d31e6e0252649ce590a4111de1cd84768a1314242838038992338d43458e06991f127c34584d8991b039c1af82be991714e47614c8983c212e444d4aa7848a2a9c63e4c878c96171411c863c979b05bc5e64b8b89722e2a642c07f1f5d320e0bd83291e712f0e2028bc29903030406984ea97e3014c1e64bbf8b86116c32147a7884a3a3a3aac45912d5019e033820181c205d40ce40678246019c070820119be1d54045817501ae0cec65a4755819211642bb85791b5e1afc321420181c2019c04487a708b215dc2bc8daf0d7e164431d864b1de6220208ec2eb05a204720bfcebd05d60b4408e820105de075c0bf420185de075c5f88a630eaa3814100817506be0a1c1a682cb0dca0c223aacbf10eaa298c5df903118ff030c068819c977f333c6828bf10eaa298c16f8df118fe053c6b78bbf01fe0baa63fc24f1a0a011469c80f101221cfc3ab810a82ff1d5402a817f01492fc66828d391b2a1d5453182df05de0bac36186bd17e2333c02a817f03ae02925f8c16701e201140a8810b1dc21d5c39f809104962fc41a8417f8eaa036c6ca8d0501b2315401f8a6305be31fc69c8cd71ade03cc0a5816502163b843ac834f0e6a3c6c0bf8dd698ff036c6ca8d0501b2315401f80c10186059c68280f114c60b7c75e82eb196235bc0a58cbd1dc131f601f8f9c8eab0bbc10b81491a0a0b7c62a803f18fa34e4078875498fb3af48008d0505be00fc0a48d6f01e61d563aa810a97e303c40228bf102161d5c39f8091049e363c6f84c7b810209e43a54c7981d613aa63bca2312b5002671a8db91c5e38940048dd898eb0c3475e4c6b8d86140c2828a0d05d9319624883d30919318e25c8ce298c31fa42ff4c5f8a7613e42bf8ebe98bb05f40a14c5b8afa3302623c67d1ab530fe00f8e6c986f12e422e4c3188ca1bb2081c125020519fe33f8d5a839f073c0ec8038981b13cc6184bff92ee23d4083891c97eb265c4a2818b11e52f7e35e86b70d86434a5eec0fb0239051607f814497b71b2c7054bbd82ca402246dc5bf11b50bde07482f694b3370c52c4bb782ca2eda3a7c0430e9d2ece0408ea88cef191433b478980661e2258fc4a118192c2623490bc8bd71acc2f547a780ce1e9a581c49b21b52b0632b906482ff0c140bf42b5856a2fd2523c525176509160a582448ddf191437746738c8a19ca3d0c07d193d051e0bc81468f1f037c7ad46df81e2355233cc6450cf1182e36f860a8f130084523453797de14da2f0c37321950e4606d8d9286b7036c1c842918ade0d6a0f5c16b1c7d01761278e56801306a402e8ee90e5e1e3c3de85e1095202e470d829119a207ac1fd83e5001209fc2188c56852306a402e8ee90e5e011c13f8c5700c6087470341eb835201743c787bd0bc202e470d87890f420a0c0e181eb160638b42408ac11c0e08843458291155d2c0e0d4805d0f1e1ef42f08f611c06315a57fc05706ea12041e44ac18bc23e04774872f15fe002413f8ac095ff17847c0878f0f7a1fc4560c21d18ad2aae0bd901886c30d8437e4a9b851a18dc4634a999e020242155c2ab18c2101c20183ff18bd0aae1558a99081a10246314a999c6e103c62e42ab855638e235cd09f1c4517ae35c86c10bd5235e38b88d68acf16842b3856294b339840144a55a1061a1a1c4c4d10d1a0e242d04a4f857229360cc83648fdb2b041b245af8cae233a17bc4b300e90b4e81282f70fda394a155c2ab1c81072e32a82ad1afd054e36182d305aa04fc5554103820e054a031c1a900c6094c023807d0f0e16bc39e87290e3e3e3c08181ca92f316540bd857692d7035c2c986810aee15cc63586bf066a0d0c7ff864291bb164c3408d3491b719f46ad86430c9606da27ac6e514ad0c3e27a853712d90a3e11081ff851e07fa038c30f00e1235e18a82e90d7a1bda461c5ab10890836323820c91530e1c443488d8936135243bca070c3e279a42fc0490746342c0494835834a1afc5f148158866138a002c49b000920260b3818e8ff704fc0a2817d0ae501ae252806a8feb023412788348fd30dfc1f847d5818639e23ddc0db01551e9e0708892816f)) (q (ReplayFast.packedGroup 6 0x2724162860d13de3fcc36b8876854b2bb44f68a3b14fe1a3c162843d0cb6337c1528dfa85931c3c3638e6083e30e0c0f88b5115d240944f441f18e1e0e7c0f889f314122a1460b82d316d50a9611186490c7d07c60f882c90e1e419432482a513be415457742a5859213cc81289f10b5a1abc36d89e683e32824363870f09e6119c53382a510a21a3c14d8a7f20ca196c25286491bd62a0c2be8227113a19841aa81f120550e7e5b1838f95da40944f642a18e1e1b1c5698ad9158a0e3c5148e6113b618340e482a0873b14cc1888e7c871f0e0c81289da8707075c380437f90d63cb2169c64920c90b063898e60854b39844e642a19fe22b52139ce4b0b9e088c2d4863c84af2ce437686d3165508a632b80a304e507c612b83a11e2106de5b2812b0de104a643c895a807704a430d803a82530b040948b4b03e22cb2094c03b036e04a41148b351672110c0dd8b330cf615f42b186a50dd908a61cd8d9916da22d46054129825200ec1148b3903762ccc33d8673151a15f421e82230ac61ab41904229807618240db839b1816221c5b441b7825200ec5988b6509e606dc5b084431cbe398c2be867b16be1b442d88f53108d06de5b284f319162d7c33d88730ce504ae5b28539167d04a65698adb159e2b2c1cd8e3f181500ee0db803b163a2b2458c860d0705032e298833d15720a94526403b807604a40958b2d01960a82095c129036e08a4095422b8c1a2cca114cd9908863b6432d82d31bd504ae094803b036e2cd459288870c1a2d9a094c03b036e0dfc5988b611696110c2798b6310fe21f43878e5f1cc604a4095857d10aa37ac5af865b1302189c115822916aa16d43f58581073a1e2a1bfcad715a6366456541b7836e0b065948b191d521b4c58d41b7807606dc5968acb10de2cd459b886d05822cc2169c57d1c9e2caa160c443113a36f476c838f073e08ac114865f0582142c72f42c1825204ac3c542a1913a2d3a0dbc03b05420b041cd889d036e2db2160cb6116ca2d8c5a5844309e6397c091812513722d542a18a271b8a0614046815885432b5c6cc8ad2807700ec160837f05422c641698b1d070713cc5a642a1858200ec169837f070615845728b311666048c18c8ff103860a84191456187060b0459b870f1d9e40944f2450b8d5a0c8a1c1c03b05820b4c1c1839b0ac20e0c1bf803b05820b4c38781230736221c605853319ce2294540438386fe00ec160812316962d8c1c18dbb087a18ba1c1caed1d7214cc8158c0b0afa36ec45d8dea86ff00ec16082d314f62b22169c6dd0d8e3b2c2df87ff02fa403436242c18076188c31085db07060dfc28582c116522c9c57182d314e90b06285803b0c420dfc1c185db0c460b0459b8b3915ca29dc169c6d505a5142e56582c115910dfe33e85bf0dc607f42ff8e710c763af4325817b06922a2a160c03b0c420dfc16081f196a607c459d42c182460b021c1c67d0b7e1b8c69a81830ffe298480680350d8a2f4c37d863a86ff048c5a582c18cfa16fc815857d1b76394c21e8cfa85430b0416282e9146506de351884480770e0c35a86bb0d7e1b0c150870f181200ec765867d188e236c0db837f0976182a01dc383054213bc01d8b4d159100ee15083830e1e302401d8ecf1d5e00cc285462f96c64094317864b13d929ee5698a7b15950a861c186c30d7e1aec35a8e790cfa34a462388db0df217fc1bf82a09a531afc35d83811ce2159406a80d31a5207f465e4e799d5a3a1473c4c098d760e042b28c089d0b0e0c2778ea50736221c28a8b6996d214e45a04b4d96422c8c2d58ff103861c0451882c50d5e1b5c58d4701862e0bba317cb63204a27b4317865b1f7a2d52317c63f0c76088c3608dfb0c0628ea2b0c88716990e0e2b0843d0e021b1c387860d07062c7458c84f30dfa18bc6f5857d0ac529fe347862b0ac50e0e298908308ba0e0c36e870f0d8e022c53f8b371d9e279437e862f1bd615f47428ae506722ae4807831505722cbc1b284cf030a1692742d025166d29fe53f8e85169529fe53f8e9507361c3c7678ed69d2b420c22e83830dba1c3c3638b631d9e27b48128aed1da20ce48074a7f95a629ee4618ad48e031584738870116522c6475486d10daa2c8c53a85bf0cfa07f469447018ac239c431085bf0cfa34a40fe870116922cb45a9905b14f51c0633e85bf1a5207f43808b3914ee1b5406786ea8e0313cc2df867d1a5207f4380839b019e1452380cb6514fe416c5aa45618e023af475f870f1d9e00ec59389e3164615845718b211fe2070c0e4831905de28c22b0cb210d1e3fc432d81c30392190c76f8a3080773af43878ecf1d2a3af431189531db62b2c59b89e5204a2b945998ff10386072418c8a3305d20ce416082cf14ee07fc36c8323007615847f94edf862e1b041744edb87363b5a75cc6dd1d713b5e76b888713de428c51e4ed7981614cc18b8e7c9da30ce418a8a7f05920c8c177812503ba22044dc4ecf8d8e38e275fc7010c423af62df867d0c853ab659481bb16453aa6375853916353a965988b6516be322e6458b3e9d2b2d2c5968e85969a032c4434e79967239060dd8b32917711a455f470185161c0437d864b1ce637da380c28b0e0209040df81bd0cfa404c36386208e031c040cac6c703291c0638086b31c8218ea380c2230dfa1c0431d8d5b0d82) (ReplayFast.packedGroup 6 0x4ee01d855902733f0428f85230a0a140c1e4844100ae38b2094c2b714c1045e49b8959148a00ec08b812b0d961c3c52c89490e1e233c3658a59027204a44a741398c9604e4091885682730a5c5a182971e762d62094c13b116233cc35b8864822f25644a9892d022e04a479381c911f5045e08b8910825304ac094839d025604a4188860d1cfa045c4a9812b0e1e00ec3658e611222138c467864b125a1bd409c85690afa254441589488ad337ac5618a55056d04e616290850ad204e42678e2b129e110c4ab413996462c7409c8b1a8ad32cf45ab8b4902731b5c6c541298256183401d812b022e254c49689110dba1c3c2b481290a0238dc47d857d007614043658e61119e192c28f85330272048c5ea85790d8a0b742a341398cbe20ac09c4129822e254c488856911f600ec09581170dba1c3c3658e61119e192c094890f0ffe1b2c290890f1a4a0f240be80211d91198669283c882531b743878deb158604a47c6456983923ea47f88a80822f04ac36e803b141215a42be890f0ffe144428f85330246197c08b813910562562288d0771a8e22dc28c8fec8273339c53a41178a3e14cc09190770d962b64566882b1e762b245678d47116e04e408b81b50a21197e5688ce714f915a636e870f0ad23e32220c441079104ae63b812a8c5f1afc3618c608ad305ec2b4412981a61a1a01dc03b066a04a2095c6f112b504a6094861b025604a459c86091c8118ae06e80aa825704ac30d81288a6314c464946278a622762284c5310a11182e2988c6a839f14c40e741538a62054a17bc53105ed180e2988aaa8bef14c42fb43e78a620f9a2ffc5311df9009e29880268b9f14c45e340758a6201d208bc531022d16d62988ab88b0b14c455e45818a622f022b0c531148515162988a5e8a6f14c451743318a620cc228cc5311429145e2988a0e8a2314c44e5450b8a62275a26fc53109bd13c62988a0c85b714c416d44ef8a62224a1d0c53120750e5e2989018871f14c444843558a62369a190c5311af10a9e2988dae84e714c46d940d78a62035a01cc5310071095e2988e58825704a401d839704ae033c139812b168d09ce2a880cf04e623445ae8a411cae3fd2139c71114b20d0c18d8bf284af0e5c1aa8128836f193c832412b9cb60d0c53c4129929624dc095812911ca24444a881071fea2532094c959025200ec12b81b712a238ec47d425791ca04ae09486c700761c3c52c8257061e04ac4a442578d8e00ec3878a5916c62d5459084cf167e14d4346862b0b4106fe1cd8948836f0b343014129819e04a444a895a82531bc45a3403b8252186c12b8129074213bc327803b03ee24b40db89bb1a5a29020dbc2a7167a28e47c38cae807700ec09483a109de06fc49687110c9e033c0db8273168e13c428b8f3f0df909ce1908ec3071e370457389b318b609ca1c7c60916ad0c86388824b15820e3c153cdc11366312c51a41bf8a62193c388867510b211542c28321037e25e411b82a71d6e25aa277c92d074204a4388864f073e41940db88790a1506fe327867508aa161414581be88cb3a3c2ff42739d86396c13943218a62035406280d30ea904a6094832306410e3e2328b3d136e041c760432192b204a43878321125a0e3c2778dfd0d8e39844ef8317103a28aa277c12906421c3c3638e6114890e3e38786c71cc20e3a1c1c2270c510c861908323025104ae6c38b4502562cf2191c5531d710c864a98321166e2c9c5ad8a6516890c86190857d06462c64597830f10550c8e4a9832315c62bac6038d8715cd0c8e496812912a60c842be853706460e0c58d43239b0e20ac59e4321825237ac32d832116323ef45974321861e24b44a9832315c6218c575839b1ef620ac51385150a321fac0b486ad0a22128c6918320864700ec496812912a60e0c58d839b0a2a13bc3568d9d06450e0e8128d8713c6361c278860d07062c8c6a08a3089e714c40518ff718062c545e0815e88cb27ac5608a388743095c1cbc39710f22ca45ae8a65168d0e5e0db8b3083e3195c654412b905618ac7de403b8076186c0f841258c9e0e8474f403b807607c4327871102562cc459c812513ca20dc8328a32824b00ec0f8812b15960e7c4d880cf165a049459c8ec308ca0e5c59942738cf609cc4f78b670cb62742139c7110cf61c343728a80825700ec0f8864f0e22419468b827309e6202c2a2881d025513ce279864f0e224194378850b948220744fa44f38de22d92139cd1703e200ec1aa839f04e62d4c51b8b49189626d2139c0cf04e50e8629888590cea193c38886b10d660ac438686ef0cee1a840c1828b1eb90e7e158847504e206c452d85310e2239841588cad04e21acc358864f0cea19dc11b86a1179e1c32139c4f318160e1c13980a3162a057c21e8f3286ab193c3889064854b16fc55a427384e630346f1427389e629044d688c50afa3b0c33d8a3c8457192478e41f1807604a40f8822b04e6254c5e888fb1cba419c4ab42a19b3e23ea139c12903e20c546fe422b80760b2409441f182521c3c363803b03e22cdc5988273146639844f281c91fe208aa139c03b0e1e2b044f2902515c907c6094803b054207c416482a516962d445748a3713d207243478dcf0cb62d3c3248272854b0a945b189f3144228fa152c4f3054a0d544ef8a2114550d5681284f30dd2))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf2c1ba864909f6170c320828d1129155e0fb83130cfe07740eb85eb0ffe155c15545eb9d1e0fdc81a85eb01aa21b432145578aae22ec18985168fff077c33f887f100e084c310467f86260bbc0fb8605062607740e881d70cfe1ffc01d467f8b7e0f141e583750c921c8433f889594c609023ffc7ff03ae0744306855703ee0c4c1558e8f0b7e17bc5dc86428fff0c4c3ff487f8626084417747bb8c1a0a3a349c5170075193e81a86428c7f39245c38b9d117a2f2215dce252166315a14ecdd3080a375a141c63d0c7e022c5fe4213862a1c5c1b241f79b960a740fb82131f963c1a0fbc31310fe0a740eb861b019e0aec10181f70c9e1a4c3dd828291270aac01d41f783ee0a7243fc29d0c36155a15dc6ab05390a0e15d8689069e0a0a43ec0cf197521466d68cb904a2372214ec29d0dd2033c35c82fd13861d5241ec5f30fd11ae637482fd0c4118e616588508c5300fc01e8006871b0e0c1c645fd875e20f432c405180a20bba28bc6b9112a328c62a43af875e145a1c6c38d0b97266429d89848b2b174428f40638352018c7c9438d86261c4c2ac88b5066a16541c687ff1c5e39242688ae115822a1c2fe8a10871b20f4310438390fe17c430688bb08ca185c31483350c72172c2d6838d10fa238c1c188de90fb0c5419d860d0e2e21f43438e9d11260d9243ecdeb1c5215f41ed899310fa16821c6c65b0cba37ac4c9887d071918a618a83350c1a119476a8628917716cc81a8dea8c53260c49989091342089c2d883db0c5237b432d85b31bd522de4c289a312d20f6c2668393082122464488e1a8c7325fc47f8639125d17c630b803a853b0c4c1878553116a16542a9830f116a39f4389833d0672047c69d898512b626642688e2f11520a742578ab08b2b1c4c1b28e0706760cf474e819d11520384717859518ae1c2c3438e330bb617c42f7849d1bb22f0c71248b59cfa26a23ffc7130ffe22a2458c4cb170d0a0e71a8c571c0e376466882831e9e330a454cc791a3a0d9244ad09507fa313a3f6c7ed0c3e269a449c2ef0e023c64402489198ae100471247ed92861fb46a5887f8a661bda3f6c943134e1fb44d248079d3a34723f6c957132a0c5438b84d10fda061460846a9901e35ec53445cd8732145628a86a90b991bde18a87170dee1ad635e82ea8b9726742e5899a8a7f140443f83750af108a623a8229050a434a298cfc10a7e3ee21e1c6b50dd90b1e68a83bd058e079429843c19c5e1a7c70341e38d820b4416785d907620f0401c4127900e078c0938fb515220f0c28c45178a2e0baa43fc50114961e3243ec99309a2255242ecd1f20ee0ecc29b46518e2219422fbc4d116f9081e288852083ab077c0ea412790ba17dc10386c1024d21e64778d5f127d1b4e1fa837d0a39145e36186d283ab145c83b81d48ddf41dc377487782f6382a43ac28719191e2601a8788864f0c9c5ef487386062f72437c503116d21b60d88e908bbb177431e486b893240da0a9c2d702a521967df83308dbf00fc36f47f5852a1fd21f0c16907c116f632585bc8a7314e44d14863893630aa2fbc8070bed172e36b85ca8a6f14dc177484f8452213c58a4543937e150c4de4517a0ee145a317c6bb0c5d0abe10d8474813b195c04e82ae90b30e641ca895c85fb181417e453f876a156217ec6e30a7e0b2c18681fd05f9214637182fc908f0774177484594461bc229fc60f00761bc429f8cab12491b5627882ee8da7351c28c45d186261b0c28285030ba10d1637686d30daa24920f3c34513210756695852103ce075241bc15f19de189a405c2671ff11ffe25884b311651fae25884b319791b4636a86d115751bae2af8aa68d4b1a9437547558d6a1baa352c6a50daa1b4443a8a8f1b0a2aea35ac6d10d691c0664182ea8ddf347c17583bb87760eb428c464d8c9a1b2477f46db85de077435bc51905d51ad636986d5155107560ea82568d63194c83246ad9022130c340845c8d4701540b0468f8a1215ca342c1df1d8919ee8278eb309d11386478818b1325137627084dd01ad14e64b8853912fd0bf617e830886831b2c28086c4867f0cfc1a080d68cef0c2419f8c6c85fb0b2c17e82ea8ce70dcc34a465f8136035a305c18301ad17f61138df28b2b3244717456988b618ea288d0770c15123683b860b0a3d11961898800888311946ad41f183e219ea16ec59502f61e3201dc03b0543186c09541178bfa1b2c6b9403b80760a8416e811712a6254419a892d129a2e0c4a785010c1a14844548954873b0e1c7cd42dd8542256c37686d506722482150c2a1126d045e08b88e48543045c4728ebb12a107c60c1903f069904ee36586c511a6146c246412980ae3fea08bc117066a00ec08b813b02520b740f8833912a62444150892085bb0c54686851083df07bc16e846b08d2332216ece1708de33320f7cccf1c5611b470c413984f23722094c13b022e00ec09485010a0a04e4530815a827300ec09c8533030a25644a88a27129104a636e86cb0e261bf4290812902c2015c1e48ffb06f20d9419c831505b904a62908d2f20ee1b2c0cc81ef02be04a454e85930b6904a636e86cb1bd616d484186810d0a04a47588eb483df066436e87130dfa015c7d883c906f20ce41ae82ef05b904ee08b803b027607bc36587130dfa14042828297091636aa14bce2d02bd) (ReplayFast.packedGroup 6 0x12342dd85588ba30c341a242a58c921b8c33e80111fbe0a922e5c7111fc915860ee81d11f7e01d42468207143215822e0c3d10de116ee1da82068b2b2e6c4ff8adf182e2a822c3c9771d8226122abc64b04dd14de4cf839912ed0e0e1c188f488af115c02b82968a3318fc1c28e3c89bf156424641bf929606fc4a9446580a601ea1f6c3ed15b9116e7f8898a88af0b4414b833d110202a40608ec888a70e1470d43f9933e25dc816803a87df033c4bb8c0b131d0fb654989f7182e2e121d7c1df04190aee36d85c30b0e0aea19dc5c306750eae11e82ba870b0e141d58b96858740a41618b9a87570e4c1cc8b80870b0e541cc8b72861739241854313a0ea0c4c36a43839332062c4a3433d859a14642c383ee8677191433c863a862700d41c242e989c2250203ac33900e9091e4d3898f126a267c4b49071121501d618986b50626372c0ee88030d6e0c4c401833d06761c4c6e5833500a2187c03a86ef149e15542da83ed0fd60ba41d5860f0626372c028861f0dde077c1e886a5057101d61898803067a0cec3898dcb00a2187c1d780750aaa091c1d584df08760dec1f68211091e0d541b242479b9601440eb824703be1b3430e871311090ae64c2899912ee267c532896880eb0c4c0288dcb0e26091c19e833b075a3ee4307821100ea165c386861d0d0d091e18986b51b96075c0e888030e260c4c19a8eaf048e1b6c52785b50d02115c13a42478626200c6e581d703a20cd475781dd048e0fbc175424780a2187c2298555048e0c4c4018dcb075e0cd419e81d703a23abc0ee81df0c3a1c4c23285b50cf60ae41c1870b0b2e2efc30783cd07f210ea1c1c0510c3e0c4c4018dcb03ae077c3898555066a1c040e88eaf03ba0e0c284845a870702b42aa83d115120e0a229c3131b96014440181dd0d6e17441d68520848f0c4c0288dcb066a1c0419e81d703a23abc30f824707a214dc41a84650b2e114a29bc0510c3e091c2aa83d10626200c6e583af066a0cf40eb81d11d5e07740ef86cd0c3a1c4c229870b08ca19ec2cb8bbf0a320f34307887b08751196108807488a71c4c229445b9ca615ec64b845b079a0ba2123c31310060cf46e581d703a20cd475781dd0d9a014438986b70ba20eb42e186c5048e14747dc85330b2e114e729875487df1b0415d8518875f01e410780750b690e1622d8d44862b0eac26f82e9192e0fb432f848e85d3085c21d42bb88a61c8213ac5c30c8509267f8899e848f1b0435e86811a6a12dc321421384da09d432590d283ef2e441c98b7c823b0e541cc8b7080eb3a746bf40518626014408e81f7048e0c5403a855320ee06de1d78d1e80eb04741238717062a07dc0db855320ee347c177885d14c60bac6978ef50de61b040bf9065042606647d8829708ca08442fe88dd00e9084e38b831520ca211c6f88212848f15640fbc6f703ee0c4c1238313036e188430888030b2a00ec35c89a912ee266473986a8848f175c17741f783ee1a140fb8313210e17ac29b85bb048e1be40ef85d8848f07dc35881f70626421c2f58537004a00dc29180cf0b920aec0ef8605041a3f0c14782471ff6081462b8db91be633446ec825104910aee18982bb0a4621f215dc1f7062606dc271865303be3f0a0fbc71303ee148c0679065158206dc31083130c2217ac01d86db197618842e0831311520aec25784b30d761b0c67582e883ef06dc27186cd023a1bf431083130c22200c36d81f70422075c1b286590332224c2e080371d1e0fbc03a41f7836e188418988030db6170401b8e9300760aac74785ef0bea08841568a7303ed0c2e5b78b29099e2d720dbc1b7051b186c2ac41b786161c6430a81b719e20a3428f41b78c2a0c2c38c81b707890c2e1858559062a347c2a9430b8626347c18786cd1f06193465d803a823b0c4c08e428d8a0601645ed83c884f725644a484cf12a107de3218658823b0474028c051057203846bf411d8d9a0a342ab811c82ff211c04583750d6d047617781f7023a15640ef83851006165208ec2ef0616211c30b81f7051a2f446978c3f0ba23bd42a2860d0d9e0d3c0eb820304220ce40568213023a39f460f81751a5e1b34379881518fe3a745318df70ff635143d08597007605fc14e827b080a31646248c05183a310c62085ca84f738047138d371bda332c13d85ca871b0e344cb84cd12c50c2e0fb830b0c720ba4361900a8c730c2c0fb81df070a200c2e8900a86170a34306861717a218e418582e91d26235c36082cf102a1eec3198a730d263a3c327463983ee0a345e886170c1a075c0ee81d104220ce42f582570426147440a8e9d07ee1a4a14ec29d187118460fe86388bd73efc30842478486091c06180d510c9172e1278bcc870b18841018638851b0a341774383941627745088a07170626aa15dc4e3115211ec2578384851b07dc14686ab0b961c641c1855906622f6c74e8f7d03be00ec0ba819d017a077435b83730575172e0fb828d0d5605d40ce80bd0ba2402c1c1c61b051b0a341c185ea851b077c01d82fd05190cc61988c7687071ba41a783830fd90e3626584d112cd0cc651185ca851b0d3c1c687ec83ef0c4c177821703ed01d61988eaf0c82190c37c807506c907de0fb86cd051a155e38c8fe4851b0c4c177831303ee077c0ee81d103ae0a342ab803a8bd7077c310428d878a)) (q (ReplayFast.packedGroup 6 0x5820ccc6e90b81065e0cc81970cae028c1568c9504e208dc06b8451162a02bc26d858509f637d218acef51a5e009a168c02d05de0b4418a8cab0d4e248a18accab11c10c4e77a8bd6861b1c44322905882ff1b9433e81fd0c1e05fa177cf99073a1bc2176c96512de0e4c4a941bf90b206fa175c68b0f490b4e0298fb885a3287c376422b8b7e08aa167c6cb1b8504ee1a0813a859b00b47e742cb86d621aa15dcc471d7a1bec6c7416382c6165a157c5bd03ae00840128fb903c21b046ba8f9e83c30784644845c83ef09f4429411d823a07da152c5450d1d0a0e30c8844848f205c7b3865b171d08a60108296840f0e441b241f18d9242220f1c23b0bb9077e22a8591034a08e401c85090af23c2c07f82fe83bb3cf466141d78b7a015c29541d1902220c412080d519c506de06085b6826f0de409b41b59fd204120c3c98f088625a20bfc5bf088104de0da8bfa820b1a0c34080d6816301544054075a0a6296a038c9c7138214d44e2402d82fe01c430680710dc604dc058802d00ea1b340c381d11fc21b6c01b8035004a141c304810503ae18140db82290c1e0c4a0dbc67d0c960a0a082c0710c1204120c3c3af026f00b405880710d9a1b8c09b82cb03fa181450d899f0b5212aa09bc075005a01c40f880b1036e07447f086db026e269c4bb82ef03be061a09bc071005a181433e84fb026d06de05881b7091a1bbc2ac41b780ea00b431c802d07b102c60e880b1036e075c15741b7805a07440588071054a269c2dd89770c0a061e4cf88a30c1e00ea058c02d03a2061c168820700e2182405881378c1e091a058c60500e304dc18b8a6303ba02c409b83170596185c36683ad040601c2058c137062e187c73e8553026e01d405886dd0e1e031c24a8f8c816302c409b8317036d077609b870f05a602c209bc0b10d9a37e409b417f9a9e298a09bc17f059e05fc15d802902fe02c403a82bb03c60b340168fb303ba070c2aa83471f7e215c09b8bfd09e20eac18a83f8859b0b342b082ec857705fc15d82cf83ae3eca15dc075005a242c47a8947135238ec4cc41e382fe02c47df81e282ff074405882cf0d9a0bac1658ec505761a14186817e85d700b415d83ba83c7077c32981e305d90aee0e880b105760b3e03a81d7013a028c29c8474857701d405881d11fc20aec0c386490d9a1b0c35e86c105a20cf466080a108aa0a5a161c3db12b509d61e8858684930a546c441d180ea00b42ab4105805a01d42e840b1820a02c45314105816220040e886cd04ea04120a2cac30d0d049e05e807a820b31d40a281df038600b40e881270162267c08286ef07a20922082c127005a0cc42ac848d020a0b0a0e8c6cd0b960b3c0e880b1005a0bac189cdfd048d0bae30f82b8859f0744058802d0c2e18641e8855903ab26a4271895b1c9238ba0e8c12701621b341778d1f0dde41dc28881d503a2075c0ee82eb1a5e00ec1e4833b08ae1af46c78bbf0cb6347c1c382ef0386174c4ce868d099a17da093c0b114c6049a082c385020909be01d83c508a5092616183ed07361652123c3c50076033c2a884e30a31049e12381270162092430b861f1cfa154c7dc82dd1ada14fa124c247005a0ebc1e8824904de267a123c0b11002049c366824704eb185c30d870f1109091e0588801005a091c124c0b11f4905fe10183ac824f02c409381450bd60f0a0a2c0b105dd049e2ec82d10d8602c418980750162092473e85d9059e185c30f803b0c36205445d814510023abc17781dd1bbe085c1c6851702fe0f2413a865b0d1a067c5fa812711e5092601685d9059e02c44008eaf07660bbc0e1824887670ecc35645eb8c3e37f22ecc0b105d5137e7f889a28787077c0e1802d049309244d1426f92d226146c38976840f0c5c10384de824f309c6ab40b18162085409383c319420c9c1764127805a0c5c1e18127057202c410a83c305da086c32a832704dd155e4a383d993323aec47a4127842a0bb43618317024e17ac31043c3842a3ecc058830d062e00b41ddc935121624ac60b89a6875f3ee45c68fc0816317643288317042a00b417680b105a217d415c821505da02c418b82d10bea00b430c85fc8163176432882150bb20bb41dd821b0aae08dc05883d91a9a0c5c01683c3057201d418683af1b2603041a643c3824e0f0c7dc43bb842a176417686c1043602c43258317005a184431f83bb057118fe33a87110d42209431d43bb8bb20c5c308821505da086c6a68621077634aa31cc9af158e2c045828b83161518462ec8317005a186430a81270bfb033c4d4895b116e25da2ecc6cd0b9600b418b80751352251c2ec890a87670ecc1d745f583aa081c31045eb96fe33c22ecc29b1fba1a420a1c17b028517464a3890b204a26a22b4c67d0b7e1b8c325860f0412110229cc2a3106e05821e1c3bb0c4109ee1c6827a805b00b4302802d0d0a0f0a13fc04104fd0eb637284f51d62286a19dc3c91a5e151419d4283850602245fe856900710bf60728220805b0bf42e8834505961b9429c802d0bb20eb41018efa875b1b9475885ea805b0d142e885390dca0b2c2ec81dd075a00b42f5c20314ad0eb616586cd075a00d435b453985fa14e22eccec5068914e637886e9037614e21d6c6e517fa1b1477d81f904ad0aee03a8fe10575081e83b8207075a0eec27882ec8b77) (ReplayFast.packedGroup 6 0x375c24d8065008e03a46ea413b852e0e2c2eb8dac81d3014c06c8cb900fa03846c180e31b9a085c6d6825301d21cec4478cf881d30dd40728be90fce09e46e48b8b0c6e208423f83270bda179c302813b1a31011e02980d91972038c6e680e51bae126c03280c501862fa4235836d042e36b402388ab04a61cec7a887bf04f211246e486230d0e0c9c383860520d20de417c40e581be039465c8c3901d2330a075c3fb002503a6398873d0e5e3e440728c3901d2360c06f8cb901d637340618cf902a20e2c447805d1b5a092c6e4903103620c747fe8f291ab90d063858dda867b35dc61c433b86563722199c16502ce0c566ae82a3907e349a14bc3c90493119c102c86919f1077e4b6818b11cd06d67048dea82031b1c3878a58817f06d434340099fee02fc051815f02e200247f485b916261b246e1833303be0a5c80681010dfe1b12004c61508820edc67782c9017e0b1c1248d3d019e156c69e8c03014619542eb84750546086c10286050d0e400c00442498882186409f40bf888219541d880bf03460344279415583160d641248154857b16b415e430986a606141bf42558ade2f4a112c14f008a03cc03f8065095209f405d87491dda1cf409780930aba119c22e402b8e82128c041888f017606340e2822500560952182c4b10c150be628d83ca8103020470842e58b46134a0f1c6c90e263d020ebc6550b720ccc11d820d03c606940eb42d585aa2d0417281bb168d0b9616e8617167d0b762e4803a85ab181401d41e5880a0b0a093c01f024d074e0f281d300710b3e07882f8858718a403940718a8601c211ac065010612843a540a198a631642af8c2880b7187416186750c2a08d405082c30c8a06c40f480551f4e0904819805b19b908d610882c30c8a337430a81e9004a028416186450d3a1e0c31d86b31fc9028616186450c2a07a402c805501422224249805500421a8c3378297046a1602161c02914d907a60d8802d03d10af644e9067070e070c42742bb8ca63112113c90b044e24d2137c05501be225c6f484e884c711bc73b80b8840712642348f6a83f70ff444641f9865240320fac7bf0ecd07563af87b30a5a129c808835682a730bc4bd414382c20aec0af413f99de347202dc0c31c1901062f083f4803b211400e83390dca00ec16a813f0bb6182430685590662050c1a0803b00b6010429b8e1a8083315c6ec81d502a6028c5eb804082a7341c01f814908ce0bc466881f51b722f5c6fa8ff70cae0dd46778d1d0921050e0cf8d97073a21e42e68976827f1b9409f8e7d0662188438883010406389209fc339069604fc0a18e03196a05820a1c01d0ab20e142a9813f0a420d241a588bb0e1e1b1c37282d500760d0c19c81431a5e29bc530815300ae055c15286fd0b263fec06b822118de0eaa0a9c61b09c62fdc14e814905e2054c1d582110496233c13181f9180a31244658c4283f3138c13d880d199d054e1108be502c1050e1c2861b0dca0ce4164886f1a8e0eac285822106120cec43a883f02b104fe00e855906960e1436385530dca0b5409f81431f7209bc0298d2f02a613d20a1c13f06720d0c0cf8e03028607e209fc01d06860ce40cf855911760e1430d86c70aa61b9416a803b0a4207ec1c382dd04de138c6978a511a8a04fc2218315100909be4378d470072142c15e833d061107ee2ac870f003a0e1436385530a4207ec02b826f05ca39b43c2822084df122c46741fb8686050c19c819f03f300ec40288f111d623b462f88e883eb07d47ac878680b7380c167404187f236e200ec1fb03fa00743748a230ab218841058c570dca1c4401d8301112238942028e2f0d2e1c341a584b109ba165c7e083c4803b07f419c801d0c36156419886e50e220c04712805b068601046ac839f04dd010630d81fd03f607e4105855906621b9438883011c4a00ec3448c57058605241a182411be622442028bd7078238bc6dc824d04f2280c0208a9919a10c062d990350e190b0e1988559033e0e0c6cb420392b6268c1ed898480b70cc42ac819f1b2e251c4c282c309c100760fe81fb0672188436386e100b60d0c01d8e7d1176154c105820504060c0427185170a360c1400e8cef04260d2c1aa430183fa0b24310405b83fa188473e805b0aa50b3e0b0815f02e232d202dc1fd03f607e419c820b040a080c310803b1176016c27185171a5e0c1400e8cef033e05241a18241059e0b741aa84e304f631547028ccf0fea2032167c343153a118a00ec4e317ee0bc4528827b18aa36dc69c80f102ce007202dc8bb007639f438786cb059e095c28d851700b6122437e42cf90de1c3c37086cb059e171c180444390f20b5e44388f0857b0b5c15e4441855a076c23a43f99e46242a1a3c6bb068d0fb625f874c8787374c2538dda8777033429043b39fba26a20a2c1451bd50eb66138d57184e329c67442bb82e22f920e7c1cf04d9023e485896917fe02ac04788f482ff07f40bf867d1a161be437d88b309760aea1d5c6e105aa0e145eb8520873b183c1a0c6e705aa07f42ac834104ae147a1c2c6e10d8e0d1e35f86c314350aee0fe86e502fe342c33e860f0c963a3c31782ba8683008428f86c314ad0c2e1858bc911622dba19ec83f17c50cee06e8770862f3da46da409f813e08a216ac03305aa07e452b40a1814230ea0cbc0a3032e))) (q (q (ReplayFast.packedGroup 6 0x373424e80790496094c1278dad1b922a6c4638ddd0c4609f434588b91a221f4203cc0c1018603140728dd70b3a360c1aa8cb901c230e409d905e801b03946eb859d1b06039c6e680c1018603141aa8cb901c230e424e813b06da11ac0068cb30e7e1cec3db87bf175e15fc223400d81ca375c235813b0186092c129824f1b5a372446386230892000e1ac87c28003376c0008dd3000632e404b8d8301c201e40068dd480f3038461c803d00f203946eb849d02763c1405ac0e71b9a038461c807d00ca03946eb849d02760314060846708de09846e88dc906ea09e422f8623016a3c547a3874919aa05b469388cd1ab902d6127827900ca08bc80281a71b5a173c1ac8c7b02da05bc6ae80f91a4d025e03c807d00ca03946eb849d027603140b4809707c21d2c3a487c904923c542698c3908ce11ac23780e31baa37446e6805308620a5a04bc07901ca375c24e813b016a30e40718dcd04f2372409087cd0f961edc3e0873d012e37541b6846b175e1c14223852d1aba1574693832b028d025e0728dd7018618dc13088ab1b5a06c446382fb04960cac1bf809684c3119c2378b8b06ea3742090c13b01ca375c5f484d309b2119c23586890242375205ac16901ca375c24e813b018a09243e687df09a6119c235846f1baa37446f28ce280f303946eb849d0276377403c8dcd01c630e405a8dd508d6134c12487cc816b377403c8dcd01c630e40738d8300ca04ec0728dd7016a09841c28f0284c301e46e680e71b0605a40718c3901ca375c24e813b018a198c1318dd104921f343ef84d30b1a119c2ae8ce2849304ec1ac40b59b0601f40728dd702760f84397833c80f301f403280e51bae127409d827d191e1f243f38c8502de0c52001c0011ba601946ed813b01ca375c06e80db1b9a360c0018dd5010601e46ee827d0d16274a03ccdd501b230e40728dd71bb604ec05a80791ba102d624e8043108101e66ea836d0106036c6c1816901ba373406c8c3900ca03946eb849d0276031406180791b9209e463d872d13a61edc2ed868907c61a1c29284c31bb210b401d407980ae375406c8c3901ca375c03c80b504c207a62eb81e8816b30e413f8dac80f30db40728dd7093a04ec06280c101862fa439787390f661f4c7b083e309b2176c29686890d0e349c3838635142d000e06d8d8302d203746e6806501ca375c24e813b00061cbc39c87330f661f4c63d807909a6323c6e4836708ce2e2c6ee400381b6360c0b480dd1b9a01940728dd7093a04ec5f4800309a6136464784670d1237740908dc918f602d43db807882432e2c41085ed198902d606c8c39027641fa03cc13b01ca375c06e8dcd191e377424e84d308ce236426c868901b6360c0b480d9187203140608be907c61fc429685db1a4e20846e48bb30fb216342ae838108ba1b1401a86e50241000e06d8d8301b230e40728dd70276000c06e8dcd018a2fa413e82791bba372431b807908be1c1c662407981b230e407282491bad00060728dd71bb6000403c8dd506f602d465c80d901ba30e46e6827d04f20d2c6ee8dc90f9a2e2c399824989020d4a05acddb000201e46ea813b016a1cfc3a287330fa60d2c6e680e3067902d66ed800100f237541bd80b51872038c0708dcd1b0609f413c8ddd1b9209245c543858f9a0d663998d76816b01e46ea80b501ca375c24e813b06b21cbc39c87dd0fa6134c2338de51ce10dfe0a68d5c86b304ec6bb407981ca375c24e813b00f21f343e587330f821cf41ac8dcd01ba038c19e8cb886b304ec0728dd704f237241ac8cb906fe37446bb8cb118710dfe3b38a710aba157c0a488771ab90d6609d80d900ee30e21a9caf11ba101e609d80e51bae134c23584691972374406e8dcd04fa01e2000c0e51bae376c09d80011972036406e80db187237341a98c8f069637746ea813d040637421a9cc391b0603946eb813b0007017c3e687c90e660f840018072869704ec0728dd7191e409c6ee400181ca375c6ed849d0276031403e80011a4e01840b787e70ea21f243f184d308ce11bc2358dd11baa39c42ae858b0a4e36946ec400181ca375c6ed849d0276031406180bd0002360c07090bf1872373401e80731e0a1ce423787d31ba2323c03cc13d1bb9003661c803d01ca375c24e813b1e91000603e80e51bae376c24e813b01860d2c3df83e100be00040068c3901c6373403c8dd508d6327c224824b04a6093c3118dad118e372203cc05f187201e4747434b827603946eb872f0f92134c237846b1ba237547478419067904ee0728dd7018a0fec09d8dd90812100c6e88f5f1ba504ee09d83fb002604ec0628ddd069636946e8434b8696376c0728dd7093e102c61c80e301b203846e68cb91b061a2c23780e90b3a14f21a5c0e51bae127c09d83fb018a03044258e8f1ba237541f8840b010611a401a802518723a6c07180d90236360c6e68cb91a4e03a413e806102ce3c3a09dc3fb01ca375c14e8dd301c60364070806509360ff46e68cb91b06374403e813b0e7a011c6ee827d06830ccc3a440478682038c6e680d91972014c0728dd701c2360c09d873b1e4a0d2c3a287d3093616740b484d70d12011a1a5c0e51bae0314233846b1baa0a5e1ba8b8b08be0f246e486230bae40146d6413b80a603a42358dd506ea04ec67c40e99156085c6d6404781ca) (ReplayFast.packedGroup 6 0x2ea002c0010276025c6c180b5000a37440068c390fe61cbc7c880431aba026404b8d83008635740a58cf8808700146e8813b01ca003461c87f30e5e1efc02180011bae030407f814103da04e2006c0971b06036465c80e90019010e04b8043013603640ae409b808635740a480051ba2000404b8d83016a04ec61c87f30e5e3e4404ccea10aba21cc09780f71a4d010e0a480051ba2000404b8d83016a1b0435e86c3027603946eb80c317d2038c61c805f0fe631a43998cb901ba010c04c809b1b9a0cb465f8dc91baa126463d40e3829200360028dd1027603946eb80e301b2373465c846f14e21d143e98fad00f1001600080971b0602d40728dd7000a30e407180d91b9a32e403e800d1bb2212c6e98065093603a40768cf902b2011409080910e761f9c13e807881db025c6c180051872036465c800d1bb203a4217813b11c900360028c3901b232e404b8d8301d2001461c800d01ca375c04b8d83000202d470787770e7a167c0028c3901b232e40718dcd196e024c0d9846b06ea375205ac16710e6349a006c0d91972011467c4005812e360c0728dd7018a0634693800d1bb200140c48dd2800b14a40024027976e3572006c0971b060634693816700de017c00080e51bae212c6e9849b01da03746e6800d0e6631ec6e481bd016a020c03f8dd51aba03fc01340b580de025c6c1884b1ba603b406e8dcd00be0634693816701ca375c24d800d0e6602d20c6c00101f63d0a04bc18d1ba202f406280c30742373406083551972038461c813b01ca375c04b846708d637541ba82551aba06cc0c888708367000406180bd0496094c1278dad1b9206cc02c82db0481063606280c301820d5465c80e1187203946eb818d1aba31a40c8c14f19f1063606080c3018a0d5465c80e51bae11bc05e83a11b9a038461c81210fde1cec3df8ea1052204e62ae81388243000436086bd0d86030c5f4824b049e048209cc7671ba904861968dc8817730e4006c13b00ed00060068dd9017630e40908cb901b6360c0728dd70b3e03746e681391ba6126c0008ddd0d16387c01f8cf880031c2c000413982723744062818986e6105c1f84139801a376405d8c39024232e406d8d8301ca375c2cf80dd1b9a000409d80430fe61ce43e98c8f040637746ea837b0bde2faa090c1891ba204e405e80c50002030c0908d830742373405d8c39001a376409d80e51bae35dc82f872f0e72092c129824f0f7e1f4c6d68dc90f3e231c6ee86230c6e2c246ea4189827202f40628001018604846c183a11b9a02ec61c80978276025c82f414d8932375209cc0bd018a000406181211b060e846e680bb187204ec0728dd708ce11ac2378dd51ba2306c31181391bba127c13e868b1aee1cbc3f2866c8273119c00080e51bae11ac6ea856517d20622090c0bb187200f40068dd9000204ec0728dd70b3e01cc39887350e7a1dec5de8d5d02423744102846708d60632090c0bb187200f409d80730e621cf40728dd708de081205dc0d901c232e46c180bb01d3054467c40bb81b232e40728dd701d2374423780bb1ba6038c6e6813b14e21d143e98fad1bba109400940e9817632c46e940bb81b232e403e80e11b06038c6e6800d1bb200040728dd701d23744090846708d637541ba8dc704aa15746ae814d02ca02ec09780ef01ee3d0c69340bb893601942cf87731dda3e443e980bb0eea414414c8190824303946eb80e11b06036465c800d1bb2218c3e5873d040903a60708d8301b232e40728dd708de218c3e687ad174233e2006c001024232e40f4800d1ba203946eb846f01c6373409d870b1bba3eb43e5873d01d1011e16e83a4801b07a40708d8301c637340908cb900fa03946eb800d1ba6126c0328001018a011c233846b1baa0dd46e382550aba35740b28cf9048a08947768ddd0176098409c404783d210bc0718dcd024232e40728dd7001a374c09d827f1b5a22ac3a287d31f5a011c6ee427f83d210bc09d85d7007507a60908cb9001a374c0008c3901da07a40728dd7093614cc2be813b1aee1ce43e982e483d3048461c8cb902760d642338001024232e40728dd708d637542378dd1183602f406280c301da360c1d08dcd02761f340f484cf061a098e216895883d3119c0908cb901ca375c000846b1baa159409d8be9191e37740c4c8d905fd03b665c8c3901ca061412480ed0e7e1de414a8188836335740c6cde71ba906260728dd71d4208142358dd50ade35740a6816506a20632090c13b01b230e403b80e51bae00040068dd30086374424d813b0e5e1cdc39c87a30fa6048426c80db1b0603746e680e51bae04ec21689590e1637740c48dd50c2a2bfa0c4c27d00ca36a40c48b168243000406e8dcd01ca06c46eb404381ba373406c8c3901ca375c6e9813b008601cc39c87330fa604840d8c68b00f104860728dd701b6360c06e8dcd0936019409d8bd91baa0a446ae807f02ca02d667080798e163772006c001018a2fa4210883d0b6500060728dd7018a2fa46ed80010b3237640068dd30842004c1fb862f0bd1003606080c3018a03946eb8ddb0b3a360c1aa8cb901c230e401e80e71b9a04ec0068dd500f2133c05a8ddd04fa207c6eb846f1ba2373404bc24b04a6093c6d68dc900b207a203cc00d1baa030406180c501ca375c2ce8d8306aa32e40708c3901ce)) (q (ReplayFast.packedGroup 6 0x154a18aca710e7e1eb43db873b08de01f4032836901720e9438d81f3838e3fc208dccf900ef03c40798314802f29c439f8757008a01dc00b810c813329c439f87570a261e5c00b8076807b375c67c80450236376401e8dd10812144c53880770e7e005c0f9403d823637643448dd719f201141ac8373007a37542358499012602643a283fb0fa6135c304859914a6376a01ec35906e6046c6ec86891bae33e402281af007a376c2cc849d0132387c2338c391ce2014c20c84c4807b0d640d7811b1bb2375c1c78d830b3e00f461c839d88323a3a1c7c359035e0dcc1c28c39083218247f14385811633e40228d771866119c7388255070315740ce8d5c86b3046c6ec86891bae33e4022808d1ba6100c24d809908ce11ac6ea808b06ea0d646c1838104aa15946e38d5d0a3e15741c28c39033a07921c2c37500a6184c5f843819bae374c24d8dd908061a246ed85250b320b5470f843118710d6624d8cf9008a100c04c846b1baa119c2cf90510f9e1dec0c78bbd02d2357412a8dda8237046c3448dd719f2011404683591ba6108c7478dd508d61264049873b0e8a1efc3e984d7070239fc4258d830b3a376a1c0c4231d1e37546eb8dd1091e1d9c2ae83811bb615fc4af43818976344a1acc6891bae33e4022849b06b2374423783fd01310d6604d811b8d12375c67c8045187231a46e883591aee30cc397873908ce11ac7c887d31baa022c1bf8dd30236376c1488dc71aba1574122819d1b05046e24d84d91e0607546c18d2710c203e408d437f882a3a3a1accdd7187231a46e883fb053a1b3c303855886a730e46d688831b990d2e23c830c83a3318c0e8433d99f205442ce803c865b01f467c800101e205bc77c8a5d04ee1d84313873d10d2360a0ceccf9029e03cc39787311f221cf40ce812e862f33e46ae814f18723744634871d1bae376425681bd88663df20ceccf9029e00040b68ddb096e13bc1c781bc8237119c67c8d5d029e132c18b8c3910e2092c0b98001023606740108880862f05cc06d876485ff00047ec89d516f500ae0b38cf901e201840a880450106000457a87610ec63a5c39e8edd0ef221a4086810b08ce11b42868dd100a610ac1e389d506ce376c0158726812b11f417f8cb90e7e1cf403e87570ec602546ae8cdb062d025667c8435012a22b218bc31702fa15bc44f43179ba6019467c80011bb60f0c0b482610e92297413b8d2702f217fa186c4ad000210cc272430398fa33e2172ccf9029603cc6ec82e50f2e30e417b8dd085ff33e4233847d05f721a465c4219800217fc10c82871b99086667c80f302ca1dbc097855d000217fc1498ddd031e0a2c17d8dd905fe374c1bd841b1d4e405c2df821885ff059403f80650952338217dc4ad0b36165c6ed42f786ea014c21584c685cb33e40b28e0f1bae2eac38e8ddb1ba22eb47348dd30aba101c5db42a382ca33e40798d27054630e436f871d0ede374409782db8aba39a2151cd2719f203cc7358dd10f2e1d4c3af8d43052f336c6e9428d81e214b42c7835684ff291c27b879684c314b41514253800202241538ddb19f20bdc2598d830c0605a46ae814b0abe063c69f8244849f181436742498846358a101caf11eaa080a120c4211d1d089621289b0840b10c416a41f997a6119c269413987f6106409c8c3883d339ac61c414d88ce12040a684d2807b35dc01e87351bb61dec5d341bd9b9201746e641b3882e3a3a0d8c16b0ebe3e443f38eeb1d1209dc7ed41919bba09f46e6418d97d23e0a0c4c6890d3e1a5c6e68ddd04fa3c320aec27701ad04fe0398c388277105c6e841138f661d7c1f18017022504e623384811baa1264264403d807a35dc39887350e7a1dec049901f177a119c0d84121800233841538ddc81ff3edc61c40fb846a3634331807880932c0c024846f062d03de578846906d6426439840ed88663762074c4070a523e546bb40e78042039c0748dab0ab503a630d813f1cf613ac64084e30e2e12b40af8a591d920adc2a940e7833a0a3464040e589fe01ea071cf8309c5036e19c811e81b30d3c5f4837100ae00047d8848b1b5a415c7fd82651b9a348c6e4409b8002033204cd0230125025e4308d26812b14342a9407788de217a006c001182a0084002c43900f5000604b8cb901b230e402f80dd1b9a00146ed80951b0605a40728dd70b3a003424e80010276030403b872f0e6a1ce43bd87d303f2064c7818d5d0532321204bccf901ca375c0028ddb012a360c2ce849d027601140a880991ba2025c4fc8092812f00340728dd7018a119c2358ce31ba902560028ddb0002031406080c306aa039c65c8dcd19f2025c3b780950496093c0908dc91aba05b40de8241029e03cc7e84095812e1cfc06080c3018a0d5465c80e1187200f400680e51bae326465980951ba237542338ce2812f030406180c506aa32e407082491871003600280010d8615742ba800d0292320c000400d800204ec0068cb9012e360c0708c39013602ec69380e31bfe036c6ae40e386b21dba06dc0e71b9a038461c813b024221c205dc0fb10c1026e0028ddb000205b40b78d5d1a4e0c0c800409988de27e45384097800a376c0b480e51bae16740c780051bb605a40728dd70b3a12743ba80438fba1632006c00110e603946eb80051bb6036c6c1859d01b2349c40487790e66) (ReplayFast.packedGroup 6 0x375a01ac0191ba2159425b8cf9001635740798049197237640008be9014e05243cb87531f2202646c1803508c21e245ea855d025e05ac6938cc70231026667c8dd90016357407987970eae05943a38dd701ca0604151403597d21c0c71c40198aca002c0248cb90116000482b805706ea306c6c9851f02b60f341f38177020a219a005c049197237640458001006a375c0058ddb096e15bc0be80d719da09dc6e88409003205240f68021014e0294233824b054e0a1c6ee8dcd093e0baa00cc0351bae37640248cb90016376c25b856f19da37442048cf90a2601340be80010116035c04c8d2701e21e5c3a9875d1e4a1ecc3d88bb11ba639c472684670746006405b8c5d02ae360c2cf8d70816f188c13b831d047a08cc6e440998016376c2b784b70116000403bc0f9028e0cfc610400f8f5a1f34431400b806a375c0248cb91bb210f467c859900d201dc09a81571b0605a405b818f0ef21dd43b187d7176a349c0bc80f900163744240811b0132022c00080d701fa117a005c59902d2063c3bc87d70eae1dd4045843d19f2000420487970016003c04c815d07c104d603b8049197210f40348dd919f21fdc2408dd10a46144c4734077809232e421e80351bae01a40278dd90b3212740458cf9000205243fb84670902374402685130812134c3e687b70ec61eb43eb8a47176a0e8c1d4854d1ba6349c1b382d1096a335c6b0850b0ced00d60248cb9087a000423e80351bb601dc0a481ae80ef01dc2b88001009232e401a8ddb08fa37640ce813502e21fdc3c78d8318721d3c6e8419d8002012465c80351bb611f421e85ff033a06be3fb8068833b01dc0008049197200d46ed847d095a3764045843d02ae21246c180b708be01a407ec04f155e00e41498c86816f166c67c836706ea0dec6e88dd30a260ffc29280b680ef00040248cb9006a376c23e84ad1bb233e44128ced1ce211740ab8dd11ba60d9c6c1851307fe1e7201ac47d011615bc0be8255089600d401285c31d9202a4082889a809301246c180771bb603f40248d8300ee376c67c8151002e376407981650546060407287570f2e0b946e887771cd21db46aa40e58ef20862024cdd9011633e40248c3901ca374c2038d77035e35740a7871d033a005c16d8dd0835f10f40248069034317e46ed40e5887a01240348ddb1872039407ec2911ab903961bd8cf9029e06bc1c2404980920dec7338049073a374425a8dd919f2375c00b846f0292053c6ae8e811a4e03947dd8dda81cb1274293832c809301246e882f701f901266e98dd9038a0394693852919f2061428983ff034201240d980fd1bb63e2c76984a90d2e3772072c00102e603920e2c43701f906ce28987b90f5616942a441a1976a3a6452340fd9ba6376467c8dd7002e05240a78d5d1d02349c2fc8ddb0b32126c0b7828c80ef10f40348cf91bb205a40a8859b002e063c17b87791ba21edc523829680d337646ea808b19f230e401f800100d2375c2078599093a01cc39787350e721ecc3af87e50f561f4c5da84d31a4e119c04c80771ba2291c6e98d811ce2325c311855d0bb617bc0138ddd01ae09dc33840998f6616646ea84b50972374c6ee852507d2177c376854a80ef37640348dd70b3230e4207849d19f200fc03987390fa6134c23387350f56338c2ae8fc100ee0f147478dd3050614942a54077987237646eb840f19f200fc039872f0fba166424e84171ba614942c4402799f205cc0bc80271b0501a66ec8cf9187200fc00084ad00d213941fd80730e5e1ecc21480011bb2374452387811ba501a667c803f00022fa4233847d08f211ec65c8dd1081a30cc0a48151029e360c6ae83710341014e0348dd2807b104c6e9401799f201dc00b803d1bae33e4022808d00fa000404c8dd901fa046c0298c3900be30cc6bb887108ce1cbc398824b1dba0434085850d0a1e0b7c0d98dd303a236b41a9885105c207240e282850e360afc1b781f9078a183c30f8339133e1b4435741f98506185c0f2c61912b507462eb8be08367005c0d980fc80a7005c07e839d00a5019e1ba84c51ce1014e6eb80170132376407e811b19f201146e981d108ce014c08687530eba3e443ed80671bb614942cc854880cf0dd467c82551b8e151c6ae855d048a019c6c1405383a2119c00b805301fa0dd42868431078d07466eb8dd30936005c04c8dd901fa046c67c804501261cfc3a287570fa6043426985350409046e20181af1ba503f604c8dd9002e375c67c80451baa11ac049873f0e8a1d5c3e9810d01fa30e408d84030a82374c741821d027a37343458ddc8237005c67c80451bae37646ea846b01fa30e4029850d01261d143e98499011a134c29a8d7d1ba60dcc20c897281fb103c61940999bae33e40228099187203f46ea8f63203d03f604c8c390a66005c01e8dd719f20114046837f1ba60a740f28c3310e21cbc398846704961d7c7c88edd021a143408d8d8304c607e46ed83571a4e218441f8033108603f46ae816d025a15d418e81d11ec907e6046837f1ba6079439c87d309360dd404581f905220e02131c4cf04c5046e6eb8cf9002e0e1c19e8ddb0522302c1228d5c8133026c00bc03d1bae02346e8801707f60ff46e98e8f091e0e3200bcdd71ba229c439f875718d230e467c80450132376400b850d0236042c18a8dd30846)))) (q (q (q (ReplayFast.packedGroup 6 0x1ccc032853301062fa40c0807d02ca02d46ae80f920020c1c1bc8039034e13f438d407d810a00146ea84a106da1ecc1f28065010600043f382770242035c6e684bf1bba02043318dc900fa1352038ccf902a2005a024c001019a010e02480051baa002c6e984a106da00646e8804300ca020c00083330e9209dc0388085060901c600080490962001400c869b09c901260028dd50016374c250836d0032374402187cb00920f9403280831bae11a45ec83410d12176c67c804d000a375413b86631bba12fc3438623007617246a840539c0632e2024c019000a37540058dd306da1ed4021c77f19f201340028dd50002010c6eb84b109ca119c02340438efe11a40234019885a10cc6e883fb000a37540058dd306da12846eb8469087230e45788d330e5e1ce439987b30f7e1f4c3b3844903f6157432e8ddd097e058c07d400b884216cc30684bb07e20df442585210aa1001667c800b000a360c0218cb902a2005c8648043197200146c18cf902a2005c00c8dd1009a002c1868467012a30e440d8c328087010c6e982410015010e0028d83008611f46eb846719f200646e880711aba01fc07981650296025c02980490116000413b860a812f0ff424d836900ca01343f3874b0f161d4c3d487b702160e940f980b880e30a44029c04308fa375c00c8dd107fa126c0028d8308ce33e46ed807102d216740c784d302961f346ae87b704c22c0a024c04308fa375c00c8dd107fa126c0028d8308ce33e425b844f1bb601c40b4859d031e134c0a4814b0f9235740ea8d211a4d010e0028d830032374467c80010092375c02980d3092e12dc6ed807102d216740c7814902961fdc0538d5d1872008457880430281014e04b80491bae00146c1800b19f2014c04c8dd31ce23a3c65f855d084635745db8c388133026461c87f7012e0014148815a813301246eb80191ba2025c2be80051b0633e421e8af10e5e1ecc7c88b030522357407981650296393c0974097800a360c0248dd7003237440008ddb093a05a42ce8071031e05243fb80a718720094578845d00871cbc2ae804280e300646e8800b0ef21ccc5788c3900e222fc6e940718eea014c00c8dd10ef21ccc5788c391bb6002c0ea800d801a349a029c0191ba20fec1fe8e8f1ba50126186800a800b002c0298cb9000a12b423e81bc800b002c6eb80050482374a002c0191ba2001461c8af10e721f4c39787b30e66017c0298cb9000202e40388d2710c201240b9811f0042357403f809702da376c1a483e6812f126c00c8dd1011600043a5827701ae12e46ee80810cc609f46e481fb1b9a01f6233904480e3126c03480191ba2001461c8af10e5e1d7c399805f00020d5c6ed829107ce357413b807f02d61d2a034ccf901de03c404b400580a632e40058001009e0012029c08d0032002c67c800117d2014c6ae814f002e015403483fb1d1e206a034cbe90002002c00c808d19f2014c6ae814f002e015461c8dd1009a30cc233831680ab3a3421a80e680a701f467c80491a4e03c42fc8ddb02de014c2c0827700aa374c1e1852d1df1019e10e8dcc80ab432400540538016012469385f91bb605bc67c80f100c201f400c8dd1009a00046eb8053093a374c25a8e8f0c4e0fec21182771d9a04fa029c3fd093600d61ab852d0ed21ef40cd4019801633e400c8cb906fe374c01a801702a2053c6c18d5d1cfe30e414e82c30e5e012469381d50341012607c8860806b0d2c0054019801610b400084810032375c25684e480330004240905700ae029c1ba83c715fe17242868cf9013630e401f814900160dfc6e9824b0116101403987311dba1ca408680ef002a074c0e68dac8017012465c8035009e014c0058dd109021064033400b80aa0524029837b096a002c6ae80191bb605b467c80f3009232e46ec85130f2e1d4c3ae8f910fb604bc096855d063a1174753847d1bae10242cc854d068a05fc64b4055809232e401a804f0032376c0058d5d1bb233e400080a708fa12042918dd71ba210242cc851300aa15242a685270dd2349c0388e810296360a02ac599093a10240278001014e119c3eb87cd09a5014e0248cb9006a013c00c8ddb1bb233e40008dd30a4a014c053846708fa12046eb8dd116063da45d040538032376c6ec8dd30a4a00d467c800b1aba03cc0a4827f1ba20bdc6eb811b040900d600c8ddb087a01a200cccf9001635740798049197237640008be9003212042418dd1006a028c0298c39174a052c6c183e71d3e1f52029c019009232e401a80a30902374423e8dd708ce376467c80531ba62e843d487ad0f661f345d888631a4e360c0c080db1d15014e00c8049197200d40518cf91bb212046e8851308fa375c2048523001635741128cf90002052c7378d82806b012465c80190902148c6e8800119f2002c6ae80f308ce11f46eb8035014a05246ec87970eb21cd45788c390eba1ec45d087a71ba500d667c8dd90a2601342048025009e015461c8dad15e21cc43bf8edd17420ea44178dd3039227943078bea803333e40058d5d009232e46ec80010032374401a80ab155e052438e8c38806b33e400c8dd1009a12dc0058d5d01e601fc0248cb91bb200041258035004a013c02a845d0a8e30e46d6855d0c46017c2068bb71b060f9c13b82371b9206ac11787950e661c8c578836900a6) (ReplayFast.packedGroup 6 0x1c542a8405d802200146ea800b094605a404180650e91014e01380051baa003c6e8836b001633e46ae855f048a1dcc3e3870508da0e4c65c8bb70093380c61c402b88da0bd2013c015002200146ea800f1ba20dac67c804d0016128c0b480830002063427184eb08ce12bc6e980650e961d243d6873d074621a440d87fd197100663038550802b00440028dd5001e374400584a302d2020c67c8be91bb2005461c80271aba012400c802b05aa0ffc6e98f831cc901260028dd50106003c6e8800b094605a40088015187233e4289836b07f6107c3ce8dd2805705e42be800517d214948008dd3095e0f741fb837d200e15cc19b402781e6052c2af8797211e0912008c0111872002c0158027000200346e990d507b9003600585250a5a00346ec4027883e10d46e985251bb10046015800b002210746e9852501d90046037800f000a00045f48027103612bc1fb803d0bde3cc42f98ddd00221fa414083271b91009e007806f00ce37440058001004e374c25783dd09ca21bc2a9402799f20134039872f04ee00146ea84a3000234cc0ea85db1a4e01246e6802700a612cc34c80bf0075014e6ee8663007a2562013c0051baa05e45e28026805733e40078dd1009a00146ea802b1a4e014c61c805d00d6374c40d866880d709dc00084af07ba00c463640679872374467c8dd90a261034291894a80bb33e40078dd1009a00146ea800b09460fec039872f0e6a1ecc3d5819b1ba6106c6ec859b2029014e0158d2700ce0126000827904fa37246ee80890f2100ae0598277000a37540078dd106d633e4026800b094605a404180f115ea0f7c3b087c1009230e40158cb900ba373401e805280bb013c0d380051baa083c6d681ab1b92097c822824308ce188c2244053801600146ea800104f209f46e48ddd04a612cc2cd84eb086a3762024ce970e6a0c0a01ec69f0d2e0642007c00b19f20124693803d15ea3a5c39a800f18fa30e2007c0491a4e002c01e8053001e0fec0028dd5000200ac65c84871406138c27282b109660642029c00b0092349c01e8cf901e200146ea84a302d2020c77c403d8a5a00f2024c0051baa002c2518169010633e47358c39007e01246ae817900a615740a38f4b010e000413b80d709663774140833a80a7104c6e9800f1cd630e40248d5d02f2021c67c803f07f600146ea800b094605a4041800118fa3d2c39782770f7e035c58f84b308ce3774271827d0d3e3732024cc3919f200146ea86eb0015003e00780491aba021c029817903d200146ea800b094605a467c800100be00fc039872f0e6a1ecc3df802f0ef609dc0c780d7096612bc6ee8dd306da2ebc6c6857f0cca1132029c00b19f2349c7358c39007e01cc39781d50079012600580051baa33e42af8bb703d1004e01f8c4d00e5003e67c814902a21e3c65c400b800a37546ed800f094212646e98dd700162eb46e8400b9bb6002c0028dd5001e12846e984a51bba03ac6ec8cf9002630e401f80730e621dfc24b80010a260dac1d1846d087e32e45db80851aba05f414980d6802700146ea800f0942374c24c8dd7094a377420f8012803333e46ec8513000a375469380f11c06006465c4043829205346c9401988da354a00ac05f081a3b343f9400f801637646ed80051baa33e40008183001e12c41cb8dc9002a3744026851306d6006461c805f081a1fcc39787310e661efc3bf83a308da32e404282a71bba0204445816502ce15746ae80771a4d006667c800b1bb200546e885131bb600146ea8001003237743a182a71972021c2368d5301e6357200cccf9002a37440268ddb0306000400784b1072e37240c280051baa0a0400c8273010e02146ae8159100a32e43fc846d1e2100660028dd51b9218946e880011b9a10dc10b8dad200a1e6c3e3806b08ce139200acddb001e005461c842b0306000425883971b92085c10e8dad1b9a01e40d580051baa33e40008625185a1e4c3448f7519710056007800b1bb20054203803c802b33e401f8ddb0306000400784b1072e372403987310e7a005465c81510122017442882111b9900563988edd0e5e3c9467c803f0306000425883971b9200146ea808514061e3c153830504e6092c0a48ddd102609dc6e6882d0462401400a8f56801f002c6ec8ddb000a375467c80011bae01c42cf8cb9010a0a9c6ee800f187200fc101840f00e6387c6e8872f0e721a2c02b8f250fa637340a680a9208a02c41258dc91b5a06ac416400f80e232e40058dd91bae167c6ed80051baa33e400c80431ba601246e88469001e014a024c4310091014e2348ba08093087400580711972376c6eb8019000202141538ddd1b9a1a2c15089588087000404282a71bba060c0028dd5097601f406b839704ee0a1c6e48dcd191e1a2c3e882cb0fc2374433583730832359a00ccdd907f610242018dd1187a374a005cddb00160064021804900e2014c14e407d800a00043a18183072e204a024cddb09620064000818d09d5010e6ed801919f200040218049187200fc03987310e7a01f425884e508ce121c17d407d99f2376c0248c39007e01cc39c87d30e5e1ccc021800b1ba6375c0388cb900ae01fc6938167030601f203fcddb008601c465c8057010a375c00c82d50016374c0028dd509420db467c8049187200fc039872f0f660f9436b87390fa6)) (q (ReplayFast.packedGroup 6 0x6b40098f851ab9004e03280051baa020c67c80f106da012c38f81a709421f0422486230656296a007c0051baa374c693800d06da12840018cf901e201940058d8301062fa408a835703d60bc46ed8d5d042e36b4025800f08921f0c39181a7035637242b68fff05160cac7fe835f06c61c2410982650df9003e0008087054e00145f48623001d004667c80f1000a37541b684a100022fa43da87b90f823a5c224835703d6188c6ed8d5d010e0a9c007c8130ada0cac38480748007374c0028dd519f230e401f80030cd2000c67c8c39001a349c07880051baa374c1b684a10016360c04183fb053a101c6ec825d1bba003c6ed816f06ae1d843b487c10f7a11241f586651df1003e0058d8317d21112001c0131872003469380051baa374c250800b1b0614b42948ddb1bb2000c1fd829d07b63b4c74386890aba097401e8b1f1bba0a243e240038016360c0bb8cf9007e00146ea8dd306da12840018dd700e61cbc39c87b30f7e1f4c6c68b1f0892004426a40039ba6002c6c180051baa3a1c007855d090e2c7c0018cb8802733e461c803f001a349c07880051baa374c250800b1b06374440d80351bb6004c6eb8e870aba2c7c7e687c28027002c6c18177000a37542508af10e5e1ce469987bf0fa62c243b38bd9002319742ae86011bb9003e000843313a9003667c8d2701e200146ea8dd30942002c6c1800117d2119c0068dd7001e37442368cb9010a004440d80351bb612c419084e904de0aa2008ccf901e200146ea84a10016360c02787f706b63a340a48d5d1bb205ac1ff85290f2e044c3a9400f9a4e00346eb84671ba600040078cb9002230e421589d51bb605bc0058d83002230e473f8dd90a5210ac67c80f1000a375425080650106000452e8ef90ec6087401e8dcd09ce23242598ddc802300146ea801101d23762008ccf901e200146ea84a10106000421384e313aa0bfc6ed816f007a3be2007cd27001a375c23380051baa374c250800b1b0633e45f4878f02ae35740b5800f187200fc0088dd9084e038a008c4070a5201cc089872e801f10ac701400d88ce00146ea800b1b06000423584691972374402b839120ae0d6c0a48d5d02d633e40788dd30016360c0028dd5001a1d843b1876d046a04bc13b855f1bb605dc1aa84bf1bba09f41408dcd04be3722006c16b098233e407880051baa374c25080650016360c0418a5d06ae14a46ed8dd902ee39fc61c829d007e01cc06c81b10e5d002e000800b02d2003c6eb80710b3a32e40098dd1002a119c6c98149031e1de4006800f00e232e40098dd1002a119c02b801106e6093c1e44015801e01c465c8011002a017c02440158016003c6eb859d000a37542518169010633e400a83e10e961d24392872b0eea1d8c78a81490296064c6ae800d001e004c6e88dd706e600ac69380271bba1a2c1a8402b8002003c0388cb90026374402b80a50496021407c8cd700720c7419581a7045a372200ac00f00e232e40098dd10022002c6eb859d000a37542518169002a349c015800d0ce6377413e82811b9a372401783d70d12052426b877d031d0036008800f00e232e46e9800d1c060a72006c0051baa0db439987b7001e375c67c8d65001a289461c402b801e01c465c80131ba2015c042800b1bae16740b4857d000a375467c80010ef21f340c781931d0605240a58299014a35746e6825f04ce03e469082a520f615ca00ac00f0016375c2ce8169002a37340158689005e377401387630ef24312013ccf901e2004c6e88011004e002a017c277001e01c465c80131ba2015c0008be905023724822825f09160d8415f402b99f203c40098dd10022003c0388cb90016375c2ce80051baa128c0b484d70f9a1f443e787630fc21dec5da8357031e37646e981491b4a1b3c1eb84bd0bb637744098666802b33e407880131ba20044005800f1bae16740028dd5094605a404181f71bba005426b87cd0ec6009e1ab86731ba5005667c80f100263744005800f1bae16740b48299032604f43bc8dd30ec60d5a009c011001e01c465c800b1bae16740028dd504060122008c00b001e375c2ce80051baa128c67c83fb002a374c0088dd1009a0dac234820309a630e43e684230f5a229c6ec4011802a374c1fd800f00e232e40058dd70b3a05a467c8001083230e40098139002100561fd800f00e232e40058dd70b3a05a40028dd500020db40138dd1002a37642928d650f721edc3bd87cd0086383a013c0051baa0db4005800f1bae167425184690406134c61c87cd001a1edc6b2401587f6003c0388cb90016375c2ce8169000210bc07f87790f9a010c0c740118292364a007c00b02d200146ea8cf9001e37440268011002a009c1fd8435083630e46e980730e6608d2013c0150022003c6e8800b02d200146ea8cf900a601ac0138cb908da21a4015873f0e761cf42bf8763005e017457a805f1ba6349c61c84af02f20922013c015001e009c6e9806f0ffa206a013c0270a1a019c00a406f802233e40078dd1009a002c0b480051baa08d43db873300dd01ae013850d002a00440028dd5001e37441b58cf9009a002c251816900d632e40338dd3046a01743db87330f82111c1c9806f80e62ebc0068c3880cf00045f4806680d70dac23688691142111a033c3dd004a12bc0338489053e3f1a033c6fd09d6) (ReplayFast.packedGroup 6 0x2874024802f07f101d630489a300b6013c013896900ea004c4cf88c1012501d630a890b005a002c7b6899e80b7009c4b4805b133e02144d18075118226a4049c61d12b50216016800b00b601fc0138f2707f2192c0e18d9b125607f46858e71188d01d6344807f004e25a402d899f131e268c44388c111860e1c4ad89770036148a02dc02712d216e43238075038608341c386151352091c0f24027810a23d402d89a9004e015403f898f005a002c1a789990706040c4bb807d066230640244085869e021405180930386050c23a4093804e015403ac02d00e902160138055005a002c042802700aa01fc016800b0b72024c79381c3041a0aec1c383ee812716e4016800b20da2c4202dc615004e0154016800b00b60e7c042405b805a002c02a82c500fe263c83188f4804f00b41a783d9012626a430a80950476016c1fc83430b96009c5f34095805a0f6404989a9109a267c1fc8a8d09bd024e1ec8093204a242c0518271052a37bc0b040938476409448540918c0a267a044c615135101fe1d7897713320d3c016800b07a21554044807f08e6013a03fc3af00fd022647a819f17f102161fc8f26810718144d140818c2a267a03fc02d00160c244bb802d00160b1483988f480fb003c7f3404d933225a44cf804d00fa25da026c999134e26140268fc1003101f6532898480f3122c0b0407780ee019e03386f080ef00b41928195104d00e635f85050a02140c03b81e1013e00e203bc0370c96171411c863d186e190203acf27001501ce793805480e3030c7a2406f80163a8c02a406b890a138a034c8871345019e033828303cd019e17782b280c305d465a405f91be23e40c5890280bb077c49c405580aa24c202cc53b07110156027861f00aa24cc027870f0dba01241c4853b125d00be325802e80ab186c02740539b9e002a027c9351e2e24ba026c00f0ab1012e188802d0c3e0072024c5f10255011e1bb82f8806b034c01a404395660b1a01ec713019500d606a87ea805f22641ca85a9048d00ae0e4825a804f00b418d40198c46263c00b8e50801f1874179854f001e14cc00c83b30b422662007c54f001e0ed41798999130a14cc7dc82e3131d006e2a782f3130a13e400c8999135214cc4158969076a19242b3401985e6153c4cc800f0afa26142bf898f005a002c41989350f1a048c796400f85e6153c4d489990a661b2c47a800f133e0064280801b0afa0adc21e80270056269c3258f0b1d3e25a448c894680573b6432d865d13461b8c69a8ebb128d009e298890b11ea0adc21e89a913323dfc4b4401b80320bcc2a785331332168429883b280330bcc2a7898f05e6153c47a8999130a13e42bf88c5126a14cc68d8011866a251a007c2f30a9e26644d489850a66003c4c784f90afe20ac4b4856300221682007c3b91f710036016800b801a2474005800f0e1e1b7448b8b7907110036374800c802f061c4d3401597fe001a009c1db03ad0046260843d09d9003e30d891a801b245478b891c8017187c488400580b20f242a790408007002c42d8005172600b40018a488017183442d40058c2e2e42001ca1d110e06ec5ca86c7039227ec2e4870f0c3e2cbc730811c80030004001813b19f2002c6ec8513001a30e40028dd50006000401f83fb01ee10746eb400b800210840014001802600446eb8003001e0fc41be83f7001637440068c39000210346ec84eb0a420062009ccf9001a30e401f8073000a3754009800b1ba20dac67c800d187200fc398877f008d004e0088dd7000600042338fd8802300146ea800b1ba20dac0068c39081611a416e8e12801f002c6e8800d1872000c0028dd5095e12ec6eb8ddb08162bc410182d50e5e15fc0fa400b80060dcc1f886950d9e002c6c18be900d2003c05d8fa1068e17a2007c0030976376c0068c391bba125c2ed8cf9007e00146ea80831a4e05bc008800f1b9a09f47a540119bba00146ea80831b92204c1408cd50fc219c2007c0030976376c69380d301aa002c6c180051baa33e4007872f0ebe3e4416782f106be0c7c1a681311ab9003e006830318710036001800d08320004232400d8006109467c8dd1001a375c0078dd90a2610244a58523001f0034001800b1b06001467c8001084639fc7018cb903de123c0168017122605240a781071aba25740b8876b07750036001800b1b0600045f4841f001a39fc7018054801b000c2098003083e12bc0058d83001a349c0b98d62801b37646e88003083e12bc0058d8317d2085c6d6800d1faa32e2006ccf901e201840028dd506d601340058d830106003c00d871f0f461d84006400f800a37541b5846d19f2144c0268011074e03c40058d83038e043c3a9800f0eb5004667c800b1b061ebc3d4800f8f461d7c006cbb51bb6062476940038016360c001817301b6002c6c1800302e600040d140039ba6002c6c180011a4e000c006852d0a52376c6ec8e6f0292003c21c8e02801f002c6c18e7f00022fa465c8055002d0036001800d19f2349c0028dd51ba6002c6c18011175e003c3b087c10e7a2c7c2ae80131bb6157c6ae802702920052013c00b1b0605c41fd90a10281004e3858012802b055c65c80450125004e6e980051baa0db42508d27001a00441f5800f0ec21f0422485b1163e000c67c80f100ca020c6ee88130bbe085c6d6804b0e3e))) (q (q (ReplayFast.packedGroup 6 0x29625885fa8107022404140a38d0202940518e748093104402440b787aa012205ac403009102ce20080488163101402440af880e0122056c4d1009102ae207804881530f6c02440118af60042053c4550021029622c80108147164c008409f811e051204dc5c9037d02664078048812f067c43c88d519e902566c886f51b45024e36b85e4812301640ff408f8c3600ba046c4cb009102262808010810b3ee400840838ae60042040ca951e4d01fe70e8e170abe35a203ecc0f182501de155843b009101d646a890d1b3e23da039c905110e241a037c2d711dd0096012866080d3009409b4067804a296202dc0251a49016601281b880a7009437e400980ce187c004404f804a3854166404d822e138a021c517009100f6266804880770e64024402b9fae0122009c0251cc1004603380090022004a014c5c5006608fc01081a51ae9009636380090d960662010c2d9065d001619a861f1d72154c18c8025055a008475c860d0c360ce430f85b3102a05d40158004804b00a430d86170d8e19641b840219bd63ae41ae825d067240bc30680290c36051425e80050c1a00a430d8145018a032430b861f067240bc669807b004600840128a5b039e196465440058dba185c30f803b1d721b1c01685171dea3494002828e805300a401cc60d005d00a60148319005f019c004402980ce002436e87130c3e0c04014803b066a05d475c861b0d8e00b440a85530056145c77a833906be38e40ff8313044100ae66980e100f63b8c16982288053185c03386190c2a1564271830b066238ba013c61f0622007200dc01b00ce2bf200dc0290dca009c57d870f0c3e2b944528533003500a601c8af700522bf4017802b15f200b41648a2d1eda2782017c02b15f200e457b802f15ca230457940398052185c57e402b8c1a00aa017c61f00572bf4014ccab14d5009e3048af90c3606ec57e401b8712000a00cc0770e4500561df82568023186c00840138c2e2622008c98d00261c3c36e8011002a000c02c8b88802b00444c3870f0dba15041c4401380261c3c00885af12c22304306898a8027003448081c90c1a116a008cc31131e187c2f8400980260ebc00889a71332002400c8984801300244a381e3005a00244a380130d960b0400d4013805a004c5ff82748027005400889a70052089c02a802d0016004c21e897713323cbc0918027131e157c457802d001600444d380150052015411389991e5e004c21e8123004e263c2af83d10b45009e2bb83d1139d0056004894703e20ae4009843d1fee061405784c113320f442d340138026088c00889a7002a26a430a802a802b004c1118011134e36f48268083133d004e0048947002625dc00a81c3056a009c4cf82ad0f3209b44b483b3011a11da013c009128e072c00940158026005400481cb128d005600489470026267c1568011134e25dc016800b103225a4173827117fd004e00889a7005a002c4858013004e089c1288014804f00444d3802d004e0fe431685b10105009e016800b004e01ca015cdbd133d004e4858011134e004c0e1802b044e0962015c1c3004f0044016800b002b00a45ff82e6802700b4005890b0022269c0048947002600a41138015079e078c4cf401592ee2664004894712d237144d4864d1076267a009c90b002200b45ff8015004e004c04780ad0c560314012845f19ee093467f4013805a2ffc00489470056120c0098d3107f1009e01680151216009c01584830902096400889a7005a30941fc402b805a2ffc67b83f90c32156c0678d0e804f00b45ff8011011e02b406180c500460094121845f19f9006e485899f0022014c4d34017903a0152009c02d05ce002a008c009128e00444cf86c90c8e3a7a008c009128e004419a804e8023005c495801111ea00244a38713002626a400d8e530056009c4b4402b803600b40058ca50455009e2be802d0016266426785a51d46052c673401b802e24ac4d1802d0016004447a8f6d1216192c016800b003630d44bb401b801235244a3401780120ce44a340118012251c19c802d0b92006c1fc84df002e004400489470e2620a42df8e530dc6293c2da83ed096e236a00dc0170012251c38988290c96006c7298ec70079006e00489470e26192c46789770b9220a44d188c3032e25a200bc009128e1c4c2e48829002e242c32588cf12ee065c4b4839b0ad201a200bc92b005a367c005401180120042009c0130012251c01680170c2a04941fc40178012251c19c892b005a3ea400540138c2a18244d1861d12d2267c46080488013004c4d38009133e005c02682bd07b100260048088802f00244d480810026269c485802d00a5002600989a7005a002c004899f0036005c48583f9053600ac54b88f50052013a00dc0090026013200bc017005a004c4d38009133e006c5ff807d113a0e1c6d5401b8012267c00982bd134d005e016800b00de32741a1892a801300b40058027002e002447a801b05ce070c32a81551331006e004804317fd005e00989a700fe005c00d40279216004c4d386050212268a00dc8550105004e01789a3004e25a4016807f131e01d402d804f1052004c4cf86211fe2221c46181c307f20e1c4bb801b055e00e428e4013804e25a403a89a900b6013c0098619121611c4024402f8122009c03a89a9005a002c2e489690c1e) (ReplayFast.packedGroup 6 0x2e402b80cb02ea05ec0108ab700dd0096007808f016e02fc28e8077011206dc0654001843e0002011c2150001006600c8000803f086c000401d84120002007c05900010036000801900ed0006004807f001a00040168026801b0074047806b010e007c018808b017a0324275807f008e0f2c24a800f07e2003200ec01d0046021c018808b01921254093808307e201e200ec001005a01fc00e4011933a019c00b400f800200b4093801c801b02ec00840019fa601fc004808f005a0034007800109c602fc009800b124a25f46cf88fe801f023c2f1800f015a00f45cf8aa516ea367c06e8a00801f023c5d18aad1752023400740238aa601aa007cb771b3e0374502400d811e0024006803900d614cc2a9800f00460214072806502ea038c0504023801201ac2a9808f001e119c2868023005a002c00680a90072025469b80bf02ce34040788d531996380c628803f18fa1cbc398875f1dba044408681491abe367c009805e801b00240118039001a25fc49480bf011e00940078993134202b472a8013120d009605f808f004a2eec5e580ad0002138c06e902514250096014803b00062e640158024805301ac2998d9f1d5600960018b9913fa02b4000801309c5008e053804300720114004808f005a008c007804b0016018403180ad0002340c004808f017e02dc01c808900da024402e8013009d008e047806b0a66006c01180a3014a009405680011d560e1c0148049016500a604784e3017e1924026402380a201aa007c06b001e138c13d8000804303d441180b50759001e06280c1006e00cc011803907e602c4003802900a61be43238649004202e41e48db1006a01da014c00700720314060809f0bf602e2003c08f018a00dc01c83f300fe339403b80df016200b406180bf00d60d0c2718067042a0824233809d00521a1c0058075000e01f4017899117de25ba03ec097215e077403e40b1816202fc06640b18182030c05040ab81b202ac63380b518e502ae05580b11c89014e05f805280bb13ac63c82fc800b001402e40cb800a036a04bc005019500be0028096804f009c01740e5800a2a7a02fc00500bd038e080802e81c300140da802e81bb0b24017409f813e00ba06bc00510ad03566f5802e819b229401740bf8e1e00ba05bc6dd005d02ce0028b0c814f001449d401b800a006a052c005161d028e0028b06814300141a64099800a068a032c005033d018e002893e80c300144a2404b800a24f2022c0051281010e002891e80331bd40174001805e187c0178e7d0aa600146828039012a388c00080431c0601846678d9502a2058400c4001807202547118533000201140548c2313250116611897a8003001401c80951c463654000814902a602a4174400180023154682803f0a1a01146b780f321150116286800118aa341401f883f01ae34e200cc00502a602a44784001805e00e404a8e2300ca34140938e03042e087473f8ccf0c2e082c6db8e051b2a011402580010716326c0d480630e7e34e405b80f10031025645d802e80db034c06280d5096201b2049c6cf0da5021601788bb01520252035ce7d005d0166188802e80a314cc05f404d814e028c02640498db219742d880a90bc9010601d8886800b00bc30f802f000a0c8a012c57f0dae02a42974005805e0c640178eb90082146c002802500920f4c06e8839077a153c70186f3009e00e419c8058809300bc0028041004a1c5c65485af04d2081a002c02f0e2e01242d780051fdd012601780411d7201242a7808f00d632a2024c051009200bc30d8908809300bc028860d005e01041c38eb90a9e14cc48388ff120602a4056804880a30ce4017861b005e010404283bd1d72153c028800b0c1a0e1c04c80a1005e3ae42a780250082014400583bd0de61b3c28d8335009e024c47788f111d223b40e480a9015a36fa049c02f1d72015402083bd0a9e014400586cf103a26444be899b015a02a404940a1a146267204cc02f00823ae473f83bd0c1a146c01286f302ea02440278f6f044102160178005010a00bc02080251d72153c19a817b0c2e35b2049cd0919b205446d04085805e3ae42a780510082021430b8312810b00bc75c854f00a2002c020860d0d9e0094017861b0c2e09ec1d688ef11e223a40e480a91b7d01fe30b802e808300bc75c8041043a1bd4012871704020d92020c02f0c1a3ae437980250a9e021430d86170082320405283351a6a015432d806911e6260c2b5807b8b06265a020c02f0c1a3ae437a854f008101b62ff8082809b411c271403580ce0132012c02f0e2e3ae437a854f149e009470183bb00f601b477983351545009601787171d721bd452786f30c36153c19c802509c613ac033803480f3028403f4025805e3ae42a780250dea1834020c041008501a604c899312f602a44c885ab012500960178ca9005e183475c86f30dea146c2a78717149e0ce4232802500b20d7c0b08079025100960178eb90672175430686f30a36153c0288717009e076413586330b5e00940af832900d1016602c828e8143028405980cc81b73e347d585fa81b3390c72380af18e1035e078908a819f2fbc01d8514817702ec05080b1019b389c6b5855f1c41016602c8220817702ec71540cb91e2264c75d89408137026c17640bf80763aaa05dce310abe35ba05cc0890a3d)) (q (ReplayFast.packedGroup 4 0x267401d8de117da2424479847504f60012001c00d0046007c04780090032000c03f80630002002c03f802f00fe003c4938011015a001406e80e3000e2412002c00100fe004a001c00100fe010400d8003015a39542d3800511fa11d4009c3c509c6026c71e401180fe2642006c00100120c3a003c08100a900060048001003201fc04780390126001c05e80c909d6004461f800c8023001c05e8011017e019c009400780020064291851f002e001c00a80190172031406085fb011e138c00080190072024c055827b00f62afc06a40178032147c281852300fe004405f801300ce035c1e4813300ae02640b040138032147c28280b9002605ec6d84013803200040328523070e00e4049808f00fe02fc00b801307a601bc6008823015e03d200bc065070e09ec2718d93075a01ba008c07f005a002c01c8009012a0064000802500ee0e1c0108023003e007423a8011002e01ca008c009011e008400f8023003a11d40138905001e0344070865b017e01a40084027801e006405b80bf019602e2012c00f011e320403880a0803b00840048023003a0064007808f016e02fc05c85230a3e032c1df86bf0d86031c06880c101a6320412b81c101c21a1c318882104723192010c00f016e02fc004808f0002006404a802d09c600941c3805b0792) (ReplayFast.packedGroup 1 0x9005a01fc01c80030002000c4cd8003019e3c4a000c00112e1000e0008003001a008c00f808f0012006403f800b12ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30039 : (runProg 6 (evenMask 217) (s30039,get4 s30039 0) p30039).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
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
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h8 h12 h28 h30 h46 h54 h58 h61 h64 h74 h76 h84 h94 h95 h107 h110 h112 h116 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u31 := (R u95 Z1553 95)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3653 u208 208)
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
  have good : Claims4 f s30039 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3976 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z997 84),(R (R Z5278 u107 107) u112 112),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1822,Z6715,Z1822,Z1822⟩,⟨(R u116 Z2693 116),(R Z7690 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4498,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),Z5449,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1957,(R Z6889 u74 74),Z1957,Z1957⟩,(R u127 Z2865 127)⟩,⟨⟨(R u65 Z431 65),(R (R Z4776 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u95 Z1378 95),(R Z5623 u107 107),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R u121 Z2115 121),(R (R Z7130 u28 28) u74 74),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u127 (R u95 Z3246 95) 127)⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4872 u12 12) u76 76) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),Z5741,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2403,Z7405,Z2403,Z2403⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z4036 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1017 84),Z5319,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u116 Z1852 116),Z6758,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2713 116),(R Z7748 u28 28),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨Z291,Z4583,Z291,Z291⟩,⟨(R (R Z1207 u8 8) u20 20),Z5471,(R (R Z1207 u8 8) u20 20),(R (R Z1207 u8 8) u20 20)⟩,⟨(R u7 Z1990 7),(R Z6922 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2928⟩,⟨⟨(R Z545 u107 107),(R (R Z4801 u12 12) u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),Z5657,(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R (R Z2187 u74 74) u110 110),Z7208,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,Z3320⟩,⟨⟨(R Z808 u112 112),(R (R Z4895 u12 12) u76 76),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1732,(R (R Z5798 u107 107) u112 112),Z1732,Z1732⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z7469,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4244,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1070,Z5361,Z1070,Z1070⟩,⟨Z1874,Z6818,Z1874,Z1874⟩,⟨(R Z2770 u125 125),Z7823,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4662 u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1235,Z5504,Z1235,Z1235⟩,⟨Z2030,Z6975,Z2030,Z2030⟩,(R u121 Z2962 121)⟩,⟨⟨Z647,(R (R Z4833 u12 12) u76 76),Z647,Z647⟩,⟨(R u95 Z1591 95),(R Z5675 u107 107),(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨Z2253,Z7272,Z2253,Z2253⟩,Z3376⟩,⟨⟨Z859,Z5019,Z859,Z859⟩,⟨Z1757,(R Z5841 u112 112),Z1757,Z1757⟩,⟨(R u121 Z2547 121),Z7552,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4399,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1108,Z5406,Z1108,Z1108⟩,⟨Z1921,Z6859,Z1921,Z1921⟩,Z2829⟩,⟨⟨(R u71 Z365 71),(R (R Z4736 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1296,(R Z5570 u112 112),Z1296,Z1296⟩,⟨Z2072,(R Z7057 u74 74),Z2072,Z2072⟩,(R u121 Z3048 121)⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R (R Z4851 u12 12) u76 76),(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨(R u95 Z1641 95),Z5694,(R u95 Z1641 95),(R u95 Z1641 95)⟩,⟨Z2313,Z7326,Z2313,Z2313⟩,Z3424⟩,⟨⟨Z907,Z5237,Z907,Z907⟩,⟨Z1782,(R Z6146 u74 74),Z1782,Z1782⟩,⟨Z2632,Z7613,Z2632,Z2632⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3996 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5285 u112 112),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1829,Z6725,Z1829,Z1829⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7706,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4516,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),Z5454,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1966,(R Z6894 u74 74),Z1966,Z1966⟩,Z2878⟩,⟨⟨Z460,(R (R Z4781 u12 12) u76 76),Z460,Z460⟩,⟨Z1391,(R Z5634 u112 112),Z1391,Z1391⟩,⟨(R u121 Z2128 121),(R Z7153 u74 74),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u127 (R u95 Z3256 95) 127)⟩,⟨⟨Z768,(R (R Z4877 u12 12) u76 76),Z768,Z768⟩,⟨Z1713,(R Z5753 u107 107),Z1713,Z1713⟩,⟨(R Z2422 u63 63),Z7427,(R Z2422 u63 63),(R Z2422 u63 63)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4044 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1038,Z5328,Z1038,Z1038⟩,⟨(R u116 Z1856 116),(R Z6769 u28 28),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7753 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z296,(R Z4603 u107 107),Z296,Z296⟩,⟨(R u84 Z1215 84),(R Z5476 u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u7 Z1996 7),Z6928,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2945 57)⟩,⟨⟨Z615,(R (R Z4808 u12 12) u76 76),Z615,Z615⟩,⟨(R u95 Z1485 95),Z5661,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2198,Z7220,Z2198,Z2198⟩,Z3325⟩,⟨⟨(R u1 Z814 1),(R (R Z4901 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1738,(R Z5804 u107 107),Z1738,Z1738⟩,⟨Z2507,Z7478,Z2507,Z2507⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4287 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1075,(R Z5375 u112 112),Z1075,Z1075⟩,⟨Z1894,(R Z6829 u28 28),Z1894,Z1894⟩,(R u126 Z2806 126)⟩,⟨⟨(R u71 Z326 71),Z4679,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1248 57),Z5521,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2038,(R Z6993 u28 28),Z2038,Z2038⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z652,(R (R Z4838 u12 12) u76 76),Z652,Z652⟩,⟨(R u127 (R u95 Z1597 95) 127),(R Z5680 u112 112),(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R Z2264 u12 12),Z7289,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3384⟩,⟨⟨Z882,Z5196,Z882,Z882⟩,⟨Z1761,(R Z5850 u112 112),Z1761,Z1761⟩,⟨Z2560,(R Z7568 u28 28),Z2560,Z2560⟩,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4447,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1118,Z5432,Z1118,Z1118⟩,⟨Z1925,Z6869,Z1925,Z1925⟩,(R Z2847 u63 63)⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4742 u12 12) u76 76) u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1336 u94 94),Z5590,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2080 u112 112),(R Z7063 u74 74),(R Z2080 u112 112),(R Z2080 u112 112)⟩,Z3071⟩,⟨⟨(R u7 Z714 7),(R (R Z4857 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),Z5700,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7354 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3430⟩,⟨⟨Z915,Z5250,Z915,Z915⟩,⟨Z1790,(R Z6410 u28 28),Z1790,Z1790⟩,⟨(R u116 Z2642 116),Z7637,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4014 u12 12) u76 76) u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5296 u112 112),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R (R Z1839 u52 52) u164 164),(R (R Z6738 u28 28) u74 74),(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,⟨(R u116 Z2703 116),Z7722,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R Z268 u8 8),Z4543,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u71 Z1174 71),Z5461,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z1974 u110 110),(R Z6898 u74 74),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨(R Z514 u12 12),(R (R Z4787 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u84 Z1429 84),Z5641,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2145,(R Z7160 u74 74),Z2145,Z2145⟩,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R Z782 u8 8),(R (R (R Z4883 u12 12) u76 76) u112 112),(R Z782 u8 8),(R Z782 u8 8)⟩,⟨Z1720,(R Z5768 u112 112),Z1720,Z1720⟩,⟨(R Z2427 u63 63),(R Z7446 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4191,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1047,Z5352,Z1047,Z1047⟩,⟨(R u116 Z1860 116),Z6786,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2749,(R Z7760 u28 28),Z2749,Z2749⟩⟩,⟨⟨(R u7 Z309 7),Z4643,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1221 84),(R Z5481 u112 112),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u71 Z2012 71),Z6940,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2949 121)⟩,⟨⟨Z625,(R (R (R Z4819 u12 12) u76 76) u112 112),Z625,Z625⟩,⟨(R u95 Z1581 95),Z5666,(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R Z2212 u171 171),Z7241,(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3352⟩,⟨⟨(R u65 Z843 65),Z4992,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1744,(R Z5817 u112 112),Z1744,Z1744⟩,⟨(R u57 Z2518 57),(R Z7502 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4321,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1082,(R Z5388 u107 107),Z1082,Z1082⟩,⟨Z1900,(R Z6841 u28 28),Z1900,Z1900⟩,(R u126 Z2813 126)⟩,⟨⟨(R u71 Z330 71),Z4699,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1271 121),(R Z5525 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2047,(R Z6997 u28 28),Z2047,Z2047⟩,(R u57 Z3020 57)⟩,⟨⟨Z663,(R (R (R Z4842 u12 12) u76 76) u112 112),Z663,Z663⟩,⟨(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),Z5684,(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨(R (R Z2289 u107 107) u112 112),(R Z7297 u28 28),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,Z3390⟩,⟨⟨(R u84 Z892 84),Z5212,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1765,Z5860,Z1765,Z1765⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7589 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z3694⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z4476,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R Z1126 u94 94),(R Z5436 u112 112),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6875,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R Z2851 u63 63)⟩,⟨⟨(R u1 Z389 1),(R (R Z4746 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,Z5596,Z1341,Z1341⟩,⟨(R u57 Z2086 57),(R Z7075 u74 74),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z733 71),(R (R Z4863 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1680 u161 161),(R Z5710 u112 112),(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨Z2339,(R Z7359 u28 28),Z2339,Z2339⟩,Z3446⟩,⟨⟨(R Z938 u20 20),Z5254,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1813 u107 107),(R Z6550 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u116 Z2646 116),(R Z7647 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4022 u12 12) u76 76) u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1013 84),Z5315,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1848,(R Z6744 u74 74),Z1848,Z1848⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z7743 u28 28),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨Z287,Z4568,Z287,Z287⟩,⟨Z1191,(R Z5466 u112 112),Z1191,Z1191⟩,⟨(R u7 Z1981 7),Z6911,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2914⟩,⟨⟨(R Z540 u76 76),(R (R Z4793 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u84 Z1438 84),Z5653,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7182,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,(R u126 Z3305 126)⟩,⟨⟨Z798,(R (R (R Z4887 u12 12) u76 76) u112 112),Z798,Z798⟩,⟨Z1726,Z5780,Z1726,Z1726⟩,⟨Z2459,(R Z7450 u28 28),Z2459,Z2459⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4228 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1056,(R Z5356 u112 112),Z1056,Z1056⟩,⟨(R u116 Z1864 116),(R Z6808 u28 28),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2764,Z7799,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z316 7),(R Z4654 u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1225 84),(R Z5492 u112 112),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2019 71),(R Z6961 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2955 121)⟩,⟨⟨Z632,(R (R Z4828 u12 12) u76 76),Z632,Z632⟩,⟨(R u127 (R u95 Z1586 95) 127),Z5670,(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨Z2245,(R Z7252 u28 28),Z2245,Z2245⟩,Z3359⟩,⟨⟨(R u65 Z851 65),Z4996,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1752,Z5835,Z1752,Z1752⟩,⟨(R u121 Z2538 121),(R Z7527 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4340,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5397 u112 112),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1911,(R Z6845 u28 28),Z1911,Z1911⟩,Z2821⟩,⟨⟨(R u71 Z361 71),Z4716,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1279 121),Z5529,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2055 u8 8),Z7017,(R Z2055 u8 8),(R Z2055 u8 8)⟩,(R u57 Z3033 57)⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R (R Z4846 u12 12) u76 76),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5689 u112 112),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z7303,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,Z3417⟩,⟨⟨(R u84 Z902 84),Z5220,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1771,Z6002,Z1771,Z1771⟩,⟨Z2611,(R Z7593 u28 28),Z2611,Z2611⟩,Z3729⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4486 u112 112),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u7 Z1132 7),(R Z5445 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1951,(R Z6885 u74 74),Z1951,Z1951⟩,Z2855⟩,⟨⟨(R u65 Z424 65),(R (R Z4771 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1364 u28 28) u31 31) u155 155),Z5612,(R (R (R Z1364 u28 28) u31 31) u155 155),(R (R (R Z1364 u28 28) u31 31) u155 155)⟩,⟨(R u57 Z2095 57),(R (R Z7097 u28 28) u74 74),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4868 u12 12) u76 76) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),(R Z5723 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7383,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3471⟩,⟨⟨(R u84 Z945 84),(R Z5268 u107 107),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1817 u107 107),Z6638,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2655,Z7673,Z2655,Z2655⟩,Z3898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3984 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5281 u107 107),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1823,Z6716,Z1823,Z1823⟩,⟨(R u116 Z2695 116),(R Z7691 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4505,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),Z5450,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1960,(R Z6890 u74 74),Z1960,Z1960⟩,(R u127 Z2866 127)⟩,⟨⟨Z446,(R (R (R Z4777 u12 12) u76 76) u112 112),Z446,Z446⟩,⟨(R u95 Z1379 95),(R Z5625 u112 112),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u121 Z2117 121),(R (R Z7131 u28 28) u74 74),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u127 (R u95 Z3247 95) 127)⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R (R (R Z4873 u12 12) u76 76) u107 107),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u65 Z1704 65),Z5745,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2405,(R Z7413 u28 28),Z2405,Z2405⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4038 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R Z5320 u112 112),Z1023,Z1023⟩,⟨Z1853,Z6759,Z1853,Z1853⟩,⟨Z2719,(R Z7749 u28 28),Z2719,Z2719⟩⟩,⟨⟨Z293,Z4584,Z293,Z293⟩,⟨(R u84 Z1209 84),(R Z5473 u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1992 7),Z6925,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2939 57)⟩,⟨⟨Z599,(R (R Z4803 u12 12) u76 76),Z599,Z599⟩,⟨(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),Z5658,(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R (R Z2188 u74 74) u110 110),Z7209,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,Z3321⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R (R Z4896 u12 12) u76 76),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1734,(R (R Z5799 u107 107) u112 112),Z1734,Z1734⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7470,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4248,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1072,(R Z5366 u112 112),Z1072,Z1072⟩,⟨Z1879,(R Z6819 u28 28),Z1879,Z1879⟩,⟨(R Z2771 u125 125),Z7824,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4666 u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1239 57),Z5506,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2033,Z6976,Z2033,Z2033⟩,(R u121 Z2963 121)⟩,⟨⟨Z649,(R (R Z4834 u12 12) u76 76),Z649,Z649⟩,⟨(R u127 (R u95 Z1592 95) 127),(R Z5676 u107 107),(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨Z2254,Z7273,Z2254,Z2254⟩,Z3378⟩,⟨⟨Z864,(R (R Z5022 u107 107) u112 112),Z864,Z864⟩,⟨Z1758,(R Z5845 u112 112),Z1758,Z1758⟩,⟨(R u121 Z2550 121),Z7553,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4421,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1109,Z5413,Z1109,Z1109⟩,⟨Z1922,Z6864,Z1922,Z1922⟩,Z2832⟩,⟨⟨(R u71 Z366 71),(R (R Z4737 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5587,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2077 u112 112),(R (R Z7058 u28 28) u74 74),(R Z2077 u112 112),(R Z2077 u112 112)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z705,(R (R (R Z4852 u12 12) u76 76) u112 112),Z705,Z705⟩,⟨(R u95 Z1642 95),Z5695,(R u95 Z1642 95),(R u95 Z1642 95)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7337,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3425⟩,⟨⟨Z908,Z5247,Z908,Z908⟩,⟨Z1787,Z6206,Z1787,Z1787⟩,⟨Z2633,Z7623,Z2633,Z2633⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4002 u12 12) u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5290,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1831,(R Z6732 u74 74),Z1831,Z1831⟩,⟨(R u116 Z2700 116),Z7712,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4531,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z5455 u107 107),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z1969,(R Z6895 u74 74),Z1969,Z1969⟩,Z2888⟩,⟨⟨(R Z461 u12 12),(R (R Z4782 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1421,(R Z5636 u112 112),Z1421,Z1421⟩,⟨(R Z2131 u107 107),(R Z7154 u74 74),(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u127 (R u95 Z3257 95) 127)⟩,⟨⟨Z774,(R (R Z4878 u12 12) u76 76),Z774,Z774⟩,⟨Z1714,(R (R Z5754 u107 107) u112 112),Z1714,Z1714⟩,⟨Z2423,Z7428,Z2423,Z2423⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4084,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1041,Z5340,Z1041,Z1041⟩,⟨Z1857,Z6772,Z1857,Z1857⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7754 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z297,(R Z4610 u107 107),Z297,Z297⟩,⟨Z1217,(R Z5477 u107 107),Z1217,Z1217⟩,⟨(R u7 Z1997 7),Z6934,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2946 57)⟩,⟨⟨Z618,(R (R Z4811 u12 12) u76 76),Z618,Z618⟩,⟨(R u95 Z1487 95),(R Z5663 u107 107),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2200,Z7221,Z2200,Z2200⟩,Z3326⟩,⟨⟨(R u1 Z817 1),Z4935,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1739,(R Z5805 u107 107),Z1739,Z1739⟩,⟨(R u57 Z2509 57),Z7479,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4291,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1076,Z5380,Z1076,Z1076⟩,⟨Z1895,Z6832,Z1895,Z1895⟩,(R u126 Z2807 126)⟩,⟨⟨(R u71 Z327 71),Z4683,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1265 121),Z5522,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2041,(R Z6994 u28 28),Z2041,Z2041⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z653,(R (R Z4839 u12 12) u76 76),Z653,Z653⟩,⟨(R u127 (R u95 Z1598 95) 127),Z5681,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨(R Z2267 u12 12),Z7293,(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3385⟩,⟨⟨(R Z885 u20 20),(R Z5201 u112 112),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1762,Z5854,Z1762,Z1762⟩,⟨Z2570,Z7572,Z2570,Z2570⟩,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4470,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1121,Z5433,Z1121,Z1121⟩,⟨Z1928,Z6871,Z1928,Z1928⟩,Z2848⟩,⟨⟨(R u71 Z370 71),(R (R Z4743 u12 12) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1337 u74 74) u94 94),(R Z5591 u112 112),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R Z2081 u112 112),(R Z7064 u74 74),(R Z2081 u112 112),(R Z2081 u112 112)⟩,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4859 u12 12) u76 76) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),Z5702,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2332,(R Z7355 u28 28),Z2332,Z2332⟩,Z3441⟩,⟨⟨Z917,(R Z5251 u112 112),Z917,Z917⟩,⟨Z1791,Z6510,Z1791,Z1791⟩,⟨(R u116 Z2643 116),(R Z7644 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4016 u12 12) u76 76) u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1010 84),Z5298,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1845,(R Z6741 u74 74),Z1845,Z1845⟩,⟨(R u116 Z2704 116),Z7723,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R Z269 u8 8),Z4548,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z5462,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R Z1975 u110 110),(R Z6900 u74 74),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u116 Z2905 116)⟩,⟨⟨(R Z515 u12 12),(R (R Z4788 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u84 Z1431 84),Z5645,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2151,(R Z7162 u74 74),Z2151,Z2151⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R (R Z783 u8 8) u12 12),(R (R (R Z4884 u12 12) u76 76) u112 112),(R (R Z783 u8 8) u12 12),(R (R Z783 u8 8) u12 12)⟩,⟨Z1723,(R Z5769 u112 112),Z1723,Z1723⟩,⟨(R u127 Z2441 127),(R Z7447 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4211,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1049,Z5353,Z1049,Z1049⟩,⟨(R u116 Z1861 116),Z6787,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨Z2757,(R Z7763 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z312 7),Z4644,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1222,Z5486,Z1222,Z1222⟩,⟨(R u71 Z2013 71),Z6941,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2951 121)⟩,⟨⟨Z628,(R (R Z4823 u12 12) u76 76),Z628,Z628⟩,⟨(R u95 Z1582 95),Z5667,(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨Z2242,Z7242,Z2242,Z2242⟩,Z3353⟩,⟨⟨(R u65 Z845 65),(R Z4993 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1746,(R Z5821 u112 112),Z1746,Z1746⟩,⟨(R u57 Z2521 57),Z7516,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4323,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1088,(R Z5390 u112 112),Z1088,Z1088⟩,⟨Z1903,(R Z6842 u28 28),Z1903,Z1903⟩,(R u126 Z2815 126)⟩,⟨⟨(R u71 Z331 71),Z4703,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1274 121),Z5526,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2052 u8 8),Z7010,(R Z2052 u8 8),(R Z2052 u8 8)⟩,(R u57 Z3021 57)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z4843 u12 12) u76 76),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),Z5685,(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z7300,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,Z3412⟩,⟨⟨Z897,(R Z5213 u107 107),Z897,Z897⟩,⟨Z1767,Z5866,Z1767,Z1767⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z7590 u28 28),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,Z3696⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z4478 u107 107),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R Z1127 u94 94),Z5439,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6878,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,Z2852⟩,⟨⟨(R u1 Z392 1),(R (R Z4748 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1355,Z5598,Z1355,Z1355⟩,⟨(R u57 Z2089 57),(R Z7077 u74 74),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u116 Z3105 116)⟩,⟨⟨(R u71 Z736 71),(R (R Z4864 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1689 65),Z5715,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7370,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3449⟩,⟨⟨(R Z940 u20 20),Z5255,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1814,(R Z6554 u28 28),Z1814,Z1814⟩,⟨(R u116 Z2647 116),(R Z7648 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4024 u12 12) u76 76) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5316,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1849,(R Z6747 u74 74),Z1849,Z1849⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z7744 u28 28),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨Z288,Z4571,Z288,Z288⟩,⟨Z1197,Z5467,Z1197,Z1197⟩,⟨(R u7 Z1984 7),Z6913,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u116 Z2916 116)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4796 u12 12) u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1443 u76 76),(R Z5654 u107 107),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2164,(R Z7192 u28 28),Z2164,Z2164⟩,Z3317⟩,⟨⟨(R Z805 u76 76),(R (R Z4889 u12 12) u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1729,Z5784,Z1729,Z1729⟩,⟨Z2461,Z7461,Z2461,Z2461⟩,Z3525⟩⟩,⟨⟨⟨Z35,Z4231,Z35,Z35⟩,⟨Z1058,Z5357,Z1058,Z1058⟩,⟨Z1866,Z6811,Z1866,Z1866⟩,⟨(R Z2766 u125 125),Z7800,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),(R Z4655 u112 112),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R u84 Z1226 84),Z5494,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u71 Z2021 71),Z6964,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2956 121)⟩,⟨⟨Z635,(R (R (R Z4829 u12 12) u76 76) u107 107),Z635,Z635⟩,⟨(R u127 (R u95 Z1588 95) 127),(R Z5672 u107 107),(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨Z2247,(R Z7253 u28 28),Z2247,Z2247⟩,Z3372⟩,⟨⟨(R u65 Z853 65),Z5000,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1753,(R Z5838 u112 112),Z1753,Z1753⟩,⟨(R u121 Z2541 121),Z7540,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3649⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4342 u112 112),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5399 u112 112),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1914,(R Z6847 u28 28),Z1914,Z1914⟩,Z2825⟩,⟨⟨(R u71 Z362 71),Z4722,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1280 121),Z5530,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2057,(R Z7047 u74 74),Z2057,Z2057⟩,(R u57 Z3034 57)⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R (R Z4847 u12 12) u76 76),(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨(R u95 Z1637 95),(R Z5690 u112 112),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R (R Z2294 u76 76) u112 112),Z7314,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3418⟩,⟨⟨(R u84 Z903 84),Z5223,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1773,Z6014,Z1773,Z1773⟩,⟨Z2613,(R Z7594 u28 28),Z2613,Z2613⟩,Z3732⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4487 u112 112),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1135 7),Z5446,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1953,(R Z6886 u74 74),Z1953,Z1953⟩,(R u127 Z2856 127)⟩,⟨⟨(R u65 Z427 65),(R (R Z4772 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u95 Z1372 95),Z5614,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R u57 Z2097 57),(R Z7101 u74 74),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R (R (R (R Z4869 u12 12) u76 76) u107 107) u112 112),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u65 Z1698 65),Z5730,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2347 u125 125),Z7385,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3472⟩,⟨⟨(R u84 Z948 84),(R Z5270 u112 112),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1818,Z6654,Z1818,Z1818⟩,⟨Z2656,Z7675,Z2656,Z2656⟩,Z3927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3988 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5282 u107 107),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1825,(R Z6721 u28 28),Z1825,Z1825⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7692 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4507,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1158 71),Z5451,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1962,(R (R Z6891 u28 28) u74 74),Z1962,Z1962⟩,(R u127 Z2868 127)⟩,⟨⟨Z450,(R (R Z4778 u12 12) u76 76),Z450,Z450⟩,⟨(R u95 Z1384 95),Z5630,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R u121 Z2119 121),(R (R Z7132 u28 28) u74 74),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u127 Z3254 127)⟩,⟨⟨Z758,(R (R (R Z4874 u12 12) u76 76) u107 107),Z758,Z758⟩,⟨Z1706,Z5748,Z1706,Z1706⟩,⟨Z2406,Z7416,Z2406,Z2406⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4042 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1024,Z5323,Z1024,Z1024⟩,⟨(R u116 Z1854 116),Z6760,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2735,(R Z7750 u28 28),Z2735,Z2735⟩⟩,⟨⟨Z294,(R Z4592 u107 107),Z294,Z294⟩,⟨Z1210,(R (R Z5474 u107 107) u112 112),Z1210,Z1210⟩,⟨(R u7 Z1993 7),Z6926,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2940 57)⟩,⟨⟨Z609,(R (R (R Z4804 u12 12) u76 76) u107 107),Z609,Z609⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5659,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2194,Z7211,Z2194,Z2194⟩,Z3322⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z4898 u12 12) u76 76),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1735,(R (R Z5800 u107 107) u112 112),Z1735,Z1735⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z7474,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4256,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1073,Z5371,Z1073,Z1073⟩,⟨Z1883,Z6822,Z1883,Z1883⟩,⟨(R u126 Z2800 126),Z7827,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4668 u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1242 57),Z5509,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2035,Z6977,Z2035,Z2035⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z650,(R (R Z4835 u12 12) u76 76),Z650,Z650⟩,⟨(R u127 (R u95 Z1594 95) 127),(R Z5677 u107 107),(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨Z2256,Z7274,Z2256,Z2256⟩,Z3380⟩,⟨⟨Z869,(R Z5027 u107 107),Z869,Z869⟩,⟨Z1759,(R Z5847 u112 112),Z1759,Z1759⟩,⟨(R u121 Z2551 121),Z7554,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3668⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4427,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1112,Z5415,Z1112,Z1112⟩,⟨Z1923,Z6865,Z1923,Z1923⟩,Z2838⟩,⟨⟨(R u71 Z367 71),(R (R Z4739 u12 12) u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5588,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2078 u112 112),(R Z7061 u74 74),(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u7 Z707 7),(R (R Z4853 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1658 u94 94),Z5696,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7346,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3427⟩,⟨⟨Z909,Z5248,Z909,Z909⟩,⟨Z1788,Z6210,Z1788,Z1788⟩,⟨(R (R Z2634 u52 52) u179 179),(R Z7633 u28 28),(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4006 u12 12) u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z1007 84),(R Z5292 u112 112),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1833,(R Z6733 u74 74),Z1833,Z1833⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7718,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨Z247,Z4535,Z247,Z247⟩,⟨(R u71 Z1171 71),(R Z5457 u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1971 u110 110),(R Z6896 u74 74),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨(R Z462 u12 12),(R (R Z4784 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u84 Z1422 84),Z5639,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2136,(R Z7158 u74 74),Z2136,Z2136⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R (R Z779 u8 8) u12 12),(R (R Z4880 u12 12) u76 76),(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨Z1717,(R Z5757 u107 107),Z1717,Z1717⟩,⟨(R Z2425 u63 63),Z7437,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4098,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1044,Z5342,Z1044,Z1044⟩,⟨(R u116 Z1858 116),Z6773,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7755 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z298,(R Z4614 u107 107),Z298,Z298⟩,⟨(R u84 Z1219 84),(R Z5478 u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2007 71),(R Z6936 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2947 57)⟩,⟨⟨Z620,(R (R Z4814 u12 12) u76 76),Z620,Z620⟩,⟨Z1490,Z5664,Z1490,Z1490⟩,⟨Z2207,Z7223,Z2207,Z2207⟩,Z3328⟩,⟨⟨(R u1 Z819 1),Z4940,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1740,(R Z5812 u107 107),Z1740,Z1740⟩,⟨(R u57 Z2512 57),(R Z7491 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4299,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1077,(R (R Z5383 u107 107) u112 112),Z1077,Z1077⟩,⟨Z1897,Z6833,Z1897,Z1897⟩,(R u126 Z2809 126)⟩,⟨⟨(R u71 Z328 71),Z4688,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1268 121),(R Z5523 u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2042,(R Z6995 u28 28),Z2042,Z2042⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z654,(R (R (R Z4840 u12 12) u76 76) u107 107),Z654,Z654⟩,⟨(R u95 Z1600 95),Z5682,(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R Z2268 u12 12),Z7295,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3386⟩,⟨⟨(R Z887 u20 20),Z5210,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1763,Z5855,Z1763,Z1763⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z7578 u28 28),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4473,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1123 u94 94),(R Z5434 u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1931,Z6873,Z1931,Z1931⟩,(R Z2849 u63 63)⟩,⟨⟨Z386,(R (R (R Z4744 u12 12) u76 76) u112 112),Z386,Z386⟩,⟨(R (R Z1339 u74 74) u94 94),Z5592,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨(R Z2082 u112 112),(R Z7070 u74 74),(R Z2082 u112 112),(R Z2082 u112 112)⟩,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4861 u12 12) u76 76) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),Z5703,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2334,(R Z7356 u28 28),Z2334,Z2334⟩,Z3443⟩,⟨⟨Z928,Z5252,Z928,Z928⟩,⟨Z1792,(R Z6538 u28 28),Z1792,Z1792⟩,⟨(R u116 Z2644 116),(R Z7645 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4018 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5301,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1846,(R Z6742 u74 74),Z1846,Z1846⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z7741 u28 28),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4556 u107 107),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1182,(R Z5464 u107 107),Z1182,Z1182⟩,⟨(R Z1976 u110 110),(R Z6907 u28 28),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u116 Z2909 116)⟩,⟨⟨(R Z517 u12 12),(R (R (R Z4790 u12 12) u76 76) u107 107),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1433,Z5648,Z1433,Z1433⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z7163 u74 74),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,(R u126 Z3301 126)⟩,⟨⟨(R (R Z784 u8 8) u12 12),(R (R (R Z4885 u12 12) u76 76) u112 112),(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,⟨Z1724,(R Z5772 u112 112),Z1724,Z1724⟩,⟨(R u127 Z2443 127),(R Z7448 u28 28),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4212,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1051,(R Z5354 u107 107),Z1051,Z1051⟩,⟨Z1862,Z6789,Z1862,Z1862⟩,⟨Z2758,(R Z7765 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z314 7),(R Z4649 u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1223,(R Z5488 u112 112),Z1223,Z1223⟩,⟨(R u71 Z2016 71),Z6942,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2952 121)⟩,⟨⟨Z629,(R (R Z4824 u12 12) u76 76),Z629,Z629⟩,⟨(R u127 (R u95 Z1583 95) 127),Z5668,(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨Z2243,Z7244,Z2243,Z2243⟩,Z3355⟩,⟨⟨(R u65 Z847 65),Z4994,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1749,Z5826,Z1749,Z1749⟩,⟨(R u57 Z2524 57),(R Z7525 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4332,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5393,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1905,(R Z6843 u28 28),Z1905,Z1905⟩,(R u126 Z2816 126)⟩,⟨⟨(R u71 Z332 71),Z4704,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1276 121),Z5527,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2053 u8 8),Z7011,(R Z2053 u8 8),(R Z2053 u8 8)⟩,(R u57 Z3022 57)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z4844 u12 12) u76 76),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),(R Z5687 u112 112),(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z7301,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,Z3413⟩,⟨⟨Z899,(R Z5215 u112 112),Z899,Z899⟩,⟨Z1768,Z5869,Z1768,Z1768⟩,⟨(R u116 Z2598 116),(R Z7591 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3725⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4482,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1128 u94 94),Z5443,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6880,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u127 Z2853 127)⟩,⟨⟨(R u1 Z395 1),(R (R Z4749 u12 12) u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1361,Z5606,Z1361,Z1361⟩,⟨(R u57 Z2091 57),(R Z7078 u74 74),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u116 Z3117 116)⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R (R Z4865 u12 12) u76 76),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u65 Z1692 65),(R (R Z5718 u107 107) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7377,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3469⟩,⟨⟨(R Z941 u20 20),Z5256,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1815 u107 107),Z6602,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u116 Z2649 116),Z7667,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4028 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5317,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u116 Z1850 116),(R Z6754 u28 28),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z7745 u28 28),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨Z289,Z4576,Z289,Z289⟩,⟨(R (R Z1203 u8 8) u20 20),Z5468,(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,⟨(R u7 Z1986 7),Z6918,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u116 Z2921 116)⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4797 u12 12) u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1447,Z5655,Z1447,Z1447⟩,⟨(R Z2183 u110 110),Z7195,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3318⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R Z4891 u12 12) u76 76),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1730,Z5786,Z1730,Z1730⟩,⟨Z2463,Z7463,Z2463,Z2463⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4239,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1064,Z5358,Z1064,Z1064⟩,⟨Z1871,Z6812,Z1871,Z1871⟩,⟨(R Z2767 u125 125),Z7808,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4658 u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1228,Z5497,Z1228,Z1228⟩,⟨(R u71 Z2022 71),Z6965,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2957 121)⟩,⟨⟨Z644,(R (R (R Z4831 u12 12) u76 76) u112 112),Z644,Z644⟩,⟨(R u127 (R u95 Z1589 95) 127),(R (R Z5673 u107 107) u112 112),(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨Z2248,Z7265,Z2248,Z2248⟩,Z3373⟩,⟨⟨(R u65 Z854 65),(R Z5012 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1755,(R Z5839 u112 112),Z1755,Z1755⟩,⟨(R u121 Z2542 121),Z7546,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3651⟩⟩,⟨⟨⟨Z88,(R Z4344 u112 112),Z88,Z88⟩,⟨Z1103,(R Z5400 u112 112),Z1103,Z1103⟩,⟨Z1919,Z6856,Z1919,Z1919⟩,Z2826⟩,⟨⟨(R u71 Z363 71),Z4724,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1282,Z5540,Z1282,Z1282⟩,⟨Z2059,(R Z7054 u74 74),Z2059,Z2059⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4849 u12 12) u76 76),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u95 Z1638 95),(R Z5691 u112 112),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨Z2295,(R Z7322 u28 28),Z2295,Z2295⟩,Z3420⟩,⟨⟨(R u84 Z904 84),Z5233,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1777,(R Z6030 u74 74),Z1777,Z1777⟩,⟨Z2629,(R Z7596 u28 28),Z2629,Z2629⟩,Z3750⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4489,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5447 u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1954,(R Z6887 u74 74),Z1954,Z1954⟩,(R u127 Z2862 127)⟩,⟨⟨(R u65 Z428 65),(R (R Z4774 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u95 Z1373 95),Z5615,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R u57 Z2099 57),(R Z7112 u74 74),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4870 u12 12) u76 76) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1700 65),(R Z5732 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2401,Z7387,Z2401,Z2401⟩,Z3475⟩,⟨⟨(R u84 Z952 84),Z5272,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1819,Z6662,Z1819,Z1819⟩,⟨Z2659,Z7677,Z2659,Z2659⟩,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3992 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1004 84),(R Z5283 u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1827,Z6724,Z1827,Z1827⟩,⟨(R u116 Z2697 116),(R Z7693 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4508,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z5452,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z1963,(R Z6893 u74 74),Z1963,Z1963⟩,Z2874⟩,⟨⟨Z459,(R (R Z4779 u12 12) u76 76),Z459,Z459⟩,⟨(R u95 Z1386 95),(R Z5632 u112 112),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R u121 Z2126 121),(R (R Z7133 u28 28) u74 74),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u127 (R u95 Z3255 95) 127)⟩,⟨⟨Z761,(R (R (R Z4876 u12 12) u76 76) u112 112),Z761,Z761⟩,⟨Z1712,Z5750,Z1712,Z1712⟩,⟨Z2408,Z7417,Z2408,Z2408⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4043 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1032,Z5324,Z1032,Z1032⟩,⟨Z1855,Z6764,Z1855,Z1855⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7751 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z295,(R (R Z4594 u107 107) u112 112),Z295,Z295⟩,⟨Z1212,(R Z5475 u107 107),Z1212,Z1212⟩,⟨(R u7 Z1995 7),Z6927,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2941 57)⟩,⟨⟨Z611,(R (R Z4807 u12 12) u76 76),Z611,Z611⟩,⟨(R u95 Z1484 95),Z5660,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2196,(R Z7217 u28 28),Z2196,Z2196⟩,Z3323⟩,⟨⟨Z811,(R (R Z4899 u12 12) u76 76),Z811,Z811⟩,⟨Z1737,(R Z5803 u107 107),Z1737,Z1737⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z7476,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4271,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1074,(R Z5373 u107 107),Z1074,Z1074⟩,⟨Z1893,Z6823,Z1893,Z1893⟩,⟨(R u126 Z2803 126),Z7843,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4675,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1245 57),Z5519,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2036,Z6986,Z2036,Z2036⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z651,(R (R Z4836 u12 12) u76 76),Z651,Z651⟩,⟨(R u127 (R u95 Z1595 95) 127),(R Z5678 u107 107),(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨Z2259,Z7283,Z2259,Z2259⟩,Z3382⟩,⟨⟨Z873,(R Z5040 u112 112),Z873,Z873⟩,⟨Z1760,(R Z5848 u112 112),Z1760,Z1760⟩,⟨Z2556,Z7557,Z2556,Z2556⟩,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4442 u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1114,Z5431,Z1114,Z1114⟩,⟨Z1924,Z6866,Z1924,Z1924⟩,(R Z2846 u63 63)⟩,⟨⟨(R u71 Z368 71),(R (R Z4741 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5589 u107 107),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2079,(R Z7062 u74 74),Z2079,Z2079⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z710 7),(R (R Z4856 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1659,Z5698,Z1659,Z1659⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7347,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3428⟩,⟨⟨Z910,(R Z5249 u107 107),Z910,Z910⟩,⟨Z1789,(R Z6362 u28 28),Z1789,Z1789⟩,⟨(R u116 Z2640 116),Z7636,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4012 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1008 84),(R Z5294 u112 112),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1836,(R Z6735 u74 74),Z1836,Z1836⟩,⟨(R u116 (R u84 Z2702 84) 116),Z7720,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨Z267,Z4539,Z267,Z267⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5459,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R Z1972 u110 110),(R Z6897 u74 74),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨(R Z464 u12 12),(R (R Z4786 u12 12) u76 76),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1424,Z5640,Z1424,Z1424⟩,⟨Z2140,(R Z7159 u74 74),Z2140,Z2140⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R (R Z780 u8 8) u12 12),(R (R Z4881 u12 12) u76 76),(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨Z1718,Z5766,Z1718,Z1718⟩,⟨(R Z2426 u63 63),Z7438,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4116,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1046,(R Z5345 u112 112),Z1046,Z1046⟩,⟨Z1859,(R Z6783 u28 28),Z1859,Z1859⟩,⟨Z2748,(R Z7759 u28 28),Z2748,Z2748⟩⟩,⟨⟨(R u7 Z308 7),Z4641,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1220 84),(R Z5479 u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2010 71),Z6939,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨Z621,(R (R (R Z4817 u12 12) u76 76) u107 107),Z621,Z621⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5665 u112 112),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2210 u171 171),Z7232,(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3351⟩,⟨⟨(R u1 Z823 1),Z4989,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1743,(R Z5814 u107 107),Z1743,Z1743⟩,⟨(R u57 Z2515 57),Z7495,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4303,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1079,(R Z5387 u107 107),Z1079,Z1079⟩,⟨Z1899,(R Z6840 u28 28),Z1899,Z1899⟩,(R u126 Z2812 126)⟩,⟨⟨(R u71 Z329 71),Z4695,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1270 121),Z5524,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2044,(R Z6996 u28 28),Z2044,Z2044⟩,Z3018⟩,⟨⟨Z657,(R (R Z4841 u12 12) u76 76),Z657,Z657⟩,⟨Z1606,Z5683,Z1606,Z1606⟩,⟨Z2282,Z7296,Z2282,Z2282⟩,Z3388⟩,⟨⟨(R u84 Z891 84),Z5211,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1764,Z5858,Z1764,Z1764⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z7582,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,Z3692⟩⟩,⟨⟨⟨Z141,Z4475,Z141,Z141⟩,⟨(R Z1124 u94 94),Z5435,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1937,Z6874,Z1937,Z1937⟩,(R Z2850 u63 63)⟩,⟨⟨Z387,(R (R Z4745 u12 12) u76 76),Z387,Z387⟩,⟨(R (R Z1340 u74 74) u94 94),Z5594,(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2083,(R (R Z7072 u28 28) u74 74),Z2083,Z2083⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z723 7),(R (R Z4862 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1675 1),Z5705,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2336,(R Z7357 u28 28),Z2336,Z2336⟩,Z3445⟩,⟨⟨Z935,Z5253,Z935,Z935⟩,⟨Z1803,(R Z6542 u28 28),Z1803,Z1803⟩,⟨(R u116 Z2645 116),(R Z7646 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4020 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5308,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u116 Z1847 116),(R Z6743 u74 74),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z7742 u28 28),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R Z271 u8 8),(R Z4564 u112 112),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1184,Z5465,Z1184,Z1184⟩,⟨Z1977,Z6910,Z1977,Z1977⟩,(R u116 Z2910 116)⟩,⟨⟨Z519,(R (R (R Z4792 u12 12) u76 76) u112 112),Z519,Z519⟩,⟨(R u84 Z1435 84),Z5650,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7181,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,(R u126 Z3303 126)⟩,⟨⟨Z787,(R (R (R Z4886 u12 12) u76 76) u112 112),Z787,Z787⟩,⟨Z1725,Z5777,Z1725,Z1725⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z7449 u28 28),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4227 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1053,Z5355,Z1053,Z1053⟩,⟨(R u116 Z1863 116),Z6800,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2761,Z7798,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z315 7),(R Z4651 u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1224,(R Z5491 u112 112),Z1224,Z1224⟩,⟨(R u71 Z2018 71),Z6953,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2953 121)⟩,⟨⟨Z631,(R (R Z4826 u12 12) u76 76),Z631,Z631⟩,⟨(R u95 Z1584 95),Z5669,(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨Z2244,(R Z7250 u28 28),Z2244,Z2244⟩,Z3357⟩,⟨⟨(R u65 Z849 65),(R Z4995 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1750,Z5833,Z1750,Z1750⟩,⟨(R u57 Z2525 57),(R Z7526 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4336 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5395,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1909,(R Z6844 u28 28),Z1909,Z1909⟩,(R u126 Z2818 126)⟩,⟨⟨(R u71 Z333 71),Z4711,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1277 121),Z5528,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2054 u8 8),Z7016,(R Z2054 u8 8),(R Z2054 u8 8)⟩,(R u57 Z3032 57)⟩,⟨⟨Z680,(R (R Z4845 u12 12) u76 76),Z680,Z680⟩,⟨(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R Z5688 u112 112),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160)⟩,⟨(R (R Z2292 u76 76) u107 107),Z7302,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3415⟩,⟨⟨(R u84 Z901 84),Z5218,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1770,(R Z5990 u28 28),Z1770,Z1770⟩,⟨(R u116 Z2602 116),(R Z7592 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3727⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R Z4485 u112 112),(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1129,Z5444,Z1129,Z1129⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6884 u74 74),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,Z2854⟩,⟨⟨(R u1 Z398 1),(R (R Z4768 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1363 u28 28) u31 31) u155 155),Z5611,(R (R (R Z1363 u28 28) u31 31) u155 155),(R (R (R Z1363 u28 28) u31 31) u155 155)⟩,⟨(R u57 Z2093 57),(R Z7089 u74 74),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3120⟩,⟨⟨(R u71 Z740 71),(R (R Z4866 u12 12) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1694 65),(R Z5722 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7378,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3470⟩,⟨⟨(R Z942 u20 20),Z5266,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1816 u107 107),Z6614,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2651,Z7668,Z2651,Z2651⟩,(R (R Z3895 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4030 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5318 u107 107),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1851,Z6757,Z1851,Z1851⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z7747 u28 28),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨Z290,Z4581,Z290,Z290⟩,⟨(R (R Z1205 u8 8) u20 20),Z5470,(R (R Z1205 u8 8) u20 20),(R (R Z1205 u8 8) u20 20)⟩,⟨(R u7 Z1987 7),Z6920,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u116 Z2923 116)⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4800 u12 12) u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1464,(R Z5656 u112 112),Z1464,Z1464⟩,⟨(R (R Z2185 u74 74) u110 110),Z7196,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,Z3319⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R (R Z4892 u12 12) u76 76),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1731,(R (R Z5796 u107 107) u112 112),Z1731,Z1731⟩,⟨Z2472,Z7468,Z2472,Z2472⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4243,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1067,Z5360,Z1067,Z1067⟩,⟨Z1873,Z6814,Z1873,Z1873⟩,⟨(R Z2769 u125 125),Z7822,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4659 u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1232,Z5503,Z1232,Z1232⟩,⟨(R u71 Z2023 71),(R Z6972 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2961 121)⟩,⟨⟨Z646,(R (R Z4832 u12 12) u76 76),Z646,Z646⟩,⟨(R u95 Z1590 95),(R Z5674 u107 107),(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨Z2250,Z7268,Z2250,Z2250⟩,Z3375⟩,⟨⟨(R u65 Z856 65),(R Z5014 u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1756,(R Z5840 u112 112),Z1756,Z1756⟩,⟨(R u121 Z2544 121),Z7547,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4379,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1105,(R Z5401 u112 112),Z1105,Z1105⟩,⟨Z1920,Z6858,Z1920,Z1920⟩,Z2828⟩,⟨⟨(R u71 Z364 71),(R (R Z4734 u12 12) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1288,Z5549,Z1288,Z1288⟩,⟨Z2069,(R Z7056 u74 74),Z2069,Z2069⟩,(R u121 Z3046 121)⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z4850 u12 12) u76 76) u107 107),(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨(R u95 Z1640 95),Z5693,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨Z2310,Z7325,Z2310,Z2310⟩,Z3422⟩,⟨⟨(R u84 Z905 84),Z5235,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1779,Z6074,Z1779,Z1779⟩,⟨Z2630,Z7605,Z2630,Z2630⟩,Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4491,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),Z5448,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1956,(R Z6888 u74 74),Z1956,Z1956⟩,Z2864⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4775 u12 12) u76 76) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1375,(R (R Z5618 u107 107) u112 112),Z1375,Z1375⟩,⟨(R u57 Z2100 57),(R Z7122 u74 74),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u127 (R u95 Z3244 95) 127)⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R (R (R Z4871 u12 12) u76 76) u107 107),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u65 Z1701 65),(R Z5736 u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2402,Z7404,Z2402,Z2402⟩,Z3489⟩,⟨⟨Z969,Z5275,Z969,Z969⟩,⟨Z1820,(R Z6713 u74 74),Z1820,Z1820⟩,⟨Z2665,(R Z7689 u28 28),Z2665,Z2665⟩,(R Z3947 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30039 ok30039)
