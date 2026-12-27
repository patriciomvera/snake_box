import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s39992 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211609) (lf 936849888971980842) (lf 57349)) (node (lf 6375596059) (lf 8412580074508629049372) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 9150612004428334268512) (lf 14161633475) (lf 14161633475)) (node (lf 15369789635) (lf 7010456379322219577356) (lf 15369789635) (lf 15369789635))) (node (node (lf 1253513) (lf 12080701492) (lf 936857580050448454) (lf 1253513)) (node (lf 1324083581831888902) (lf 1026915281496997932) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 14698504387) (lf 1103475377260806166) (lf 14698504387) (lf 14698504387)) (node (lf 1941677) (lf 6493992585651732906004) (lf 1941677) (lf 1941677))) (node (node (lf 14027202705) (lf 1117009263874179083) (lf 14027202705) (lf 14027202705)) (node (lf 7449485359) (lf 112163071557696) (lf 7449485359) (lf 7449485359)) (node (lf 16174948557) (lf 16443179096) (lf 16174948557) (lf 16174948557)) (node (lf 2007221) (lf 101165136805910) (lf 2007221) (lf 2007221))) (node (node (lf 48930482233367) (lf 8486340027006813945880) (lf 48930482233367) (lf 48930482233367)) (node (lf 1098979476296204436) (lf 9150539929242110165056) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 50033282596890) (lf 74773770272776) (lf 50033282596890) (lf 50033282596890)) (node (lf 3178773) (lf 111063023042592) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597573) (lf 3285391) (lf 999900284157935664) (lf 1597573)) (node (lf 53330676293661) (lf 8486511165991677591580) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907840311491) (lf 1117024657439916144) (lf 125907840311491) (lf 125907840311491)) (node (lf 1099008066820260036) (lf 1071933684510359564) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 95118293049477) (lf 12885426187) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416589961) (lf 8412553066105004310580) (lf 12416589961) (lf 12416589961)) (node (lf 130305886871693) (lf 134701180551200) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175194343) (lf 891813891221798932) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161240211) (lf 125353386295396) (lf 14161240211) (lf 14161240211)) (node (lf 16040583343) (lf 13691240524) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 1103492972668338246) (lf 14295916691) (lf 14295916691)) (node (lf 140754200477940) (lf 765696601867157530) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 101165338640520) (lf 8412670144302153367576) (lf 101165338640520) (lf 101165338640520)) (node (lf 105015911276699) (lf 9150666030031676768320) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832853149) (lf 855785093397463048) (lf 14832853149) (lf 14832853149)) (node (lf 3326235) (lf 936859778536783904) (lf 3326235) (lf 3326235)))) (node (node (node (lf 2483200005) (lf 954846692946640920) (lf 1071961177267748926) (lf 2483200005)) (node (lf 11476967587) (lf 7822230229749414133804) (lf 11476967587) (lf 11476967587)) (node (lf 1468229558381068294) (lf 134699302060040) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 135805726941383) (lf 936849886958714892) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 647179) (lf 1032203) (lf 647179) (lf 647179)) (node (lf 11611234467) (lf 8412670159695316156468) (lf 11611234467) (lf 11611234467)) (node (lf 6376005711) (lf 1103489671851704356) (lf 6376005711) (lf 6376005711)) (node (lf 141303419363537) (lf 1071938082557329428) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 117108525670547) (lf 8855139800492854706200) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879686289) (lf 131956428636256) (lf 11879686289) (lf 11879686289)) (node (lf 121510330671253) (lf 5460866824533992112136) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249018097) (lf 101165405241370) (lf 17249018097) (lf 17249018097))) (node (node (lf 120409073868947) (lf 8855473066865280729112) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691405471) (lf 8855473095452583051340) (lf 106115691405471) (lf 106115691405471)) (node (lf 12913288357932668928030) (lf 999873891047030792) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3195179) (lf 855785095276511268) (lf 3195179) (lf 3195179)))) (node (node (node (lf 319495) (lf 954848888546885643) (lf 114361558171728) (lf 319495)) (node (lf 12148056227) (lf 9150422824656682041388) (lf 12148056227) (lf 12148056227)) (node (lf 114362498449544) (lf 134700106776596) (lf 114362498449544) (lf 114362498449544)) (node (lf 1621361844068098148) (lf 76972793987084) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 1187857) (lf 1080969472745799744) (lf 1187857) (lf 1187857)) (node (lf 97318390292621) (lf 8855473082258443518004) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714439) (lf 134701583761450) (lf 16040714439) (lf 16040714439)) (node (lf 679987) (lf 828752501456273430) (lf 679987) (lf 679987))) (node (node (lf 7822230220957683957892) (lf 8486313005409049673752) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550824099) (lf 8855301948771138011194) (lf 12550824099) (lf 12550824099)) (node (lf 135254024700054) (lf 6124994647185017716744) (lf 135254024700054) (lf 135254024700054)) (node (lf 3227913) (lf 90165859352608) (lf 3227913) (lf 3227913))) (node (node (lf 86322065875085) (lf 8855247889082935050268) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115624272048) (lf 9150621005030519259220) (lf 106115624272048) (lf 106115624272048)) (node (lf 53332622901280) (lf 666609717644263436) (lf 53332622901280) (lf 53332622901280)) (node (lf 3162439) (lf 891813892429758502) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548869) (lf 3162463) (lf 855777393594843178) (lf 548869)) (node (lf 10671579287) (lf 864776898818342940) (lf 10671579287) (lf 10671579287)) (node (lf 46734412128323) (lf 1035951068054077536) (lf 46734412128323) (lf 46734412128323)) (node (lf 15504007331) (lf 8191048000041778364428) (lf 15504007331) (lf 15504007331))) (node (node (lf 614411) (lf 918833285130780683) (lf 1071967769371279434) (lf 614411)) (node (lf 15503515811) (lf 102266661453876) (lf 15503515811) (lf 15503515811)) (node (lf 44535388921869) (lf 1103489670912180246) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906676941) (lf 738671708655091732) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812111379) (lf 1080983764853276683) (lf 1812111379) (lf 1812111379)) (node (lf 4228243495) (lf 125357211287616) (lf 4228243495) (lf 4228243495)) (node (lf 132505178579089) (lf 1103489673596534846) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523800679) (lf 7305766419586253045782) (lf 8523800679) (lf 8523800679))) (node (node (lf 48929945329673) (lf 8412580072309605793816) (lf 48929945329673) (lf 48929945329673)) (node (lf 16711622837) (lf 9150566950839874437184) (lf 16711622837) (lf 16711622837)) (node (lf 122610245066955) (lf 828752500516749320) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326229) (lf 12348882976) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335443) (lf 3252619) (lf 8781505959779352690736) (lf 1335443)) (node (lf 87045020344130017658339344) (lf 8486529180390187106332) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 13758931077) (lf 134699301470216) (lf 13758931077) (lf 13758931077)) (node (lf 1099008066820014244) (lf 828753600296828940) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 774704907479523460) (lf 15033491552) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 101166211170440) (lf 8043645206227906461748) (lf 101166211170440) (lf 101166211170440)) (node (lf 121510062301325) (lf 134702925594656) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040911023) (lf 855765298966937620) (lf 16040911023) (lf 16040911023))) (node (node (lf 29139004497941) (lf 126452897923174) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446957) (lf 126458065109076) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698569923) (lf 134703731114058) (lf 14698569923) (lf 14698569923)) (node (lf 2105589) (lf 909811792090497050) (lf 2105589) (lf 2105589))) (node (node (lf 85231410240267290920763402) (lf 954846692342661144) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 104466155454618) (lf 8855392030659290234956) (lf 104466155454618) (lf 104466155454618)) (node (lf 14832804045) (lf 101164197281800) (lf 14832804045) (lf 14832804045)) (node (lf 3277089) (lf 114356189265952) (lf 3277089) (lf 3277089)))) (node (node (node (lf 10000343173) (lf 1080947482513244184) (lf 107764488405060) (lf 10000343173)) (node (lf 12013854883) (lf 810742499382820908) (lf 12013854883) (lf 12013854883)) (node (lf 1630403) (lf 1103466580496564236) (lf 1630403) (lf 1630403)) (node (lf 1108016365720846534) (lf 7453340366678639755276) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 81605370723245044590002182) (lf 981886979388424203) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550758563) (lf 954862085505450036) (lf 12550758563) (lf 12550758563)) (node (lf 7449731147) (lf 1103503965503078436) (lf 7449731147) (lf 7449731147)) (node (lf 141303419117745) (lf 7453178242589612261398) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 117108525703317) (lf 94568200896536) (lf 117108525703317) (lf 117108525703317)) (node (lf 132503030833297) (lf 131956697071716) (lf 132503030833297) (lf 132503030833297)) (node (lf 9003002017000365523092) (lf 6272523563778688778248) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248952513) (lf 891797394520850458) (lf 17248952513) (lf 17248952513))) (node (node (lf 981886983818403986) (lf 1080947481909264408) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 864796144299262110) (lf 1117004866230616140) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123710025195679) (lf 6051198665889813790732) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211569) (lf 855774095059959844) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1368199) (lf 1116978477548142603) (lf 122058139566174) (lf 1368199)) (node (lf 125906229436579) (lf 8265096202707324796972) (lf 125906229436579) (lf 125906229436579)) (node (lf 13960249480) (lf 134702523645972) (lf 13960249480) (lf 13960249480)) (node (lf 16040878283) (lf 828744804740546580) (lf 16040878283) (lf 16040878283))) (node (node (lf 5435957261) (lf 105562176995392) (lf 5435957261) (lf 5435957261)) (node (lf 97318390243469) (lf 1080962875072053300) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192781) (lf 1103490772168654896) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007251) (lf 7010510428015306260502) (lf 2007251) (lf 2007251))) (node (node (lf 10256524826167014998022) (lf 102264782405656) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3557179428) (lf 9150539925943575281722) (lf 3557179428) (lf 3557179428)) (node (lf 53332287332377) (lf 7010438362724686807048) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178765) (lf 91265370996768) (lf 3178765) (lf 3178765))) (node (node (lf 86321998758028) (lf 105563585773596) (lf 86321998758028) (lf 86321998758028)) (node (lf 140750441873584) (lf 1117009264277127252) (lf 140750441873584) (lf 140750441873584)) (node (lf 141302345490641) (lf 6272568601973985820684) (lf 141302345490641) (lf 141302345490641)) (node (lf 3293511) (lf 999900283486847014) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548875) (lf 3342687) (lf 909820589123387434) (lf 548875)) (node (lf 14966579351) (lf 8412670146501176623132) (lf 14966579351) (lf 14966579351)) (node (lf 11953868503918561476612) (lf 9150621013826612281444) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 57731139264549) (lf 101164465258508) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 81000833945388945089052676) (lf 1035926879402246196) (lf 122052770775128) (lf 81000833945388945089052676)) (node (lf 12416508069) (lf 119858847760436) (lf 12416508069) (lf 12416508069)) (node (lf 43985633099788) (lf 134700241453078) (lf 43985633099788) (lf 43985633099788)) (node (lf 69826572574823) (lf 6494019607249497178132) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10134659219) (lf 1080987063388209163) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 12885934144) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353681) (lf 1103503967247908926) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023655) (lf 8781505945485701529622) (lf 2023655) (lf 2023655))) (node (node (lf 84122774184073) (lf 864774699795087384) (lf 84122774184073) (lf 84122774184073)) (node (lf 1116998273120764056) (lf 9150593972437638709312) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 999920078253867210) (lf 8781397851398063046664) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277079) (lf 936853181466918944) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1089541) (lf 774702707851493400) (lf 96764003287088) (lf 1089541)) (node (lf 87046201075363972919787536) (lf 8855473069064303984668) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125908377247941) (lf 1103478674856214536) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731273252903) (lf 7453250294686092181516) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 918828892453707908) (lf 15301640203) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 32438613270563) (lf 9150449850652492824628) (lf 32438613270563) (lf 32438613270563)) (node (lf 8117504253868195217548) (lf 134704133701664) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856913457) (lf 7674737328758622568468) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 46732801187861) (lf 136348502573176) (lf 46732801187861) (lf 46732801187861)) (node (lf 11216124835161333678096) (lf 123159932829786) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 48933972369429) (lf 1103503968455868496) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007261) (lf 7674611231267590848538) (lf 2007261) (lf 2007261))) (node (node (lf 102815008792731) (lf 8486511163792654336024) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564735) (lf 8412724216084984234060) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 7305766411889671651336) (lf 1826911) (lf 1826911)) (node (lf 3227941) (lf 130849266401312) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074117765) (lf 83571944439832) (lf 999907981276201030) (lf 11074117765)) (node (lf 8338730055520019054755) (lf 116559775957036) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13893165251) (lf 1103478675124649996) (lf 13893165251) (lf 13893165251)) (node (lf 1108016365720617126) (lf 7453376395475658784780) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1695889) (lf 918839882200645643) (lf 1695889) (lf 1695889)) (node (lf 26941055131661) (lf 8486511179185817124916) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448523) (lf 134702523793446) (lf 14027448523) (lf 14027448523)) (node (lf 9445818464107209818288) (lf 855766396733489174) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 99516339626117) (lf 8486276976612030644248) (lf 99516339626117) (lf 99516339626117)) (node (lf 132504104607889) (lf 136354877866086) (lf 132504104607889) (lf 132504104607889)) (node (lf 14161600663) (lf 5534689829625983565832) (lf 14161600663) (lf 14161600663)) (node (lf 3187075) (lf 936833391868379162) (lf 3187075) (lf 3187075))) (node (node (lf 18143888236557) (lf 7822194192156302082076) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356162593) (lf 8855446078252865290324) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967070879) (lf 828743704692031500) (lf 14967070879) (lf 14967070879)) (node (lf 3326257) (lf 999889283538681892) (lf 3326257) (lf 3326257)))) (node (node (node (lf 9739988966106397196292) (lf 918828887084204043) (lf 909831584239665214) (lf 9739988966106397196292)) (node (lf 12148056197) (lf 8265123224305089069100) (lf 12148056197) (lf 12148056197)) (node (lf 12175256455500754599946) (lf 1103492969312894996) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 130857723248842) (lf 828747003763834900) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 3288604689) (lf 1008918473160097803) (lf 3288604689) (lf 3288604689)) (node (lf 1062946280693907620) (lf 116560715481146) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12396716473473078771728) (lf 1103503966308384816) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2023603) (lf 7010528442413815775254) (lf 2023603) (lf 2023603))) (node (node (lf 10671562903) (lf 119856968712216) (lf 10671562903) (lf 10671562903)) (node (lf 101716973740197) (lf 9150611983537613340730) (lf 101716973740197) (lf 101716973740197)) (node (lf 1549304248486494232) (lf 8781325793804024987656) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 3293453) (lf 93464394285088) (lf 3293453) (lf 3293453))) (node (node (lf 120956816359564) (lf 123155772080156) (lf 120956816359564) (lf 120956816359564)) (node (lf 5033746499) (lf 8486529214475047567450) (lf 5033746499) (lf 5033746499)) (node (lf 1153045214564942032) (lf 7305586270103599759372) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3342667) (lf 936839987864404006) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 855785096081817648) (lf 77978150488493595035746308)) (node (lf 53330676293663) (lf 954848891365916700) (lf 53330676293663) (lf 53330676293663)) (node (lf 13758931139) (lf 1117018060370149476) (lf 13758931139) (lf 13758931139)) (node (lf 55531914428452) (lf 909804095509102604) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 95117487743109) (lf 1116991671687872523) (lf 95117487743109) (lf 95117487743109)) (node (lf 12416508041) (lf 131953475846196) (lf 12416508041) (lf 12416508041)) (node (lf 121510062301387) (lf 134702523695130) (lf 121510062301387) (lf 121510062301387)) (node (lf 69826438291503) (lf 765693306419363860) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10403111059) (lf 1080989263955099748) (lf 10403111059) (lf 10403111059)) (node (lf 12819226795) (lf 125358016593996) (lf 12819226795) (lf 12819226795)) (node (lf 5704933395) (lf 134703328460868) (lf 5704933395) (lf 5704933395)) (node (lf 8121139304) (lf 909809594007109654) (lf 8121139304) (lf 8121139304))) (node (node (lf 828746454143238280) (lf 8486421091800106762264) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 34088820293658) (lf 9150611986836148224064) (lf 34088820293658) (lf 34088820293658)) (node (lf 999919527894007962) (lf 7231889363602151653384) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195163) (lf 1071961172301299744) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630585349) (lf 864774695634010119) (lf 936853188446388286) (lf 4630585349)) (node (lf 2885984291) (lf 1080949680932519964) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172895966150788) (lf 1103490769484300296) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 4353927054535982366758) (lf 792710506137124876) (lf 4353927054535982366758) (lf 4353927054535982366758))) (node (node (lf 647185) (lf 16107044875) (lf 647185) (lf 647185)) (node (lf 10994520702000933650442) (lf 8855355988668131672116) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8707854109071898083468) (lf 1103473179177041956) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129789796400) (lf 8191291198819703324692) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 86321931657363) (lf 7822122132363240767512) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953460911) (lf 136354072559706) (lf 12953460911) (lf 12953460911)) (node (lf 48384216547348) (lf 16442523736) (lf 48384216547348) (lf 48384216547348)) (node (lf 69826908110942) (lf 7674638252865355120666) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 120409073885339) (lf 8486529178191163850776) (lf 120409073885339) (lf 120409073885339)) (node (lf 69823350956063) (lf 8486529206778466173004) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825498701855) (lf 891787498916200456) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260711) (lf 6494019616045590200356) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221798021) (lf 837755296490422283) (lf 111063023157322) (lf 13221798021)) (node (lf 10773132750418740527108) (lf 126455380754476) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13356277897) (lf 1103492968776024076) (lf 13356277897) (lf 13356277897)) (node (lf 66528037642343) (lf 909804097522712588) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1433759) (lf 1008911876090232839) (lf 1433759) (lf 1433759)) (node (lf 26391299309580) (lf 8486529193584326639668) (lf 26391299309580) (lf 26391299309580)) (node (lf 13893198023) (lf 134701315325990) (lf 13893198023) (lf 13893198023)) (node (lf 974931) (lf 82470351667222) (lf 974931) (lf 974931))) (node (node (lf 6641530511650192507012) (lf 98966247473176) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3557187619) (lf 16644030584) (lf 3557187619) (lf 3557187619)) (node (lf 16577519767) (lf 7674512142180183867400) (lf 16577519767) (lf 16577519767)) (node (lf 3318163) (lf 1071941381092212762) (lf 3318163) (lf 3318163))) (node (node (lf 17594132414484) (lf 7084360458003596869660) (lf 17594132414484) (lf 17594132414484)) (node (lf 106115691389105) (lf 8855464092651374805076) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332690018337) (lf 7453151215494289850380) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195205) (lf 828759099599880230) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122437) (lf 1080958476085461003) (lf 104460584681534) (lf 1122437)) (node (lf 125906229502117) (lf 9150593961442522431532) (lf 125906229502117) (lf 125906229502117)) (node (lf 13758980291) (lf 1103512760522489876) (lf 13758980291) (lf 13758980291)) (node (lf 130857051963562) (lf 936830091722489876) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 11879456909) (lf 981901273039798283) (lf 11879456909) (lf 11879456909)) (node (lf 1433647) (lf 126456320278586) (lf 1433647) (lf 1433647)) (node (lf 15101206735) (lf 134703329247300) (lf 15101206735) (lf 15101206735)) (node (lf 1108019663920054450) (lf 792716004769005590) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 18143619768341) (lf 131951596797976) (lf 18143619768341) (lf 18143619768341)) (node (lf 1098979476296319140) (lf 1116994970625966138) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 52232909840411) (lf 101164196823048) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 1071953475719790624) (lf 3244303) (lf 3244303))) (node (node (lf 4228128799) (lf 136349911810076) (lf 4228128799) (lf 4228128799)) (node (lf 15235326147) (lf 1035947769519194202) (lf 15235326147) (lf 15235326147)) (node (lf 6913040483) (lf 8781325796003048243212) (lf 6913040483) (lf 6913040483)) (node (lf 3260753) (lf 7231916403891613597738) (lf 3260753) (lf 3260753)))))) (node (node (node (node (node (lf 90117) (lf 3227993) (lf 101166478983210) (lf 90117)) (node (lf 4228112407) (lf 8486367050803601473564) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 1026943868799320160) (lf 15235375299) (lf 15235375299)) (node (lf 15369789603) (lf 7231817308207136849932) (lf 15369789603) (lf 15369789603))) (node (node (lf 106507) (lf 12080021515) (lf 1071965570348023878) (lf 106507)) (node (lf 10847144907794593103878) (lf 9150620983040286703660) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 981897982156300482) (lf 1103478675795738646) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16175177957) (lf 828752501322055700) (lf 16175177957) (lf 16175177957))) (node (node (lf 936845489248239752) (lf 116556688949259) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3154468903) (lf 116561118134336) (lf 3154468903) (lf 3154468903)) (node (lf 14027432081) (lf 134705074077790) (lf 14027432081) (lf 14027432081)) (node (lf 2023543) (lf 999900282413105174) (lf 2023543) (lf 2023543))) (node (node (lf 48929945346057) (lf 7822284261949826400280) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953526453) (lf 954868682575216704) (lf 12953526453) (lf 12953526453)) (node (lf 423388398255423514) (lf 1071931485487104008) (lf 423388398255423514) (lf 423388398255423514)) (node (lf 3195157) (lf 114361557975072) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1204359) (lf 3309935) (lf 101166881767472) (lf 1204359)) (node (lf 35736342700049) (lf 8855446047466539712540) (lf 35736342700049) (lf 35736342700049)) (node (lf 125908377182403) (lf 1103458883646619656) (lf 125908377182403) (lf 125908377182403)) (node (lf 1099008066820260004) (lf 7010501415318493364236) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 112710479093893) (lf 14228185172) (lf 112710479093893) (lf 112710479093893)) (node (lf 828759099600830600) (lf 8855274923874838855732) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 121510062301381) (lf 134701314785312) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175194319) (lf 936849887495585812) (lf 16175194319) (lf 16175194319))) (node (node (lf 7748434236364146507923) (lf 125352782102539) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450033) (lf 119860995244116) (lf 1450033) (lf 1450033)) (node (lf 1794259) (lf 134703462678598) (lf 1794259) (lf 1794259)) (node (lf 1153058410315284664) (lf 101165404782618) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 101165338624136) (lf 8486457120597125791768) (lf 101165338624136) (lf 101165338624136)) (node (lf 105015911211163) (lf 1116998269160849472) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305045) (lf 891813890416492552) (lf 15101305045) (lf 15101305045)) (node (lf 3178785) (lf 111056580591648) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630683653) (lf 1008889885857349643) (lf 909834889216999492) (lf 4630683653)) (node (lf 12013838499) (lf 8412526040109193527340) (lf 12013838499) (lf 12013838499)) (node (lf 1468229558850871302) (lf 1103512759717183496) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 135805726941351) (lf 101164465717260) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 385055) (lf 864793387331960843) (lf 385055) (lf 385055)) (node (lf 12550774955) (lf 8486457135990288580660) (lf 12550774955) (lf 12550774955)) (node (lf 7449747535) (lf 1103490771363348516) (lf 7449747535) (lf 7449747535)) (node (lf 141303419363505) (lf 693636808134836246) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 117110136283283) (lf 9150287705672744402968) (lf 117110136283283) (lf 117110136283283)) (node (lf 16174686381) (lf 136354475212896) (lf 16174686381) (lf 16174686381)) (node (lf 1098999269653364932) (lf 5682227753418909384712) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17249018081) (lf 999900282681540634) (lf 17249018081) (lf 17249018081))) (node (node (lf 837756402579759250) (lf 9150620972045170425880) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 864796144299262110) (lf 9150621000632472748108) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 12913288357382577569822) (lf 5534689831825006821388) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244331) (lf 936849888569327652) (lf 3244331) (lf 3244331)))) (node (node (node (lf 581639) (lf 981870486713761803) (lf 1071971072872398928) (lf 581639)) (node (lf 15369281699) (lf 9150449846254446313516) (lf 15369281699) (lf 15369281699)) (node (lf 114362498449544) (lf 1103472078591655956) (lf 114362498449544) (lf 114362498449544)) (node (lf 16040960203) (lf 1071933684510818316) (lf 16040960203) (lf 16040960203))) (node (node (lf 1140957193) (lf 1080969471201902603) (lf 1140957193) (lf 1140957193)) (node (lf 95119232770189) (lf 9150620987438333214772) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845519) (lf 134702523875376) (lf 16040845519) (lf 16040845519)) (node (lf 64877763379250) (lf 738672808166719510) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 7822230220957885309060) (lf 8855247886883911794712) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12550824083) (lf 9150449853951027707962) (lf 12550824083) (lf 12550824083)) (node (lf 135254830006422) (lf 6272568599774962565128) (lf 135254830006422) (lf 135254830006422)) (node (lf 3260681) (lf 101166210138144) (lf 3260681) (lf 3260681))) (node (node (lf 121506572230805) (lf 9150395794262824747036) (lf 121506572230805) (lf 121506572230805)) (node (lf 1153027620231119024) (lf 1035944470984310868) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 53332622835744) (lf 8781316788803793485836) (lf 53332622835744) (lf 53332622835744)) (node (lf 3211591) (lf 909828290939273254) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 155655) (lf 3244383) (lf 855777394668585002) (lf 155655)) (node (lf 12819095707) (lf 9150503880653881835548) (lf 12819095707) (lf 12819095707)) (node (lf 55531042021443) (lf 9150666047623862812768) (lf 55531042021443) (lf 55531042021443)) (node (lf 1859779) (lf 8781343810401557757964) (lf 1859779) (lf 1859779))) (node (node (lf 1155085) (lf 954862086109429812) (lf 114356189331536) (lf 1155085)) (node (lf 15503581351) (lf 105565196386356) (lf 15503581351) (lf 15503581351)) (node (lf 42336231399437) (lf 1103490770423824406) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676909) (lf 828753600833699860) (lf 15906676909) (lf 15906676909))) (node (node (lf 3422724115) (lf 1117012562409111563) (lf 3422724115) (lf 3422724115)) (node (lf 7449468967) (lf 126456722931776) (lf 7449468967) (lf 7449468967)) (node (lf 16175079633) (lf 1103490773108179006) (lf 16175079633) (lf 16175079633)) (node (lf 1684415537923154022) (lf 7453340372176197894166) (lf 1684415537923154022) (lf 1684415537923154022))) (node (node (lf 48930482233353) (lf 8486367048604578218008) (lf 48930482233353) (lf 48930482233353)) (node (lf 12953526425) (lf 8412724209487914467392) (lf 12953526425) (lf 12953526425)) (node (lf 122610245066907) (lf 828753600028393480) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162391) (lf 130854232637472) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597587) (lf 3187075) (lf 891809489148756016) (lf 1597587)) (node (lf 87046200935750735069642768) (lf 8855464061865049227292) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15369674949) (lf 1103472077786349576) (lf 15369674949) (lf 15369674949)) (node (lf 1892455) (lf 7453232280287582666764) (lf 1892455) (lf 1892455))) (node (node (lf 918820095555379332) (lf 15033171979) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 101166882275464) (lf 8412580087702768582708) (lf 101166882275464) (lf 101166882275464)) (node (lf 130306155323533) (lf 134703328296992) (lf 130306155323533) (lf 130306155323533)) (node (lf 1080995317645164718) (lf 855765300040679444) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 46731190542357) (lf 1117024658043895920) (lf 46731190542357) (lf 46731190542357)) (node (lf 11215908654132681342992) (lf 131955623329876) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569875) (lf 134703731245130) (lf 14698569875) (lf 14698569875)) (node (lf 2105581) (lf 936833390257373210) (lf 2105581) (lf 2105581))) (node (node (lf 85232590831888008332066826) (lf 8486484142194890063896) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 104466155389082) (lf 9150539935839179931724) (lf 104466155389082) (lf 104466155389082)) (node (lf 14832803997) (lf 999900281473581064) (lf 14832803997) (lf 14832803997)) (node (lf 3326241) (lf 1071971067906097184) (lf 3326241) (lf 3326241)))) (node (node (node (lf 11074084997) (lf 1116976278524854279) (lf 1071964475802632260) (lf 11074084997)) (node (lf 15235080355) (lf 102266124582956) (lf 15235080355) (lf 15235080355)) (node (lf 15503777987) (lf 134699569905676) (lf 15503777987) (lf 15503777987)) (node (lf 1108016365720846502) (lf 855760900920426508) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1187975) (lf 1080966172666970123) (lf 1187975) (lf 1187975)) (node (lf 837765199746654370) (lf 8412697181293080428596) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 6375989319) (lf 134701181108260) (lf 6375989319) (lf 6375989319)) (node (lf 1153054011731837136) (lf 747680004065984534) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 99516071190661) (lf 7822194189957278826520) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953460881) (lf 136354743648356) (lf 12953460881) (lf 12953460881)) (node (lf 1098999269653250196) (lf 6493884492663606050824) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17248821441) (lf 7674755346455666966554) (lf 17248821441) (lf 17248821441))) (node (node (lf 981886983952621714) (lf 1116976278928293912) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 105565935485086) (lf 8412697198885266473044) (lf 105565935485086) (lf 105565935485086)) (node (lf 15101321423) (lf 6124985642184786214924) (lf 15101321423) (lf 15101321423)) (node (lf 3244337) (lf 891802892078989348) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1630343) (lf 85770362912779) (lf 1071978769453793374) (lf 1630343)) (node (lf 12148121765) (lf 8855392013067104190508) (lf 12148121765) (lf 12148121765)) (node (lf 1663051) (lf 1103486372243030036) (lf 1663051) (lf 1663051)) (node (lf 16040878251) (lf 7674521155976508391444) (lf 16040878251) (lf 16040878251))) (node (node (lf 2214731785) (lf 105561572507659) (lf 2214731785) (lf 2214731785)) (node (lf 130304007577741) (lf 1116991672091082804) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192721) (lf 1103492971191943216) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007219) (lf 7305658333195195957270) (lf 2007219) (lf 2007219))) (node (node (lf 1252017190694215686) (lf 105563317338136) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 3557179412) (lf 8412724206189379584058) (lf 3557179412) (lf 3557179412)) (node (lf 66526426865689) (lf 7674521149379438624776) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195149) (lf 91266444738592) (lf 3195149) (lf 3195149))) (node (node (lf 120956816408724) (lf 112160655638556) (lf 120956816408724) (lf 120956816408724)) (node (lf 1597507) (lf 8412724223781565628506) (lf 1597507) (lf 1597507)) (node (lf 1153045214564942032) (lf 6493929530858903093260) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3342663) (lf 101166210678822) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286739) (lf 3162467) (lf 936842186887659562) (lf 286739)) (node (lf 14966841503) (lf 8486457122796149047324) (lf 14966841503) (lf 14966841503)) (node (lf 11953940561512599404548) (lf 1035953267077333092) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 57731139018789) (lf 855760899175350284) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 81000834017446539126980612) (lf 1080962875676033076) (lf 130849266532440) (lf 81000834017446539126980612)) (node (lf 11208532105) (lf 123157382692916) (lf 11208532105) (lf 11208532105)) (node (lf 42336164282380) (lf 134700241584150) (lf 42336164282380) (lf 42336164282380)) (node (lf 62129856897071) (lf 828755799856988180) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10403094675) (lf 1117015860944044043) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 116561923440716) (lf 12819243183) (lf 12819243183)) (node (lf 8855446076609906966672) (lf 134702925938750) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2039929) (lf 891795195497594902) (lf 2039929) (lf 2039929))) (node (node (lf 101715094462613) (lf 7822338305145354944536) (lf 101715094462613) (lf 101715094462613)) (node (lf 1531963) (lf 1008911878103760960) (lf 1531963) (lf 1531963)) (node (lf 999920078253867162) (lf 6494019600652427411464) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293463) (lf 104459510726688) (lf 3293463) (lf 3293463)))) (node (node (node (lf 872488965) (lf 774702701744422923) (lf 1071953475720118320) (lf 872488965)) (node (lf 87046201075363972785569808) (lf 9150620974244193681436) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 117111747289221) (lf 134702523547656) (lf 117111747289221) (lf 117111747289221)) (node (lf 65428391780423) (lf 765688908372852748) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 139275) (lf 15436144742) (lf 139275) (lf 139275)) (node (lf 90067113590792198824411146) (lf 864790092957876276) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707800064226900869260) (lf 16442392608) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856716849) (lf 7674755343157132083220) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 83417800140907063963435012) (lf 136347898544139) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702701) (lf 125358956118106) (lf 11879702701) (lf 11879702701)) (node (lf 46734814781461) (lf 134704133898320) (lf 46734814781461) (lf 46734814781461)) (node (lf 1941725) (lf 765696604954247194) (lf 1941725) (lf 1941725))) (node (node (lf 120407194837147) (lf 8855446045267516456984) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738356244527) (lf 8855446073854818779212) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332690034767) (lf 855758701897170952) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162407) (lf 122052770775072) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221601413) (lf 810733703893778460) (lf 108864000032838) (lf 13221601413)) (node (lf 1351717) (lf 119858310889516) (lf 1351717) (lf 1351717)) (node (lf 15503777987) (lf 134702523580428) (lf 15503777987) (lf 15503777987)) (node (lf 9076870067985174806694) (lf 891789697939456012) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1302663) (lf 954868683179196480) (lf 1302663) (lf 1302663)) (node (lf 24741897609229) (lf 8855446060660679245876) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448519) (lf 1103486373450989606) (lf 14027448519) (lf 14027448519)) (node (lf 1153054011731607728) (lf 909809593067241494) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 117108525670533) (lf 8855211858086892765208) (lf 117108525670533) (lf 117108525670533)) (node (lf 8855301943827497320592) (lf 15436071014) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16577716423) (lf 666607513789169672) (lf 16577716423) (lf 16577716423)) (node (lf 3195139) (lf 8781587012478017601562) (lf 3195139) (lf 3195139))) (node (node (lf 15944730714125) (lf 9150359765465805717532) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362584112) (lf 9150593983432754987092) (lf 4362584112) (lf 4362584112)) (node (lf 1008928926708908190) (lf 7010429357724455305228) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162431) (lf 1071946878650351652) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1188959098322862084) (lf 954857688062918700) (lf 936853182003937342) (lf 1188959098322862084)) (node (lf 15369412773) (lf 8412697176895033917484) (lf 15369412773) (lf 15369412773)) (node (lf 113813212455107) (lf 1103496267847827476) (lf 113813212455107) (lf 113813212455107)) (node (lf 130857723248810) (lf 7674539170375017906196) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 5436088337) (lf 1026932871938015243) (lf 5436088337) (lf 5436088337)) (node (lf 1062946280693907596) (lf 119859250413626) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12396716473473078755344) (lf 134701986414640) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1859795) (lf 765694405930991638) (lf 1859795) (lf 1859795))) (node (node (lf 10671546515) (lf 123155503644696) (lf 10671546515) (lf 10671546515)) (node (lf 101716973740181) (lf 1026922978078392378) (lf 101716973740181) (lf 101716973740181)) (node (lf 1549304248956297240) (lf 693629111553441800) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 3326221) (lf 101166881308704) (lf 3326221) (lf 3326221))) (node (node (lf 1302559) (lf 125354795368476) (lf 1302559) (lf 1302559)) (node (lf 13356277955) (lf 8855464095949909688410) (lf 13356277955) (lf 13356277955)) (node (lf 140752589668560) (lf 7453160222693544607756) (lf 140752589668560) (lf 140752589668560)) (node (lf 3178833) (lf 91266445148198) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1106053) (lf 3342697) (lf 882806693846089776) (lf 1106053)) (node (lf 35736342732825) (lf 8265123215508996046876) (lf 35736342732825) (lf 35736342732825)) (node (lf 14295802051) (lf 9150666050922397696102) (lf 14295802051) (lf 14295802051)) (node (lf 57181383196708) (lf 936825693675978764) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 112709673787525) (lf 98965107228724) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416589989) (lf 136351522422836) (lf 12416589989) (lf 12416589989)) (node (lf 130306155323595) (lf 1103486372645683226) (lf 130306155323595) (lf 130306155323595)) (node (lf 13503584177088541540398) (lf 7674638249566820237332) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 12013723795) (lf 1080989262411497483) (lf 12013723795) (lf 12013723795)) (node (lf 16040452267) (lf 126457528238156) (lf 16040452267) (lf 16040452267)) (node (lf 1745107) (lf 1103503967650562116) (lf 1745107) (lf 1745107)) (node (lf 8121139288) (lf 936831191771381782) (lf 8121139288) (lf 8121139288))) (node (node (lf 84122707067016) (lf 9150503878454858579992) (lf 84122707067016) (lf 84122707067016)) (node (lf 34088820228122) (lf 1026926276613275712) (lf 34088820228122) (lf 34088820228122)) (node (lf 15101305051) (lf 765686709349597192) (lf 15101305051) (lf 15101305051)) (node (lf 3244315) (lf 936857579513495584) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1409392645) (lf 864774700399067160) (lf 104465953390654) (lf 1409392645)) (node (lf 2886000675) (lf 1116978477951549468) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 1103492968507588616) (lf 1630279) (lf 1630279)) (node (lf 131407143526599) (lf 855785093665898508) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 90119) (lf 16644104312) (lf 90119) (lf 90119)) (node (lf 102816082665643) (lf 9150503893848021368884) (lf 102816082665643) (lf 102816082665643)) (node (lf 1695823) (lf 1103478676735262756) (lf 1695823) (lf 1695823)) (node (lf 62129789599792) (lf 936830093333495828) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 99516071190675) (lf 8264843990133075312664) (lf 99516071190675) (lf 99516071190675)) (node (lf 16174686383) (lf 14630764634) (lf 16174686383) (lf 16174686383)) (node (lf 46734747664404) (lf 134706147213400) (lf 46734747664404) (lf 46734747664404)) (node (lf 69826908110910) (lf 792718202718519322) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 102815008776339) (lf 8855464059666025971736) (lf 102815008776339) (lf 102815008776339)) (node (lf 96114251527134608856825886) (lf 8855464088253328293964) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 69825364451407) (lf 8781541966586139164680) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309863) (lf 765702102512386084) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 864776894657298443) (lf 999910180299456586) (lf 1105927)) (node (lf 10773348923200854310916) (lf 131952938975276) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14027382921) (lf 134699570364428) (lf 14027382921) (lf 14027382921)) (node (lf 66528037642341) (lf 8781559983183671934988) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1695903) (lf 1008911876090232843) (lf 1695903) (lf 1695903)) (node (lf 24741830492172) (lf 8855464075059188760628) (lf 24741830492172) (lf 24741830492172)) (node (lf 14966972619) (lf 1103486373719425066) (lf 14966972619) (lf 14966972619)) (node (lf 974899) (lf 1071939182068498454) (lf 974899) (lf 974899))) (node (node (lf 7822122132367603810436) (lf 7822230218754297856024) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12550840499) (lf 8043645209526441345082) (lf 12550840499) (lf 12550840499)) (node (lf 135254830104774) (lf 666607517547266056) (lf 135254830104774) (lf 135254830104774)) (node (lf 3350935) (lf 999883786651680794) (lf 3350935) (lf 3350935))) (node (node (lf 17594132414476) (lf 7822230220953321111580) (lf 17594132414476) (lf 17594132414476)) (node (lf 141300197744825) (lf 9150611997831264501844) (lf 141300197744825) (lf 141300197744825)) (node (lf 53332689952801) (lf 7674512144379207122956) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227973) (lf 792724799788285990) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10268844169) (lf 1116987274648551468) (lf 1071961172301512766) (lf 10268844169)) (node (lf 125905692565637) (lf 8486529189186280128556) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698520779) (lf 134700240994326) (lf 14698520779) (lf 14698520779)) (node (lf 1974509) (lf 81369766297620) (lf 1974509) (lf 1974509))) (node (node (lf 14026940557) (lf 1026937269984591883) (lf 14026940557) (lf 14026940557)) (node (lf 3288719403) (lf 131953878499386) (lf 3288719403) (lf 3288719403)) (node (lf 16174948559) (lf 134703463465030) (lf 16174948559) (lf 16174948559)) (node (lf 2040053) (lf 855785094336987158) (lf 2040053) (lf 2040053))) (node (node (lf 13745439023113) (lf 136349643374616) (lf 13745439023113) (lf 13745439023113)) (node (lf 1098979476296319124) (lf 9150503900445091135552) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 51683154083914) (lf 855758700152094728) (lf 51683154083914) (lf 51683154083914)) (node (lf 3260687) (lf 104465953177632) (lf 3260687) (lf 3260687))) (node (node (lf 6375612447) (lf 10470015004) (lf 6375612447) (lf 6375612447)) (node (lf 13624729795) (lf 9150666044325327929434) (lf 13624729795) (lf 13624729795)) (node (lf 13060754226330580041762) (lf 693631310576697356) (lf 13060754226330580041762) (lf 13060754226330580041762)) (node (lf 3293521) (lf 792726998811541546) (lf 3293521) (lf 3293521)))))) (node (node (node (node (node (lf 155653) (lf 3277145) (lf 999900283755282474) (lf 155653)) (node (lf 6375596055) (lf 8855301932278463594524) (lf 6375596055) (lf 6375596055)) (node (lf 8338874188302428700867) (lf 8855473106447699329120) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892579) (lf 7453178237092054122508) (lf 1892579) (lf 1892579))) (node (node (lf 221195) (lf 837768490630152203) (lf 936859779073704010) (lf 221195)) (node (lf 1324114368627269638) (lf 9150666019036560490540) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1679437) (lf 134702523662358) (lf 1679437) (lf 1679437)) (node (lf 16175177933) (lf 7010501419716539875348) (lf 16175177933) (lf 16175177933))) (node (node (lf 1204243) (lf 1008926169741606923) (lf 1204243) (lf 1204243)) (node (lf 4228243499) (lf 119859653066816) (lf 4228243499) (lf 4228243499)) (node (lf 132506252353741) (lf 16443179112) (lf 132506252353741) (lf 132506252353741)) (node (lf 8523817079) (lf 101165136936982) (lf 8523817079) (lf 8523817079))) (node (node (lf 18143619751945) (lf 8043645190834743672856) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115288703129) (lf 8265123235300205346880) (lf 106115288703129) (lf 106115288703129)) (node (lf 122610379350171) (lf 6272631650169745866760) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227925) (lf 12348751904) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335431) (lf 3342703) (lf 855780692129726512) (lf 1335431)) (node (lf 53330676293657) (lf 9150593952646429409308) (lf 53330676293657) (lf 53330676293657)) (node (lf 14295867589) (lf 1103463281693196296) (lf 14295867589) (lf 14295867589)) (node (lf 1099004218327990436) (lf 738667310608580620) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 112711552835717) (lf 14227767307) (lf 112711552835717) (lf 112711552835717)) (node (lf 101166882275492) (lf 9150422829054728552500) (lf 101166882275492) (lf 101166882275492)) (node (lf 130306155323589) (lf 134701985955872) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175194287) (lf 101165002588180) (lf 16175194287) (lf 16175194287))) (node (node (lf 1220629) (lf 1080990363466727526) (lf 1220629) (lf 1220629)) (node (lf 35737416622125) (lf 123159530176596) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728707) (lf 1103503967784779846) (lf 1728707) (lf 1728707)) (node (lf 136905708437688) (lf 855768595756744730) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1269787) (lf 8855392002071987912728) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 8265096220299510841420) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305037) (lf 909828288926007304) (lf 15101305037) (lf 15101305037)) (node (lf 3211553) (lf 1071967769371164704) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630814725) (lf 1026904286984699928) (lf 936856486981271620) (lf 4630814725)) (node (lf 15235063971) (lf 8855247897879028072492) (lf 15235063971) (lf 15235063971)) (node (lf 12027736546106338197510) (lf 1103463281961631756) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407143297191) (lf 999900281742016524) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647199) (lf 918836583665713163) (lf 647199) (lf 647199)) (node (lf 11745452195) (lf 8855392017465150701620) (lf 11745452195) (lf 11745452195)) (node (lf 5302214727) (lf 1103492970386636836) (lf 5302214727) (lf 5302214727)) (node (lf 132507191877809) (lf 828747003898052630) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 86321931657349) (lf 702645113209454616) (lf 86321931657349) (lf 86321931657349)) (node (lf 106114751766673) (lf 15033417824) (lf 106114751766673) (lf 106114751766673)) (node (lf 1098999269653364884) (lf 630578716770140168) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17249018049) (lf 101165405372442) (lf 17249018049) (lf 17249018049))) (node (node (lf 981871590655615122) (lf 1035911485635477528) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105565935583406) (lf 1035940072937799756) (lf 105565935583406) (lf 105565935583406)) (node (lf 15101321435) (lf 5682263784414951669772) (lf 15101321435) (lf 15101321435)) (node (lf 3309867) (lf 101166076330020) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122439) (lf 1008892084880637963) (lf 12348883032) (lf 1122439)) (node (lf 99517413499043) (lf 9150503889449974857772) (lf 99517413499043) (lf 99517413499043)) (node (lf 13289160840) (lf 1103475377126588436) (lf 13289160840) (lf 13289160840)) (node (lf 16040960171) (lf 999876090070286348) (lf 16040960171) (lf 16040960171))) (node (node (lf 2214731789) (lf 1116998269764829248) (lf 2214731789) (lf 2214731789)) (node (lf 130303739125925) (lf 1035926878798266420) (lf 130303739125925) (lf 130303739125925)) (node (lf 1712209) (lf 1103486374122078256) (lf 1712209) (lf 1712209)) (node (lf 2023669) (lf 738672809240461334) (lf 2023669) (lf 2023669))) (node (node (lf 1237015) (lf 9150395792063801491480) (lf 1237015) (lf 1237015)) (node (lf 837768498751226002) (lf 9150503897146556252218) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1108007568218308758) (lf 6493929528659879837704) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3293449) (lf 855775192826560544) (lf 3293449) (lf 3293449))) (node (node (lf 121506572230797) (lf 810733703289798684) (lf 121506572230797) (lf 121506572230797)) (node (lf 140750441922744) (lf 9150666041026793046100) (lf 140750441922744) (lf 140750441922744)) (node (lf 53332220182560) (lf 675616912067182604) (lf 53332220182560) (lf 53332220182560)) (node (lf 3227975) (lf 936849888703545382) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 155659) (lf 3277151) (lf 882798991359115306) (lf 155659)) (node (lf 14966579355) (lf 918820094346887196) (lf 14966579355) (lf 14966579355)) (node (lf 55531042086981) (lf 1080987064327864416) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859747) (lf 738667307118886924) (lf 1859747) (lf 1859747))) (node (node (lf 42334217805837) (lf 981883680853491723) (lf 1071971067906162768) (lf 42334217805837)) (node (lf 1035923583015338118) (lf 112162266251316) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388872717) (lf 1103492969447112726) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906480301) (lf 7010510426915794632724) (lf 15906480301) (lf 15906480301))) (node (node (lf 5570207763) (lf 119855223881739) (lf 5570207763) (lf 5570207763)) (node (lf 7449600047) (lf 131954281152576) (lf 7449600047) (lf 7449600047)) (node (lf 15101206673) (lf 1103496270666399806) (lf 15101206673) (lf 15101206673)) (node (lf 16712130791) (lf 7674701301061115166742) (lf 16712130791) (lf 16712130791))) (node (node (lf 396334361072549908) (lf 8855301930079440338968) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 16711688377) (lf 8486511185782886891584) (lf 16711688377) (lf 16711688377)) (node (lf 122610245001371) (lf 7305658325498614562824) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211543) (lf 891817184522125344) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597603) (lf 3219847) (lf 909823887658270768) (lf 1597603)) (node (lf 87046201075363972919820312) (lf 9150611967044938924060) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 14295801989) (lf 1103473177297993736) (lf 14295801989) (lf 14295801989)) (node (lf 61029942616135) (lf 828755799320117260) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 918828891648401540) (lf 15301640199) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101166882259080) (lf 8486367063997741006900) (lf 101166882259080) (lf 101166882259080)) (node (lf 130305886822541) (lf 134703462531104) (lf 130305886822541) (lf 130305886822541)) (node (lf 1974385) (lf 8781505944386189901844) (lf 1974385) (lf 1974385))) (node (node (lf 46732801155093) (lf 1117024657037197323) (lf 46732801155093) (lf 46732801155093)) (node (lf 11216124826914795126800) (lf 136353669906516) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1744981) (lf 1103512764146368586) (lf 1744981) (lf 1744981)) (node (lf 2105565) (lf 84668301180954) (lf 2105565) (lf 2105565))) (node (node (lf 85232590957989897410068490) (lf 9150566928849641881624) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 102816283967642) (lf 954875279644983372) (lf 102816283967642) (lf 102816283967642)) (node (lf 14832738461) (lf 101164197412872) (lf 14832738461) (lf 14832738461)) (node (lf 3178789) (lf 122052099637280) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221568645) (lf 1116976279532273688) (lf 936857586492899398) (lf 13221568645)) (node (lf 12013887651) (lf 105564659515436) (lf 12013887651) (lf 12013887651)) (node (lf 1695943) (lf 1103472078054785036) (lf 1695943) (lf 1695943)) (node (lf 1071983720075411622) (lf 855760901994168332) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1302673) (lf 1116994970222805003) (lf 1302673) (lf 1302673)) (node (lf 1417261) (lf 9150566944242804670516) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 1103512761596231716) (lf 7449731143) (lf 7449731143)) (node (lf 1153054011731837104) (lf 792716001010778134) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 117108257235077) (lf 8264916047727113371672) (lf 117108257235077) (lf 117108257235077)) (node (lf 16174817457) (lf 15301853284) (lf 16174817457) (lf 16174817457)) (node (lf 14967005383) (lf 828739306377019400) (lf 14967005383) (lf 14967005383)) (node (lf 1157561459784024256) (lf 909811793030365210) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1286173) (lf 6641602571436743295004) (lf 1286173) (lf 1286173)) (node (lf 105015844126878) (lf 8412724220483030745172) (lf 105015844126878) (lf 105015844126878)) (node (lf 15101321375) (lf 6272559594774731063308) (lf 15101321375) (lf 15101321375)) (node (lf 3260721) (lf 909817290588504100) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1122313) (lf 810742494416699403) (lf 130854232637544) (lf 1122313)) (node (lf 11611185285) (lf 9150539918246993887276) (lf 11611185285) (lf 11611185285)) (node (lf 99739700883462732043010058) (lf 1103489670777962516) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040681643) (lf 675621313871790100) (lf 16040681643) (lf 16040681643))) (node (node (lf 3288473609) (lf 954875276826345483) (lf 3288473609) (lf 3288473609)) (node (lf 130303739076749) (lf 105565599039546) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396644407632502292496) (lf 1103496269726875696) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023651) (lf 747680007421476886) (lf 2023651) (lf 2023651))) (node (node (lf 1252017190627065862) (lf 112160387203096) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 29140413874196) (lf 8486529196882861523002) (lf 29140413874196) (lf 29140413874196)) (node (lf 66526963769369) (lf 675614716802023432) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244301) (lf 101166478606368) (lf 3244301) (lf 3244301))) (node (node (lf 120956816408716) (lf 116558702215196) (lf 120956816408716) (lf 120956816408716)) (node (lf 4765294659) (lf 8486511200076538052698) (lf 4765294659) (lf 4765294659)) (node (lf 123709958095056) (lf 828744804203675660) (lf 123709958095056) (lf 123709958095056)) (node (lf 3162443) (lf 1071957877524906022) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548883) (lf 3178857) (lf 93465468403754) (lf 548883)) (node (lf 999903581552459926) (lf 8855392004271011168284) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11953940565910645915652) (lf 9150666049822886068324) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 57181383442500) (lf 882782497342226444) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 81000834017453136398098442) (lf 1080962874132037643) (lf 1071978764487688286) (lf 81000834017453136398098442)) (node (lf 12416589991) (lf 125356405981236) (lf 12416589991) (lf 12416589991)) (node (lf 43985633050636) (lf 134700509429786) (lf 43985633050636) (lf 43985633050636)) (node (lf 69826572574799) (lf 7010528441314304147476) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12013707411) (lf 123153758814219) (lf 12013707411) (lf 12013707411)) (node (lf 16040468655) (lf 119860458373196) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 1103512763341062206) (lf 1728595) (lf 1728595)) (node (lf 66528440295513) (lf 891795196571336726) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 101715094462601) (lf 8265060162915189489688) (lf 101715094462601) (lf 101715094462601)) (node (lf 34638576050203) (lf 8486529200181396406336) (lf 34638576050203) (lf 34638576050203)) (node (lf 999920078253801626) (lf 828755799051681800) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326231) (lf 999903577189629984) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1409359877) (lf 810731504870522904) (lf 891817192172601406) (lf 1409359877)) (node (lf 1335331) (lf 1035913684658733084) (lf 1335331) (lf 1335331)) (node (lf 125907840311429) (lf 1103486371437723656) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029808136231) (lf 7010555458514021908492) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 253969) (lf 15435874315) (lf 253969) (lf 253969)) (node (lf 10994466657705893576714) (lf 7822338320538517733428) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8707854109071898132620) (lf 134705073340448) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129454063665) (lf 909808494495481876) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 83418980732527781374738436) (lf 6346382606463792283672) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106114751783085) (lf 126458467762266) (lf 106114751783085) (lf 106114751783085)) (node (lf 48933972254741) (lf 1103512764549021776) (lf 48933972254741) (lf 48933972254741)) (node (lf 140753864851676) (lf 8191120065332397817882) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 102814874558611) (lf 9150593950447406153752) (lf 102814874558611) (lf 102814874558611)) (node (lf 69823350956091) (lf 9150593979034708475980) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701915) (lf 855758702970912776) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211559) (lf 130849266532384) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074183301) (lf 810733698323546123) (lf 1071965575314260038) (lf 11074183301)) (node (lf 29140078338083) (lf 123156845821996) (lf 29140078338083) (lf 29140078338083)) (node (lf 15503843527) (lf 1103486371706159116) (lf 15503843527) (lf 15503843527)) (node (lf 62129454243941) (lf 909804096448970764) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1433735) (lf 954868679756480523) (lf 1433735) (lf 1433735)) (node (lf 26941055082509) (lf 9150593965840568942644) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966989007) (lf 1103496269055787046) (lf 14966989007) (lf 14966989007)) (node (lf 1153054011597390000) (lf 936831191234117654) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 117110136348821) (lf 9150359763266782461976) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466419) (lf 136355548954736) (lf 1466419) (lf 1466419)) (node (lf 14966907031) (lf 828743704423596040) (lf 14966907031) (lf 14966907031)) (node (lf 3252619) (lf 999883785980543002) (lf 3252619) (lf 3252619))) (node (node (lf 18143888187405) (lf 774704906270769180) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362584096) (lf 1008922873220038740) (lf 4362584096) (lf 4362584096)) (node (lf 1843297) (lf 7231790286609372577804) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 828755801064947750) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188963496369373188) (lf 1008900880973791243) (lf 8191291221909447508030) (lf 1188963496369373188)) (node (lf 15369281669) (lf 8855419034664868462636) (lf 15369281669) (lf 15369281669)) (node (lf 13893214411) (lf 134700107235348) (lf 13893214411) (lf 13893214411)) (node (lf 130857723052202) (lf 101165002129428) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 5436219409) (lf 1117004865827602443) (lf 5436219409) (lf 5436219409)) (node (lf 1062944631225090188) (lf 123157785346106) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027448525) (lf 1103512762401538096) (lf 14027448525) (lf 14027448525)) (node (lf 1859763) (lf 765694407004733462) (lf 1859763) (lf 1859763))) (node (node (lf 711652314142883974) (lf 125354526933016) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 99517816152213) (lf 1035930177333149754) (lf 99517816152213) (lf 99517816152213)) (node (lf 12691900407449987481624) (lf 747672307484590088) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3162383) (lf 936845484885409824) (lf 3162383) (lf 3162383))) (node (node (lf 2214846491) (lf 126454307012636) (lf 2214846491) (lf 2214846491)) (node (lf 13624713411) (lf 9150612001129799385178) (lf 13624713411) (lf 13624713411)) (node (lf 140752589652176) (lf 675616915825278988) (lf 140752589652176) (lf 140752589652176)) (node (lf 3211601) (lf 1071947978161979430) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1204357) (lf 3162479) (lf 891813893100847152) (lf 1204357)) (node (lf 53328528777241) (lf 8486484144393913319452) (lf 53328528777241) (lf 53328528777241)) (node (lf 15369543875) (lf 1080990362862747750) (lf 15369543875) (lf 15369543875)) (node (lf 125909316706469) (lf 76971719786508) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 95118293082253) (lf 98964502642699) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879620745) (lf 12080627764) (lf 11879620745) (lf 11879620745)) (node (lf 114912724082829) (lf 1103492969715548186) (lf 114912724082829) (lf 114912724082829)) (node (lf 13503521126143398363182) (lf 792714904183635988) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14161207443) (lf 1117018060974129252) (lf 14161207443) (lf 14161207443)) (node (lf 12819226791) (lf 131955086458956) (lf 12819226791) (lf 12819226791)) (node (lf 14698586323) (lf 134703328591940) (lf 14698586323) (lf 14698586323)) (node (lf 8121024600) (lf 82470352125974) (lf 8121024600) (lf 8121024600))) (node (node (lf 101165338640532) (lf 918817895323631640) (lf 101165338640532) (lf 101165338640532)) (node (lf 32438948806682) (lf 9150620994035402981440) (lf 32438948806682) (lf 32438948806682)) (node (lf 14832853205) (lf 765686710423339016) (lf 14832853205) (lf 14832853205)) (node (lf 3277083) (lf 108857557303328) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483134469) (lf 864774695634010123) (lf 999903583229689918) (lf 2483134469)) (node (lf 3422904355) (lf 98967589650476) (lf 3422904355) (lf 3422904355)) (node (lf 1468216364241534982) (lf 1103496267042521096) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 131407143526567) (lf 882806691430170636) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 253963) (lf 16643981323) (lf 253963) (lf 253963)) (node (lf 11745468587) (lf 918833288486420532) (lf 11745468587) (lf 11745468587)) (node (lf 5436465227) (lf 134702523777060) (lf 5436465227) (lf 5436465227)) (node (lf 62129386946608) (lf 8781587009179482718228) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 117108257235091) (lf 8412417942723020161048) (lf 117108257235091) (lf 117108257235091)) (node (lf 132504104607919) (lf 125359358771296) (lf 132504104607919) (lf 132504104607919)) (node (lf 48384216432660) (lf 134705073422430) (lf 48384216432660) (lf 48384216432660)) (node (lf 69826907979838) (lf 855785094605422618) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 120407194820755) (lf 9150611964845915668504) (lf 120407194820755) (lf 120407194820755)) (node (lf 11732696719070832476190) (lf 9150611993433217990732) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 12913153249393756454942) (lf 74773770731528) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326247) (lf 7010555471708161441828) (lf 3326247) (lf 3326247)))) (node (node (node (lf 73735) (lf 918820090991050763) (lf 111063023288394) (lf 73735)) (node (lf 10773348927598900822020) (lf 136350985551916) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14027366537) (lf 134699570495500) (lf 14027366537) (lf 14027366537)) (node (lf 1621357445551800420) (lf 936825694213242892) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1695919) (lf 1026926274868150283) (lf 1695919) (lf 1695919)) (node (lf 26391299260428) (lf 9150611980239078457396) (lf 26391299260428) (lf 26391299260428)) (node (lf 16040714443) (lf 1103489672254357546) (lf 16040714443) (lf 16040714443)) (node (lf 811091) (lf 6272631657866327261206) (lf 811091) (lf 811091))) (node (node (lf 7822230220957885309074) (lf 8264952076524132401176) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12148170915) (lf 8265006138411358617658) (lf 12148170915) (lf 12148170915)) (node (lf 122059885166742) (lf 666607518621007880) (lf 122059885166742) (lf 122059885166742)) (node (lf 3178761) (lf 101166075904032) (lf 3178761) (lf 3178761))) (node (node (lf 15944663597068) (lf 8412526031313100505116) (lf 15944663597068) (lf 15944663597068)) (node (lf 141300197744817) (lf 1026937271729553492) (lf 141300197744817) (lf 141300197744817)) (node (lf 53332287299617) (lf 666609716570521612) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260741) (lf 855785095410728998) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10268844169) (lf 1116987273641295883) (lf 1071964470836396100) (lf 10268844169)) (node (lf 125906229436549) (lf 8855464070661142249516) (lf 125906229436549) (lf 125906229436549)) (node (lf 13893198019) (lf 1103472078725873686) (lf 13893198019) (lf 13893198019)) (node (lf 1941733) (lf 81370840039444) (lf 1941733) (lf 1941733))) (node (node (lf 11879456905) (lf 1080980467862077524) (lf 11879456905) (lf 11879456905)) (node (lf 3288719399) (lf 136351925076026) (lf 3288719399) (lf 3288719399)) (node (lf 132506252353743) (lf 134703731900490) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007269) (lf 909828289865531414) (lf 2007269) (lf 2007269))) (node (node (lf 48929945346069) (lf 10201579544) (lf 48929945346069) (lf 48929945346069)) (node (lf 9002839869819446395028) (lf 8265096213702441074752) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 51683154083866) (lf 936823494652723208) (lf 51683154083866) (lf 51683154083866)) (node (lf 3293455) (lf 107764488110112) (lf 3293455) (lf 3293455))) (node (node (lf 2080595991) (lf 9150422815860589019164) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 8486529217773582450784) (lf 14161600707) (lf 14161600707)) (node (lf 15504023779) (lf 6272586616372495335436) (lf 15504023779) (lf 15504023779)) (node (lf 3342673) (lf 792726999885283370) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 286725) (lf 3342681) (lf 101166479114282) (lf 286725)) (node (lf 6375858207) (lf 9150449837458353291292) (lf 6375858207) (lf 6375858207)) (node (lf 1613893) (lf 9150621011627589025888) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 693631314334793740) (lf 15504007363) (lf 15504007363))) (node (node (lf 352267) (lf 864790088797028363) (lf 999910174259609674) (lf 352267)) (node (lf 11745419427) (lf 1116987274044571692) (lf 11745419427) (lf 11745419427)) (node (lf 44535388921925) (lf 1103486372377247766) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177901) (lf 7674584206371291693076) (lf 16175177901) (lf 16175177901))) (node (node (lf 1543675923) (lf 1026940568519524363) (lf 1543675923) (lf 1543675923)) (node (lf 7449468971) (lf 123158187999296) (lf 7449468971) (lf 7449468971)) (node (lf 123709085556881) (lf 134706147819630) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121147495) (lf 1071957876451164182) (lf 8121147495) (lf 8121147495))) (node (node (lf 48930482233365) (lf 8265006119719660945432) (lf 48930482233365) (lf 48930482233365)) (node (lf 12416622745) (lf 8412697187890150195264) (lf 12416622745) (lf 12416622745)) (node (lf 121510733373595) (lf 6493992579054663139336) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277077) (lf 122058139484192) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597575) (lf 3162487) (lf 855780693203468336) (lf 1597575)) (node (lf 53330676293649) (lf 1008892086894460956) (lf 53330676293649) (lf 53330676293649)) (node (lf 15369609413) (lf 1103464381204840456) (lf 15369609413) (lf 15369609413)) (node (lf 9003074083391570215076) (lf 738667311682322444) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 112711552966797) (lf 14630469643) (lf 112711552966797) (lf 112711552966797)) (node (lf 96768164659336) (lf 7527136372163099492404) (lf 96768164659336) (lf 96768164659336)) (node (lf 114912724033677) (lf 16443179040) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911055) (lf 7674701299961603538964) (lf 16040911055) (lf 16040911055))) (node (node (lf 46732801122323) (lf 1117019160485757030) (lf 46732801122323) (lf 46732801122323)) (node (lf 62126769446959) (lf 125358553464916) (lf 62126769446959) (lf 62126769446959)) (node (lf 1728659) (lf 134703462809670) (lf 1728659) (lf 1728659)) (node (lf 140754200461496) (lf 882790193923620890) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 50031738724379) (lf 9150539907251877609496) (lf 50031738724379) (lf 50031738724379)) (node (lf 104466155454634) (lf 8486457149184428113996) (lf 104466155454634) (lf 104466155454634)) (node (lf 15101304989) (lf 936849886690279432) (lf 15101304989) (lf 15101304989)) (node (lf 3244321) (lf 114355115524128) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9463472261) (lf 1035911486239457304) (lf 999906881764573252) (lf 9463472261)) (node (lf 11476983971) (lf 9150395803058917769260) (lf 11476983971) (lf 11476983971)) (node (lf 13893165251) (lf 1103464381473275916) (lf 13893165251) (lf 13893165251)) (node (lf 135805189808295) (lf 101164465848332) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 647215) (lf 954865381221548043) (lf 647215) (lf 647215)) (node (lf 12550791339) (lf 9150539922645040398388) (lf 12550791339) (lf 12550791339)) (node (lf 6375989323) (lf 134701180977188) (lf 6375989323) (lf 6375989323)) (node (lf 132507057660081) (lf 7010456384819777716246) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 99516339658901) (lf 6641602569237720039448) (lf 99516339658901) (lf 99516339658901)) (node (lf 132504104607917) (lf 126459138850916) (lf 132504104607917) (lf 132504104607917)) (node (lf 1098995421161226388) (lf 6051162634893771505672) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17248952545) (lf 7674701303260138422298) (lf 17248952545) (lf 17248952545))) (node (node (lf 981886983952629915) (lf 9150666008041444212760) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 105565935583390) (lf 9150666036628746534988) (lf 105565935583390) (lf 105565935583390)) (node (lf 123710025195727) (lf 666609712812425228) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178801) (lf 101166076461092) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1237127) (lf 1080949679992307723) (lf 130854232637528) (lf 1237127)) (node (lf 125905692565667) (lf 918828890439909420) (lf 125905692565667) (lf 125905692565667)) (node (lf 13960265864) (lf 1103478675661520916) (lf 13960265864) (lf 13960265864)) (node (lf 15906463915) (lf 675621310113693716) (lf 15906463915) (lf 15906463915))) (node (node (lf 3288473613) (lf 1116998268757737483) (lf 3288473613) (lf 3288473613)) (node (lf 130303739125901) (lf 9150666023434607001652) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192783) (lf 1103489672657010736) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007267) (lf 828753600967917590) (lf 2007267) (lf 2007267))) (node (node (lf 10256524826167014998022) (lf 810731504266543128) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1482805) (lf 8412670162993851039802) (lf 1482805) (lf 1482805)) (node (lf 66526963769429) (lf 828744803935240200) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326217) (lf 936839987327189024) (lf 3326217) (lf 3326217))) (node (node (lf 121506572181645) (lf 102265050841116) (lf 121506572181645) (lf 121506572181645)) (node (lf 140750441922736) (lf 1080980467258097748) (lf 140750441922736) (lf 140750441922736)) (node (lf 123710025212113) (lf 6051207673089068548108) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260743) (lf 101166210547750) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 286731) (lf 3318163) (lf 891806190613872682) (lf 286731)) (node (lf 12819095703) (lf 8043735265026314502172) (lf 12819095703) (lf 12819095703)) (node (lf 55531042021381) (lf 1117015861346893920) (lf 55531042021381) (lf 55531042021381)) (node (lf 1876069) (lf 765688905285763084) (lf 1876069) (lf 1876069))) (node (node (lf 80999653353768227677749252) (lf 1008905279020367883) (lf 999913473465630800) (lf 80999653353768227677749252)) (node (lf 11879637157) (lf 116560312827956) (lf 11879637157) (lf 11879637157)) (node (lf 43985633099844) (lf 1103496267982045206) (lf 43985633099844) (lf 43985633099844)) (node (lf 1957999) (lf 7674593213570546450452) (lf 1957999) (lf 1957999))) (node (node (lf 1812127763) (lf 1026943867054456843) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 136352327729216) (lf 11879702699) (lf 11879702699)) (node (lf 16174948497) (lf 134702925807678) (lf 16174948497) (lf 16174948497)) (node (lf 2040055) (lf 855766398478565398) (lf 2040055) (lf 2040055))) (node (node (lf 396330512580509704) (lf 9150449835259330035736) (lf 396330512580509704) (lf 396330512580509704)) (node (lf 16711622809) (lf 8855446067257749012544) (lf 16711622809) (lf 16711622809)) (node (lf 120410684874907) (lf 747672310840082440) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227927) (lf 909831583300042784) (lf 3227927) (lf 3227927)))) (node (node (node (lf 873787397950718084) (lf 702645113813434392) (lf 936845485422542896) (lf 873787397950718084)) (node (lf 87046201075363972919820304) (lf 1026906485403975708) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15369543813) (lf 1103475376321282056) (lf 15369543813) (lf 15369543813)) (node (lf 61029942616103) (lf 7231889365801174908940) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 918828892453732493) (lf 15301927012) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1400875) (lf 8855301945472603127860) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132676) (lf 134703730999328) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856913489) (lf 7674728321559367811092) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 29139004465157) (lf 131949851967499) (lf 29139004465157) (lf 29139004465157)) (node (lf 91882494649641645491191824) (lf 14228111444) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 48933972369477) (lf 134704133767248) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007277) (lf 828753601236353050) (lf 2007277) (lf 2007277))) (node (node (lf 87421711769747) (lf 8412724187497681911832) (lf 87421711769747) (lf 87421711769747)) (node (lf 855786745484361882) (lf 8265123241897275113548) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8265136760400524181660) (lf 1071957875511640072) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3195173) (lf 6980042784) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000375941) (lf 1116976278524854283) (lf 108863999901766) (lf 10000375941)) (node (lf 15235113123) (lf 112161729380396) (lf 15235113123) (lf 15235113123)) (node (lf 1892551) (lf 1103475376589717516) (lf 1892551) (lf 1892551)) (node (lf 1108012517094375590) (lf 882782498684698636) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1433745) (lf 102263037575179) (lf 1433745) (lf 1433745)) (node (lf 26941055131685) (lf 8412724202890844700724) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 1103478676869480486) (lf 7449862223) (lf 7449862223)) (node (lf 1085498367919390896) (lf 101165136347158) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 117110136316053) (lf 8412490000317058220056) (lf 117110136316053) (lf 117110136316053)) (node (lf 16174686353) (lf 131956831289446) (lf 16174686353) (lf 16174686353)) (node (lf 14967005335) (lf 7453115184498247565320) (lf 14967005335) (lf 14967005335)) (node (lf 3162371) (lf 936833390794637338) (lf 3162371) (lf 3162371))) (node (node (lf 18143888236565) (lf 94568469331996) (lf 18143888236565) (lf 18143888236565)) (node (lf 1581121) (lf 8486511196778003169364) (lf 1581121) (lf 1581121)) (node (lf 14967070927) (lf 6493920523659648335884) (lf 14967070927) (lf 14967070927)) (node (lf 3309873) (lf 936838888352776228) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9739988966106397196292) (lf 11543085067) (lf 891817185730150462) (lf 9739988966106397196292)) (node (lf 15369347237) (lf 954857687458938924) (lf 15369347237) (lf 15369347237)) (node (lf 12175202411205714526218) (lf 1103490770289606676) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15235375275) (lf 675621314945531924) (lf 15235375275) (lf 15235375275))) (node (node (lf 5435957257) (lf 981896874993221643) (lf 5435957257) (lf 5435957257)) (node (lf 792728653582860428) (lf 112162668904506) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396716465226540220432) (lf 134701986283568) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2023635) (lf 6494019608349008805910) (lf 2023635) (lf 2023635))) (node (node (lf 10268893331) (lf 116558433779736) (lf 10268893331) (lf 10268893331)) (node (lf 3557064724) (lf 8855464078357723643962) (lf 3557064724) (lf 3557064724)) (node (lf 1549291054346960920) (lf 675614717875765256) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 3260685) (lf 936842186350477344) (lf 3260685) (lf 3260685))) (node (node (lf 990878240020267148) (lf 119857237147676) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5033730115) (lf 9150593986731289870426) (lf 5033730115) (lf 5033730115)) (node (lf 140752589668572) (lf 7010438364923710062604) (lf 140752589668572) (lf 140752589668572)) (node (lf 3195211) (lf 855775194571587622) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548899) (lf 3228009) (lf 1071950177185234986) (lf 548899)) (node (lf 53328528793625) (lf 9150539909450900865052) (lf 53328528793625) (lf 53328528793625)) (node (lf 11953940565911115702276) (lf 1080989263351119972) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 57181383442468) (lf 891789696731185164) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 86321394720901) (lf 1116991672695062580) (lf 86321394720901) (lf 86321394720901)) (node (lf 11879637129) (lf 126455917625396) (lf 11879637129) (lf 11879637129)) (node (lf 114912724082885) (lf 1103475377529241626) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826572574767) (lf 7674611227969055965204) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161191059) (lf 1035953267681312868) (lf 14161191059) (lf 14161191059)) (node (lf 11745452199) (lf 123158993305676) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 1103496271069052996) (lf 6107603027) (lf 6107603027)) (node (lf 66528373178456) (lf 8781541974282720559126) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 101715094446217) (lf 8412634115505134338072) (lf 101715094446217) (lf 101715094446217)) (node (lf 34088820293674) (lf 8855464081656258527296) (lf 34088820293674) (lf 34088820293674)) (node (lf 990912328639266970) (lf 7010528434717234380808) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162395) (lf 104460584468512) (lf 3162395) (lf 3162395)))) (node (node (node (lf 2483101701) (lf 10201653272) (lf 909831590682116158) (lf 2483101701)) (node (lf 2617548835) (lf 9150666010240467468316) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182341) (lf 1103489669972656136) (lf 125908377182341) (lf 125908377182341)) (node (lf 4058752127208773959718) (lf 7453277316283856453644) (lf 4058752127208773959718) (lf 4058752127208773959718))) (node (node (lf 385041) (lf 16107233392) (lf 385041) (lf 385041)) (node (lf 10994520702001000833034) (lf 8412634130898297126964) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 8707854107422429315212) (lf 16442523680) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129789796432) (lf 936830092259754004) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 83418980840616371656237060) (lf 85772107743256) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 132503030849709) (lf 131956025983066) (lf 132503030849709) (lf 132503030849709)) (node (lf 48384216547396) (lf 134705073340504) (lf 48384216547396) (lf 48384216547396)) (node (lf 69826438225983) (lf 828759098794573850) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 120407060603027) (lf 1008889887871205400) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823350956079) (lf 1008918475173527628) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825498701903) (lf 8781505937789120135176) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227943) (lf 828753601907441700) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221666949) (lf 10469212171) (lf 936859785516154954) (lf 13221666949)) (node (lf 55528894341157) (lf 125355869110316) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027382981) (lf 1103490769752735756) (lf 14027382981) (lf 14027382981)) (node (lf 66527500755045) (lf 8191264172823892541452) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1695879) (lf 981890277923356683) (lf 1695879) (lf 1695879)) (node (lf 26391299309604) (lf 1008905281033994292) (lf 26391299309604) (lf 26391299309604)) (node (lf 16040730831) (lf 134701315194918) (lf 16040730831) (lf 16040730831)) (node (lf 974947) (lf 82469277925398) (lf 974947) (lf 974947))) (node (node (lf 117110136283269) (lf 774702707247513624) (lf 117110136283269) (lf 117110136283269)) (node (lf 3959857203) (lf 16107159664) (lf 3959857203) (lf 3959857203)) (node (lf 16577716375) (lf 7010429355525432049672) (lf 16577716375) (lf 16577716375)) (node (lf 3260675) (lf 84669375381530) (lf 3260675) (lf 3260675))) (node (node (lf 144131132739452940) (lf 98966515908636) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 4362469408) (lf 8486529211176512684116) (lf 4362469408) (lf 4362469408)) (node (lf 53332690018385) (lf 7305577262904345001996) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178821) (lf 765703202024013862) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1188963496839159814) (lf 1035922481355735084) (lf 999903577189843006) (lf 1188963496839159814)) (node (lf 99517413499013) (lf 8412724198492798189612) (lf 99517413499013) (lf 99517413499013)) (node (lf 120410282221763) (lf 134700107366420) (lf 120410282221763) (lf 120410282221763)) (node (lf 129757540335786) (lf 855765297221861396) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 9731940489) (lf 112158642372619) (lf 9731940489) (lf 9731940489)) (node (lf 1062946280693858444) (lf 125356808634426) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 123709085573325) (lf 134702926594110) (lf 123709085573325) (lf 123709085573325)) (node (lf 1728691) (lf 792716003695263766) (lf 1728691) (lf 1728691))) (node (node (lf 1253401) (lf 126454038577176) (lf 1253401) (lf 1253401)) (node (lf 101716973625493) (lf 9150666026733141884986) (lf 101716973625493) (lf 101716973625493)) (node (lf 1794139) (lf 765686706262507528) (lf 1794139) (lf 1794139)) (node (lf 3211535) (lf 96762929217568) (lf 3211535) (lf 3211535))) (node (node (lf 2214846487) (lf 131951865233436) (lf 2214846487) (lf 2214846487)) (node (lf 14161584323) (lf 9150621008329054142554) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 675616916899020812) (lf 1859683) (lf 1859683)) (node (lf 3244369) (lf 828759099868315690) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335429) (lf 3244399) (lf 101166881636400) (lf 1335429)) (node (lf 53328528777233) (lf 8412724189696705167388) (lf 53328528777233) (lf 53328528777233)) (node (lf 117111747289283) (lf 1117019159881777254) (lf 117111747289283) (lf 117111747289283)) (node (lf 130307497435301) (lf 76972793528332) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 112710479126669) (lf 12482723851) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416491657) (lf 7527109350565335220276) (lf 12416491657) (lf 12416491657)) (node (lf 112713566560397) (lf 134700510019610) (lf 112713566560397) (lf 112713566560397)) (node (lf 110621361578709332299202606) (lf 855785094202769428) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 12013756563) (lf 1117018059967332363) (lf 12013756563) (lf 12013756563)) (node (lf 16040452263) (lf 136353133035596) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 1103512763743715396) (lf 14295916739) (lf 14295916739)) (node (lf 141303956299961) (lf 1071939182068957206) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 828746454143238280) (lf 8265096191712208519192) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015911276715) (lf 1035933475868033088) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832853197) (lf 792708307113869320) (lf 14832853197) (lf 14832853197)) (node (lf 3293467) (lf 108858631045152) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4630618117) (lf 918817895927611416) (lf 104465953521726) (lf 4630618117)) (node (lf 11208532131) (lf 7527082324569524437036) (lf 11208532131) (lf 11208532131)) (node (lf 12027736546106338197510) (lf 134699301928968) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 127008828350631) (lf 909828289194442764) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 385035) (lf 1106046) (lf 385035) (lf 385035)) (node (lf 102815948431523) (lf 8265096207105371308084) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465223) (lf 1103486373316771876) (lf 5436465223) (lf 5436465223)) (node (lf 132507192107185) (lf 81370840498196) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 99516339626131) (lf 8486204919017992585240) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953460909) (lf 126458870415456) (lf 12953460909) (lf 12953460909)) (node (lf 117112149942421) (lf 134706147213416) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826371108926) (lf 891813891624452122) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 120409073901723) (lf 1026904286380720152) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691405487) (lf 1026932873683042380) (lf 106115691405487) (lf 106115691405487)) (node (lf 105785658228184424664121374) (lf 1071931485487562760) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162411) (lf 792723700276658212) (lf 3162411) (lf 3162411)))) (node (node (node (lf 188423) (lf 954848891969896476) (lf 114361558040656) (lf 188423)) (node (lf 11611185315) (lf 11543756844) (lf 11611185315) (lf 11611185315)) (node (lf 13960265924) (lf 1103464382010146836) (lf 13960265924) (lf 13960265924)) (node (lf 1621361844068098150) (lf 999876089399148556) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 927837191354318982) (lf 1035933476472012864) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 97318390292645) (lf 1026919679543509044) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972615) (lf 134701583630378) (lf 14966972615) (lf 14966972615)) (node (lf 811059) (lf 6493992586751244533782) (lf 811059) (lf 811059))) (node (node (lf 7822230218758660702340) (lf 8412526029114077249560) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12148170899) (lf 8412580091001303466042) (lf 12148170899) (lf 12148170899)) (node (lf 135254830104726) (lf 675614713043927048) (lf 135254830104726) (lf 135254830104726)) (node (lf 3211529) (lf 855774093314916384) (lf 3211529) (lf 3211529))) (node (node (lf 17594132365324) (lf 8486313007608072929308) (lf 17594132365324) (lf 17594132365324)) (node (lf 141300197695665) (lf 8855473099850629562452) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332622901328) (lf 8191020978444014092300) (lf 53332622901328) (lf 53332622901328)) (node (lf 3342661) (lf 882806693175001126) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1187977) (lf 94566456066059) (lf 909835982286176326) (lf 1187977)) (node (lf 8412526040113556504708) (lf 9150611975841031946284) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14698537163) (lf 1103473178237517846) (lf 14698537163) (lf 14698537163)) (node (lf 1941709) (lf 6272631656766815633428) (lf 1941709) (lf 1941709))) (node (node (lf 14026940553) (lf 1117009264881107028) (lf 14026940553) (lf 14026940553)) (node (lf 4228259887) (lf 12483280954) (lf 4228259887) (lf 4228259887)) (node (lf 15101206733) (lf 134704134553680) (lf 15101206733) (lf 15101206733)) (node (lf 2007253) (lf 936849887629803542) (lf 2007253) (lf 2007253))) (node (node (lf 18143619768329) (lf 7822257240352062128152) (lf 18143619768329) (lf 18143619768329)) (node (lf 1098977826827436180) (lf 8412670166292385923136) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 51683154018330) (lf 74772696530952) (lf 51683154018330) (lf 51683154018330)) (node (lf 3326223) (lf 108863999754272) (lf 3326223) (lf 3326223))) (node (node (lf 4228112411) (lf 8043645193033766928412) (lf 4228112411) (lf 4228112411)) (node (lf 15235342531) (lf 8855464099248444571744) (lf 15235342531) (lf 15235342531)) (node (lf 1876195) (lf 828747003226963980) (lf 1876195) (lf 1876195)) (node (lf 3178841) (lf 891813892698193962) (lf 3178841) (lf 3178841)))))))
set_option maxRecDepth 524288 in
private def p39992 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ce28aac2ff01e20f4419547c1a2aa1f023aac08503fe0e540878061061208ec3aa51a383fe01848d1475585721d543e1522f8ba648b62918596a4571a0417947f18faa1fc2914c419244f1404257479790561e5a912c08301ce0b5401e808ea44700ac21c5221841a482290fc113005d487632b8b08a43700b421c521982e2158290bc44f0ac146068c082b8a42b0ed45ab477b8d6a13c2141c061050503263bd80c8a4271fcc276521188b2156a907c4891771453e030914ea41b0404905c4d301bd4826080920789aa037a8b4d1690125481627080dea4070ce406f52018676037a8ffc0fd01bd1e1e4108786a3fb1acc27751fb87a208a28fcc50b0da947de043878ea3eb1f843ae51f381f602ba8f8c0fb015147be8ce8230a3db0fc4238514fa29e0322893c303224d47ae08091e6a3d31f8c3f7c82d0fdd479e18780de8eeb0174064877510561d740398007225147961a480dea3c707348f0c0530155477e08091dc8fcb0c4c1e6477981921dd43bc882b10521d743f28071001210f28eec0690622037a03bc07723b745ec11851d980a202c2281c50301bd475e0198092a3ab03b42629162a2b712f402e915aa3a703243ba882b0fe613ba3bfc77f0191471602e91c48b871cdc2e151d180a602a20b4c05d02fe05a28e7c5db217547363b087f6a2c701748b151cb8ea2110a8e4c7750191471e1a683e6a38b03243ba882b0eba01ca894d12905051e2e02e878b00ed46ee02e91baa3871d843e5478b8eba20ac3c58168a38303ac8dfc05d00ed46f627f85f4a37700dc03751b982fe03ac17e87baa36f01748a451b580ba00e4038515987a20cc289bc5db09e11eee02e9159101e1eec1408013000e44da8acc05d0eca1e4c8ac514fa29e0a128d9c44f0c9d44ee064913b046146c68a8879aa27f0064064913f0ea51f1640787c48fb720a43ed51af84820bca8d6c11123091fae3ea87eaa2d345a406447778eee032285dc0c909e242ec3ba51ab862a1b2a8d4d17b0451469e02e80e3011e01c48d2c7610ed9468e087816685670e5415951a1810e0aca8cfc3b507a546768a887a6a3371ff43ea87728ee31f144078770a2df03e4174916ea333064c1f251978a2e15ac29c477d8efa0322871c35706d51efe3df90e3065546561ab839ca327082c1e651918cae1c623c1c783105a1d7a8c7c3570731463626b80dea3170c8c155518989c6174a3adc0f70eb5461e0669120a30b019c1078174a3070ad48c0c0c9227e1f028bfc82b0f7d45f61e783308f6f20a43db517b8f4e1d864148760a2f305fc114478f80be1e3a8bbc35706d145d606d83cca2e70f3410985648f1f03243bc87558eaa1e3c0b651718f824554196476b905a1daa3e3c7c7065945be02880a8a2bb021c030823b22ba0ad43da916d905a1f028a7d14f0f6d45ae030915ca2d31dd44158768a2cf03ec25387b380a602b23adc04701511d665ef89c10ad6306a3a8c7eb01921d6c3bf443f8f661eec3a887590eba1fa421f51658ef203228b1c0c90eea1de43a887550eba1f9421fc43f00e5458641487e4a2bf1eec40787e8a2bb08ec141515b87e211128acc06f000a059a8abc08f06561dac8aac82d0f91454e26880dea2a320a43c7514f90521de23e7c7590f9d10fe004843ea29b20ac3c5514b80be00dc075817f229301bc891c0c922461d723cec8210f39451e18e83cca26744cc3d9514583fa059a8a1c82b0f651e6641687988fc320ac3f0514181921e6489fc82d0eed44f63d1822aa277448c3d1513981921de43aa878f02d11e463c888210f7144de0b3806f226b1e2c899c82b0eb944c63d2912f905a1e0a896c45b0ab544ae3ac87baa2531eec06487590ef9449e11d8280a24b04640e547c781921f1c891c82b0ee9448602780a8a23f033406783cca23b1c1439d511b8e121cea1e3c7050e310f161e380d90789446637f84250b52150a391c6ff0e45445e124824b0df144561a583e8a22702041555111843a17820ecc1a703b1443e382873ca21b143c06f510b86460f4a390c6fb0e821c82884d0d7005d441e28b857ca20b08941ea51038dfe146c2d581490a89440611083d4a1ff114c20250fd8102119a87dc6fb0e410cf61a8833d01bd43e62d6809f03d943de37390aea1eb0c6416550f38cfe167c23d84aea1e31bf431087330a8543be2aa854d024543b61ba811502b1158e1fd8562a1d71c041c18378a1d304440ac4bb997722f065e086550cb62f0a5e0cbc70cae2f025dccbbd177619645dc47278e861c9a873c32d21cb1ecc871c82b0f8d438606680d10ba51f4e41587d2a1bf1f9c86ec8210f21436e1ad8378a1b3035c01750d78486091437c50d58e1e1c82869c6cb0daa0c54868c4e301bd433e2d284b4a19b1bb4379855ea1971d1439350c98e1a1c92863c5b50bc520264158808a18b04440ad50c38b4a12e2860c6fb0e4d42fe27690bd8fc242ee41587f2a1730c54355456389b2120a2aec5630dde15722f4c5e90bce1cd285bc4570ab942ce1fa90b2a16b13542e950b3892e09f6268848284d309f4134802ea16315b438d50af8b5a1cd2856c247059542ae34690a98b4a1cd22c1c5bb0b06132439c50a78c8a4262852c117024207aa851c4f90a1a037a850c1210389427e28f8521005d427638d909b8db60da284cc247062e0a3284bc32905ad) (ReplayFast.packedGroup 6 0x4db604081a2a6d71d1c28585f4a6d3146c2a253678d12109c965536582de43329b1c2c307594d8632d8718a6bf17fc338535d8e960f929adc59f08f616429acc567269d43c621590f0a6af021404493558b6a15fa9a9c08108d14d46042808926490e76370839ca69f1c1438d534d8e920d341f4534b86320f229a4c5390db21c6a9a3c6d70c294d160a98548a3af180c8eb534383724d062918592a3cb0cdc8f2533f82aa0dfa99ec32905b14cee09881dca6730e2c1f453378dce19ca99ac2c30ce54cce2ff8622a6630b0c1d3532f8112020c996c4e909214cae042808303b708840ed532989aa144628880dea64f05542a253258a2e16028c9c3190746464a991c0610fd245848959165001e0a0a990c0890992206a87cd0f901bd4c7e2cf8596a63b1dac3f1531b87e24c662229317a3ea01ca98ac1d5011d4c4e01c931181da01ca987c6050ce14c36073848b007e024a985c5a703e14c268fa8070a60f011c05553058b9e148c2c85303841204640e153018d1a12da850c58b21414bfe068860524e94bf6357862d0d3917ce2c285e70ba517b62f9872d0bd94abe04792af04554bee08f835b03854be60c98174a5ef0f440fc806ea5eb080c0b352f38a46166c2e28590a5e3068c0ba52ef81d200fc2468092a54b19f495252ed8386071c0908590a2e30b3c11c9170a5d70c5441452a3a5461aaa919c60d246518ee31d86410df14ba62d58734a5cf0c4c1a952e587fe0ff437c5181810e0c141ca9180a34744cc1414791a3461e4414052e38a36150a92dc111032205d2175c2eb24b54b8610783caa5bf08dc8dd913305014b76260881aa5b7019c10780dea5b301c496bd1a501214b563b387fd09e14b4e02a811106ee4b460c98158a59f08440ba52cd8cfe19da89ed14d22794b2e2ff86208d8f1b243638734a59317e430c52c781c600cc03852c5860e4592961c395060a1e5c8bf92c300260ae2961c39503fe06a2960c3c101bd4afe189821324114af610990d0a577056c0b1811506f14ae635586050ced4ade28d9118a56b177427652b387da10f2958c6a301bd48e6107806724714abe3b587a4a55b00cc0e8806ea5570a0c00b8444a553138c93a52a785fa18bc358869ca1a30c8486852a58bfe19da951c6050c9d4a8633d8676a53f46fc8e684eca53b177494dd1bf253345ec1155087a112133c8435297891a024294ace510c623962949d14d22894a462ee822a8033059c86e8018a51f0d5c1cb528d85da1cd2945c0fb03ce12a4055528987b61cd2943c009087946762ec822b233a059a873c2fd0c5e1ac48738282a50b1ef43f58440a507116c2ae5281903644f293fc61304b549f6014827ea4f704fc130802ea4f314d409a527787160f2a93ac3210d5549ce109920ca4e3059c8d881aaa4df19dc2ff860d04fd49b616680aca4d71d748df526987260f32933d0d704fd499601b8072a4c71c0437d8390a4c303b48df525fa2ee04ca92ec3ed0889496e25580aca4b304440ba52578642481292ac68105e1494e28086d4a2e30bec8b882b4a4a319fc39a524f8052046c1bd827ea1ef109c34490f70c41493619083c2a4970e4c1e783c2a49307d40e7803500dd491e3ae914d02d149168a881668f7f021c16782390f7d490e3b0807287f30fe41fb86f8a483080440d523f80e248f689a9144a41b0c841e551fd875a0f128f6c7412181455e073803d05aa455a8ebc601005d47568a8816c8f731ee486e816ca39305fc8a251b9a2be111203bc05d00ed1efe17d87bea2af020c8ab5169810645a2894c0612251469e07a91fca2bb02248ea443f80c610fa8a5c1f722950ace04382b2a2b303bc2765137898244da86ac2ff22b120b604491ec8b87133c2e1482b8106469a414c06b241905a60fb8168904f07dc8dc48258106475a411c30322b901ce02e807280eb017403a407180ba01c20d4c08503510a0603082808127020c04942b5810e0ad20d5c085035506b604281ac8883018c220408f8106023a237c08908dd10f6031843c888b018c222444380c6110a142c061050905b602f816c82d7017c0b5416780be059a236c08908d902460418090812b020c04a482189d2123a15cc087057111c60448470856f021c15b481d8df6435240bc829102d200e41488028f6320a43d8478590521e12385c82b0e1517ee41585fa903720ac8e4474f90561d3a40cc82b10391fb641587ec8fab1f5441248138faa206a408c7d51021201e3ea88068ffb1f543fe47df8faa1f7a407c80f104520364078818900b208440647d9904220123d4c8210f511d4e41687528f5f20b43ec4757905a1eba385c8270e1517ee40985fa80331d5c00c47538ea600623a7c74f003101be075805d00dd449e0309126a28b043c02f9144a46b07d491a47238e1e1c8a393c6fb0e4d432637d90c8a1db015487650cb8df6432a311c6fd0c450df6380837c86ff1c041bf50a780d2429a146c0690519151637f854482eb019c0ba46218dfa1882314c6fd0c51189637e86248c4f1bf4313454b8dfe152a2a3c6ff0a8d150e37f85428a931bfc2a4437b8e020dea1c0c70107010de638083788e4b1bec392523b832646b286dc70121b542660349098a4730c848c647bf8f7e0ad291bc18b045501be8d4806ea46b021408481cf035101de2ee8076a467182c01752318b6e)) (q (ReplayFast.packedGroup 6 0x174a9fed3fd0ac154d60fb9533820e059aa98c20502cd54be19483d6aa5b080ca78552b8a5a04d2a94c59f09694a660fb80eb2531549e0ea80e5012154962d59368aa47122c04855218c620bf40789323088a004400b94aaaa3f01ac034951d8e22193a94cc17f253201c2a8dc2d5012554661ef8734aa2f1dfca8ac8110b79544e11b8280aa231bb42b2550f8dee1bc42b2550d8b623c52a85c0ed05fa542640d91390eba00140385507847644a2a82c25706dd540e31794a8a2d70c0c8b5550192560ca447254ff8d0e1cd2a7ec18103ee08c2a7dc2d105aa3612a7cc5a925c553de36d836aa48f491c8dd54f58bfa188aa79c6f30dda1582a78c3090f7553be38894ca8ca31d2439a464d8ca21bb432654ed8b524da2a75c033229153a60088444a9cf1c1439c54e588f619c2a71c68d014e12e2a70c2372955537e1da910e9ae70fc42364d458a2e14da44bc87b112e095c48e4d439a8635140e98d729a8707540e78d42a9bb095c30d5319802e001c98c54db8d061882a6cc03900e2535e20987af0ebd52fe0338065297d53563ae87e108794c7698e8090a9a704b429e54d180d601942334db980d601946df86351b71533e8e1832ca99b3c5438794c581ae034c0358067298a174aa65c06b00ce146c2b054c98e12531e3488738a98b148c2b054c39b5206046b354bfa97a52fc6aa806700ca53060bc8d66a97f019ca5e80651af152f6a5e817f030a39a2a5ece7502f63b3a3dcc7b9050535ae6b581791ab152ee0bf8f86a97316840dc81ea90bf05fc0c28e6a90a7214c42f54b78b421cd2a5ac06b00d252ce2fe864ea9631d8c3f394af887a002403854ad8cda19bc32454ab85fa44a221fc43f050552a611b94a786160a0aa52c15f02b2528e2d58542a48713b492187f68f8b1a9c30286488f3f127c3b8c3f50905162e08481d303550ace2c581ca83530e5416882b303520014009877085671e7c3ce87c50ede0acc003808ea94315e40d6477185f61dc2a4fc52508061be2369c58d0ac51b3e367872b0da55276101816ca93710dc02a8626a93319a437c54978bd63c54851549584360f52445c88b292a24f40968a10a92b04a409889a09117257c4ee812b1581217e4178841026220d2429c88b10a604b442f488b825604a4445549392ee195c4ba5491811a077aa47c7070e2d523632d83c6a9171d2c39a54898db214e2a43c5a70be1521632d94838c2e520636b8718a8ff1cac1f3547d8e0a1c5a299c6dd0a661862a3dc73328f307b40f5804f015951de23d84b6a8eb17e430a54738bfe0af433954718b6a15eaa37c68d014e0bcaa36c41d085e00ba911c01d244551ae02980b0a8d304941b6546784d60e028d1d1a300e5519604082aca00f401c72382d12045518e2fc86e2a55b07d4956546181020682a2fc40d0c2951762068536a8b716b425a5459869a1b52a2bc68f0e7551560409453889e1192a28c6a10d9939c673a8e7103a23742a27c12d06d55136098836aa8971ccc1795449824a07ba90bc711242d3ef62d193689c6b0b4c1678e349c47388c1688fbca88f159c9a454458ad24feaa21c5170ad204b429c54418a3a165aa1fc73303d950f61c790c0a87700cc98dc4c5263546663969198a86750cc79e54398e021cd2a1bc5b50af950d60198071234a2092a19ce3b03a23deaa18c729285f093412786f8a85b13141f8942b888a47a423854298202144aa13c4c9284b0fc431a8444a84718d422154218112131c40d541f8612081c8b2541d81ce03c46a2541b846e0962a0cc385282f052c1c05415809e503aa09c18302d550462eb85c0a81f03e417080aca81b082c1d181c2a8170c3c16f940984820b2aa03c7070e31501632d861aa807196438c43ff8a4a154c1ff86f89e2b019c78a54018b4e4c9e28d9326a7ff426415353fd8de6193a9fdc5170a714fe619483d2a7ef4c2421e53f59bba060c6e153f38cf219fc2414f178ae6201c3b34f1580d61572775cf151e2e18bc77553f1897e4c5c22153ef859e46829f6c03327d71224048477185a21dc29f4c05502bd1dc6047877123414f9e322828ca7cb07f408781a8a7c700cc071923ea4f3010c93c53e18632037a9efc67f0ce54f760768070a7b71d8c03853d98a6a15ba3c1c5350f0601c29ebc3a107894f56083810f1b891e0e3c18134a7a712ac05686870a254f4608f81caa79f4b5403853cd8ea61d7a9e5c03500e144e602f9138a79307f4922879b03514f1e02c802ea78b1c3c9e1c74321f51f0617d832b0f8246829e0c2fb04720b3c15a53bf899a18b422253bd8d660cc29ddc20b07464d2a9dcc3a321e94ede0468494a76b0ec415783a6a76703e405653b18b5a029c0f853ada75a0fa29d7c4e321714e562d19394a75b4afc2fa53ab8bf2185a865c38d21954ea60a3837aa74f09ac1bc53a5829e0e141bd53a38b461cd29d0c5a30a85058e08981c282bb058c00e815ca73f150c3798620a73b0c641e5539b8a3a150a9ccc67b0e694e5e07d8512a72b17d42f783e9257e0f929c9c7410e694e460418087271f095c16d538d8dbe18629c5c6830da94e2607d80aca70f16d42f053858b3a14742a253838112020c9c0c40d09254dfe28e8548a6fb0ed41cd537b8106021c99e53798e920d34366537788564dd628d8546a6e7159c38d53718ad61c6a9b7c7470e69) (q (ReplayFast.packedGroup 6 0x22ca2456a787520eb418c92e0acbf0ca4b2f56a584a61892b51c4e9011a1242b50c6910d770ca435d569f8bfa1892b4ec2d506dd5a6e12b9404ad331a2431056978b6a1cf2b4ac04f01f202a2b49c2250bc15a462d480a3086612e2b47c6ff0d0a16a4328568d8dea0e9ab45c60304c6188ab44d4f70e355a1e382870717895a1630182670c455a0e04681daad031c4437c567f8e061c6ab3ec59d0a3a016402a8548acf71a0caf555b58d0e56d2b25d64b07a559e6200855aacef203c3f4538da71a0da2b3ac70716a559ce28094e2ace304b49a4566f881a14eab36c12b12cd59ae37286e70c9159a637886f50c91599e28585ecaccb20343f45663869e1b52b30c707152d2b462b38ad0a2170ec4885565989ca5962b2ec7492cb9597e11083d6a35746ac36a565d869a494ab2dc34f01bd59661eb83230da9595e12b95b0acab0dbc1b586e10db614ec3098718aca7159c59e5201869e4802b28c711089e156ab27c5230ab5593612b92c8ac970c8c367557f8b4255fab24c7411039591eb198c02ac8b142c36556438b4206e439a86e90b25590628a8538ac7f023416d563d881a58ee0468492ac73014405556378d1e0c8c366563586860bc2a47c657291d58ce0989446ac63094c1b4562f855a58b698382f6ac5714ac0e08592ac53022c17b51918e0a4642b13c4e50da95896098959bab3614eab11c131269156be1fa95aeac431c145a1561f874e082c0e2561d87960e9ab0dc08501064ceab0cc90326a22432b0bd0e315ed5856110821b135d584e84f85430a8a0fd40a0802eac2316d488755a5ab4a2802b07c0db0795487e2a1854507ea487a9a2c5a908664d12b06d5990e35582e0898158ac1304948715607805600840af5605834a07b2b01c6fb0e861cd2b00c525005d57fe19183d6abfb04b48cb55fb824a0daaafcc13121c557ae20195eaabef093c1208622abeb149c01755f38e0e500aaf8c691223957be10495ed82320712af5c3f50c4157a632d86b8abcf53dc38c55e5876206941d455e38262578611081deabbf17e432a8614abbb145c29d55db8e1e156aaecc2210bc5575e84c82a4abab0aac16f82a8aba71c3432455d18e1e1be2ae7c131025a2512ae6c02f06c6572e29386f8a8e3145ca3855c981ea474a9c9c6fb2725571e39686d4ab8b04ac8cb55c38e8e17c2a1bc517286d57061a282f6ab7f0cfc17b55bd80b212e2313c43504f6189aaddc429097156e651b813117c956de348911aab6b0d1caac55b384a60dbaad8c13106dd56be1378626ab5b0884ad5c3b507a956a61378628ab4f09bc31155a5843a2622ad1c1310a795686040819aab3f044c0b05597ab2e175c2ee8cb4ab3b14e4acdc6e106d556663828a9cab2f32cc2ed8d36ab2b159c2b48964ab2708842f2524381de490a0d4c2ff03514abe07292aea5e30844978527b84e249ea8cec1fb23394a76077929ca30307fc8c0407781de01da927c111249d55162659544a963195ca034e3581de52c2711ce351c454ef607a93bca83f0184a0f523781d648daa08c4c128214fc607793f08be708342f952fd899a4bf23c8c3090f21469e26191a6a3631a048d8551b807a546aa50c201294151de2cf9476a7a703ec9e9541b806e506aa11c4cd28454a5e0749296a793043c9e4531580764c528fcc74723f1494e3429252a4930614924513781e644da86ac0f121a956462648470ab1f131441645c3840e170aac0c5a12b01555e25e9556aaa30834aa8558d841a54eaa9bcfbd2a6d549e01d9526a9c716b4a7154738d0251ca8a3c20f228d5076076941cab1719549d553e7863e4f9a9a1c5a12685561e341933285d703ec175482581c620929afc35b074d4a2e33e935e8567083415950a1841a4282856c04f2515223e18b90ac911319ec447867d12362224340887904ae561aac4c05104fd561e041808705b621e2ac2c2a10d9d560e31a843eab0306e42ca557f837255ee2c986f707595216042808723294e4627188958636037a447c72b0e662224447808301124cbc44a849109ca17d2479c2572909225604180870d0219f443a938f121d223e33e888f0cfe23ca447d3910d0219fc4384889911255ea446c65b0e3922260448083092219ec44a867f111213a444784e5111a1ccc395957d8b8a17aa446c88d2afa223c399872b010a02242bf85b10bdd55f633d8895265e55ee33f88888ef31de4001801127ed55e637a864eaaef17fc33e8622a7e74fcc339557582fe53c2ab9c185006a4bdaab8c35b07514c661f68440a4db0b3c8aa443fa63210fa197c7f70d660c048b284f109de0864242926d065d55be271956d8426174aab5c05502c155a632d865916d9559e2d18544aacb2f842068bc2905700cc41542b382420aca868c06501ee4342983c0f7260d558e02481110322056aab0c51d0b25557e1068162aabb1824017555b8ace1c5aaacc7490da1555e1f7848708d955561d683ccaaa704842c781caaaa3136c2c685d2aa9f04648c2554d8cfe182c23c8670aa97169ca7fc74729fd4f7601a93dca5f3044497c55498e221922aa3c23f051946c616182f0835b46c40d650bb8d6a42eaaa2c08500c608043a892b2a94f18d4a5355438b5a07c2aa0c5a90a9154fe0928fbcaa7b1a84326553b8b1a0712a9cc6e90dca1592a9bc06700d6157406b80d3270a) (ReplayFast.packedGroup 6 0x5d7e2d0975ea44f16a491356858e96521aad4c68b2b51434610990d0aa37039ca8d54778cfe51da98ac0e5262953062cd94c0aaf71684abd539b8d165a129cac59d27350cbe3e5832ea48b05f492244b38e964e52258c4b30e6612c2c09d317087946e631a91b9294d4fde0bf8e3521ba05a400a800527ed60460259108ad3b5a741eb580f868609ac1564335868a0cd406f54f584de53d2c06c6212d1651b2ae0c09d2b81602e18f86ccb0131bbc3788122b00f0cec35286ceafd35aec0178139036a149cbf4580581ee02b2c01c601084618820d4c0e703515fe62d097f8b0031e643af57ff8c861be2bfec3b512d15fee10983c8aff35dfc2cb9305041a037abfbc0ff05555fd60b881a0afe74d2c10581ecafe307c40f6811327d15fbe02b815eafdb00bc0da9074afd7149420257e982de048a5d2c56d17495f9e35297d70da153062e29340a97b52f46bc94c11aa95f963508672ab971c44ae557e3911e5da2bf0c6830c455f7e801901f05a2390abeec1cb03d95f6e0a381f0afb3174caa88fbb84260ea2712ce251ff638e41698fbe9c4b389416782d51c65389671282d11f75292e1da8a4a87330ed41cc557b836e55eabebc30f062a19cabeac30f05955f4e02c8620a52f00fc94b57d186b60deabe7c209023205d2be6c20b03955bc61ad96f0af970fd40174d6d9ada39ec6ad817f1cd95f260b3800d10355f1e2ff86830ce619dc3518ed7acf6120a6b6cd7f1ada061476b4d7f82f205ec6bf57c58802120abc7d78f0e795f0ea628f14af831bd437694f327520dec2ad8211027e05d279dc1e103453cb679d83d11e595efe2ff8683251619dc12097ac88ef11dc25757bd8366164abddc03727e15ee6bc48b0eaf6f0c4432557b587e65ea2812c6832f5a4a2a7e4d0251f920b3c80457b3819e03341e457b1a03e3f141679002af5f188c37a8378af5b19dc35282caaf5704fc01757a986ba0d7c01757a7acea1c6abd2c5232efd542e030950aaf47062c94e57a182ea1572bcfd0630e6e40e2bcec459209d5e6e2d5909f005e05042a2536f8b4e4dbabccc73f22362fdc2da8c06af2f05c410a5795814e516abc9c14707015e462b38af0af1f1c245a8578da076407c1e88f84af17368474f81851ef51de60318778af130ed457e4397876a0e5abc3cb890b6a2e42bc2c5a72c055e0e08a81170df15e0608d86f8a60316b4980577f8b421642bbec35715e95dee2ff95a78d02569abbcc11303d95dde08d8560a30308ec8c055af813a07b2abdc52b0b25189e2ff8681058619cc31395af03721684abd9273075556bead786810586029c13782f4aee345fc3d154b5813a0bca313c5ff0d020b0c339867709ba1bf4bb797710de2189c0dc85a12af60eac32892bd296a4aa2313d5af0dfa0b0c2ff86810cee19cc26e976f2ee21bc4313946f08f25c7cb5d94b5217156be16185ff0d0219dc33984dd2b5e120a960c3bf25815dd634097738b4e522abb8c3ad074e06c40dc83bf01be009c24190f707ba51babb7c09d068a0bcabb6c38d0e4d5dae27f85ec8937126c39a57698e22192abb3c44908cd5d962b092cf0ab55d8e3828b56aec3195c32d8ae0aebf06e42cb575d819e03341e5451189fa1442badc50b08cd5d661c1934caeaf1d2c2d391bcaeab0c4c1e55753ae6e0de2ba8c525293e1012b98c44f2e615d3e542825715cd5d363a5974b8b4e17d2ba4ce6305aa3f4a9e1c2530c31141e38693c289ef141c27b80deae8f16ac2a257458ada25d2ba1c56d13415d069a78b4ca1ff107c87f573f88a61922b9cc0ad03d957eeafd9368adb31c4437c955d8c0e5572913c685084a489a304c6092db14d0e0dc973926855cf62d5973b84ae0dbc1b481250dbe5c242a457398ba24e72b9bc26104e200bab9ac6070896193ab99c25321d55cc61e58321063a1932b97c38b26995cb6227845eae5714943039680ae3f1d24b8f5729a33613b2b93c08108c95c9638d86d70c2d5c8e1a7850f0d9d5c8615782d6ae3f1a14857571d8146550ab8dc2572b155c662d8873cae2f06940f5571580aa49f22bec6d90af95c4e27485e4ae2315a4096959cae1f04b41b7570d8e1e5c2e1c78724ae13101c30c54f7a9ee1cf2b83c145014607bab82c353054d5ac621296b0ae07007c014815e8a0713d4281520580d64812b80c25706d15bfe0969504a88316ac0dc9440adfb157c2b084df0ba55bee0f581ed2df3013c0af56f781b6144ab7ac3292d955bce292844908095bc61c293a8addf15a4b4956ed84e61892b75d12f0fc55ba62da81a5220d5b9e02981eeadcb51b4310539d875a4e741d456e386521ae2b70c6910d715b7e18783a6adbb1cac1f451b38e2246cab6dc44f08cd5b66144864eadaf193cb6ac29308c959c62b59670ada7113caa456d18d1e16c4a7356cf8d0618a2b66c38b03455b2e11283d6ad931c6c36c8536ad8f09d431456c58e0e2ca2b61cbd50ada26a2848d08b1f5e176c84856c1ad760e9ab3ac7052ce95afe1f2829b07cd5af621596aca0eb5aec1d44f95ad7a41d42ee8f94ad7b17642eb8f90a0ef3e4c83985db20ed5aee1b08363005d5ae61e88fa29ec33d841e88fbeaa03540443d56b7874e19ac37c56b5826a44c411556b38dfa0d8430186f8ad6316ac0a4854aad5f0d541b456ad8b564b8ab55c2930c995aa636f8368a893)))) (q (q (ReplayFast.packedGroup 6 0x28da68bc6e50dd2157c0b881250e621bf439486fb0dfe2f84519853501be525c0f88097013e301cacb80fb0872345ac68d8c901020494c67c55503356336aec98cb8df61bfc38098cb0caa2f940988ae6b1971bec37f870117c204c457158c981021b94374855b08ce135437486e530e61aaaaecca330caa28da097c081024a1b9c37286fb0e021ba4a8f844f2db615842ad84e509ae05c42d898c7319204bc4f190a32bb22b52c64c1250df61c04c6498cb02625b3455858cbad9a281ac64c7290df61bfc5c09209267104be37486e5089e15840b880812db6135c373951f02ee049437d86ff318e632450b8571025e1f6406f90a30ec603845e98071044230a2c64c1250dce547c22784d7318e1bec09889f8b18f1cc40f898bb01bd6316394872f09f61b2c2708466b1871cc49b558c18dca1ca439786e901a2113427d90d30ab562fe28786d4b17b1bec38089c3025a2b8ac5dc0fb01ee119ac5cc7310e5262de28685f4b05b010cc1658b58d0262ce3028672ad6f0e9485096b6b163044cac652e98dfe4ba2c57d783005d4c7e98f955f0b2162b612b9482b1570afc1d658a9809e02c2c53c25722ed560623d9580b14b1a0c3655859854a0a9c04083909f7708347dd58058a465f12bf2c59f0b215ad62ed822eaa8b017407682fb0191455e1e882ff22ad3be677c91ba9453196c51455218dfe167439a54f58b6a539a98cc10703ee5ad290ec59b0b4e07128afc5ab30b141a60239804a0a701449c450478a364da42a1805725a1408e7de85a32043015c2a1501d8d1653d27a2c6052fc937fe7a298a51bfd1a263448628a037127402793889fff044c08b85929fef16ac2a44f6d8d424c3a7a2c1d51bfd3cfe4b789370a6a380a79bd0350c623f72111d5b71395012e0c88111259e012c0c8845b053e0a4c14e845d04452d8617e8b5d8c6244a2111c11100ce5f3c0ba80d903e640845ae82231f123db47b18f7d1efe18c4c1d915f22d5088e4c0986f0446408c82990491fd63d1407882fd2a89088e5ae82231e5e3f747f08fd91fbe03c417f95448447088c81a904720312d76120802f0a4a529413595710595088e1d5822293031c443049735005d088e1f08223161618c479f8fff209e0e542ec8b6316ba19642858b6084470c241e88f37203640747fb86312a8a0e541118980a0b72c3c90e8b0aa08f132ca905021822205d40f98f871fd241a482890470c624c643f4912b204218c48b590052a421334262906b0cda416aac1c4cd2b05535e01c83ef0916535c793c0e300e538560fc80f30efd32562da857d0e71312e6258c9503aa3122625c1d3039e312a701ce0303a6073c70a4e039c0607547934dff9c22073c6ff51b9847613348dc58a583a63c8ac51c37707d1628611794c38f521f326cfd4c3031605fc7804d659aca062c0bf8ef69acb35940c08d9eb13f00a40ac589d8066023ac4bc5ff0cfa625ac4dd78302b1626608781aab12f5f5c9045895a85e0b2ac49c4db0b1a1dc2976c20b07464bb2c48c4db0ee1470e2bb81c49df3470c1954ef585fe44ea763c1f91d8d3b9677c8ef527823b92968c11125a1623e1f884c5088962363a585a30be9622e3e790d4b113021c0428dfc8f8308e416787c0b10f373c6e487bf1b996216016802b06ca0fe28f7c1f723de059abc2c1791ba14a463ef877294431a04bc24a03944224fc1128a02a16b084485a507781e64a427cacf9520ed43a602490e8b10701240af4c1197fa2f5c2b38c10a2534c8c22280111413005c8944991b1062e4c4c8821d1411620ec418a27043626dac41c22504422512b3bd6770d3962063419378b05319f4c14587f8e560bc2c3ec68705e148c623d931e8d2b1a54918587b829e0e02c3cc0ed299e01cac3bc31f2a8d486e02c921b04fd5dde29397770df161d625e84eeb0e7156c2b0821101be143c03f8466b0e3016413f586f8e1e1c92c36d7a9005e04ec1bd586b889e1922c34c5a30a16570ac33c0812db55c9632d9724b0cb142c2345863829e151ac30c5a12725617e26d848294d31bdc378855e929b29a44a68567129561765368a790ad22552534c56d0ad629a2c2dc6050c95616684f8542b0af0abc947585589021642c29c5270ac161463a4834d28a1613e1a3984d8e920f9ac25c0592f954e5e24e9396b093019c83a8119005d611e31a862f20a561161d486eb308719fc857584183c20712c1fc0f5065a13bc3fe87d0b00300d408481cf01d606acc008070b07b0814a99583b89964acac1cc4bf256560de07f80650426481ac1ac4c507e210f2c19c10903ea06aa96cc48b25b1093e165824f0ce160c62ec81fb246d60be08c958c8f0700d43c1582d87da60ae29a8410b05317fc33955618b3a5582c0ec0e3263559fe302933481a71c3cc1488a92cfe22ec2b6856701ae034c011801b0e223c542e9981d02b254dc420581d80ce0194011801b033605849ca981d116560a6454967f117615b42b388a3220620dab3fd67f299a22eaa5dc0f507ad3c0e78194bb1b55609e2668237237160962358670b04752c442258218c6a539ac0fc42b29b5607621594b1115d606e1c581a0b03305ec0bc8d80a79b4f3403958178d0e1d241a386ccb02b4cd4161968ca66b1a0499a4e35897e38d29dec301277917ce26a85f2aa6b05e4a9a57e58cf65f92980c0a72601) (q (ReplayFast.packedGroup 6 0x634626d84e30ce157b61f9843898971f843ff4b67acee110a04bd8d1012e312c29a95ed025a634c1e398d1012e312c29a95ed025a634c37e89bf16ce52c44e258d38df61bf44de8b6728ea270aaf6c6fd0df61c04af68add16ce51d457155ed8e021bf42b595ed12bd634662580970df61bfcc6998d1134d634e0c38097196d63465b39407134557b638086fb12ca2d9ca588960a48708dc17e82829933025c6824c4b9932312a8fad1f500e9345eacb8d17196134c626092429a2f17642ee8d3099330204092819b1932025c39886fd0e521bfc3748cb71a2e07340e78c9f041257b409794dd0aaa11242f78591272e11a402998c1893e10e2a6ec46508ce62ec94ec4a723c1345e0bb80970102310401a80750ec61ea43ae87e1024a066ca6e812f0aaa349c2328467317660d42538d2b31824782625c08102ee025c620803500ea312c3ae875f0fc21dac65b8c5d1a5603aca9381d5306a4b642448d271a3a34ca625c081024a066c0bb8097006a01d43af8763225e1ea468b98d11896327c08492791a4e32dc68e81f5253a34cac68c1250e6207c4c178cb718ba0754a6ecd3d306232da68ec4571a39345e23581250e6207c4040819b0dca1ba421d8d17305e156a68bc177006a01d43af912f0ed61cc404b87291896327c0848d1724f217d42728c5d01c6123c0484d17989605dc01a80750ebe44bc04b8125193e0424099873103e2634429a8d1718ba53744154d178dfa1bec68b8a2cb1a31bfc4f6531d81d260d4244931cb19f1bf437d870115ba04c451658c5851a0a8ac60c7310dfa1bfc1fa877108721634b7358bd81de46d2c39d6750e315e2637286e90ab5471e39887290b9a17ba681c6e50dd2157a66eca2502622f4a64cc177012e0204620803500ea1d943e798c52cc61ab409287290e5e066c65b80671932037c19d8cf30d9a43541908d1299330494c6347918e521cbc36591ab2cb61b9437490d301be13842ad40978dfa1bec380809716ce5d0c3c88ad531aa62f256ac6fd0df61bfcc6b47918f221ca439798ce8f23596c5b397430e621b9437586fb0dfe1c043748cdd31862b54b3198c101b661ccc688029046a1e442af92db0412471c1d496fb26820e446538d0319ee2644bc497868f231bec3808555041a084c8e38391190a334467b8c9902fa1e428e3c729238d6346b3198c12cb61b9437480db30e6112409287310dd61ca437f870131a6155410685d11f76084c09196fb31a1634eb3198c12cb61b9437480db30e6112439886eb0e521bfc380855f25b608240b983a92df64d04c68c02f31ba14d4c688457238e637ac68c0790dce1ca439784690d961b5421483430ac65eb2c60d65b3182037ac61d65b0e621ca42f785f50b9a428a66ecb672e86634466e828cae871bf4ba1856b31c2630cc6998e59372638e32c89bab1c315ac2b395950cae26baba1c6fd0dfe632cc618bcf0cae5d0c5e64bcf979e15b44d14cdd8df61bfc59686fd0df61c0429a98bd19ba630cc6ad8d515ba19545734cdd847e091c37e87290df61bfc397870115aa337422b84590daa0d0c14a985d186632f40c4896504ae26f266ec6fb0dfe1cbc66e8cc131be0d341788ce7059e6172c6fc6fb0e020e4467c58dd8df61bfc3808ac7134e04a450b55958ace15ac4d84ad58dfa1bec37f98d70df61c04c6a959515a9636e50b812d13c5634ec65865b0cae634ac68cb670dca1ba42b0855b04226342c6cc5670ad626cac6bcbdb17ca19545f058d58dfa1becc5e812d138e19544de58d38ad62702c68c17500520a325b3d65b0dfa1b9c37286ff0dd2113c324864f0ac2156c18f821109c605d400e802b01be01fc23384650a0610e204bc6e70dca025c5b3844f0516193a5b3cb670dfa1bec37f8b2916a22d1c2b3865b167e630c5a74b67812e1ca437d872f16ce525c32a8b55319f0cecc5cc6a50d99525e37e86fb16952d9e04086fd0cae19645b38567292e630c5a454978dfa2cf25b3c6fd0dd61ca437f872f0e02632c560833b0d9a0c6c190831f074e0a9c5b3910d84a645da04bc081025e049404b910d089e0204c63812f2cb61bf406f98b92cc6632c2b398cf17fe195ca4b58cf8dfa1bec37f86590cb63042c65c6fd0dfe632cc66c6590cb62f5ac65c6fd0dfe63265ec865717bd631e0b8819aacc71ca43979662a92f113c040812f2cb61cc437287290e5e1ba4c67855f02e2037ca4b8c052cc7143cb31510d810204bcb2d81250dca1bfc374856108ce05c4c6398732146443432d98c91446159c50a58c98e0263242b3813115a5632637f8b2aa21b1bf437f8d17164e1bf4380856702622b3a68bc6fd0dfe28442b38a1e825f1b94374844d0ab6135423340978102596c09287310dfa1bec37f8701025e2f6c56e8131145a07c40cd8171318e037c22480fb013e025c21c8468825f0204092812f033644342268449089e596c0b885551a2e037cb9198caa21b0204b2d81250dce1b9437d86e90ac2156c233817109aa631caa49873319904beb2d812f2219596e37286e900ce01ac2b0510d8dca1ca439786e93192138422498d10abe05c468b98cb221a596c36a4d178dca1ba42af8171024a1cc437d8d170caa037cc6980fb0a1e07c451b58d3810211a406f98d30e621bec0f88103069e28dac69c6fd0e521bec37f872f00a603e421c86d5013e) (ReplayFast.packedGroup 6 0x377c6e997cf02ee06542aa8d411bae1f0c8b08761295d1f0e8c98dcd2f9e1f0c3e58e691b960c741488295071637246e783c304720b3c1c991a09cd315548c98dcd1bae5f3c0ca8d4102ee153c2ab8067188a39a46f18321257a49cc1e683cf07b20e846e786f906621ab497f4e69a372508c00493089ccf529c6eb4e2d8c6a0fb426684449c0745541e881f9314137fe1749166849702740f840418082084cb2496670495358e49c893b0ace250a6a1c429179b01e42344b7f80aa056a526c56b0ada2f324e6c687068663ba4a3cb8b0ace2dfa125c4e10c8a0c7c9f3824b049200a400f95470082082c10980cd0d5a19ec9509577149a1b1422d84570a02158cc0293951b2e02ac1d682f1078a0f3cb979759294a251c4a689cd1116358c29a8dff1a863cfa6ffc9f1127215b450b4d639c0627c449f94b1142e15a44a14a4d8082082c9f38249149a19ec36a834d23f931f66ff8e70949b1d248fe40418c8a0c7c6b196490cf619a463e80410e521d243a386c11499388e1e88f70949b19141fd868f00d24f9c00f96c11b3a29346f6cded169a2d4ca588b589bdb5ee457c94b11bcf2c241da8af695f32c2c1da8af8949b3e5452696210e7529366078c0329623022525ca4d1496297a6cec54d0aa6445a6cdcd5b165e36542b4856b181d3666aa382ac8083358c33d8041256e54842b14d95acda25f26c4cf851af2060c7674041863e19140208989803e0a32020c31f0c8a358c1fd867b0cd231f402080692f52551c4c483789acf5ee45ac4d5baf72356c1da97913231356e5818567160d351ebcc96750e752626322831f00d213846b1867b0cd20fec63e804126be551cbd490eb27ce00a4380964905320e1c14a91f90daa494cc7784570ac660149c485d10df2365c2ac815b042a06944c4894d1ada255c4aa894f232225424c4ce25131234c44b4897d2cda388c1cd49899a8e2622698c1830312062c7334c7daa8e188a623cc7d05a6311a64cc0eb22f1252e4a582d3059e37aa4a5cde705a23b7a020cd63008208442e8854d0aa6158c2809253052a0a5c0d0846927ce00a488b97ef126b31a464c8d008083358c2708645063e19ecb2480cd0d5a252c02091f90daa494c22d84570ac660146cb93e72a8e007c0148161015624d410485590b261cc488b4935855a365c0f9819b12692e065c08a0702622ac249ac2ef07220f3c49a89cd129b2534c2e493585de24d44458d5b1a62359ca7d8d489acf062407693dd0eba1d948a687cf2a660cc417f8ef09ab70bbc49a8d47006a062403a875d22fe4534a998ee51aab524c4bd4d4dab9e26a2698cfb91ffa184c7fc49cd939a3a446e682d51cfd27367408d471b9e03b4c434041852e358c3628469052a0a3c33481f327ce007c01482493272121424f97f502be273402089d18aa220962ac86f8808301047518dd11aaa3a0c7498e6901de0b4c0c19434808301047169001200a365401d85d71a6101064128da71b4236246b38d4d1b560c14020805f05a603a42609168904b00d40c480750eba1d7c8a6876b2a6637b477082d31049273664c8c689297358c322831f0d5a252c2b1850124a60a3c14a8297090a11a424f828d00522734bfa97ee939b390c8018ea5007636a40718f270ebe1d9c3b587fd01260b4c7e78fd1098213ba4a5c645063e0334291935b1b2e252c1a193e72a8e007c05582ee929719142918d97063e4d6c33d80cd0d5a02bc6cc86d508b64f9caa3801f00520584c6389479c4a24d474c8d5b1d123a746ee80e322e124d649a894713a204b44e64947825204ac5204935929624d409889469b33148c9ad86c5051e0a5c9f3801f327211a26cbc5a12f79364e2d684ae9b0b3614759848b1bb5361624684871bb1358e33d8d629aef0e5415c4d638c8a0c7c33b824b051926266ce8d851b3235dc6cb8d631b26366c30983d103022622c9cc02d04965f8421c5937998e025c631593587da4efac99c4bf0bba13c2c98c059087164be0719434b25b013c0b058c180a61bf437f98c0b0eb121cc3a992b8fea64a63f7846eb24f015c0b058c187ea6302c3ac48730e964961858774a79f03bc9e759239a46025c6375921812e3092c8fd19b09dd616e0df9570affb1a84c2d4a13802a10f24efc3ad04160e9a49fc93f142604b44ef566daffa25aaae7d5cf2cda279252aca9314aa095c59e591d8dea19acaaa591b84a646c2c8cc3b515e9645e08f81c29a8706246a158b98cf65f5cc5c5915844a56aa1bed73706f9644e28d9680af5f1a0c13997aeb223115c3105865880e6192c87c72d0969184630886e2b21b16b40f6590b8b4e4daac84c56d269d641e21592e29d030b4c1688e80b20b094c17758ffa57219d26ddcf7b02fe3bea6c3c6311b75352ec7f8d479b0e351c1678d4a9b0f0b441698d86aaf31bc4abc59039b92184c6ea590183a208aac7fcd491b0a0b546c953938d0e4e4ac7ec13d02de067ac7dc2e106260eb410580deb1f300bc0e09074b1ef17fc01582c306c64cd495283ad09ba070424158f5858646c4c79c2f531e303e405558ef84d60bc2c76c7310e5217d2c75c6b5196d63a61908672b1bb637456358e792b225bc0988936b1c31ca439786d4b1bf195c4e05761aec22b6432c8ada91031bfc38088a3106e04b444058dd881a2aeac6ac0ef01da33b2c69d1dd0c95))) (q (ReplayFast.packedGroup 6 0x507c2b147cd8bba37843bd84c30f9a378a6c2d13509ca37646c284bd09d91f36272806b06461f347518e888f9b378403587cd1ba601fc95e47cd8d6a177489a83d121aa1f343d494fd1d213a2627283231a82040c0c592bd1d1201daa11c4e1050a0c548ff541f8aee16f2942c315231947be075818b00e1453e18382b49aef44ac8b54285850a376c89a8d770982377c8a795751a81453e6ee82851bb635dc2608ddf0426374c1088dc31b8e08349ea91350bba0604a1191ee9aef0a146ed91353026372c0f98d771b8e4a148a78dd3041e082c1098dc327aa377c2ed941f1bba44e40b3830b0f2a201c4088573223a50428a7c2851bb644d46bb914ea8470f448fe514fb026372c1428ddb226a4a140f98309229d507e0c08ddca50b0a146ed91353026372c04280bf1b8a08241058dc30f72374a89ac0f31b8d35de6bb8dd7050a376cc098dcb226a35046e384591bc237546ee862f0bba378c8dc8d771bae0a146ed98131b9601840f99285283e032440d88050fe613b424285630aee17442de8ddea83f604cc9e8dcaa50b0a146ed8dd91b0a0fbc8e5d92b09d944d68e59813226a372a8e5d66d283e000cc9c51b9810e02246e6866d1bb135de1428ddb097e35dc6e182091b8a02140f998131b9601846e380f3041e374c184916522c208446ef80db01b2473c3568443284618ac3558de29aef0a146ed8dc701e612fcc098dcb00c207cc6bb8dd30416371404292852396604c6e582fd1b9e0a146ed8dc7097e03cc9fb91b8a50b604c9ee8dca9aef0a146ed8dc7097e03ccc098dcb06124f743dc4285850a373c6bb91b9a3723502142cde11aee35046e398131b9607cc17e80f108b611746eb8dd50c620fb48949285050935de6f08d77324b03ac6e34d779aee604c6e581f3327e375c3189129226b0c246e99941324a44d48df5941841e4fd2a0fd8131b9655d4a0f8ddeb27f64fc6ec80893026372caba8ddf1aee59b4a0fd1bf0eba1d848a6941f324a374ac9fd8131b9635dc0f984571baa00e48e48de3327264f6181993b8cda3732c9cd66d3026372c03081f3229202146e282090f7547261858e929aef47246f180b91aee1d74c50d66d237d55d6c098dcb03e608441098dc32aea374a8e4c0b9018e604c6e581f3099e377c10887ba850b031cc098dcb0c620a126bbd14d22fe02e4c098dcb03e647246e98d771bbe08446e19575aaea371a6bbc0b9018e604c6e581f3098e37643dd82091b8a19b46e6823b1aed604ec50966d3025640e0788dc6b027374414c990330263782c81d903229a64960f9820f0416370c9ea8166b2071d74c8198a0a1cb0c048725903a4c261728e4c20f0416371c8e48dc2b1df1e543f58442b027604c6e358c7900a1f9ab36d66d1bb962868bc8d40b0bb52ac6e75813a956604a8e4d1c91b89604ec098de31b9e3be66a08dd307a20bfc0758e7f1b9200dc77c82cf1b9a429c84c8dd70c5619b498d8dd8b02735040758dd32956373c35890d50f9639fc3b091bb1b9152ae14a8dd0a1cb1ac4198469b80d6037c9f0831d062637346e58dcf010e08ec87280ed0d3652aabe4c30b0976137c26984d90d3e377c6ed8dd901de1dd42dc84f0a3eb18b48fa8442af7b03bc8e257bb818e02dc17c83f12f7618acaa38dc9006e604abddc0b7263600dcb10525787de11ba802cdd507da40128bec29722fa373a8bcc2991ba14396318862f1bae495c6f147b98406017c3dc91650f1e1edc00982828f73003400787b89de31acc07a82f9063a0c646e58dcd1de237248b590e522f1572635995c8a29719146eb8de101c2034406680cf2296350407f91ff1bb6371c6e786b505f60b3c19687d10ffa64cc6ee514b81c200dc039875d22fe452c9e08dcea29704046ed914b097e130c6eb86451bc5452e0808ddb006e18ac8a593f11bad452e6e380e100ba021c3228de3060e452c40d8dc303f63b7abccc3d924e55e460bb817f02ea370a925c2fb059e3be492591a0aeb303b43ae91bf2cdb062c6e351cf8982473ab33c0e11bb603fcb32cdc71a8237740c591beac4337441488dc8aa6718bc6f055079dca3722a7dc7f70fe64544be451ff80ca47faa57c087060a4592899d133050947ae17e83031b9e47ac6e653c787f24f1aa1ac44527bb18c46f053bd806e4bf2984c4c31bc54bfe0098280a5fb03bc03951fd9b9e46e61508dd08ef703d43bd51a38c620a0a8bece811bc145e6167832ca2d3133422150058c5a640c9df96650cb9400604395069ffb37349dd8dc49f730464a064ef19f723bc27fcc635099a45843db84451fa3005ca534fb981ea3cfe18595828d3702d4317916b0f7a1f5432fc3b10d6218bc17e92a70d36130c2678ddb1bbe084c32f80070476373418c98371a8201cc3b287cf22fa0f2a32fc6b10c5e0bf414187bd1026443c32f4e938c5e3a4cc924ef19a823b9614f8dd09dc3370c76fc5551bbd3a8e6e3810303f24af46e94e938006003c8d14775811212f43ba4e918aaa370a3ddcdc327ea1eea741ce691ba13a067408e8327793a261e88dd29d0718b418084bf1d0611143f4880f25f93a0e359830101ea18b425f80630022110c3f49161101a203c3fb91650cbe1a7c27883b90b72443a740c62d097e1f2c8b084429ce339c473fc2911ba139c66f0862d2f763722734cdc703e607d40fd81f91b8a) (q (ReplayFast.packedGroup 6 0x370c082816c88e304746e1805f068a0414238831506220c4c1878de31b96374c6e68203010e47548b291351bb63784317916b2256116c3c98d4127ea4bd2238c11d1b860d140828023050a037c8ff80e11a82371c0bf81f702ce44e486e800327b50ebea558dca843f5ffc6f1411d868a04146228119023604746e28085043e11c41d78de3062a0c8418d831f1b9e374c6e68dcb32060e5403085c31bae15546ef97c91bb2528426391408b87087c1d78de3063e372c18d8dcd04760d142e193dd0505170e10f83af1bc60c7c6e581191b8a0c846e9831b1b9a0e5411d834523010ebe10f85c31b9e0c3c1888dcd1b96191c3da83af0c5645aa1d7c6470f6a087c2e18dcf0622372c1878dcd0476399c10f85c31b9e0c446e581191b8a0c4c6e9830f1b9a0e5408d83af21de377c6f087370c5e2dd2323c1191b8a087c2e18dcf0626374c1878dcd072a0c446e5823b068a458a2e1c5c31a82017408c8dc5320611c404283450c8e459431fc7613141170e08c8dc5043e170c6e5831d1ba60c5c6e683951ba6371c1e899030f820a4c6e445c3b20611c408c8dc5010a170c6ef84cf0c7e3504a99990329c2541a31fc4710c7747246f045c38c8e640c238806102323714042834522ca15547fc8dd688e304642388dc4843f371c31d8de30c8e04646e281f50c7e372c31d8de32a6618fc6e5834500460a1410f80df01c21fc46eb85c31bb2047408d8c452002373433788248fe318ec6f18023050a087c06f80e10c7e372c08c8dc5010a0d1431a84cd1b8e07d49918a088b8718ec6f184c900460a1410f80df01c2170c6e9863f1b96018408c8dc5010a046c1a281050fe2375c87783cd1bbe0e4c100914129411fc631d8de30c7e372c31a87f08c770a142e18dd30232047408d8c450c76647437c463b843e18ec35586ad050a046408d85c31ba620b46ec802301be03846e28345020a0f341e58393079e0cf46e783310f921e64a5085571bbd18ee62282850232046c08e85c31ba620b46ec862b0c761fc46eb482d8cda55523f8c023050a087c06f80e10c7e372c08c8dc5068a1314894847183ea371a10fc21f08e11dfe8b09834843f18fc08c811d226a20146ed84d509a2166410f44f9b24a350210fcdc5226a376c2688dd909aa377c2bc84d31bc607a43268dc71b9644d46ed84d31bae18d450e821f09f22fb2238c4bb068a3a0c25d863f1b96018408c8dc5010a0d143be91650efe44ac8b087f1105a378c23884d91bae18d47e884bb088911c608c8dc5010a0d1425d863f1b9601843bf87f1105a37646f184bb010a0d14030877f0fe245943b0916108e215e46ef84df284a375ab33c3f1088911c625d847107e20fbc6eb8dd508b25992416c4bb09c2138c26e8dd71bbe37642bc882ca3031ed48b1d16d0571170e2e19163100a04646e2863f1b96046c08e966700c231142ab86f90cd646028b1c5c3100a04646e28085068a07fc31f8dcb00c2046c08e96670efe1fc48b1879d020a31146ef98131bb215e4a5083951b9a19ac37c847107e215646eb58139b8a01843369181a3023732b33cc452cce377c26584c71bae3764be4c6691049599e62285551bae599c2628dd8accf19a42ab86f8a2c7170c40281191b8a07fc31f8dcb00c202141a28023050a1d8c06484bb01be458c6ef9667097e15546eb56678b861d8c08c8dc503fe02141a2863f1b96018440280c900460a1425d966701bd50ae355862b22d664ea8b1c4c12ccd2016011828501c244d406f84d71bb5170e08c8dc50c7e372c01182851bc62014070913501be376c26984d509a2375c6ef8dd90af2509cc6385c2900b378c08c8dc503fe18fc6e58061010a0d1432380c922ca20148b091631bae18d4504ca090889458e08c8dc503fe008c14285551bbe377439b85c3282215dc2bc8ddb1bb2140c2b146478236046426784cd1bbe43bc6eb463f823a046c0148c45051a458c6eb863f0c8e1be28b1cc45023a046c014828d286a378c31581191b8a0d14be49163099a44d46ed84d109aa37646ef83f10af250aa8b1d17922c63502be4cc45023a046c014828d286a378c011828501be5f246a0917d01fe376abe4c023050a037c070811d023600a414681191b8a0d148b1cc45286a378c266862b010a3a0c8b143458052311417c83452f92378c14698131b86046c08e9434b0270be401182852f92378c0148345051a1a9c06f80c3020a604c03f8d4102ce64ae0bf8dc6b0270be40148345051a18acc098dd7018e63bac09c3452ffe5f246f157ff80524f9abe4c34506026172a8ac28d286b18f4bff43459b960c0c6e683091ba60d141d1802b00460074b5d830b1bc600a4622866b286a377c29395cd0aae048aa1acdcb060637341858de30cda37641848dd3068a0e8c6e283930046371c8f58ddb018e030c08285db0af25284a8a87a0868b372c17e8dcf050a0be4a1a83091ba6008c06f83031b9a00a487a8345078550d66e583091ba60be414283cd0616378c26e8dd909c2375c1f884e31bbe0c0c6e683091ba6031c082839307463714a50879b22c250d28f5c30b1bc60a1426b91eaacdb030c734557583f6473a3eac62f06160a0c3de87fd0faa5f22a7ec4c3099a376c4148dd69d47130c18691649d2320443f58dd51d2260e46eb4e918bba44d43e68ddf098207ec744c4ed090a) (ReplayFast.packedGroup 6 0x137c26c8ddb1bbe376435787750faa0804103823b1b8a374c6e683a3281608dc6e44a0980c213e23e6c0611a820a140b683151bb6037c89a84e109ba375c6ec915b0fd61d9c2e1c0612cc90656180916480c347f477287cd1bc601940308ddb01fe0a140ca84d301be37242e18de10d620be4c818dc70c5e08dc14190e70f6e0b3c3e58dcd21aa0c646e947cd80ca01846ed80ff050a065426980df32060c8c6e3831b0642374c1e88ee5310d06560308ddb01fe371c03282851bae06543e68de309ae037c18f831b0642372c6e68dd322d61edc3e5926d2a0d1f366eb80611bb637843588ee508ba40120cac0ff1bc2019414286310c5a372c6f1831f231901862e18de10d6a371c0308dc314121f346eb81950fa21ff489b8ede832b371c00390d51ba637440ca91848f9b0bf425f86310ef61fdc8b087b72555018617e99031bc2371c0fb80611bae12fc5ae4061941237746c28dc703ee0bf40308de10d6a640c03291cf1bbe01fc6ce84c31bc64af43e68dd331161fea6cec2fd00c242ea6c2cdc703ee0bf403099031bc203046ee818129f61dea6bbd19307c128266e385dd1bb9201625f925c8f27373c35a9903051a08fc1238dc922e23732238d4ab09be01a402e82851b9e15546e193f508e21d84402879301bd201689a831d062e0c7c6e98dcd1bc6080c0438ea28f27201400382851b9e37443c988258eba45fc4128dd3052237243b287cf213237349368dc6904b033c1488dc901c20a141469099046a492c6e64805ac4200dc3e1c0e100e51f06124828c8f77450c3f094a7002e4efa31fd9030c7d1e4e0bb817527e9197e3bd8de08c77370c10187ba868b1a0417b42db88ae37546a0805d00d60a146e591eb05b637641a28de302da373c989875d0c76374c6e3990300ba07e427b8edf0f7518ee142806b02da373cc8184d30642037c6e3850f09ee377c22792a889ef07eca10434585b637640358dcb23d6350422b8dd50072134c14284c9068a037c41480e1055601cc31d8dc70ec207e40fd81f703ea374c6ef8dc30f8637121a2cde11b9618bc26483ef1a8200e414280cf0d36374c1a28dcd061e373c15599030c76080c7348dc2868b0a1411d916b0f6a450c8b687ef0eba0ae4ac8807507260e542bb93f5224a371216dc06b1b9647ac6a084571baa00e46ee8de1068a378c31784f705b6373c1878dcd22d6450c3ae91ef1b8d0b6e6f08dcb0c5e3504191990326261ac4153875d0eca094c8a187cf22d60b6c19644f788ae375401c8de109a601ac14280df105203846e780731b8e1ac43ae876510321f3c32f90d51ba50d1603584571baa3504269828502da373c989875d22860d1406f850f28550d166a084571baa0a14035816d1b9e4c4c3ae91430636449c6e6421f8bb20f44118416d82024a1208ecdc71a8205fc0b6811d1b9e374410f97991ba5087e05c80c500d206b6a788dca82db0a140b6831524110476034811c82db371c6a08dcf104e372c3e08dc71a82209c6e5816d188a087c0d695511bb213146eb86451b3a0a320d6c28502da4f546e292690359087e0b284bb050a13dc99492a90c8a190c6eb84c51bb260142b041ad818a55bc2bb81ad02d105b618f811d904e372a003c02b000e375c4128dc5023a12ec26584c5097e377c6ec8ddb0b1a120c27f9550823b05b410f8ddf100a28246e580071bae04746e183451b8e07dc416416d9412372c0038dd7023a370c1a28d8502da399c6f186350f72374c18983191b9e3734778916b1bb61ef43f594271c5a37648598dd482db28246e580071bae04746e18105016a640c6e78315061e05b46f18dcd0f2618d46bb4e67823a370c1a2810506420c6c6e98dcd040647da6c2c21f1bbe20946e2811d1b860d14082858d1bb202246c28e671bc60c846e982030f1d399e4128dc5043e377c2c68dd90aee28246e580071bae18d4a164d85843e377c08e8dc3020a02d40b6878d0fde3612504ca09062e373404383450622373cc81811d1b86017c18e8dd3040645948a881051b8e44e40b49785053235026c2c8251b8a001c6eb85770b1a563c6ec4a09904a3714090811f0052311450495151bc528265048d851a82001c7388dd69b0b001c8be8dd69413087c6ef8805023a370c01182851bb613546e380df03ee03fc6a0817f000e375c1a28778900b008c14280e1226a037c26a8dda843f20146e5811d1b8608140038dd7068a52ac6e78dd132060a641488d411b9200dc0398767043e47143f5862b29d120166e38a091b9e001c6eb88051bc618d408e8dc3068a374473380eb1b09399e1029128900b46e46e38a091b9e0c54402811d1b8608141a28105227205fcbc28d858542350250ec63522512826c81811d1b8608140038dd7068a20b69ee9128904b04740d29809000e614a3f8c31105191f066a0817f1df1170e8bc8dca843f0d1484c8dcd010e4712003c11d1b860d1408280070976137c26c84d31bbe37646ed8205011244d43c74007823a170c86e87630fe235040038dcb043e373c9fa8471b20646fa10fc28508e20c44a7e821e800f1fc46a085c321ba1d8c3c9912b068a1f040038dcf017211c23f8c5c30f2a1ff422d84591b8e376c6ea8ddd0bba36147488dcf08e2508c9844007868a001c03947c1a622001e00382808b8704746e185c30c8f07dc6e345c3823a))))) (q (q (q (ReplayFast.packedGroup 6 0x3e00382fb1b9a0c046f182fd214e372a003c00700c206b410f81031b8e04746eb82db2c42005c6e180611a8205fc0d68dcf043e0384067828523761d743b2917f0f9e092c6e6926d001e374a125c7650f9e06b46e78007023a375c10f80e1214e378c6f086b121ca43541e78282835b001c06280171b86087c07080cf00c23504142810129fa376c6e38de3098206b40bf8ddf1b963744bcc94f11ba506b608e8dd700c2350426084c31bbe378c3228470823b005c6e18061097e13342658ddb1bc604746ef4007802e370c0308d413256001a018c35b06fd003e11c924a800f003c0d68dcb0062087c0038285010e02240428dcd1bb2371412383a3281a4ee40e58587049506b600b80611a824fd400b8dc3043e03840308d4100ba06b41e784410eba1d8c3d48dc703ee326440d843f810a07720d6c00f002e370c0d68647087d110610f80e100c246fc6a0443f887e373c00b8dc300c2542c6a0443f801e37441ec8031035b021c0428ffc8063005c6e1821f1b8e07dc07080611a820174a84400f802e370c10f80e100c235046e982031b8e05fc0d6985d043e03840308d4100ba005c6e18dd30406003c8b287b722a200c46e5828100265272018c0171b86374c10180611a82017410f80e1001e206c3ae84411baa10fc01880371b9208fc10f80cf019601846a08007051a18ac01797cb07e637648ae8dd6887f005c6e18dd3040601846a0805d043e0384007881b0eba10fa220c0611a8200e421f400f8006003c2208dc9087e1d748a182811cfe372a220cdc700c2350400680171b86087c070817f248d10fe0308d410f86087a00bc0611a82001c1428dc72f22005a1d7c5db0b81005e00b83af050a001c0ba843f1012087c00b8dc70202376c07080cf00c235042208dd70aaa37740d18ddf03f650441c5829b079601dc6e48dd3076e4b7a220c43f0fc2087c00b81011bb612fc9ee8442887f1d7422a401780c235046e7863f0f4e005c6eb85551bbe37746e780611a82087c0708dc7031607ec2ec8231079e0f44141d75d1ba5005e6e7843f1b960bf422a875d0fc2450c9ee8283002e110222ac0611a82087c0708007050a05d40bb91be887f001c14281751b9e087c06780611a820a14622843f1bae15442ac85551bba445c6ef828d27ce18ac6f18de1099e0c04bac86b110321a7c39b8dd324ee068a21fc177043e03840308d4124d605dc6e7821f01c201846a087e11ba20a44c1a8dc91bb246ec412862b088613346f1914b3275087e27c9903087e375c10f84550c76137c3c98dde8c7720a46e98455043e10fc6eb806b00c23504142863b1b8608146ef92bd0d36378a31dc63b1bb6087c21f8dd709f201846a085551bba377c2eb863f0fee197a414c455087e20a46eb445596ba373410f843f1bae01ac27c84551b960bf40308d41320601741428a0922ca02246ec84d901be0c6c6f1844f08aa372ca9988b496bb087c27c84551b960bf40308d41320601740439165141301846a0863f09f120b601c92fc8c77087c21f8dd700d613e422a8dcb05fa01846a0990300ba0a14269863b01be0c6c6e68087105a45943b0931308ae3752416c63b087e375c03584d3050a037c1908dd31053080c1038ee08c77378c10f843f1bae13e422a8dcb05fa01846a099031052374c6f0863b1d2615541038dde905310fc6eb84d3043e01846a082850d371a6c6f0421f887e375c03584f908aa372c17e80611a82640c14284bb043e18ec9fa8dd327c237344148ddb105a378c22b8dd5007201c43ae8de1228618bc8b548299052377c27c84551b960bf4c8180611a82087c31d8dd3087e375c03584c3257a378a416c8291bbe13e422a8dcb05fa640c0308d41043e18ec6e9843f1bae01ac95e482989f211546e582fd320601846a0821f0c76374c21f8dd700d60a1426084cf098e376c6f18dd90642454a10fc007050a05d4062843f1bae01846a084f9320605dc2aa8ddd1bbe13042678ddb1bc648e431f8dd30f4e087c6e3443f887e0314414443f80c2350427c990308aa372c17e843e90532824033882d098a20a46ec482d89f211546e582fd320620b2414c8291bb60a148a984f908aa372c17e80611a82640cac18de31bc20c6c3188dcd22d61ef48a187eb0eba11040049310943b53cca8f4a0989f211546e582fd320628246f184cd1439282627c84551b960bf40308d4132063784318915d1bb219b46e6916b22861d749fa91be905313e422a8dcb05fa01846a09903097e10fe9ee843e8b0b16140e247d5806e01cc3ae917f2781115622a83171b9a0c7c6f184f9320637843588e7f22e2372222ac069050a11546ed91531bb220a43ea8dd6905311546ed8069050a482a3eac4551bb601a414287d5240e377a3eac4551bb601a46f084c509f2640c0308d41050a037c26b8de30c5a0c048ae87938faa374222ac06909f20c8c1428de101be1e4c6f0882908aa375a414c4f91d021a9c6f147d5acda08146e144f99b9e13e46f047cd8bae4b5497e44f9875e13e4142862f0c62378c6eb8775862a481227cc0611a8213e4034806b324a372c6eb8dd10536372411b803700e61d743f091430506031c22144f989f20eba2e1c7e1088513e63e68de300c20a143ba91e71b9a13e48b591430eba170a3bac30b00c2350414280dd0976282421f8dd71052) (ReplayFast.packedGroup 6 0x1c24b4b55fb86ae57eab32d7871745596e09693faac8f022cc825621880e44c2ae7c4dd0905354635883d29a9b06046a84a19ab9e353450c812915912f3e5e78718ac271aa4987539ba7365b92aa2d5450f4d580603584669513158cbe2856093cf2a244f3813115e156564fd8131165d5646a2789e6ab1f097c136802ea98703c419594c3046155168a89144a89f513c4f44fd7847208dc7eb49a78a364e824b2c96531b604ac0948ac692cb269c4a1813112c955061da8a88aa670ed439e86db0731513e1da89faa0830d5ca274f799cfa606476c4f759ef23dd43588faa9ef31ad43578f78a03340e480c86b3208154568718afaaa17086cad54ba58ad62e92a84cc0b0ad22f92506cbb7141a58cc5d65507854653f684c82eea9f70c241828fd4a997034ca6549b3936626341108940a9e34264146831f305153ae3788560a9d3073cad554e584de5b3aa70cbdd2c8e28ba6f3cde71699531606994c4a95717142f754a7876a463a770cee10b2d528609e814d005d4c260fa93089ddf07d4777549d80723a0aa2cc309050150f60799932a86b1bfcc894c9983ee3262a16c0872a8906a60ff81a89ae713146b9542b8e9647c2902c74b2409509e28685ec9bc31d246f050c9871e4322303c7110c0d092e080824aa1d306448744ad5b1962b52a12c34730f93c9e0198f26a8471c44b9a539789a24e5aa10c17d307950460e79832a59719f49654f6d8cf63db29fbc0833111408e28d9022a24b0824892529d81f64a72197c0f1065d4fd60329810a48b041c92253dd89b65f629edc5232ff14f56887978ea75b19ecbd653a387f659e2994c5ab2c254c8e076931a80ef062c03b524f803a493a6bfc17d1afd11de2cf8476a63f19ecbf351bd8b4a46f298bc5ad2e0d2256338867709c222526cccd990555442602a9108a6130394c8052ff82b2057402b9394a5fb0bf48d152df8b4a17d439584ae8f6f45443db92ff25e94b76168989ca5ab0154017815927d209fc211915ea563019c10490a2a557082c9f04585841a044c0f1858487bb0f7439a519d83024672948c5df0af613942358d92a50b1a1c97452778e920d349c5527189be43f2934c14d085a151a92ec74b0b4e4eb49ae524b8836150a923c1252e2d48febf882f6a417113c388851b0ab5481e2b58716a40b169c2f751fd871e1c9a6e3c2631b8d47de18f82aaa3e3168c2f74d9d8dfe36728f5d15721320e9a6ddcdbb1b413c1e7c58f0702fe36ba8eac08300ba038ca7551cfaff211fc06f91c98ba2365a8dcc08d05b9464e08d8364a31b17fc8c2c42729b5460e23d931f0a56056c02b804f28ed460633b867122fb0c6c35551798e9650e23e1c6910f853b762d485429bd3021c8c1494b9dba252c6f451718ac20444bb25163859209428aecf631dce05fc6c5515b9faa0e547ee5157863a0a328a5c3c51ef545062fc945ea27313a435e5135828e068a898c67d0c5144a629786e2a1df443c9a785d907a9439e01f841125220242872d6a90c2d1d460318750867b0cf4c2650bba4664a82802c643286a445c1b24fd1a00a4af419082131fa207b493983cd037255bc3a598b6a00b3f440f68213064240148c481b90799401603580671fa2596ca79951f200942a638892a2a00b37549545001897e4fda7fec1f704553f462d085a72add1afe36186bf0e693be60c390769de3061c93c4eef830a6002344c4270d113b9603597b49dc3070c0e4820d0b21132626492569dbb022c4a58edd05aa3bba4d1c01f0052056a4b0c37727d124fe49f89a3025604c44b049a3934604a45614edf8ade1ffc40187e10f4e10f406280b90455312e26585d9087a312c2b74e938ac609f42304e91903a0e42741d83122f647ba740c18720ee44c493c4e7f82121e0a738d2fd097e5352734c1ed009e07aa0f7c05500a207ba733d317306938b608b96009bc7172c2f684d30ab90df61c385a3029e151437b851f0a420df26f0c6872a41377e08981c49bbb013c0554ddb8e5a1ccca2c4dd9a13a28ea6ebc52b0a5209a26eac7472731374e38097a90df1374633b82f509ba1e7a6e7c5c91b2d373633f94e49b9700b4165831b2a991d46c9a84cd0ea137263a0943c9b8f475c3124dc58d020b0c17a4dc389d21ada6cfc6850e8e42a26cec7472745362633d8f6d1e8a158ca564d85b01a5a2c8eb946d2d8d35063a48687068e1b52622c6a5256110ce2199540979f1c1459d4b5d8a4a114c2b046078c0e5cfa50ac68d05ed2826015802102b1266e4cd812b025a27824cdca1502522b124c9d595179d0f8e39583e2905313fc8614825841a072a40cc993132a159c4cd47c38caa1ada3c9cd9f1b111a7e1c3980e8d37043c938465f827e07aa323c681058619da1edc3db079518fe0ab967d006118ee23d92cc8b8309dc0ab837e89f31cb439584af23e212da238c68d2f29115606997c28883044cc20419581e2065216dc1d522ad0a1639681f08507082c0f4424b862a1b141a9421f81e64b720d6c6ab09ba19da08ec49d015d018605197ec802f11d433f930e801f127c3d94007802e372ca5580171b9601846a080071b9e0c0417d800f1bc637346eb90992f76190ca568dd8802f374400383031b9a0c246e9821f05fa373c00b8dc300c235046e3817f01c20f6408e8dc9006e4eec91f8dc4823b001c17e829b1b9d)) (q (ReplayFast.packedGroup 6 0x32c056882f0b5605540f8482f914620dc069882f070623a2417c8bb10f6228c4179821299520be43d88a308aa034c19f8835105e21cc00d802302b2032c054884110a6511c0038851115202341ef91bd107d21ee00d80231146056443d8fbd299521ee00d802311460564033806510a623fc44d48738036008c451815908aa034c19f887b1062226c2b5953710e5249618595829137019c0328d6c8c3f09fc1544385870a4d7222ac45501a601a4032838b0555115622a88ba8bcf168c340948a88ab226ca68845500d601942328069054e009c00d84ff124a10e437e861f1252179c78a4929a916034a492d60101a61d2c035806508ca101c03482a704a6008c00d80250dfe10ac2d1987112524a3450e80d300d601a4902947f1fa2193449294b11242285250ec1592a6d24c633f85a522f124ae3a4938a9253034ca4584549137034c034806507060aaa449c74b07d1224634086728467224c44d94c9112108b60bf8179184902d611980b5045923fe6988d4d11fd249e37b956691fb05547fb48df8b3a4dfa45bcd4b1c4a060c4a548b3897e10f241dc5770905035e2bb81aa81ab02240428ec881a7034c41d806900d6193406b80d5215122be1399576907720ec45948479e1e36cc0bf8f9281a720ec75080d3108e50144944847ac0222a441d806b00ce287445188473212249a069d60101a520ee41d964911fa22bc46f80d50c56035c35588b700d601a47b548b78caa22da46fc0d50c56035c355806b00d2019c032891d11be3e74775818b1ade18c46b0491d914620da46fc18102fe363a41dc8fd11be228c41d80d50196019c032884d123a24ac4988225115258041a995011ac924ae032806b1d42119c272862b114601a449582a704d60e42495c323068624aca8f86bc926324742fc8065107601a4a66891d00ca01ac2328407278523fe03380651a62357c0be8d5291fb237c41d80d7019601ac033806508ca119c21384e511fa144c47f8f6929e6569c49896a110f53e76035806900ce3bb478986311e393da647e806500d6119c23284270196035c9e2851291ff4f1449548fd80d60194232842b11be3a84b0080d3114622a441d806b00d2213447f82250ad23da2069c7210712034a46fc7072962237ca0188fc92432484a8694c891bf52c438388a300d6019438d846511be5804454856d108a10ac4204f699ed23e743188fae91fb228c035806510922464232842b26e223f26dcc06b00ca11926c7c06900ca36e46c7540580d601a4a9e4925924a501448b575b92562474ac58926aa3f196c32a8926a99b57fc1534a15a962246245fc0a71429228ea8688a3117e01ac03394f300ca547c45994c92eb622da451c8a900ce01940cd94cd024a22ecc1194471145608e0a794cab043168ca7799073046211a750c8e91d4220daa75c1fb04553a8603380650341214678a85b100d6019ca7983670a5a01940d0806b00d2008c00d815f10a23a84745951f3042211aa62c6f729d523a603380650f2523960aa8ff711c31bdc1bd48df80d601942b384670a1622a241dc83b11d1234e21592ca907720ec03580671e2a53cc2d8951f2992237a41dc8e12c922394382960111523c54a62871b0ace15b4469883b029e54dab00c0650a165802c80c5a326d563be37b981131b70b241d656e780ae5b9ac63c2c326c60eac37a8213241a4cd2c4ac6f9074a6252c1ec73331954e961c59114833f053c1c293a500ca019c0cf53a5a74a1bdc1c298c73079632e338867706366252c1ed26930da106cc1e58c786ba4e92c5bc4272d314e7e21590fb0e561cb49cf58af8b56152a878c6ed0dde43c2b59c6fd2d665732c50c6ff2f0614fc884589d8e5e1ca436558898d5e1ad481941a983a206a28cdc74b0bdd423e7d985dd211d381604180891c0916262c484db2f893d0ec7781669c8b3e1c72281d11e850cbe261832e812712f424484ed2336024ac43c68723f161f62d1854ab0c7427c2a44ecd889659a26f5cdeb1d9a039c6f24deb81e203946f5585d8a6a312ac26d4a10a8d611e29a8043082961060e6958cb07b427cc3158338df260462959810abeb485c29295f4b027169c0f558118a5200ba7dac68d10513e7e0fb90769ed73ed47cf86351ed5603e2ff980dac264602c04c64709ba4cd2a85c9c716ee2e84a858c20b00b2ba4b198be6860708ec18182b49e4b1a0430682c10ce51e2e0c1878a9d8f060c7d84ec383063da20ffc1ff03fa07dc1018f2483ff3b0c0fa81ff1da13b0e7638ec2b003426433957ff858648aabfcc1c12fcf14ac0915241810a49028d1c23723455f6e10583a1322d533e07694cf2625560e0719582afb3182c30694a0af875f0c7d485d721215f260328049315d5f0e2ec9090af7706f42e89340af6b04e40f457ad809a10e2bccc5230abd5e5637786ed0b261ccc3395791a0da611c7f54e99800e3a641688e9c95072a1454395b715055e3e30584810cf125064cd89410262258aae4c4c32b915e1684686b1205d307e60f8c210caa3062baccbe90ad2303ab9fc3c52d764e72b9aca83150a195453f571788fe16542cb92bd0de619e223bc41908ed437e86f9144ae0f00d4075818500e15b962d097daad8f021c17d9164a3d335cc8f49834a3a31bdc28f85212e6e4cfa25ac4b523a212bab54c4dd0ee159e61608250acdb) (q (ReplayFast.packedGroup 6 0x63e6b198b3ca8d747cca3558ef8b8a47c2bf4d7e905e16366bb1871ab14317348f8589781f658e2c43d27b26d161b60ae8006b0c7166c77058558d0e277c17882f30dd6552cb1c584d9d9200c2b6ac3870e020d6c86d97d104c209c409d92032a7958b6b1682a6ad331084b4c407b868201ec15654b3adaa52cac25d78302b54026028805503e1388e8048e231ff560ce4c9865917a126364c586591319189621593a10c4a147c290982297a363645e8856d1349608e13a8263005d60861f285ef18be17d2a9bc1172fdd189631286290de654da917c68b245d5f6606780dd0a2515262e485f0886f007421b97d930061bf431086f30dda15227d6c1411fed3d567b88e1d05a23dda72fce5f1eaa07447d658119aca452431057ed8d461dc2301c42b0c05280e501821b044226c2926c20b24995fa6b1c82f28c07600c31086f30c064afabecc6290c4610dc8a457cb927a265c046894ea8d751ac8348468af570d0c8d857a9935e159c4d0579b88363baabadc59b0e695d4e00e80acae7f16840d99478a393148c8e443e38e920f8c3664bbf945e2a040468bbeab8f1cccae354d1a9a207b2b9bc4fb0a1e037ab8bca0d157936e68108db8ad03055cb4056d9804a07c2810d0210a895b06399872d0d9915268848548ad770d0cc4356b38426037ab50c71b02565222b4dc41b005d5a3608981c8ad0b248406f844d21f95a060a1802eac8b166c2fa85ef0b922482b00d67117b157d62e3847f0b21573604081492d99563e0a0802eab072b7cc84895eaabb0ca48cf555b87065f441ad90eb04c209c438086052a7b38b4b4055378e66150a8f3c52523cd54a6089815aaa3f101c27493b6aa1b0e2c90f53198716224a259c38b096505e60bc9318aa031814a1a54ef86b64d0a282c7470a0a16942fa54d19cd24e22993c5ab264d5336a6f85d92b55532e2d09340a97f029cc8646118c2245daa50c74b07cd526ea6085c526065e6290fd21f2409522e2d381eb224a0672a40c6a70d52037a94cc03725311f1635387c509b24c3aa3fc6ff0b564e62a36c407024a152a97fcfff25fd4116199834101bd410e2d581f09c8308cc33c4e3d9c82410c24484871c79410e821848d1c7d3906720905709164112a20c2b32d0950169c485f4a7c30554be853db841e15929e3d7cf03d547de18a91f6a737082c0f5539193460dfa869c34b21a54dfe07c80ae8037006cc77534780366282994c01b30c54bb600d9390a5ab006cc1952c18036604295fc01b30994af600d95f4a557006cbec529180365aca884c01b2211474600d91d0a51b006cac7527b8036528292ec01b2e2d48ce00d973e912b006c44a522f80364e6a8e7c01b239d488600d92aaa43f006c92e520980364b52900c01b24010df600d837c9baf006c6eb4e2d803638b2901c01b2ab9479e00d96d89ba7006c6e9433d80360cf2622c01b1889018600d8060a2a7006c8a951e580364f1a8ebc01b309505b600d816ca2f3006cc7d515f803663e28a4c01b23ad43e600d95cca1a7006c90150bb8036625a854c01b22bd260600d8980a147006cb60433580360cd284fc01b30d9361600d8d84a0eb006cbf64f9d80365fa27b4c01b27b53c5600d97ca9e1f006c9604eeb80365e6a76ec01b2f51144600d85108a07006c2814ec980365cda750c01b2d75371e00d90749b73006c90f4d8f80364ca26b2c01b28d9358600d91e69a97006c9f044b3803612ca6a2c01b23c9323600d90f89917006c93d4c7f80364af262fc01b257d287600d9220942b006c90449298036434a134c01b04d1037e00d80de9243006c851402f803600ba48ec01b213d246609495e6922f0d6c1c393a691ff08cc99a48e98e024e6245dc12921c522a620693472ab5228e2b5871c913735142039290912f1c046cf48818a6a0daa43dc68d014e0bd243bd3470e3121ce092808b03d1214ea40945e90a3199439a45098dea49cc339409b803648c40e0935b08f619ec1d190bb0cea4af4284809b2a512136161968d0c8d212600d81b92882120483a4845886e526c2a44841816251ac0289130907f5f5c07c8352906f0e1c86d483190620e8c918483589c648ba418c67f08f618ec33a8605255120be9ad95810de6167c23d863b25da165230fc01b3022615401744ad84661be222ac36306b60562119c01b246508b62cd85ee81a704ec065c01b2ea501ae2cf925080d30c8c1c583e080cf1a0439a40658036371a02dc41f1db9009e1d181c6804b006c0a897aa80471d1cb22401b81a6006c1c68ea08037034c00d88a30466008c012815f07063a82012cdb904661154013801b00b60a6c01295770871009602d80251b72034c41784550b5a550c256951880b752fc48e402580361c0422a80d3067e009437e827f00d2019402d83d90551016e065845501a60cfc6dc8731105e07c400786fd0e02101c1a688a300ca016c033822d109a212441888452d3620d2033c88118c1016e035806900ce019402d8c8d18f6317c6458c27190e022426280eb006a06140fc9149061231fa119c82f0b564b8c069861f070620bca6592050b62115419f801b0196109405685ab03e214fc1a6842b29de08cc41b883f29625cec43b483f9232248448b483788aa034c19f834d112e5d6a30fc42508561154069833f00d2019400d80250c3e1154069833f0036) (ReplayFast.packedGroup 6 0x1e2acfad7cf03d93de601b8e669cdf3de40c2817f1cdd67ce30295cab3e319ec36a55cbab96479c01759ef8ee24602c0cd8191add67b6a0496dd0ced67ae155915707c167a68b783e8b3ab3b74cea48e191c2151acf3c4790a4167967f381831dcd415634095be9b233644317863120a936467f0862d1fd936368309049091a391a6c3cd871b1a18b46c859e38d0219b423c98f2835b06b433959e186360b2a86cd9df217206b430590d8b3bf08cc33959dd9f5e36f40bf8f1cb3b7015cc254d878c5e361a708c0e301d6384289dc0e5227567667db8e2905a63f52cebc02b0042056a95dd2bb07015e160758230a22b1d2c88a508baf0a424c81886b321156756b40837ab383272c607821d147545d606e9174a18b0de41bd805521892dfe2278711327215841bc837b0a4e2dfaa74d9c10701522629b86dd0c292df6a44871692bb25742b6856b16f9529ea5394e921c51f3601984c10f9944a68948716834f2c0c4f68af116462cbc0d38398b3a7142c9a959d184a6520a7d6cfad0e2d594eb298b26b39f16c42f6453b8dba14eace6c4d50ab9058e97d8162934b14049a9483784e620da4c3d075134a00ba34fc0810d3d260e1d689df1bbd25764c18567130d256e4ad856712b95c861299720b397086c5024999936213a44cc514982a605048a449a5836a4e6c919499ba9c63c5423849419282266c4d259c98de264e2b0ac6f13272112476e55a5ae6e1b528e8c0f302f123f68e888fc944728047c24a05940a08945114a0194025854ad28b8aa5b3038c96c44338dee10ca069c35b01a515262cd8548a957166ca5552dd81c64b721d7c4c1075d4ad607992b4ad6b03ccb5a500181d64002a9bc53f2a6d009e1058026ad3317342f646018c025a62702c0851c095ade1d196b69ba337443395875897a61d29e6c05d2799460e2cf9182b23b0c84c8e51f5899a47d23e6c0ef0f99572618095c8a5b300fc96c57c18de65f028e7c523239d671e01b92f69cff062473f421f83f6087a1d7c1fb075d1ee618487b89c0703c470158f58d0263d295ac4bf25695ad60fd96b48f0706243c153a38e1e4e8a500ca01127a089450f59c593d2087458359c392ea04a44f959c180ae4aeacdfc1b51d9136763438d9cb37b1064b93561d93be5872cddc4532fd566e602b8438b36f1c44227851b2ec966d61c3934ca82f09c4a0b59b3aace4e82cd8cb2f16066464c8a8af0b35f09c402b8380b34f5a047648380b27b00ac229993c88670d74b4084331db95cce2fb86f52e66185ac9dc44f0e221824c9d4521870e3b74cd340cb87061bdc290851f0195559e216841b2d022474ab35889889e1c4428d917126e95e16c449784aef3169cbbc930ab35b1d2c902974b0b9a172c28689211e1e0ce4a5042ef8b564da497190210282106c750928d005e0afc1d681e105dd66ae03682a8b3530e1c9b6593bb2720e0c875837b04e264eab9fc0cd2e7d3b961c3808126a643f4bb38ee5334f427c01480cab34b16c4b2856ed84e65bb41c38378983b305c32b8c1cb347084c3f259a1836e5302b76c6f506ba0d7c6b296eca7670ba49d9599f8b46650ac6fc51b333d26eec6f89bab33f1c44227917132720deaccecb2b0ad625e2069c38701a65f42a0cc2712831666e1c3833f04d65192518d37112c528a65188659145166662039624b32f148c2e29650b32b1d2c8de59938102101c2345959b2b2159c2b6896eb3234c1c9ff598f9682159c595598d97fe195c6024a319462195c515598b824a237acc4c659168d661e19491b8b30b101ca2a59839692195c5a7598195865e9a5ddc38b2d3529f65dd8a2b276e29f2cbfc12530f965f619f931882df1c4422797270c121064214802f02de4af2cbdd9770ace2d02cbcc1a302220682cbbcb2b0cb62c9acbad97517a2196caa359758e361c144fd8b2f2c462a72cb9c41b25c565c617e9878b2df082c906454b885a01542a5524b923a492c0ac802f08364ca2925c545249649eacb6c65715f165ae2278980a6bf55c49af81b1058e037acb4c65715bd57b687e95ed26a5659e3838b469e7b42641784e9f9e7a40dc6d0903d1ef63a7c2bc8eeead57116cb55596588ce11a42258438b2c70d0c34389cd213209acb165961837e65842ca86f71f7565860df8596b20b1404c82595f86c6149c0b981bb02452be657c8b52b2bb05c47dd855cb2b705bcad056c58e363eb636c87072d8a2c6ca2e8b46886f1a0c2d5981f085610dc3798fad229165664b9856b1649655e37a835d06be3594a6d59559326195caa35953981215b44e25951969a653e32b8b52b29b280c1ea594b967e195c59e4ad197c6159c6044ac395a22b0aca4cb3f2ff3159c59457a986c65fe2aa3ca4d2f510f8e040838b069a0ab41559547063e0c741f1416382c60deac57c5ab2206650a821d8af0f66410aca3c15511ca0decca2c42d08363b72ca1c711089e146c8b89368b2831724900593fb25609c41309912a26b02041c39134b27b1494bb2593b9c5a45c2c9cc6f706be5d92c99cb450ace2cbac95c3790702054476e5925804a0dfac89c0251dba0deac86c3e7320f084c107855c867b033c06680d1079a0cf2c82c4190896118a90cc711089e48629c8c35d27214ff6388844f27f95a6e04087110a36113cc7e92692e4e1824b4d590387165192c7dc4e530cd)))) (q (q (ReplayFast.packedGroup 6 0xac0168a150e663d6a0cfc4ab01960d6c069844932ba1c04305941907065f440168e2d0df2556c8f5893121b6094c01588372de2245c0cf81c5075a0ea415783190a060ec486580b1146600ac0e28449219602041e78d992ece5c9c191816d09ca101c0bb81a10aae29d45688a7b1ed637042ec8bb294eb29f45dc8a2914ea391253ec6bd0c3629f25d9cc0317aa45045db4a839766159c5d44931870612acbe880cb01a600b4b78835b2832556c716844923d665745418c070892182c24097eb01020e0c1559767126205b485b85991f725e3a603c35b01a61124cae802d2ab647ac1c197d10892182c24097eb283200b4716802b01020e0c1559767126242dc8cc861e950712ac065835b01a61124cae802b0706436cb788917283207141d683a906322a0c281c41933ce140a541c4ab06b6032cb7880d300561124cae81c507520ec41d682af2ab6432c1c190db04a6245c6098a3395062f0c5198c069827032c25596f1122e5064058835b01a600ac224995d038a0e0c016955b23d6432c0cf883701023eb45dc8a2905565d9cb93893109ca101c72f8a7514f7307432c865b182529d69db8a750cb2196c53d4a75b31a16d453a4c07979258fc51d4a158c16399433b81ad07f60fd4bec84608957032ccda84ab07064db40654931a8320ce450a8ee4895712ac1ba80cb2832148401583830e02479c22489310e5619fc1f494190a42502c772942909a2135ca84493184d6032ca0c85210c1600b404083831ffe301ccf383f5126211827ffc02b005a0ce4a0590d88957032cccd90eb019650642908081070612accfe86f10dee11242ad99a307c912ae87586f10dee032ca0c85210c160204380872b3196679c1fd83f5090211f42554931afb217c616581ac89571bc437b8a890ab642d423040cb87064d341c180cb07025aac1bd44a38902618a065c5f104c2128c06580250706224c19c935d04e244543a58701126212acbb993b319163c3ca1f892108fa0e8ca438fd12a11032e25185f107061d2c065829d07d11f968878b56819717c413984a304c2032c1ba87e5126209c40ad8113075a0b1c80a8921244611a25f8cbf113751f962518383112617c413884a304c2032c0ad8383281664ecab387e51ffd559e3a599a32d7d3ffe015874b07ca60842f6917524ea1ccc2d2827d0ce91f962cd8ffe8197168cab380cb0a8517c625183830e0243ac86d86f70de21bd41ae99b30956612c03c99fd0e0243ac37a84a30dee0d741c190db33661bc4255984b00f264aa255d11511260cfc3a5935d1126169cbb987e50416084c0f6947b095617c2251c38309460decc8996ab84e258529edc6f10dee084c9ed563da72e118a8b9d147063a45ca7d9c44908bd3d6ebc792a90c3d399623c92cc9b8339946e08fb3255a3d6a251c383269a128aab8c56b136d54263058678980f182ca8444a3b2260984603802504e238b4ab884a309025d7a251cc072ae2644c13584a306ea0984012860b027e322c0ba844907060f842ae90e123124f74aa686790ce20e8ca3d5571980e04fcab891c902ea644c130802508925e8425183832f8215742e784812dba4602ab8d91304c2301c012844909460e0c1f091ad22ea55b42ae55098ce219dc18d99eca9e70984138870133e5465e22583f92dad140e27c850333d212c27f9c07f29025aaa60cd197150d301e251991306ea098413883831832556c7f9815b218a044c1d69571202a0c64cf5807f01be11341f494f30aba1cacc684be193862f842b48c06a9235d644e55305aa12271a60dd5472962264a5fdc47f26092f0e60d8bfb184259b46054a33ab6e2f0cb1f8a32a32f28ecce09491179143d62068be49fe7644c13091970e5a628a60cd91304e2098471684a306ea09ac1c183e90e5a465c0ad90c502262dfccc485971ffe460cc89826b04c20e0c1f090f533d601fc63f83b10b6211ac1f4874504e61caccfd82530a2619cc60c8bb91fe66554cb94ff3a1163fcc51b8c1517ca58f45424c19b22609ccc3993d52e663062cc4c15b00560fa4396872b33f667ac3ad9a010ba615741f0845b08b249d487a84b93311680606c94090d566624d01845b3401680e3ad84b908b26806a7981acb313120c33a5973a7aa307a7f9ca291fe65c94cc457a1b226098413897958e020dd4cf951978706050ccb999a697e3196c32c89b917ae465c5f84c8b83624052251d9130946322c09f834b053a112423284670832144c06d84d52f412fde5fb93fb17c1444639681ec9eaf36b47c4817f1e09128e25199131eae3b2408b838304d609cc927826104e2675414e825330de113c88885530f26374c2fb8d5520ca185caa389bca223644c7ab8ec902260ce41a584a3089a037c80a940b089e42e41c1811704d609cc927855f219a5e549f95015878255c227ac655094b196c5a844a3b2263d5c7648113070609ac139924f04c209c4cea8339053a1c0423284670872125c25184f5094a0f74ab8940b257253cc9ef4ff393764444cc64f57b2260a74138802b02b63c7620d844908c91d567f990151e3a3d5c3aa9078b2270e0cd008079322568061c1992b055967fe26b9428b2570e0c19c993b33fd644eb0a837884ef64ac1328277322567fe1bc82a906ba0a32cfec383055967ee8ba83e08ca71c449018652b3f300e473859f7821e) (q (ReplayFast.packedGroup 6 0x427a1c1c67f259a6784338413b8376055c1c0837902960d74040813b055a0aa419d828d0706641484f438386f20d7404082a9055a0cec14686f52fc21bc41c0814b32ca1b14c35413b8376055c1bc86f50de21bdc1c0814b02760e1447080cb2dda02041bc835d0de21bdc1c0814b138610e41f9855b0ac242d4c338382938702041bc835d0de21bdc1c0814b019651541c18521131b11242ad48e18e022384240852091c360f477043858e02679c33f98ca8377055c0a7987b06f609841af99a7083623820abc0cb02ae06ec1c2835b21b65f449d3827102b6675c72f8fbb135a263441b90db2fa209c4130835b09561c042f684ff04fa67cc8f585eb055526361ad93a721b609cc4c649ad8b3658aa4a9cbf317b2571451543858376055c393838504d653a4a3392bb009e3ed403c99d7274e5aec34086f50de264e4227844d2302526c7494385870a06ec0ab895304e6055c0dd8385131b254c13882610a161d1c3808a7533e2367c21c8955853a11a24a9c50b29d22f3495d43858196055c1c2827304e225546ca8c7d16fe25444a98223938e088c4e14953acea254c38c93f91319254e4e489bb078d25464a889532b6e255a4aac157070a09cc1388261019606ec63e8b7f1bda0f146dd875b16fe2554a60859b0b8a058cbdd861e92ab0f146dd89550aba17ac22c84630ac525562d893d5207e212e53d8c1e8bd71574866844d08b6460439587330bd52066a588af8870b032c1c28d9502ae0de495d807907022ecc5bf8a690b624f544be438582ae0e12231c4ff0cfe430a1c2d2bb00f20e045d98792837761bc77d827104e609ac130825302ae032c38081bb070a0d6cbe88e5f0956056ca9481f31f76045c1d483ad07620abc23199f3109625346b1855f0e06213c4e589b52d2e58fc4d6809b1031213ecaa871890970ec480a89c312aa212c4c789cb128626d442787092c7e564c16b95c90e75118e1c2835b02ae3bec13897d12a520ea41d881bb04d619ec1d680cb1cbe3eec0669187095609cc130870133e61e4c14e84630aba116422d86cf33e21a3c336872d096a2e945f0911b2eb12e96caa8d8d1749118e0ad81170f2615742af845b0e061b3c347871b0e762e8c607910114750e160ab838508c6304ecac897a88c740544bd4385870a3bec06583c5037609cc0ab8271204e118c14e8c7d207e416ccaa8be12eb21c245ea86cf0d1e446a5eac45b2e321572231cdbb218a0dd4bc5438583763bec13582611e8a0b2c447940b01b2601c7f982aa83773bec138827304d6055c065838506b65f4472f84ab02b6036406d81bb1f76461c41b83a907623a7c60986ab183a157422d846321d615ac4c9856d17a256dc5ea4463a0ca422c2318b549d3f0e141ad94f31df5288e10e821b1721118e231865b1445118e7c28e431e82074450243859df609cc06584631ffe3a7c1c291151386446632a89c6a22b196c4dd44639df6032c1e2827302ae118c14e8e9f204e40fc82d983321d72f84bac95b72609416ebc699c51f25409e6b399b10ad656446b3910f336204ac5be4e9f9df609c40ab8c7d16fd118e06583c51df609cc1358463182637047ab910f1b7531f6b0a90c488c73bec13580cb078a09c4130844f2f2a0deca5e835f2cd25f3c97881751dba1a9c066819f0152144c63e846307ea3a7a7ffcd951ffd31f663e95909df7055c1bc939129d24aec03c8efb055a0aa419994530519402e32d98d897ef56dc5fb4fff878a402a77dc0790dea032c15682a906220a3422795490496118a1c1cefb0ba6438406e83829df70364066838282af055c13082711df63ece48e99b29df7055c138826101963ecc7ff829d21d60dec0a18efb09565a0448e841b0a864e54399872d0a061b547dd92829df7055c7d982611ffe0a74875837b0286669c28d98df04d6032c1e28293053a1d6c8f6827304a6106c22493950a86117c8b8968d2d82012c37697eb0cda1d5477d8d9512923554726500b94023dea726d00b204e0b447264efb878a416c8878f7b03023bea887cde732da359a82dc3c5207e379c9d58af88eab5e3482d8754a1d71bdc1ba88e10a8a1174ae34fff9ffe0dec78e9680a02b4d3c4be4fb38196055c1388261202a01fc7ff837b028643acb40891d00b6106c9ca8fb30a0543ae28d911901960f140ab90151ffe0dec0a18261334e01fc20d844908be012cce68512a02b055c138826b04c2032c7ff837b02864054b40891d00b6106c9ca8503019a3ece06d85131f654056b40891d0836150c399805b31be112423097d9059628527ffc375328a23827dcc9b50442263a0abc3790702055cb0a4f6b988a677a7adc31106a5397e1ad97d11c8b54a49ce4dc1a49e05d260ec97912ee56dc4be4c1381b220dc6cc4927924e0dea603c6772c260b2a5d9c0cb218a49641ba88370559067e1ad8edd1b96067a568c0d106a6366253ecf450c0a1a84bf14a758056182c0ad837b2fa21bc449883fb327128ce1a78d98926319ec9d68670906f036406683528a0707149ce44abaf9e46b41d44385878a36547cb8991136656dc501898a87070d4cc62419f8dea399476e40cb81960e0c0cf8893070a0ce404081a1041e50644908ee4833f0e0c9a684ab0196034c305802d07065f44a0c80812ab638b40cf8481180e140c1d185970b321ccc95486708a07) (ReplayFast.packedGroup 6 0x31140d883ad0cda1a8c9af993f04e202b40f6872d0a420fccc8345218d4a182c29086c51b32116cbf5452192aa67c21ffc07f1465078e03d804b2fa20d6c06587010e9a078c069835b0e020fdec9f860b21b609c413095ca83c70ea41d381e310a1034e93a83212c1d012e03d993f009601ec0699723004200ac016954d0cf6182c33899df09020fdc9d3826b06860af4766828d05490fde05682cb2faa0364b6097dc81a7012caa6844901a50e0e0678d9881a7012c30580d30ce21cac8608021009600ac30580d30ce21a04a84888f005a0b2c06c8733019601ec06780ad2fba194c2948405080e5f64bea928b078a651c1528ee504a65d941ff87031b36213c80c930481a70fd423e80d308bd03fe07f8512809701ecc9f844900950e0629e85330a6d012e03d804b07020e0c980993f0c16372c7324383883264fa1c0c07b009611e4c9f404bb0de012a09dc0cf01a21aaa025c07b226a04ec025435d88ce67fc156404b80f64c9c025835d070601e4290838104c209cc1fb84388a4301ec02597c12fd664fa1fbc60b12610e0e065807b264e1c042328467335e092c15582ad063e09cc6cc84390c8664e41fc435d819601ec993804b0d1e0d7403c90690706101c22e838104a609cc149922308720fdc1ff8d9b2eca508c29043ff81960f14a1183ff20e241cc83c920f1c950ffe88783fe870301ec1c08379027e1bdc378976487fb0c541a9438387fa117a1aec0cb009601ec380846508ce0d748b3824b2fb20e0c15694090c7a190c33b993f07f21ccc1ba81f08a431c0c42784a38e7652421ffc61b1bcd0ff626b80d286bb47dc56886aa809701ec025993f07ea5c9a0abd5510ac9012e025813bb3924e9a025c7010cd201ecc9f99c9293e1c0c1bd837904e60fd409d871102ae117c36080cb049664fc010938904e60fd4472802d0cda0f14352828d1b3223a402581e30eaa25346cd8e4d32aa2f54a48415789ba1aac06c84811b8246242ae414b9ace1cea09dc3f506b9034e289807f08c901ee03d815701a604ecaa684a300f6055c069835b0e020ffc03d815701a6128c1fe814b02765f94065815700f6245c0a5813b01a6128c1f98701282e0d6cbe8802b09f24b9432085210962138428180d90a021aaa290d18700d6140a251c13b00f6055ccde80d2888f14f459643858e722ce42da8b42829704ec0ab941733cd04ee03d815701a611240ab813b00f6505c0a543838c9a092c155414b8102034c015802d06b6032c0a5850325e63c54232413b82ae01ec06984490276055c040807b01a600b41ad846708ca13ec1fa8f6d23d60aac0a5920086bb1c3cba8413b80f6055c069802d06b604ec8f5891701960d74bec8081055604041a9435d80f6055c06980812ecd052e224995c8277055cb6a807b82764e9c37a95a702764e9c378872502ae505c0a5807b0a42020427f84190892118203dc13b04d601ec1a186872c5d01ee0ab814b010204ec9d3835d0dea1bc437b94170e021a0429084a300f6069c1c183f533de19c4271855a870711842f4855a834f0fec223918080f7032c0ab813b274e09acc3d94170a4201ec04083c50c565194766844b31e2678c71d8da11f8240d481b803d303901ee1aa8de700f6443c2f8407b8dee3b3403d92192901058ec7982f0829704ec0ab869f02ae505c09d814b0d1a14849d384190dea1bdccf38405088e112c8c0414b827609ac340814b068658ba0a5c157282e04ec340852104d661ec9d386f50dee032c3a694390b5e1204338814b2302036c27181630b31052e04086810ce21a9ca3294292ecd04ee0a597af029604ec3808d9f02ae505c09d83850296142caf6414b82ae069ca0b99e702961484130860b0705069e0ab96ed0196069c6f385c3169a2d1cadb8b48834f170c0ab941702760e1406587270fca094c13081a709471484960802b0945069e0d384f5177214bc20686190bf22d3a297d8c917c9069e30d861727561b5c36f95650e2e14bc0d347e582ae02042e1837906ba06ea297c52f081a1f94a318b1a8fcb5a1c58f45f19ace2be43f896750bf244a4a3a45c382ae04eca0b838501026594065850d0b8617c430287010e221f923f8cb2f16060ed457847e5a32e10e4a2a45f186ea66a22e1c08128ca3d6c1544385829e249a09dd86f027506ee15687f10551052e1c0837902961bdc37886f5070904ee0dd815711c204ea0ddc13b0376055c139827104c2094c06585c3213e0204015860b14d2359c04085f114f62d2c5e184f50c36562cab245c382ae04ec1388261213e055c040813b04e20984015860b14d206ec09d826104e609c40ab808101960f148ec89c70be2170c0408177089214943f296531c9636cc7d6906f177e00cc8fa8d468be3182c01584812582270c7708733142a19c418d85f08b8706ec09d826104e609c40ab808101960f148ec89c704a6170c53a8a7b889611941fb87e494eb61cc32d997a8fcb0204cb292bd216a59422e1ce4b1b665c94a478f2708921f943ae906f0996170a4e3c1bb02ae020409d827304e2098412980cb2b22427c525802b0c16271c534c9311e2a28ae1fd84649397196c45449c79bce271c57c910f2755271e225996508ca139420393b70c36186432d86dd150614dc5d449c38056181424092c11dc21ccc60348e184e20984cf383830c16))) (q (ReplayFast.packedGroup 6 0xe1c1ad846302860d7a1bdc03102aa0d6c0258387272247ac153832333ae034c1c480cb0a0666e4069867b0046032c0258389070e0d6c0aa8031272247ac15383230a065c8c231870108d2139427d837b0d8e3eec2d790cd30b619c41d8846b0bd62cb430d8641081a123a320cbb5141644045bd45eb98365e9a281c1250cf6008c23185011a8611a4365952902b6101c396939d0752045c4708fbb0762157c3818503088e52441e997870e79140e60d871a8707263c5118a0682ab034c0a8c6a10445034e45781550196012c1c480d30fca2d445ac8d672b6e2d52069c35b0246034c0a888fd267e106c21682611dd505463f2804b071205545a585eb070504fe1ad804b01960ddc0a8813f004a08cc28143838196012c1c487e5070e0d6c2318b2d070600c414f86408707032c02583890246034c3f28b4b06b61c04092837702a204fc1198503004a23a41c198428fcb0554b3a804b0712245c0aa83c70eab18f431fc65b330518f65a38659330517ce018827104c20d6c0658ec920ea06d4bae939d015a0a0a091c35b019609ac16191b106665872069c0d30246050e065804b070e0d6c23181430062237cbd4841b1d91050e31f859d06b6012c0658377028608cc97188e50a07458c16482872c39048e069804b0712032c0aa838706b6118c1af803104e209847d9874d0e0218f448e829f0a8e151478e87331d92657c09196fd0dda67bc226855d0be6119a1afc35b0286140c7dd89df059214ccb4040d38196012c1c3835b08c605541c480d300620a7c3f2835f10a21d52320c64112f5245e425871886bf00c413882610196012c1c3835b08c6166cbd4835e90a359d438c88512962445432d937117bd214642889531375214632c89b926e22f5a3f2c9170eab25ec3208b4b0bd72d54255c65516a1118ebe796a681a70d6c0aa804b070e032c1bb84ab33ae034c231875500f2056ca94939d01b63eec4d684830bd51d564d191eb0eaa0a9a231c04b06b60e1c06584ff08c654a49ce8fbb0bd9034e0aa804b0712034c425987316b1034e02580cb06b60e1c06982a10eab1d5442883a92a52015c23440d38196012c1c487010e9a0e1c0aa8125122e2d2c596835b134647ac1bb82a700f201fca94939d0752036c7dd83b101a61f94035851311d22ee42068927260a111a493c6551eea280c5ce47e58fca4c144a68be127f2195434897872129245eb3a871b30661c62474cb1f0a77103429d945e88c7015c027846291c311ec879996100ae39123f2cbf7178516167dd858527391a7e2d8873e8cf319e40c581811ad119e66bd81831da1193632d8b5687ff373c06f438387ee1d32128c711089e64e4a80415582aa181402583870e22113cc9c864f05220dfa111c6052da5067e080819e82ab012c380837706e6088c0a881550fca67ca0aac3ff0446012c1b983770c0a1a7c128829902aa116ca8e4155827e05440aa870107065cb2128c13f02a20554380996504a20a243268465087219e41fc464d88960092128c0cb054e1934080844b04a2009234fc22302a2012c1b983770c0a1c0434f953c87ff088c09f815100960e2406587010b5a49443a683f7004a0a24cb5422380960dcc302943500960ffc03c822287ff012c1ff88e084a318141448251058a5c12472c41b2d011a7e302869e91c3514c02b804b04470dcc30283870e02088a428d75d25cd1f9630282892cf11d5608092e72dbe0d4a38bcb99065229fa34fc28922c5193632682a68cf31814144888f0c863c5433c464d84961932329cfb91285190673798191ab918f62d492508c3728041ea8b988c0f5a04c2643ff86e654021c1d1e708710dee19d8d610d8a454c33a4273803e06ea111c9a32a79078e8138d94833f5f5c1a94147a8520ab203dcaef076a2c02025c70100f6012c2d38dd5033e436c139807b27c2012c065814706b609848f597d1275212ac09293a7327e4d0c224855d1bc63eec9ce81e11f7616c439381e300fe0a7406f82c7074e0ec41bd822312a22fc4803437b86f64f54425437ba0ca3e240c08f0483c7078c16383a706260aaa0f1c92108cd067e025872700f664fc065807b033e0dec0aa837904e209cc9d493a7078a051c02585a70e02149430586f90e0611241fb838303c667d42ae85b1207e0e0c39e884a8707359c88787f1240e36521afc5c50c3d078e9d980ad20d20e0a0cfc07b327e008437886f70096169c0f1819f2f260ffa0cfc37504d60d7c0f8819f03d602b406681ca8be301fca4043f7883219fc23c84ff1b25051e03d8701028e0d6c1fb41478e02051c1bc826104e267ca0a3c711009601ec37b81e3028e0ffe03d993f004258520f1d2f30b8a64fc1fd855a828f051ca45404b80960d6c03d993f27525f44255860b03c60ffc33d86710b864f741fd855c8b8706e42d085290902165a1ffc04b2fa20d6c03d93a9095664fc06594ef07fe1484ab68533889215721ffc70100960d6c03d993f274e182c29286f90e06032c1ff93e121b609cc0f194ef0c0e5f449d484ab07520e9c0d882c70a661124427855d17c24c14a4885b1298d14ce224855d21c2174c1a984d521165e34586452181ba583a1ffc5252ba1078ec37804b00f60d6cc9f81e30d4219ec35283ff188a06c41d6866d0a4216b4914452180960d6c9d390db00f6078c35086a507fe) (q (ReplayFast.packedGroup 6 0x271e3a389c68a931d2c2a44b9f8c16399202dc51f00b52e76878939e85df146c1774b8d806240125bfc03130b12d1e0669854962300c493343e98e5a0fa2418c0f32ae920be1f798748a130e7c284409b813620c44174ad181ba603a53fc0d124b929ee2d897c28f6f0c243db47d581da1f5253bc0f922f129d62ce92ff270929a61e38b4c94cf594c38e4a25944a2ae21ffc5a72bea0ffa128c2c331ea225c128801d0042237c51986f52c3e4d8a519c6473012120a2f3c6ff0bcd289656988a915890cd63408334944762b45334a1f8e9251fa50ac719315a5662501c749273125fe4aa8f0f12fd2736286807d0205271e285859b2af9270e0da8d84935b169c06681b10f6607b2049c0e9012526a634798249347146c95f498f8bfe19f433b97ed3051262eb54982893131bcc8a48ff6930f054c0f8497faf9a2576ba9895292ab169ca3c4453ab9600bc37b84530ac9254e2d397792fb910be217841d20e925461648eea80375dcc2d381b90b865b9c6e3801b1b9e48ca19ad1c92b8216845fd91cf066a0af41784943883a3e72498c1312bcd249ecbc9926922f0f1caca95e691fb566438c48e982622df2472c171303523861618dd0915f0bfc1e894c2912f63d40298dc490bf083406f48518e2243e2427c5672ae120662b596a08fcb166c2c946418cf61a84011461bb0524a2c16580dd0ee1181e06696f68be70f4c4c745eb858237422e0c68323f1140e2aa846089f316840db865e896b01449d940798e3a01e438c44a98d0e033c19b83192fd20bcc25486d0896324842fa43798de619c2132c5c106f20994cea44a3ae6e56d223bcc01145a08845cc4447a6fe47cc36840ff88be119426880fe88532f4c2068bb487130b0c4c14387864658a21c2d0f5178d0e0e203937486ff29b45d5808d142d0dee42f8d6a86bf47649bf875b015e02c415380cf131109c65ed8569180109ae33986750c16120a130c02f1c5a04442af4251b1ea013c6e241e3988a19ca09fc4e32301034e34896e281970fb4cfc40798e0e6522025c56d180900c6457803101a65aec03c40318196012c018813f0712359c6f380d314fa206209fc07901a61c0409f81558b4e375209fc1e3027e012c1c48155292a27e20f1c04b070e0e244bd815581a601e4b5d80d3006229f40aa8b4d29622d4a0aac0d3006201e409f8a7d2cea19ec3a383d32c6e1cea09fc04b0712032c58780cb1622034c03c96bb01a6032c0188a7d16124644585407980960e24065803101a60e1c09f804b0712078c5a181e3168a012c1c380d300f22734160934f32b24c9c0aa825083c7012c1c481e301960e1c587910512f5078e03c80d3139a0d0c135834500960e240658031070e09840f182710ada4404cac9327126d09c6069804b070e032c4ae932704a30944cb141e383c64d3c882897c84c30d0c05382610ada159c28086cf0cda489c4ae8d63135256b44bf426183c64d3c88089fa83c74d3c588407980960e24065803101a60e1c03c813f827e052e5a29919160d04fe6b38d950ada048e0a897a680f3012c1c4807901960e1c0a5407980f2012c01880d3070e29f4b3a8123264e213a03cc04b0712032c01880d3070e01e409f8d6702972c3c4bd9105168504fe0a89675027e443c38c413facea0f14bd3946b027e1c6432b994d171a262cc848b9e827f280470997cb0ada29dc50f808d176101e601880d30cf6012c1c4838700f24adc280814b027e11dc5a5918321e62d4420384290bf23b749e1837e827f012c1c4807901a64adc0a580cb070e00c40f1850116a20984a488709027e1cf4347964b2f0d0986065804b07120e1c03c80d316a214040188261078a3e4c4c8813f0d1e18bc36782951fdd09861e29078829701e40258387256e17aa0a1ca2307060894512413f96a21c240a54123af4e01e60698a7d0063048c380807901a619ec9b780cb29de012c1c3835b08c600c409f860b089215747dd93dd231219c209fc079027e17ca018c35b01a6032c01886a52c3a0b2433680d30cf6032c28085ad1b2610a420c813f130d00c6aa685ad027e00c4cdf81ea80f322bc13080d30d4a050c03c41558a36016cb4094ec8287032c1ad961d0592034c025814300620a7c14d93691e3a1cb430399f132be5cda03cc079006209c4069867b00960a6c8fc825302aa0e1c1c4837a84e3012c1c480cb01a619ec03c8031053647e4138825304c20d6c352961d0cd619b4164868f02aa0e1c380850124a61cb427c84b5080e1064066975d1d924e748af81210df21c0c1af884f070a52421afc71b165a0e045a5407981a619ec025838733ae01e444b91f90a160a84cdc846880f3012c1c399d7024a0e24065835b01a60984352961d05921a8c34781550a062cb41af98a9163e2d2c60c840d088e2f84384873b070a0ec4c2d915f188a5cdc900807902050d7e02583890a06032c1bb812501a609841ad86a52c3a19ac3368155213219ec34783870e0214041af96950962101c02b99db2a521c0c1d484470762128a281c04b070e05542f5435f854e1b543ad990e84c322bc0aa804b070e034c1c4867b00460d7c129837704c209c414d96c10d9e14041bd891d0a890dee2f58b2d16962c7c206838125922f821afc04b0196034c1ad83870062050c1bd80792b0a54a422d939d320e0ea20a1c0cb0096) (ReplayFast.packedGroup 6 0x379c8808b6a927b20644988fbd024a111cabb95e732023ef4092836b0c7a0d54a804931aaee111c54a4819903255dc2238931127a2a52498d577088e27ca40cd577088e206449889f3152a257c593863d333251524afc7470cf62c9c098850b004647e4acd969923561a8c8ff9864926327cc1e38bdd12622b7a49ed8f9164d20662239577111624f450888192d121c54593937112e92066560881912bd2846abb844716f924f64ee893d2ce22842506c0692aee111c5844a0990ee51b4af349eba662442c8d849b78ce225062bb8562888f28244a089ab1282111c0188a8d162e27acb1988772bce2c4c20389b69283111c5048941141a00c432d957712ae2d044fb963332ee286452d825115f648548804a19968227dc11082cd04ae0234a358e0c941b01a432d8b0c941328245068657142b054458d4a0d888e28240348031151a62b458b8b0113d6293c11097ab15de56ac5904a09aaee01a422389410cae28240a88b529413054432b8a09269e1c4c59f89f532920884877990907ae0ec488794930646020428d8f1d16fe49a484c90a29413054458549fb8cae00c44f0c151152d25064a088772bce101c4a289b7824a4dd24a2c877081a19361e38b2e888f111c32689451357196c58e464d80622514abb894f12ae193432d8069161a27dca538afb04a2296c12b899786de0da409286df12cf5c24c3e49578cb62a624a7c65b1532196ccbb840d2c4a27da4a2c877080e269c48b8941806223f2223c4470c82653c33d850b00461a3c38299cf0e71111e01889412f56111c1e38a231579111ebd5867b0e8e00c41e398730d42111c4a28a9c92831d1c4a0834330e619eca28494194fa61ca49fc3b12d2d1ade33d80d90632078a1afc91917a10a8e2fc8a0880d355dc1518b4d00d21a0482a8bb3260e113ca6e40698d6e4d3c034957705460d7c49f894107165a6c31e494196922cf42b698e5132e253c49e951f311124fe9a786b700d255dc38989410d7a652c2b68d54924f257c2b68ace8d6f0a8c1e3957716990a8e151865b124e24fc151835f0d6e2eec48cc51b242e66dc08d95008d6f195c32d8b4f0e2a00c40349577128219ec9bc868f0e7216c453a994b0ada53d44d542a3927e0d7c0348957078e0a8c35b8bb70ada2674c81920b30ce1354a1446b785460d7c03486b7067e640cc449943241610b4399859d21c202acadf46b792ae0f1c034893f00621adcc81832326fe24644a2ca5f177e27ea48ccae922722b5a35bc031123215b44a2896685470f1c034893f06be00c435b8abd176e15b44ce82a314451ade4db838b13c21ada151c0810a3649a419f838b0546541c84c80ab05e21cac9d246b78d6e0f1c5a993ab04ae297a35bca0d136e0e2c4ab83c706be00c45748ae50102146cc7e92690d6e0e2c19f82a30d023cf235bc9e5149208cc27494750d6e101c34792e32d461cccc124a0d878e01a4a038c089413095c30b49b7878e01a449f8031123215b4a0389c49233289c56b8919136d278619f82ad054a4c1ca7e4957927e01a41e3934d07162d142b6897c928b255c4a28257011a51ac713493f8e3a196c9a7892796ae55dc33d985132a123a60188ae915ca1af633d985086bf01a4abb835f0716282435e88e92ca6249c9a794e0924f00c4493976091d31af403495772ca624fc35e957728fa28bc4748bdc927f1af40189577127d1af60348a090d7a196ccc7900a8d7b1af41af89d58716278235ec9d50d79278619f94648d7b28241af838b006255dc35e97610cb651945628ab9067e1034c7d89e08d7b00c4504806906be0e2c506947d00622894a3283232bd21af434884e530ce2b0a506cad711532b244548abc94130d7c4a0c38b069a519249fd47d15bd0d7e03480312aee0d7ccba8a1906be00c4abb8bc71532196c54a435f806201a4abb8941141219ec9bc86a117660d7ccaa893f11164d24593493f82ba195c49f934f000e283452f808d1469282650c8941806201a4abb8bc70cf64de435099552c1909ce359983e80d300c413980690e960e2cc46942b09aa020415482ad3142477a034cbab2aee01a413985a30e961c4cc7791f13142408c9b4999f0b62377c0928a092ec2212ca7b836b07620d5ccc18dc72ad109ce1398941175655dc034815d1116285451886050e22088c22786a90c9e2914752871512ea4dc4cbb4a31b1ca28c432c967117ad28c6b0098e4942b257c560976113ba1c44ae28acb089e1714b274941928209ce1c58273124f02049b6892728a925065d5957700d2196cbb1815d1282285451886050e22088c22786a90c9e2914cce8ea4948b113c3a58299052a5b6cc8689209463196c3898bb914524454297840d0ad6568a50ac65b14622b12034cbab142a2f34c46942b09ca16c47de8125134e101caf3997d006256644f0806914922af49db89e480d31cf435e83b100d127864f08ab9276e29125e6d873333e2856abb8a692aee2f3450a997d13ab62b41e395e714de04c44ea4a15b2fa00c41e38adf078e28545244a1980620f1c50c4b7d9116579c560895f0ad62df25e6c3c7178e00c450cca192bcd2f1e01883c71147259c4518ac8978762b452f4bbf84ae02347134bb3867e56fccc882f084e700c404096cd32f209cc0b04bab869a2ea633d91f8974b18348b14065803e0192568c67d15a1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x66e95b883509fe066a1fbc5ad014656ea0cdc835033617242f685c70b9a17c430283f68be3196c389860f222a15ac29745c7806228521fbd6d30be25b6a0cdc83509fe245c02588350bda12dc2e380310cfe16b430783f70102066c119802f107e09043fd93df26a6127c93981ed2146209241fc8350096245c25b83f70b5a17b42e38081033600bc119935321fa137c41f81ed041a072cc33893c907f19fc41f849f054e0a2409f419b82722c740cd912503d5172648b85c912ba25fe02d93b115de0504775928d058221ea4aec9170b9200c441a85d500961c4c4ae8391014e16b40e693b103da5fc47c2811331065f3c7e28da925323c024aec9170b92029c41a85ad096e4ec40f681130bd708cc27f867f29c611c44cd847b0bd51fee13f824124dd172641a84ff00961c4c01885c9072225746a187fa901f520411147fba0ca196c41a84ff20be18ac48b804b07ee175424285ed1f0a16c407984f30ff6203c4bf8ea111463eecb98497f80960f144bf903b09860c3434e497fa9ce2d5a4aec04b0e2600c42e4839114464192474c67f219e19c4966809f25d918fe0da83ac8b9320d430784ff010223a4b6d863e8b8f19fc23d85c70b92433c04f80df301a1bcc11981b7246124f61198acf24ea228a474c03114121c6a427c13932b504fe09f8670906b2b5c32d8835169e213a449c479005d213e8058ad6906b2c8456b461fa34a3c9a286c7190e0a24f21e6cabf0de620d21afc4b7163a2b3a025c03100950d762d0957b0c3d0cf623c84190c165bca0b7c84f2d85012e0258bab0096245c1e6816f2eea1ba42d3997d067e5284449895d166a485cba1416f922e012c0b7874b240a5d3426a850d12aa083458085c512fd012e1e686570cb6245c1ae804b0e924a14c0b833d0d423114c2783c115d2264c9a788e9138a2f8c8208b7480970d741e686570cb6183c59a804b067e27541c5808104be09b40d0997907c20aac1199157228e619c32393972ffd0d760b783cd0cae196c48b835d0e925cbc33d834d26f21af497499f10d4a264c3a4867b25d21af4b9797372e7e4d3c47489c517c6596c5fc435d879a195c32d860f06ba2cd4025c35f009626ea1aec3cd0c1e05bc48b910307160204cbc81a3028a08cc511844f2da6515490d835c82df245cbab965d02de0f3432d8b35169f4adc5e84b35a0160f320b7d9952e5e245c1e686570cb6183cb58838b26da05bc09298c9288e3012590c60f02de18fa58ec1b5163704e40f54b0baf9e157a580d0d307cd069e22581a695df054cb8e4ae9867e4ce2517c1132fdd0f361e68a2f15af0f1c49e871c959f55349ef82c9005d12de0a2971c80c31834305806120ea12dc02b9542896f183430586f50cfe16b41d380610cde12da55fc47b2ebd256e4ad856b0ada2afa41ac5ad08f63734ac081b932c220d2517c3cd2eae245a50cd76f1e1d27d68719247231d0f361e683c70e3a64cc48b85ab2b9a650ca58995293c316ac28d96ad2042106c451ca2f20e921262d581b91092054cb7388de879b245ccd688a3122e0cfca5089e104260f3418c83210d024cdcbba49e1a40a245a4aed23b2a9e07aa451c917335a245c451834b06720ffe4aa83ff12ae083490243ff92aa5cfc1ff89212881228e48b874b294245d445191f12e9a084c286897f1a9625548218c7f036e16340a98e4091474c641e388a292af25544ae81ca91472f0c451433d8d0e0cf4161976e927b4adcc9945eb84be17aa48bc031122e183c4fa893d0cb6255c32b802313c227dccc18a191572296a50cc65b0c1e660c12b8a1895730b0c53e8ab9132d27d60a889f4958b095c16b49f5922e195c32d80230c1e1404b3a89e113ea141459f963321622ca4a49842526a52ae65cf8a8c92af255c48b860f0cae196c0118ab9158a660c57d88bb02de25e2562c023127a196c32b860f15722b1423d850502a21c4c8878b53166a5844ca54ac58cae3db49138b292cae58cc52c96bb167d2ae64fb815113e9255e4ab891693c3278454c4a8d86c64a3253ec2c3236237145cf80a51d42428c2908a7693d70d5412989ea94630b0cb0e4a2f8592428a50ac71914131c145e19598927b00c40118a2f256e285432b865b0046282449e965d1461282650a865b14122916cc7934e946360146064a2fb32a008a50ac031122d2826b2e8022922f245c0118a0911f9245e48b88fc941316a450449fb8fda484a04dc47b0c8e2134379809a8047183c0114997858659fc354961c888f1a84c0b40238062008c223865b0cae285458e402393f6008c4cb806904a6520c32d8151143227da512d0b308c9265e034825329624274ca4894f86d20dbc36f812507061862011c06913f6008c1299483132e253a511c65b29622d3a011c67b00d247e401186a30a161d1cb5d829d240211a4c50921a93f7111c4abc9fb12ad2866ad8836906aa5404cbb4a1180aa283693e815892bf0d5c57d493d946a1af451c4447b3a201a6abb844700d22c62498c3611749206623582af0ced01a60188819127a24c4506895f04a2111cabb806913e6379c8808b3c92bf2834223957700d227cc52b808d12be300c11081df024a4da43998a112a5e305a508d37526d2101c39696590929257e046851b294e257c59e822122026424b4181df076225d40d2812524d24dd420d8dc692bf) (ReplayFast.packedGroup 6 0x1a94492805904861d0412990a30352197c41a95a7080e11ac37e98230a56164c87e85530df20d5434f8b8306d21fc234fc2c503c61b3c33486832bd6249434f483580b21bf4bbd883503da3c5405698bb06164d0234fc6830c464e2c39686cf0d1e608c295869f0b2501ee0f18243058a24ac367868f0d0657ac336938b0e8219a4a6d84dd0d42188c129805921461a9449281a90cbe101c396846b2b4e098cc1192c1106a164c2d8807b0e7e2e0c3f88a5f2c7637623f8c9e52c76292203dc7f1149601ecac8465f87221f3481d8af920ca3f9c318979d055506a6341862329b601649c587410e5a375c13c8dd332ae09a432f859323b25eec2ab855301be119cbf3807d06ee1f3480f903b2006390c7c281a91e8124960f182c50d9e1a0caf5866904865544492957b037a2d3c622407bab4658ec03d8abc971f56446ad963b17052d3e34186232b4e01fc8ec8102924b1a0cc118622858b55dc1628587124a502c37e86bf30512496abb82c50b0e090caa886832bd658acc1142c58d0617fc31185ff03c61bf449286bf1bb60b123e6cc1332b22cb42b48b4282df05bca4842c583c6249436186832bd6548437e94b704860b14a6d80591b8e12d412983230062569c14e829b0f9a292cac89649169e46e45c1d71717912d3e8dc807a8f9b1ab46d0903d1c7640e43e6903a924b1a0caf585ff259619cc02c8dc728150b162e884db2401090e0f186830e8e4e2c36584dd0cd2536c311877100b2090c2cd858d2b85090eca087e504c64b020f1c4d10bfe55dc965877107ea0164162892503c64b2cabb80590bfe090a492cdd71ba5090e4928ea10485249637e826325a9090e121919283c74b2c16281e309a25e643b842c58bfe4b2cabb81e304c6115c37784d10ee2475c16285930e5a62e4b9b81730ab90b1608c855c83c72d3c85d84d125961dc42c6957704a617fc2c485b109ca1a0c37e845708ba607c285850f2e6e31140f1831731720b14a3982c72c920abc3a491d703d251ac49285572f01249608281ff124a292c0a595910bbe1fc40a58d5b0ace58fc5e449258cf2249483d90291b6e3c44a0e878a924b24945c181670f2a43743f58763238236c46da8d8722d12e0e6b48f091dd237ac79f4b4f89a24b2c2e88770940b03bc0758f9087f304441fc91088d0b07c40f68113310517ce502821d33962e3a2e4cf450e225ff412385c9024636222e4c51d15c513e60f486850a0217248c68bd283d317cc16384f917a6015402881e8850b13ec58041e98cf60a140f481b12e6e56941a78b008be72f5c27c8bd300aa014414244f98dfa1a0c9b78241259617cc22b84f9058e10bcc8397368c4306040c18d8089f317cc829824125963594341862117ae5efc39690b309f220d4bf845f3a59609042f9842f28162d3c36745f38d0609049658d650c420ec49dc8bdb0d1e2f7439685a10daa55bc191829d096a07a4bda812502220a6c6ed881d17061e4c2f9911d02dd2e0e1e9896b1e0659949a78b93288e2e0a5eed2cb00b21a0c37e8651241a0334b9c4bdb8d961b3c39684b503d907be0f78bd297af0904165940b0d4a2f5633d86cc97a70904018827e957f4d8c37a864691d3168433f847b157e5604cb086e90de617a44744ad1a54a2b44a044bcd8b6a1ce240fc687068e0bcca1295b50cea1274c4b481584ae20160188a9a8f77113c38891708d3b17142cd919a8617154c2a690d685db414c17685e88527123485f8804801355dc965860f1f160a4c0048f7e85274a2c96583f52aee60a41208f8b00b217fc3078f89194e0a4cbb488512b4e223a149d09908ae3d8c7c1830b0c5e1abc261869d0cba205c40f4009899a3e240048d7905263d8c14e8f73254e3fe440f40098c5a002432e86b10d5e3dcc7c1828f1bfe3d8c7088f3e801318b4266881510261f843b3844500121eec7b18293051e35e49888f72978f12f42439158978700d498d47c781ea1f1c8e982cd090a41a25dfc3a127a1284e8a687e10996284ca98449b807201c4c5e80eb1ecd126624c849a908f35b469888471afe061c6af48479a6235346a946798cf2211a5ddc2bd05e922de45b8a4a976f527c241417b9cf235f40bd8ed49767135c3554ba59b563e1c7f4906b20a203ac79f4b7f8052007413f4b7d9fc2132c7f4498989b6174a310c42b131218825bac4d7230112c62d184b096d719f4bb94b538b3e11ec7704b4f8cd619b48124b3589b22252590d7d721b12c6e3408481027e0d72580c67b188a1b2a577ca6d0262274a574c60b036a08cc94680a11b892b9e1f88e7095c72b3c41f4ad78b56054cb738ff6959f054c2168ff6880b0cfc05641a78cfe069c23c8404945f4d147754a2395ce19545714a15979210345f449259af6384c7b28f8d124a3e62504c72d07c909f62b1827d21f926ee02a827e933713fc2d2867f095e11acce7857a932710b49ba497f8d1e4c3a4aec67b03c524f6160835c89473114251483faf3642a241ac1b716350d7e33f84790832364a0cdc5ad06bd048e48b819b32164adc091441f8cfe107c23c8d92904b18349ef450da39a46fa091c1230a1a066c32b81513291143628681238246066a2e4c5ad014656f20cdc917033625fc48b819b106a172427f80310be3538c2f5c0a70b5a4ec451781ec8b9320d448b819b096e171e9d881390bd5)) (q (ReplayFast.packedGroup 6 0x2f6c7f282ff05f63f747ea8c191c52009c7ef8f27183711646c54027aaae4a5c2bb8579039a009c7974c1981ee362c7b192612e0e05dc8ae91ad1d15300e5ed8fe501c213b42448e2901f2300c7ec4c0797b63f947f484c117e638a407b80f91fb2300c6c58f6317b63f940708c071827062c7f34c0780ba1fdc3f98761043e000c0384c0597b6300c7f24bf397e63d8a601c77b1fd52fce7f481fb01062f6c7f284c101c2300c40d95170fe615dc276848509122fca601c05d00fe362a5fcce8b17ef2f8c7f14bf38ac63f8a5f8c1d5227a54d25f1c1cd03a23cbc089953a97c30b445efc66d1fa92f762ec8fe897b70404bfb4bd79ec6362c8ae818524b23a2a50ecc770e6911c60539477143a11ec3468dcd1e4a19d437986f50dce1bb415e923108e247941a24bd583720b0c5ea4ac180622b0250ec1b70a5648c24d9c25f06b924f634082f724aa028449e45f38be626ca238c5ad08e228742c8438784420f5c1c395e097ab631cabf4ba5a31a5f1a5c9d60927612e3e094821d03bd2dae37e8b6a935316d4a3889a90e712e0eb0481ea969f354488e4b019ace048c6f34aef863e2b9684c81ac95b31c245ac4ac393f204c45964aaf92e625b427489789497011c17585e893cb1634c2f48b789aa5aca1c6c38d13ca00c454b8031116d288e5558655155d22de54a865515310a1e14382492c390e36b24838c900b22dc33c438d871a20124f2c2912aed24965118adc871b00c41c68ae50e0e0a4438c957732d10e360188713071a0a441e395772ec20e444928ad90246245cc85910315865b12492c0312aee195c54a438d85220e340259577124924ae00f989e871b0e344024927ae6e67c2492c38d00622b74b3087190062012c1c582952ec219ec8fc8adf124e4d3a470c71300960e42127c087258903561c5834b06720d3406a8a1d09aa317c9ae85130102238464641ff81d646a48e040d583fe03541c580811af107fe06a838b03fe02041278da28fd343447e841ff83fe0354495838b06960ce41a683f1124a1fa44c8c43b13220a5c14e8d911f8e3facc13906c932336bc3168dac8fd30d3419c834b071624ac0ff892501aa05dc0e683cf311e1f9c3f487a9225602d44c885dd010236a24c8cda720c60a5c14e8fe529523f0a492d3af0c56623c3f187ef18fe4ebc27184c507e20f94395872d29024ae4237820d090a4444734940e849f0e2c26f892483ff0354495838b0102369206ac92b071605dc0e683cf132246fc3b187a903fe02d406a90570bba416206ac177071626448df87630f520f3c0e681ff016a08a40fa875f0ed61d743f080d5306a0e2c2aa904d00da07349f685dd1ca63cec7a441ff871624ac7c08a4b03fe093c27190d2849f0e2c7c541ff8716292c4c881ff1efe137c86941ff82ee46fc3ae87e107160fc49df8f8881ab292c036892b07160cfc1a58199028a035405c80eb01c603bc7d08e1b015a434c24284df09c63e6c7d583f103fe64a43f141ffa77e3ea206ac38b00da0664525892b02ee07341a591bf0eba1d7c3f0876b01aa07fc12781e121a631fc4f284df1f022bbc9f68f8295df385c1f893bf1c3d093e0ff80d502ee46fc3af876b0eba24ac0e6833f06722c04a1f8fd1169e2e0c1278aee97073cac9f68dfa849f27943cb805d03fa4f949908393060e093c7b793ed1c1d2d3e1c58f80960307fc0bb91bf0eba4534525892b21a612ec26f8b011e5245147694b01867e0e2c0368199028a0d2c0568177237e1d743f68f7f090a13be1f8846e83ff05dc8df87630f520e2c0e683cf045232640fa8ec502ee46fc3b187a9039a0f3c64c80d50ebe1dac3ae87e1071601b40cc8a4b12560d2c0f090d318fe137c77e81ff1bf237c41f893bf1bed07fe019809109123bfa06ac177237e1d8c3d4875f0ed61d743f0838b00da0664525892b039a0d2c19c83cf01be137c27180d503fe07842778c9903f237bc78593ed1e1913be4f284ef04063b4c577ced527da3792277cf8f1f1a0fc49df8f9681ab0e2c19c8a4b0696037c27184df097605dc8df87630f521d7c3b5875d0fda01b40cc892b039a0f3c11480d503c227942778f8f1f1a3e4470983f1091211ba4f2cfa51c4200cc9f58faa89df017418691d52642386206ac177237e1d8c3d481cd079e08a41c5833914960d2c1f280df09c612ec3b387fd0ec201b40cc814500ba24ac19f9111015a121427789e501aa3b547518eda89df3e447cc8f970d5e13ba525c06d071623824f2c3cf237e1d8c3d482290eba45348a28f22932303ac0778f82925702041c584db124b434c470c2110341225e9598443209618d47ef483595de291a3f8c4f92fc11a7e09f85908cbf1d245ea42c58426352a121d09b0e3107a634585ff0c4e0b0c89888e10c76225a0d4c2532aed01ee9fc93b505ad002634181e3048657ac03d856330be120c965957701a2036c26e8059131e2c0436795f728160b7c14e81e90e920a3c6e398490536377ca5e819900122e944c889730bb65e7a03dc68303c60b1436786690c461a8403d823f29e101ee0f182c50d9e19a4a6d842b124a1a0caf581e3058a1b3c33686690c46536c02c90a3080e137435286a127161d04396892b048611ac0d4865f00f620d4ad3869f171e292a34fc68303c60b1436786690c4624ac26e95eb0cda4e2c39694db0d42) (q (ReplayFast.packedGroup 6 0x70e2bb820303863cbc22a8e2903a23d8a22ac04d004e1bdc2bb81c32ac216647978203039a3d8c0e78e8b022a013cc9684811db9070e10181cd17b63f940268fe90982009c066811f2fb6070c7ee83a5040e3f5422a8e2901ee03e46c58fd91ec650b42ed83d10f521a4cbc24455804e080c0e697db1fba047c06681c3074a3f540268fe9040e2f6c7f284c101c211547ec80fd1b16017434b94ae88ab009c10181cd023e03340e183a51faa021cbed8fdd29f601347f4820717b63f9407085571b163d8c2ed849b07a207541188e8b02ee012422a455797b63f940268fe9098200ccbde42039ec62f6c7f2804d1fd2130401380e1019a176c0fd82031dce16f440887ab045606047f34553891a5ca494b449b809a3fa40fd8bdb1fca176c04184c101c21e8c3d588090ffa16fc276873709123fb47f1866d29f62fcc40d80631fc1080e08d81fb02ea16f40bb88110f5608aa065c10f1dcd01f67778f2e809b009c5ed8fe500fa3f7c065849b1b1662f43ae87630ece1f848a687a90ffa60e47f085551fce3b9c02691451fba3cbc101811f1ec6177491b8bc7039a56347f1449b819601f47ef802717b63f9407080cd01fa03dc24d8fd91c523d8c7f08083091a15547f38ee70bba017c0fb8bf12b923a2c7f680490aa61db43b7915110061ea48a2856f1ffa3cbc29681cd25f6567a2a9c0270de22f6c7f28cd1252e4bbc0e681d105a23cbc7ea96b72abd032e0658f6309363f842aa854f9fce0604773449b80fa3f7c07b8e29007e2f6c7f2848d30721f8c3f7876b1061032e03e8fdf17b63f946c5849b01963f8224dc55533c901f65ed8fe500fa031425f84bd1fc23f8c2aa8fe71dce11646c599e51ec6362c5ed8fe50bba0fe43ae8763229a1ea40b49145246e0414c208f2e87f347046c5407d9fce01f46c583f903163d8a03ec0270de21bdc03e84590ac101f601386f10dee046c2aa807d2ec90fe61fc802717b63f946c58f630bba126c773811b0aaa4bc47f080571c6a1ea43ec856f0a5a153c0fa8f2f0742447a2a7d077039a1536018816089373d8c02690dd0ec64702026cf6303ee009c5ed8fe501c205a48a280051e5e4f5c1e7804c87f33d8c7ee849b1b1603f41f08fe70936362c07e8fd907a20bfc0fc83f91c522f6c7f280cd0bba15340bb818703023a2c92c8ee68a9b020c89d88d9139a20e224dc1f907f238a4041802717b63f94070805d00663f9c2ee818b23de1d743b1914d10361ea4a7d9309246e504c79781cd1dce0e9498143f997b63f9407b80f91b163f647b183d103f201dc7f3404d8bba062c8ed91ee804f2f6c7f28027009a334426184bf097a3fb47f08fe30a9a154ca4c404d8b1238a47f3804d1b163d8c0c58bdb1fca177407c8fd907f21a649e743f989363f7c7b1804d1b16009c5ed8fe519a2001401a80371d163edc3c58fe120023b9c2ab854f07f11e2e7b1804d1b163f9c01380e10aaa3b9c0fb878a89373f9c0268d8b0b1238a47b1818b17b63f942ee80f91fb2126c3b187670f521ff460280c52f0a0f3c1e8975d1fb91e8625e8fe28b133d8c0268d8b00663f9c0138bdb1fca17748f7818b0ebe1d8c3b3876b0f521ff49848f2f0b123f7c3d0848509122f5a3d0cbdb1fca03840669527012213b474584bd17ed16260268d8b1fce00cc8f787670ffa1d7c3b58bdb1fca177401380cd091a4a5c5e3952717f101367f3802717b63f9407080cd01ee38a47b185dd0b123f7c246804d039a07540e88e8b1e5e2f8c6ef8fe30aee12f44fd9556809b03dc7148bdb1fca16247ef848d009a3f847f38f630bba009c07092970ede1dcc3d487fd09da031483b81810f3b15547734589809a08be22c8fe0809b03dc71480831ec603f47ec8fe7004e2f6c7f280e119a230747ef804d18fa12142448fe307ea1624c4889e50aee3cbc0e881f5045e06ac082810f095a155c773422f897e018c2ee87a10f3a1e5c3fe80c90f4650f4193822e98fb2f6c7f284bf1ec63f9c01392b50fee1fd48b087ef0ed64a1c418c0f71c523d8ca938e8b01c203340488831039a07442bb8c779bbe3cba60ecf6301ee38a45ed8fe5091a307495a4c1f89da307685e983898073cbc5ebd8931fc520c607080cd2a4e02446b98bf890171f84c1c4027804e2f6c7f28fe90bb63d8a149c77f0ed9009e7f480271fc2300c7148f630106018c5ed8fe5098203840fd82931062459434b8d8b01fa3f6434cc6b51fd50a4e1498bdb1fca130434c8d8b01fa3f6417d8fd5180a1fdc8b0866d306a3f8a34cc1fb17b63f9426080e101a21a5c3fb880b09da1214244848d1fc63f7ca0f87708d2f01b40668761258e1a4e0bb8bd685272f6c7f284c101c20a4c7f183af87e212248e542939fda3d8c0318bdb1fca307414991370fee1fcc60f88090d320eba149cf6303f62f6c7f284c101c20344349869705263f7c60f87f7101613b42df84850aee1dc260fd16122d130767b18fed01062f6c7f28831180f1abc7f54c0381f203dc15540279fd2301c0138fe3180638a407c8c1c98073fa460380271fc6300c6c580fd183b3f6418082fb17bf2f7c7f64c03804e3f8c0618bdb1fca13040708c030eba1d9c40487fd1d1130660e88f2e980730647b1402797b63f942608c030fee1fd43b087ef0ed6009c7ec80f901fa38a47b18d8b183300cc8f78fe6804f) (ReplayFast.packedGroup 6 0x1d74c9794d90fda0b3430786131f6e01545e98f631faa074416884c91e5e3f647f6820925d5078e17c80de800b3f8c0c88fdf1fd63f9c002804f009201547148d8b1f6e184ca6b40059dce3f8c0c88fdf009a061c0f1845b1fc260d43f187e70ed643748a28f2f000a07340f08f631c5200fc0729522800b061c026845b1fc260d43f390dd228a3cbc0c88fdf1ec607dc0b380050616121424593071c510c2ec1a87e70fb21f8c3d781911fbe0fbc0c391e9082615dc48b8ddf0ae608345ee41e39dce3f8c0c88fdf0292061c6c5803903c608143ae914d228a3cbc0d09528840b362c0c3807483c706447ef8039030e073496c8e2903c23d8c797923d23dd06460268149030e015c22e84571b163f840c88ee703c63f8c21298351c521f9c94e90dd03c2126a0f1cd8b1fc2100c7f5800107ea134421c851303c6641c2ab4191809a015c0a480010222064424b83f509a208cc289843903c61adc96d41919fc6013422e8d8b1ec603ac22b8fe11b16061cc1a87eb0ece46fa026cfe51fce16240a48f63009a009c34c8ee682d71f848a6843d002a059a026cfe51ec603cc0c88fe902d63f7c02b81871b16081434b8e2906164b1c28181a10ece08443fe8be31fc612f4026469781e6061c0008ddd0aa7121424f8fe3097a4a7a102cd8b1fca3d8c0c88fe902d63f7c0e68503040a38a2281c0f3030e00cc963875f0ec61dac3d4809127da4c242428c02840b07346c58fe71fca078479781f52f4506467f38fe5029206440e682051dce009c6c58f6303f65e8a102c191039a3f947f38187040a154c6c58503229a059c7b180051d05154e0b285b102d63f7c22c855c8a07061c077926a832305240c8946101c10c2e0a481872a52306449d419182d63f7c0a48111061505ae7f38fe50292061c0c88fe90bae13047b1816b1dce009c6c598bd293a1d9c0e687fd0c0645620b5c1fb01e613042eb818702d63cbc0879145233a1e540e687fd0c0613b20b5c1870a06180c27687f722a205aa281c1cd03c2154c71441919ec6101c0a486971dce140c013c1110092064401346978d2e362c34cc08103ee3f9c7f28149030e00c40ae9883039a044c83b95451e5d1a5e0b28fe51fce17740798149030e01b4c5e81a10ec61ea47fe81cd01c11a4e86f98388c070004242848d1bba38a22dfc49b1dcd16663b091b486eb0dd4ab545718bb23c5c8f74403830e129c24b8e29084a3f8a185c031324d05267f384031fca14b40c380010b32052495b986f1bba38a487e844924f60c2c3ec8763258e362c22c939525c63d8c39985dd0c0616fa185c18719a215bc2b885d700d20c2c7f445bfa60e158c71e8bb500462ec22ccc403256e166420d842b0a82015c7f58fe71fca14b40c3800130de1a5c2df8fe108ce12fc018815921d204140898ee70aba3cbc0fe86931e863f8c6c8853f30be5eec62245bf80024784714818708b2362c96385bf0ec51a5ec378403256e16642158feb1fce3f940c386972db63d8c2ee89af1362195c4da4697828261bc20192b70b32106c21580571fd63f9c7f2852d030e000422c89811fc21a4c7f18697239211fc06f98070a7e26644e046978906617c06d92590ab91a4e0c398350fce16fe3ec85890add16667f38fe5030e3f7c9ca845f0ac63f8c24389950b1317747b1453f8a7e638c4de453f8cae4462201c53f08063f8c7ef83ef0a5a061c97190ad1c5200fc24584110fae1f7c3f08767306a4b1c2a7cfe10a87116c6c544039fce4adc00084d10a2614fc296939509065f142b1802d005600841f584030a86363c8568e290e5a3f8426881871fd61194c5c85571ec6312c7f4958d306e08447978fdd07ca3b9c0e8944f279114fe95b80010a7e115c22e841b1fd6153c85984d10a26155c2c49561041242da2c4c1f31b163f9c4f28f2f04223d8c77380eb33ed155e3568fe10002037c62282f91fda36442668b668a9f11746c592b70002115c7f08fe70a8214b47f1854f1fd21354289818719a260d43f5876724c21b1c7ec454f87e2061c6258f628937451479744559b1610961f884c529aa4b1a0c3c1871ec510165e89304859703a4c8f8090849b60e47f04187830e153a101c80b0fad070e24690e6830f05dcbe781c31d16061c7f341c382ee044496781771826362c000804900620444c418159038616ac7f4820308ba1094a9b8fe50bda176c2ad91ad0de23f741d4814b07c210140f64203822205dc6098d8b009200c40ac96ad3105070e22c96ac81c300c40ae404d891213b2013c03102bd000606680011c5203dc34980011c5203dc6c5805d01f23f640268fe91ec607ec5ed8fe50bb6070c260802701c203341268fd504060b348e088af0eba1d8c3b38fdd0f521ff45df8231226e3cbc1939240849b01740fd84c12d8e1d848e04203800238a407b8d8b00ba03e47ec804d1fd23d8c0fd8bdb1fca176c26080270dea1bc437b80e1019e334412682cb312a0e7c7978fdd010a0f4477a4001809a3fa47b18bdb1fca176c26080e10106080c27687f50fe61fe43b587a908aa5ad40488001007a00cc10f8fb71b160a747ec83250129115622a8e8b1ec6070c06681cd03a231da101cbdb1fca12341018fde88ab2f6c7f2804d1fd23d8c2ed84c101c200ec0ea85531fbe080cb9480908407070c5ed8fe501a2121424487711fc5)))) (q (q (ReplayFast.packedGroup 6 0x646ee8e29087600142ea818703fa3b9c0b08b7d1ec609a4c588f2e84d3551498441fd81963f7c00c81872ac6362c963875d0fc260ec7f4982f03f9058600c8fe701963f7c00285d5030e4acc3f390dd0fb245142b98f2f00d2044c185414981963f7c00c80050baa12fc30180e9183d032e00c818701963f840a48fe5253a38a40b08fe308aa05240c8416182923f9422e8d8b07ea125c00c929d1c52015c0c392c70eba1d8c8a687d905ce14b421c9577099209a40b042e79fce00142ea81870add052606584e508ce032c0a480e1803203820a4cfe1097e006400285d5000205241fa805b1fc6478471480e9075d05262968fe11fce12fc27280050baa061c2b787ff10061f843fb98351fc617b42e284db30be1e7c2428e2901d213b2065cc1b0196115c7f240cb85ce38a4019806d019600142ea8187258e1d9c3fe8149090a12247f184d90ac60ba49e786ad05da301c7f642ed89ca0fcc2ea80011fd61dec7ec831501be15241fe928d05510ba626085c51fd105260c392c70ece1ff43b187a901c6006400285d509da130425e8fe91fc656340a48f2e85cf00640c3929d1fca11646c580ef0a1a0b9a065c019000a175400080cb1c52377494e824d1fc90b9e00c929d1fca00046ee80050baa03bc158424d830e11646c580ef0aa5032e0888ee702263cbc0c3845927c6362a026c019000a17540c38603317a47348ac4019800a006471482e7030e0fe47ef804d1fca3d8c0f08f2f03ea17540e680f304561e9c3b098bd1b161eac3fe91610f4617b4174824d0196158c27684871fc50ba60c383f91fbe01347f280191c523d8c0f08f2f03ea00142ea81cd01e608ac3d38761317a362c3d287990aee4e54c4c80271dcd032e26184bd1fda032c7f142e7830e0fe47ef804d1fca00647148f6303c23cbc0fa80050baa0734079822b0f4e1d84c5e8d8b0f561ff43d184850bda4b7c27684c31fda032e868866d1fba4b0c7ea404d87f23f7c00c8e291ec6078479781f5000a07342ea81870196362c075804c8197116c0028fe109fe0fe47ef83ed1fce018c00c8e291ec6078479781f5010a013c0e68005030e000466880ad05ce0bac174940f0bd23edc7ea8fe9008a08e4c1d8c4b0fc614b43a9802701950b9e16685d5030e33447ec80f104561e9c8b087b130763fa417685e91f6e0b9c0228fd51fd608e493f43f9803238a47b181e11e5e07d40e6800507f2115c24d854388ba362a24dc5d5030e03ac11587a70f521d8424d91bb1f6d126e8b384a719a237fc17182ed1fb23f545be942c87f300647148f6303c23cbc0fa81cd000a17540c38fe501e608ac3d3876107f23f9424d8fe1097e00647148f6303c23cbc0fa80050baa061c0e680f304561e9c4018fe702d63b9c013852d0add126e60d80191c523d8c0f08f2f03ea00142ea8187039a3f94079929a8563121424f87a109d9006600281cd0baa00647ef82b11b163d8c24d8fe50a07038c0c392c70a061d8c7f487a929d5126e24d8f2f1ec60ac46c580051fce038c0e685d5030e0004963875f0ec61dac3d4822b306207e47f48fdd09aa488462f8fd525ba3f6224dc08b000a169cb0242b19ec6126c7f2800500323f7c158808b0b4e07342ea81870bda07b410684591fc212fc0b5925b1dcd05ae0fb8ffd02d61e8a24dc019087b11747ef42b181d2064622e8fe480330ac400c8fe6809b08ac2cc87a68033101c00280191dce01340fe81911b1507f679780050baa061c96387630f5205269848f62809b00647738407039a00142ea818719a23d8c0268fe107da0524246848b1fca3f8c0c88d8b293a4b1c7f4875d0ec617a43f087a90456198c06288968323269c0134149807e061c08790e71b1614b4013404d9ec60064773803f039a00142ea8187009a1214048876f0f5208ac0fd8424809b3d8c01f81cd000a17540c3804d01221da43b787ed0f5208ac06281fb1fd21b4c92b8fe2809b12342458fe502923f8a00cc005243e00fc0e68187009a1f9c3b78019252e02447f08fe5090a122c7f185630aee052479781fd0d3505260e686d31fd23d8ca4e8542809b073400285d5030e1ea47fe8f6280330fb401f85d5030e60e421e98351fca03142668fe31fda3d8c95782cd04962f847ec4005830e052402681911fbe001424d81cd0032121424e8e29007e043c6c5845b004e3f84773854f01221db43b49151142645147f495511e5d153e0268019000a127471482b181ca3d8a087d2c701c64b5a00ccf6303223f7c0a4804d000a126c26880010a26153c2c48fe107da018c71480e51fd600fc04181cd030e11940138ee703ee1574aa88f2f021e45149e480190f1a1e543b587eb011e4efc1588bde8b1338a40e6818708b6158c7f38d8b0aee4b1ca4e875d1fd21e5c3698f2f03ea62643ce454f8d5a126c026800509a206447ef8cd1009e42b480d81e127a60b347b187350d8e3cbc0fa8feb0d823f640428fed01e20c04a6787510a9d126e002804d0002126c24e8ddc8937052424d8d8b01c30204070449b9c52061c963875d229a126c264c111022616fa24dc14933560c2e018956a800b3f9c1858e29029200142018149000a009c0c884651b163f7c0e68f63293a10962aa8fe888070444018992c86173fac0a48005004e06442328d8b1fbe3f8c1f7804d030e4b6496380e30916) (q (ReplayFast.packedGroup 6 0x12747f3846b2af63d8c0fd81790342362c075805a83430be40239069005e0b3415e82351e4a3f5415a9771034105e62ec80051d16061c1f583f507f63f7c7f085351dbd0526668800101ae38a40838fe9093a13447f380051d16061c3cf856309063f7c7f083eb30ba3d8a083c49d0b1a08344f2802b0042182c0e580ad0d024cd42f4918881af3f9c0028e8b011600ec7b180e503aa041c0748fe901ae3cbc2c690b31fbe14d40a48ee702f21754aa84149b05e4c2caa840d79ec6041c7f480051d1607540748fe7021207d408b8211021e1e1477881491fbe1e94859879901ad043e3d381c8820f11ac08380051d163f9c0c380e503f607542ec80e9045611743d38fdf22c260ec0ad41079b16038c02dcfe71fc600147458d8b006a061c0838fe50bae130403893cf0eba1d8c3ec807d00b606f203ec7e10bae3f8c0c384d909ba3f847f686af22d218cc38c857280b73f9c0838fe50bae362c2608187000a3a2c01a80710ece1ff427684850ee215dc6c58fe71fca00147458187006a01c43ae914d28423b9c03e87670ffa175c260846700b63faa03ec0051d16082403e8f62820f16c47f380051d16362c01a818700021344083810f0a2601c43ae87e1229a508477381c308ae3f845be8feb0aae110c0f9820f1b221de47ee866d29f5070e7f380051d16061c7ef853530763f842b193851ec6068c2ec899e821f00147458035030e121424e8e29021e07547b141078baa3f9c0028e8b1b1600d40c380710eba1d8c8a688090fb250847738107037b4f647ef41078baa362c85985770b6200147458035030e00047f584571fc22df48fa85bd1fda081c91c8fdc816b03a42a180e9000a3a2c01d818700da043c963882b090a1d743af87630fc244bc3d4918b1fb20b340028e8b030e5c8405a8fed3052115c7f093bf07d60054a959930816b061c00084d70d8a0ff4a1483cf0baa02d47b140e9820e362c0e180051d1603a40848f2f1fca00ec0c3810f090a12247f183f513ca3fa41028f62820f001474580e9020e3b9c0848f2f020a0824040817481d303a423380051d1600ec0c381c305ce03a46c592c70ebe44bc0998367026a14b43ae879710560b34087848507ea13642b182a924361874155867d0aee001474580012fae037c0f998230b1606f479740e9838611647f281c31fce0b9c0028e8b0076061c0748485059604d43c087890f2e201c1748fe905db175c2b742e987ea001474589e531223cbc2bb94111ec50b2e7f282e703860fd407484850a5a3facbd682cb0d6a3f6414e957685973f947f081c31fce0b2c17340e99fca3f847f380e9000a3a2c01d80910ee61ff495a8f6285cf070c0c380051d1600ec7f28fe30912043c6c5931d045d070e7f28fdf030e00147458fe7252e1db43c280e90a6a49e400a81c285970fd47b184bf000a3a2c01d82cb09123f8c24280e9030e1774a1e87f90f5208ac98481fb1e5e27947f44269893e00048f080052a4a000424f87b300a60fd4bbd843884cb5aa430d4205800a3a2c0ea85db0a0507f6a9a8ee68293001474581cf0212061c7f3814924f210f46c541c98002454c26880051d161e6c91a81c91fb23584189915a83930014745810903ea1e6c0d585770002454c0d08fed030e03c41158fe721663f7c0028e8b0212061c08b92790bb21e047f487e10aaa3f8426692b28343061c18a83211fb203847ee4149800a3a2c0fa8ef91fca03ac73f8fdf216615dc777411783ea001474581091dce045c6c580eb248a39fc3cd8fdf035615dc8594117800a3b9c7458109030e11747ef927925261e02070c0f123f5032ec1d96eb24f1016e00084f10ef61abc7ec87751fd901360028e8b030e08441068ee71ec63cbc0e78ffc803362f48e68bc6800b001400c80cb1fbe05247f0805b1dce03847f289a72ac6362c02684c108490386065800501c2269c02d8ee701963f7c7f380192ac6362c0b08f6281c31d7c3d781491fc2032c7ef8019000a000422d84ff0a16362c6ee8feb0e4e00e471480e107d60fec2258fe309162f0420940e182923f8422d805b1dce044466880e10dee1bc488482a881c305247f080010032001427f8ddd1c521d8c3d4876100b63b9c2ea81871ec64c24797855500b63b9c00292b105f20444104921d00324c0c00081491fc23d8c22d8d8b09fe377471480e3010601747f485ef03f61d2c8b282c7099e0e9ccb78fec80b7032c7ef818700b6044c79780e11b1600e491e820481c3016c00280cb022e4e84070415b88b63f8202dc1650196006400281c91e5e016c1738d8a80b73d8c0658fdf1fce006400285d5030e0004036816103421d8c3d493091c52013c8908ddd02b6056402d843304c907261348fe91fce05940658fdf003200142ea81871ec60b9c6c581a1007205842b887630fb215bc29681fd02b607248c1805500d10b9e02489a70a9909a60b280cb00320014850955f274207f40d080490a9907f60ae815b00aa436a0b0c03923dd052600281490196269a0a4c019029238a40b084031dcd05860b28161000200640a48e2922421a3421d80cb1fbe00140c38cd10aba17142e684410bd23cbc3498fe482930584002814909fe3f920b0c1611fc6131400080191bba38a40658fdf091600fc1f68fe7000a17540c392b30fc61f9c3d787d90826245c2b941618002) (ReplayFast.packedGroup 6 0x4bb414e820d1f6e3cbc08481cf029211747f58fdf0c260fbc77898470fbe1e220a4c0051d163fa40058fed000200647ee80e900c602a4a7d92ed041a3cbc0e7810904223b9c0fc8fe7030e3f942ee8e8102d608bc7ef40639fd2018c7f0805f0f3903a67f484e31fce0014745818719a203cc07280f11fca38a47ec804702da1b1417582111fd60a740ce845d14963edc3148fdf2852184ca768535134102a67f4800b1fda138c00c8fdd03f23f9c02d8fe30112001474580010eee1df440d876b0f9e1e8c0778e29008e03a40e681cf01523cbc166820d01be0c548aa8fd881d307e402d8fe301121ddc3b5881b0f4603bc71491650fb6061c07090771fb23f9422e8feb01d23f7a077c1f9000a3a2c0c381d501964c540708229059a3f641e7824a801700647ee81f91fce016c7f18089000a3a2c186800b1fbe03bc714803b01ca032c2a1811780ba045a077c0191fba0c340fc8fe700b63f8c04480051d1603bc6c5805d006a03ac08bd12323dd03be0058fdf00323f741868fe708b23f84031819103f2016c7f18089030e000407985dd1c2a4a043fe80d7839a0ac48f0400b80323f7418681f91fce016c7f18089000a3a2c29a80b51b16035c02f800b00c63b9c7f080ef090e043e22d8fe481df016c7f183ef000a3a2c021818708221f5c3ee87ed0f0e11b409a8577039a073caf78f2e81af016c7f180891fce00647ee81f9061a02d46c580d701e603940788fe51c523f647f580e90fae1f84c9a815a81d3016c7f183ef000a3a2c29a8043308e10443098485096a3eda06bc05b1fc602240fc830d016a362c1f780051d1614d4021818722ca1ddc99087850fb645b43d18411090a122c7148047260e41a40e682cd01c249e47ec8013281e453c7ea40b580ba03ac891816080333f9c7f480050002084c00c84d51a963f5405a8fdf01ae362c0d1805d01d605843b08c7f1fda093c0fa81f71e5e3b9c08c92ce81af3fa400080d718fe3fb206bc0b51fd2084c000801909aa352c62f8fd91faa0c1c7ef8feb0d62056cc9a862d2ced02d600c854301d6001474580351fd2084c000801909aa352c7f391ef0ebe1dac06b8e2903aa023ccec80b51fd5035e3af912f0eba45fc0028e8b006a084c00084d51a963f540c39167253a31fc45b8c5f059a07347f682f91fb2453c15b93c10026497a00ccfe71fd2016c7f180051d16061c0008fe5019603cc2ee8e2918fe3fb406b8d8b006a00648f793cf1fbe1d743b386b300a645fc3fe8fd9056202b4a0784b5059a3f547db8239229d035e02d8fe31fd23f940798fe701ae3f841f8806d000231fc7f680e913223facc4786af22c21fdca1e40e9819638a47f48fe501e6035c7f08063008e000463f8fed00b63f8c0448fd90efe0cba06bc00118fe3fb4109805b1fc6137c06f83131fb21acc41780d68197001474581d501d1016e0a480cb00b6035e22c8fde80b703bc0e680cb07f6136402d8f2f021e3fa410080051d16042406b8e291fce061c29a92790f021e243cb8807035615dc241849d05da3f92077c0d71c520524023810f1fd2016c7978fe7000a3a2c0c380010156127424f8fe51fbe175c29a856f000a3a2c0848187100244bc08b92788197035c7148149008e3f9c0028e8b00023f8406580ab090a127424f8fe501de3f7a065c10f1fd23f9c7f080051d16016c797810901ae38a40c381cd019609a47ef4149821e3fa423581bc821f0014745805b1e5e043c08bc1cf1ec5043e06b8e29022e127c0878fde822f001474584db00b63cbc06b8e29022e008402384831b1615dc7778f62822f05247ef80d71c52000405581cd021f3d8c0028e8b1fce016c7978109030e49e43c281f51d023f940878211022d052606b82691c51041e75083ac81df080cc16407d803a0d8c9b180a880b7035c7148001020e3f9402d8fe909b6163410680df05f201f40e6958d038e007408f80ab01524cc424282cd18fe0c4c7f68fd9098609ca03ec1071fca3f9c06b8e2900b63fa426d858d0f3e3f7c0028e8b0a6a010c03e8ee71ec617748e8407d80b63fa4002811925e2035c714805b1fd260bc7b1858d224a046426d879f1fbe083400080df020e3f947f3804700fa121425080ef058e228c63f99de81df0014745853500860fac1fd84111fc21f6c3fb92b480fb035c7148fe7020e3f9402d8fe91ec617742c684db0f3e3f7c0028e8b0a6a061cc2f86d307d63b7c7f0405b820e3f9406b8e291fce11ac0028e8b030e175c02d80ef1ec607ec0bc80f304561e9c3d187ab22a2200c3fe94211dce082408c81491fbe127c89b807d0002068406f414981e6175c0c381fb04561eac3fe87a710061e143d1846b000a3a2c0008ef1226e002c006807d03c6087a077c0d71c5211ac0838fe500b63f9c2eb84c1000a3a2c0c381cd260e121424f8fdf008614d407784ed0fee1f6c4018417122e15d2077c1071fca03cc7b1405b9b1603bc02d410781ae38a4235800119a212740838fe90292073498381bd9b16016c0758f62829305242c78cd10002035c71481071fd212747f381bd1b2e4c1c94e8f631b1652747ef41bd8292161c002938519a2000406b8e29020e3fa424e84d11fce11ac7459153037a4c1c8f9929d2c72362c02d8fdf00d203b429a8a171fb21a04b019393285106f60a48cd10002035c71481071fd2))) (q (ReplayFast.packedGroup 6 0x146c07f845500aa529408896ad09924b8c396881d066e269c16f90ed311256a401f90ad28964264aea833708b615742c283c50086245c5008de71ef500fead484c901fe4b8c396881d066e5ab416f873331124e5495b82cd08be158c23493070daa38f45dc8e471f1241741ba904920c200fc2ee8092899300c4ad490cb25c61ccc16f937508aa5ab407f90ed04a6049428d89a7272a1bfc2648d4126f242b4347944b0cd61be438184fd06de2a4c5758bcd159913f6025836f15262b7c5e68aca899311541299375024a0dbc9ba851b01fe115402a94a5022256a486582df31124b8c4ac80d707d20a7c20c42df867e5ab49ba939501fe115487682df13060a7402a825325c61cb428d881d066e00c4a5281110f2611b222ad2e30e5a207407f92b72d5a269c22a806902860cdc7ae95a9066e050c7be8f890c262d2a22ac33f25c61cccb5692b726ea0bdc98384548883545454c40ff81fe0d0c2649375256e4e5427892ab13465bcc22492e30e66440c27e866d24565fa4856844089fb132407f96c125c513c601684be81ff13249ca92b70a3603fc25f92be81ff13244d392b708924dd495580ff2de513463aa871889934adc20d84c90b3a12fc2a0851b24d2656c01744bf8d02183425f44c98d02106c28d926922064adcc4382c104be058a25fc2c1093512a69648b4a894b00bc75098aa89431d24942449b8ce6573c33b448786d22a4a236c96922ee256222ad0ad08d1114e22c9852889702d431783cc8287050c3294419b3ba188420c444181ee118221ecc690e6910ee388993c88675494aa34425a1424084b05854488473c3c1d444199ade062c76c441792b2438c4b4412bb1ce04ac4f6812d13ad104e02d917c86a3143c1a899f0834f10640d34411a1c62bd2201c03115250ff61f7803101ae04b41fc8129024a0ff4a928a2887fb5494aec8a2c87f314bcc6698d687df14fc4e084a513710fb628d9170816b02d476543cd9b063b1c76d43af80b22c421ccc3991686196c32b8b4102a22cfa1ccd6491682195459f870d07325c2c4b94399ae1e2c9211cc2fb04724fba1c8c1b5173e08cc33f90a332de19ca1bac33720c906560fd84cf0329089e3a48226866f00c41c8432f95a255da189c3d322ee0c8c129985705e10c2e2da873e860f4da43968722840b1d0c10240e183f20382176c6811775047607d811c85d704541ba42e991d20f32032c02900c9005e353801685cf1c4422942ddaa1628da165c32109510aee33d8f6a84e3293413842b7a9665a7a15ad3690e5a2072158d829055e425a13dc253070d09ce886957684d3566c20396a506dd099e51883c4849f58fc40c963a849b146c571423daa660e649be85bb047a37a2117c687066e0aecbf4422984ae0ca416e836f03aa54ba113c67b0dfa17fc3f894b7174907a6bb787332b5d045e08b81e884073afc8188dbd1cc241e41018fae821f043c29e42058e8a052a101c1d52ae508064b28917111507f6c8d83688347068c52e41f58bfe607a0edd64703b5078e4f3836e83930ddcab541c7afa6188a0dec1bd0dfa367a0dec5c1037a4a2c35186c52d3248020dec5c1037a071c2cd94c1037e2fec90041c78e8e3b5c27e86a33149070e1e083e6837b17fcabb85c129b6271ca05898e83573644bc841a3902a2d2a0d0c44f0e22614ccdb419d80622a620c8d4812cfd061e4b2986c82f32d5432a8b4a825704ac0948a8e82d7089ca5d85e482b709bc0f44149a596262c95241178bfe191c133827b31ee1204017410f880e4b2a084c109122e234c56d410982125af456d410982122b4c88189630ada1c7430798af2ec104260878adb256e042488180228213667c084410f821255dc2fe89a71f7a1c442119346821318943898ae10e0e035c38c40f3809e044c0f0815881df16b405381ed07160cfc6bb946e81d300b4010827e81af5d8449240cb81420bca05bc5a52c0502d67618d74815316942d3806880c729ec847909080872d446b3804280b7138426b845e809b1c1c56c40439e6e40fa00ccd671ef5002e0c98960800b033c18a98d280033d8c00580191fca176c079805b1fc6131c0028e8b00023f7c02183ef090e13b43fb87db30563f9a000c0631fc200640658e2900163f942ed81fb000a3a2c00084591fce362c026824d23c5018e00c80cb1c52002c7f285db01e607ec02d8fe3030e00041f880631fbe3f9c45987e722c21ea43fb80d720ed018e02d8fe307e2002c00c8fe50bb603cc263848709da1fdc8b088b280333f9c02d8fe3011200647ef800b098e07ec03180b51b160014745853507de061c22d8c4b1fc1018e05b80631b16001474580191fbe010c005818700e21d8c3ec8fe70bb24f62031c05b1fc600647ef83ef00160014745818708b63f84c2e8fe680333f9c00c800b03f6001474585d90a86013601a91ef22f648da00cc0051d1607340ea929d1c51002e02d8fe3000a3a2c7f48fe7001613147f080191b1600d48f7875d229a15540fe401980b63f8c00584c51fc212f4087400b80163fb400c8fdd03f23f9c7f4805b1fc602240028e8b0002018c6c5803501d647bc08b875f0ec60bfca7d876b0f523f6497680ef009a083471485dd1e5e0b847f281cf1cfe459c7ef406380163fb400c8fdd1fce3fa402d8fe3000a3a2c00080e900c602a417f94fb1fb2) (q (ReplayFast.packedGroup 6 0x7961198646805700acaa880a11366554405381e52aa20dee89285630df61c3ca878565176e036caa941e5814e13c405081b5274600ba015c3510e821cac0158157813a02840538bd5036206d416191b1032213c41198b2080570d4405081e50056182c240847d08020fec0e5838905c219b4ae9837b090244941fd840102ad0e2606c87410e561beccef81ad0e1a2e3495141e586a255443a0872b03ca0284053838930fe0e641ae802f0ac6449424d90a52a210e6604e80a7097e3c940d9847f290242e21c4c1e501421bec16082e10cde00bc852811f0df21c341bdc71f2bad0dd69be88ca86a3079437d8066801b02cc0068083010e352471987831c5d0aee15d976d11790cd6c0482ef8d020b0c50c42bb85de0aec865890b26ae24ca177d0cb12250aee86582ba85bb022404192951c550aee01882bb10d2244c16e82e911ea2224177932f12590bbe0dc85a1010a022404180870e921944b2186eb192e327462484db084619b407c80fb2ab10b7601882dd11310aee15d82df8062226215dc08501060b7c43e933b1202077415d998a85bf586c48089130112020c6f0892d265a23d404280870136465446642dda90a233215dc4070112020c043938f123e58ec21888f483b30b0c340884d157e65bc33a417d82fa0764a5882bb02a20b741e3817d03b252c415d815105ba196c52242dd968a2cbc4e58b568577076459f967526e62ca20ecc91700460064c5794b114b105f6091802302fa0064527417d82fa048c0ec82bb29622f1215dc12326b252c45d3422f8b4224f4804835c83b305440be8123006207641e3934f0cb62a0a0eccabd175a59c42b3899d330a5b220d0c65b033905f60918b1680f30fe403c40238246008c0d0817d0c1e52c40ec822f220627142b699510e3908bec57817c83b352c40be81a118121724606865b315a100a0d0c04b03b206845768031314e2a2a0ecc917034205f4018934f03b22bd42b6910312d107669a795ab29be1764c538a928343245c0be81a1005a09320d0c17d0342054c0a08ea112a2228c119961d0a424d0c19093f2834354940bec1d902fa048c32d98ad0062068454941d982a2048c11794b1290600c40ec909d2ff20e62117c12304ae00c40ecca930342195ccc041a1878e22a20bec0311532095ccc7909c814716b433f8d930972028c449417b9d4212b20b9cadd158e63741c04163877e0f9a0a5c88f00810456995885481e71044549406394162dec1108bb4807f0dec0bd4019803203fccdb80290342046c01f842d0dfe67ca00cc031007e10b420380ff0dfe018c00c80f300962d440a5816326d204940ac81150226280c9b195df0881058e031801901e6012c5a8803f0856101c0b987330032052c01f842d256e058c84c833f2c5905ce12984a8829700642508019007e00c403180f300960cfc5a8851b2e8e049420394750caa0bbc22040f3803200fc20d92b701e6093425f825f066903ce00c85e7007e10ac0188063080e03fc95b80f30b3a29d46f08425245a11ac0be8c01177a208460a40f38032179c01f842d083603fc95b851b01e60b0c51990a30dea1bb41e083ad2f9e5bf2079c03f085603fc4ba803f085600c400c85e70d02018c20d92b70a361bfc079806902fa280c3a48d4126f24a342a0835108ba31140b9884681e73004516821d15ba28b45fa8b710296076205ad1af05ed006600c822f01e602d2117c01900c603cc48b822f16a103ce3408d9d1f7a00c401f842d083603fc95b8141046609341608f25097e19dc26e90b9298203cc915422f9f7a00c407f803f085a05640898917022a168c20386ff1baa4d8caef82dc816b00647de803101fe00fc21681590226045421580630b461bfc6ea9363016a05f6cb384d0816b2b744de8a2d11762dc200cc06301fe0cdc01f842d083610ac95b80b5003205f450082bb1d4228c4067822e8577379c8a5417d807e10b420d92b70a361bfc2d59747049a050415d91c9097d006605a8063256e0dd400c84f10499006603180b505be0dd401f80ff066e10b420d81431f0a0e242a08e750032050c750833708c63b3c0be897a871303fc19b803105be00fc216936902b204541c48019878a00621bac2df007e00c407f8337085a106c2ce938506ea29d40ac8143084a174408a9233273a00621bad3850b3a00fc21686ff049a05048e482bb8d0e0b0479282bb0d7e52d216fc687256e1bfc48b85ab049a0b0479286a509e21afca5a91ce816b018c37f80b505be245c2d5874d00cd0b7e05a8063007e101c5a895df16a902d603180ff007e10ac05a8b4a829704940949747145902d605a996717fe500c5fe40b5b2ce1c6c2b683ef0e31018e018803f085a106c215840701fe146c37f90cb0e1e4f14390881d0e561cb49b4812522e2115c22c80b5005224ac12f942f05ea0bc40f08323094a105c0a592cf00c60b7c54c8a952bbe2a5a16fc36b2d965df2031c06306d60d5c576406395262ab4511806282970f1420c86791bce2be40a586552d962c3205ac0ff007e106c216803121964f1440e872d26d21c3c28d91710e4a116422681250e561c8495b86ff1dd600bc13092d102265e0cc6382df245a19a4337816304a60a4405a846c85bf174c06c828d0d56105c05ac3c5083219e457c814b2b22087422540938c5e02d201fc03126ea) (ReplayFast.packedGroup 6 0x20c42d809b110d0076015809d003a01ac05f8b250022021404181dd024a0ad205fd35112090276bbd801d013a241c00e868100221d0c37d8067016e168c477938311f1027604e80850112020c2bf84910b6213942f6409d810a0224992868100221d0c37d8067016e168c476406b803a000c431808501124c9400c8860805700740018085011200ac435935510c500ae15d802b265623aa015d32b003a0aec042808926aa235a00ec01d00d600aa04dd33b11a901ae035801d057623ac995891506ce004444480ba80d70074001886a805700c444e401d80221bec00182bb005601ac471809d0b3e026c23d8523245a4d6c5a9811f0b6200a400e99f3299222d204ec02b057601ac4718399013901ae15d80030056216c34080110df6021404187412a4201ac46a88d127062374ac382792676221a015c09d265600aa05ec2c30d024d8c99885870762515c33a402b813a000c04480830056026c42e80bd265a219a05ed6490021027634080110df60aec04e88db0e865d6a04ec6810022000c04e809b022e02ec478890f10ca0214044808309260774203840d024a237c59240bb8b36580a04ec6810022000c05f885915ea1d0c2cd9439110a0214041933b118e077409293848057000c15d8085010e21649be885a802300ac0018869010a020c0ee8125270a0042015c00310d20aec47380850106242c995891303ba04949a88fbd12010046480933b05bd000e45e82bb278a02f404e80110df6229c001870f071e4d4459285ab0a365ab49b4902122e205041f9817a8007000c015809d0062229c0428089017622243a092e926ae0d4205ec09d114e00ac0018083010e47b405d8875267a244205dc083010e4d5c43f933d125d02d60968b24813b00c4008800305d200ac455888930c20274438932f10f102ce0dc85c30a3a212456b91c92465027644498610106021c99e88b88057004446d802b11ae0ba446880311112618499788e28057236c042808926aa23aa012d485113d0046460889f017e2282006c49d2711000e04e802b001a38140418089010e38c400880031c925ecc910400381120034041802b0166396c0018011004a395c39b80bc816702740018011005600347029125004a0224041924d1c92157404480831c0a44946f980871c6202ccb24917c816702cc0608089010618ac32287b91c5502760018011005600340128681010602240438e311c0a036c0e5812127a21bec04e866b2ba102767029125219a19c2006c0250022000c00680dd01b613741e4809d08ea0dea006c0250022000c015800d27ee02ec43d946f208a06bc05a40bb86f64fda05ac47925190276012802b010a020c7048e0b1c021cdc460400d8cda02d42d6954d1e4a0044001802b2db2027400640b580065f142b195db004b000c015870f004a036c10682111c0a52fc54440258006004401589890e1e1bec70293d105661be42e980830112138c26f86051cb6394445a862d1cb1004601580110586602457493f680235ffc16193f703624112001cbd50032000a006c8cf290a2272001c031000600ac34685a127260224041808708f651dc238945b1c620c6c5d990c90bd5000e2d09393005602140418087073a00440018dfd2fe63804006932f0801003649783b51195000e044800d0056020c0d980871c624d2c72480031c310046042808701762452001c5a127260e741e881b7003200ac001800daaa20032001c5230b4207c404480830b2238fc71b82a11a9e02240418e19010e38c415e8f6905821a042d08003002200bc0128145068248fa008c0210c1666ec58d40038022000c06080890106015c119802f027e0fcc3158e51088a1fac3b391ef1ca90036291870f036e06cc00c85a1272600ac37d81cd01065e9424080b5239e0dd417682bd28e64fd48849931001a001a05ad7a5090216845fd852300561a040db8019016a08f41608341045d08f617a827703e102d6bbf84810d0216849c986fb03e205141ae80b505823c9485c823d05e90dd634080890106021ca4083751c6219ac34f43758d0211fc33690b905e509de9f4837704ed08f638691088057029c042808900561d04343928530c208f4b0c862706ea23c49aa88ee86eb0dd40428089071224149928b24871302240419357270223e21bac085121e241ca1b88fa86a34c94481423d80561a1cc30823d017b02f448a423d80561a1cc30809d817a0d42015c0a7010a021c1ba8389013a00ac05e80bb11b5027611e8914805700ac04e80a11156021404393630d022afc1618363272e677c79883ab18fe3c842ed8f34871302140448911125e4d54484437580560e242d083bf07f224bc4718085010e2f541ba43f9814e02140438bd5073a0fe42018f311e8e0b8c17083192ff624f2201c085010e13a447b937d11890fe605383f909d2100647b83b511890fe60428089010e3d2c79882e10cda3ce47a986b11ea10efe9cb922c873b021404388c3232a00c44434399a65e23421c4cbd5122a0d4646d8085010e02ee9be8af480570d44395802b017606cc0db809d014208cc338867705824bb41ae423da65e23da05fc085010e4df205dc2cd071202ec05ec085010e02f446b890d26fa232205ec0850112021c9aa8581073a233a05dc0b3017602f405f808511b62454482823d15e90e2601580a1036a))))) (q (q (q (ReplayFast.packedGroup 6 0x1274829801f0cda3efc7fd92650eba04349f38fda820f01c426584c701820b342d88e39006619b47fd8e250216073408380b90222064c1bb920912c208fc7ed810d0ed2024424285632f9e5582086d143224d042e96981079d3a3ddc081c185002901c608183cf020e127403841078cda0f3c08382cf021601c60388e4b07a23872085c2cd01f6414c91c8f611f91041e71980fb2472388a081c4cb098e030433680b9018a19a4005c1030ac6115c0458e2505a240349ca93130eba1e5c0838e990222002a083c5770b163cccbe78177002a3dc2081c08b1c4a0b440198485092e18ec80693130ebe1dac04881cd2bde4b4c79981d31d31030683f902b0182394c168866d201d0306166800d00a219b47e582cf201d02fe0e6811c816300ec26384cb09823c6c84083cf0aa242142ac905f205e34bc7d383d120e60c8491d820f07863adc1c997070eba1e5c91a8f4f07425262038c32125c100ee16683cf0496130478d83cf09820b3412584c7210a417c18a80b909760a6c7e7803b06a603e472e82d30cda404a01dc29b1f9e00dc7d386c3240220741078209066e41cc7a7866d02ee064c80980711d6e0e543ae87972469005600180bf03f6075407297070ec61ea411585db0ebe1daca9398310eca20343ab912f0eba20ac01d806f0ec202c40998137002a004c086810b28ba1aec12e810307a60c948db84cb0b6e450c14080c0820707ec03785db0d76450c02e92f705ae52bc26585b7224e030606081030e36198431c41038dae1c1c3308636818319742fd871d0e161b8a058c1fb03aa0394b8387630f5208ac2ed80b1018202fc3af876b2a4e60c489787af0eba1f4c415803b00de1d8402e810707a6045408182d3060a52bc8bb85b70779040e56282d704aa040a08ac5db091e13dc1849033052a3fd2081c103002a049c20a41038006040c09a4107800603940ea803b05aa0c94083836909ee049c1ac848f020710243a740c1800607ec0ea80e52e0e1d8c3d4822b0bb61d7c3b59527306244bc3ae882b007601bc02e806d011616c4060832305aa0b44ab98329064a46dc27b84bb0b663bbc083839b091e1034204810302664f341ac83688207101c082812702060454711866d20e1045619081151e66082c965973700622b6a08ac321022a19b47a6411584160e8ca06973712d2072cb728aa28207040c7a78f952442404a083c135026e042c1b440c183f6075407297070ec61ea411585db016200ec0ea81fb00de20acb8380e50ec61ea411583d30bb660c41e7875d059a0304125810706120a547f84107859a092c02e80e509ee4214336901305a60a6c7e740c1820e07ec0ea80e52e0e1d8c3d4875f0ed6549c24298310eba45348bf803b00de1d84415808b0182045406384cb098e54d47968ffb1c4a40ac77b902d023219a42b1858f19de156437c90d727ce0dc41b28fdb072608ec15c411587620174a578e22820f000c0fd81d501ca5c1c3b187a904561d743cb803b00de48d4a0883b30b6646da060c1d52e0e1d8c3d4983101ca1d7402e80c1061213dc336902c81830754b8387630f5260c408384cb018240aa083c1d52e0e1d8c3d498310eba1f84060902b1fb619b484c902d0c56599a060d0a71fb502fe00181fb03aa5c1c01d806f0ec201742678195020e4752058c0b103f60754415803b00de030405f4107861a0f4a060c2cd2e0e07543b187a930620c941e7901f07a6092c1869066817f000c05881fb03aa0394b8387630f5260c43ae803b00de0f3c41582cd00ba022c8db84f7099e4164833824b0cda5f7a058c1fb03aa0394b8387630f5208ac2ec905e813b0fbc2029955095609c204dc2e517a50226549977d090d021e18890992c39021626a885e81070f040d881c303d607b4c229415075501aea2689eb2b6100ae34181b90b8617fc0e387f1020d009655d89e3011a291a00ec3cd0302062c6b840038056009400e80031162056c9bd886e800700ac001948d118100ae00188b9005622c40be94b10c8222d2015c8b9000606f445588c1269e159c46988a4803b01ac00188a10096248c450802b00d60074001804b120e19ec9bc8bab0d1e53d4487402b8056000c450806b0096246a035c02b11720074450927731025decabb92cb0d7a42cc22b9167116a61dc16e402b8006228402588b1000600ac38c8659116a19f437e86051b0a1c4422797768057000c38288c0803b007445c8003005657cc45a402b80060094450804b0a461c44015901d2aee17f413a92910c02508c14880890106170c24080b11c7d00ae00189232ca25b44111402580620094441401d914259744508003009622c4bbd85ff044e1bf434187490e6a0214041808710820074b3d802b0936161c6fe402b803a19b4c40401d844e2104abb85ff0d063db433888b530ee0b74c8892768023057437f989a8007000c15d8011107a00c4443808300d604a421f40118062000c015806b00220214041838f03ba04941834003803a000c04d803110d9026e035801d0006026c99588748137000c035801d010a020c04d88330436027204dd1fd0021000e0418087267a0044001809b017e372448840bfa65601aa001c09b00d6000c99588428007026c0188003017e045454940bf80d6086c0428083013b04a40eb409ba78a0042035c00310ad00ae00182bb010a) (ReplayFast.packedGroup 6 0x1c6a0e9d8c302f9072e08e82a1053a0d0c37e86fb034632f208ec1cb023a0d341a192630dfa1bfc38082a916fe4fa449a41cf99960a6c682411d869a0474362833b0a021b9c372872f0dd25cdc0b8855f0ac21744224985f0ce104761a7879102e207ccc4e872f0e5246ac37e86e50dd61bec37f86e92ece4d4c2af95a1337249cc08e8fbb1602326c61a8d0f190e2814cfb41cb852e0c4414a828d03965fd40979200839700a400f86ff0e02057c49a41c7857a5f5c91541c388d625fa0dbc3b5062506ce13d836e835f1954069419f8a2e16d444d4199abca5a5a073c0e705aa0caa0cac9e902622a2a0bdc2752aed056e1b098da80f305f4cb3871b0e2601e4608865917fd04ee0be8a6680f31c4c2b38078826f2a4c9478af4826b0cdc68241338dda1bc48d882c313be6024822412796e2095c55240d581aa4ce2090c38b30460204cbc411f8fe22e92004c3c500125efa08ec085041a24a208cc5ff31ee48ba070d3c5164902fe0fc82ff01c21ea405f4117896a03e43d98628822b220430a410d8dfe435c1d789bb0a8d042e3889455089e1824c38400380061f1a083c0032501040e001821e8193000cae440c5800644fa060c003238902fe00180c88177000c40d40b980061e3a058d4bd033225ea038c4e90d7655dc3478253056101be14690990492555202ad8b316a100ee29284492bb5005604695e28017131c26584bb059a16c401d80710162005400580b902020c54018824b00da413c680905922a648e41048a091f0a3d04334924900de3a941548111203601540f68e4302b205dc95640b98d8a0b3412583df053602e43988d29198e17bc336939719be0b4c62d40b984961b1418a8295071602e495190b90aa2594205cd7cf07be01b437780b9022a1264a1487e5144902e62ac907e809f1ca41f392628017131c26580c10016416481682cd0172013c72a82d51f9a09047d1803102063ad408881932411013e332866b01f6459c44a82091f463d349248eb50326013c9c48031022253e40af40b9859a4a9480882d1059e39547e6805120a619fc01887fa801702e4166800b19de19b466f87bf05a2331c0838c5a8017002c26584c7089e0302005c4cb098e0304334806f001605dc336806d01720b3422b92cb0ab246fc3b187a901760c84352810b02ee02e406297df0326080cb85884b0b6e08c47aa40bb82e2454cb9b813a80df0c7c32287c113a1002e334866d0996131c06085b100de002c71c8e252fbe3ddc0818e9902224b4c4b085ab33e901be166811d093a158cbe794ca801716c4bef800b00de125c72793130eba387405d97cf1c0d02ee7198e2524923a6491d92d31c960734961406f9c4a0b342b197cf1c0e558422b92cb018e3a649248e1c801702e4062800a802b02c4038803b098e132c26782cd0b62421c69d80bb210640cc00a811700de398c05f8fb080df0474902806e817f133c83384cb210612ec16682d102060b5480b8ec11fa60444086824123ad01be32f9396802b133c83385b1098e421c062817703263ec47608015006a398c05f806e822f419c7d88117023204447ac92491d81045e1fd82cd2f9e0cdc7ac870f0aa24924760901b22125d22085c107054d02ee26784cb2106133c03880b10b62131c8438d3b007612ec833810b053602ea08ac3df0932158c116942881773f4cabb80bb0e561ccc33f85ef285102ee84980bb06720f7c86984990c0e59142b140bb859a067c302866f08ae405c83e82d30c26398c5ca8b97093a4e5c32c856301762e62085c4cf097619ec364881d26f248041048fb11eb249247608193066d02c62678f1f098e3c642658f1300e212ec16680b1022a042c77b41158d8a42e2058c071017212ec2d8862b0c8a02c401a8eed00e61d748a1916b022902c678083fb059a3244736901b1bea02c477b82d1022b19b477940b1859a092c0b683df07b20a6c24c82150cda120c2c386630161031e4b083772e2902c6166894b049654646238c8080e300ec2608f1b098e132c26084cf20be4234842908107f615442ac80b1018e01c475b40c79a5e0b3408891091f9e19a437c92f906e603343369013059e0b4c8178e5d2d2a5be400794a280e313047d38035098202e406280c7030a4f2c037875d0ec607340e787d30f523d3c118954f00e24c0a058c4cb098242042ac85511a5e131c84284cf211a417c0bb819302e23e9c75b9499006a130405c80c5018e4f2c037875d0ec607340e787d30f523d3c11899172fb601c62db8393077641ca01dc4c1099e00ec846803b00e2132c267908320ce131c84483cf09760b3422b80b10222064c80d8e63021a3f4c16a82d32066405c080830f00620d4c3648e90821b0fec1bb93e924124e54120824527e502c626784c721120b3476080b1020e398c0818fb08163133c05c84cb2106115c83e803900e61d94406909300da3f4c30980b120660ca4167865d202e18ac9ff40b1899e3f4c05c84cb2106115c83e803900e61d748a19067018e0a54a898ff480e300ec2678f1e8077131c166803b016201c477b8f19021719b477982d1059e37d40838ee280e302c401d84c700e20b3482c866d2fbe5ec4083c051001901c6058803b098e01c4816810701f63e8c72a83d1020641c491d8eb4820f48e4b5c907080e3132c26380c101720b340388107001a)) (q (ReplayFast.packedGroup 6 0x1cbc38082f703e2649c03481f903ae32ec6288c6706fe009401e883483af04bc397800505ee039c3728203189a075ca5690988407015c0978069326e080637e86e50df61bfc38087d505aa20d4b9a94ad18c907e6397800505ee1bec37f8701198a33ac62c8c7105aa20d20f8c1d3000a07340e88cc519d6316493291a52449074639886fd0dfe0fd4cdc81f082db04bc073811d0e621bf437f816d18760fd4c608497337207c40e8411d863e04720b6c16d000a30c422b81f90e621ca410080fb29ba459c28980df039a0b342ea8c290bde380c1098c34840305b422b8c39025e30ac0028c31184607440e682932449074661580051862308c16a872f05ee1bf437f92230df61c04c938069106a30920b6c45718720fc4262812f185600146188485094e308ca8d87690fda11ba0b3c31f17650476373872f062e19ca073c12f02f1015e37286e900ae134c0b340579a723104073812f00ae00146798ccb01da00dc039875d0ebe45348a1876b24863364101831d19960014679872f048e047407d8cb705ee31749dc922503a2327a08ed2db2442324c20c9145193d015e097805708ae0474620800519e603b4039875f0eae1d748a6917f0c56039c39887290e5e025c50e8ccb000a33cc1d882ad054e42648ab923b19c208d464982cf05f646840c19145231e096202bcc41025e001439887290e5e33cc66584651a4e03b401b80971cce2874695805702d907e637286e902cf13542ad40e7825e332c0738d2703f2059c68941f988ca039e22780e7025e34f468982071882332c01b800519e60bfc07682011a4e115c0fc841304071f546704201899603020fcc005188233cc6658d131a7a34fc076803705fe081c26780c083c3187ca8d41d798461f5462741d3800a03b40718c5082f3001415340e7800a33cc620812f199603b40bc811d196e01cc3b287cf054e00146798d1307a20bfc375926d22aa039c67082cd18ba0c5c44780fb010a0ea208ec11d186e0114615417988ae04bc6658d131a4e059e6208037000a33cc17f87310dfa1ca437f872f196e07e40b384c51a5663041fa849718ba66e416d8a1c82cf31040028cf301da0302097c12f02ce0a4437286e700b2115c327816d0dce1cbc5ba867082cf1bf4373816703ae05e48d9875482f3059c0eb86fb03a62d4437e86fb02f1075e148812e83a71b9c8d941cb8c622d420e4c6fd0df6113c1f74167825e001439887290dfe1cbc2328d1d188233cc69c803903962874988875d0ebe45343b5816712c204440898c93193e060c8a24167871645340028cf30326324c1488cd9196e03b40bb952d1a2607dc37f8167228a041464f81c903c24eec0e68c5d25ba33820e5c0971a7105b637e86ff07ea125c21c412f82da001437e872f0e0230cc67c81d3047e3414c38845719f604bc3168d0703ae63040e541d79866001467180ed0dce1cbc67e867705c6314c0eac0331ccd04be67c845719f6001467180ed0e621bf439486ff0e5e1c04097993107ea33f45e1988f087a1facb03876702ee4982097c00519c603b467c8497025e50ec67e41d3800a0aaa0e7c2fd22664c420b6c16d000a1cc437e87290df61bfc397870119c630cc683830100720aac682823f0d6261e41669589137610f4680853517b22f940f8891682db05b42038464839719b417941ad89162ee20b6c0050e621bf4394872f0e020aac322823f02da314c6718c331a0a4c4c56a875f0ed6340429a843d13760b34915930d0cda33f20b6c23f0dfa1c04ac4825f27cd04d69d889e2825f33e42538c52823b00e401b8cc0801b011c006410186ae184207ec40d0701021e06d80d1050901e626a9270807b095cc67400580f2113c043800506960a5403c80fd23ba1cc437287290dd2075401e808322e60f9207ec6e50e5e1f12043c6e7236601e201ec7310dfa1ca437d86ff0e5e1c040ae81d6800b01e40a88087106e01e431586e7020200141a980fd01f2113c8d98295051e33fc6198c53197a33ec01e93f0800b1b9c3728004820320dc37386e5020205b4bdb8352810f01e4043811d041e084c2279538823b0ccc1e54087810e01e43738295236503766b3817d1bcd021e03c833319ee1bf437580872662074c6f340878df633dc37589971acd001606e800480f3047437e86fb0e02021c09780d703aa0ff41b786fd0df601e4043833f034504be04380790dfa1bec19f81a3039d021e08e86e70e5e021c68281cf0542310401b97d7025e42e45d984e109ba34cc6938ae71a5504be373811d0e5e01e404397d7035a073c68282a1188200dc10086fb16a234fc33881cb026a05dc682811d0e621b9c37287290e5e1ba48c080751a721d7404b914d143a064c649855f228a554464f408784021bec03c8b51023a1bf437286eb0dd2212c043829505360a84931812f2172080c82281710abe3eec2e8956d2f72334c3178d1484071bec5a886fd10961c0406b9735040618bc3488cb904ae3052101cccd04ae525a043c6fb16a21bac101975519ee359c04380010c5e18c46838cfb09c242e2101c6fb16a21b9c39780d901b642e4683862f15ca0002100c6e70e5e5f5cc6141d58102239409790d280f361cc373872f2fae630c37e86ff023a01e20e5c4d91a4e18d484c8cd8823b047415081cb2cea07520ebc2010879075668280812e86) (q (ReplayFast.packedGroup 6 0x1f3c01986ad01da016486a952d18f5016616680330a02001437e86ff0e020a9c5bf905318aa0b4404b8cdb18d613e4ab540578066001439787290d9a143c00586ad1a3233bc989876518fe1f3c68790d5196500f62aa800b8dd21b942ad86e50dd2157c01980050e5e1ca401a86cd08ae143c02c86ad2472002c6788d1b1a224c4c3b287cf21aa32d2005c0330d5a00d402c805d0a1e142c002872f0e521b3401e8ca900661ab401a805900ba143c28580050e5e1ca4366803d02ca081c03b803900ae33bc07682ff30f2002c0604057996e016401980050e5e1ca401a86cd0a02142c02e8ca50072081c0b286ad01da0bfc98980c10eca20343508091012e015a048c6fd0df61bfc0b799550b6e10a4330407788ae32aa01ec457000a03ac01e8ce71a32062c91c91bf1a12622c3b2403d800a00f4677931324721d94c458d0e807b001437f87010bb2062c0b0949d164a2a4c3b181cd02621ea401e807718ce0f4491c8c6a80ef1bfc380819302b9017602c803500661ab400287290e5e340c6718ca70a1e3404bc4845719f21b340b0876524721f3c86a8cf680b31b94374855f006a016461f8005186200cc37d86ff0e5e1c0404b8c2502225be49f48c2305ee30ac16a850b129901666198193324230fa02bcc61032631ea01ec1fb2f0900d6019800531c100ce0028057054e024407d838b007a63b437f809500661bf40b6807706520f4401a817d026a04ea01ac03d00660254048816d00ae03ec1c598ed0df600d41298077064e016400298d502ee46fc3ae805d0dfa040c600811d08ee086405d84e72ece31cc09c928c82071b9c37d812e80ef1bec58786ff0dfa05f40b34035812203ec1c5803d31da05dc04a80590066015c37e86ff00ee00d40be810302cf2e6c4a3934e820705f40b6832907a2040c09ac6fd0dd61ad435880c31a1a34d4540832104cd030e358911c806b05b412980350df60014c6a86fd02ce0b34061813502f22d2a09ac1250dfe1bf437d87011526025c110813502e505e6ac590e50d6a073c66a416db1d632c2061d1bf0eca1f3c37d86ff0e022c0c558832b0262030c17e81ff1945059e12986fb0dce0474097d58b23662d4208ec6fd0df61c5a081c6ff0dfa04ea07dc095000a00f402c98d50066015c07d803500e61d74153805d0dfa1bec129811d0d6a1acc65b8cd9030a0bf44bd810329ce520c4df411d8dfa1b9c37d8d3323660ff207dc095007a016401980570dfe1c0403b80fb196231cc69993e90222323c233817f039103ee39887290dfe1cbc38086b5196e287466c93e90222209c6494095807a1bec37e8b5501ce2d22048c00500ae0aaa02cc03d08d200f461e803300b21ad46204059806601dc02c8091184603ec02b8c2d05fa00f461e80f50dfa1bfc19687c90fa21dac3fe809504be047424284892446475c61d411d800a1cbc048803d187a00cc07a80771846016407d8057185a0bf419687c90ed61f443fe809505e660fc8d384bd188619b461d40958df61c0454c86fd0dfe486c5358a85090a0254b1984f281f71bf416682d117a630ba048cc41012200f461e98c1187612f403b803300ae30b417e80f50dfa1bfc35a983f065a12143e5993122c20fcc61c80c78c62623a048d8c100ee016437e872f0e020b343fd407780ae05e2019c03d000a33b461898d5018e1d8c3d480570066024403b81cd19c603ec37d80050dfa1b9c67991b307dd03ee002819319de320c7cf8ca480ef024401e800519da30c402b8ccf31aa00cc37f870102ba001467698d519c6064c6778c83194a54b40fb83d300ed02460028c67012e33ba019c0c70ebe1dac002803318ce0624677403382ee001437e86ff0e02581c0ae81cd01f6314401992970122339c24299b881f705dc37f8701000a5be40888ca502fe320a063c0050dfa1bfc380882d19ce49947938073237e32ec628803502ee319c67180c72c0e057405399b880af015c02940e78e52245cba5817c817f205c40987cb0ece0cc493083cf02ee0cda02bd6db007b04bc00282a7007a119422780538dce1cbc5779800807b015c0978457007a30fc05f80531a5102fe0028cef198e1bf437f872f07ea630424b81d133720bdc62d80690401014e01e8c3f000a33bc0978cc7006e4c443ae87e108ae348c073805707e24c8c9df862b02ce34ea01ec457000a05b401e805303ae03ac6524053825e074c22b94dd0dfa1bfc0299223007a05b4073811d01da02fc01b93111cce1d8c3d49923039a03ec37f87012fde05dc65699c73062342c45b8d24817f03b40e680fb00ba115c08e86ff0e02330c2628e67006a318cbf781771942498405f8763197e1ea445b98311991074e029803d02da04bc22b81d303ae07540e9872f000a0bdc37e86ff24461bec380803726221d7c3b58e6718ae0b5491281cd324e01a441a8c6e83af04bc00281d680a700f40b6812f08ae001424284a703a6014c0ebcce91ef232ea029c1d300a6075666181d51899014e01b93110eba1d7c3f6876b2a36315c26284ee807b05b40978005007a121424b84a7198a33ac0f08c58807b05b4097805708ae039c08e80050dfa1bfc01e80fb29ba630402981cd1a4233146758439006e4c441f5875d0ec61f843d493bf1a5a135c28980df0baa07cc91b8cae807b1bf437f922302da04bc22b80050df6) (ReplayFast.packedGroup 6 0x27fc02b8b892c662c0c4698917170d015e0278057006201945ad89ff15520d5c02d90e280cb017402b89ef16760884ad58af280bb00c4549804f00ae2bd45c28a1b294e2cea02dd44d024a04a45818985071e0c1a02bc9ef00ae2cc202cc3a707560d540d281db06d1015e0188a91009e2c1459b82212202597c1d88a5326620f5c1aa832303f9014e00190aa809f432c01c8b38808f04c41b6825301025a7c03281ba807300e4020804704de01a2023d367008100e602092cb2aee19f42ff8427083a094c24d82af0071010648b8b32807b00c4548403993de294cb1f8b14806b183401482c906c2056c31d961e806700c456f401394ae2c24194801300622a5401983b107520eac1aa82af06d621cc16c403396124fe452b401394ae004c013c0311529004e53481b9166606940e683290d5a1c1445683d32a5e4d3c1d883b9076e004c15782c905b2022c072802732ee57f42b385170b06041a013c5ab130e20fa009c3a707561bdc1aa81a503722ccc356863d06d60494ba39977334a441a006c3b5169d002e6f38a69169a1a040028b9715320c4c5b74005a23a1a3c32c80c307a6088c5ca40038dd21cbc37f86fb0e521b94398800b001a000c040800508b659ac0094005801a1b9cb69800b001a0014394872f0da2020401380030dfa1bec0198cf51a3e34d469f8d070d6a5d0c14f8c150c263332019c6ff0016003400287290e5e1b4404080030dfa1becc768405013a33cc3598d32804f002c00684592cd6000c39886e50e521bec37f872f0dd20204009c561012e009c63c8c6f143a5d0c0094003801a0014394872f0d9a000c006800b0dfa1b9c37286fb0dfe34e404080271a0231d414c864b07f9000e00680050e521cbc3668cb3001a34ec0028cef1a721ac4648805f0602002c07881f70066116422d8d191a5e130c064848d0006316a019cd39000a33bc0068d3b1a4659ac2668b6100a6335a009c62d16a100360058013053e003404b8d39006a004c0058039007a0a64019403d812e003201cc00d006a002c22d8459012e0014394872f0daa1bf437d8cef0072331a006c0350026002c00286fd0e521bec397800d053233bc6638d390066116c22c86d5007334bc68c86b50c263052019ccd71a721b9c37286fb1a46193c0e5400d8066003401c800b0e621c0437f868502b900e63978005001a0bdc01980350026002c39886fd0dce1ca437d86ff143a00f44a6829923f246ccb9a400d8df600d4019897b0026002c00286fd0dce1bfc39782990082016c02780570072318c633861304e247e460a91b30d6a104c8c08c7305e2003201cc00b008e1b9437f87012c0e0574c4180290072098202bc00b0e621ca437f872f143a009c65b81811925010600587310dca1ca437f872f0e02010450e9883004e114a027c00b0dfe31b40138cab03023222020c00b00260a6400287310dfa1b9c37287290df61bfc397845d08b21b5432785f5013900f60028c6318ce0b540034035806a004c005800500fe31fc040804e8073004c00580050fd2013a01ac013006a00e437f800b0dca1ba4019803d004e157a01cc041024a073401a86ff000a1bf43808057007201646778cb31a6e34bc07a81fb0982565c5928a93025a08ac3d587fd09da103459e405780161b94374912c8083002c37286e9225a004c02080350dfe1c0401c805700b234bcacb8b25152604c49a78a2680b31bfc29a8d171649015e020800b010200f663a86fd0dfe1c044709546807300e401e809718d9010600586ff0e02065c0ae403d80161b9437492108073001437e87290e5e33bc69795970daa34e435a80e717fd00d639887290bdd004e009800b01023404682800b000a1bf437286fb0dfe1c043748935310604442b0921708b6638404e40338102002a009d8ed00161b9c37286fb08b634146808cfb00260004327863116a20204ba14013863e471c490400b8026002c01980050e521cbcc70966309aa017436640138066004c37386e5006a193c35680050df61cbc01c8c3519ca342c66980ed05fa47e41558d130c622d440be80bf0cb900e6019872f000a47e439486eb007a0ea401c403d801600f401986e70e525544285931f318500f601e800b00660014394872f0daa1b34287831b010900f6373872f0ced00e61f38038806b00cc01a850f0016135400980050dca1ca439786e90ac20844c0580de80731bf437d80dc802700140098c310016137c01986ad0e521bec37f872f0daa1b348fc850f007a017461f8c27186a010461687cd02ee1edc3e590d51851004e00584df00661ab400287290e5e00f401a850f08ae1b3402b805d002634246738c8901da060c8df87650f9e43546554013807a00d422b8057000a016464181830016137c019850f0e5e1ca4366805d19ca00e403a875d229a450c0208ccf25ea004ca2c4041806a0014019872f0e521b3418f9737214e010202cc0390016137c01980350a1e001439787290d9a0174076805900e5017619096b280b31d943e780ed007a00d422b805700b201dc01986ad00ba0cb203bc033000a1cbc39486cd05fe0bec8538cda80bb00cc002872f0e521b3418f850f0016137c16680df001600cc3758fbb029501663e780330d5a016466990d5194501663e780ed007200cc35682fd32e20cc41e7805902ee060c9318c8480b3)))) (q (q (ReplayFast.packedGroup 6 0x4040a482af024609a416b83290329048eabb82532b62273a080c101000a19f40bd968b02466042080c17d000a55dc1298009006204020bec0050cfa05ecb45981126ce06f4cd0817c826b001409a957704a642740044135800a006c9658407037a55dc129867d2d1610742b585ff02f606040048135032e066c32c8242833727247ce96251471065e4e28f9d2c4a28d20c0caff001209cc002411593da093c589401b800a17fc33e81bd001255dc9b392cb04a6101c5288b13049e45dc4f68af1003605f2002c005004f008c5934005804e015c00299ad00462d3401380570b4e0014011801280bb169c58e976b09fe12dc025823324e6066a002c02700ae642c08a83c7022a008c02e8de71692008c0024115804601746f38057004e2a045cd990b27f2305a02ec0570e9646f4013805700ba528488f895504161a744ab405d804e015c1a583392eae0ffa02bc05700465d0202bc0232ca5009e02b80272691015e0048131004627ca02ac0812d99009e0048023004e04c44f940278012015c2b38023167a009c00484ff3326566a013c023004e15ac4ba4027804600c444593488013009cbbd803100ba2a4c004936700d2094c33e85ff022a4b2c203935900a90176004936700d2094c2ff867d022a1c1401881bd0e364b2c2038d85083a01542b58959024201740918039093609f4aee82c72516049434794e70b62509ccaf968482470704a60405d8e0a00c438c92cb080e2a6432c826302f601745688181258211ac24786af29ce44742d8965115f10026004811580622a72004c031151e009c004811502464d9c0becb6b0cfa5dec9658d8500ba06d41b189ad2739048e08a80270b8a05ec1ae82632aed009e01180268013642c01880092e5e256c091977b044d048e011934f006500260118009158200cc08ac03126b22a4a004d77b001104068bb81e2809719fc1fb835f114500262ff91850011008e02580190045012e091802302fa245c078804b13560452025c1230096008c48b817d02020764078814b00ca1bd4c04877114661bc42b187132962251432d97630e361194040993d0eb104060cb81bb10a6245c011817d01e2196c0d0976321c60404298871a8377245c011817d01e2183ccbb864c832f2bc42068877122e008c0be80f10cb62bea0c9c5a9265106165cf928c8153164401c40238326061401188f304ae02a44af836882e3558401c4023830a064c0b88022832706140c9865b14b5064e38c870514bd061648b990b02f905c60b88916830328fc5538a9f2aba2af20b8c1a1022a500447e40a982fa02a40b8865b111a21dc1e38407134e25f42b58b2e82e300c448b85a726d602a454c81710b4e4dacc568a5a82e32a64307875512f262bcb3881708153245c054910302fa169c9b5803102e305c43828a5103024d8454c41818c1e65dcc56417194de2b244798be68153245c0c08171015205f20b8c0310c1e1c4c0be8b1d0246064c32d936b030a2a64bb180390e36595409285352b424c2c0f581710116069488385b10bda509c272880f092a2ee20c9c52d022b00c43078114830b06e42e1815b02cd0606091860f0062094c296921b33a2196c0be85a726d64d4c54c905306de04949854009aaee00ac0044055956a276c1278a40805700ac02a41798c0a46ca08ac71d0e320f1c32686d70db62d3408a8a9c81ff03fc95b80690a3649a45e98253122e05e41b3827f021603a41229967256e0dbc26892a1024a4e1413e4179922e009a0b9c917161105be1d889e082db5a74af041679cd200ba094c74902510596a5c803882c316d42be969682ab631c55f93630ac61bdc378855a829706e42d082c317aa0eac0f48a7f1e1d04a6343812882872bac296812d2eb25672033c0a705863714bff8b9f04da0ccc7508a308007000c033413b80060b9a09cc003140504d60018850825f000c256401b8006006a094c003296d047e00199f2823b000cae5410780065caa081c00329fd03ee001928881eb000cbb940f18006552a073c0032f910396001984281bb000c1ee40c980061afa061c00331090306001971e817f000c85740bb8006445a04ec0030e69025e00186f8812b2bac1ab8b7881230cdc0a18f86810b167c01c4075a33e0b3c1cb40138006004c6ea8b48807b000cbba40398072432c5828031007a2a42032c2c30d020e9cb0e8521064209aa027c68d1572602499a81c70d5500f601e897100ca089403a80392a5e013a032c065166101d60328b3114a60064591971112e101969e28038807b5c3401ccb3b007a00e40328075059a0154599407786462ea203ac00300ca2ce401e803900ea552c03b8beb00324d645e54077aef601d6032803d00720154539406580062ce401e803902aa05f201ecb3716722f3c59c803d0cb62cca01ecb372aee094c59c803d2ef62cec382871922ee2bcc33e8b39167600e496595772d16094c9b3842f02920ec415780c305ae294a02ec5ff2aee62dc19792cb04c6099202dc257271901562ff811e80831a3c3488054807300e40204057ab6601a2020c0411671013eb248b3680834f14027964900822fbc0278a1b02a22fb402b94b117d5015e33d85ff2aee536c8c28253080e2ebc12795a714e1010659c8041009e07d459d8705007a015c9b98a0e80af58cc591404f80ba019402780311552) (q (ReplayFast.packedGroup 6 0x14e00c805280fb58e41284035806a029424f802f0326044c03e405385861a1cb1a80d90586014c1d881191e8a080c10a85f904a602f41008618817b08547a282030e1217e412986190e7a1cec0fc85b10d1e59b499a80390dea182c05e962b251904a61b480b282070d8c31f40d9801629f41618b9f00162a3428083ad068665bc3674089964a2c0c880800c80a70d0c029868732161d1c08182cb0a221b52029c3430e8e014c1618b46801700c410c80d9057a128c06d8447068e1d2400583e7058a4b6c84c8d4125060a9a005c0d904a60b0cbbd821517565974b9782090252022410f8de103e60dbc0e8800b0341087e5d581292cba04e400c85ae8253111c101804d2e5e082434383470e92036415e95a517560b8c12982c3094204a41f3828300720ec40928089044615a40d090e301d1036610c8139068e1d24343922b24aa087c06c80db24a65fa41f481e707ce4b6c1c5829f108e0822111d6970166596c08a421f843204e43438c4512ba207cada86750c1604a42d684fb090508661a387490d0e62fa002c00519b908560028b4a828700140a14095800a0252048c005012101060028040824f0014093420b800a5cd2012c005004902c600280b0841300144bd4063800a018a0d1c0050345010e0028042830f00140c34207800a2b0a101c00516a108060028a1483ff0014ba741fd800a56e20fdc00531b907e6002842883ef00141c241f3800a25920f8c0051acd07a60028b8083c7001433041e1800a15ca0edc00516c507660028b9083af00145d041d5800a2c7a0e9c00514c907460028aba839f00145bd41cb800a2ed20e4c0051415071e00289d2838b001455841c1800a2a920ddc005153506860028ac6833700145874197800a2cb20cac00514d906060028a8482fb001453c417b800a298a0b9c005150d05be0028c0a82c700145a14155800a2e8a0a5c005184105260028bc8826b00145bc4123800a303a090c00516b104560028be8821300145b24101800a298207fc00516ed03f60028afc81d300145b440b3800a2baa04dc00514b901a60028b5480cb0014503405d800a27f202bc005147500ce0028a46804700144f14013800a27e2006c005142d002e2b480fc8013114423997ea800b00240059901000900260048013000a00c4011800d256e27cc52b8b3d16322a540468b8f01fe25d2005c00d000a4adc009806904a60024005802302e627cc5a48a57330e2c62013d57b0071006e28e80388027001400c800d001600140118013003600cc01c81150e0a009c5c5816f2d2d00ce00580b30009009e006802300262cf4002801b02de43ba00dc00b001a008c009801b15ea2d7c5b98de721dd006e002800d002616ac00295fb0046002c0188aa115262aac01994cd269d004ec858013000a008c018800d0036009c55081090066008c018955d1485009e002800d0046004ca9f96168037002c002802316be54fc01180310016438c55540138016008c0068b09001a00142d5936b0046006c009802706522a02013c00d0046305a009c00b004600142d58012803700140b783d280170034002801b143e03fc002801900360d340058749000a287c0b1968f00d200c450880270062002c002801b2d1e287c03480e9069a1d245e990a30782249a013c9930009006e00480310046006c00292b700d2094c02e8a690e2a1344013836f0216670a013c005256e008c00d8027006201a4129805714d200e45498109148600cc55b89dd29ea1ac48dc405d80464d3c84e803280af001495b80692cfa00c49c280ff1419009e018801b000a4adc0348b7f01d2002c3a585a3013a152c04d827f2146056c25983c1084a29d40e2401b801666b400295cd004600c400d95830046006c013812508665d02013c0232e8a5a2200dc0231679002e002800b0c4a168c3a592b7001200c47de94ab204647c4c5094050b96434c4a9806904fe08fc506838b2225002e005800d91a60012005c023167a002c0118b4d0e0a1c6c2b686bd07c625d2005c02300622a5400292b700462d3457b87050e3245dc31e8253315e01a2004c019000b0014bbd800b004625d40049671004d002e002977b000a0034040801b00ae5aec2d3805d04da171c005814b00ca2c740ec8ea111fe13743b88a2a80bb001400680572d76006c02e800b800a00c4011800a80bb1a0402e814b1b8a055c0aa401b801a001400489d504a645dc080400d804627cc00d800d000a275412995b10011003600d800d000a002401189f32d76594cb11400d80360454002800900462c245a489f3010258cc59e83c7001a18f4b6d8af70c0a514cccb90b30c8d04560118b4c8203001419f838b07c20ec41f4972f32fa008c07789d504da04045b98b6f223e45d4af8851330ce2db2080cb1d04660cd200dc0052ef6009a002c0052aee094c0048101213a0014abb8253001245dc5788a5104ea098c9658407003617fc33e995926ce10747ce811482030014abb82532596101c004917706d20dbc37081310a6e0014abb827504c64b2c00d856732b22bd44a189f080370014965810100122dacabb85ff003600c420e8121025609a2080c005026a006c08081230e0a4dc40de89790cfa05ecb45884f3021048e080801b00120014abb8253037a56c44fb4101800a55dc12985ff00360024018936702fa) (ReplayFast.packedGroup 6 0x6e00185a7003608540ad80d10dee0d541ad8ae3032e145c06f966f024a07aa06dc0030b4e006c10a846b01b6056c06886f706aa0d6c06e8ae3032d037628b80dd01bf074405e836881bb1034b3794490925036e235801b034a036c992819681b700c407a81a508d6169c9b5801b017e08542c0857f0a2a16c4b9d81c52416034a06bc02f0592677c33b84dd1075034e54c820301ae034a068c3a9075a0c6406880f501b63eec1e540db800617b42d394d081a3000c39585a703da39a4a02401b8b4e000c0dc800f02de056c06883ad0036199c0f7824f324a08c4c09802f028a5bea068c1b902b6169c0b7836302cd0306203840d134e065a05fc003013502b6abb8214803706e400d8ad70b5606e40b7815b2b1e07aa051c04b032d01beb48841f1dd625441c8815a8097000c04d802780de095c072872b001e009c1d88121271a0dbc29a804b033e13fc0b1409f8bee1b5c4d4406f84ae0754206938c804f003c090806f004e058a037d90b27f201a2030c001032e058c120800f288608241c58a0907620484013c5b528e20c2c0e193d4802f16b400b802701820002013c163000602fc3a6802b042a005c1208027013602fc3a68121000600ac10a800f2dfe082498b815b04ba182c7ce40278006003c0ca81152e020d5436d893f0751005e0b181b5034a00c40078017022a145c0a18581041211ac25b82330cee0b2419e8f9c802f065cb74800f8372009a004c0090c5613d435c80098e76052a000c003035a056c00080d1001e07ac7349479002e0a3403083a9075a037407d806f163a3e741198009084207bc152406f802e46b403786ed03a604fc2ae406f9c5a005c10180db012e647422681aa80c31bdc0d38ea0801f0344001847528f10006001802703da39a40009397001e027c07b883b07f60fd4230400f82b6003c056842306c6028a000c0031cd207b4013800104aa03341e08211015a018445181f9230100060f58e6903da056c06f80cd01f203dc0d880fb1c5a06b4c7f839f1cd207ac0ad812f02222c74104811f040649d40378f07000218bc7ab412f825e08cc8c086710c860aaa0d8c1ed03d639a406f80f9019a056c1d483e10dea0d8c97c813b2301037e00181ad01be02b42118f0f19161bd41b18ea12302072cbcb815e804f08bc04e81ad004e0924105824f09c60de20d6c2c7075a0eac37a98e8804f08bc0b7815b03da07ac73490751d4200bc1d6802702222c741628213041203dc1ed879282df08ec123824e82c3108421a907482af05ec0eb971b038903c60b7817d2e362a4a065c21504060a8c9c781ad2c9901060dc94be8007000c01e8041036206d407893bb0d025d5490680ca81e34cc4001835b03760d54020803d01e258c434081571b89010610c80030082000c2d38e6902c2090c01e939d24661bc44c6416182c2036c10794bf0a6620ec55f42438006169c37b83ad057e090c9cd8e691c59090e37b8003007a4e720b0c0030b4e09640018041807a631a001c041045e06e41618abf00060eac124805305de1d32020c12102c20104161936307561bd41d88053266a05bc347830a808304840b0868105860eac02083b10616058a0b0c163024206940b098150d1e32520b0c121034a0ec40b04241806206ea10cc2c30755032e06588fe841b090412180de841706e4117825083bb15a4ace41d381b6034459a4187aa1a02320c0c1d32a0a074208bc1812a0a2a62046c74b237a077408b80332eda035410584e523e6023404d81d506de4edc1299621034502360ee8033011a5db4018874b004a47c40c3420b811a17b20eec08d2409045ebb68012806700c4bb681bb00660354057c36f3236045a046d76d006206ecbb680330b6203543a5812129ee0ec41f3403380625db406a874b06460cfc1a58339332a0234134820b006608340578023004a061c16c82af03ba069410c943307560e540e04219842612c2106c34b04320834130426980625db4a15808d067e66541a5820b243e02bc135420b867e5db406a817986de094cabb81a2811b0a540bc808c822f03641b5408d867e5db41058269022e023404d426b804a061a08bc74b0d12109c41490f722dd0236bb681d5067e09a410581172eda00c431280f5030e023400942698cfa082ebb6833f069a0c8c018821504060354134820b2a0a035a134c267042a09a40b9971b029509a610a82a32dc20602133c0b32dc22a62132c0b30262015a06ac03101aa54fc092976d00aa07ca11ec23d2335035606a920484c3172c86940d58e96035409285a703d600f498597cf2eda0824bab9069108d097e8bb80e88023004415a417f900a105a054c22d0151007600e83cd1e3e05fc6df425d935251c4384846b1eda080a12cc227007109562bb85d28073164c01c42518b2a00e2127c5970071092e23d8038849311fc01c41bf837e00e2123c481007109162c380388487173c01c42418ba200e211ec5c5007106e60dc8038847714a401c42318a5600e2117c5a1007108b62ce80388457166c01c42278a4600e2037c31d00dd088e1238286843f59240cb4219807a25520fcc71116b9072e28f90fe8277480c09d41a78c16069a061c0c325190726384820282db13d489c8a9280c707440e581c9039e018c0b64193836e017208cc1c7044205ea06cc35701f902f60e8825703a5))) (q (ReplayFast.packedGroup 6 0x12ba019c38b011900a604d802904820dbc1298257015900ae8988214805309040088206804f099408a4025845608f200ed97d0065006619f80ae802300740fa801102a20072008c0110406085400c8031005600940dd8029004e05ca014c011003a4adc02680310376010c0f880290b621ce4347867b00961cb411696c1010e48041088fbb0dea26dca624029803a004401892b7009a06ec02181f10762146cc34816300961ccc396822d0b6a024439c926901021a3c0148f1d0d964afcc2490b68097004400c821525c6101cb26809a8087004410a8019003a013428d873d0e7616c4347986902c619ecb4b822d02e202a4971902126d206940898db9080e463ccef964d05920402012c01100560064018801d256e0f8c0468749069a082404d804303a22a4c0118025043a077c092936907061cccb1393b6808700440138214805700742d581390a365d1c0a096ad08362b3c0088215003200c4881802f001216ac19b81f100560c8c04d83d32e760712015c1f1078a00ac11f804308b20aaa015c1a31f81007600c80110096269c3128407042a007410180310055007628d801d0f7604f4c57804b06fa408c22787110b461824925404b80961c44227806108560ada030c01d0a36012c3dd814f315e485c874814d25a2482c00c92b730ce042c03c81468097234c018801100320854101801d024a4adc07881170406085427a81811b861a440b982a301650076008801926ee4dd410a840700620074101802b8bf21864aef81fe803b4da4116851b1f7a485c9058211123201e412a4011856a1c3cb859649003200c45ce870f0a3620741f687bb0e561cb4226810d25c6408422c801102820934a1880bb054e42e4cef4011a19600c438783ed103a1cb4971986f08b2146c8108b9d0032043422687bb256e5924092801102b2411cc54892b0dea044c0158837052a5d5485c939d082e106400e8679040a2be4ac8821d012500ae153909922ae47ac0bf402784ae253a000c0090cfa000200dc05d026203a200bc121045e006c399800103e21cf40e4873d0db2005a00dc0310b4e08bc00d85b50e66000457a81d9076a2a4c09b83d3062645dc167817c803716c42d3822f0e6600042d585ad0292048c0aa81150a2e00c400d821528ba17640f883d48037169c09185ab022a08bc059873300020254a2182090252094c6c293650c45005e399857b03861cfa000c01701ea003c00080091386018200bc19b001e01a400485ff017e0ca4abb825304ea098c16b82af020619dc78a92ca801f000c01580088003002400082532665000601892b70012005c07a85ab086e000400785ff036a16ac28d88453006035a00bd2e9001210dc3a68fbd024a0dbc0dd4009804e00240a99524801300c404b800f017e08540cb801b0012005c30c82570481005e36f809f00dd00260cb8031002e002410a81fb081a012c0e74097806202fc10a8009002e009c00f80030cf6093404b8711089e032c1aa80a2804f009c30280c1023a0a248d940cb8c0a193c324828b0cca5872060c3550062000c0138017017e0854051c0d301bd01be05982570251009e018802704a6085410185f9002e000c13f815b037200a4ac586190e6619ec20392e303ed009e1018017042a00c4037867b001e00a406081970a2e028c3849463003650dc1aa81988037006c0048215017e07640138a928147002410a80b301460552014c029005a183406b40c1842a02fc0dd891d2e7901be0048031018201bc11189308183006c00b8009042a02fc001874d25d2025a037c003001200c4101801b002e02fc10a8733018224740ab80f10196562c03780bc81975cec54c40c18062000c10a82030bf2005c06081ff03ee1862060c0090406006c00b8215017e13d415181c503a20ca40b640978406055c04b83292b1613d412b8266812f2a640fb964c80df0ca427a9138802f006c00b80090036039433f874d0a36025c360806e812f4d14aa68a2f12a22092041d72f0411002600d8009256e005a004c0830012101cb564009812e006c0418a1f0b56002401882151526074454c84e901661f0cca182028107090401880090412025c10a81fb010604b40cb4097842a016c05f4083817e0854a8281fa801300240a280548013006c881801701825cbc05f80d10c1600240cb806104820694992846b0cee0abc1d281070195002606885250006006c3059103002e5cbc1c582150e561cccb6e8083274a0f9419190d328f60ec41d183a108fa542408380970d1e080c381800881a3006c881801701820e2c7ce88a3005218341e0843901ae5b74869844d2e4d005e33f8016818306e4117816f02b639a47ce401b830e00c42d3801b0cfe03049b58003017e0854068820303aa034e0dd8257271a1034c57819681a30854315815701a6095c9c6958b080e269c0fb40c1806202cc10a80bf04ae006c33f938d06de101ccbf8200803702fc10a80f5003605540608149006202cc01392b70229030600d80310181006e01880db0036034206dc031042a02fc06d92b7032e009c0dd40db81ea066a068c0bf042a034412b81ba81a303d4c8580bf01a22a640e2807b865201ea068c0f5017e54141b481250dbe03440e7804b12ce065a068d38d080e1034c3e8196818302fc10a80b304ae03049c6401b8dea036c00d83a50ced) (q (ReplayFast.packedGroup 6 0x1d948bf87cf065a1ac475e917d06063a5a012c467089e009c74d8d5901da3aec74382a7006e01cc3ae917f0049009e00480171d760a54747829b1d0e08dc15080270eba1d8c8a691430fb2540c75e80291cd65164753803f228a65bc739402988ce35642aa8e791d6e3ae400d85d903c1009e0138017054235640758e78804f005c14d8e87054249946ac4025802e0a44743838d2132438c11c8e968047000400b838f0e1e008cbe78e7308ce15542a8846921f600ec75c844d084e1cb401c883b0af23aca011ce9b1ab203b473580010e1e356475b90fb03061cac8df8d850eba04148a681691cf1002e005800f801e27b2005d0c70016178a010c00f1271007600485208037062c0c48e7880330024aa08a8a802f61bc000400f801e2c9c004800100622c0cb24970d278a2c940958b2b2cbe2944137868b070d0056b86800080274f14000400f800203845978031001a0024581822116562a3c11494a707aa29441eb8af107620c8c1618058801b5924000400b844e16c42da822f009500268658000800b02d454940039292095c4ba400180220904005800300260404002800915ea000402e801b001e094c82a808b03be087400640138002081c00280190051002e1668029000603f2004c005003a026c001807d06ce002400280d5000600cc0468029004a0364aee836d080e011c09340098002000c014805c8007065c00095f900250006000977b0002000c0048135000a00f40058367042a005c00a87c304060084104838b0e2202044ea945532f2030a010c2150002000c00480e9002e04242068005007a2bd42b494d2802f0004001800901d2001419f88bf04a603bcb878208801344340008005067e4954157928f232a0ec40d283e70e5a2e0a000c0090352000200acaf509d20422000c001001f00140078016801300240d18015002f0824b87825e802b0024002800f81b251a402a400b800a01a4005800f0002090400a819501d245dc12982572b0e085200ac241002e01a4002812d0105003e0188005001e005400bc031037601a4002800b02f100561c581f2801f01a49a68004801b27541044005800a003c0ce8015001a001400781fd21c600d407f4015800a0034007819d03fa438c01480fe801f066c006800f0482081c1b7400f832e00341208253001e00a41298367002a57e4b128101080e44c4093401580ae0174aae81c6801f090400680210d02003c0c98056801f09040108197001e04c4a2695f92b361b8408484072cde00aa007c241032e04c4340944d2b36003c3708407133613fc021400f826200840068367070e014a006c00103e203f4120801713e9001601881bb000a45dc002839303e200340cd928f07a60b3c04d4005800a003c07e4005801a00a4002801501d10036010800d01f90056b12805c801b066c010868703e20c4a002c031000a0714006817b0042076c0278005001a05ec581802700c6073a006c00500620714203800d001e076c00a9176801b00c400281c5059a2c0c03295f90052076a002c21f000a101c006804d0062074400780b303820ed44d28209322a0f4c03b8a92801b0014007800d0d0e009c0118063880e1034a728214804f101cb394023829206dc084400d800a026c0008407001a005612982572d9e0852006c0d906d10016013800d0046101c002802900dd0016018800503765c441048029134a01ac098801500c501ae02b805d00d60d5c03a4023801a06f410a840d004e00c4043820903e6008c0de821506de141405e40238e8e07440119253043657fa002c03115260014871802915e9021e20399d2801b009c0188115001a0684a53807d805203a2013c021006206ec343807d004e006c0d9805c804f00c40dd90e3006206ec343802680fb008401881bb0d0e01f48718027836e009a03ed6bb15e901be080817b02fa05cc08c95aa80d745dc00d836e805f05bc1278231005d014e00280f2809b101c206804c809f07a4871404da5960852010c03500a6000c161884d302a4cc41d583630042013406681850d0e0d0cbf4404db02a1a8c6228d4500de5ffa010c6a30586495453e8dc5069203240108244806b0b0c3408003006a013c1d885212eba01f4043804d0406265c30298b50d52064437b835b06c60d84bed85090cee4b849ed813b07f6029441d803900d608ac044408780fa013cbae80032ef60b0c3408215010e46c4bf4825300a22e7c75089970406562c034408780fa013c29083b1058629dc37a88910d1e1cec090407d809e000c01a82c31b8a5ffcbaa89df041e0a7414d82eb0161013e00182c3109a60541d383ab0cd21374027807985860e9c1b08363302a213426e83ab00de01e40df8021014a224a010c0ab004220ea03cc2c3074e0d8cc0a884d09ba0eac3408191238642e412597e880df0b0c1d383630756021c426403585861a0403786f506c619dc03e83ab00f200d4043c0cd0132470c1238ea080f30b0c37a88913012013e6e297ff051e42e41a0804f0dea0b0c3408677032201e40df407d858601bc37a889130121a0433b975d2fb6142493a8171006a3714bff828f009e01e64a09578806b00d403e406f85861a04518933113be033cbaa83212fd25ffc33a803588f200d2035c0030376004c035819a80c3118c08d817480530004014404b837200e2021c0850496) (ReplayFast.packedGroup 6 0x3400a8013000225e400280030002001c4a4897327f2597c1d88055126e007c965807102c225b2003d77b00050016000802680070004013800300120014000803112b2001c5c98968800f000c00280670011000e00380010062256400589691292000c03d400b92b2000c8bb4009802600044be8011006200044ac8005000e25bc4ba896d155e103402d87c3129225dc01f844f0c1210ec00d872d0e56012c37986f70a4e46cc08e928d00fa028417b4007800225e2002c00100620014008895902ba25d401081312c4a004cad88613004e25cc1108e7c800b24dc000c03100220004003812d165e00440048007000204b401e8013220a0012004c011000e0004096803d076a2cac0098011025a00f40058004800f004c0088a9302ee2a740128a8f044a15a42f08a930b6216d40434001801e00c400080330032004c54980071d5200442b4806100b9001e0088017001e00c400080330032004c0048a93000e1a040bb97032c0e007403a988300920d14178811303ce027402280e70cde00bc8829445007900760088177001e005c0008013006200cc00c801d2ef6581ccdc867908d2181c92c401d8022003c0188001006600640098009000e005c3408177014e16b491f400980222a4c0bb815d1cee089410e8034800f0044018800f000200640198017059a05dc040833300fa01dc004804700a605747428d571d563a34a0d87ad0eae450c3af9503277a3ab400380731765002600b807700fa0204018800f0002006401982cd02ee2a4c00482e1003a0894012401d80223d9473b8d7b1c263d7c0ae803701c6506c0e687b10eda023a004c00f00622a4c03b807d002e000400c977b059a05dc0048011002e1a0403b82f5014201f40408031001e000400c803302ee00740af81110cf10076018800f0002006401980172ef60b347558e771d1a3a54112806910450026008803302ba00b47428eab1cee3a3474a861300b2577c41140018022005c018817700020204199807d00ee01940318dc500d604cc37a83633012191cb7c92a31282059403c8009108d000600b82c30d025ffc00e800100a65fa40278078803b005c8d880752ffe0144161803100460074081928d03ca0fd41fd963c803b5ffc161868100f2013c00e97e900de49d2011c01123625ffc02882c30d0205dcc0a99df0012040c0ae8846802f008c01880110082003c54a8017007a290419480292d962a4a014c0111592290401e81af0071005e00780170caa00e40148a93008605dc54985690056006c396803b043a00d4b20804b8f764f1c90b403ba70e39ec11387ba8073013454b40178026003c0148a930ad205dca4493fb0a7214ec203840f0816145436e86d90a32185c34a804b0076005c0428038809715a429c8519044a5b2cb49816b031a0c9c2dc80b880532a4c52496f5005101060188023001e004c549804100870894a978a3c808300440078013152600f42b4810e80470674007c0130022003c01e81dd0046003e02f800f008200441128177165615a4b7793870b62021a020c083001f004c021800f0096004459283670082566cb87840725962952020c011164a0d9cb87836b13d6015a007c05f044a56ac005c011044a0d9c0bb80410ad22bc4007800b09ca13a4589952f0be22942020c011044a5c4ca97971115e229440078b13270e010202fc01100262cbc0ee8b44802f16c42ef85e109ca13ac27382172e5a11a40368081002e01fc0c7908b041a017c20982f91fae0312043c22700361cb401cc043161600e2010c011004101eeb57807a8107004c5a0406ba362605499a82c300d61bd44ef40178532005a022c045002d0206150801680fb0a5400b40778536005a03ac29f002d01761ea803c80af011c0794009841e0024019402d82ba00cc02b888b00ba39da00cc0191539007e016801f114501ce01f804a80c308942b4803c8013002403040678012019a037c009157101ae0049754800302dc00040698012288a032c0091461018e0048a7c80bb00245004059801217ca02bc0091bcd01560048d9480a72884000404f80125d72026c5070001012e87d8000808f1d0c00040458e3e0002021c70f000100fe3868000807b0024581403b80122a9a01ac00913b100ce00483c480570024556402980122aca013c00912d500960048a8a80470024583401b903a0002003c001002e006c14f8e8705323a3c11b8ebb004e3a6cb24800700463ac422c844f1d5e0114309825b0f5a45fc8a195031d7a104c9e08e968047009c74d801700360a6474782fd053e3a1c75d863123461ed43de916d0fd6110cc4784cd1d663af49e0866d1d2d001e00b801b053e3a1c14c8e8f1d76009c74d82cd05aa001c83480230f7a1fac0128459093e3ac40638eb2804b000401187bd1026005c00d8299071e207439682cd004e3a6c14f8e8705aa001c3ad93c727fa0b3c74b96491d763abc20986131d7a1ac40f140238002005c00d8299071e207439682cd004e3a6c14f8e8705aa001c3ad93c727fa0b3c74b96491d1e08dc75d92fd2a063ac475e84590825006e0138e9b0062005c0118469004a0a4474782fd00361d740149143059a61c411a828080373adc0138e9b1ab203b400d91be805300040138e9b002e00941488e8f05fa119c226844f2c9235640768ebb0eba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39992 : (runProg 6 (evenMask 217) (s39992,get4 s39992 0) p39992).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h46 h54 h58 h61 h64 h69 h80 h84 h91 h94 h100 h107 h108 h116 h117 h127
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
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
  have u191 := (R Z3882 u208 208)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s39992 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3726,(R Z7647 u28 28),(R u1 Z3 1)⟩,⟨(R u7 Z720 7),Z4985,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),Z5841,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2541 121),Z6923,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),(R (R Z4254 u27 27) u91 91),(R Z7823 u108 108),(R u100 (R u84 Z187 84) 100)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z5302 u127 127),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R u117 Z1914 117),Z6186,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7084,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4583,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1139 7),(R (R Z5432 u27 27) u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2068 100),(R (R Z6554 u28 28) u108 108),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7253 u28 28) u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z553,Z4821,Z553,Z553⟩,⟨(R Z1340 u94 94),Z5615,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z6791 u80 80) u116 116),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3412,(R (R Z7447 u28 28) u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3823,(R Z7694 u28 28),(R u65 Z23 65)⟩,⟨Z774,Z5037,Z774,Z774⟩,⟨Z1744,(R Z5872 u127 127),Z1744,Z1744⟩,⟨(R Z2607 u116 116),(R Z6945 u80 80),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z290,(R (R Z4319 u27 27) u91 91),Z290,Z290⟩,⟨(R u84 Z1013 84),Z5334,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1960,(R Z6294 u80 80),Z1960,Z1960⟩,⟨(R u117 Z2852 117),(R Z7130 u28 28),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4690 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1175 71),(R (R (R Z5463 u27 27) u91 91) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),Z6630,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7295 u80 80),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z4862,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1485,Z5650,Z1485,Z1485⟩,⟨(R u126 Z2384 126),(R Z6839 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3449,(R Z7474 u80 80),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4010,(R Z7740 u28 28),(R u1 Z43 1)⟩,⟨(R u65 Z843 65),Z5198,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1789 u36 36) u43 43),(R Z6022 u116 116),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨Z2656,(R Z6996 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z310 7),(R (R (R Z4367 u27 27) u91 91) u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u117 Z1056 117),Z5376,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1986 7),Z6370,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2912,(R Z7169 u108 108),Z2912,Z2912⟩⟩,⟨⟨Z473,Z4748,Z473,Z473⟩,⟨(R u84 Z1220 84),(R (R Z5491 u27 27) u91 91),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2180,Z6713,Z2180,Z2180⟩,⟨(R u126 Z3301 126),(R (R Z7358 u28 28) u108 108),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z644,Z4895,Z644,Z644⟩,⟨Z1582,Z5744,Z1582,Z1582⟩,⟨(R Z2426 u43 43),(R Z6881 u116 116),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3519,(R Z7522 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4083,(R (R Z7761 u28 28) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z892 84),Z5233,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R u100 Z1866 100) u108 108),(R Z6110 u80 80),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R (R Z2692 u20 20) u36 36),(R (R Z7032 u108 108) u116 116),(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨Z334,Z4458,Z334,Z334⟩,⟨Z1105,Z5409,Z1105,Z1105⟩,⟨(R u71 Z2022 71),(R Z6486 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2947 57),(R Z7205 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z491,Z4794,Z491,Z491⟩,⟨(R u121 Z1279 121),Z5518,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R u107 Z2239 107) u108 108),Z6751,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3353,(R (R Z7407 u80 80) u108 108),Z3353,Z3353⟩⟩,⟨⟨Z683,Z4949,Z683,Z683⟩,⟨(R (R Z1653 u80 80) u94 94),Z5781,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z6899 u116 116),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3642,(R Z7590 u28 28),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3750,(R Z7656 u108 108),(R u1 Z7 1)⟩,⟨(R u71 Z742 71),(R Z4990 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1717,(R Z5846 u127 127),Z1717,Z1717⟩,⟨(R u121 Z2548 121),Z6929,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4271,(R Z7839 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z947 84),(R (R Z5313 u27 27) u91 91),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1928,Z6202,Z1928,Z1928⟩,⟨(R u126 Z2815 126),(R Z7091 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4639,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1146 7),(R (R Z5437 u27 27) u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2072,Z6570,Z2072,Z2072⟩,⟨(R u57 Z3029 57),Z7258,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z561,Z4832,Z561,Z561⟩,⟨(R u84 Z1435 84),Z5630,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2332,(R Z6796 u28 28),Z2332,Z2332⟩,⟨Z3420,(R (R (R Z7451 u28 28) u80 80) u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,Z7704,(R u65 Z31 65)⟩,⟨Z779,Z5042,Z779,Z779⟩,⟨(R u100 Z1751 100),(R Z5970 u80 80),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2612 u116 116),(R Z6961 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z4342 u27 27) u91 91),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5344,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1965,(R Z6314 u80 80),Z1965,Z1965⟩,⟨(R u117 Z2864 117),(R Z7141 u108 108),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z452,(R Z4706 u127 127),Z452,Z452⟩,⟨Z1197,(R (R Z5468 u27 27) u91 91),Z1197,Z1197⟩,⟨(R u121 Z2126 121),(R Z6658 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3200 126),(R Z7301 u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z620,(R Z4867 u127 127),Z620,Z620⟩,⟨(R (R Z1496 u94 94) u125 125),Z5714,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u126 Z2391 126),(R (R Z6844 u28 28) u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3472,(R (R Z7481 u80 80) u116 116),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4038,(R (R Z7746 u28 28) u116 116),(R u65 Z63 65)⟩,⟨(R u65 Z851 65),(R Z5207 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 (R u100 Z1793 100) 107),Z6038,(R u107 (R u100 Z1793 100) 107),(R u107 (R u100 Z1793 100) 107)⟩,⟨(R Z2660 u116 116),Z7003,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4391,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u117 Z1067 117),(R Z5381 u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1993 7),Z6390,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2924,Z7182,Z2924,Z2924⟩⟩,⟨⟨Z479,(R (R Z4769 u27 27) u91 91),Z479,Z479⟩,⟨Z1224,(R (R Z5496 u27 27) u91 91),Z1224,Z1224⟩,⟨Z2187,Z6719,Z2187,Z2187⟩,⟨(R u126 Z3305 126),(R Z7379 u108 108),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z650 u69 69),(R Z4902 u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1603 u127 127),(R Z5752 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2431,Z6887,Z2431,Z2431⟩,⟨Z3546,(R Z7535 u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4115,(R (R Z7766 u28 28) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z899,Z5270,Z899,Z899⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),(R Z6130 u28 28),(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨(R u117 Z2757 117),(R Z7043 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4466 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1114,(R Z5416 u127 127),Z1114,Z1114⟩,⟨Z2044,Z6506,Z2044,Z2044⟩,⟨(R u121 Z2952 121),Z7218,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4799 u27 27) u91 91),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5549,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2255,Z6755,Z2255,Z2255⟩,⟨Z3372,(R (R Z7419 u80 80) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z4953 u27 27) u91 91),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5788 u127 127),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2488,Z6905,Z2488,Z2488⟩,⟨Z3649,(R Z7594 u28 28),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3757,(R Z7674 u108 108),(R u1 Z14 1)⟩,⟨(R u71 Z749 71),Z5015,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1734 u36 36),Z5855,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2564,(R (R Z6936 u28 28) u80 80),Z2564,Z2564⟩⟩,⟨⟨Z269,Z4294,(R (R Z7849 u108 108) u116 116),Z269⟩,⟨(R u84 Z998 84),(R (R Z5319 u27 27) u91 91),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6218 u108 108),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨Z2830,Z7107,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z415 65),Z4663,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1161 71),(R (R (R Z5442 u27 27) u91 91) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2076,Z6590,Z2076,Z2076⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7264,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z574,(R Z4837 u127 127),Z574,Z574⟩,⟨(R Z1443 u91 91),Z5636,(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨(R Z2342 u125 125),Z6817,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3427,(R Z7456 u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z35,Z3982,(R (R Z7728 u108 108) u116 116),Z35⟩,⟨Z783,Z5048,Z783,Z783⟩,⟨Z1755,Z5986,Z1755,Z1755⟩,⟨Z2623,Z6976,Z2623,Z2623⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4347 u27 27) u91 91),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1028,Z5350,Z1028,Z1028⟩,⟨Z1972,(R Z6330 u80 80),Z1972,Z1972⟩,⟨Z2885,Z7153,Z2885,Z2885⟩⟩,⟨⟨Z459,(R Z4730 u127 127),Z459,Z459⟩,⟨(R Z1207 u20 20),(R (R Z5481 u27 27) u91 91),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2140,Z6678,Z2140,Z2140⟩,⟨(R u126 Z3205 126),Z7338,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z628,Z4884,Z628,Z628⟩,⟨Z1553,Z5732,Z1553,Z1553⟩,⟨Z2401,Z6849,Z2401,Z2401⟩,⟨Z3491,(R (R Z7485 u80 80) u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4046 u127 127),(R Z7751 u28 28),(R u65 Z67 65)⟩,⟨Z859,(R (R Z5212 u27 27) u91 91),Z859,Z859⟩,⟨(R u107 Z1802 107),Z6058,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R Z2664 u116 116),Z7016,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4427,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1079,Z5398,Z1079,Z1079⟩,⟨(R u71 Z2007 71),(R Z6410 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2928,(R Z7193 u80 80),Z2928,Z2928⟩⟩,⟨⟨Z483,Z4779,Z483,Z483⟩,⟨Z1228,(R (R Z5501 u27 27) u91 91),Z1228,Z1228⟩,⟨(R u107 Z2230 107),Z6731,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3318,(R Z7390 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z654,Z4927,Z654,Z654⟩,⟨Z1614,Z5771,Z1614,Z1614⟩,⟨(R u107 Z2440 107),(R Z6891 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3551,(R Z7561 u108 108),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4211,(R Z7783 u108 108),(R Z163 u36 36)⟩,⟨(R u84 Z904 84),Z5285,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1897 u53 53),Z6146,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7058 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),Z4527,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1124 u94 94),(R (R Z5421 u27 27) u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2055 u36 36),Z6522,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2957 121),Z7229,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z4805 u27 27) u91 91),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1316,Z5575,Z1316,Z1316⟩,⟨(R (R Z2266 u36 36) u43 43),Z6763,(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,⟨Z3378,(R (R Z7430 u80 80) u108 108),Z3378,Z3378⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z4959 u27 27) u91 91),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u1 Z1672 1),Z5823,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2504 u80 80),Z6910,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3670,(R Z7623 u108 108),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R Z7688 u28 28),(R u1 Z18 1)⟩,⟨Z768,(R Z5020 u127 127),Z768,Z768⟩,⟨(R u100 Z1739 100),(R Z5862 u127 127),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6940 u80 80),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z285,Z4307,Z285,Z285⟩,⟨(R u84 Z1004 84),(R (R Z5324 u27 27) u91 91),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1952,(R Z6254 u28 28),Z1952,Z1952⟩,⟨Z2843,(R Z7114 u108 108),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z424 65),Z4682,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1169 71),(R (R Z5458 u27 27) u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2093 57),(R Z6614 u108 108),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7279 u108 108),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z593 u80 80),Z4854,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5641,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R Z2347 u125 125),Z6821,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3443,(R Z7460 u80 80),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3997,(R Z7736 u28 28),(R u1 Z39 1)⟩,⟨(R u1 Z817 1),(R Z5055 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1763,Z6002,Z1763,Z1763⟩,⟨(R Z2638 u179 179),(R Z6988 u108 108),(R Z2638 u179 179),(R Z2638 u179 179)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4359 u27 27) u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1049 u53 53),Z5370,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1976,Z6350,Z1976,Z1976⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7164,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z467,Z4741,Z467,Z467⟩,⟨(R u84 Z1213 84),(R (R Z5486 u27 27) u91 91),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R Z6694 u108 108) u116 116),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),Z7348,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z635,Z4889,Z635,Z635⟩,⟨Z1563,Z5738,Z1563,Z1563⟩,⟨Z2411,(R Z6865 u108 108),Z2411,Z2411⟩,⟨Z3503,Z7501,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4067,(R (R Z7755 u28 28) u108 108),(R u65 Z71 65)⟩,⟨(R Z885 u20 20),(R (R Z5217 u27 27) u91 91),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 Z1848 100),Z6078,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2671,(R Z7025 u116 116),Z2671,Z2671⟩⟩,⟨⟨(R u71 Z330 71),Z4441,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5403,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2016 71),(R Z6442 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2940 57),(R (R Z7200 u80 80) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z487,(R (R Z4784 u27 27) u91 91),Z487,Z487⟩,⟨(R u57 Z1244 57),(R (R (R Z5508 u27 27) u91 91) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u107 Z2235 107),Z6743,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3326,(R Z7394 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4939,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1637,Z5776,Z1637,Z1637⟩,⟨Z2461,Z6895,Z2461,Z2461⟩,⟨Z3633,(R Z7578 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4243,(R (R Z7792 u108 108) u116 116),(R u100 (R u84 Z183 84) 100)⟩,⟨Z908,Z5296,Z908,Z908⟩,⟨(R u117 Z1903 117),Z6166,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7077 u80 80),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),Z4559,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1129,(R (R Z5426 u27 27) u91 91),Z1129,Z1129⟩,⟨(R u100 Z2061 100),(R Z6538 u28 28),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7246 u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z547,(R (R Z4810 u27 27) u91 91),Z547,Z547⟩,⟨(R Z1336 u94 94),(R Z5586 u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2310,(R (R Z6783 u28 28) u80 80),Z2310,Z2310⟩,⟨Z3385,(R Z7443 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4964 u27 27) u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1695 65),(R Z5831 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2509 57),Z6916,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3692,Z7635,Z3692,Z3692⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3727,(R (R Z7648 u28 28) u108 108),(R u1 Z4 1)⟩,⟨(R u7 Z722 7),Z4986,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),(R Z5842 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2542 121),Z6924,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4255 u27 27) u91 91),(R Z7829 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z940 u20 20),Z5305,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1919 u69 69),Z6190,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u126 Z2809 126),(R Z7085 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4587 u127 127),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u7 Z1141 7),(R (R Z5433 u27 27) u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2069 100),(R Z6558 u28 28),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3018,(R Z7254 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z555,Z4828,Z555,Z555⟩,⟨(R u84 Z1431 84),(R Z5616 u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2321 u61 61) u173 173),(R Z6792 u80 80),(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,⟨Z3413,(R (R Z7448 u28 28) u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3824,(R (R Z7695 u28 28) u116 116),(R u65 Z25 65)⟩,⟨Z775,Z5039,Z775,Z775⟩,⟨Z1746,Z5954,Z1746,Z1746⟩,⟨(R Z2608 u116 116),Z6950,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z291,(R (R Z4330 u27 27) u91 91),Z291,Z291⟩,⟨(R u84 Z1017 84),Z5337,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1961,(R Z6298 u80 80),Z1961,Z1961⟩,⟨(R u117 Z2854 117),(R Z7132 u28 28),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z436,(R Z4691 u127 127),Z436,Z436⟩,⟨Z1182,(R (R Z5465 u27 27) u91 91),Z1182,Z1182⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6638 u108 108),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R Z3120 u108 108),(R (R Z7297 u28 28) u80 80),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z4863,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1487,(R Z5652 u127 127),Z1487,Z1487⟩,⟨(R u126 Z2386 126),(R Z6841 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3469,(R (R Z7475 u80 80) u108 108),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4023,(R Z7742 u28 28),(R u1 Z44 1)⟩,⟨(R u65 Z845 65),Z5202,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1790 u36 36) u43 43),Z6026,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨Z2657,(R (R Z6997 u28 28) u108 108),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z314 7),Z4371,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u117 Z1058 117),Z5377,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1987 7),Z6374,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2913,(R Z7173 u80 80),Z2913,Z2913⟩⟩,⟨⟨Z476,Z4749,Z476,Z476⟩,⟨(R u84 Z1221 84),(R (R Z5492 u27 27) u91 91),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2183 u108 108),Z6715,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3302 126),(R Z7359 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z646 u69 69),Z4896,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1600 u91 91),Z5745,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2427 u43 43),Z6884,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3521,(R Z7526 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4091,(R Z7762 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z894 84),Z5245,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R u100 Z1867 100) u116 116),Z6114,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u117 Z2748 117),(R Z7033 u108 108),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u7 Z335 7),Z4459,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1108,Z5410,Z1108,Z1108⟩,⟨(R u71 Z2023 71),(R Z6494 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7211 u108 108),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z492,Z4796,Z492,Z492⟩,⟨(R u121 Z1280 121),Z5519,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R u107 Z2240 107) u108 108),Z6752,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3355,(R (R Z7413 u28 28) u80 80),Z3355,Z3355⟩⟩,⟨⟨Z685,Z4950,Z685,Z685⟩,⟨(R Z1654 u94 94),(R Z5782 u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z6900,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨Z3644,(R Z7591 u28 28),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3753,(R Z7658 u116 116),(R u1 Z9 1)⟩,⟨(R u71 Z745 71),Z5010,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1720,Z5850,Z1720,Z1720⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6931,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z247,Z4274,(R (R Z7844 u108 108) u116 116),Z247⟩,⟨(R u84 Z950 84),(R (R Z5314 u27 27) u91 91),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1931,Z6206,Z1931,Z1931⟩,⟨(R u126 Z2816 126),(R Z7097 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z395 1),Z4643,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u7 Z1148 7),(R (R Z5438 u27 27) u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2073 100),Z6574,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R (R Z3043 u27 27) u43 43),Z7259,(R (R Z3043 u27 27) u43 43),(R (R Z3043 u27 27) u43 43)⟩⟩,⟨⟨Z564,Z4833,Z564,Z564⟩,⟨(R u84 Z1437 84),Z5632,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2334,(R Z6808 u28 28),Z2334,Z2334⟩,⟨Z3422,(R (R Z7452 u28 28) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R Z7714 u108 108),(R u65 Z32 65)⟩,⟨Z780,Z5044,Z780,Z780⟩,⟨(R u100 Z1752 100),Z5974,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2613,Z6965,Z2613,Z2613⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4343 u27 27) u91 91),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5346,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1966,(R Z6318 u80 80),Z1966,Z1966⟩,⟨(R Z2876 u127 127),(R Z7143 u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z453,Z4722,Z453,Z453⟩,⟨(R Z1203 u20 20),(R (R Z5470 u27 27) u91 91),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2128 121),(R Z6666 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3201 126),(R Z7302 u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z621,Z4878,Z621,Z621⟩,⟨(R (R Z1497 u94 94) u125 125),Z5715,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u126 Z2393 126),(R Z6845 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3475,(R Z7482 u80 80),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4041,(R Z7747 u28 28),(R u65 Z64 65)⟩,⟨(R u65 Z853 65),(R (R Z5208 u27 27) u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1794 100),(R Z6042 u80 80),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R Z2661 u116 116),(R Z7005 u108 108),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4411,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1070 u69 69),Z5391,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1995 7),(R Z6394 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2925 u116 116),(R Z7189 u80 80),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z480,Z4774,Z480,Z480⟩,⟨(R u84 Z1225 84),(R (R Z5497 u27 27) u91 91),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2188 u108 108),Z6720,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 Z3306 126),Z7383,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z651 u69 69),(R Z4903 u127 127),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R Z1604 u91 91) u127 127),Z5762,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u107 Z2432 107),Z6888,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3547,(R Z7548 u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4119 u127 127),(R Z7767 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z901 84),Z5274,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1871,Z6134,Z1871,Z1871⟩,⟨(R u117 Z2758 117),Z7048,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4467 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1118,(R Z5417 u127 127),Z1118,Z1118⟩,⟨Z2050,Z6510,Z2050,Z2050⟩,⟨(R u121 Z2953 121),Z7220,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R (R Z4800 u27 27) u91 91),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5566,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2258,Z6759,Z2258,Z2258⟩,⟨Z3373,(R (R Z7421 u80 80) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z4955 u27 27) u91 91),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1659,Z5817,Z1659,Z1659⟩,⟨(R Z2501 u108 108),Z6906,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3651,(R (R Z7595 u28 28) u116 116),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3765,(R Z7678 u108 108),(R u1 Z15 1)⟩,⟨(R u71 Z751 71),Z5016,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1735 u36 36),(R Z5856 u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2576,(R Z6937 u80 80),Z2576,Z2576⟩⟩,⟨⟨Z270,Z4302,(R (R Z7851 u108 108) u116 116),Z270⟩,⟨(R u84 Z999 84),(R (R Z5320 u27 27) u91 91),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6226 u116 116),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z2832,(R Z7108 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u65 Z418 65),Z4667,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1163 71),(R (R Z5454 u27 27) u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2080,(R Z6594 u116 116),Z2080,Z2080⟩,⟨Z3071,(R Z7274 u108 108),Z3071,Z3071⟩⟩,⟨⟨Z575,Z4849,Z575,Z575⟩,⟨Z1447,(R Z5637 u127 127),Z1447,Z1447⟩,⟨(R Z2344 u125 125),Z6818,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3428,(R (R Z7457 u80 80) u108 108),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3983,(R Z7729 u108 108),(R u1 Z36 1)⟩,⟨Z784,Z5049,Z784,Z784⟩,⟨Z1756,(R Z5990 u28 28),Z1756,Z1756⟩,⟨Z2630,(R Z6978 u108 108),Z2630,Z2630⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4350 u27 27) u91 91),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1044,(R Z5351 u127 127),Z1044,Z1044⟩,⟨Z1973,(R (R Z6334 u80 80) u108 108),Z1973,Z1973⟩,⟨Z2888,Z7158,Z2888,Z2888⟩⟩,⟨⟨Z461,(R Z4731 u127 127),Z461,Z461⟩,⟨(R u84 Z1209 84),(R (R Z5482 u27 27) u91 91),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2145,(R Z6682 u116 116),Z2145,Z2145⟩,⟨(R u126 Z3207 126),(R Z7339 u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z629,Z4886,Z629,Z629⟩,⟨Z1555,Z5735,Z1555,Z1555⟩,⟨Z2403,(R Z6852 u108 108),Z2403,Z2403⟩,⟨Z3498,(R (R Z7486 u80 80) u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4058,(R (R Z7752 u28 28) u116 116),(R u65 Z68 65)⟩,⟨Z864,(R (R Z5214 u27 27) u91 91),Z864,Z864⟩,⟨(R u107 Z1805 107),(R Z6062 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2665,(R Z7018 u108 108),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z327 71),Z4430,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1082,Z5400,Z1082,Z1082⟩,⟨(R u71 Z2010 71),Z6414,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2929 u116 116),(R Z7196 u80 80),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨Z484,Z4781,Z484,Z484⟩,⟨Z1232,(R (R (R Z5502 u27 27) u91 91) u127 127),Z1232,Z1232⟩,⟨(R u107 Z2232 107),(R Z6733 u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3319,Z7391,Z3319,Z3319⟩⟩,⟨⟨Z657,Z4935,Z657,Z657⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5772,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2451 u127 127),Z6892,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3606,(R Z7563 u108 108),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4214,(R Z7787 u108 108),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z905 84),Z5286,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1898,Z6150,Z1898,Z1898⟩,⟨(R (R u117 Z2767 117) u125 125),Z7063,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),Z4531,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1126 u94 94),(R (R Z5423 u27 27) u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2056 u36 36),(R Z6526 u116 116),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u121 Z2961 121),(R Z7234 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u107 Z532 107),(R (R Z4806 u27 27) u91 91),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1317,(R Z5576 u127 127),Z1317,Z1317⟩,⟨(R (R Z2267 u36 36) u43 43),(R Z6764 u80 80),(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,⟨Z3380,(R (R Z7434 u28 28) u80 80),Z3380,Z3380⟩⟩,⟨⟨Z705,(R (R Z4960 u27 27) u91 91),Z705,Z705⟩,⟨(R u65 Z1689 65),Z5825,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2505 u80 80) u108 108),Z6911,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3689,(R (R Z7628 u108 108) u116 116),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3800,(R Z7689 u28 28),(R u65 Z19 65)⟩,⟨Z770,Z5029,Z770,Z770⟩,⟨(R u100 Z1740 100),Z5866,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6941 u80 80),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z286,(R Z4310 u127 127),Z286,Z286⟩,⟨(R u84 Z1007 84),(R (R Z5325 u27 27) u91 91),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1953,Z6258,Z1953,Z1953⟩,⟨(R Z2847 u53 53),Z7123,(R Z2847 u53 53),(R Z2847 u53 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4683,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1171 71),(R (R Z5459 u27 27) u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6618,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7283 u108 108),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z4857,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5642 u127 127),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2377 126),(R Z6825 u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3445,(R Z7469 u80 80),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3998,(R (R Z7737 u28 28) u108 108),(R u1 Z40 1)⟩,⟨(R u1 Z823 1),(R Z5056 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,Z6006,Z1765,Z1765⟩,⟨Z2651,(R Z6992 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z307 7),(R (R Z4362 u27 27) u91 91),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨Z1051,Z5371,Z1051,Z1051⟩,⟨Z1977,Z6358,Z1977,Z1977⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7165 u116 116),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z469,Z4744,Z469,Z469⟩,⟨(R u84 Z1215 84),(R (R (R Z5487 u27 27) u91 91) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6698 u108 108),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z7349 u108 108),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z637,Z4891,Z637,Z637⟩,⟨Z1577,Z5740,Z1577,Z1577⟩,⟨Z2415,Z6868,Z2415,Z2415⟩,⟨Z3505,(R Z7508 u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z4071,(R Z7756 u28 28),Z88⟩,⟨(R Z887 u20 20),(R (R Z5219 u27 27) u91 91),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u100 Z1851 100),(R Z6086 u108 108),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2677,Z7026,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z331 71),Z4443,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5405,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2018 71),Z6458,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2941 57),(R Z7201 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z488,Z4789,Z488,Z488⟩,⟨(R u121 Z1268 121),Z5513,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6744 u108 108),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3328,(R Z7395 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4942,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1639,Z5777,Z1639,Z1639⟩,⟨Z2463,Z6896,Z2463,Z2463⟩,⟨Z3635,(R Z7584 u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4246,(R Z7793 u108 108),(R u84 Z184 84)⟩,⟨Z909,Z5298,Z909,Z909⟩,⟨(R u117 Z1905 117),(R Z6174 u80 80),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u126 (R u117 Z2800 117) 126),(R (R Z7078 u80 80) u108 108),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4567,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1132 7),(R (R Z5428 u27 27) u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2062 100),(R Z6542 u28 28),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7248 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z548,(R (R Z4811 u27 27) u91 91),Z548,Z548⟩,⟨(R Z1337 u94 94),Z5606,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6784 u80 80),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3386,(R (R Z7444 u28 28) u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4965 u27 27) u91 91) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1698 65),Z5835,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2530 u53 53),(R Z6917 u80 80),(R Z2530 u53 53),(R Z2530 u53 53)⟩,⟨Z3694,(R Z7639 u108 108),Z3694,Z3694⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3729,(R Z7649 u28 28),(R u1 Z5 1)⟩,⟨(R u7 Z723 7),Z4988,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1706,Z5844,Z1706,Z1706⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6926,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4259,(R Z7833 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z942 u20 20) u27 27),Z5310,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1924,(R Z6194 u28 28),Z1924,Z1924⟩,⟨(R u126 Z2812 126),Z7086,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z387,Z4623,Z387,Z387⟩,⟨(R u7 Z1143 7),(R (R Z5435 u27 27) u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2070,(R (R Z6562 u28 28) u116 116),Z2070,Z2070⟩,⟨(R u57 Z3019 57),(R (R Z7255 u28 28) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z557,Z4830,Z557,Z557⟩,⟨Z1432,Z5625,Z1432,Z1432⟩,⟨Z2325,Z6794,Z2325,Z2325⟩,⟨Z3415,(R (R (R Z7449 u28 28) u80 80) u108 108),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3825,(R Z7701 u108 108),(R u65 Z26 65)⟩,⟨Z777,Z5040,Z777,Z777⟩,⟨(R u100 Z1749 100),Z5958,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2610 u116 116),(R Z6955 u108 108),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z292,(R (R Z4331 u27 27) u91 91),Z292,Z292⟩,⟨(R (R u84 Z1018 84) u116 116),Z5338,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1962,(R Z6306 u80 80),Z1962,Z1962⟩,⟨(R u117 Z2855 117),(R (R Z7133 u28 28) u108 108),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z440,Z4698,Z440,Z440⟩,⟨Z1184,(R (R Z5466 u27 27) u91 91),Z1184,Z1184⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6642,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7298 u80 80),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z599,Z4865,Z599,Z599⟩,⟨Z1490,Z5710,Z1490,Z1490⟩,⟨(R u126 Z2388 126),(R Z6842 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3470,(R Z7478 u80 80),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4026,(R Z7743 u28 28),(R u1 Z45 1)⟩,⟨(R u65 Z847 65),Z5205,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1791 u43 43),Z6030,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2658,(R Z6998 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z315 7),Z4379,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u117 Z1062 117),Z5379,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1990 7),Z6378,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2914,(R Z7178 u28 28),Z2914,Z2914⟩⟩,⟨⟨Z477,(R Z4750 u127 127),Z477,Z477⟩,⟨Z1222,(R (R (R Z5493 u27 27) u91 91) u127 127),Z1222,Z1222⟩,⟨(R Z2185 u108 108),(R Z6716 u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3303 126),(R (R Z7360 u28 28) u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z647 u69 69),(R Z4897 u127 127),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5746 u127 127),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u107 Z2428 107),Z6885,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3524,(R (R Z7527 u28 28) u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4095,(R (R (R Z7764 u28 28) u108 108) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z895,Z5266,Z895,Z895⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z6122,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u117 Z2749 117),(R Z7034 u116 116),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u7 Z336 7),Z4462,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1109,(R Z5411 u127 127),Z1109,Z1109⟩,⟨Z2030,Z6498,Z2030,Z2030⟩,⟨(R u121 Z2949 121),(R Z7213 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z493,Z4797,Z493,Z493⟩,⟨(R Z1282 u91 91),Z5540,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u107 Z2241 107),Z6753,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3357,(R Z7414 u80 80),Z3357,Z3357⟩⟩,⟨⟨Z687,(R Z4951 u127 127),Z687,Z687⟩,⟨(R (R Z1655 u80 80) u94 94),Z5786,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z6902 u80 80),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨Z3645,(R Z7592 u28 28),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3754,(R Z7663 u108 108),(R u1 Z12 1)⟩,⟨(R u71 Z746 71),(R Z5011 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1729,(R Z5851 u127 127),Z1729,Z1729⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6932 u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z267,Z4283,(R Z7845 u108 108),Z267⟩,⟨(R Z969 u91 91),(R (R Z5316 u27 27) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1937,Z6210,Z1937,Z1937⟩,⟨(R u126 Z2818 126),Z7098,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4647 u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1149 7),(R (R Z5440 u27 27) u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 Z2074 100),Z6582,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u121 Z3046 121),Z7260,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z4835,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨(R u84 Z1438 84),Z5633,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2336,Z6811,Z2336,Z2336⟩,⟨Z3424,(R Z7454 u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3868,(R Z7719 u108 108),(R u65 Z33 65)⟩,⟨Z781,Z5045,Z781,Z781⟩,⟨(R u100 Z1753 100),Z5978,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2619,(R Z6972 u28 28),Z2619,Z2619⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z4345 u27 27) u91 91),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5347,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1969,(R Z6322 u80 80),Z1969,Z1969⟩,⟨Z2878,Z7144,Z2878,Z2878⟩⟩,⟨⟨Z456,Z4723,Z456,Z456⟩,⟨(R Z1205 u20 20),(R (R Z5471 u27 27) u91 91),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2136,Z6670,Z2136,Z2136⟩,⟨(R u126 Z3202 126),(R (R Z7303 u80 80) u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z625,Z4881,Z625,Z625⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5716 u127 127),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 Z2394 126),(R (R Z6846 u28 28) u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3488,(R (R Z7483 u80 80) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4042,(R Z7749 u28 28),(R u65 Z65 65)⟩,⟨(R u65 Z854 65),(R (R Z5209 u27 27) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 (R u100 Z1796 100) 107),Z6046,(R u107 (R u100 Z1796 100) 107),(R u107 (R u100 Z1796 100) 107)⟩,⟨(R Z2662 u116 116),(R Z7007 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4415,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1076,Z5395,Z1076,Z1076⟩,⟨(R u7 Z1996 7),Z6398,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2926 u116 116),(R Z7191 u80 80),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z481,Z4777,Z481,Z481⟩,⟨(R u84 Z1226 84),(R (R (R Z5498 u27 27) u91 91) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u107 Z2226 107),(R Z6721 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3315 u127 127),(R Z7384 u108 108),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z652,Z4921,Z652,Z652⟩,⟨(R (R Z1605 u91 91) u127 127),Z5768,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u107 Z2434 107),Z6889,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3548,(R Z7553 u108 108),Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z141,Z4191,(R (R Z7768 u28 28) u116 116),Z141⟩,⟨(R u84 Z902 84),Z5275,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1893,Z6138,Z1893,Z1893⟩,⟨(R u117 Z2761 117),(R Z7049 u108 108),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z340 7),Z4515,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1121,(R (R Z5418 u27 27) u91 91),Z1121,Z1121⟩,⟨(R Z2052 u36 36),Z6514,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2955 121),(R Z7223 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R (R Z4802 u27 27) u91 91),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5572,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2261,(R Z6760 u108 108),Z2261,Z2261⟩,⟨Z3375,(R (R Z7424 u28 28) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z4956 u27 27) u91 91),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u1 Z1663 1),Z5818,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2502 u80 80) u108 108),(R Z6907 u28 28),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3661,(R Z7596 u28 28),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3793,(R (R Z7683 u108 108) u116 116),(R u1 Z16 1)⟩,⟨(R Z754 u80 80),Z5018,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1736 u36 36),Z5860,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z6938 u80 80),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z271,Z4303,(R Z7852 u116 116),Z271⟩,⟨(R u84 Z1001 84),(R (R Z5321 u27 27) u91 91),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6234 u80 80),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨Z2833,Z7109,Z2833,Z2833⟩⟩,⟨⟨(R u65 Z421 65),(R Z4671 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1165 71),(R (R Z5456 u27 27) u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,Z6598,Z2083,Z2083⟩,⟨Z3079,(R Z7276 u116 116),Z3079,Z3079⟩⟩,⟨⟨Z580,Z4852,Z580,Z580⟩,⟨Z1461,Z5638,Z1461,Z1461⟩,⟨(R Z2345 u125 125),(R Z6819 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3430,(R Z7458 u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3986,(R Z7734 u28 28),(R u1 Z37 1)⟩,⟨Z811,(R Z5050 u127 127),Z811,Z811⟩,⟨Z1757,Z5994,Z1757,Z1757⟩,⟨Z2632,Z6983,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4351 u27 27) u91 91),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1046 u53 53),Z5363,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1974,(R Z6338 u80 80),Z1974,Z1974⟩,⟨Z2897,(R Z7159 u108 108),Z2897,Z2897⟩⟩,⟨⟨Z462,Z4734,Z462,Z462⟩,⟨Z1210,(R (R Z5483 u27 27) u91 91),Z1210,Z1210⟩,⟨Z2151,Z6686,Z2151,Z2151⟩,⟨(R u126 (R (R Z3210 u94 94) u125 125) 126),Z7340,(R u126 (R (R Z3210 u94 94) u125 125) 126),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩,⟨⟨Z631,Z4887,Z631,Z631⟩,⟨Z1557,Z5736,Z1557,Z1557⟩,⟨Z2404,(R Z6854 u116 116),Z2404,Z2404⟩,⟨Z3500,(R (R Z7488 u80 80) u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4059,(R Z7753 u28 28),(R u65 Z69 65)⟩,⟨Z869,(R (R Z5215 u27 27) u91 91),Z869,Z869⟩,⟨(R u107 Z1808 107),Z6066,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2667,(R Z7023 u108 108),Z2667,Z2667⟩⟩,⟨⟨(R u71 Z328 71),Z4431,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1088,Z5401,Z1088,Z1088⟩,⟨(R u71 Z2012 71),Z6430,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2930 u116 116),(R Z7197 u80 80),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z485,Z4782,Z485,Z485⟩,⟨Z1235,(R (R Z5506 u27 27) u91 91),Z1235,Z1235⟩,⟨(R u107 Z2233 107),(R Z6738 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3322,(R Z7392 u108 108),Z3322,Z3322⟩⟩,⟨⟨Z663,(R Z4936 u127 127),Z663,Z663⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5773 u127 127),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2454,Z6893,Z2454,Z2454⟩,⟨Z3613,(R Z7568 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4227,Z7788,(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z906 84),Z5289,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u117 Z1900 117),(R Z6154 u108 108),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R u117 Z2769 117) u125 125),(R (R Z7072 u28 28) u80 80),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),Z4547,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1127 u94 94),(R (R Z5424 u27 27) u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u100 Z2057 100),Z6530,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u121 Z2962 121),(R Z7236 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4807 u27 27) u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1322,(R Z5580 u127 127),Z1322,Z1322⟩,⟨(R Z2268 u36 36),(R Z6780 u80 80),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3382,(R Z7439 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4961 u27 27) u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1692 65),Z5826,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2506 u80 80) u108 108),(R Z6913 u108 108),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3690,(R Z7629 u108 108),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3818,(R Z7690 u28 28),(R u65 Z21 65)⟩,⟨Z771,Z5031,Z771,Z771⟩,⟨(R u100 Z1741 100),(R Z5867 u127 127),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2596,(R (R Z6942 u80 80) u108 108),Z2596,Z2596⟩⟩,⟨⟨Z287,(R Z4311 u127 127),Z287,Z287⟩,⟨(R u84 Z1008 84),(R (R (R Z5326 u27 27) u91 91) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1954,Z6270,Z1954,Z1954⟩,⟨(R Z2848 u53 53),(R Z7124 u108 108),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4686,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1172 71),(R (R Z5461 u27 27) u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2115 121),(R Z6622 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R Z7288 u108 108) u116 116),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z4858 u127 127),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5645,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2380 126),(R Z6827 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3446,(R (R Z7470 u80 80) u108 108),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3999,(R Z7738 u28 28),(R u1 Z41 1)⟩,⟨(R u1 Z828 1),(R (R Z5193 u27 27) u91 91),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1787 u36 36) u43 43),Z6010,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨Z2652,(R Z6993 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4363 u27 27) u91 91),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u117 Z1053 117),(R Z5372 u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1981 7),(R Z6362 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z7166,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z470,Z4745,Z470,Z470⟩,⟨Z1217,(R (R Z5488 u27 27) u91 91),Z1217,Z1217⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6702 u116 116),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z7353 u28 28),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z638,Z4892,Z638,Z638⟩,⟨(R Z1579 u27 27),Z5741,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R Z2423 u43 43),(R (R Z6879 u108 108) u116 116),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3506,Z7513,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4079,(R (R Z7757 u28 28) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z888 u20 20),(R (R Z5220 u27 27) u91 91),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u100 Z1857 100),(R Z6094 u116 116),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z7027 u108 108),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z332 71),Z4447,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5406,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2019 71),Z6462,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2945 57),Z7203,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z489,Z4792,Z489,Z489⟩,⟨(R u121 Z1270 121),Z5514,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z6746 u116 116),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3351,(R (R Z7401 u28 28) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4946,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1641,(R Z5778 u127 127),Z1641,Z1641⟩,⟨Z2472,(R Z6897 u108 108),Z2472,Z2472⟩,⟨Z3637,(R Z7588 u28 28),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4247,(R Z7814 u108 108),(R u100 Z185 100)⟩,⟨Z910,Z5300,Z910,Z910⟩,⟨(R u117 Z1909 117),Z6178,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R (R Z7080 u80 80) u116 116),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4578,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1135 7),(R (R Z5429 u27 27) u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2064,(R Z6546 u28 28),Z2064,Z2064⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7251 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z550,(R (R (R Z4812 u27 27) u91 91) u127 127),Z550,Z550⟩,⟨Z1338,Z5610,Z1338,Z1338⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6788 u80 80),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3388,(R (R Z7445 u28 28) u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z716 7),Z4977,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),Z5838,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2535 121),Z6920,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3696,(R Z7641 u116 116),Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3732,(R (R Z7650 u28 28) u116 116),(R u1 Z6 1)⟩,⟨(R u7 Z725 7),Z4989,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1712,Z5845,Z1712,Z1712⟩,⟨(R u121 Z2547 121),(R Z6928 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4263,(R Z7837 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z944 84),(R Z5312 u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1925,Z6198,Z1925,Z1925⟩,⟨(R u126 Z2813 126),Z7090,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4627,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1145 7),(R (R Z5436 u27 27) u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2071,(R Z6566 u28 28),Z2071,Z2071⟩,⟨(R u57 Z3020 57),(R Z7256 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z559,Z4831,Z559,Z559⟩,⟨(R u84 Z1434 84),Z5626,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2330,Z6795,Z2330,Z2330⟩,⟨Z3417,(R (R Z7450 u28 28) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3850,(R Z7703 u116 116),(R u65 Z27 65)⟩,⟨Z778,(R Z5041 u127 127),Z778,Z778⟩,⟨(R u100 Z1750 100),Z5962,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2611,(R Z6957 u116 116),Z2611,Z2611⟩⟩,⟨⟨Z293,(R (R Z4339 u27 27) u91 91),Z293,Z293⟩,⟨(R (R u84 Z1019 84) u116 116),Z5341,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1963,(R (R Z6310 u28 28) u80 80),Z1963,Z1963⟩,⟨(R u117 Z2863 117),Z7140,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z450,Z4702,Z450,Z450⟩,⟨Z1191,(R (R Z5467 u27 27) u91 91),Z1191,Z1191⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6646 u116 116),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7299 u80 80),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z609,Z4866,Z609,Z609⟩,⟨(R (R Z1495 u94 94) u125 125),Z5712,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u126 Z2390 126),(R Z6843 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3471,(R (R Z7479 u80 80) u108 108),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4030,(R Z7745 u28 28),(R u65 Z62 65)⟩,⟨(R u65 Z849 65),Z5206,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1792 100),Z6034,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2659,(R (R Z6999 u28 28) u116 116),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z316 7),Z4383,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u117 Z1064 117),Z5380,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1992 7),(R Z6386 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2920,Z7179,Z2920,Z2920⟩⟩,⟨⟨Z478,Z4768,Z478,Z478⟩,⟨Z1223,(R (R Z5494 u27 27) u91 91),Z1223,Z1223⟩,⟨(R Z2186 u108 108),Z6717,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3304 126),Z7365,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z649 u69 69),Z4901,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R Z1602 u91 91) u127 127),Z5750,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2429,(R Z6886 u80 80),Z2429,Z2429⟩,⟨Z3545,(R (R Z7529 u28 28) u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4111,(R (R Z7765 u28 28) u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨Z897,(R Z5267 u127 127),Z897,Z897⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),Z6126,(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨(R u117 Z2755 117),(R Z7038 u80 80),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u7 Z337 7),Z4463,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1112,Z5415,Z1112,Z1112⟩,⟨Z2038,Z6502,Z2038,Z2038⟩,⟨(R u121 Z2951 121),(R Z7217 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4798 u127 127),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1288,Z5545,Z1288,Z1288⟩,⟨Z2254,(R Z6754 u28 28),Z2254,Z2254⟩,⟨Z3359,(R Z7418 u80 80),Z3359,Z3359⟩⟩,⟨⟨Z696,(R (R Z4952 u27 27) u91 91),Z696,Z696⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5787 u127 127),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2482,Z6903,Z2482,Z2482⟩,⟨Z3647,(R (R Z7593 u28 28) u108 108),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3756,(R Z7669 u108 108),(R u1 Z13 1)⟩,⟨(R u71 Z748 71),Z5013,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1732,(R Z5852 u127 127),Z1732,Z1732⟩,⟨Z2560,(R Z6934 u80 80),Z2560,Z2560⟩⟩,⟨⟨Z268,Z4287,(R Z7846 u116 116),Z268⟩,⟨(R u84 Z997 84),(R (R Z5317 u27 27) u91 91),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6214,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z2825,Z7102,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z398 1),Z4651,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1158 71),(R (R Z5441 u27 27) u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u100 Z2075 100),(R Z6586 u108 108),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7261 u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R (R Z570 u28 28) u140 140),Z4836,(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,⟨(R u84 Z1440 84),Z5635,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2339,(R Z6814 u108 108),Z2339,Z2339⟩,⟨Z3425,(R Z7455 u80 80),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3974,(R Z7723 u108 108),(R (R u65 Z34 65) u69 69)⟩,⟨Z782,(R Z5046 u127 127),Z782,Z782⟩,⟨(R u100 Z1754 100),Z5982,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2620,Z6974,Z2620,Z2620⟩⟩,⟨⟨(R Z297 u69 69),(R (R Z4346 u27 27) u91 91),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1023,Z5349,Z1023,Z1023⟩,⟨Z1971,(R Z6326 u80 80),Z1971,Z1971⟩,⟨Z2884,Z7147,Z2884,Z2884⟩⟩,⟨⟨Z457,(R Z4727 u127 127),Z457,Z457⟩,⟨Z1206,(R (R (R Z5472 u27 27) u91 91) u127 127),Z1206,Z1206⟩,⟨Z2138,(R Z6674 u108 108),Z2138,Z2138⟩,⟨(R u126 Z3204 126),(R Z7322 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z626,Z4883,Z626,Z626⟩,⟨(R Z1499 u125 125),Z5725,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2396,(R Z6847 u28 28),Z2396,Z2396⟩,⟨Z3489,(R (R (R Z7484 u80 80) u108 108) u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4043,(R (R Z7750 u28 28) u108 108),(R u65 Z66 65)⟩,⟨(R u65 Z856 65),(R (R Z5211 u27 27) u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 (R u100 Z1799 100) 107),Z6054,(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,⟨(R Z2663 u116 116),(R Z7012 u108 108),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4419 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1077,Z5397,Z1077,Z1077⟩,⟨(R u7 Z1997 7),Z6406,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2927 u116 116),(R (R Z7192 u28 28) u80 80),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨Z482,Z4778,Z482,Z482⟩,⟨(R u84 Z1227 84),(R (R Z5500 u27 27) u91 91),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u107 Z2228 107),Z6725,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3317,(R Z7388 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z653,(R (R Z4922 u27 27) u91 91),Z653,Z653⟩,⟨Z1606,Z5769,Z1606,Z1606⟩,⟨(R u107 Z2438 107),Z6890,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3550,(R Z7557 u108 108),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4195 u27 27) u91 91),(R Z7778 u108 108),(R Z162 u20 20)⟩,⟨(R u84 Z903 84),(R Z5276 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1894 u53 53),Z6142,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2764 117),(R Z7051 u116 116),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z341 7),Z4523,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1123 u94 94),(R (R Z5420 u27 27) u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2053 u36 36),(R Z6518 u108 108),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2956 121),Z7227,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z4803 u27 27) u91 91),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5574,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2264 u36 36) u43 43),(R Z6762 u116 116),(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,⟨Z3376,(R Z7429 u80 80),Z3376,Z3376⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4958 u27 27) u91 91),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1666 1),Z5821,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2503 u80 80) u108 108),Z6908,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3663,(R Z7601 u108 108),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3795,(R Z7684 u108 108),(R u1 Z17 1)⟩,⟨Z765,Z5019,Z765,Z765⟩,⟨(R Z1738 u36 36),(R Z5861 u127 127),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6939 u80 80),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z284,Z4306,Z284,Z284⟩,⟨(R u84 Z1002 84),(R (R Z5322 u27 27) u91 91),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1951,Z6246,Z1951,Z1951⟩,⟨Z2834,Z7113,Z2834,Z2834⟩⟩,⟨⟨(R u65 Z422 65),Z4674,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1167 71),(R (R Z5457 u27 27) u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),Z6610,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z7277,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z586,Z4853,Z586,Z586⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5640,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R Z2346 u125 125),Z6820,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3441,(R (R Z7459 u80 80) u116 116),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3990 u27 27) u91 91),(R Z7735 u28 28),(R u1 Z38 1)⟩,⟨(R u1 Z814 1),Z5054,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1758,Z5998,Z1758,Z1758⟩,⟨(R Z2636 u179 179),Z6986,(R Z2636 u179 179),(R Z2636 u179 179)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4358 u27 27) u91 91),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1047 u53 53),Z5367,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1975,(R (R Z6342 u80 80) u116 116),Z1975,Z1975⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7163 u108 108),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z466,(R (R Z4736 u27 27) u91 91),Z466,Z466⟩,⟨Z1212,(R (R Z5485 u27 27) u91 91),Z1212,Z1212⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6690 u108 108),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3231,(R Z7343 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z632,(R Z4888 u127 127),Z632,Z632⟩,⟨Z1562,(R Z5737 u127 127),Z1562,Z1562⟩,⟨Z2409,Z6855,Z2409,Z2409⟩,⟨Z3501,(R Z7491 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4063 u27 27) u91 91),(R Z7754 u28 28),(R u65 Z70 65)⟩,⟨Z882,(R (R Z5216 u27 27) u91 91),Z882,Z882⟩,⟨(R u100 Z1845 100),Z6074,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2668,Z7024,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z329 71),Z4439,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5402 u127 127),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2013 71),(R Z6434 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2939 57),(R (R Z7198 u80 80) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z486,(R Z4783 u127 127),Z486,Z486⟩,⟨(R u57 Z1242 57),(R (R (R Z5507 u27 27) u91 91) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2234 107),Z6739,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3323,(R (R Z7393 u108 108) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R (R Z673 u30 30) u142 142),(R (R Z4937 u27 27) u91 91),(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5774,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2459,Z6894,Z2459,Z2459⟩,⟨Z3632,(R Z7574 u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4234,(R Z7791 u108 108),(R (R Z166 u20 20) u36 36)⟩,⟨Z907,Z5292,Z907,Z907⟩,⟨Z1902,(R Z6162 u116 116),Z1902,Z1902⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7073 u80 80),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4551 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1128 u94 94),(R (R Z5425 u27 27) u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2058,(R Z6534 u28 28),Z2058,Z2058⟩,⟨(R u121 Z2963 121),(R Z7244 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z546,(R (R Z4808 u27 27) u91 91),Z546,Z546⟩,⟨Z1328,Z5584,Z1328,Z1328⟩,⟨Z2295,(R Z6781 u80 80),Z2295,Z2295⟩,⟨Z3384,(R (R Z7440 u80 80) u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4963 u27 27) u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1694 65),Z5830,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,(R Z6915 u116 116),Z2507,Z2507⟩,⟨Z3691,(R Z7633 u28 28),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3821,(R (R Z7693 u28 28) u108 108),(R u65 Z22 65)⟩,⟨Z773,Z5036,Z773,Z773⟩,⟨Z1743,(R Z5868 u127 127),Z1743,Z1743⟩,⟨Z2605,(R (R Z6944 u80 80) u116 116),Z2605,Z2605⟩⟩,⟨⟨Z288,(R (R Z4315 u27 27) u91 91),Z288,Z288⟩,⟨(R u84 Z1010 84),Z5329,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1957,(R Z6286 u116 116),Z1957,Z1957⟩,⟨Z2850,(R Z7128 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z430 65),Z4687,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1174 71),(R (R Z5462 u27 27) u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),Z6626,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3104,(R Z7289 u108 108),Z3104,Z3104⟩⟩,⟨⟨(R Z596 u108 108),Z4861,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1484,(R Z5646 u127 127),Z1484,Z1484⟩,⟨(R u126 Z2382 126),(R Z6835 u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3447,(R (R Z7472 u80 80) u116 116),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4006,(R (R Z7739 u28 28) u116 116),(R u1 Z42 1)⟩,⟨(R u65 Z840 65),Z5197,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1788 u36 36),(R Z6014 u108 108),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2655,(R Z6995 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4366 u27 27) u91 91) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1054,Z5375,Z1054,Z1054⟩,⟨(R u7 Z1984 7),Z6366,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2908,(R (R Z7168 u108 108) u116 116),Z2908,Z2908⟩⟩,⟨⟨Z472,Z4746,Z472,Z472⟩,⟨(R u84 Z1219 84),(R (R Z5489 u27 27) u91 91),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2171,(R Z6710 u116 116),Z2171,Z2171⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),(R Z7355 u28 28),(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z641,(R Z4893 u127 127),Z641,Z641⟩,⟨Z1581,(R Z5742 u127 127),Z1581,Z1581⟩,⟨Z2425,(R Z6880 u108 108),Z2425,Z2425⟩,⟨Z3517,(R Z7518 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4082,(R (R Z7759 u28 28) u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z891 84),(R (R (R Z5221 u27 27) u91 91) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),Z6102,(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z7031 u108 108),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4450,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1103,(R Z5407 u127 127),Z1103,Z1103⟩,⟨(R u71 Z2021 71),(R Z6478 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2946 57),Z7204,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z490,Z4793,Z490,Z490⟩,⟨(R u121 Z1271 121),Z5515,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6749 u80 80),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3352,(R Z7402 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4947,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1650,Z5780,Z1650,Z1650⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z6898,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨Z3641,(R Z7589 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R Z4251 u127 127),(R Z7819 u108 108),(R u100 (R u84 Z186 84) 100)⟩,⟨Z915,Z5301,Z915,Z915⟩,⟨(R u117 Z1911 117),Z6182,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7083,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4582,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5430 u27 27) u91 91) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2067 100),(R Z6550 u28 28),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7252 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z551,Z4816,Z551,Z551⟩,⟨(R Z1339 u94 94),Z5611,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R Z6789 u80 80) u108 108),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3390,(R (R Z7446 u28 28) u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z719 7),Z4983,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),Z5840,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6922 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3725,(R Z7645 u28 28),Z3725,Z3725⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39992 ok39992)
