import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s30279 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1117002667811340360) (lf 90117) (lf 90117)) (node (lf 15369281669) (lf 1116991671688314932) (lf 15369281669) (lf 15369281669)) (node (lf 58829979623499) (lf 9150666050922397696102) (lf 58829979623499) (lf 58829979623499)) (node (lf 206716307161176) (lf 108862791794726) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 352267) (lf 8486322012608304431128) (lf 352267) (lf 352267)) (node (lf 8707709976289488437388) (lf 105559156588602) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 103367511432038939215151126) (lf 1130511268944838682) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293463)) (node (node (lf 12147957909) (lf 810742496027377708) (lf 12147957909) (lf 12147957909)) (node (lf 103366241173652) (lf 8486466149786613104704) (lf 103366241173652) (lf 103366241173652)) (node (lf 15504023779) (lf 1130534361105285182) (lf 15504023779) (lf 15504023779)) (lf 3195211)) (node (node (lf 103364831690900) (lf 9150620983040286703660) (lf 103364831690900) (lf 103364831690900)) (node (lf 5570601027) (lf 131948912263244) (lf 5570601027) (lf 5570601027)) (node (lf 7584210991) (lf 792710507210866700) (lf 7584210991) (lf 7584210991)) (lf 1026904286984699928))) (node (node (node (lf 1335431) (lf 1035945568885194763) (lf 1335431) (lf 1335431)) (node (lf 127005875298467) (lf 8486367065097252634678) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449731147) (lf 137997836943368) (lf 7449731147) (lf 7449731147)) (node (lf 210014640652350) (lf 855777393594843178) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 81605370723245044590002182) (lf 8412580072309605793816) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 6040420410) (lf 11745452199) (lf 11745452199)) (node (lf 53332287234073) (lf 1130534359092019232) (lf 53332287234073) (lf 53332287234073)) (lf 3227943)) (node (node (lf 118209782161559) (lf 94564040261676) (lf 118209782161559) (lf 118209782161559)) (node (lf 1107989974220161174) (lf 1080969471202246720) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 125909249589412) (lf 138004682096744) (lf 125909249589412) (lf 125909249589412)) (lf 3424615)) (node (node (lf 35736342700049) (lf 1035926877187293236) (lf 35736342700049) (lf 35736342700049)) (node (lf 11953940559313576148996) (lf 1008923970718351446) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 202317723713640) (lf 8191246162823429537812) (lf 202317723713640) (lf 202317723713640)) (lf 98959939239947))) (node (node (node (lf 9463472261) (lf 1080987064931844192) (lf 9463472261) (lf 9463472261)) (node (lf 58827831877675) (lf 1026920777310109750) (lf 58827831877675) (lf 58827831877675)) (node (lf 16175079631) (lf 1130534357749841932) (lf 16175079631) (lf 16175079631)) (node (lf 3318163) (lf 122059079008326) (lf 3318163) (lf 3318163))) (node (node (lf 10805715085) (lf 83569997873176) (lf 10805715085) (lf 10805715085)) (node (lf 12953460911) (lf 7114276922) (lf 12953460911) (lf 12953460911)) (node (lf 1826911) (lf 1130525563401519142) (lf 1826911) (lf 1826911)) (lf 3375413)) (node (node (lf 48929945329673) (lf 8265042159511796252716) (lf 48929945329673) (lf 48929945329673)) (node (lf 35738356244535) (lf 1008916274136957000) (lf 35738356244535) (lf 35738356244535)) (node (lf 1108016365720846534) (lf 7010555456314998652936) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3359091)) (node (node (lf 2885984291) (lf 8412616116499787612212) (lf 2885984291) (lf 2885984291)) (node (lf 118210990497987) (lf 9150621006130030886998) (lf 118210990497987) (lf 118210990497987)) (node (lf 2056439) (lf 891795195497594902) (lf 2056439) (lf 2056439)) (lf 105557411708939))) (node (node (node (lf 1368199) (lf 7084360455804573614104) (lf 1368199) (lf 1368199)) (node (lf 1351104630041640972) (lf 1116992771199811638) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1728659) (lf 1130496975025029142) (lf 1728659) (lf 1728659)) (node (lf 3244301) (lf 1071961172301512766) (lf 3244301) (lf 3244301))) (node (node (lf 12013707411) (lf 1008889886529028120) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 8412616123096857378880) (lf 3959857203) (lf 3959857203)) (node (lf 1843297) (lf 1130514568956166192) (lf 1843297) (lf 1843297)) (lf 3309887)) (node (node (lf 10404224882845061103626) (lf 8855401020266358947884) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 175926222913568) (lf 8855473093253559795784) (lf 175926222913568) (lf 175926222913568)) (node (lf 13282196226605860044872) (lf 6272586616372495335436) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3383707)) (node (node (lf 55528894275619) (lf 8855401024664405458996) (lf 55528894275619) (lf 55528894275619)) (node (lf 57730333745223) (lf 136347495776346) (lf 57730333745223) (lf 57730333745223)) (node (lf 974951) (lf 10738270240) (lf 974951) (lf 974951)) (lf 1080969471201902599)))) (node (node (node (node (lf 286727) (lf 125351037075467) (lf 286727) (lf 286727)) (node (lf 8412526040113556504708) (lf 100061598400566) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99740291233317385788735498) (lf 1130485978969063432) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17181909238) (lf 11140923430) (lf 17181909238) (lf 17181909238))) (node (node (lf 9887797105876965343236) (lf 864774695634288664) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 4228259887) (lf 105560230330426) (lf 4228259887) (lf 4228259887)) (node (lf 999917328870719638) (lf 1130525562596212762) (lf 999917328870719638) (lf 999917328870719638)) (lf 3195163)) (node (node (lf 12147957909) (lf 8855247897879028072492) (lf 12147957909) (lf 12147957909)) (node (lf 1499191) (lf 1035933474257322048) (lf 1499191) (lf 1499191)) (node (lf 15504007331) (lf 138001997561926) (lf 15504007331) (lf 15504007331)) (lf 3490139)) (node (node (lf 2214846491) (lf 7084369478396991160372) (lf 2214846491) (lf 2214846491)) (node (lf 13624713411) (lf 123152416637004) (lf 13624713411) (lf 13624713411)) (node (lf 7449927727) (lf 9396092940) (lf 7449927727) (lf 7449927727)) (lf 1116976279532273688))) (node (node (node (lf 1597603) (lf 123151745499147) (lf 1597603) (lf 1597603)) (node (lf 11208532105) (lf 900819986133090358) (lf 11208532105) (lf 11208532105)) (node (lf 1695947) (lf 1130488178260787212) (lf 1695947) (lf 1695947)) (node (lf 17249018049) (lf 108863462883376) (lf 17249018049) (lf 17249018049))) (node (node (lf 1433735) (lf 7896107267041817853976) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 7114162234) (lf 16040452263) (lf 16040452263)) (node (lf 12691792317210438467608) (lf 16845668388) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3195179)) (node (node (lf 7896026202252887867526) (lf 1080958476085575724) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638576050203) (lf 1026930672914759752) (lf 34638576050203) (lf 34638576050203)) (node (lf 61029942616163) (lf 7453115184498247565320) (lf 61029942616163) (lf 61029942616163)) (lf 3391851)) (node (node (lf 10625756967207516225552) (lf 864790089602433076) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15369576645) (lf 1080981565830021206) (lf 15369576645) (lf 15369576645)) (node (lf 16175194349) (lf 6493992586751244533782) (lf 16175194349) (lf 16175194349)) (lf 98961147199495))) (node (node (node (lf 10000375941) (lf 6641602569237720039448) (lf 10000375941) (lf 10000375941)) (node (lf 90068884532267570048622602) (lf 1116992771199696950) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16175079569) (lf 1130496974890811412) (lf 16175079569) (lf 16175079569)) (node (lf 3482023) (lf 130855440597066) (lf 3482023) (lf 3482023))) (node (node (lf 11879456905) (lf 8265105198911463276568) (lf 11879456905) (lf 11879456905)) (node (lf 11879686289) (lf 1035951066443415610) (lf 11879686289) (lf 11879686289)) (node (lf 6510338079) (lf 16845717546) (lf 6510338079) (lf 6510338079)) (lf 3506485)) (node (node (lf 88520954929301) (lf 9150485875051465343020) (lf 88520954929301) (lf 88520954929301)) (node (lf 96111964126363120197550110) (lf 1080973869248626760) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1108016365720617126) (lf 9127526408) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3252619)) (node (node (lf 11208532131) (lf 963869282075770932) (lf 11208532131) (lf 11208532131)) (node (lf 127008023060679) (lf 1035951066443415642) (lf 127008023060679) (lf 127008023060679)) (node (lf 2056419) (lf 93468823470106) (lf 2056419) (lf 2056419)) (lf 125351036928011))) (node (node (node (lf 79791760533807327459983364) (lf 810731501850624024) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 95119232770189) (lf 8855446061760190873654) (lf 95119232770189) (lf 95119232770189)) (node (lf 1720516) (lf 1130512368188047382) (lf 1720516) (lf 1720516)) (node (lf 3244303) (lf 1071965570348023878) (lf 3244303) (lf 3244303))) (node (node (lf 14161207443) (lf 1026904285038542872) (lf 14161207443) (lf 14161207443)) (node (lf 12282405043) (lf 9150485886046581620800) (lf 12282405043) (lf 12282405043)) (node (lf 6510288929) (lf 16845946950) (lf 6510288929) (lf 6510288929)) (lf 3440961)) (node (node (lf 1269906) (lf 1035922479141044268) (lf 1269906) (lf 1269906)) (node (lf 141300197744817) (lf 9150666034429723279432) (lf 141300197744817) (lf 141300197744817)) (node (lf 1630363545429098538) (lf 693631315408535564) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3539327)) (node (node (lf 55528894275589) (lf 1080962874132348980) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933166948361) (lf 8855464099248444571744) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986798647) (lf 765702102512386084) (lf 7986798647) (lf 7986798647)) (lf 109956263641095)))) (node (node (node (node (lf 548883) (lf 131948912148491) (lf 548883) (lf 548883)) (node (lf 10847144912193109417990) (lf 100062672142390) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13826089154) (lf 1130496974085505032) (lf 13826089154) (lf 13826089154)) (node (lf 2056429) (lf 8781505954281794551846) (lf 2056429) (lf 2056429))) (node (node (lf 11610988677) (lf 1008889885857628184) (lf 11610988677) (lf 11610988677)) (node (lf 7449468971) (lf 109957203165242) (lf 7449468971) (lf 7449468971)) (node (lf 9076798001593970114710) (lf 1130496975696117792) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178785)) (node (node (lf 1237015) (lf 819749696221659180) (lf 1237015) (lf 1237015)) (node (lf 11437512780695877238806) (lf 8412724209487914467392) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 57731139018789) (lf 138002265997386) (lf 57731139018789) (lf 57731139018789)) (lf 3514795)) (node (node (lf 2080595991) (lf 8412535051706494795828) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 1080989262411497548) (lf 14161600707) (lf 14161600707)) (node (lf 131957436235982) (lf 909804096448970764) (lf 131957436235982) (lf 131957436235982)) (lf 94567060308012))) (node (node (node (lf 2483101701) (lf 7114276871) (lf 2483101701) (lf 2483101701)) (node (lf 11812520100) (lf 8412616117599299239990) (lf 11812520100) (lf 11812520100)) (node (lf 13893198023) (lf 1130496974353940492) (lf 13893198023) (lf 13893198023)) (node (lf 1157561459784024256) (lf 855780692129726512) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1187857) (lf 8486403077401597247512) (lf 1187857) (lf 1187857)) (node (lf 35737416605713) (lf 1008923970718318650) (lf 35737416605713) (lf 35737416605713)) (node (lf 6376087579) (lf 1130534359360454692) (lf 6376087579) (lf 6376087579)) (lf 3391789)) (node (node (lf 18143619768341) (lf 7896071249239915102252) (lf 18143619768341) (lf 18143619768341)) (node (lf 1414162721943142426) (lf 1117002666804346952) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 56631493189671) (lf 8191029983444245594120) (lf 56631493189671) (lf 56631493189671)) (lf 3285391)) (node (node (lf 12953329809) (lf 8412580087702768582708) (lf 12953329809) (lf 12953329809)) (node (lf 1026930679425286276) (lf 1008923971389489238) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 17248952497) (lf 108861718052886) (lf 17248952497) (lf 17248952497)) (lf 1026919677798285323))) (node (node (node (lf 13221666949) (lf 774702704831594520) (lf 13221666949) (lf 13221666949)) (node (lf 11544125602) (lf 963870382929657910) (lf 11544125602) (lf 11544125602)) (node (lf 131956429406352) (lf 1130512368053829652) (lf 131956429406352) (lf 131956429406352)) (node (lf 3178761) (lf 14899019870) (lf 3178761) (lf 3178761))) (node (node (lf 1450129) (lf 9150548914451132366872) (lf 1450129) (lf 1450129)) (node (lf 132503030833297) (lf 1080989262411497530) (lf 132503030833297) (lf 132503030833297)) (node (lf 6376054815) (lf 1130514568553513002) (lf 6376054815) (lf 6376054815)) (lf 3424567)) (node (node (lf 720660063086346376) (lf 1026915279751970860) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12886466734) (lf 1008916274808094792) (lf 12886466734) (lf 12886466734)) (node (lf 57731273498697) (lf 8191210127429340741640) (lf 57731273498697) (lf 57731273498697)) (lf 3449251)) (node (node (lf 11476983971) (lf 1035926877187440692) (lf 11476983971) (lf 11476983971)) (node (lf 7896134315035445444742) (lf 1035953265466703962) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1859763) (lf 10335617050) (lf 1859763) (lf 1859763)) (lf 900825487650652224))) (node (node (node (lf 10268778629) (lf 8855247886883911794712) (lf 10268778629) (lf 10268778629)) (node (lf 130304007577741) (lf 8855464076158700388406) (lf 130304007577741) (lf 130304007577741)) (node (lf 1761367) (lf 1130534358420930582) (lf 1761367) (lf 1761367)) (lf 3178773)) (node (node (lf 29138736029701) (lf 8855473066865280729112) (lf 29138736029701) (lf 29138736029701)) (node (lf 12282388627) (lf 1026926274868248640) (lf 12282388627) (lf 12282388627)) (node (lf 17248821409) (lf 2056296) (lf 17248821409) (lf 17248821409)) (lf 3227973)) (node (node (lf 10403094669) (lf 8412724198492798189612) (lf 10403094669) (lf 10403094669)) (node (lf 1153027620231151792) (lf 1035945568885194828) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16175177901) (lf 738667311682322444) (lf 16175177901) (lf 16175177901)) (lf 819738704125280280)) (node (node (lf 15369281699) (lf 8855446060660679245876) (lf 15369281699) (lf 15369281699)) (node (lf 13490512069) (lf 1080987063388291168) (lf 13490512069) (lf 13490512069)) (node (lf 16712130743) (lf 11006574628) (lf 16712130743) (lf 16712130743)) (lf 963880277192015883)))) (node (node (node (node (lf 1204357) (lf 117656804606038) (lf 1204357) (lf 1204357)) (node (lf 15503515811) (lf 864791189114060854) (lf 15503515811) (lf 15503515811)) (node (lf 5167947789) (lf 1130512367248523272) (lf 5167947789) (lf 5167947789)) (node (lf 1941693) (lf 792726999885283370) (lf 1941693) (lf 1941693))) (node (node (lf 253963) (lf 7379562404179991855128) (lf 253963) (lf 253963)) (node (lf 11879702699) (lf 109958276907066) (lf 11879702699) (lf 11879702699)) (node (lf 66526426882121) (lf 1130512368859136032) (lf 66526426882121) (lf 66526426882121)) (lf 3227941)) (node (node (lf 84023517546404981246148614) (lf 9150404810258172526636) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802505322647) (lf 1026926275271098432) (lf 135802505322647) (lf 135802505322647)) (node (lf 1603338648727093284) (lf 138003608223832) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3457381)) (node (node (lf 6375596055) (lf 900818886352912436) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 1117019159478976588) (lf 1613893) (lf 1613893)) (node (lf 1080995317645164718) (lf 91269397528596) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 94564040146955))) (node (node (node (lf 4630618117) (lf 136347495645195) (lf 4630618117) (lf 4630618117)) (node (lf 11812503688) (lf 9150485880549023481910) (lf 11812503688) (lf 11812503688)) (node (lf 16040714439) (lf 1130512367516958732) (lf 16040714439) (lf 16040714439)) (node (lf 3227907) (lf 122058542137406) (lf 3227907) (lf 3227907))) (node (node (lf 2214731785) (lf 83568924131352) (lf 2214731785) (lf 2214731785)) (node (lf 11216124826914795126800) (lf 1117010363385823290) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12765570287405265141786) (lf 1130507971215212582) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3178801)) (node (node (lf 48930482233367) (lf 864785693569187884) (lf 48930482233367) (lf 48930482233367)) (node (lf 12685058221) (lf 8486466154184659615816) (lf 12685058221) (lf 12685058221)) (node (lf 127008828350631) (lf 6493992579054663139336) (lf 127008828350631) (lf 127008828350631)) (lf 3441009)) (node (node (lf 123708011454609) (lf 900818886621462580) (lf 123708011454609) (lf 123708011454609)) (node (lf 98531217785703672605851654) (lf 1026938369899003990) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811091) (lf 130851950936086) (lf 811091) (lf 811091)) (lf 864791188308672523))) (node (node (node (lf 319495) (lf 774702705905336344) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 1026920777310224438) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107619411) (lf 1130488178931875862) (lf 6107619411) (lf 6107619411)) (node (lf 3293449) (lf 891817186803892286) (lf 3293449) (lf 3293449))) (node (node (lf 5570207763) (lf 83569997987864) (lf 5570207763) (lf 5570207763)) (node (lf 132504104607889) (lf 900825483691229248) (lf 132504104607889) (lf 132504104607889)) (node (lf 15034212566) (lf 1130534359763107882) (lf 15034212566) (lf 15034212566)) (lf 3440955)) (node (node (lf 87971199107208) (lf 1116987273641558060) (lf 87971199107208) (lf 87971199107208)) (node (lf 35738356162593) (lf 1026930673317609544) (lf 35738356162593) (lf 35738356162593)) (node (lf 66528037642341) (lf 6051207673089068548108) (lf 66528037642341) (lf 66528037642341)) (lf 3187075)) (node (node (lf 15235113123) (lf 963869282344288308) (lf 15235113123) (lf 15235113123)) (node (lf 8486466157489704943750) (lf 126450951569498) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 991351) (lf 7453250305681208459296) (lf 991351) (lf 991351)) (lf 1008911878707740736))) (node (node (node (lf 13490135177) (lf 7379517368183718068248) (lf 13490135177) (lf 13490135177)) (node (lf 8707709976289488486564) (lf 1080963973644107830) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48934106488855) (lf 1130496975293464602) (lf 48934106488855) (lf 48934106488855)) (lf 3162391)) (node (node (lf 12147925139) (lf 6715425585324827770924) (lf 12147925139) (lf 12147925139)) (node (lf 169328347856916) (lf 1116998268757835840) (lf 169328347856916) (lf 169328347856916)) (node (lf 7181475939) (lf 1130514569895690302) (lf 7181475939) (lf 7181475939)) (lf 3260743)) (node (node (lf 12684894357) (lf 8486529189186280128556) (lf 12684894357) (lf 12684894357)) (node (lf 1153027620096835744) (lf 123151745499212) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 62129856929895) (lf 765688908372852748) (lf 62129856929895) (lf 62129856929895)) (lf 900803497418096664)) (node (node (lf 11611185285) (lf 1035926877456089140) (lf 11611185285) (lf 11611185285)) (node (lf 110514207752328) (lf 1080989262411546724) (lf 110514207752328) (lf 110514207752328)) (node (lf 2039929) (lf 96768163708966) (lf 2039929) (lf 2039929)) (lf 1035937872303685639))))) (node (node (node (node (node (lf 155653) (lf 117656804573260) (lf 155653) (lf 155653)) (node (lf 99517413499013) (lf 9150666023434607001652) (lf 99517413499013) (lf 99517413499013)) (node (lf 58829979639883) (lf 1117024657037197418) (lf 58829979639883) (lf 58829979639883)) (node (lf 206716307046488) (lf 111061815083046) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 614411) (lf 819738702179123224) (lf 614411) (lf 614411)) (node (lf 1433647) (lf 1008911876090232890) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215052822) (lf 1130512368456482842) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3326231)) (node (node (lf 1253525) (lf 810742496966901804) (lf 1253525) (lf 1253525)) (node (lf 99517749035156) (lf 8855401031261475225664) (lf 99517749035156) (lf 99517749035156)) (node (lf 15369789635) (lf 138001863344196) (lf 15369789635) (lf 15369789635)) (lf 3359063)) (node (node (lf 103364831690892) (lf 1080958476085968940) (lf 103364831690892) (lf 103364831690892)) (node (lf 5033746499) (lf 136347495645260) (lf 5033746499) (lf 5033746499)) (node (lf 7449960551) (lf 104463000387596) (lf 7449960551) (lf 7449960551)) (lf 1026904284635267083))) (node (node (node (lf 1597575) (lf 1117010364392734806) (lf 1597575) (lf 1597575)) (node (lf 127005875364007) (lf 864791191127326774) (lf 127005875364007) (lf 127005875364007)) (node (lf 6375989319) (lf 1130534357481406472) (lf 6375989319) (lf 6375989319)) (node (lf 210014640521278) (lf 7453367404769078444074) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1187975) (lf 8486367048604578218008) (lf 1187975) (lf 1187975)) (node (lf 12819226795) (lf 123151745384506) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769369) (lf 1130494776941264932) (lf 66526963769369) (lf 66526963769369)) (lf 3260711)) (node (node (lf 118209782145171) (lf 1026915279751823404) (lf 118209782145171) (lf 118209782145171)) (node (lf 1107986125593821334) (lf 963880277192048712) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1062975421309026468) (lf 6051162634893771505672) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3457383)) (node (node (lf 53330676293657) (lf 1080962874132086836) (lf 53330676293657) (lf 53330676293657)) (node (lf 13490495683) (lf 1026938369496268886) (lf 13490495683) (lf 13490495683)) (node (lf 1657386792662138928) (lf 999880487445659668) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 864790088797028363))) (node (node (node (lf 10000343173) (lf 1117015861950873696) (lf 10000343173) (lf 10000343173)) (node (lf 58827831861283) (lf 1035927976699068470) (lf 58827831861283) (lf 58827831861283)) (node (lf 16175079625) (lf 1130485979774369812) (lf 16175079625) (lf 16175079625)) (node (lf 3326211) (lf 13288407110) (lf 3326211) (lf 3326211))) (node (node (lf 11879456909) (lf 1080947480969445400) (lf 11879456909) (lf 11879456909)) (node (lf 16174686383) (lf 131948912263226) (lf 16174686383) (lf 16174686383)) (node (lf 53332690034775) (lf 137999850209318) (lf 53332690034775) (lf 53332690034775)) (lf 3391797)) (node (node (lf 48930482233353) (lf 8412616112101741101100) (lf 48930482233353) (lf 48930482233353)) (node (lf 4362592315) (lf 1026930672914874440) (lf 4362592315) (lf 4362592315)) (node (lf 1108016365720846502) (lf 104462731952136) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3391859)) (node (node (lf 2886000675) (lf 8486403092794760036404) (lf 2886000675) (lf 2886000675)) (node (lf 127007083520195) (lf 1080981565830152278) (lf 127007083520195) (lf 127007083520195)) (node (lf 2023651) (lf 999881586957287446) (lf 2023651) (lf 2023651)) (lf 109955995090955))) (node (node (node (lf 1630343) (lf 7379508360984463310872) (lf 1630343) (lf 1630343)) (node (lf 97318390292645) (lf 8412724203990356328502) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134467) (lf 1130500273559961622) (lf 14430134467) (lf 14430134467)) (node (lf 3260685) (lf 1071961172301643838) (lf 3260685) (lf 3260685))) (node (node (lf 14161191059) (lf 8855446045267516456984) (lf 14161191059) (lf 14161191059)) (node (lf 3557187603) (lf 8486403099391829803072) (lf 3557187603) (lf 3557187603)) (node (lf 6510338137) (lf 1130525564072607792) (lf 6510338137) (lf 6510338137)) (lf 3350935)) (node (node (lf 10404368998033136959498) (lf 9150548925446248644652) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115691421873) (lf 9150620998433449492552) (lf 106115691421873) (lf 106115691421873)) (node (lf 61030076801067) (lf 7010456379322219577356) (lf 61030076801067) (lf 61030076801067)) (lf 3408255)) (node (node (lf 29140078338053) (lf 1008905279020679220) (lf 29140078338053) (lf 29140078338053)) (node (lf 48933166964745) (lf 1117024657037197402) (lf 48933166964745) (lf 48933166964745)) (node (lf 974935) (lf 130852622024736) (lf 974935) (lf 974935)) (lf 1080969472745799744)))) (node (node (node (node (lf 155659) (lf 126450682920971) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 1008906378532044854) (lf 1368103) (lf 1368103)) (node (lf 13826089154) (lf 1130488177992351752) (lf 13826089154) (lf 13826089154)) (node (lf 2040054) (lf 130853024677926) (lf 2040054) (lf 2040054))) (node (node (lf 81000834017446539126980612) (lf 900803493190123544) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449485359) (lf 1116998268757737530) (lf 7449485359) (lf 7449485359)) (node (lf 1108007568553951382) (lf 137999044902938) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3244315)) (node (node (lf 1220741) (lf 9150395803058917769260) (lf 1220741) (lf 1220741)) (node (lf 34638307581975) (lf 105560230543424) (lf 34638307581975) (lf 34638307581975)) (node (lf 1035953273856082082) (lf 1130525565549002822) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3211615)) (node (node (lf 2214846487) (lf 7379517383576880857140) (lf 2214846487) (lf 2214846487)) (node (lf 14161584323) (lf 1080987063388209228) (lf 14161584323) (lf 14161584323)) (node (lf 110620845065368920025317422) (lf 130851279847436) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 810742494416699403))) (node (node (node (lf 873787397950718084) (lf 125351037190155) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11879637129) (lf 7896107283534492270646) (lf 11879637129) (lf 11879637129)) (node (lf 1695943) (lf 1130491476795719692) (lf 1695943) (lf 1695943)) (node (lf 17248952545) (lf 11811881008) (lf 17248952545) (lf 17248952545))) (node (node (lf 1695879) (lf 900803494398197784) (lf 1695879) (lf 1695879)) (node (lf 16040583343) (lf 131948912148538) (lf 16040583343) (lf 16040583343)) (node (lf 103972048137830297584074776) (lf 1130507971080994852) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3244331)) (node (node (lf 963870386017198214) (lf 1116987273641410604) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1414164371814629418) (lf 1035937872303718472) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 61029942616135) (lf 81372987424776) (lf 61029942616135) (lf 61029942616135)) (lf 3441003)) (node (node (lf 87046201075363972919787536) (lf 7896071253637961613364) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13490495621) (lf 1117010363385856086) (lf 13490495621) (lf 13490495621)) (node (lf 17248952559) (lf 91269531746326) (lf 17248952559) (lf 17248952559)) (lf 98965106819124))) (node (node (node (lf 11074117765) (lf 7379472332187444281368) (lf 11074117765) (lf 11074117765)) (node (lf 95669055742114) (lf 963870381855916086) (lf 95669055742114) (lf 95669055742114)) (node (lf 131956429406408) (lf 1130500273425743892) (lf 131956429406408) (lf 131956429406408)) (node (lf 3514795) (lf 14898937944) (lf 3514795) (lf 3514795))) (node (node (lf 1187977) (lf 8412679151501408124952) (lf 1187977) (lf 1187977)) (node (lf 16174686381) (lf 123152416636986) (lf 16174686381) (lf 16174686381)) (node (lf 6376087639) (lf 1130507971483648042) (lf 6376087639) (lf 6376087639)) (lf 3522869)) (node (node (lf 84122774184073) (lf 963864884029259820) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115691372719) (lf 1117002666804461640) (lf 106115691372719) (lf 106115691372719)) (node (lf 9076870067985174806694) (lf 122054918258696) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375481)) (node (node (lf 11476967587) (lf 98962086920244) (lf 11476967587) (lf 11476967587)) (node (lf 127007486173379) (lf 123152416637018) (lf 127007486173379) (lf 127007486173379)) (node (lf 2056403) (lf 7453250302382673575962) (lf 2056403) (lf 2056403)) (lf 9060565050))) (node (node (node (lf 9740205138888510980100) (lf 8264952076524132401176) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130303739125925) (lf 9150593966940080570422) (lf 130303739125925) (lf 130303739125925)) (node (lf 1720468) (lf 1130514567211335702) (lf 1720468) (lf 1720468)) (node (lf 3260687) (lf 8781650087062056714310) (lf 3260687) (lf 3260687))) (node (node (lf 14161240211) (lf 8855464059666025971736) (lf 14161240211) (lf 14161240211)) (node (lf 12148170915) (lf 963875879145537600) (lf 12148170915) (lf 12148170915)) (node (lf 17248821471) (lf 16845979722) (lf 17248821471) (lf 17248821471)) (lf 3473729)) (node (node (lf 10805797013) (lf 94565114265644) (lf 10805797013) (lf 10805797013)) (node (lf 106115557105825) (lf 117653784674380) (lf 106115557105825) (lf 106115557105825)) (node (lf 1630363545428901930) (lf 8781343810401557757964) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 774702701744422923)) (node (node (lf 10773348923200854310916) (lf 1116991671688183860) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259970569) (lf 9150612004428334268512) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986667575) (lf 765702103586127908) (lf 7986667575) (lf 7986667575)) (lf 109960223096904)))) (node (node (node (node (lf 548899) (lf 136348502523980) (lf 548899) (lf 548899)) (node (lf 88859811120685952352403462) (lf 1080963973643714614) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5167996997) (lf 1130500272620437512) (lf 5167996997) (lf 5167996997)) (node (lf 2056381) (lf 999890383050309670) (lf 2056381) (lf 2056381))) (node (node (lf 94567664820356) (lf 1035911484024504344) (lf 94567664820356) (lf 94567664820356)) (node (lf 4228243495) (lf 1008916274136809530) (lf 4228243495) (lf 4228243495)) (node (lf 53332287348809) (lf 1130500274231050272) (lf 53332287348809) (lf 53332287348809)) (lf 3211553)) (node (node (lf 47832447000599) (lf 8412535047308448284716) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015642841239) (lf 8486511185782886891584) (lf 105015642841239) (lf 105015642841239)) (node (lf 1603338648727339076) (lf 1130525565817438282) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3375461)) (node (node (lf 4228112411) (lf 8855256909476329340980) (lf 4228112411) (lf 4228112411)) (node (lf 15235342531) (lf 1117018059967332428) (lf 15235342531) (lf 15235342531)) (node (lf 131957436235950) (lf 82473304375316) (lf 131957436235950) (lf 131957436235950)) (lf 94563100622859))) (node (node (node (lf 4630585349) (lf 9060565082) (lf 4630585349) (lf 4630585349)) (node (lf 96768164659336) (lf 8486403093894271664182) (lf 96768164659336) (lf 96768164659336)) (node (lf 14966972619) (lf 1130500272888872972) (lf 14966972619) (lf 14966972619)) (node (lf 3187075) (lf 108864402407486) (lf 3187075) (lf 3187075))) (node (node (lf 1140957193) (lf 8855337958876459368472) (lf 1140957193) (lf 1140957193)) (node (lf 62126769446957) (lf 1026938369496236090) (lf 62126769446957) (lf 62126769446957)) (node (lf 6107521051) (lf 1130496976098770982) (lf 6107521051) (lf 6107521051)) (lf 3440941)) (node (node (lf 13745439023113) (lf 864785692495446060) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559221) (lf 963880277460566088) (lf 12953559221) (lf 12953559221)) (node (lf 61029808136231) (lf 84671522357256) (lf 61029808136231) (lf 61029808136231)) (lf 3309935)) (node (node (lf 15100813457) (lf 8486367063997741006900) (lf 15100813457) (lf 15100813457)) (node (lf 1630279) (lf 8855446079352376918102) (lf 1630279) (lf 1630279)) (node (lf 1153054011731837104) (lf 10067050518) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 1080962874132037643))) (node (node (node (lf 13221798021) (lf 8264916047727113371672) (lf 13221798021) (lf 13221798021)) (node (lf 11678343330) (lf 8855401025763917086774) (lf 11678343330) (lf 11678343330)) (node (lf 1080987069697294480) (lf 1130514567077117972) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 3211529) (lf 15972810856) (lf 3211529) (lf 3211529))) (node (node (lf 1204243) (lf 1008889885857890328) (lf 1204243) (lf 1204243)) (node (lf 12953460881) (lf 126450951569466) (lf 12953460881) (lf 12953460881)) (node (lf 105784551419033653416149022) (lf 138000118513706) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3522871)) (node (node (lf 720660063086346376) (lf 1035922479140929580) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105565935550638) (lf 8855446071655795523656) (lf 105565935550638) (lf 105565935550638)) (node (lf 66528037642343) (lf 8781505937789120135176) (lf 66528037642343) (lf 66528037642343)) (lf 3473785)) (node (node (lf 12013854883) (lf 98963160662068) (lf 12013854883) (lf 12013854883)) (node (lf 8486430125394151096454) (lf 125351439925338) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1728691) (lf 891797394520850458) (lf 1728691) (lf 1728691)) (lf 105562176585792))) (node (node (node (lf 13490004101) (lf 9150395792063801491480) (lf 13490004101) (lf 13490004101)) (node (lf 103915460010125) (lf 1035927976967716918) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232775721043) (lf 1130491477735243802) (lf 52232775721043) (lf 52232775721043)) (lf 3195157)) (node (node (lf 10182836929063844724740) (lf 1080947480969691160) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 819754100241744018) (lf 1035933474257207360) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 140752589668512) (lf 16846274670) (lf 140752589668512) (lf 140752589668512)) (lf 3162439)) (node (node (lf 12684845205) (lf 8486511174787770613804) (lf 12684845205) (lf 12684845205)) (node (lf 1153027620231151776) (lf 117654858416204) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15906676909) (lf 91268860657676) (lf 15906676909) (lf 15906676909)) (lf 83566776221707)) (node (node (lf 99517413499043) (lf 8486529193584326639668) (lf 99517413499043) (lf 99517413499043)) (node (lf 110514274869385) (lf 1035953265735155812) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781975) (lf 11006705700) (lf 16577781975) (lf 16577781975)) (lf 1008916274136809479)))) (node (node (node (node (lf 1335429) (lf 1008923973335646294) (lf 1335429) (lf 1335429)) (node (lf 12282355879) (lf 864791190053584950) (lf 12282355879) (lf 12282355879)) (node (lf 1695823) (lf 1130514566271811592) (lf 1695823) (lf 1695823)) (node (lf 140754267504828) (lf 104465013653546) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 385055) (lf 7896071238244798824472) (lf 385055) (lf 385055)) (node (lf 11879702695) (lf 1080973869248479290) (lf 11879702695) (lf 11879702695)) (node (lf 48934106505241) (lf 1130514567882424352) (lf 48934106505241) (lf 48934106505241)) (lf 3260709)) (node (node (lf 84023517546408279781031942) (lf 864785690750566444) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135801968320663) (lf 8855464081656258527296) (lf 135801968320663) (lf 135801968320663)) (node (lf 125909316706469) (lf 138004682096728) (lf 125909316706469) (lf 125909316706469)) (lf 3539301)) (node (node (lf 6375858207) (lf 98961147248692) (lf 6375858207) (lf 6375858207)) (node (lf 55530236715075) (lf 131948912394316) (lf 55530236715075) (lf 55530236715075)) (node (lf 131407076245678) (lf 7453250299084138692628) (lf 131407076245678) (lf 131407076245678)) (lf 1008900880973791239))) (node (node (node (lf 2483200005) (lf 1026943869403299936) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 963870381587398710) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 1130514566540247052) (lf 16040845519) (lf 16040845519)) (node (lf 3252619) (lf 12751536190) (lf 3252619) (lf 3252619))) (node (node (lf 3288473609) (lf 1008889885857775640) (lf 3288473609) (lf 3288473609)) (node (lf 11216124835161333678096) (lf 123151745499194) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 794715) (lf 1130512369261789222) (lf 794715) (lf 794715)) (lf 3211569)) (node (node (lf 48929945346057) (lf 900814488574951468) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548469) (lf 963880278534307912) (lf 1548469) (lf 1548469)) (node (lf 135805726941351) (lf 91268592222216) (lf 135805726941351) (lf 135805726941351)) (lf 3457393)) (node (node (lf 1008911880453030032) (lf 7896107282434980642868) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 98531217821732469624815622) (lf 8855464093750886432854) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811059) (lf 7305766419586253045782) (lf 811059) (lf 811059)) (lf 900819990092513334))) (node (node (node (lf 581639) (lf 8855211858086892765208) (lf 581639) (lf 581639)) (node (lf 24741897609229) (lf 1035927976699183158) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839151171) (lf 1130491477466808342) (lf 5839151171) (lf 5839151171)) (node (lf 3326217) (lf 8781541996272953114686) (lf 3326217) (lf 3326217))) (node (node (lf 1812127763) (lf 1080947480969560088) (lf 1812127763) (lf 1812127763)) (node (lf 8855301943827497320592) (lf 7896107289032050409536) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15034212558) (lf 16845766704) (lf 15034212558) (lf 15034212558)) (lf 3473723)) (node (node (lf 87971199090824) (lf 963864884297777196) (lf 87971199090824) (lf 87971199090824)) (node (lf 175926223028272) (lf 8855464086054305038408) (lf 175926223028272) (lf 175926223028272)) (node (lf 62129454227529) (lf 6272568601973985820684) (lf 62129454227529) (lf 62129454227529)) (lf 3219847)) (node (node (lf 8338730055520019054755) (lf 8265105214304626065460) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 1080990361923141722) (lf 1646665) (lf 1646665)) (node (lf 8121147495) (lf 104464342564896) (lf 8121147495) (lf 8121147495)) (lf 1026926277217255488))) (node (node (node (lf 7379382255801213173892) (lf 819738700165857304) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8707655931444491223180) (lf 9150666024534118629430) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 47834326425623) (lf 1130500273828397082) (lf 47834326425623) (lf 47834326425623)) (lf 3211543)) (node (node (lf 1220755) (lf 810742494819418156) (lf 1220755) (lf 1220755)) (node (lf 1387137825643986964) (lf 963875879414054976) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6778806339) (lf 138001460691006) (lf 6778806339) (lf 6778806339)) (lf 3293511)) (node (node (lf 12684894349) (lf 1026915280154820652) (lf 12684894349) (lf 12684894349)) (node (lf 1597507) (lf 125351037190220) (lf 1597507) (lf 1597507)) (node (lf 7584211051) (lf 765688909446594572) (lf 7584211051) (lf 7584211051)) (lf 83571944030232)) (node (node (lf 15369347237) (lf 8855473082258443518004) (lf 15369347237) (lf 15369347237)) (node (lf 1663051) (lf 1117018059967381604) (lf 1663051) (lf 1663051)) (node (lf 66528440295513) (lf 8781442903887011250214) (lf 66528440295513) (lf 66528440295513)) (lf 1035937874518523976))))) (node (node (node (node (node (lf 286725) (lf 6040420363) (lf 286725) (lf 286725)) (node (lf 125905692565637) (lf 900819985864540214) (lf 125905692565637) (lf 125905692565637)) (node (lf 99739700883462732043010058) (lf 1130480481410842632) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17181909238) (lf 11140792358) (lf 17181909238) (lf 17181909238))) (node (node (lf 1155085) (lf 8855256894083166552088) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 1026926274868150330) (lf 3288719403) (lf 3288719403)) (node (lf 122609976533143) (lf 1130514567479771162) (lf 122609976533143) (lf 122609976533143)) (lf 3490073)) (node (node (lf 99516071190661) (lf 8412526040109193527340) (lf 99516071190661) (lf 99516071190661)) (node (lf 846776247694688404) (lf 1008911876090445888) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 15369789603) (lf 1130534361507938372) (lf 15369789603) (lf 15369789603)) (lf 3178841)) (node (node (lf 103364428988556) (lf 9150666019036560490540) (lf 103364428988556) (lf 103364428988556)) (node (lf 5570650179) (lf 1026943867054456908) (lf 5570650179) (lf 5570650179)) (node (lf 7449960527) (lf 111060070252556) (lf 7449960527) (lf 7449960527)) (lf 1035911486239457304))) (node (node (node (lf 1335443) (lf 123151745499143) (lf 1335443) (lf 1335443)) (node (lf 8486322024707295297670) (lf 8855301946572114755638) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731143) (lf 1130484879725854732) (lf 7449731143) (lf 7449731143)) (node (lf 17249018097) (lf 909820589123387434) (lf 17249018097) (lf 17249018097))) (node (node (lf 1433745) (lf 8855301930079440338968) (lf 1433745) (lf 1433745)) (node (lf 16040452267) (lf 125351037075514) (lf 16040452267) (lf 16040452267)) (node (lf 66526426767385) (lf 1130496975964553252) (lf 66526426767385) (lf 66526426767385)) (lf 3309863)) (node (node (lf 819738705199775878) (lf 1035922479140782124) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1107989974220062870) (lf 109957203198024) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 129757741613220) (lf 6272523563778688778248) (lf 129757741613220) (lf 129757741613220)) (lf 3178857)) (node (node (lf 10625612834976808763408) (lf 1116991671687921716) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 125907571876035) (lf 1035945568885227606) (lf 125907571876035) (lf 125907571876035)) (node (lf 202317723713584) (lf 87970996813846) (lf 202317723713584) (lf 202317723713584)) (lf 900818890580885556))) (node (node (node (lf 11074084997) (lf 125351439925259) (lf 11074084997) (lf 11074084997)) (node (lf 90067113590792198824411146) (lf 100062672289846) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15101141137) (lf 1130491477332590612) (lf 15101141137) (lf 15101141137)) (node (lf 3350935) (lf 130855172161606) (lf 3350935) (lf 3350935))) (node (node (lf 1187981) (lf 1116976278525280280) (lf 1187981) (lf 1187981)) (node (lf 132504104607919) (lf 136347495645242) (lf 132504104607919) (lf 132504104607919)) (node (lf 6510338139) (lf 1130534359494672422) (lf 6510338139) (lf 6510338139)) (lf 3424565)) (node (node (lf 10330573011789929414664) (lf 8486403088396713525292) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362592311) (lf 1035937872303833160) (lf 4362592311) (lf 4362592311)) (node (lf 1071983720075411622) (lf 108860778528776) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3424627)) (node (node (lf 3422871587) (lf 8855337974269622157364) (lf 3422871587) (lf 3422871587)) (node (lf 118211393167559) (lf 9150666042126304673878) (lf 118211393167559) (lf 118211393167559)) (node (lf 2023635) (lf 82470352125974) (lf 2023635) (lf 2023635)) (lf 117653516009483))) (node (node (node (lf 1122313) (lf 810731500911099928) (lf 1122313) (lf 1122313)) (node (lf 97318390292621) (lf 8486511180285328752694) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134419) (lf 16845553686) (lf 14430134419) (lf 14430134419)) (node (lf 3162383) (lf 999907975236354118) (lf 3162383) (lf 3162383))) (node (node (lf 10403111059) (lf 9150593950447406153752) (lf 10403111059) (lf 10403111059)) (node (lf 3959873587) (lf 900825485704495168) (lf 3959873587) (lf 3959873587)) (node (lf 6510338081) (lf 1130534360165761072) (lf 6510338081) (lf 6510338081)) (lf 3375425)) (node (node (lf 10404369013426501148682) (lf 1008900880974168108) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 106115691421857) (lf 1080973869248757832) (lf 106115691421857) (lf 106115691421857)) (node (lf 61030076604459) (lf 7453178237092054122508) (lf 61030076604459) (lf 61030076604459)) (lf 3441023)) (node (node (lf 55528894341157) (lf 1026919677798596660) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729259986953) (lf 8486529217773582450784) (lf 57729259986953) (lf 57729259986953)) (node (lf 974903) (lf 999887084515426336) (lf 974903) (lf 974903)) (lf 1080969471201902603)))) (node (node (node (node (lf 286731) (lf 7114162183) (lf 286731) (lf 286731)) (node (lf 10846928735012479320070) (lf 1026920777309962294) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1687755) (lf 1130491476527284232) (lf 1687755) (lf 1687755)) (node (lf 2097401) (lf 7305766428382346068006) (lf 2097401) (lf 2097401))) (node (node (lf 9887797121270128132100) (lf 83567984459800) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3154468903) (lf 109956263641146) (lf 3154468903) (lf 3154468903)) (node (lf 1108003719927611542) (lf 1130534358689366042) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3277083)) (node (node (lf 1482901) (lf 7379517379178834346028) (lf 1482901) (lf 1482901)) (node (lf 11437512784544503578662) (lf 1080969471202115648) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1876069) (lf 138001997692998) (lf 1876069) (lf 1876069)) (lf 3277151)) (node (node (lf 4228128799) (lf 819754093328646196) (lf 4228128799) (lf 4228128799)) (node (lf 15235326147) (lf 1117015860944044108) (lf 15235326147) (lf 15235326147)) (node (lf 132507192058063) (lf 7453340366678639755276) (lf 132507192058063) (lf 132507192058063)) (lf 819749693805658123))) (node (node (node (lf 872488965) (lf 126452897726554) (lf 872488965) (lf 872488965)) (node (lf 11879620745) (lf 900819987072614454) (lf 11879620745) (lf 11879620745)) (node (lf 1827023) (lf 1130493675819008012) (lf 1827023) (lf 1827023)) (node (lf 17248952513) (lf 11812012080) (lf 17248952513) (lf 17248952513))) (node (node (lf 1695919) (lf 8265042148516679974936) (lf 1695919) (lf 1695919)) (node (lf 1450033) (lf 136347495530554) (lf 1450033) (lf 1450033)) (node (lf 6376087635) (lf 1130514568150859812) (lf 6376087635) (lf 6376087635)) (lf 3260715)) (node (node (lf 963870385950048390) (lf 7379562415175108132908) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1414164371814629402) (lf 109958276939848) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 61029942616103) (lf 82472499068936) (lf 61029942616103) (lf 61029942616103)) (lf 3457387)) (node (node (lf 12953329817) (lf 864790090541957172) (lf 12953329817) (lf 12953329817)) (node (lf 125907571875973) (lf 8412724221582542372950) (lf 125907571875973) (lf 125907571875973)) (node (lf 16175194289) (lf 6494019608349008805910) (lf 16175194289) (lf 16175194289)) (lf 98961147199499))) (node (node (node (lf 13221601413) (lf 774702703892070424) (lf 13221601413) (lf 13221601413)) (node (lf 95669055742114) (lf 8265105215404137693238) (lf 95669055742114) (lf 95669055742114)) (node (lf 123159128375440) (lf 16845537300) (lf 123159128375440) (lf 123159128375440)) (node (lf 3547567) (lf 852056) (lf 3547567) (lf 3547567))) (node (node (lf 11879587985) (lf 963853890255241240) (lf 11879587985) (lf 11879587985)) (node (lf 106114751766673) (lf 1080987063388209210) (lf 106114751766673) (lf 106114751766673)) (node (lf 6376087583) (lf 1130511270018580522) (lf 6376087583) (lf 6376087583)) (lf 3359031)) (node (node (lf 88520954929289) (lf 94564040409132) (lf 88520954929289) (lf 88520954929289)) (node (lf 105565935550638) (lf 8412724213885960978504) (lf 105565935550638) (lf 105565935550638)) (node (lf 62129454243941) (lf 9127657480) (lf 62129454243941) (lf 62129454243941)) (lf 3408249)) (node (node (lf 12013838499) (lf 1008905279020564532) (lf 12013838499) (lf 12013838499)) (node (lf 127008023044291) (lf 1080987063388209242) (lf 127008023044291) (lf 127008023044291)) (node (lf 2056371) (lf 111061009776666) (lf 2056371) (lf 2056371)) (lf 7114014731))) (node (node (node (lf 9740205143286557491204) (lf 8412526029114077249560) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 130303739125901) (lf 8486529194683838267446) (lf 130303739125901) (lf 130303739125901)) (node (lf 14094467220) (lf 137998776336406) (lf 14094467220) (lf 14094467220)) (node (lf 3293455) (lf 1071978764487606360) (lf 3293455) (lf 3293455))) (node (node (lf 1220629) (lf 9150611964845915668504) (lf 1220629) (lf 1220629)) (node (lf 12148170899) (lf 105559156686912) (lf 12148170899) (lf 12148170899)) (node (lf 15101321377) (lf 2056280) (lf 15101321377) (lf 15101321377)) (lf 3522881)) (node (node (lf 10805797005) (lf 1080958476085837868) (lf 10805797005) (lf 10805797005)) (node (lf 141300197630113) (lf 1008923970718318668) (lf 141300197630113) (lf 141300197630113)) (node (lf 1630361895557480490) (lf 7453205258689818394636) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 810731499300257799)) (node (node (lf 11611185315) (lf 8412724202890844700724) (lf 11611185315) (lf 11611185315)) (node (lf 57730333745161) (lf 1035951066711900256) (lf 57730333745161) (lf 57730333745161)) (node (lf 16712130791) (lf 792723700276658212) (lf 16712130791) (lf 16712130791)) (lf 963880277192015879)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136347495530507) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745419427) (lf 1116992771199549494) (lf 11745419427) (lf 11745419427)) (node (lf 42336231399437) (lf 16845438984) (lf 42336231399437) (lf 42336231399437)) (node (lf 2105581) (lf 1071947978161979430) (lf 2105581) (lf 2105581))) (node (node (lf 139275) (lf 1080947480969297944) (lf 139275) (lf 139275)) (node (lf 7449468967) (lf 1026930672914726970) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769431) (lf 16845635616) (lf 66526963769431) (lf 66526963769431)) (lf 3244321)) (node (node (lf 84022336846697872777953286) (lf 819749697295401004) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 100617327796375) (lf 8855446067257749012544) (lf 100617327796375) (lf 100617327796375)) (node (lf 1603338648727339044) (lf 138002266128458) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3391845)) (node (node (lf 6375596059) (lf 9150404814656219037748) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 126450951569484) (lf 14161633475) (lf 14161633475)) (node (lf 1080995317645164718) (lf 8191029990041315360788) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 963864884028997643))) (node (node (node (lf 1409392645) (lf 7114276875) (lf 1409392645) (lf 1409392645)) (node (lf 11141415048) (lf 900819988146356278) (lf 11141415048) (lf 11141415048)) (node (lf 16040714443) (lf 16845471756) (lf 16040714443) (lf 16040714443)) (node (lf 3195139) (lf 111063425695806) (lf 3195139) (lf 3195139))) (node (node (lf 2214731789) (lf 9150485864056349065240) (lf 2214731789) (lf 2214731789)) (node (lf 62125695672337) (lf 1035945568885194810) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232909905947) (lf 1130500274633703462) (lf 52232909905947) (lf 52232909905947)) (lf 3457325)) (node (node (lf 48929945346069) (lf 8412580083304722071596) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953559213) (lf 8265105225299742343240) (lf 12953559213) (lf 12953559213)) (node (lf 108203214782563847118798918) (lf 87970057289736) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375473)) (node (node (lf 15101075617) (lf 8855301945472603127860) (lf 15101075617) (lf 15101075617)) (node (lf 56630687899719) (lf 9150593984532266614870) (lf 56630687899719) (lf 56630687899719)) (node (lf 974947) (lf 122055857782806) (lf 974947) (lf 974947)) (lf 100059450884103))) (node (node (node (lf 73735) (lf 8412490000317058220056) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 9150548930943806783542) (lf 1417261) (lf 1417261)) (node (lf 131956429357200) (lf 1130525562193559572) (lf 131956429357200) (lf 131956429357200)) (node (lf 3227913) (lf 891817185730150462) (lf 3227913) (lf 3227913))) (node (node (lf 1543675923) (lf 1026904284635807768) (lf 1543675923) (lf 1543675923)) (node (lf 16174817457) (lf 1080990361923141690) (lf 16174817457) (lf 16174817457)) (node (lf 123710025162959) (lf 1130525563669954602) (lf 123710025162959) (lf 123710025162959)) (lf 3359035)) (node (node (lf 87971199107220) (lf 94565114150956) (lf 87971199107220) (lf 87971199107220)) (node (lf 12819284142) (lf 9150593976835685220424) (lf 12819284142) (lf 12819284142)) (node (lf 62129454243913) (lf 8191246156226359771144) (lf 62129454243913) (lf 62129454243913)) (lf 3506553)) (node (node (lf 15235080355) (lf 1080962874132234292) (lf 15235080355) (lf 15235080355)) (node (lf 8486466154191170060422) (lf 1080989262411497562) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1126035161941164210) (lf 999883785980543002) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 963875882433953856))) (node (node (node (lf 10268844169) (lf 819738698957897752) (lf 10268844169) (lf 10268844169)) (node (lf 130303739076749) (lf 8855473083357955145782) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232775721031) (lf 1130493676758532122) (lf 52232775721031) (lf 52232775721031)) (lf 3227925)) (node (node (lf 1243006692703223812) (lf 1116976278525526040) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1482805) (lf 105560230428736) (lf 1482805) (lf 1482805)) (node (lf 1859683) (lf 1130511271360757822) (lf 1859683) (lf 1859683)) (lf 3211591)) (node (node (lf 12684845197) (lf 8855446056262632734764) (lf 12684845197) (lf 12684845197)) (node (lf 9445602264933595480224) (lf 1080981565829988428) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131957302001836) (lf 93467883945996) (lf 131957302001836) (lf 131957302001836)) (lf 864774700399067160)) (node (node (lf 125906229436579) (lf 8855464075059188760628) (lf 125906229436579) (lf 125906229436579)) (node (lf 13490512009) (lf 8855473108646722584676) (lf 13490512009) (lf 13490512009)) (node (lf 16577781943) (lf 130852890460196) (lf 16577781943) (lf 16577781943)) (lf 1008916276754251848)))) (node (node (node (node (lf 1597573) (lf 1035945568885194759) (lf 1597573) (lf 1597573)) (node (lf 15503581351) (lf 8265006136212335362102) (lf 15503581351) (lf 15503581351)) (node (lf 5302214727) (lf 137997836812296) (lf 5302214727) (lf 5302214727)) (node (lf 7449862207) (lf 11409227818) (lf 7449862207) (lf 7449862207))) (node (node (lf 647199) (lf 864774697379168280) (lf 647199) (lf 647199)) (node (lf 12819243183) (lf 1117002666804314170) (lf 12819243183) (lf 12819243183)) (node (lf 66526426882073) (lf 137999447425056) (lf 66526426882073) (lf 66526426882073)) (lf 3162407)) (node (node (lf 100615582834835) (lf 900814488306401324) (lf 100615582834835) (lf 100615582834835)) (node (lf 855784546461073558) (lf 1035933474525855808) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 129757741859012) (lf 138003608305758) (lf 129757741859012) (lf 129757741859012)) (lf 3359079)) (node (node (lf 1318945) (lf 1008905279020417076) (lf 1318945) (lf 1318945)) (node (lf 55530505150531) (lf 136347495776332) (lf 55530505150531) (lf 55530505150531)) (node (lf 1974385) (lf 9932832788) (lf 1974385) (lf 1974385)) (lf 819754097288069172))) (node (node (node (lf 4630683653) (lf 1035951068658057312) (lf 4630683653) (lf 4630683653)) (node (lf 32438747504683) (lf 100061598548022) (lf 32438747504683) (lf 32438747504683)) (node (lf 15101190345) (lf 1130525561656688652) (lf 15101190345) (lf 15101190345)) (node (lf 3260675) (lf 13154189380) (lf 3260675) (lf 3260675))) (node (node (lf 3288604689) (lf 1026904284635693080) (lf 3288604689) (lf 3288604689)) (node (lf 11879702701) (lf 125351037190202) (lf 11879702701) (lf 11879702701)) (node (lf 745549) (lf 1130514568285077542) (lf 745549) (lf 745549)) (lf 3244337)) (node (node (lf 18143619751945) (lf 7896107278036934131756) (lf 18143619751945) (lf 18143619751945)) (node (lf 1548461) (lf 8855401035659521736776) (lf 1548461) (lf 1548461)) (node (lf 131407143297191) (lf 6494019600652427411464) (lf 131407143297191) (lf 131407143297191)) (lf 3482023)) (node (node (lf 1335331) (lf 900818887560986676) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768226848774) (lf 1035945569153761366) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 679987) (lf 855766398478565398) (lf 679987) (lf 679987)) (lf 963870384875814966))) (node (node (node (lf 1122439) (lf 9150359763266782461976) (lf 1122439) (lf 1122439)) (node (lf 26941055082509) (lf 100062672404534) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761491) (lf 1130493676490096662) (lf 1761491) (lf 1761491)) (node (lf 3178765) (lf 909831584239665214) (lf 3178765) (lf 3178765))) (node (node (lf 10134659219) (lf 1116976278525394968) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 900825484630753344) (lf 1466419) (lf 1466419)) (node (lf 123160269340878) (lf 1130507971886301232) (lf 123160269340878) (lf 123160269340878)) (lf 3506491)) (node (node (lf 1269787) (lf 8265105209906579554348) (lf 1269787) (lf 1269787)) (node (lf 175926223028256) (lf 9150611991234194735176) (lf 175926223028256) (lf 175926223028256)) (node (lf 66527500738633) (lf 6493929530858903093260) (lf 66527500738633) (lf 66527500738633)) (lf 3416479)) (node (node (lf 1351717) (lf 8412679166894570913844) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 1117019159478976602) (lf 48933166964805) (lf 48933166964805)) (node (lf 8121147479) (lf 108862389141536) (lf 8121147479) (lf 8121147479)) (lf 1035933476472012864))) (node (node (node (lf 106507) (lf 819738701105381400) (lf 106507) (lf 106507)) (node (lf 8707709976289488486540) (lf 900825483422728250) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232641372183) (lf 16845586458) (lf 52232641372183) (lf 52232641372183)) (lf 3227927)) (node (node (lf 12147925139) (lf 7084360466799689891884) (lf 12147925139) (lf 12147925139)) (node (lf 169328347742228) (lf 8265105220901695832128) (lf 169328347742228) (lf 169328347742228)) (node (lf 7181492323) (lf 1130525565012131902) (lf 7181492323) (lf 7181492323)) (lf 3342663)) (node (node (lf 12684796045) (lf 8855464070661142249516) (lf 12684796045) (lf 12684796045)) (node (lf 4765294659) (lf 126450683035724) (lf 4765294659) (lf 4765294659)) (node (lf 7584211047) (lf 7453277316283856453644) (lf 7584211047) (lf 7584211047)) (lf 963853892201398296)) (node (node (lf 12148056197) (lf 9150620987438333214772) (lf 12148056197) (lf 12148056197)) (node (lf 50033081294923) (lf 9150666049822886068324) (lf 50033081294923) (lf 50033081294923)) (node (lf 1693419988264484952) (lf 104464745218086) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 1080973869248479239))))) (node (node (node (node (node (lf 548869) (lf 123151745384459) (lf 548869) (lf 548869)) (node (lf 125906229436549) (lf 100060658876470) (lf 125906229436549) (lf 125906229436549)) (node (lf 99740291179273090748661770) (lf 1130484879457419272) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17181909238) (lf 122056931524646) (lf 17181909238) (lf 17181909238))) (node (node (lf 9887652990688889487364) (lf 9150404799263056248856) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3288719399) (lf 1035933474257109050) (lf 3288719399) (lf 3288719399)) (node (lf 1108007568553951430) (lf 137999044771866) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3162395)) (node (node (lf 10268876933) (lf 8486313016404165951532) (lf 10268876933) (lf 10268876933)) (node (lf 103366241058964) (lf 1026926274868363328) (lf 103366241058964) (lf 103366241058964)) (node (lf 15504007363) (lf 1130514570432561222) (lf 15504007363) (lf 15504007363)) (lf 3277145)) (node (node (lf 103364831641740) (lf 819754092120686644) (lf 103364831641740) (lf 103364831641740)) (node (lf 13356277955) (lf 1035951066443415628) (lf 13356277955) (lf 13356277955)) (node (lf 7449960495) (lf 9395961868) (lf 7449960495) (lf 7449960495)) (lf 1080947480969019403))) (node (node (node (lf 1597587) (lf 123154362794074) (lf 1597587) (lf 1597587)) (node (lf 11879637157) (lf 9150449851752004452406) (lf 11879637157) (lf 11879637157)) (node (lf 7449862223) (lf 1130485979237498892) (lf 7449862223) (lf 7449862223)) (node (lf 17249018081) (lf 909820590197129258) (lf 17249018081) (lf 17249018081))) (node (node (lf 1695889) (lf 900803493458673688) (lf 1695889) (lf 1695889)) (node (lf 12819226791) (lf 126450682921018) (lf 12819226791) (lf 12819226791)) (node (lf 12691900407449987498056) (lf 1130500274499485732) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3162411)) (node (node (lf 963853893275631750) (lf 94565114003500) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9076653868811560468630) (lf 1008916274136842312) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892455) (lf 6493884492663606050824) (lf 1892455) (lf 1892455)) (lf 3359083)) (node (node (lf 10625756950164884619280) (lf 7379562419573154644020) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15369543875) (lf 117654858448982) (lf 15369543875) (lf 15369543875)) (node (lf 202317723664432) (lf 6272631657866327261206) (lf 202317723664432) (lf 202317723664432)) (lf 900818886352863243))) (node (node (node (lf 13221568645) (lf 131948912394247) (lf 13221568645) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 1080963973643862070) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16174882961) (lf 1130494775867523092) (lf 16174882961) (lf 16174882961)) (node (lf 3449251) (lf 13556842570) (lf 3449251) (lf 3449251))) (node (node (lf 10805715081) (lf 963853889181499416) (lf 10805715081) (lf 10805715081)) (node (lf 12953460909) (lf 1026943867054456890) (lf 12953460909) (lf 12953460909)) (node (lf 6510338135) (lf 1130500274902138922) (lf 6510338135) (lf 6510338135)) (lf 3473717)) (node (node (lf 10330573015638421438472) (lf 900814490588217388) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 4228341815) (lf 109958277054536) (lf 4228341815) (lf 4228341815)) (node (lf 1108012517094375590) (lf 111059801817096) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3539315)) (node (node (lf 6644097059) (lf 9150485879449511854132) (lf 6644097059) (lf 6644097059)) (node (lf 127007486189767) (lf 1026943867054456922) (lf 127007486189767) (lf 127007486189767)) (node (lf 2023603) (lf 91269800181786) (lf 2023603) (lf 2023603)) (lf 9060433978))) (node (node (node (lf 9739988966106397196292) (lf 7896017195049270280216) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130304007577771) (lf 1008906379203444790) (lf 130304007577771) (lf 130304007577771)) (node (lf 14161584277) (lf 1130507970141470742) (lf 14161584277) (lf 14161584277)) (node (lf 3211535) (lf 108858631192646) (lf 3211535) (lf 3211535))) (node (node (lf 12013723795) (lf 8486529178191163850776) (lf 12013723795) (lf 12013723795)) (node (lf 3959840787) (lf 8855337980866691924032) (lf 3959840787) (lf 3959840787)) (node (lf 53332690018337) (lf 16845881406) (lf 53332690018337) (lf 53332690018337)) (lf 3408193)) (node (node (lf 85232590957989897410068490) (lf 1026915279752085548) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691323553) (lf 1117002666804592712) (lf 106115691323553) (lf 106115691323553)) (node (lf 1630363545429098570) (lf 8191048000041778364428) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3473791)) (node (node (lf 55528357404677) (lf 98963160776756) (lf 55528357404677) (lf 55528357404677)) (node (lf 57730333745221) (lf 1026943867457142880) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798679) (lf 91270471270436) (lf 7986798679) (lf 7986798679)) (lf 1116998269764829248)))) (node (node (node (node (lf 286739) (lf 7114162187) (lf 286739) (lf 286739)) (node (lf 10847144907794593103878) (lf 1035927976698921014) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663170) (lf 1130494775062216712) (lf 1663170) (lf 1663170)) (node (lf 2105595) (lf 855775195645329446) (lf 2105595) (lf 2105595))) (node (node (lf 11611021453) (lf 83568923983896) (lf 11611021453) (lf 11611021453)) (node (lf 4228243499) (lf 963880277192015930) (lf 4228243499) (lf 4228243499)) (node (lf 1108007568553853078) (lf 1130494776672829472) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3293467)) (node (node (lf 12147925125) (lf 819749695282135084) (lf 12147925125) (lf 12147925125)) (node (lf 11437512784544503578646) (lf 1116998268757950528) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 57731139264549) (lf 1130534361642156102) (lf 57731139264549) (lf 57731139264549)) (lf 3318163)) (node (node (lf 6375612447) (lf 8264961099116549947444) (lf 6375612447) (lf 6375612447)) (node (lf 13624729795) (lf 1035953265466703948) (lf 13624729795) (lf 13624729795)) (node (lf 132507192058031) (lf 891789697939456012) (lf 132507192058031) (lf 132507192058031)) (lf 94561892663307))) (node (node (node (lf 1409359877) (lf 126450683035659) (lf 1409359877) (lf 1409359877)) (node (lf 96768164659336) (lf 8265042165009354391606) (lf 96768164659336) (lf 96768164659336)) (node (lf 1958095) (lf 1130494775330652172) (lf 1958095) (lf 1958095)) (node (lf 17248821441) (lf 130853695766576) (lf 17248821441) (lf 17248821441))) (node (node (lf 113261375783046) (lf 8412616101106624823320) (lf 113261375783046) (lf 113261375783046)) (node (lf 62126769446959) (lf 117653784674362) (lf 62126769446959) (lf 62126769446959)) (node (lf 6376087627) (lf 1130525563267301412) (lf 6376087627) (lf 6376087627)) (lf 3375405)) (node (node (lf 1253401) (lf 864785691555921964) (lf 1253401) (lf 1253401)) (node (lf 1414164371814563866) (lf 1080973869248512072) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 57731273252903) (lf 675614716802023432) (lf 57731273252903) (lf 57731273252903)) (lf 3244399)) (node (node (lf 15100813465) (lf 8265006135112823734324) (lf 15100813465) (lf 15100813465)) (node (lf 15369543813) (lf 8486511197877514797142) (lf 15369543813) (lf 15369543813)) (node (lf 16175177905) (lf 104463671476246) (lf 16175177905) (lf 16175177905)) (lf 1008905281637974068))) (node (node (node (lf 11074183301) (lf 7895981166252251250712) (lf 11074183301) (lf 11074183301)) (node (lf 11678351531) (lf 8486466144289054965814) (lf 11678351531) (lf 11678351531)) (node (lf 131955221397648) (lf 1130507970007253012) (lf 131955221397648) (lf 131955221397648)) (node (lf 3383707) (lf 15972810840) (lf 3383707) (lf 3383707))) (node (node (lf 1319057) (lf 8855401009271242670104) (lf 1319057) (lf 1319057)) (node (lf 132504104607917) (lf 1035953265466703930) (lf 132504104607917) (lf 132504104607917)) (node (lf 6376054863) (lf 1130512369530224682) (lf 6376054863) (lf 6376054863)) (lf 3408183)) (node (node (lf 88520954912905) (lf 1008900880974053420) (lf 88520954912905) (lf 88520954912905)) (node (lf 12886466742) (lf 8486511190180933402696) (lf 12886466742) (lf 12886466742)) (node (lf 66527500755045) (lf 130851011411976) (lf 66527500755045) (lf 66527500755045)) (lf 3424633)) (node (node (lf 15235063971) (lf 1026919677798481972) (lf 15235063971) (lf 15235063971)) (node (lf 127008023109831) (lf 1117015860944044122) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859795) (lf 10335485978) (lf 1859795) (lf 1859795)) (lf 131948912001035))) (node (node (node (lf 9740205143287027277830) (lf 8486313005409049673752) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 97318390243469) (lf 1026920777712959542) (lf 97318390243469) (lf 97318390243469)) (node (lf 1605780) (lf 1130525562327777302) (lf 1605780) (lf 1605780)) (node (lf 3326223) (lf 130849266532440) (lf 3326223) (lf 3326223))) (node (node (lf 29138736029715) (lf 1035911484293300248) (lf 29138736029715) (lf 29138736029715)) (node (lf 12282388643) (lf 1008911876090331200) (lf 12282388643) (lf 12282388643)) (node (lf 141302345490593) (lf 16846143582) (lf 141302345490593) (lf 141302345490593)) (lf 3547567)) (node (node (lf 12684894363) (lf 1116987273641672748) (lf 12684894363) (lf 12684894363)) (node (lf 869299194305052832) (lf 1026938369496236108) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16175177957) (lf 738667310608580620) (lf 16175177957) (lf 16175177957)) (lf 810731499300257803)) (node (node (lf 12148056227) (lf 8486511179185817124916) (lf 12148056227) (lf 12148056227)) (node (lf 12101532526851584983048) (lf 8855473106447699329120) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16712130775) (lf 792723701350400036) (lf 16712130775) (lf 16712130775)) (lf 963880280480464968)))) (node (node (node (node (lf 1106053) (lf 117653784674311) (lf 1106053) (lf 1106053)) (node (lf 12282290339) (lf 7379562420672666271798) (lf 12282290339) (lf 12282290339)) (node (lf 5167996941) (lf 1130507969201946632) (lf 5167996941) (lf 5167996941)) (node (lf 2105533) (lf 792726998811541546) (lf 2105533) (lf 2105533))) (node (node (lf 253969) (lf 1116976278525132824) (lf 253969) (lf 253969)) (node (lf 7449600047) (lf 1035937872303685690) (lf 7449600047) (lf 7449600047)) (node (lf 53332287348761) (lf 1130507970812559392) (lf 53332287348761) (lf 53332287348761)) (lf 3277089)) (node (node (lf 84023517438318590189256710) (lf 8855256905078282829868) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015642742935) (lf 8486529200181396406336) (lf 105015642742935) (lf 105015642742935)) (node (lf 1603336999258325028) (lf 1130534361910591562) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3424613)) (node (node (lf 4228112407) (lf 864790088797077556) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 1080990361923141708) (lf 15235375299) (lf 15235375299)) (node (lf 131957436039342) (lf 87970862596116) (lf 131957436039342) (lf 131957436039342)) (lf 94564040146951))) (node (node (node (lf 2483134469) (lf 131948912263175) (lf 2483134469) (lf 2483134469)) (node (lf 11812520072) (lf 8855337975369133785142) (lf 11812520072) (lf 11812520072)) (node (lf 14966972615) (lf 1130507969470382092) (lf 14966972615) (lf 14966972615)) (node (lf 3219847) (lf 12751405118) (lf 3219847) (lf 3219847))) (node (node (lf 3288473613) (lf 963853888912982040) (lf 3288473613) (lf 3288473613)) (node (lf 11215908654132681342992) (lf 1080981565829988410) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232909840411) (lf 16845684774) (lf 52232909840411) (lf 52232909840411)) (lf 3522861)) (node (node (lf 18143619768329) (lf 8486367059599694495788) (lf 18143619768329) (lf 18143619768329)) (node (lf 1581245) (lf 8412679177889687191624) (lf 1581245) (lf 1581245)) (node (lf 108203214782563847118798886) (lf 6272631650169745866760) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408241)) (node (node (lf 123708011454617) (lf 9150449850652492824628) (lf 123708011454617) (lf 123708011454617)) (node (lf 98530627489893313900199942) (lf 8486529212276024311894) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 974899) (lf 10067181590) (lf 974899) (lf 974899)) (lf 100064618299446))) (node (node (node (lf 188423) (lf 8486276976612030644248) (lf 188423) (lf 188423)) (node (lf 26941055131685) (lf 1008906378532306998) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 1130534358286712852) (lf 1728595) (lf 1728595)) (node (lf 3260681) (lf 8191246185913173721150) (lf 3260681) (lf 3260681))) (node (node (lf 1812111379) (lf 1035911484024766488) (lf 1812111379) (lf 1812111379)) (node (lf 16174686353) (lf 131948912394298) (lf 16174686353) (lf 16174686353)) (node (lf 123160269340878) (lf 138000118644778) (lf 123160269340878) (lf 123160269340878)) (lf 3391803)) (node (node (lf 84122707067016) (lf 1080958476085723180) (lf 84122707067016) (lf 84122707067016)) (node (lf 1581121) (lf 8486529204579442917448) (lf 1581121) (lf 1581121)) (node (lf 66527500755017) (lf 999873890375893000) (lf 66527500755017) (lf 66527500755017)) (lf 3539321)) (node (node (lf 12013887651) (lf 1116991671688069172) (lf 12013887651) (lf 12013887651)) (node (lf 8486466157489772093574) (lf 1117018059967332442) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2023543) (lf 91270202834976) (lf 2023543) (lf 2023543)) (lf 105562176700480))) (node (node (node (lf 13490069641) (lf 7084369463003828371480) (lf 13490069641) (lf 13490069641)) (node (lf 6936768500368374268044) (lf 9150620988537844842550) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232775720983) (lf 1130494776270176282) (lf 52232775720983) (lf 52232775720983)) (lf 3277077)) (node (node (lf 10268876947) (lf 9150666008041444212760) (lf 10268876947) (lf 10268876947)) (node (lf 169328347856932) (lf 1080969471202000960) (lf 169328347856932) (lf 169328347856932)) (node (lf 6913040483) (lf 1130512370872401982) (lf 6913040483) (lf 6913040483)) (lf 3227975)) (node (node (lf 10805747853) (lf 9150593961442522431532) (lf 10805747853) (lf 10805747853)) (node (lf 1153027620231053472) (lf 1117010363385823308) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1957999) (lf 7453250294686092181516) (lf 1957999) (lf 1957999)) (lf 864774695634010123)) (node (node (lf 12148121765) (lf 9150611980239078457396) (lf 12148121765) (lf 12148121765)) (node (lf 13490495625) (lf 9150621013826612281444) (lf 13490495625) (lf 13490495625)) (node (lf 16577650871) (lf 93469628776486) (lf 16577650871) (lf 16577650871)) (lf 1008916274136809483)))) (node (node (node (node (lf 1204359) (lf 1035945571099918422) (lf 1204359) (lf 1204359)) (node (lf 15503646887) (lf 8412580088802280210486) (lf 15503646887) (lf 15503646887)) (node (lf 6375989323) (lf 1130525561388253192) (lf 6375989323) (lf 6375989323)) (node (lf 210014640652382) (lf 11409358890) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 647215) (lf 8265006119719660945432) (lf 647215) (lf 647215)) (node (lf 16040468655) (lf 117653516156986) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769417) (lf 1130525562998865952) (lf 66526963769417) (lf 66526963769417)) (lf 3211559)) (node (node (lf 118207768879251) (lf 94563100737580) (lf 118207768879251) (lf 118207768879251)) (node (lf 1107989974220161190) (lf 8855473088855513284672) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 129757741858980) (lf 1130534363252768862) (lf 129757741858980) (lf 129757741858980)) (lf 3408231)) (node (node (lf 35736342749209) (lf 1026919677798334516) (lf 35736342749209) (lf 35736342749209)) (node (lf 55530505183301) (lf 1117024657037197388) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129856913457) (lf 9932963860) (lf 62129856913457) (lf 62129856913457)) (lf 819754091852234763))) (node (node (node (lf 4630814725) (lf 123154362876000) (lf 4630814725) (lf 4630814725)) (node (lf 58826892337187) (lf 1008906378532192310) (lf 58826892337187) (lf 58826892337187)) (node (lf 16174932169) (lf 137998105378828) (lf 16174932169) (lf 16174932169)) (node (lf 3293443) (lf 13288276038) (lf 3293443) (lf 3293443))) (node (node (lf 9731940489) (lf 1035911484024651800) (lf 9731940489) (lf 9731940489)) (node (lf 132503030849709) (lf 126450683035706) (lf 132503030849709) (lf 132503030849709)) (node (lf 794701) (lf 137999850078246) (lf 794701) (lf 794701)) (lf 3260721)) (node (node (lf 48930482233365) (lf 900814489514475564) (lf 48930482233365) (lf 48930482233365)) (node (lf 1564735) (lf 9150548940839411433544) (lf 1564735) (lf 1564735)) (node (lf 135805189808295) (lf 7453250292487068925960) (lf 135805189808295) (lf 135805189808295)) (lf 3539313)) (node (node (lf 2617548835) (lf 8265042163909842763828) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768159698950) (lf 8855473100950141190230) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1666396739890462770) (lf 8191210135125922136086) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1008906381149601846))) (node (node (node (lf 1237127) (lf 810731499703140376) (lf 1237127) (lf 1237127)) (node (lf 1351106279510458380) (lf 1080963973643976758) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1728707) (lf 1130494776001740822) (lf 1728707) (lf 1728707)) (node (lf 3195149) (lf 999903577189843006) (lf 3195149) (lf 3195149))) (node (node (lf 10403094675) (lf 8412724187497681911832) (lf 10403094675) (lf 10403094675)) (node (lf 3691421747) (lf 8265042170506912530496) (lf 3691421747) (lf 3691421747)) (node (lf 14967029966) (lf 1130512369932877872) (lf 14967029966) (lf 14967029966)) (lf 3522875)) (node (node (lf 50031738740763) (lf 8486466138791496826924) (lf 50031738740763) (lf 50031738740763)) (node (lf 1441187619047604256) (lf 1035937872572366920) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 66528037642313) (lf 6125012663782550487052) (lf 66528037642313) (lf 66528037642313)) (lf 3359103)) (node (node (lf 55528357404707) (lf 8486466143189543338036) (lf 55528357404707) (lf 55528357404707)) (node (lf 40136939708425) (lf 131948912394330) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121147447) (lf 10738139168) (lf 8121147447) (lf 8121147447)) (lf 105560230330375))) (node (node (node (lf 221195) (lf 8412535036313332006936) (lf 221195) (lf 221195)) (node (lf 8707709974640019669132) (lf 105558217064506) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 103367511432038939215151174) (lf 1130507970409906202) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3277079)) (node (node (lf 10268876933) (lf 7379508371979579588652) (lf 10268876933) (lf 10268876933)) (node (lf 103366241173668) (lf 8412679173491640680512) (lf 103366241173668) (lf 103366241173668)) (node (lf 7181459523) (lf 138001460822078) (lf 7181459523) (lf 7181459523)) (lf 3490121)) (node (node (lf 87971266199692) (lf 1035922479409578028) (lf 87971266199692) (lf 87971266199692)) (node (lf 5033730115) (lf 7114276940) (lf 5033730115) (lf 5033730115)) (node (lf 7584211023) (lf 792710506137124876) (lf 7584211023) (lf 7584211023)) (lf 83568923705351)) (node (node (lf 15369412773) (lf 1080962874132480052) (lf 15369412773) (lf 15369412773)) (node (lf 58829174317131) (lf 1117019159479009382) (lf 58829174317131) (lf 58829174317131)) (node (lf 206716307161192) (lf 107763280150566) (lf 206716307161192) (lf 206716307161192)) (lf 1080973869248479243))))))
set_option maxRecDepth 524288 in
private def p30279 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10a420646418516191432080bd017630346058c1b1d4615945ec46458842109468346419f3e190465d8c831a0e3e642b286a115a62f6431d815f1f5d19063228f990d4a3dc43208c1b0df63e5a322cc77197a15941c18ad317b20ee40af86fd014219143374f718d3a1a9431986410ca21bec7b84fb39e223eb47cf8cf319b60a2c6598ccf1822109405d80c51f6602b42068cd107060ee437986fb0c66190432886a500d600141074fb39e4a31e47b6805f06aa02bc184842d042233547d8c6a1032a18ec7d7c66901413eb6151824f04d208ba7d5c0a10cca19a4319863b0ca21bdc7b8cf7100d53ea605083b90cd23e9e3a486f69f4b09a41274fa38b960fdc2344fa18d4a1c3c37d4f9f80b2016c65d4f9d841e3e6e0de82529f33070c1074f9787060ee27cac6130c1e17342e0832306f20d3a7c9c27901253e461c1847d077d3e3e01282529f1b0a8c1294f8b82da324a7c4c1b509b53e1e24284de9f0710842128f4f99c23afc66f4f1199e60a9c7888f831e9e0d441aa831719b6183c309837906ae025c148808100c230d412c82b70d721aec31986370d4e197c74b80cf1ee602bc0b58429010e001401a82470aca314a7a7ccf31f063c447a58f29054e01847a7835106aa0c5c66d8c3506ae002420d80cf015d3d3e1538f4e8013020412c80b700113e1675f8d0a9f073c447a58f2919913e0606980db02d231e27bfcc831d7e32127bec067000604527bdc087056e3de632f8f778eb61aea7bac7490cf93dbe5908583163d3da633e8f5d8e9219a2788c2a71e223da47ae806119e6184c307835106aa02bc1ab8379062e05b47b582551ede3a5c7b9cf731912066462c4f73832206546374f6f9ede336a7b8c00707713dbe7b6841b001210ac05d86110c1e08a410f8c0b183216cc61084291d46167c2958bda80130a2c15b8f230d72002402b805b0c66318463486a71d7e091c2b28c6a9edb01fc0408c789ed7012c0494f69854e3d740308cf30c261844307827906a20d541ab83171e220de4057816d1ed233246328cdb18fa0a440c88f6a920f160c4834f6b80fe106c02b8f2301763cbc60a4f6999b63d9e654825719913d963ac86788987015c2614f6380ae00c405c81371ec3019c78ec0a11e3a19427afc47d02353c46309860f01823c427aec1d104a53d6e1f883b09ea70c241ab8f529eb30a7416383509eaf121c0934f55850e01640508f230cd20d5c31d834f0d420c241064f379e6e1a727a9c2b71d6a08327a8c7590d393d3e309860f1e213d363ad86889e97184c308827d05020a8c7a4c1cb04a53d1e3ac86f29e8b1d6c3334367853a0d9c1a84f438d22069a789c6130c1e3c4a7a0c351015e0d5c20d81a501423c743484f158b9a170402f806106463c5279fc6330ca2019a261c0db0142199433386690c6618dc31d86910d1219f40d381630986045a79ec0dd02493cee33f87310d453ce608a80670cf23cde3ac86509e6b1a4c799c75b0ce53cc63b087409e5f01040494f2d8d02070c10686410d493cae3b187298eba1ca2336c6a5014219043364f298546093a793c1c304193c9607281689e470adc790c0a11e3f1ae478ec7590cc93c6e1c4851c9e33108c20f8f179a1e3afc68b4f1581520d5239dc0a506a91926324873a9e2702940648f1186f20d42787c5d90c423c3674185fc9e170ea42344f0983fe3af2743c5d91d0d3c1e15583508da71844307834b05aa16cc217859a8c9b19343694ed19da21b52782c1d303aa1752781cee11de73bcc3af4f0182420c8a77fc5d90c453b2e76586d49dfb0b8477dc6011df30be477bc74d0d871d743614ef5888e02ba323c74f0c8e1ba41ad4ef38c9e1d2c3004ef18bce0ed423f4eef85d20c02776c0ed05f13bae2f887449dd318943024ee78bb21802772c1cd00553b8e32786e49dbb117476e4ee18bca188a76fc1a306b93b76086846a9db70d741878ed98dca1b363b086cc9daf117476ac10308d51b16362835d0c8e1ba2769c75f1da31d843604ecf85be0be2766c113061d1d1631486088d0b1d142df464b8c961a12765c7610e953b2632386d1061d1c0e3b0870285b31d4436242c585b20b140574ec782261202125c2a304953b16150824c9d87187c2d084558ebe1d8439a444b8896029c22a4ec18bca0d141864ebf88620e3c2084ebd86660bfa5c7cb8f1d773aec2a6855917313aee5cf854f172d2e3e5c98b910aa62e3a75cc6270c193ade15c8eb58d3a1d6435c4eb3866a186a758c06307a617cc1e84eaf80ba031c0a7807a9d5b1cc433f4eab815600aa0e6c1cd039e1752754c4330821368621d80ae89af10b426b4d959b46365423c8da09d4f18a43064ea58bda182a751ce971d3d123e06682da8913123c2e284889d4313c430d44eb89d6186a74fcc1b096e307a74ec48b091217cc74c4e9b8712081a74cc42b00c60fc41c383d29d2f13b421684da8817017406583f700f5081e214840a83eb081c0fa802a9d2b177c25186009d270cf430d4e91866e186a747c2a5049d3a362ff85151d171d3438ac75d0e293a2621e8445015d3a1e2ff8e858c423a0e3a58e818ec21d7a73fc5dd093a180273ec6270c1139ee2ef86009cf3117c230802a9cef0acc2d34e7585ca0d041954e739ce6125424c8ade9ce72b6c24f8afc9ce339c4515849f149939c624a8499145d) (ReplayFast.packedGroup 6 0x27e41a849ff85560a7400449f99e4a3f4c30985cd0b82336c16a82c106aa0c04191821f13fe164c4fc8fe58afa33ca7c0cf250b9a1704156800905560d541a88f8106453f8e17283470659309609b8133188a05b4612475f8ec21d7c77f4fe185c20cb436a87610e9617fa789cc790aca321274fc0c71e25302e74f8c0a9fab25bc265896289930ab400482ab06aa3f54156800905563c5430985cd0b82183c191835106f23f8411b8231018e053402284c89fc310bc7efc5c90b823f762a3859a9fb710bc0574fd9850a0a1c6594fd7855a08da7eac2ad00120aac78383551f03087c369c6d30b253d7e02b8cd5199e3e040cc8f5e9f5b108c20f8fac9fa7037c0b44fd1855a00227e7cc9b031631aa7cbc2e11f2d3dae7b58c590312316a7e0cc910312062c63c8f2518c13d1612380a11e8a1aa2353c7590d4d30b67e08c2d18613f366688ebf199d3d56151824f04a609540de8f549f97016479382110a66333a7e4c7490d413f1e6308c4918223f1609981149f8702ec05b8c049f83097412c8ca49f771a5432ac7490ca93be602c8ef89f6f159465e4fb1884210947d6ccbd1d7e32ea7d1c05701423da408d4f9f88e211f426f8cc0801319bc0048cea9f2f0bdc768832c9f2b1d8436a4f89827634427c3c3e31a213dbe056840c963b2c742be8f6e9eef3bdc2ff4f6b8316064463942b58d523ddc15c4009856a319478882b51f2a30f405685c10b9a0c8c1a7800903323e2467740099e220ad47ca8c3d054617042e68323069e0d5c679842119b6172c6648565001230d40b68c7d1d2e33bc25b8ced091611dc5d34c2d84ae30b2757c0431d5d3cc653c857d14e53be601780669a2b3be42ff4c3d8b9a17041918354856b3c4461e82b48c6732f42998d06856b0ad478886331a2a3cc465e4f5d8eb6197a790cf2105713cc67888cf31d7e32ec2958cc29a2b33cc15a86330a5a3cc475f8d149e6333cc686c5330a5a3432666c3091e4d18ee63b8c850a663afc64146339e4a0ad47888cf30c6631dc2968c8a8c6733cc3198565056a12cc31d464f8c9e1d7c311463b8c22183c31d472f9d021c4a320c5bf1e621c4a31dc57d0b662f7a31bc39908d118ce7928f6d056a33cc66d828b1e2232cc63c80590a66333c75f8cad0e5e334466a8421032a12dc05086650cce19a431986370c761ae434486a1199a0834184834f06ae15f415d42b59e4a33cc66d828b1e22190475f8cad056a30f46598cd518f233442138f568e5f017c05880bd017602dc6488c110e5e30c27abccad19aa12dc0ca808300b23c947ab80a1016202ec60883f51f453d5e04180590cce19a431b863b0d121a841078ccd801e058a61ec2a3049e094c0f68230856b19046568f2519e6336c1458f11056a30f42b28f4b18ee33346604f4b810201640e18f99048e3ade34f875b0d5133366798f1119b6190415a8c3d0aca17242e084b7195f150c5ec4c3d810232b475f8f2500be321465e8d13032a070c2138f55016202f405d80b71936306c61d872f829a0104264c3f500f50ad60408cad1d7e3c94145825504ae0964397859f05660ad42648c85197a344c0ca80591f32109c33648319eba1a82264c565187a132402c8ccd106113262108565187a0204264863b0d423e6466144cd836a0de2264c66901420654264818f099a2f2c63981b5161530f661e8caf1303012c423c0c501251cbe6568f250516260421085650b161cbc31d86a1108e330468cc0591f31211e308860f0b66211c5ef8f99199b12dc63b498184b202046568ebf051630ec65e8d1300b23e64213869f0d4218dc31d86890cd21cbc2c58241130132b621b8f8693033afc7928c85051610ac7c38d13084e06540508161017a035c64d817718a519067928cf319b60a2c78885c90b82152c66689810c82095412b8d19018a19bc75b85651ed632b275bc6451f3e2f642c5872f0c761a847cc8c77096632f268cc25704aa02047cf828b0b3e3ed415a824117b215fc0628d190142057c6454d199f3e19a431d86a11f323dac6514641999a02047888f9f1e4a33cc66d828b0c8231dc0e18f990d3e18dc35482470aca19bc6424641999a26043208f111f3e17042e4854b1e4a33cc66d828b018a19bc75b8f4b1f4634627a5c59f1a293ade2b284b317b1346665e8c1b1f3202ec75b49819e4a184c0c1864119b633cc68c8981084e109474b8d0a9a33017c2e585c1016202ec05b8c051d2e053403d80191ead26067a58ccd0c823c442e085c90a96336c6798f9f1e4a0a2c30785cb0b823a5c7cb825912d2251430484871302257c26584991a313e5e0408c2f185230f47d88f98999b3c447cf8cf319b60a2c7db8fad1966333c6088425017633346188fb91f2d3ece33287590cb933367dd8fb71e223eb46088ccf1f660f7c6668fbf818a3ef602680929f773edc7888fad1822333c7a58fb31f730f8c6694fad8546093c7d68f4a9f6f190479280cb1f453ed62bd8ad29f47017c3098ea300f605340a581809d47184c0208043030919067888f9f19e6336c14583db1d463d2c7948641186232cc66780b7084a3e5c7d18c109f2f00b47b8806b041e194400986330de60ee2320cf251d463d2c7948f6d07b63c442e085c90a9633cc66d8fa30c813a8e1ed8f110b8217242a58f2519b633cc7d18fad1eda3ecc320c6410cdf)) (q (ReplayFast.packedGroup 6 0x32cc8558c60a16f0a948434f9d80aa32ec66782a51f3942d621d84df08e2015485a8383077e0edc29383e30b360a9466950b5876642ce8408cd0a16310ec857c29f200942b606680aea157036c1858fa2a15312c467750a78a6619b2852c12f0255428e6608d1f0b921704685854b214314cc56950238532408a846c42901a24234208509f8a5e348284ac0b90176425464d509d8c3a345a84dc0bb083a3eaa75ac2bb1d6a3c9a84cc0bb016630ca84bc0bb084614bc7d5509586ce3382849c42f0b2e16b48439093015e01840318fdea10f094c0109086a1273384668833f0c26183c30880cf018a326c1ba9091987609f412c905ca10f184c308824f04a602bc0e59086a11f0edc0348471025e049a846c023015d422e21785c90b820aac1aa859b21130c5c2a35087818a0a02842c2a504a600a421a8410a107149c3365081885e17242e082a1054a3f7283fc435081941f668f847d18e141ee66a84b72069413e2d68ce30cde413a83cc5ad198d34066388d0101b60ca40b343ff87fe2a8283bc40d0c8941d61508cc8a05f1874817507398de12dc635507198e21084635506f9f9a108466c506da056332c1488d00a0d704cc08b506980aa04dc08b506787ca33c2832c23d1e263232204c565081140ae147902aa0c315948304fab87ca01547d550639d7e344a830c4b315813dd609b8f74a03304dc80c46458c8a343c20e8d16a0bf1994050505d86b20ca448d505ba0620a246654f7d81423c8433287590d723df4665825719553c7e78f80a0a0b3070c3364f7f883e108c7bf505781420d6478fcf1f0575415620f842319f2414e75f8cf6a0a3414414a82971971414666282931a013e167c28d12a09f12dc670504d8c3a332a825c5331f3141262b28ac0a08f122c1ec466d8cda083a813c421084a409a822c57700111d0e3ae87430b7d40a61a29028a087286c1a38a80a07f015481f504180aa01ba81fc03100cd40f609b80b9050e3ce281dc5270b3540e666c8263196140de0408083206b19bc668503380aa3d82818c28f050a337279fc0551e7d14f629e859aa05f1594689502d805a00bc6178171188d0fae02a803307d601a2815c29719b13df61ac82ba9e73015432c870f0d4a083400780051e71196602a86590d023df278cc4271e3120c64188210a0530d0c504502799363afc64c4f3f9e7e1992812ccdd0616318a37ec29d06a9098e0e582628de31d2437846e38dc61bf2811c265049d3ece7d980a0a043199c050426384c6094264ed00719391f2e2e485c10f95407602a80b32039407e0998c4ca03b021c034901b8caa198280cc0db0229405e14e8350a02b0204122501382d2037c0c3501186860d6a807c29904a540363b186d78eba1b5a7bac0550172062c0d281151eea1a52356c7310d593096309816901be061c0428f25184a310c09e8c5aa0170d9c63d50098e9e1ba2150c1d10542094a31fc70f0c7d401e8038c5b02863022803c13b0272303264ecc6d193a04dc60e50058b5a165a7ffc5d90bfd1d3e3a8874e9ffb31fc7928c669ff731947f2cf2518f924e609882f88da70b8417c423d847a1b4c63e8ce71e4a184c3078fe5127217342e083209fcb17342e0832114470d5c5118ffa92730dc449c4ee3824a03742354b1d81da11aa49cca2315111b4e369823d847a17342e0893913fe31f47928ff106a20c8c16382d5043e260c2c98fe512fd2b5e4ff835092732b5c7fe8c7f06862b5c7fe8c7f12720b1c51182bd059617342e08b1d043e0c7a58ec593163a323249ccffd18fe2b5c2e685c90b8218441a183471272245416a8983063e089c10f8c8b0a3e25fc2a6897a94470d1c1a18a228dab0d6c77186d49ffb3c9456b85cd0b820c847fe82c71ffe24527fec5cd0b820c8456b8ffd14463ffe1a38ce69ffb2b5c1a18ce695af17342e08927058e0af4544835118fa3c941908ffc8f97150c2a384390b2d08f62e685c1047a3ffc3e589ff18fa3c947f8835106460b5410f8ad715a6164c7f247cb9ffe08f43e58c7c9ff70d1450847cb8b9a1704792832114221f2c7fd8a888f971f2c56086130c1e0dcc16082d3015e06d456584c5200710b46774fff847a1b4c7ff8c7ca0033bdc17b4fff9e4a184c2e685c10c1e0dc41908a891ffb28447fdc34519cd3f9e0da837493f30aec2ce85908da731f47c08cda847b17342e0823d0daa1d843608fe713fe31f47928ff106460d4410f89f90da600224fccff1043e27fc1a885c90c22089c16a851f0b2633cc4fc8ff703ca2fcc2be8bf89ff3178c26386229fcf3f9c6734ff785c20bda7fac40d19f13fce67c84211a013fc64ff83549fdf09447f6c02502d108f67f3823c9fd70fac019806a9fcf31f41a3833f06863c9430985cd0b82183c1908a5d14460dcc0da84bb14cd19ce2a78e8c847b0cb419782e705ca0b8411e86731fce31fc60b8f2518ce3fb461b817102da313c64b81311e4a319c0b68c97031605c46278057022a19e433f87590e6219c43518feb1e4e00ec65c822919553fb612d8259195608b466e46739fce31fc7928c671fda325c0b4816d01be30dc62780b3026619ca7f6cf2518ce02e409b86739fd2015403386510ca61d643ad869d0ce63c9c65c8feb186e096c12c8cab044e33727f5c17101e6313a7f4c02d005e30dc0b88c4e9fcf31f44fcc9ff1f02) (ReplayFast.packedGroup 6 0x30be6599023185d33ee1d983b7077a0dec1c184110c66345a61bcc372046332a009c027081d001e8548013000e02c405c80bb192e40f414e842d1e29001e85486130c1e001c8228cfb054e40141a85045800e42d406890ba800f422c00390b12089434634881aaa193036c83450b1800e42d47c3c29d2191001e8458577000e004c67b8f871d7e3fca845d0a9216a33cc8578cfb20cf33cc15583510c26183c802ce9706f133ee8548013216a137c26d800709c211c40328cf719f6325c6568e97200e062463380db20d219e43ac8f429f0f414400390a9216a137c238801300fe015467b8cad18ce33ec06d81910276323e0508f69022d001e85490b509be11c4009807f00aa3e1c647900519e63c442128cdd19f6325c14583e30312050c05086650cd21d643a486510dee01a400383b6a00b0ecc85484df002601fc2e085cb0552166c86585271d2e41fc867848d211633748188cff213633e2647cf87216a004c854807f00aa40146798425197e323c37b87490cd202840c48009192d401685a83b31fba401420e8013207e0aac7fa503f87663f7a7eec5c90b820a0c7ee5005876642d400985c90b8240141f18cfb05563f72802c3b3215242d426f847100fe015480280a10cca19a43ac87490ca21bdc83383b6a00b004c85481891fbe0aac64bce97192d3e1e1d990a9216a137c009807f00aa17042e58f87081a0a6c74b900519e619148658291219e028481f90b119f1433e0ae81891ed6325c866c31706a940fe1c1847100aa19a43a486f7207d432e15084df0b82172c66590b186aa0c5c2465005853640127c3c3b3216a004c854807f00aa340c6798425219632fc37b87490cd202840c48f871d2e326c64b829d21193e1e1d990b51a0633cc212807f219601548548cbf0dee1d2433480a102be06240ae861307f642c47c480851d2e060a65fc4250766137c2388055197e0dec1c184110c663e1c1de50cb85064144864c0d11e2b3c540574cbf884a137c2388055076e0efc1f18533197d43162ce857d1f6a2b52647c28b052a32d2009d0a90b9a170419f8013016202e405d80b3207a3e2419490c9085a42ec2068e97193632646478063195a43141938c5b19420c2c2b28a10a19342a400980b9016602ec81e8f89065202c485a90bb081a42c285dc061053602ba858c3b30b921704681854b1d2e326c6508c8f0aca428281ece9719253e2674b8c91204630aa688ccd920463102681c5c90b8240f2009d0a91446004a1fec3e307be340a009c013032642a402a8f890836137c26d847109c242fc1fe8d0700c632b46358d1101b604ec08b86790eb21a4485d8e97193606ac1ac8ce1053642c2863c2a90a7942ee635828f217632f21fec0131f120ca41fe84031551337e19f86130c1e337c74b8c9906ea0d6454450c58b92170414f859b2162151a85fc41b09b613840c98055076610743228f871d2e424c64d8d11053e050c670835900de3eec0d54f8980260a3c0c990a900fe015405086690e9219f485f84b31a0e32b421b8c6b09be036c2388f89022d430e86084df08e2015486180db022e04ec68d508380aa420a861cd0f195a31c2855c19300fe42aa860c4370876343a85fc013051e01fc0c98055014219a43a486f70cce1d6c19490a9096642d426f84711f0e0edc344807f0022058285ac42d2151419e003806aa0b318cc82c503fa0ce0eda81ec29f1fb9004e8548013144710cc2064013832642a47ce8a2300261094322842120de018c65682a120e23a5c7d8830b193640f467082992161004e5118297032642a403f8055014219a43a486f70cfa004c1508cd1207e333c656843718c2137c06d8471022e04ec669503f85420e0c216805509be11c47dc83b68027288c14b807f0326015405086690e9219f48548cb1002642942598d07195a10dc81f8c6aa14b015465d8cad086e317c26f80db08e2045c09d8cbe80270a5c03f819300aa028433487490d421bdc33287590ca20ecc85a8cbd0c66083c10881bd00260014184830b04a60efc0338c6b015211c485250b580fe015405086690e921bdc1c190b5194602b426f8471217e0eda651c6650eb2194402a82530396328c018806b217f0f8c65f50b58706015405086690e921bdc29983bf08e2137c0568253037a19b2858c437214f0344057507980aa429a658c29700fe064c02a80a10cd21d2437b8cd1196632c46678cad086e40fc6304cb180aa0e0c29983bf08e210b426f4a23a1523e7419f85cd0b82336468b82a1198a32c43228403195a0c9c6388e971446036c1858f75194132c666c82a1198a0cfc828819300fe015405086650cd21d643a486510dee32c46878cad086e31c481fc4df01b60c2c2388fa299630e0c6588fa587c6346a658c055076e01ac238802d0062137c6208cb1015a3e9281cc6690e921a8433287590ca233641508cc5067e414402a9039053206fc81f8253041a04bc010802506120c2c0928c709f3b064c03f805508763e7415082a90a7a165c66790b9216a1bdc3a4866901420a2483c4f9d8876064c858903b1f3a42e465690b71966334c63090bd827642ee1858f38a17342cc8408ccea1670ecc20e90b2a0770a241498cb49f3b42c421d819300fe015405086690e921bdc35090b52172333c7ce82a5207542e621d84df08e2064c03f8cad216e))) (q (q (ReplayFast.packedGroup 6 0x33148528fa4994705947ee807f00aa334c82880a10cca1d6435c90d1000e32c4651852719f634162c1857d219e2b0267dc07f00aa028433287590ca2343c8648e9900d634141f48d1a99630594669800719b23f341fd8cb120a5328e05086650eb21ae4418866d061206f4814825104aa0ada0b2cfdd00fe01546699051014219a43a486a10cce1d6c3448ca302ca0ca465c904b19e50596003807f02c9328e2e08cd30b920ecc2a590511fba4344003807f00aa328c65c8ccb19e614cc5ec866d037a15ec65fc25104aa3c82651ccd31fba01fc02a9051014219a43a486f719f633146598ca3197e3e9630e8cc0994702b46514cfb800e334c2e085c90766152c7ee807f00aa414405086690e921a8433287590d7243447d28fcb19f6167479082bb04aa40a41288309037a083267dc5c10b920ecc2a580071f7201fc02a80a10cd21d2433e86f721a233ec68f90971a413f2e1d98cd91f9614cc1a38abe9f4b334c7ee807f00aa414405086670eb61c0486880ad085a3e9412990c3049d3e9666c904d1f493ee6299907117b5334e7ee82bf00fe01547dc8cd32062028433287590ca2420467b8cb90386420c7f5ce9919ea3fac67f508180fe0154836c0a10cce1d6c3448007216127e602a80a10cd21d2435086650eb21ae47939083068a27e2669c42f057e334c85b8cca99a73f7421790d1057e0a2485b906d19ae0fb46694fdd8326062464b8d089f733ee415f903121a2001c03f80550142199c3ad86891fba42c465c4fdd8cd21d2435086650eb21ae421780551e4e3e6418485270a5e16442ce82bb205233fa7dcc3b321a210bc8408fdd1996064c7dc906ca18706f412a90c2a10f0a8c84350d1857e336a867c3430575432603f80550142199c3ad8689000e000c0b150c380fe015405086690e921a847918345041942ae29a87430e3d41c62bd8bd8a0db01fc02a80a10cd21d2435086670eb61a2433287590d7219440038cb3199641140358527000600142c88167041a16741a082baa007338c23e8c629ebf0ecc66a8cd118c20e0c7af847d0d061b8c1db4c9997be160c5ed42bf857e018414d8c990836429a64cc2bf053632640c990cf06ce3a5c6844c99857e0a6c1508061200641b41b3835506120c5c853807f00aa406481c8291014219a43a4867d08563262836d003057e0a6c1508061000e429c831c42d085e40e482490538c3a342a824c42b19ed40e6217842b1a1d40662158ccea0070afc14d800700fe0ecc80c833f06aa0c2418b9003215e33cc82480db207233bc26f90cb08e20a447d15003a0320afc14d8355062e0c24003842f19e641248019039876617042e584c1092240e2824d019057e0a6c1aa83170542001c03f805518c242341488c6b01423e1c8548666a07301fc06d847d174e161c7d15019857e0a6c80c8061214d406615f82a100fe015480c842f20da0284333875b0e0210bc15f82a1085a3e9280cc2bf05360a84003807f00aa10bc83680a10cce1d6c3809019199633cc8468f8719f1406603f80550142199c3ad8689000e42c430e90389f63123426f4d0b9a16335468f8ebf065241246894fa5800e01fc68f8cd50cde3e1c6894c9998d2406464c4f8787061022684c193032a33f215fc5cd0b820afc14e835506463e1c684829d19e63c64210908d0c8a32b46894f879f4a3e1c15f4fa5857e0d9c7d8842d1f493ec67d8842b19d1401e1b38c949f6310bc6798cb7057e0a741aa830900fe015414a8533106320c40504fa5832a062464f42d1851a3c9a15fc00705a203447d2841b215e3fcc15f90529f4b0b44068800700fe01547d28cfd192e10b40c490af09be414415f8471014233dc3348cad0e92319c33e90c89f4b0b44068800700fe01540ca8fa5215e414467980a10cce1d6c3448701057e33dc0318ebf19f202bc14c8ccb12d310240088162857f33cc65c85c90b820ecc299854b105a2f6455f80af0af60a645ed8ccb057e09044b44fa585a232e403f8055085210ac2178cf919ee414467983830a66028433487490dee0ee41f28cfe85a3001c2e685c103260b4420d8fa509b642bc270906320ee3afc656832720e240a48038fb10616161452e500780ca430c68d8e970cf2401c650875921a141de20d9076a0c7106c1d990769f4b342478c8d1f084a108483190049a13106c85742d1832601fc02a82d1085a42bc82880a10cd21d2437b867d19f632fc85282d1085a064c03f8055000e42bc82880a10cd21d2437b867d19f632fc33287590d22136c27084df08e201942e685c121563a5c6848cad064e316c64e90290355342664c8d091f37050c0d34cfb89be11c402a90c31f4a33ea168cf9b215e43540c9807f00aa3e6c85790510142001c1688ebf21a64364194902f1581436603190d78c3a335485ac0d121150b4600385c90b82152c80290b50a6620b45ec8abf065218742bd8cd505a22f6a85ac6670eb61a240c9800700fe42d27cdc42f20a23e6c21590049f3717242e083b30a963e6c86accc10c3a33127cdc19300fe015405086690e921a84056800721a614cc55f8329068e187466a8f9b0425434e0c9807f00aa0284333875b0d12001c85ad03921630ca40b250a98eb61c02845c299015d0b4614c82d0a08b015405086650eb2194403580050cd90b4612782d1015d4016685861d1a1d) (ReplayFast.packedGroup 6 0xefc63a86fb037e1c3c352820e99f719bc0cd83b320a230a4001823d0c8a33ec3808299193202048178d0182d2034c7928003000e31c483e8cc506163e8c620c0b90166310267dc003191a30ee30e8c888e03184c3804c2f80064192614c003047a02b461482a1185e33ec81c4c2f815a02ac0cd82a118763c940b48025185e17242e083b30a8133fe6308f75192130ee001823d191a42347894c29800610b4056823d185240e461d8169004a094c67dd0190aca42342158d06987710ac6414c29815a4234001800703364144056823d18523c940b4802501a6037c1298cd3017202cc64c8c410aca326c0b68c3a9933326466a4c29883602b4001823d191a31dc6428f130106408c1298c29037a02cc83c4cd38836000c11e805519a6020405086690e9219f467a8565197a31ac6518c5299eb01546388c5719463312669c41b015a015403280b119663184041830b01423da47e34cb1832e31c46358caf8aca3182651c30b1f893106650816d1881327666c85331965326630e8cd8987f11f48354c2f8b9a1704190822492d30a4c65948338a5e322a380c169003e037c38080ae905b00bc3e3c13300cd1c0606180cd030d0ffe1db82459e8e19420cdc42f215d027e0018c7f013e332a058c003190a334404fcf8f02d1001e0cb819b18de3c946444003800602c4003809f00120596155842f1e29027e00380030172401a003c003017602e404f824502ca001c04f85c90b820ffc030829b211a1c0467990a719f210ac824856519fe15042958bd88e03001c00183ff053642340b280b106522b0485d842d205e001c001809f01620ffc85d842b0b9217043078611044e147c69085410c0e2af455f854f15890ffe0b280070006027c05885c90b820ffc679866f19f2159441986a9085602bc1618bdf0afa32ba354ccb919e617242e0854b19ee14cc5ec43ff82ca08ec0038003013e02e41948ac10d520ecc75f83ff0c3a15946858e9719350ffe00180b1000e059419487c70172027c05d823b07fe02bc16182c115862a042d2873f0dde1bb41b046a9800e0594194809f158217242e0854b157e160c204ccc5213e343a1ffcac10b92170421590630a962afc2c182bfa13e33120b2c0030176027c05c8165048b40f466e8ce50c3a338a0b2c0030166027c05c8d111f1230dc0b282a1209a33520b2c003016630bc05c8f89013e34440038165048a436480242458b9217041d985330a9620b486b4165800e027c2e485c10856152c802853302ca18741f28d1c82cb2f645a2857b087e326204fc0030176001c309860f085e42bc66e8969085e42bc00180bb02ca3374194800701621f1c05782a90e01000e15f83ff00120ffc001841b057e15dc155835106aa166c2cb835706121674122907f043e027c83384090a7a3eb4660453d80aa3ad2204cce1083e338a122c577048a41fc668841f20ce33521ffc003057e001c309860f08120ffc78c853d0d520ca456085851a3e3a5c1ba8ca106b22a02354c00307fe3fcc75f907687ff1024001841b0d52431c154907f07fe33dc20e8cf887ff41fc003832921260ffc56046a98812000c04e809f0836015403286a9187e415465c8cfd19ee137c64b8e97090a11c46338c9d01b641a433c867f0eb21cc432886a300ce3e640198527196130fe00382bf1873184c307870112d30dc434447018b9a170418f46a98006106c20e8ff50006108c20e86a9144642fa354c66f1a251a2681490428813000c15f80070c2617342e0860f08123c6429e8cf3084a108483782a11f0a3a5c83b8375204e3afc656832719f20d64821453d9f063392204c003057e091466584091f9a0fec20f8f9d19a9102621190b314463352122c41b216d059685b8cc680070afc001800900060aac1aa842f0b36087c00182ab057e43440b28285048a10bc2cb859d06a20d5c2bb807f00aa419c66081951e3d09168688165050a000c0b3c2ab06aa0c241a8835700aa3c9c34e87590d720aec2ce842f0b2d059600182ab06aa0c2419f82bf00aa10bc83f908719ae059429e83172196333c1f28f5e82cb434415f8003055610bc843859b0a4e41fc6688355061215dc03f815d00aa17242e08cb320ce151c7ec88311eae3dca001d0d1057e001c03f80551fba000c150905b0142199c3ad86890e0205940b38245081233cc67b8ebf12d233e2204cfdd00fe42c2122c16702ca3f7403f805521a20afc00182a120b60284333875b0e02001c1228cf31f0e19bc67c424582ce3f7403f805521a20afc00182a120b641b20b3d075000505967ee807f00aa434415f80030542416c05086670eb61aa434482a902ca059c217859b218e149c67b8fab19fd059e1548061000e01fc1948167001e091412c842f20fe166c05790930a4e031461f90c7213630e20b2c2a9054210bc2cd90c70a4e333c7d58cd680073f74868800700fe015466990510142199433386690eb21d6c3a486510d721a2438086a102ca328c0018cf7197233cc75f8cf91f321024293837f19633a6467a4003800e08ec831905106522b0420680031f6e3312001cfdd00fe001c19481670006034c3e380551e4e3e6403383091a0a04bc0928d00994705947ee807f00aa334c82880a10cca1d643288ca319ee3fac2e485c10a85328e0b28fdd00fe01546699051014219a43a4867d1946)) (q (ReplayFast.packedGroup 6 0x3dc4006820e80df3afc0018055086a42142088027071205a46408c7b190631dc63c803307be02ec03586510eb21a744198f98800b000c11e806f000a0a846178f25196201bc00282a1185e05a406f809f18523c94001823d20560a6c02a82111e2e31ac6298cd1005e04cc0408f3f0b0a0282108c06f000a0a84617816901be027c6148f25000608f432c902b00aa0194309860f0106208410880a1083e10842018c571a3e04cc74b83751942054c1ac889c8423000c11e82a11042015433287590ca208442b2882d1891084633287590ca201544168c56800b0a6c037809f000641443798f2518aa027c037829b20a21bcc0b480df18523c94685806f20a2027c14d86f31e4a17342e08327106200142108cf2800b3fbc041816901be034c6148f2500aa028433286690eb21d24328867d19ea30c4002902d18be1f1c62340058106015405086690e921a8433287590d72197412a8003047a0ae47918579205219b41088401000a06fc185808b18ba09a46134c3180aa318c6258ca3196920c60b480df01a63c946188d068de7000c6468c2f18f632146418c77010610843798197000e32b462c46f38176000c11e8055014219a43a486a10de631641858831041a15e40de8cbe8de7000c6568c3a853701bc04f8003047a0a6c1508c2f1e4a30a46588c2f20561bcc79283b30b82172c2168fb093f30d640d246f3985e05a406f80d31e4a0ecc3228003047a01543798083014219a43a4867d104227e42b2907d20d6315a4fcc055189230fc66a4821995e31c2379c05519a231ac6298d13010204cc23e8c8e8cb33384663856519c90a6e1d9806f013e000c82886591e4a0a6c003842d18e90a6e04f806f20a219640b480df01a600942e08f2518520ecc2e586f31f6201bc828809f0cb23c946148169004a034c06f86f30766191402a8821014219a43a4867d188601bc04f90510cb23c94410816901a630a41d98645053627e47f78255188120862e585c1076612442e4854b0106345c6358d130c6611f44104c41876617042e4854b00aa34047918f210a663ed41a0883093f333848128c632006020c7d1429b8cb23c946148169004a034c06f86f30766191402a829b1932310404090588de702b41298cd28cb30ecc3228003191a321463b86f30a66020c0018c7b01763eac645406f800610bc037865900c20aa48638c8302d202bc06f8d108cb301bc217809f000627e4792865918ab065c0c680071d2e316a32cc09f085e01bc4fc8f25185205a400f80df19f60a94069903b00aa196426f8471190e32cc62f8c47197a020409981170cfe1cc43358c550141321e217865909b6027c03789f91e4a30a40b4801f01be009c81d8c870b22314422183d2990f10bc32c84df08e2027c03789f91e4a30a40b4801f01be33ec15280d3207601542938c871f3202040e186a521061c3c3408c5518d60c2c08d4c558b9a1704193809f000608f4309860f08061a2474b83748cb3027c217806f13f23c946148169003e037c67d82a52076015432c8cb3205a317c6238cc1010204cc7d68f608cb3027c217806f13f23c946148169003e037c67d82a5004e40ec6438c5118aa19646824c558b82172c82346598386020402a852721063e6420f86a518de3154387830b0266196267dcd11015d31466348cfb18a134463098d1a990f312467d8c6093f340ec0018c7b190a320c63b80bb13f2137c2428c59190e065c85e49f9800642dc63c81c3010631ec05d800719123dfc4fc406f885e184c0378169003e037c68882a9015e346e06780c5030d344621783b300de3c9463a809f185205a406f903b207e0a9414d8d0b997a34166358c5319f70c2c0998f3898eb000c2e085cb1f62001a614c0b901763e2c84c429b87061074041903b02d2037c0698f2500aa028433286670cd21d643ad87490ca218d433e86a1053630a4621cc5f188e3e7c8354c2982d2037c0698f2500aa070c00a802f18860c2c793429b82d2037c7928c4918c20a6c659406f885e027c0018c7b190a0a24041806f0552166c2938c8b21361bce0c680071d2e31ca037c383083a027c0018c7b017630a464384df08e2000c02a83e3076e1bcc3ac86511d2e01bc0a18c729853000c63b80830512001c644909719151036818905b198d0a6e0998ef8813f000c11e819b053631fc6798169004e027c2b28207840e33e204fc29b013e0a64665429b833630a463a82a105361c042068c2e98eb30a40018c7519f63afc2088c83004e05a267dcc75033641446148003047a015467d8f2502d21c0406980df0532341426f84711a0e342c2b28cbd18d6314c185802f0266046433c87590ce203d2685cf2519a231840cb8c309a0f01546388cd9198a065c1858f2d19e9341614c8003000e3104618861d1f0930c60b480df01a63c94001823d00aa020c21085651966312463081330616045433f87310cd6028405c80b3192205b46184c418006001c0b480df01a63c9402a8cd91a3e33d40408f190cfe1cc43358c41014133ee0018c83185e018c85a4c7583364144614800300aa33ec26f847118ea0fec2088029004e0dec0b48c8d18ee18ec21283bf0df61c3c352900f000601547cc8c7898eb30a467d84df08e20ecc0cd90510b82172c63a8f25091931d61d98645000601546468c77190a30bc299838304c6) (ReplayFast.packedGroup 6 0x297c2a68a58841f0164107429b99a2338430986112121057e19483591512057c540420786b22a240afc40114fd025e33580a081170104035c0bf012500ce50880971411001e63e80070532094c010815f000e08ec0458c3704c632ac01b8cb900b2066c7f98cf319f201fc828829904a606f467b83830a6601ac63380db0322005431a875b0cce1bd40508f91016a00ca045c0070532094c010815f0115026e04d85831e61057e068842b015d022e003829904a6008408d808a8137296c53984011485022e0cd809b000e0a64127819b0b8201ac2e6832702be0dec045415f8b8217242a5815f198a32ec6608cc3096e14ac52d415f8b96170424884b314b6292c686907d1a1d01ae003829904a60084035811b81a2034e21680ae80d7001c14c806b04a5022e163868880d7009401085cd0b82172c18f8487025900367d9808a800f17242e0800d000e41940c981911a1233e465c8ccb19e6319c65685650a9633dc354853302be2b4a003c0d318fe065c003806b18b1034e0c981911a12319c035ccad040d00367b6806b03364194069829b19ce17342e08327001a0ca415f8cbd18d6345c02c81c301b60c2c508861d0b06344c109843709be1a94238870f0d02046a15fc329076617342e08327057e12cc56088210aca0c2c662437b896e41cc1858cc0857f0ca43da8a09142212dc410856501b6347c86084df08e2046c33e87490d16058214dcce70b82066c2e4854b01a641942e6806b064e0ca414d8cbd18d6345c319830b141d0a6e069819b20ca17342e0806b064e0ca414d85c10b92152c65b830b18d231c441090a0853717042e4854b1422283c2b2840881a7066c83285cd0b8201ac193800d000630446658cd11966318466c805901b60c2c069829b086e137c238811b0cfe1cc4351822d194a06fc106429b8c3a3352069c5c90b82333c2a58c9d0966296a04bc401140d01ae664819b20ca025c035406f86524182035c06f00be17342e085cb00d6053418f8ee281630b04057406b80de032402f8613015e3a8c0358182813f0b0c05740979992066c216842b012e33e404dd09d1a25025e04b8cfd1a3e0ca42b290a2812f17042e4854b096e418c04b829b0d51025e194861d057e2afa037c0030b9217046078c171836308c19485651582302c656854b21423062035c2bd01250036006828f051a32e2006c969199500163e5859280070014035800d054e0d441aa835706120c5c001806f06ce3dac04d84330e0101be001800d01620012001c005013e3e04006800500063c44153806106a2183c309835506f206c4057843b062e01ac631819919c5000e04f8005001a0a9c1aa831706120d441ab82a106ce1c04001809b087633ca006c005001a01bc7928169004e10440568c3c80df01bc006c097001a0014069800882cf1cc433b400380d6000c11e8fc10aca3f3a069c0051e4a0aac61e409b82d2034c792806b01363dd40cc8c9e8137316c0c78c6e812f0034035809701360014001805518ee31ec0b38f290546094c12a835106aa06f47a94167800601ac04b809b000a30bc0b38c78840f10ec68140b1a0fe3c42035c66f00d501be0068005000631dc63d828700de0022035c005000608f403582a1054e0d441aa835706120c5c0589095040e05a461480d306ce066c67f829b8aca33ca058c00500d60a9c1aa831706a20a84309860f01620a6c78883790362059214dc29b02d2034c002835506120d441ab836719fe0a440cd8cf28537000c6178c79050a066c63d40b1800a01ac153835100c20154309860f013e05a47e980d305360de40d880af08360dec0508081010602c21bdc005054e0d5418480550cd21d2433e837b203e04521bdc0031ff50a6e0b480d3000a3f4c1538355062e0c241a883570542018402a83670e02309467f80a7083602047a080a1188a00bc79f406b800a17342e0806b040e3c94614821186461bf2103c0bb01720014001900b18e501ae00285cd0b8201ac1418355013e3c94191409f800631f2035c00500d627fc7928c3d000901ae0068005000631ec6428c7700d6107c2109067191101ae0018c850106001402a80a11eaa19a46178c790e920aac3508ccd06a9003600280030b9a170414e83551fca0c8a002c003000a31fc0b48027040e000c0028ffd18fe05a406f8c4f0266027c6148fe9047a020c0068cb90542332c206856519e6084403590328423106c20e90c719ed003600180051ffa0034035c199031600ce64b8cfc801b027c0028cdd00063ff463f816901be313c0998c291df219443ac86790cca0a1c04180d300aa028408b841b083e11c426f8cfc800b027c0018005001a0184150840d20fe00cc511800680673afc00180330422320a019c0330422000c02a8c7b18b23db464680bb084a028433487490dee10a4208837b071232041ef83b708e211f426f8c888067000c02a8f2518f63db464680bb084a028433286690eb21d2432886f708521044013837b0712320401983df211d00360028ebf000601540068097013a001c21984df082231d4238837b07123c946408c8307fa00cc1ff806a801b027c81d80051d7e0fec001800d1e9e320c65d80bb1e4a05a406f8c50801b027c002800d0423004c0b4400da07601bc1fd800300aa323463d8c770c76109405d842908220e2464083df208a)))) (q (q (q (ReplayFast.packedGroup 6 0x70415a4a7f8a1617521c9c29d05b50e461c983910ba9286619d82fe86db0f94297806d1e6e083a1b5c36d06d6186a4ffc04d08dd25a622e846884e309c4049483385d20bfa418c049012516c6034901b011116be2d885af0c3520b627b851690430a447d743298186012c137809282c30ca40c981608fc30a7408d47df81ba04b218ccf5d0d250c4e18c83130ba91f2e1558da08f8f10dc1e847b585c20caa3b0c42b07a11d7617b86c30dce0d6a109cf3b04251d6e215844c8eb30aac2cb4751814a0d42139c27504e6186a3a4c029076103ce7cb80f28e8f0ff423747418d6a3d0a39ec51103d503e607c81ef00551cce07a863d82ce18f2398c1cd04111cb61c383d28e4f190c360436f8702144a13dc42b06dd09de13d861904ed0ad614282b5048d1c8e06080928e430094073830104111c7615580ae80cf19540334719870e0ec238bc0c5089d1c4633a80f48e1f1ab41ae470d871a0e2c2ea4709861a1c1e36686c08de718943064037816e00dc12e86f28e03033c22646ff824e0c962fb831e863b0c742e383248def3e841dc44c3832a130a379c07d1ef50dee03e837a8cdb016433646ef8bbe3f8229ec2870a791bb60c58f628dc301f480e4033831600ca36fc28d1e95019e02a806680db0154036406980aa01a20b0c07f02c1083602c820c811b01f404642478102091a0b1c07f02c50eee02d83ba8773016c1dc408780fa021a203c083080d0ede02d83b6877f016c1df43bd80b60ef2109c0590425045e02b81168233015c08c411580ae0452202c0830809022603e80888493020412446858ea21a12368c7510e411b2e3a886d08d6f1d4438b46b18eba1ac231cc7490c711a663a486988ceb1d2433a46b58eb2417a356c6ef0dd91aa637786de8d4b1bbc36546a38dde1ada350c7110e111a7638886fe8d2f1cf4396468d8e7a1c8a345c73d0e31190e3b086428d131d8439346878ec21c72340c70f0e6519fe398870c8cfb1cc438346798e621a5a31ac75b0c6916fe3a385be8c871d042df40158c86005231ec63d002918e631c80148c6b18d400a42d180b20b4233bc5ed0c090896030822487a7018c1e9412b80be04aa096c05f025901ee02e807a8253017c094412780be049a1eac06307a90f5e03183d687a3018c1e843fb87f60032335c5ed1dd119a60018c1c8ccf000c60d46658006304a32fc003184119661558fda8c8b017c0a48f3c8c7f0374092c05f024918ee13086c7081b1cf435a440b866a09e2201c62707b317bc3024289851202f41ac82b686ef13b426b436f80c60f6211ec6ad0d190846067844e82bf1c3c37040a186ee185c1b7400d800a17342e0800d1e4a084204dc4c712b50036037800506ce184c006818280d715f45ec400d81923cbc7ac8004800f1d64343400599d6339c035800702d605b4041815d0b9a17047928321047a183c002861306e2026c34484030802057c150840d18ca015c0cb80a1045230b46548c4d186a00ec05b800c8143001466d406b99ce001c002806f010605742e685c11e4a0c8411e860f0c260dc4344840302be0a84114840d00d6103466d8c95032e015c05e83591ece3c8a035c0831e4a316c63180a106b201aa0afc00702ba17342e08f25064208f430780050c260dc40af440980fa02dc12e8037010d0ffe00a863f0d4902867928c5b18c631740c680bd06b23c8c12a82571fde318204dc08302d605b47928003182630247e18c05180e0a2402b8197006a026c043865f0eb6199c050841f1d2e307a04dc00304aa09647f78c1080d70a8402d87df18d20ffc410403381aa04c408a4005800600141158c14800b001c79285cd0b820c9c6738169004a403c0ae823d1e4a00140cd8032800b3c9403582c105aa00143e58ceb013633ca035c06b18c9057e0af86888537172c103c3fd08d100ce675868910421004019830b19661594662415f88023194019806b861632da019c0331431001e63e8ce700d6001c15086130c22057c103806f045209e46758e970652336c67784b71242095c6544207a0ea001a0afc007045601be0018c1480d7339c307861300de0dd400382a10006057c60d8c9b0536010415086130c2201ac114827882bf183c309806f06ea001c308815f040e032c20483f5085616cc2274409800e01bc307861306ea057c103840b1d46032c150840d0c22191420482291f251026194819305423db42e485c10452150431d84090c26184413e8ce5194230b482e440b8326183c3098375054210347b68611198e33646488421017a0d6411485b319ae167c3f08f7c881343142054207800e01bc307861306ea057c0c982a1081a3db430882a907fe10bc2cb859b0b3a081c20483291d46087c114868904f218ec32c806b0817102c3328c93016e30aa332c0bd016a30ca32cc41d0806337a31dc05b19d1102e05086650eb219742058ca7186600dc12d8086881730b47904409998e324485c8ccf017a016c82b4207855210bc2cb859b0c1e184c1ba82a1043e1a2425b907b209e327c194820682bf0a840018c111826057c606406f800e000c2058007000610240cd8007045601ba319c3c9091901be1508003184601bc608440b8456305a204c22b18350ffe21c90c6800f001c63e43fd808e102a003cce719d6001c2598c3880670d0c019437b84ba02dc79142bf94b6) (ReplayFast.packedGroup 6 0x337279dc0bd1e753c662f08f189e6302e47cd453d817614f2646c0591e61322e2a78c8a990b00d404344b988b212e2370c02d0dc1313e19d8c4e99070ccc6274c798a9a315a63bc3451dc109c606282708a9701fc0418c851d7e320c0408c79054231dc8428c8d0b9217042a54c3d8152017c01180ab0822018461e80049ef704046314805897612fc40246af8ade167435788089ef3012c1044f758f923dce03f8081182d3dc621d82a5015d152e299854b1015333e19f8cce9edb0794130481181da0bf23c9c74f0bfd1abe408807d01021e4c0f2880f04c21abc60a48118ae220427b5ccc70c8932e665c84689ed317d41918f678ba2151a63dc5a718f6180a7b1c12b0fbe056a2cac435054a16527b0c43b09b53d7e2ac8553159d3d6662b851509f22e525fbc55b0aaa157c5fb4f57818609bc16d4f558afa15ec5af4c898bea14042a04b638a9a156c2ac8b6296af2d746448b56841b06fc149820c9ea717543868f4f8a1200aa786c5d91e1a187a7a5c3870ec13b160e88ec481d703ac0b44f43867a3c463158f108b27072411245918b2202b42c94c5589ee315c2be8c5499bb176c27b8cdd0bfd3be677c85fe852b14cc14a4ef39de6187a7a0c69f041d3cfe076846e9e7b066423e81169e7709740434f3985660d8279bc17b0c35019e03386949e6302040e186349e5f17142354661806a02d43304f2d8b9e11b2793c06300c217cc2a34f2398f6168278fc7530c053c662be85349e2f17743004f159fa21992761c0631d86018c02e8d451a920f846a6466d838619b268cc28d1a313c4e3af8ffe9e2315c430d4f038bbe199e7bb8ece87f70fec33341c78e9a1b0c76741c5838e07143214ef98c861d2a771c5010a3d3b6e2e785c30919101620290a90d3d3b262f98d1a8a931b0c17e45458a92170c2a24ec39d860fb41f18e429d8738fc1f28e4c9d6b176430f4cff837e33fa759c3431dfd3a8e1c184049d17007c0b44da18d860bda330c6610111365e2b7851c9aab15cc30d4d318226370a3aec2df0eb9348639382f69a3f1c6c62b4d1d867e0c9a68dc06300be31ca689c06300be01746ab8d3108f2355240fcd13103d345e2f0857d1d85207e02f8063091201847258e411b6a381c23c860b0bda207c2978e509a2702ac26d4d119a9204e46964d0f826234b209ecd0f026e04f46c94d0f9b2e04cc6d24d0d866e06ea685c0631c811d16054806100be0c742f8874506a134261a28ee11a0f0d6c682c6ad0ed11dee25f877a9a07018c0308d018a02151a67fc2870cd9064e0c881931db533f62e785d303b533ee1be83dd076d0a5614a820e99f3010405f807a99ef0074011802919eb39e42364cef9d560f4a675c2a7219933a605380a50b3533961c48410829305240934ce398e23a22670c33d19bf404c0c148819102153c43f4cdd8e9a1c542894cdb8bb617f266cc45d0bee175266bc62f1d6509ee13d83f899ab11bc22f83b099a713e42894cd1873e15742894ccf8c3218547f34ccd8ace3cac30f4ccb8bb217f2418c619030620c40c04cc98a021472663c5f7090d331617680fd06090eb62bc84fd0acd0e961d283ad0055330e1a2835c998337dc70185651c1532fe35b8738987f17b43a2471b987e1c6a65ece1f1b1209647164cbb8e06120265cc5c50c1106de0db8378996b3a043104cb38ade186a658c4570c6d32be34586c68c6717cc3194cad868e3a1a655c74d0d863fda654c4f90a29329e1208568994b17ac7664ca389f20904200856c99431a5c36d464d8bbe193264fcec90ec9193618786010c9a1d5a64ec5df05ca0be4383830e9937177c17283411db53266342876498a70cd46294c97875225a20ecc60f03af075c0ec85d4992b0cf44234c9381a21142132c0c304ca024a648c5e10c41323e022807a991715742ac8b609913154c2ab854f16b51d7e3af874a990f3a2c2ff4c7180be31c2640c4f90a2d31fe609856898fb168c63dc6490ea531d660e8e7a98e711742464c7180c61222637c38708d11986388866098d700f407a4c69854602ba633c5070bea1752632c2850382095c12343b9884a14ac1dc42b99ef20ae2218c0e502590e3e218838e98c70ba419d830098c30a8c1a64c5f8be2182262ec2d90dd1316e1a38f0298b31f841bc4c5789ee145262ac5370d0e1c4a629c2c706f131460fb82fe989f04241804c4d8af61882625c4691893173c28e438f871e0f4a623c5c508d13116312861a98871ac439b4c418c0a170c28f4c3f8d4a0bda417c19d09e512e626584b8901720bc405432f86860cba417c4bd105d30ee31682d50b6530e622e846c986f0ea42374307866607fc1834c358c56186a619c2df068a0c3a618c45d08d51abe34486ae985f1b6416c86d28ad715ec2b54c2d836a0dca615c5f70242122a614c62d05aa0de2613c74d0c01308661082f8984b042c2364c238a0a140c0154c218b6e180260fc083010215aa60ed00906b906ce0d980ae98370434182425f8566097a60cc1ff05fd305e1708330982b020c0408c0a98271d3c3954c11858e0dc2607c74f0c0130362168449015d302e27c856c98130a8c1aa4c078106108435a4c05819e034a019c03500ae02d404380331eca1972569c42f0b292afe05380a50b2d0c660438319034d2a262ea81cd0056140c10447c7870e12143e342b584ae)) (q (ReplayFast.packedGroup 6 0x275a886c5cf2217117c8414f4f8a0e3d3a80ac509202934763818e8108b2132c240862302223472884c5591f1e4272814c5f31ea51d7e2ec875e9e3f3c7c28a4d218c5a40a2607cff9181e1d9265dccbb0e95145e0f28d2108ae145a81dc4a32075145e0f282df05ee1b1c34586370a2d1c6e38d8c80a1eb43d42365107873211ba882c4950946231a881c1ef03fa00aa1e1c5f5043e141c1e185469e0317dc7804b93897a2e4a862c55921893c7e3458f1e984f177c613510186ba402473f4cb5996a1cd2812c3450af6409233fc0970cfe134a87fc4bd16d9348616f8d20a1fb0d1452b50fb8226126c1da8dc0a087115c821468585be17ac34250e583ca439287cc15d030143de25f894ca1eb0e6428b50f3898a131c5d4409b898a026a878cc771da6404a31dc1e50c7543be26284c7118d424e26290929f233e44876c4f90ad13b7e76f90eb98ba0be2874c4bf165132be6578516a1cf1c341d850e585be347a871c48b091a10dc26d4e859d0a1802375c6490dd543860d18850a1bf03a409450dd819e06ea842c57b21191e4e84287928e471c8c86dc04d030943662bd8fc2a1af178459c45a38566168a86ac6870e6933fe0c78cfea02b08642a346ab838218e43559014a1a708a41fc50d18a021482866c5f52199433e2b78ee2a19b0f242a3472383021c8c0c250cb8af61682864c0470465431e1008524a18b0acc3234c7f98fe17fa31dc63b05ed430e75f8486a1830b7c2ef830c99cb191474e47799d861de21e8c3d10a891fae76187eb097e1fd2219c43319c942fe24a89baa17b03ec23650bb897e275285cc10d08dd312623486151891273626384c513b1219e433886b093a276a433c4a3092a219a4b1c963139942de2af89c292c712fc25d89ca90bb217424b8962a16b237424b8baaa167128c24a849f115142c6858849d094a2cd2858c8ad0932232267ec1dd19f942be28281da89233afc0928490a14f12fc25d88b8818306040c280c10375429625f84bb1479428e14c824ca1430804290509f897a2f3245dc8d3097a22ea79ac0f51e6a069a84ec57b1d690e5e1cb8410a1373c8c6655099897e2daa84bc1b106e940ce0819032a12b17d410f85010a853bb622b85bd1dd9424e2638afaa12315bc6224d079a0e1882847c4cb1d69423663e8ffea10f15f42a985a0a10b155c7ff874b1d0212bc81750838a8e150c21c83d0a1033f0c1a28d069ddb3bb4236507f820630da83ec96520f712f44a74a3f94ae12f451f507983ca15646d0c5d91b413eb622e8fac96b341e42ac855f16b141e65fc855d16c941de0f88e789b433ffc746874d0b763682839d07320eb12fc25d8b7ea0e72f2c25e8b88a0df040c237506d897e2cb2835c495093e2cea7e7c4c51f9d2dee25f84bb16f541a61a28ff8a0cf27ac25e89d6971b419c25e84bb1719419e5e784bf170541961158544a0c717d428485d497d72f5c25d8beaa0c3132c2628bb4939b273425e89e2a0bf0b7c77d505d94c62bbe25d8a5895db2bb457784bd16092bb625d84bf15d9416e5c284bd178d416676b8b36a0af39e4234505589322eb2821c2d90d6e0bec8218516a0a70e6464350518712413e02883b08f27155c3c9900aa09b14140f8851ea09715bc66450498be61752823d0271901411610c850903b5410e1cc903f81da11b267fc0bd19fd40f61a2903b09d2138c1ae8d051dc140ee1a28e7b1f961d2c2728e811dc140e60299031809e11b21cbc56f072d191e32385fe9e5715bc818475d868a1d72643cc8719a51bee8058f2b205d1a0634086faa06706b40c35031872e103a817c5830bc2187a613c2df0e86309a816c4c70c3d19ce27b85db0ce540ae27e85831f4540a616a8370a04f32bc17e50259a0e3f0a811c5f50645407e2f78ee89ffb17d47fe501d83ca3f9e7f38e7aa0030b7c8008600a037189462f409f85ae027a7fac5db1fe940660f2901385be0bda807c1e505f9402e27e85830acd401e2138f20a00b0b2c13c5003855a09e266dc54f19b53ff610f85469ff7160c3104ff58a9e17fa7f9c5f30a811c3e38787689fd707ec13c4fe99d861fd27f3c2df20013dae7b584889f3b0cd47ce4fe58a9218027f0c5590aba27127eecfd9169a129446f4fd9893e128c4574fd181ee00aa7e7c4c717452d9e2ac855b16cd303e2ec8c0e9763127c24c8bb09f9b0d0463a48019d8620023e8cec30fa13f2e1a28c749f8f189c30d446388c600aa7e2c2cb05013f0e2f283450c413f0610f85449df313f42ed8ef89da33b443da4fb986863ffc76587b49e371b4c77bcef71ffd0e5e1cb8f1a9f6f154c7d88f8f9f1e1d927daced30c413c3e2be85531e1d1e4e2ec87930e553ece39b85a09f6317842be861e9f5b17bc2434b618af6160c5b04fab8af6160c4fd45498a921d327d2c5831e1d3d8e7b18158859b0b34140475f8ebe18027d1c3b50a693e861a18ab69f3f1a14395856c9f3b0b1c1404f9b9eaa2d927ccc0a900553e5e08884809f2715ec78741c7838e39ea7c8c6970ece1882102c2050a453e3e3a78ffe9f1715f46484f898aae2f92786c52f1e191e9676187a49f0f07ec2924f858bb23a32609cc130ad53e0e03c81529f0315ec6564f7fa01a18827bec2a50b2d347e2a68d1e98b7179462d4319816a0c6207cc1fd01f11c8606e872098ab153462a4cdd8a9e) (ReplayFast.packedGroup 6 0xd146de51b780c6017c6d851b585ca0d0418651b38ae218b416785b29b2f0ea46cb51b1855a0dc28d7c06300c21512796c5731e5a148a664c56f075233228d6c1d704a50ffe0df83ff041931562f08c549e7700d479d4c85866630a2388c0b51909052606e81488def04d438841938312064a261c07f09850a5629986f70529469e021807a98a30ce462851818a3a41341d24fdb819e3f6a875c10908d542b62b7851e983b30742ff50a1853e42b26ced0eb2305340e17882ef0bea340c28083c3074a42848bc4c1b9b3a35240998db2859b1314770408f811e0b32062c56f018a0cec0ff851f0ba2306a8b9c3431a0d4186091848d07a6122a08ec11d06453e6617083430d8903162b7904d018a0cf40fd82cb0a4a147c14085c90a0601340478c352302007c8b64eab8a0233be2fa821f210533a628183a70a391fae19b81b518510d8612087b4818b15bc826836119de1fac82583a7018a1124423919f22da01848944a89866e06d466f40c58ade1fac77181dd20960e9c2808cef06c24134062916d00c2018c8d191728fd733bc1b0856f209a1fac31585b308822a2428e85cf0a0611b42cd80fb1f312a263f583610ade18ac22085b319de41341d3859b015245b23f5c56f209a15bc1b087eb19d2183c6778e791d56149428e846d0ba2170c07d8a889d571fac8d88cef8ade0e5e1d790c686c315bc1b0904b1dc614041d383af03e2089c1cb90830b8a11ac07d8eab0b5a0f421cbc5ad22910d868cc8361072e14140f8821705de076a1cbc2d70ade0b54161836120c23ef48d3862b075e0e9c8d680fb08ce3aac6778397235e05e4279802b00be137c2fb848ca35f30d466f836786ce00128d6c56f05aa0b0c1b0846b0b8a173c2e9851f044e45c2830c5250a3a089c83051a786c2466416b844d075e0e9c0559179234e02ac1d383af22d9469e28281f11897085c0ed43618ade0d846254e8b8b9e11a21b0d1ad045a01bc2b791af186a080431581f103ba0b541d3836101f605e427984c100561e943e88ec321e21eea1b0c3a7235a46bc16b8201012618ac0f881dd05860b54156846b08c23a2c0ce8eab234e0d8437386c300561e9476190130f75469e3e881b29d1705fc74591a6a35f46b40f8820103ba0b542b79173235e14742e7850308da03ec01551b1874e45b28d7c3a7235a077416a917303e208048b651ad85860b5c2b785250a3e0ebc2e78505044a3b5403d8234a3570cdc0da8186a353130427951a7823613ca43ac34310e946962fb81210919031619b862d22f606c40628cdea34717d42a351738f4a1f444008ec30f763fa41a290f105be3f9c27386c495170ebc54550618ba2170c8b84bcfa0c245cc5e751a1a0120d7a8cfc103035e05fc7dac0eb08d5385e1748c669a1f0d0c7da8ff690bb37cc6c4825b1c3d199642e8976827b04f469a8d0f1a55132626486649bdb0e9c67b4aa39bda2aec25e8aa29bdb12ec25f8aa09bd3095c3da4d7f8c2e061a6bcc6170b6535be6b78e171afe096c6f64d6f9ade095c12e8d789adf35bc12c8de8a33b0d0c196519b8cca132400251998532093a1e8d14907a133a68bd8ce90b65465e19f8e86a32b37c46c3825d1c5509460e58250a32703940925191881e140c1c48522a31f035408b518d859e0a028c5c565048d46262088004a30f0e542084ea9824e0c8a362c6c505ed12d636b8743096a0cb2080c10102ad0e3e1c78ea9090d4616155859a87a710dc1e94c338bca30ca8c1c34306b91bfe37f831ca3033aac2264707a0261c1c619517ba2f616ca8aec24122b9458e2fa91790ba9289e8b18a26a1670d0c50250b1a16642c28bfc32322fb03a42ea4a01934a090450042ed85d60bb40154a8b86760e9c545517985de45e28a9c0610152454a8bdc42f089945e6178802aa2ef10b422651758c5630d42d98f0700093a162ec8e849de717647794a8b821a3312513ca8b068e289a8b9c4c7175545c61a8831e998b331418282eb005545be2fb846505e21752778c45909963bc28b6ce79005603ec235516b82420c728b4c5d3063d459e71b8e2b06b2377a8b2c343065543be87788d3099623228b1c345068628528b0c6cb0ec9038607080e30ba9457e178831ea2bb3fdc1a18ed0a2b70b8416f8a0aa2b332ac7ff515781ce12328aac3431f15454e02f8351063945460478182a29f0d0c7434f8f9f1e3ad28a6d14d127a1294427514d8932127442545178bbe145a8a5c5d308d145262f98542a28f12f45985145824a12328a1c93b097a24fa8a0cb2d097a2d1a89fc9bd097a26e2668c4f919a144f62a7855913f544ee4f484bd13a9279e6f08e2d06b238ea4e9c9d3097a279a89ccfbf030d23763138c5e918b237425e88c4a26f02941a9513597c212f45ce5133897a2f8a898c217064544be1c383d4a25b280c2ad89c6a25713e42b35129846e323c11851278aa2300268ec5e31a393b1e2658ec6a24b044c6d95123898231da890c1e51b41447e1a2835a999715ec63e8cca9d8f11647634fa38af23e8a88ec98503ca280a7d9c7151f6516fe2f28345223912b60f285e5203243c416f86a5095a16fa88ec57b0566341a88dcd050c411c3e1a2870f1f8544662f68e7ca22f237c24e8baca22b125425188caa1ef12fc4e74a23897643da248ca230921444e25f8a3ca223024c0c1510f897e))) (q (q (ReplayFast.packedGroup 6 0x14042a3846521a61482232c83b0c2207bc4ac860712ae154c4a983c90ab2254428090150f220e942328720907707bc4ac860712ae154c4a983c90ab2254428085470f22460428f8465045201bc390d1570ba9181e0f789590c0e254c2a78c9712a1181e3c886070b1a163c77a46078792181c2e78545043a121c2238791015e135441d894c8c0f0f240f78959023e24042a085470aee082c10f890f05be176422e8487091a13040888eb522c20c42208c05304110fee0768c3085ff16342a141ef8c1a18944ab81ef1276155417f41ef8c4a255c752860b12a617142a68469075225420a2c5ef0c15047e08f8959028a25440f7862512ae153417fcea512a507be08f860d12b105160ff814505fe186430b8c40828b171c2e886070c2a147a08fcc050e42243c62789510ab215744ab893b028a0fec497895103ba07bc0fe84110f220d1441f884d00f201bc221894f1082252c1e48ff307f23b6c2e785d1023e40a2420c495181d20fe81d8c988cd3128c63a44118f2210444aa87630e2a32041cc905687f71e4419982d51a420fec2c7835487f7111c21f80af054e15141fa8236828b0514497833305aa3484118821d06a90516487814507f617142f9894b193e1d943a78e7f107e21321fdc90f028a0fea208c5771f850fee4878669109a10444a5845d07f519a6420883e8823177c24e8e7f0e961c0c763894c87f720fc1e4914501fa30e20a2c1450b9e17242e885c30f220eac7a980fd08d505162ef814507f617142f9894b093a43ac42643fb87561e441d182ed12a20d1433485770b1a3f0c4aa84110eca3e44365823b1976151c0ed83f31cf208cc1fd85d49977082c8da891e8cd30fc42a0414587561e441d182ed1cf61d2c3aa8e810c96051464f8fc30aee150c10c86691cf2175264fc5f3129641a464cc443129d05161d183ab0f22019403c83f3109a32642e285f31296044c58e814499330bb480a802b01fa0c0a627c1ff0a02148486789571833157c1d4893a8e43313c4ac85f10c0e185c4198eef009e3ba44ab82e90f2230644a8855b0a9a24ec4a983c3043e440c3908322989f313c602cc0512a5313e17487910bea087c18f8323193225442ac855d12ae24ec1e18c4f03fa440c19d8720989f3af46274c9983fe140417f86190a3d31e628383cd0a8d313e11882c306a130162a785570aa6254449d895703fe210e2b783a90a4921062e98c4e907f0424236483d821a318a41dc4bb129d209e2ed85830c3d1c2e64c862289a7134c0b18f4d0e15208e2be85531959206e1cf85a1197e144a40ccac7068e298a409ce87211a0cfc8d847f5867e082c18f47678d1a1d9a3ecc33310651efe10f82308f7b154c7ff463b85c2090438d84190c751cbe7c5872f18f1078e0f18ff68ef706b405047458af6465c1ba82ad21191c1e2f287068d1f14cc2968e428b63179464f8ee08a6330142158486802b1b8c00a44dd884633ea069c0cb00ba034a23dc41d07060eda1dec3f10f8d0d261f484150b6109ee273818f1e61084e7de8186838b38141858e3682bf177477e41338bc6327c7fc411582be02ac26e802300c6018402f827b0bb20d24773874b1d020ef42638ff91a2639947098dc31b2a204c149847b0fb203540cb8133022a071410943bd84f60d240af80ab09ba1ef4761806300c2017c02e8e651c26370c6ab8da31de61d7c3ec8425077a03540cb81330df23ab408b4349903209ee13d88230f7a207a13dc023098e207c298415f80461fd43de881f015613743a2827b0046125402f8dc31a26040c0af81370ef5057e2f18023092a0184709805f1b86018c732847b0f7e03b40518de5037605ac1ab8dd50322036c25d81630d1e1d7c0af8efd05260d223e9ced30da50a5625f87d2837f10940df82949033008c24a87f49027018402f8e130616370a0a9c10302a51e0666e878090070b8419647f5897e200a3ecc5331e191efe3af830b19763c5a3dec023098e131440c47af898e1df23d5c4c70f791d160118531897e204a13dc023097e1eaa011c7451086008c40d827b107a14c442085530afa3e3c2608c708a6314c43df8023103617dc68d453180c2017411b82d50fb20ab4011881b18e21304684427b80463b2440d4023804620f413d8db50f7d09ee6d8847101561374298830b04f514c60308023107a018c2a285771b6211c43a2884301561374742847708f2342a13dcdb100c60184700847d1c0d008e3a2884319b61efc011827b0f5e0b7c4138ef9107d09ee0118db10e8a210c031806100ba08d40ee81ff1c12390c41d84790a623c7a011c7451086155c3fa854f107611c4293805d00460ea413d4cdb8e8a210c2ee806100be017411b831d055a0cfc73587d919b621042a9864699b73c3c030805f063a0cfc02e823503ba36c43a288431fd220ec27b854f0a2a1c4c3458e810ea63bfc23b8cda9fd3365c7f44f0f80c2017c2e885c3064539ae030805f063a0cfc02e82371b6211c43a2884301560b5426e88410a4e02ac05480630b3a15f4787859908ee11e473551b785c2190a7b4c6c305c23bb43214db580c6018402f8f689b63018c02f8db51b61209e22c88269b6b017c23880ab1b6611d426e8db48e8b1d1440f84c100c631c440d847d08ee38fa3a2c81f098202a4031805f0e8a1efc8db84891d4e206c3ec835308ea) (ReplayFast.packedGroup 6 0x33c38e476789ee3ec43b38f189b4f15ec7d98cd2996b32d42d04d5b81023d126accda71ab2356a672cce509e541262809048819b03340dd5145891a03748a251dd9dd624b28edcdd71b5604dc69d440b8386102a8ecc08b02a13b6676c830ca3af0d1c49551bb867e46ea8eac2e50e851b463688f188b77079438a86c30b7614528e8c3431dce1d7c3ab84e523a1474e2518ee6a3a31ab48c151cf83ca47366558ee6a397170c2a151c986863fe20bfc0eb02fd0b16162862d1bd5471e1698378a38b10ec8c251c3915612f445351c18316069a6d6c13f18d5349e3128d269b4f02146ac8da704ba36b28dfc57b21d93d060a6831c8953108c2738475076e3d0425451279526068c53e50d7830601240c04f01842e3c02231c0e308c5400e86b831c99431354215848897fb042423585d308be11848014bf78ad232841954b5796ae2fdc5fe855d0aae2fd25fecbf717fa14345fb9126a37b156474351818ae220c27e2c57103f23f12863c45d08be33ba1d2d181209a308c1d290c69da7404c7698fc28a4b148429285d10c320c12777c3330fb2013c777410585d2041418151bb84760caa8dcc33d030136061e48fc09af7141c1e685409ae311742434c8b991636046b882571af5364e30a861906e134b68798bcc9a570c842354c1b983634ac6c981411a5934ae09d81351a550c862e285d3064130b63178337185946c62b8844e8cdb0a343364d35990234d28d2c5730a45465e1d38468a1ff43fc5d0518b817a3c828bec30f08ee3b8211ecd171fc6091c11e8162a2d30d1c1728113093a1932785c2411a2d38662e28f0a8b8717442e1831e9bdf15cc0fd8ee2844b02f4112487590ea0d141a388889bd70cdc1ba4c8b9916386412d8dee9917097412c8dea96d30a7c2d682da96c70ccc7774b5796ae322c5b18b68844b0a2c7d741d383a60c54112453f87ca0ee229cc5390a7e17528abc0b9028601a288dc291231543d61c38cf6a1d716b422950d784560282073c0e722f90a9615284350b3519b6040866ca1a709541274289985e200a0d4c28906b206340d44ddf84de3efa16bc2d7019608e2510ca21143e0d1c5424a21868a0d0c5064a0f94420d141a18a0e9b53164c11c4d359bbe34d409d8da49abb32046ed4d599ab2096c12b8d5c9ab3356412c8da890ef02f415a469b91aa12f445e416782ce1a6a43ac87510ed42ce49c835ca1430d0c1a28a0aa0ef032c8d35069868a42ca81dc9bf0da62a4a814c5e321ad400e8818302a00311748244fe98d5a40427e8c21f046d367673d8ecb1ce934e62e9846a997732ec63b4d27859616ca692c2e11b39348e6928d391a46095c6934d3984b2096c69c4f678b8e3d9a69ec40309bd304619a8c109a6f087c2a385d1063d34966928d3704ba34f22dcc4570b7243d27d1c21f059608c2622c57118891a1622c84010d0a1cac2b342058ae60ebc102481b8ab6206a7d0c3432236460a7c7c0c7191d3dde2a788f09ea744f44f9855313e9046606a81189e97177c7bb90128b7716ec17b4f419e8e1c12036c06d048b091423d4f35836a13ca320c6410a25065e0cb918e983b177c60e4ce389aa338a78fc55311d53c3e0d6815a9e1b0b0c10d82369dff163c7ed43278bea0c9a198c2e104820cc263fc4fd0af2154c63f4ef5868239d41ad823b20053af627c85ff0e9a1d2c6438e6b87323da23a4c01b0e910bee81f82fa9ccb07ec709c5730a3d37ee21d90a09bcb15547d14dd585220a341428dfa812f015405d8285012d370e22e91a49b6b131475a4db181aa062c79a4da3a3120e240024c2b88ba30aa6cac5d9190d355e6188d1b80a211a268bc34705ca0caa689c43b0eb134462a68d169a1705fc64a81809a1338cc2978dfc99f717148b44a878be6405463c802a94432a1c1a38a209523090454684011521336e21583d68dab39d41a086d4997f0e7c2894cbb9a0a330a64fc0cf09e532667d08b028d7f00c403441a9835219e435f4c819a22050c09b8db2805b00b40434c7581b6045a627c0db02c5306619b8182856f11ac23081268357096414282b680cf019c0d54c0f8b5e03442274c0587e23d2a4abc02d00d103a6074812c909b0064426495185ca0cb24a7c9090da624a24a6c3170141243e28d841088170a34205484d804e0ec241fc029004e0bcc38642bb850a0aea41dce01061638ca340c5f10c15039607281268b171a042c547918ade30ea232c05700b20c42205cc8d1e810fee67c822e83df15c4205411f83de256408f89570ab2154c4a889530a020fec29081dd10750fee0f78959023e255c2ac8c1912a1047e23281ef12b20fec4a585dd023e24043c8893b0aba155c4a889530ade140486781dd2002243c6748cee8f231e4464c483b83de25641fd894b023e240423285dd1e7e3f923c8c4bb1299181e0d68337185111961fd894b03de256424a894f093a213424c893b0f22110c4ab85590aa625444a98501075230dc2908469020e41da1fdc1ef12b20fec2e185f312a6153c2ab855312a224ec6cb895687f707bc4ac8465127615742ab855f12a2254c4ab904b0ade433c82682010c0e0fea390cc7922f23c02303c791094a21341d38fd118610fee232811f120207bc4ac893b0abe255c2ae89510aae254c2ec90cf03ba0fec7f2446583de256430389570aa6254c1e4855912a2)) (q (ReplayFast.packedGroup 6 0x1eae1a085df05c234543778647183a03b40ae82b3033a46e44a147a5952a156454d479d946e156451c478995ce15645744785a03628a239bc5711a4d1bae25e8b4281cf1cdc2d140ab897e2caa051cf390dd6168a031d2212439018619e891c80bb0374093402381ce049a010c4fd1bc9005e00b80630f39005e3ce83a90f0a008c163806100ba005c01087890f0a008c16380170146024c16a80ab021a46ac649479d80460cdc3c28c3d0156303a3c4c20904691e16030805d046d1e06076845708d51336317833709990c2e2608d7a860b0c2c182434d821a0d323bec10d1a7228623bcc4c71c951dd66918d6f027635623b8c62b1965187e7978e7c8af315e42d1434d94320c2e2e9846c838b15cc74941599cc638442978e5a80c7018c02e83f882a70cf413c41159caa36fa080c57307523e1a054c17f1da9017e19e85731f8d008e02f834d022a008c3c481010efa02a48a98770820325a47648c9707321e043c240a982a602a4184834506a6040202fc05f00ba34d4054806100be05641848353061607146d9430b81520564184835300ba054c030861f0276350c1858d3a82b3017c02e8c1b01da06740a9815922a61e7469287b68c3f017c1a28dae82b3017c02e810d183504560a98023022a05640ce805f00c20c7419f88011d86018c1a687790c3e03b408687a5184212743f785f718e5187e02f8061063a0cfc7618c3122021fba1a6c1031891056602f805d02b234d43bc41159d8604543dd80a9069a3b0c3f78153068a040214ac4791c09040602f81011b5e11e471b41159d861eec011880102a602a4031806106a60d147648c710ff613046848f128047454c011410180c6018402f82948047054c05480a300c2017c02e83531d720514011881f0f5604043d781bb0346476c6ae830b1b49040608a805f00ba040214ac83b1b75045675c81450229054e14a87e302a61dd43ea415382a61f8c3ee87e70c3e36f43e8806300ba15641fc83a90fb536f6031805f1b8a11f473347d79caa36f230fc1530fc61f743f385d90c021d2c7408fb10fae187a3eec59d015602a4031806122321f742cc857d1cd238542978e6e8faf15dc8d787dc82a71f8c3ba81530fa91dd6031805f18e23b6c260877508061f9a3bacf271f6e1f720a9c7e30fa2017c02e87d70fce12743ba81af02a51f5e31391190fba48143ed8d1109961f5a3f1c7e3052a110c3e84295852a008a72bc1b122a1320e02890da9893017402f81569807042469c8c82951b12fc5464431886247625fdc2e505c2263a5b3c3a9189218125acc0e108ce3b9200fc027003e318c07c883293c72d645fd8b67180527364e6922513c5359603e80831ac935de040807d010635da72ace5708fa11dc72a4e579cae11e472f4e1780b610947d443a181ee11b201ec03d07410e561ca8e1698fb17fc3a6872918fa095c2b443ad8e2a1ca46698413075931fe2ed8c7ea45b129424c88cea4572a6c2528894a4532b447598b1a848f070c1468246a44f11dc63a52258996276a741ce7b1d063f0a911cb571c991a3e729868f1c11488623890b116aa125c45a521f8ba6117c23091031431487685888d1167e12845da521b88ea11dc6dd45c78b8e17442a1521983ba3fda65fc55109ee32fa76cced906b930ae22e84691b8630ac1c383d2a42f11746188dc318de03da90ac34320130d748048ffea4272b742ae8b068a7301fc25b841f0cfd07e60f681f900550bce7828539043e0bca74ec45d1d3a11a2908c19d235130861ae86e70dd21b0c3a78c20a41f3acc806920aa25b0d044a84fe19fc244b2906ce8119213fae7f58ee6851f0a4c1478df68fa71f4c759520b8686200a904c5c70b9a174c8d6447f88b2132c23f51ff868e3fe2770c3471dc103de07b8107005547e60c491fe8cb3033c32c45378bc214da3b3c54d0ecd425e0d191f8a05b178c81641ab816e06aa820c337212d025e04080969f6702ec820408f866e023a751c41d1d453cd60688fb29af718bc79a4b698be635ea4abc0d116d1243e0e7890e859f02cc4ab41ef859e07ba63cc5f318f110d621a8f7c89bb11d426e518d8ae246326abc45d1aad481e2e085c90b22151c21c8ebf0eb200120b2c0cf02c91bde06a86f6a2ff0bc48bf51058c26337a763c5e31d8d42d688290b4a31b0cd48c65205875232e2831c2ef20c5480e59984c7168148061f8875a9dcb013c77251ff816a069a63ac19118e90c6e18d8390805b096401651fd809e00ac10483a720ad0e2e02383f707fa3efc0fd83b107163b5215cc0b70572021a8fdc10b01f63d3a7adc3871eb547e68c1900923a547de2bb9094a3eb15c474951f38682479a8f8c6cb061947be19b91ed85a606c41bc4f459e8a46ca8f5c11323d53e5e22b8f97064147ae1a382e5026547a619e8c44a3cf0b946524d058bc60d0c8088d050c4503a607487df08d53166317833718b230b28f2c10302b531f663e85fea3c703b487c4fe99fd21d5a2d2c21f0639115631084550b4947861e485f31ae1477e2be85e11969449624e9124a1d730c422e8ce508d13fae80491829bc715cc19a82c71fd5327e64f844e9a3f176c66e83991fea1d347b4874a9803079468f4bff97fe30042c18c0297ff15ec2be8bfe9b73378c6dc81371a9d3ece21790ea8a6f13f42c185369e8b10bc19a8d211852) (ReplayFast.packedGroup 6 0x24fa2dcc3471dce1d2c74082cd05ca1b342ec830d04163a143a685770e2a17645a384f90b0647542dc8b448cd30b94773874b0d9a17641a3830d04163a142bb874d0e2a2d4427c858323aa2d3c2dc87ab137d16e608685b903ba171c50c464f868e3b9c3a58e81169a0b345a1464d915a45a459a44c58262130e19b81c3036a34246bd84491a72385407d907705aa37ac3e587d5187646cc1539181046603ac61082f38e9211a211ec23b03dd04c665182f30cd208f40988adf10822b6c76b88990946316c2628adc82630b942ef84770262130c76b8ed508ae2ff46fd864d0dde3c4a326d203098a132c59a44c380c630c4076810d098622b443187d309ce3492261d097137e327409c8d2482630b9473d8feb098619343a6819d0262425c36186d72076467419d810d21f111de5a6909710824164457423d85e619a417281c31946177c1a7862b1a1208f444c916915b6117476e8c3112d2269c076864f19c908f631582e5047a1e246858ce723ea11dc22e8c3112d203b467284c10b6232ec3e9813910c511de7648941109622a40f2870708ee43c24a0c2e522d224f40f2879c847b22bc8b48b3708ba3b746188969138203b411e46698386328c1798a7d12822a4c4208a8f1dae222c8938668928329f42ef862b1a12222c4a0849d151e117476e8c3112d226640768ce505be193e17c84c10c9e1b024a0c62b0ebe13044178fca927313a465d47ab8d861b5c80c8ff71a2e25040ee823b0ae20cf4802479d8e0e04e436244c385ca39ec62d8e831fd619343a68757084e1b5c3568d17233a404414284c28f1318ac62d92111fd50bce65181c31462281450b82f3145e425c42088791dae28aa179c34f1946281450b862b1a12342c4c58ce71e8632ac22e8c3101da11a411ecce509821f4a099c1130265070e0e18b4b228e070e0e1823d05e6156461e8e1085e730f467a423d83861e943ce8b571a160d3c17987890ab23f8417283470bb208f40818ed708d62cf45a4845709961bbe385850f21e108f61a388b319ce45a411e8b3c85e7070c3ce87a5068e2d5c6858fa905e60c146f28b4c85e734241a78ec319ce08f622e85f31862355c4b4883f01f64514624801705e635ba0e1cd0b0f5624e437789511d120d1c17285df1ffe32b4789874d0e96160436b8e810d9a345c7f1830f061a065406d81c30479254651b8951067e262c83c890d058e37ac73c49519d0e15ec51a46ef866e28c44e083470dde3c6c0ae80ed030206d467a4939952a2a6c502899920f224747e682c7067e37ac54647ab9a16328c3d58fff0e9a1d2c36186d71d021b3467f8f4f0bbe0b944a8832b061e0c34146819101b6070c6568f13084e08f44e28ae7183a191c49c84c3817a130a11ecf1312a2177c62684b1137a41e411e4f4f9ffe1d3436b8a3713163d3c83c8f1b1006067448680ed02ba46e267fcfff0e961b347408ca315361f0c502899914fa46f42ef8da121823c4c7c58c1d0c8e15fc67f43fb858e0fec7ce4deb8c5e06d46f54fcd9ffe1d2c74085df189a2a620dbc62f036d3ede36f90c08cdb0d1c17285d91d0639ec7e6874d0e961d5c62d818f0dae1b3435684271a2e0c3480880bd0cd93ea63ce8b5b15c23a0c73d859f1fd13e7e045815a9f0f1d8c6264c3d836a30f46bd430b86163c4a3cec79d14613dc60d781811e4a05527a7ca392012285a651d069142e41a41a38a7c8803090427c8ca308021cac8218f9e9a3f13dc68f4f45928212ec49f451789f2145a793c49d151d32ae4c5890d140a3c9c0f28caa9e5f28e424e8a2a9e4f28e443c8e7f14550ce63db846a860b2d747ec8b4c84070ce4236830508c2117c10181f300550b2615e82c9015d3bfe05282a900f608ca772c46b08c206160b481849c2b11ac237846108be05a470a4edb908e05a460c4ec9938e218c24e89ba9d872d74457849d166d2cc659884bd16953a4e25e8b449d132d2425e8b2e9653127459146eb8dd62ca273cca2f097e28a2546ca8d1525399e56c84bf15bd34e6086846b0efa11bc22f8d389cc7348c76a4e1599060ec2708cb2f097e2d4a6fdd0bf137d379624a9058815702ac5a74dbf966212fc5aa49b9937e12fc4dc4dbd825a055a4a4c949138d1eae54a8b5d16b62b8451887ab138136ee10c90829adf08d46b782309b4b08d411880471adf032403d4d3980a60ec23d2c7a51539349e62485429a47173c863494983ca2522685c10d18b211aa684d19f1daa040c0d7846f009a03ac6854cf5a1d22d32058c2d301612d663d78b26802f005c5ac4cc5802e33d2659c0171ee10e8600b83a098e3005c90b4c69802e3b9262cc017243d07e600b81f881ef005c07b4c49802e47ea32cc0170cb130f600b8c589847005c7a24c21802e47f204fc017013d2ff600b8bfc88c7005c2314c0f802e3d3a390c0170e410b1600b82c48e3b005c38e4c0d802e458a5a0c017184502c600b80b09517005c82b4a87802e2a1a41dc0171dfd207e00b8fda8a63005c2984801802e37ea1d2c01707491fee00b916c85db005c17647ef802e2a2a3f3c01719891f8e00b91788fc3005c88147dd802e422a3edc01718d106ce00b81b28fab005c60640f9802e03e23e5c0170f951f4600b87e08237005c08d41f5802e07d2057c017015d1eee00b8e888057005c01547b7802e39e23d7c4bd1681))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf0c1938bd10fc215dc68e8e8509070d0c55d4327843e40b426385771f82171c1d983270222120a3cec79d00451eae011879d1cc51e9624f855d20a91e7604f80790f033c341a84305804a0bbc7544225863e1d4480b9128820b405c1a88fd10b1e2d1a04fc21f0bea0c7c69b85c70872163c057809f00ea3f42038c21f0bea0474082402380e2008c2a785590bf23aec07fc4bd17b5008e011821f18f20c145fe402381fe01c4011883d2279008e038855901fe153c2ec8bbf004623c424e822515a9008e07f85f916ae1e740114225844a3c5a31cc49d1cfe08963a6874b0d860892082c2e9020a0c7c60787aa896b132c759431b99de0e1c8d140ff81fe30f401140ff804601c42ac855d06362cf400f80ff13c218e45e885770ab22ea446785d90ab22c0c55b8c9905c23e846878621027e143c3b184b50fa518e62ac801f13c21764300874d0e961b0c1128ab6863728dc10f85f500e215642fc801f06363f8443883c3093a39fc3a587e11a3a27a218dc0710ab215742fc831b0ffe1ff457388b30f4a03be24e80ef1fd50c6e2ee8559063612745e888db0aee11648478763112a116e36182e11fee143c3a1431b8786087c3f085dd0bea156478b874d0e961b0c1128d1d1585089677e8781063503c60a4846a81df067c78b87570d5a1d2c740874d0d86177477e8ff71d660d0c808831b01e203bc0f084cf0c42089422d8638946f008c07f8e6286373fdc28791b6804701c42a78559004628dc5f741d38436085c0e9802b07460c6c1fc46fd853e02ba011c0710ab215740118b53167a087c2fa86fd1a4615dc693846a81532b5c8c4402380e202a42ac80228fc3174c3f185c387563092011c5f5043e1f845e88577240e3a1419f85a50b86008a5e8c21f0bea150c4a0c5cf189211aa3f0c7e11766127447147e1894612544674721a17627c2247c4bf16e902a62fa821f023a0f0c03c823503f23f444a087211eae123c08180a88e4317d410f811d078601e411a87e10e4101c62fc807117a22e3c25e8bd497a32f44038c07117ea316e10f8c7917fb355c1d8896897a3154c110c5f904422f425fac30500e111fe26585dd1d021c0c75a852b08fd03f607e802a972306e45adc2d3014125062fa8940968f0fd47e04941853a0a7c8e5411d85e20472191cff718ba4042110c4bd171d01c619185f916ae01c42ec822117762fd40388bd509961e74475849d1cfe3bcc3a5852b0e0611fa110c553176e30f42a98b1704421e760d7807923c90886473849d04423d7a191c32317761774038821f003e27d44a083370c5e06d43ce837306f22b4419f834b05a60b840578bd508b2132c38584f519de0f2c8d1494186462eec5a388eb128239fa5a3c323177601c407f8b5b09323c5c4a0c74b17aa3a042659228864701c461e83228f3b0cdc0da862f06e60d2c3dd432380e20c8c34d821f0bea250457f85dd093a39fc3a5879d160d250603883230d36087c4a08b43893a25465d184bd16dd25062ec85f51dce08843a58ab3157a1e763818d1d08fe0ecc7b343239cc630f407f42218686254207fc1af043e17d41e1807902b603fc3f18941063d01c6038905a81f308848d1401f8bea3dec19d82e918c6007c419821f01f20c8c63c81268e6301e40818f0e80e301c423bc4bf172101c641e85f91462157c03890e9060b087c0fe8d810b8610bc3ac407180e222bc2af8305043e04862fa84c71de62d0c3af407188ee154c2af8121092a28bc0d680710e422cda090c5f9146206b403881208e43087c2fa8337035a01e47e88235058e1c842e785c90a121cc47bc80ff030d1c8603c8fd10582087c3ce41218abe2d1c87b4071843e17d4090872101fe01c40a84b47843e17d45fe81dd046a01e45a38b3697fb2d748e68ab296bb087c5a5c5f5168f210437e8b43867e15dc8e5447788ee28de2fc8a31897e2e3a45ac4bf117922be25f8b6e90c712fc57844778abe11dc18288af14620cfc45a8862915f17e43d28ae1212e22ba518c21f063a17d48af8d370792049a23bc21f08ee33ec76a44778abe17e419f89410f4a11dc570494180f2405c7e843058bf20c142518495119624fe4a081fc916b24fc0d188b4945f3b5c5db4a1789762f424a8cee70eae1ab474289498b3e0d6a4a0cc49186124fe7428ee70b3e468245ac8411d0a232c2bb8d8090c7218c4508d81094622ae2bb8e8490c7210457f484b989a2c62377c2e916c61bbc06e83228f3b17d42a1879d23451eae56b91a3072233ba3cec3c70b2d1e268bf8ea883fb087c866410583fa0412383cb4d0abe2fa237ec4c7092a3bca377c7e10fb119a60dc91c68c9f41b45a8464d9962190a185c2c71bd60cfc18545b9867e37aa262c6cd2181070e09881c31b7d130e0ee8a188387130c0988dbf1a1604c44e381c30c562ba454e834f14720b945ae8347098a342445a8ce723ea25243ce44c5826228e454e8347069e38da199cf2711150b361998d20847b133437e8c2c826304c419b81c3098a08f416685b90c9a040c70a464d894612ec45545b98bb22a4c5a682e5068e16e44df86070f56193468f86cf0ec630c45a7830d0c4231241058577229116e60868c0318621932166ca2f1ce2128c76b8878847b3b9c3a58e811cf22a341a3864f0cd20b342dc83471dce1d3436b89bd239a40743da81dd047a) (ReplayFast.packedGroup 6 0x85c3c048ad8006008e011820103e22a2a455c89301de03fe07f8b96804714842e78503004522a60018c9701de30ac44ac8f10aae22ca449c0ef000614043ea88931a46465c6774893a12a17d410f8d0108721d64681831e906718bc748482f858e1332174c2e90c3220ca3eac5f70a02087c84a81fd1a0231e490383cf22de1f54448882f0b2d224610081f1005520be14f90d1013e3bfa3fbcee3209a080401547d58bee087c68083cf212a1d648b547818f6e057a264c00506ce13221b9c3730fa213ca292ce8b0a41135629085250a06141407e43a5814a02b422842ff8a020ebc17f43a1885610bc64440ef800615bc0778303a09a0e9400c83a90f6e42f2111c5f50b1e088c2a142e9a09a0ba40ff851f0606140c07e41b98bee4182077c003019f17e406240238a0a0e82001c1b90046110c0118003019e06e43fc84d50f0203bc3fb87d48ff30b2c2b8833d0cde45d23fbc5f91d8612942ab88e68fab000c06780ef107a18ec3ea85571382250c3ce8a948fab25e44f98acf0f3b3b9c3ab86ad0e9a1b5c1a191cd1bd2404226ac781019e06e4011844308ba25a46ab85f7107a0ec41c3848709aa1f543ce8f428fab1d242088d6f04361f523cecad71b451e0668481b881df06e401180cf000620f468487810886153c405855d0ff22b8c59c88b1138603bc54b4781804606e441e855d0a9e033c0018781088630c4076896908ba17dc5fe89c3070e121c26087d3152d1e0657984bd161118ee58b855715c10ad62a78bed13de25cc5648b8703ca18ea0e9c55d1f1106e606780230b3a06e43ce85db0f022c4441e89ed03a6237c3fb8bad093a39fc3a687570dae1ab45638343239a3fac8088e850f6a06842c182b48fef30c456380ed06861b4c3608be71d023fea0e9c0cf03721e043ce855703a62d323c0c7f70f0206e44178863894622d2417d1d10fff12fc55247fd842e1fea3c0c7f70f3a176c2ab81b9019e008c76b87fd092a2acc59b84d91f9e0d0c03c87811c711ff63fe84c71e2e21043a5833f1daa1c0c7cb47fda3a22aca3fbc1b9019e218a3cec1b900062b3c0dc8003019e2c5c5f2909711ce0d0c4208a2e8373153c00181b9170e12f45e441b98372153c001879d0fe7128c25f88be8f3b1e74001854f23a212fc553479d819e000c2a785c7897e2bca200c4bf16e106e606781b903a7008c03c8f0d000601bc081906f03a63b521e1cb13092a2c020e9c157075617142e9846103a645c20dcc0030a9e15740678ae3169e06e44589097152d06e6001855d0a9e2d3c54b855d0a9e000c0678ae3068621046158b38819f008c06785c706960f0c61481b902410f0e30c8c3b085e051a083c0190125033e1e180231846171c19f8107019e15dc001879d08021eac5bd8bad093a3a123d5c8d50976237a200c5d90a9e1004742849d09462eba200c89310de215c46b88bf11de0b840f284008f3b0d2c22e859b087210ec66345c780460cdc6904107819e008c60185c70696308c16a842f0cb202bc06582d7046e0c5c10b8151020e08223aac3372065171e067802305aa02842e38f0d05523d022e3c81f0141033e06783c3821a2d8a067c0230b8e0b541e1862d187618641bc80cf23661d5489482171c2a3abc07d8c2104711d5601182d50c5a30ec30c81ad06f11bbe22e896918623a647b5464ba1ae024c60c45c780460b54283c62d1b2616ca241c44d0e022d6a1e3d06b16a10f0e1a58074864f3a14551831b86862bb2182c35b15d90bfe3db8c0c80eb10fc03a427f8c3235e2087c33d04fd03f608780fc844b14242e7850702bf03dc2354147889202ba090c441015d047668d846a80e320bc1ae4003800601c462d410587fa08ca04fc053219101c60118003043e3604038858f004601d622380ae8007000c10f8d2308d611a4624831a803f22a42ae88ca8007008c00f8443000501c62c683c70a89007e10f85f505aa308c3df8fd1008a007c03883051f1e3214104407185aa3f443df8045043e17d408e809f00ea303c1a582ff015d007e022821f0bea0f0c03c86ef060a0822001c21f0bea000c00f8071020a0ba41124105a1620414090814680e3007c001821f00e204145a58147937e15744f64105937615744ee401f8006008c00f879d020a051c4d74105843e17d41748105063d051e10f89ab10ce048200fc003028e057c00f89da82bf000c3ce8147003e219c2418bd0828f1e740018b5d003e219c2e34003843e1eac00181472162057c0908aff0aba2b6a0afcb110aba2b7a0a3c0030f56051c44d8afd09462f442bb90931de5051e00187ab16ba227c24e8e7f0e960f0c10f85f50fc2347458240038f560c9c858814700062eb42ae8b3480073b9c3aa864b0bb222bc2ae88a90346000a0a3d0b1043e04840a3855d115a1fcc3fb80ef1525051e8588d2308d603b40af8ac68007348c23580ed18923bec0a38cef05ba000c63343278f560c9c3fe90ff0bf212ec85a47fd8f560c9c2fd8495093a237c47084f917a222442bb90ef11a6483c2598ccc864f008c2fa821f0bb23b9c3ab86ad064e0cfc742835b0aee0ab42238fc10a86173c90083f50466077481f8fe4890715dc773874b1d023a148478482864f0c9c2e38ab117a20d0c45545c79dce1d2c7408bd10aee3a146da8343155d0c9e10f85f51dce1d2c3818e810bb2)) (q (ReplayFast.packedGroup 6 0x285c0e940fd8aae157400b897917e62b3c4f1863a803f090416f8e7506821b5436c86d705620b6436586e70da6078c187835d09d236c200bc0171bde03f200bc01f000617e40e1801703fe11da00bc00303b617e400f81c3002e1404651834f0262171422f90832282450c2078ec51c6a2a4470d413185fe007c00185f90386076c00b8131039244fc16f8ca30bbe225423583a701da03ec17c86c10d9a0c3410588911b49005e0ed801f0bf2000c0e185010be611746188d5712d23b5c1a780fb074e328c673802b002e3c146b742ff803e000c175ca29097a28b2098c01f02620bfa0edc01f000617e40e182eb03b511de3f790d083b7076c00181311af610b422780d1060f02942c642ff85fe2d620edc01f000617e454681db0c9e177c183847700c618044a18f4488ef000c0a3430793720b7c3278ed7186203b417c86c10d4a3e543ab888b1e16450a0edc01f000617e40e18e791316076c43c81b5121a28d419b85f90bb228143838f2f060d07d60868ded0efa11ac23081f4826317e406280fd803e033e00185f90261007e2ae855f003e03f40678499094a37bc26a40cf81fa37bc07e80cf003e157c2ae800314e220bc58d833d08ee23ac3d28bbb1cf61d2c36691f315a116ce57b84bd1619072628085b31daa33a477183970b8a1fec0e490828f4b30c476e80ed038e27d223bced7044a06bc76a8103030e117c4ff88be81fb11dc067801f0abe157400180fd0932129426a81db245648b4452885b11e6221412085f308ba30c46ab896906820d3c07d83a71c36339c0eb802a89ab2eec76b88ea81fb000c23b855f003e15743d280fd019e076c2ec86010e9a1b0c26a894f01da30c445a87f713a6238c48447f78c021d2c36682df1fce07748688da504160c44186811310e9135648b8a2513261e7450941db8b663b5467484610fed03f628081ff09aa3b8c1d783a70c321f9c17680fd0432076c74789e1049d253e0e3894f13a6238e4da89e3134522fe2e28dbb0f6d22d645a8ab712c2278c5e147a597f229c44be8ad113c62c6a23bc477019e007c2af8d090e0e48b22d9c103146e11ba23bc01f0aba2714175801f019e15742af89c5000616cc23b4707836a30c46ab80fb1db516ce2d989d3121226fc4d145b3836a0cdc0e38fe701da07740c390d101873ef405280c30b1b0d546f544778abe007c0678337036a000c2ec8a79122e264c50983079dfa1804076874d03021b5c45f40cf819e37bc00f855f08ee1264252849f17663b5c47142eb89aa0c1c78483a705d603f223bc01f0abe000c2ec82ff12ea29a45f88acd048218047658d1686c312fc5234147866e3b5c08181ad030e10c40c040cf803e157c2ae84770e0d007e00f80cf0c5615c416585b30b1a163c0a340cf803e37bc2ae80cf0f4a000c4fd42cd84f20a8411840cf9846007e06783611a120b340018499094a007c2f9845d18622ff41e69144859b000c2ae82cd06c22a146848ab1021a3b7462c846d15760cec0868fcb033a44e255dc5df0c021d2c38188a115fe3b1c9094ab1859a15741b08d0900062a142ef86010eae1ab43a586cd156215742938345223e19b415684492252082c860899e9563177c300874d0dae24d2542ca41097a29621b0c2cd06c124d649a8b191e162a1250fca1f14c621fc84b8a0c86c31e941b049dd926a2c645888aff150a3fe48068f0a86c3000c2ae89fa859b0d84601800305aa2774166436186c230f43d2c49f094a15743d28ed711bd0d862ae83610bbe18043a686d715622aec4824ac7897a279255dc9d31e16267a559c2d50bbe18043a586cd1bd60cfc860820b1fce417c0ee80ed0466022c8d54ab186c2177c19b905f01da385254ac7ff158d0d862ae800312260b5454a8deb067e17644c88a6f0c021d3436b836114192a56001855d20b92a4e49183471d09222e5498a051d2a222a51bc619035e44e2517c6c10d9a3b024f0c0ad07a11d7e1a28e8313c21d7a4fdc34f144238da4f1c2411b3927862c38e7b0eae1ab474184271f96447c0c7918a9273138c49c49dd86aa029410e9128938b000c2fc81310abe278c538897d15a226fe73d89439d963c2a41dc83b014123be4d784bf135123861d387fa916b2b6c2af8b029163012c0278186915b140468083872105224e1d783a70fab1f8c66c845d03722d0217fc4bf09762c942af8b8085d3047c25f84bd12c903be1d382fe804727bc25f89d08007000c454802301de000c17485050faa3aac1d3889285d307fc17445058a0a154c85b4505938a155c4fd44d583fe1352011c0031152008a23fcb71097a2e92011c0230a0a11fc2af8553000622c41d38eab115922c6011850508fe157c2a98893115b2ce47aa849d1de6132c5a24023800622a4282847f0abe154c0018023074e3aac595855f0aa63a4a011c00308fe154c2af8893004622c2449cd2308d114160018969075e0e9c3f187fb0a0a41343088cd888ff03bc44988b508fe1274455cb75097a2ea223fc0ef115a000c1d488b511561764300874b11c22f0c23f8bde91c31d343a58e810e5213f4805902f1ed212bc56148bf82ba0cc245ac003192e22b607788ab0aae3a22449c003112622a61d4889588d2149422f84611121224e44988a901de225407788930b22000c455855716ca160c45683af074e44bc722852f1c16) (ReplayFast.packedGroup 6 0x5c4d78a8317f62bf443ccc3110c703b468a484b95fa325c56f47f98bfe1d3427c8c8719621d0a3fbc10b01f62d023f9c2410b0643b23f7d0a5147d1f9e2c88e4e8f4b0b944cb477d801200121efd07707be35323afc57912951c864ce84bf13351c1e25f886487ab43d41ea46f7869e19bc0024531815a14c21a4c0b306911b5619a8e56805b02cc01646a580fe359234bc5e322f90ffe02c83fe869300e41a444d3832a134a342c02f0ded06a605e81a88cdb03ac76a40218bce008231dc4bd11b118e68838cd28bf7005c72645bd8732158a2abc4a50aad164e25284991199158e8398cd3064d0af615e82308abb452c62845578932226a1a6d19904610bb61a682ed1431143e1a18f928a0b1d4c32490ca89d32884425448f814a0d5482040df836a46ac06f8c188903040c8dc445ba2c2313220bc12b2249044653284bf1485005e22d80170222000c2ac8a84802f116c0888559002e0c9e5bd905a8443445488b401f942e2f9200bc0170006007c0818ed7035e141200fc01708b604442ac8003003e08840678b430d35007e00b845b0bbe04442ac8003091e033c09586010e963a0400f8417224a2bfc1938bb8803f177c300874b0e061b3474080170006033c0958559003e35ec260909d11d212045dc448f88b60444110c5530ab2007c110441791d2436445043278af63a0a088c01f000615741b083270ac61574088801f002e13a40818ed708de3b544a083ab08ae17143db87210432150c2bb850f082e123c2ab849509f22e2c3428bcc8a1f3f9c613850f16f62fa2274c5f9146213a22b1c01720fe04422afc6150c2e09e22aec1111dae005c0888003035e040c282c0e91f05044600f800302220d8422d8111003e005c193855d0006033c61884e91ea6141407684a3038d155e5f884bf1735123e2478bb2864f0c9c00b436186c229a2088c01f002e000c2ec8d0b08b604444428477132629c426a8a530c72284a088c017003e116c2fc80031a16157461880cf01da3d4c5c782df097a0be43608e810d9a157c2ab91231d3a0444619455f9af613045ef902f17b5157600f855d118612f446d455d800604ac00f9125115512066bd84c10c5e044c63684811d2216f42ba8ca5058e333a149c293041d155e58d854f163d141e5dd854f177d14167bb88ea89d32fa42a78bee88ef000c538854f14e9116e4548016888f2b1c4e741b7866a0b1c0db441797d212545dd43978b8a40543db42e985be284a101cdaf0276350a0fbc20307560e8c0fb87e6856b15142a18c05188d0aa6027846e83ff07fc3fd401f802e007c1658571067a03fc16681ed0f6e11ac07d81f903ff0e8c54541c987922a1a08fc5df0bb629b207fc33d01223f1207ec5db01f9007e00b801f0ade365c1d483970b9e42f45a0401f802e110c00180ff002e047c0ff84e9069e007c23b84470552072417480ed08de30c41d18fbd13ba103c6c189391c6a105c5c242a98676043422d401f89d21764097906f1dae040c76a82a9056a007c19d83c381d61c8a00fc9dd12722a544b19073003e25c215aced51dae153c1e18c5912720ad2154c0030552125425d8a4a83ff047c07f8003066e04c40ff845b08ee03b408681c905d3000c43182e913d907262a781c910ae128c4b941c98fe62fb428b89ee823f03fc00b8505064e3b9c3a686d7023e07242838a930b0625ea283cee70e9a1b5c54a8f0b20ea2f9a0e4c979159e3c2c5f9411f8006153c0e4811f097e25ca0e4cee70e9a1b5c36181c9203a3c2c4d045058006005c1548327097e047c4c68a07239e2902154c003055113a60018a210a9e283a23bc0031102128c154ca650a9e298a109c2d5047208dc2c982a9054e141a07fc0170886342c00b8213199211dc001801709aa13641a789410bf613a44338aed15460ba407f8e3909c643bc24e813f026a326c52644e9a0de3b541d585c512c62bb455187b70432150c2bb8e8f19fa343a26aced7019d11de00b8cc90426000c19b813103fe033c433845b01da0ba655190730da61b1c36086971f2a0ba478582410662429482e8c0b0966295a22dc46f1f7a3b92109cd0b04250c9e086833b21720c04176c3ab07460bb2109c0171992149c2ce82130006116c193847711de19b48e8898e88ef000c17491cd1dce1d3436b81e50f3a24d450f43279dce1d3436b874b0bb23b5422b896320e62bb419391b705c2158c8b2445b952a0bfc22d88ef207a267222dcee70e961b342ec82df203a1194493878f0ebe246a17fca0b097e281a16cced7058b040c76a84611b79084e00180170c0e033c2ec86010e961c0c3a68cc912c62a8c77e80ed08d6115c22d8b7b175a41745e38ec711bd033e2f983c908ba033a0ffc33720de040c0d682128393274c0f28fe71fee2842098c0a5014e06c41aa82c481ff21d425190a0819f45146184017802e03fc06785f903ea2d5a07fc0cf0bf2031469c40fd8bba177c52740cf819e03f407f85531d1103fe00b80fd1d262caa067c1e3019e03f600b855d0aae03f428281e313e503f62ab855f002e03fc00b800301fa04c411e87f88263155c2ae85f9018a04c207ec5f9018a072468485570aba005c0018a6d11ce129407e85570aba342447384a500062acc53641c98392078e2b781db99d20e5c82687fa83a712f425f8bc88393155c2ae80170263))) (q (q (ReplayFast.packedGroup 6 0x1c8c8688eed1df2074a419ca2320f91a6e18385730076335c2e48e12860f00ec6bd842d106618440da862f066e238c461869b060e113a475c2c7001123a656184bd1555238e4718337007523968d287f71e5920ce0da88330b9246442918005220a1cec7de484390860312471c56f186a172485648d181920a023bec2c71bde15cc66b91910b221df2459d22d167a127445946658e1a2332251c4a30cc9091e1688eb7048d23360e68a7e8bd70e740f545e78bd629542f38a768bd717a42f58bc0894723342518495109d2336429849d12b9232e25e8bd687bf390c1ef8e3c863f08a418f807a91870ea429244638056118c06e848a863f1d4418f47f595ae0012397c72f0fea315245fc343218922d62be85a2915729c42a98a6c914f12fc52444d381b6134a44fd0fd16091c66234811d0e31226e5c98bd691330864119489588d630c42e2910c911f00ec513488d92d2018a445c0ad06a52226296852b1c190b6e14f82da910b179431091f10ec9216e4ab823690af215c42d872f10a9080e1018e369107153447b45659cba38842b28e6090f3050c6f0486789b22f3c72541379a9a378409b8db690c72ffc7ea8e6c909712742518b6c8ff346b413b47e792d20e1c5fe46ab8b221aaa1e9c3d30c7e122a355c6691ca51a6e27980d10b5e1246216844e8027004c24844a18bca18ea031c4a100c519a65b08f9a894342c4250413b9c0a04ec6d5452f8cd214b42978e448cd338042958e0a84b7379c6b9825b1bed034e06984f28c9b10b4279463d8c5e19a231dc57b1969128631d84a10926234231dc8e509362ed228bd0f30a2d17ee2638e408b7b178c81545179766132c69644ff815a0d52274cbff0fcd13165a087e319b1074e0e98b7d09762e1a232c4fd0b0640bc23a85348863129424c88ca8703040c1c0440b8bb215ec63e434198ce303c606413583ba098201dc1351a1200ec3f741f7868e3e2a01dc465007641ca0b3c4c50e9500ee09a8ed702ce07d401d4167807604d40b3851683d730548958c0b05221aaa0b3c109035e0cec69c8187030207dc218403b8076059c2de81351a1207ac83f8dfa83d7127c24c89da807713a409a8d09002e177c2ff874d0d863b3c7a5803b05be1d2c36686d71daa115c5518ef90e8644b473a91b509fe035c2054167826a34244b181351a1216f42748017026a04bc2868aa31e96177c2ff874d0d863b3c01d82df0e961b3436b89e3068244b46ce830f01b607040f5816701e9145e2ef85168b7b177c09a8d090a2f005c2ff874d0e2a16f4837451389f2193428944e995da11966848134870306bc19e81870122335476a41358bf60e0409a8883093a12945288a3512d2033c64b839914e633745374135870204d431d88c0826b04d41c085df002e1174685846b13a603b433341358bf60e042ef8017025617fc3a686c31a16274c76781351b6d0e06232838110f612f443e4465802e17ec1c0849d094a342c2748465192e30c44c580ed1e362812274c5fb1a16005c1c084e9186203b44b483991b2a264478d8a0c89d31274232ca3b097a292a1c0c38108ca13a42ef85fb002e17e40fa85170bfe1d343a986c30c9218f434d8c3101da031476788711cee212234dd1c3093222dc25e88c68c7b07d461b80ed1d9e219228bc1f50bbe218416f8517113221e42ab451790c630da1c0c4651a16005c34d838110c911962ef85fb002e1294232851710ce17fc3a686c30c7a30c40768ecf192e342c4cc463d8bf613a424e84a508ca145c00b85df0bfe1d5c356874d0d8617e431e893d1a1626ec0628ecf167a04fc79c463d8bf6127423280170bbe17fc3a686c3186e03b47678d0b1095145e23285fb094a127427485df002e145c64b892d0bfe1d3436b8f0b14f9145e2ef8adb186e03b42ff874d0d863b3c68589aa88cb342c2ef801708ca17fc3a58e810e9a1b0c38a85fb094a145c4b48c31073203b46698ecf1382033c7e1858313e5145e2fd849d0ff111962fd849d09d2005c68585df0bfe1d34361871508ca25a4618839901da334c76789b088cb26ac498851715fd0e062ef85ff0e9a1b0c7678f4b0e961b3416f8465070118e645b8499114d13a668584e90c7222121c0c03b0bfe1d3439484f9182a321c0f0874301b20e0431e8c6a910b177c00b85ff0eae1ab43a686d70d861c54442886590d212f44324885867a404c76781dd01da11bc1cc8cd30d3615cc77a8881911a12f444748678bbe17fc3a586cd05ca0d041878139183918e62fd84a50bbe005c27485ff0e961b343a686c30c7204046518c1d027e04e4767830f05ca266231cc5fb094a12742ef80170bfe1d3436187150bf218e40e184430ff230c44b480cf01da0e647678cd31f5632b44cf47f9802e1fe4425c9c9097a27623fcc5df05be1fe44a846398946177c2ff874d0d861c5431c845d186211a407683991d9e334c4f64639894612742ef85ff0e9a1b0c38a8867175a3b3c076863889d317ec00b84e91112177c42588811f022292440cf43069e21d4673484b913e127c24a88991136325c4b49053114113a62fd84a3094a12742fc85df002e13a442587a50bfe177c3a58e8102022b9c6518c4c8f4b110c06244e98f4a17ec25285df002e17e40e18881088617fc3fc874b1d0213a23d2c2df0f4913a62748b1a910317ec251849d0bbe) (ReplayFast.packedGroup 6 0x2bc15d8d4919f23e3c6c38df1231a00dc79482851c390aee20d8e2b0c5a16741ab82bb1c3a47d479442bb8176015418480810a7a0a1415d8e050d761ae46758f5d0d6a36cc01681911b0e05b46e743fb899a348491143c180063a1a07bcdc3078203da150c57303f6378c15083fa8ccf338c057464b8aaa06e22cbc5f52096087c456451d8a02425410f91a30872147416085968a3b087c28085f5212a481c8bf91a308721efc44883870a3a1d646c9463984121044818463189f215ec40d45a58ba60bbc29945938c2a18641bc44998b8612640ff45798216320c23645578c5e47bc08345398b9e174c3c44533823a07fa28fcd230bea126410f88950a6611a428f8ea900560e1c7b3451f85e2037428f4533803204742e98ea88a47280c2a689fc8a3f087c811450f809e0822269c2ef1e010af63688738830b086c15e409181220612266c21f0bea16948af812686eb1c7c3b183748933009417782171d510bfe36186d70209030e685801701850ad631691f48263170430d41058da6478c40140c3820a095409882b504e6030c25f8aa905fe291215acfff0ea6192409890cb13a504c6098810504aa0ad44ea8a4715560bfe7ff874b0d9a1d3436b85d9068e3af424c42b5897e030e09880c3020a0ad417f82731ffe1d2c366874d0dae09545338acb068e126668f8fb70f690bfe84f8b8a856b030c0988fff0ea61924082825513e2432c4f8898f1ffe1d2c366874d0dae17644ce834705ca1262139c5051ffd04160618963224220ca061c1310c5e06d406182c7036e37ac15a84f31a26002421e87bb054e338426f8273020a25a215ac0c3058e04c46f5829b89fe0d54052844e818706d431781310a1a15d474885cb08d2030c88241318c5a181c09891f50536197a098c1310bb23ffc3a586cd05fe134c656834705ca13342bb830d0416250415a44d39ffe1d2c3a687150bb21c8489082df0a26249a17fc5d90cce448417f8ebd122913366568fff0e9a1b5c2ec84cd22423af468f897e899b274c78589068263181c16a862d1bd6110c09891f501fe1cec03d865e826304c408344b59cb214cc70744999a2e208c36f830c89230d14862446598ae4834389446186ae00ea174c2e105d110de3a48410879f1b0474086cd0d2d07ae17181ea8727000c455438f843e01e411a43759f6211d478c436785aa1efa199ce1916cd0a7675f8367000a10dc26d860f0c260a741b98350856b452415a431b832a14e216dd1e10ddd093e49f84d4837315f42d0417f884e134a0a8c2ab06e903260358def02ba01ac0a890cf0f7e087c84a823501920b6a035c8c300d605442fc80c50c6206e40bf85f902ba054403580c50b22093c858888d08ba17dc1d38893071e001400487510725093e0a8806b002e2a8c18d863882ff17e40a8806b018a18c400b8ed70bb217fc3a9868d0c9206e40bf8e73078e20cc291857903a506e62b981c523221fd20bfc5f900d6054400b8ed70bb217fc3a9868d018a41cc2918aed0a1e2a8a035c8c302ba12640bf8151079e23940dc80171a1605442ec85ff0ea61a343a58e810e06118432488e5075e05741d387e300d6093c3fd8217215e08ec86589d30b263ee4199406b802e01aa230c5d9116613342328461097a2d245ed902b175111865e18bdf096a2c820dcc3a7075e11742fb838f037211821e7c49902fe054400b851f0bb217fc3a9874b0d1a192474083cf0a4601ae2ec85ff0e961c0c3a986492196450424885a1097a01aa291c4cd097a2d245d48bdb20562f7a1e7c5d9079e22cc8a6824f0cd2168a28fc15d02a225a46188d571d3603ec230c3a70fea13120bfc1af02063b54230846f075e05fc4238169090113365ba8b9b165e40ac5cb44998bf21e92232cab715aa2a6c7788ac2879f12942ab8499079d093e1278adb15ca119457143c797620f1a248cb9516fe3bc45b9424f8932093a1e7c8cf1cee213a127cb03210e2c020ecc5cf0fee11b20a8c8c302a106c6150920904a6009437f415183b20b1c0a881d90bf20314127815d036242c44468c31075e03ec1e78b410c22147a127c24f1af50f3e1d783a7098907660a8815d0bf20cdc06283cf0ae609e4140809111ca0e9c3fd84910efa42c422e85f7186207640bb83788923040c0d6866d23710f3e19b815102ba17e40d884cd2162223461883af074e03ec26286110c1e46448cd91ed00f506c608181ad1f3e1d520a8c151058e17e406283cf02a2057400b81b10c061d34394907303a62a8c2c184fd194e20ca0c2c019021606121e7c5f9018a05443be82d3020f0f3c0b48107151106c62fa821f21a206c445643cf836a0cdc325424f81a212420d8c5f5043e42541608d01079e165a0a8c15d0f7e0cdc0a8857304f20a04150822f19f2040c3bd81ad03023fb47c6415182ba1a6c30a81511d16148a0a8c151074e0ebc3f18723011601ec05281b1049e35fc07d802b042e42ba391c3af074e1ff41174151866e040c0d681870116054234dc4cd066e005c1b8833f0c7341cc7d281d282a308bc4a68150860f18e42528b2882bb00ec18385f902ba1fbc421877c860f057418387ee8ccf263425f898e82bb005c34d815d0076378c11d85df0bfe1d3436b8d171545057634d803b066e005c68585df12c60b7c2ff86670e9a41cc55180ed0d861b5c419833102ba)) (q (ReplayFast.packedGroup 6 0xc963f1832486070c0c06243b397ba12f45cc437b81721d02078c0f10fad0d9623a836486e7342c4e9436982060ff21b2c3dd09ba1be433e84aa808301041388c9509d50d8e21680ae869b148c4fb4321810220820dfc3b3064208ac116852f1be638240df8e528643353c2958d4c863b11c426c430180561f8c89841099bea38bc12e8d8a81cb0424072846a856f3b443694071822632942d886cb09821ba4038428d85be0d1476f41c388ba17bc4b4846b074e0f4c8a2405f80be0ada0a9c2a91e95017e0a98adb00be308c0e18b3700be054c56d80c51dd628ac16f828d167224f459d84fd0b062a3c12082d7868e2fda02fc28d02a62b6c59c8b3d0afa0b5c02f893d167613f454782e104822fdc1a38eeb1455017e16b828d16722cf42be81c3166e0c0402f830d8b2233ca180cb3309762cd216bcb3d167e0a3459c87bd05a71d4c324908684af07ec0644153951e0a3481481c3166e0b841a182d31a1e18840ee87630ed21b5c3569165202208ec1568257127a15cc0a942d3851a2ce42c18b3a83872a3c0e182d303ca457459d42d3851a2ce454781c305ae2cf4169893c85af0d0c2a691de85a71fb43f8828d167240a454781c305762cfc80d85710e6e28ac2bb8ed31f8607743b187690dae1ab4160c33d1de90aee1a1854f242a3ee48908e871e26191c05e818f052215f480341c3951e0b84146850d20522ce456d8ea7167e070c2a785ff22b20b443a6875303ba24f436b8649066a06e459e8d21237607ba0dcc54f0371039e2dd80e6851b0b0414642b79a1626ea146c2bb056e2cf459b828d0aee2cfc2ec85591e4617fa15bc2d305762cdc146857716760b0459f85d9002e0adc74385ff03ba1d3439490ed047607bc56d8343151d0b062f682c116450b4e15d8b37051a15dc49e8d0b137607941698a2b1da62b6c0618c3f167d0b4e49e8d0b13760aec59b82d10d022cfa168c00322410aee15d8501051a165c10f8cef23460f2c55f844e858312fc73e8b34857714047328a2b051a179459d8577127a2a3c78583471efd0aa60ee80c8851b342c4dd828d167e005c15482b7166e42547a58a2a856f2cec27c82a085530a3459f8017167607740648b370bb2321c59f80c9166e06c410f85f50a86173c31b428d9676342c4dd8527187e2b6c1548b3709f219ac59e857b056e07a43408a2b05be17941a290d9051a3e443b18d190d861ca43a1869f1d9e44ac1c280d919190ade61f8adb1a1626ec769868114550aa661f8adb0bda2cec68589bb0a0237bc84a8543127a28ac10582df068a3b0414686cf167a1b0c80981dd03ca433c59b42a1802e3e12146c5e508b60c3213ac0172109098e23a847d1b8903962e985c501ca0c02125d1d7123108be00b8227836200c62fa8030843711ac1e1846e806306c410f89410a86086c23485771a1606c428685cb08ba348c221906f00622bb48a78aa2843706c410f89412346086c22e8c04843714340d88941043e468c08e8387076230341f9865e8397312423641b1818600ea0c5cd4b096e34ca0c0c1cb1a16082209bc34f0009049e0f2882c82430f242f991448097012c64a898104ea13aa08aced50b8a182a078d21b0229019e27388c8806f00dc3408066806f42c401b40e58c2e1822069c251069902c60658c8e80e700cc45480331dd601cc00180b100c63932039c03300e602c6150855680e73bac033c06310cd00de0018e4c806730f4018c031006600dc03382c705aa08ac03980d3063901ce072814901163062033c073006200cc775804f0462077401b80ed0932175c26c8b8d000617fc0338e5080e700c4019821700e607fa01bc0730672085c027846a806700dc01982d5058e013c23580b101a70da42ba8e9081630b4c163831d01ca052419b810b222100de0588217006e00c2058c03305aa3bac15684d9171a000c6a68e511b3e43bc28b814118f500ce019823680cf15244e6404f8b8a14e2019c217006200dc01983371f6a0602019c217006200cc11c804f03fd00ce0198365042e11ac07587b7190611ba019c0a1006633ec078831c8067019c19a821b1b2602840198177036209f2019c0331a55019e0198321042e18e411c4037821607fa019c033014100c6018822f006e18bc154834b01a500c601880370c5e0aa41178fd106c60dca019c149056d00c611780370c5e3bac18482a918a6019c67c803105aa0b4c1168b5700f637846c4801b0032010c12581271b3e21740198db68063019c01880cb2251019e0188309046e0b540588b570836382411a8d4d1bc2016413180b91c3e0204168828d1f923ebc0c581891b6e03946e840318c5e314c1a5835719d63b140188cf9045608a403382d70241019e5ab8d891bc2387c15d8e2d1b6e37cc142805703160dea018c62f18a63b14675821706960cfc270803105821124090403186ae0b541138b571bc235346db81371be602e4018818b00cd0b065ab8239026e07747bc8cbd10ad0aa60da8036845f00dc317822f01420b0408d84f2845f00dc5c8822f1d5e01ec00c81271a5508be01b862f182208bc1b582d50ae908be3178c1105520c741178127004a006410442a9842e08e4104841105510f5e70084231c0d0aee20d83d70b32390c2128e52806f3bac031833707f600dc28f9222806f0d2c19b83570c5a0b5461491ef1c56) (ReplayFast.packedGroup 6 0x37f40c68e051c0e067404b8e030106001c6cc80150aee0a5c06d8dff01ea35cc01a80b50296052469d83fd02aa0ef4700805b0706385c60381bf0d22012c6fc414980aa05220a5c0071b3203d46b980b501b637fc0078dfd052e06347028e07012e380c04183db029634ec02a83e31f5e380434287c71b55052e1ed800701b637fc7028e07033a04e6224804700f605541de802d1c0103d606d8dff1c0e112465b813907b610b407a8fbe8273003c6fe8297031a381404b8e030106001c6cc81391a76015401780b902933c748ab413981b637fc7038449196e10b47df83f701eb0cf48d884eb089903ce20a866081b7001c883403d812e380c1bf80071b3200f428883291bcd003e0078087800e11ba007ce07089210b43ed8df71c0a067404b8e03000e003c69d83fd02aa0ef470083831c120f843e587d11c1633046ea852f1bf20ee42cf858a801f381422d80b9000e36640178e07089210b43ed8e0522ae194c7ae800f1ae6021c12d801180223822007c6531e66194435386550172001c6cc802f00aa112421687db1bee0cfc04b8e03002a3efc3e583630fa209547058cc1050637e488d832104923194007818901e502ce3e38154812f001c74d846e810b001c6cc802f002a10a42158e031c020f8c23a824500d101863a4833880bb018402e8e0880c302cc6848da480bb001c6cc80350022379c705805d1bf2021404b806081670fdc11a409784b60a648694061800e366401a80111bce382c02e8df900c200543708d3b07ee112a030c0150dc234ec1fb82d505960b0c4968cb70b5e01841a183511bf9017612e828b0b3e0ae2008c0071b3200d40088d3b045a37e402e8e0b0516167c09c82b880bb004469d842f07ee001c6188c0500be380423e84df1c0d00460038d99006a005403282cf0ca2194c7a38f331fae37e402980071b32005402e8e0b012e3d6c700853f002203d204bce0b0a363a6c70180971c020fc41c3842b07a23a6204bc3830a7d0176224842f0df9013e00a829f055637e46fe804b817a27e2024c3e71c1100b61f08e08800f00b46ff80071ae605dc6eb81711b8e062412884e1002a012469d80b9034e1a5432a83eb1c1101260038d73009209442248cb7009610ac1fa80931e86113a025ce01005a37fc1be8e0507ba001c6b981771bae05c46e3818902fa01241288015089232dc049804b04e213ac2548e06809709542708015196e37e405e81a70d2a3e9c34c84dd1c0e012c2758de704da00fc6fb8e0903821cf2016c0071ae605dc6eb81711b8e062402482510892017401683691a7500b670084e1002a02e40d386950cf219540168de70d7e00e61f18e04805b3efc65b8ddf04d2012c6fc8df707ae025a003c04f1bae00e469d80071bfe01441288e050166138400a844900ba38041f182cf0ca6195c7ae8679034e09ec0c68e071bfa10b43ed87d11bee00b46fc405d87e2301421584031eb60314227404f807234ec0038dff04a205ac6e3804f1b56052423880b300aa138400a84ed1d36381c7028e0300ba0c6c7008283085606ca027c015032213b47038e05244e19ec7a68c4f096e3a6c7014039800e0da46ff4007810a094427080150892001c05980b7016a34ec6fc8dd7035e13b47578e05045a381c21e83f51c12379c3ee8e010a22096c1b282c90006057442a40079c0a0e6465b80071b5600e406d8d3b0296013a06dcdc704a2138400a83e906920b3c7018657085219e48fc8dd709da19140a485f7230e430a01cc0071b5603740b4400780720944270801504b211e4700800702d6375c8e086931eba0c6404440079b8e036c0c880390832022432e800702c63afc2598e0284b3094461e8039054a1be433182590112380418cc41507f50a9612884e1002a3ab433c8c752382371c0b58dd684b30df41ee803909c2005426e83bb076e11ec7038527013a109470184ed1c16375c18c825512ae37e412c82a51bed114614180ae822f3d1c7b283b70022045a208c2df145e3b3a18ec31d1e3e23b218ec54f11050946081825112d2005426c90ef1c0d094674d825107ee34ec1ed84492402380470280511c061044703842d08a20c7400a8cb708f601743718d730cb632547d985af1bf110461c1801508ea12a402e8dd702ee35ca128c4492402112c226842f1c121bcc2a2852f002e0eca02ec3e300b904ee1f1847900bb0914167401580ba375c00a8d3b1c0a04ec0a08d99029219142fb8251082211742988700882332dc02e8dd7002a34ec09d8e05028236640a486450bee09440bc82db89e213b422e8531090e327c3b8871884a301746eb80151a7638140a08d990276052474b82da8273095412c825d1bee09446f34015825e0ff42088d9920ee010c1fa8e0100ba375c0b58dc71bfe0df402d8e05027235cc01c807d03fe25a40de83770292381c6d584dd01b60052208c12f07fa3cfa09cc05d1bae05dc6cc813900ba375c0bb812f0e8d04e624c8d3a80bb04e402e8d99027e381202ec12f082234ec1fe812f12d20172027c46912d2013c86f44998282381209cce05027236aa23ec4751c09116e1f68e088893032c06882368823050c70243fb9d7e380a1f9c5e9068a15f4683432b848215ec1958bf70d5216d43b48c4c87a71d8c0ce82fe8797150c2a384391ef90f260f69044878713e47c885b717ed)))) (q (q (q (ReplayFast.packedGroup 6 0x5c82d81a5819207d40cdc1dd12c6456455140f381e6066c4658b8e83370ecc2a69133171d03ce07680f308ee15641c940f39862066c07985070aa62eda079cc3101e6065a0cdc1970ab203cc2834199833615640cc84768337066c1c98113176d066e2a78553072606660898506832f0c7447888e7032315641d9418d9fee2a8a0c4c913018624620bdc9d3002e32a20b1c2df0e123b3a0b0cca91a160794432415d80d22a8a0abc5df0e9e005c2ff41558ab6477a05ac501016903662bd90d905be17943b186c30e521d0c7678567070a0364399414d802e09ca08cc33312d204640e14127a04e049a048c33d0121052e2ac85a081f3142407c41498a02384a07ec0fd0bcd04ee2c888628273011418f41198752224a08bc3db07bd03d62a683ac81e70c2420b40bb892a017a05cc2df1fce0f3c809408d8dd60bac34080bb166202e412b80f3000602e4744808d1ffd03ce0018e89066e18bc28e8669102502363a687530d86192406d800314fa247415985a3011a15dc84a8a9681b70aa47fb40bb817636fa06ac2a922b102ee00b80c903ba456454640b9a036031205bc0031ffd02d62f688ad0a4102ce2b78302813b0d1c195409788ba14ca046c57d0aa64232044c92b1ab22ae444b81131429021e0ee82ec810b342c4324049907e413a01cc337043500c62fc80310bf206c401c886f13a613e40248871054207741b340498e0e21ac2ac85f913a600c431780490af60cd44094031806221ca01cc9d310e606c404288610b0600e2042c8731fea1d4c324874d0e52274c27c80170bb63a340ee80490b0615a411d81ef037221c2024c8731092012443080c300063ffc3a687150e52274c27c8ca903ba102c438836710be1fcc4374049809221ca036c58313a501a62218eb9018901764aa858312a5016e297868e80af274c02ac017190d013e2bd909a80970d0c1e1404986ae00c601d830913a6005c43085d91ffe1d343a9874b0e2a1ca43468e81009621b465484f9190e00c443785830a6e32448178535201608342118383095e104c202403193a6005c02488491ffe1d3438a886100761ca43a58e81009621b465484f9081600c4438404b809621bc84a85770071012e4e9902f201612bc434404984aa005c7ff87570d5a1d2c74085d90076274c430876f0eda217c1a19215005a3acc8088c4d031e16142c3918a807300b442f403585fe1d32017cf53069900b61a183c0802b0d14683401184820b9416b400f944e376a003c00f000e021c6188c04801f003c6eb8007002200540a68746802b34ec01680071b3200bc01a80971c06380400a806c806b003c6eb8e0108e2381423a83771c0d00467008dab052a00440038d991b56035404b8e031c020e0c20e805b001e375c041804b0cf642a47ae8ea3080e00e470384b71b8e05b46b98035011202dc04686351bf209540de823f214637da01ccdab0022012c33d8f5d1e9a00e40078dd7009e371c02481b51ec1013e0078dd7000e36640b688011ae637e401a80b7011101262248cb31bee001c6cc80d502c23c1c6fe40399c02025c7018383083a36ac008803900920efa025c0971c0638046d5801100720e0c20e83bf000e366406a801508923cf40cb8e071bfa1f2c024c52f1c1100e60038d9901aa025c7018383083a005422486f50df242a4756840702323cf40cb83091c0e37f43e58c09198100b601c8e00802336ac04b8e031c0200446ff84151ae6001c6cc80d5012e380c20e800f1bae00540b68dc71c0a06441ee847918d6045c33840119b5638040078dd7089200446b980491a760fdc0258e07033200b2025c4ed22ed00b67028479000e366404b8e03002a463c34186e3005a11ea024c0971c06005409d8e04802336ac04b8e031c0210740078dd7000e366400a8cb702da371c0c880111bf2012469d802f017638141f1847900d2045c3284049871608c2008c17b009a09c41b585af1d42112c86e83f702ad003e04380111a76381405c8055012e380c007841f031e020c00a844909ce0214228837a80230ff40088e011dae3012008ce05005a3814007818f000e366400a84e7008234ec02383f70022069c05a8d73071601247df40118d263d7400880071b32003c0c784e7008234ec1fb8fbf008e0e2c024c0971c1208c40cd82c904ca10ac66090650a5e2d7a008cd730022001c6cc8de700ba3cec0cd8df8808300bc01ed1571f763cc2007c19d1c0e025c701800f083a38042108e0b008238140038d99007a34ec01791570cae19e404e841b0892013c057403d833a381c04b8e03001e1074700800707ea00f46ff8049090a012a024c0071b32067404b8e03002a36ac0aa80d519f203cc6b940419c0a001c1ed845b1a7600f40248dfe807b02cc1fe400f9c0a003c22d8d3b07b6381c0ce800701b604e46ff400f81ea382c0078dfd031a381470380971c06020c0038d99089200f469d802f0172052c0a4403d81ea382c0078dfd1c0e11240208057007a052e659828e80af381c02d8e0100ae36ac2428007077a0fd4025ccf70ec10106703843b196e02d405e8d731bf216b40208c92807b03d4705800f1bfa063404b8e03010640847ae86b50d22052c6b98faf0de200543a0804b09c237e479a83f71c1200f46ff414b831a001c6cc80150e22012c0d282551bf20d5c4ab40f5801e) (ReplayFast.packedGroup 6 0xb54047c02f046102261d980171c5a362470f8cbd050a06ac492897f0d7a1aec1218fc91eba083c0038229081237ca01bcec501a5004e0dc8962801f11742358013067a003476b803708ba15e403d80490012022401d834f144e350c71b800f238623d447b888707da1282007c34f144e38dc6a182030286191400740898026003476b803701f6002436a844f08960494650401388ba0cf40068ed7006e15e403d8013021a03b40248009056a3c4401d8089069e289c71b8d4307da38ea044d1c315d22d5451c828d138d01ee757807b017e060a009ced7001a002422e85c1228a004c002873b0c7e469c245829d0f963c52024c0490c1e0f62024c9691dae30c4004845d0bde45141c380fb1dba003463480490292046201bcfd3186100360048ed7019e00dc004800d011e030c0448b8c811f022401b896907522fac4b483a90012047c00b80890732031c2ff4089801a30c44b483a31dae1eec07d82c703f2025c1fe82150465003619e800d01123c4401b800912d213841ed8471007613a45ff8591094e1c147a38e9b1c9211ec1f88e44811300dc0448b8c801f0d3c0074089801200ea01bcd0b1dae0034004833d08ba3a9c2f7840307b2185461880ed012e07b40eb810f04f205dc156803715da1fbc0e9907312c617a414685832142341a01bc86510ea220417f86e70609003676b800912d23a6c002834f09fe11742358121230a23aa004c009001a07b404b400d9dae002405d80ad006e17dc22e800d011e02944668665072211b415a8088814b183c6298f8f00dd023e00480bb08ba40e42fb80371dae023c0e6800d0cca2a2a044c0a50111023e09c806e801b02ec22e8037019a002476b845d20720034047802700de08a4543408f8b9217dc0479189211231ca047c0a7191e01ba006c45d079a11a422e8009207202ec1d84009801225a40068c3109a603da006c00901761d246384009818225a41d1845d0b8630c407d802b042e03044b4845d0b860e8c0048325030a0d42004c009018200dc66c809703aa0b1c118400981fa03042fb845d0c2211a474d8005011e0d2c0578667078a438c2438317238a003400440fd818203f42e481fc81fb030422e8633024600dc08e834081c73e342af40c78e9a1c542b140c1986202ec01b85f708ba03043088cd9018e3c14071850b0e1a25a2071c0c10176117401b8611019b319c5fe40c7821635ba060c33d017600dc2fb896900a201d403790e6817704046ab803708ba02ec8248cd90a061f5205dcc970b92081422e84691d3637bc0028c2b00de3a7c03d40ad8bee02b43078604815b00dc2fb89690e1a3364618845d023a0cf407d8ea707b200ac30a81cf03ae0754192901704f102965ab8116806f25a46ab82ef05e200dc01583a3070e370c67c85f708ba123418a823704de369201bcce11aae17342fb833d006e169416d408996ae1aaa01bc03705de31c486e4037858e173419e80370ba217dc22e83710626438a01bc45d006e25a42778cc7070e1f8a01bc7e308ba11ac30a85cd006e0dac2fb833d08ba05dc13e91ad015a022426d8d7081131174637403785de31c430a833d011205dc01b408985de31c430a833d018205b401bc1bb019a029401b407599f2234403d40619c5238cc1ac8ddc806f482413e402f84560184316802f066e06d41b882a7062e031c1b180750eb6122401b40618c5a08a4017894d06f209fc2178367230a400a021c3551b2500be3a38337045600bc2c9804304520184140827919f207440ff4061811208a4064802f0456342c11483790c5e082c050833f00c2022406182290176010c0ff81d10116005c64540bb99f23f748ca4089841608ac685802f01420cfc1bc862f01da3a9c05d8963011229aa05dc02f0456342c050833f01763a9c45340bb81da082c75385e502c6443a030c0ed1d4e018448c890b011317940b140619d4e0324061862f031225c442a890502ce474a017c04301da08ac68582291d4e19140638eaf02ee081c22b80e308ce149422e845f187a00ac10c821503a202bc13b842f00ea00bc0c484a306ee018409d402f84ee03f46ac8c8b005e065c0cc80890766042436982e10a521c9a030c0c312f2248c411897c80ab342c4ef404d8a9a1544744403f9a1644ea018c0bb1a12013401f84bd002e00c424e8b7300c20e642ec805480c311bc85c80ed13923c6c54f4031802e230445b85dd0bfe321c3a683990d8611bc85c80ed00621b4c440404d807e12f405d804d1a120c1a026c03f097a005c02680c903ea41fc61b81dd01da01840b0cef705f901860f789c8809b00fc25e80bb16de127468488bc807f02ec01f8c3d007500fe0e080bb002e17642ff874d0e2a1d2c02680610a26015465482dd098617fc3a68715195200fc1cc874b0a2613e43948161093a27645b58817224206fa0b0c715195200fc1cc84f90e520584432877f117206fe7b482e3082617aa030cba7093a2362026c50d002e17642ff874d0e2a41bc8cf8103073201340308cdd190e14640df8bd8838302ec68481c11746127446a41ef893a21920e0c0c903e208044708a8a837f07741c740bb817606bc0df88bb093a2e8425e884a837f41fc83790730bb20e6402a905a83731b4c55141af897e12ec24a8b6a817717e403183c7020611bc0d7849f017506be2ec839900aa)) (q (ReplayFast.packedGroup 6 0xbdc17c901903ba03b45db806b0c3e0eca063c0c7019a293a063c2a9018d033605b874d0d8603347fb8ab4819b077403540c7802e3d2a060c889096902ee16980b6816302dc3a686c3016202ec06481dd102214046f68cee817f174c16e82fa817702dc3a686c30192077405882fd01da30da05cc2b3210a274a058cd0b016244ec05b87530c92000c8fb85a08163342c057c06912c502b648e8d0b153a1bac16889988003000406c40a780020aea052c0010cfd028600083fe8133000431a409580024082047c0011e41022600086ec81072e744ac8241155902060188e4c80ef01d47449079105e05344a34075845e000c7ff874b1d021d3438a8d0b00ea274c4e18cd3205e0e644b4805f099626f203ac077010218ac09781e500ea251468f891c80eb15c48fa833d01fe01d4037408183ba01de0018d0b00ee1c54361817b19523fdc54c407f926643844b2407d93d225b48908bd480e711bc23583a30fc20ce42e78c4a80b7005c89040599a16025201ec0ed0435002e1e98fa08003000440784bd1069000600080170016305439586b719a60e643a7860312d200c2005c001007a0d5c01d800b00fe020405b874d0dae0cbc3e6400b800200f41ab803b00161cac3a780b68017000401e8357007601cc000803d06ae00ec02c880b00fe0204005805b016e1d3436b832f0f91016e000803d06ae00ec28090cf0446000400b808301023d247958e268017000401e8357007602dc3a686d700150166041808109fa15b201ec001007a01642ec800080b3005c2ff8000807b00f402c874d1a16023c41584bd1011016602c815d0f9d0166685874d0dae3dcc89d80690e9a1b5c7b98962807b00f402c874d00fa000406188450002095c02d407d8e52020c040856a80b7016c3c6874d0dae020468b878e80b701f4685805a80fb1d34358808100fa09840ee86d71ee6000406180c90f91016e00080c30e9a1ac403e80810f6204d4064800080b300043a687290006016460a805b22420dca02dc74d007a016436b80890e9a1c5402c805b011f1ca460a86d7011d02560048032811f023c4e9405b80b60004001807f010601f477787d916c607cc0ee8c570a2a202c27a80951b9a05c46c240958bea03841ca802a8113143403f807d01021e3c7b9878b1dde1f645b181811aea05c46e440599a161d3402c808913a61d3436b808f9ee61f32044c7290002020463f8c1f23ee202a02cc6d71a163dd43d8403d800200f402c80778e9a02da039c0010106020460980b680b31b5c039403d807a0bd43dc800102ae1b6402c40739a1601663d18f730f81002e03f80810f9e0cbc3f2400180e60004005404185660fca01ecd0b0f45002e4028058800301dc04a800b013201fc041808109c2000419e805b23d23f1c044826d0cde372c0b8816d1b36376401e8e2507b604fc02081a71a7e1a541fb86751b5a388a044c0890cde35da044c07d010619bc352833d00b63f1c13582671afa095427080891b1a06a46b6816b1dc9022607582a318c217c43fc405b8a963fb481b8f8d04a63dbc002400181060204000854b1fde40d2000c0771a16000201ec62702da193438b40018112016c88c84430002187c0b58177011d0006222862709c213cc41880a102e200041fb8cb880030f6c0008ebf08660fe2000c0010132020c03e8d911ada00f469440a1888a20c430c8187108e00640b4408980b6189c21e80891a7a13ca047c80b00fe01f40408d610d4a3b142ca8d5f1ad614b46b44089887a110c7e3862700fe01f404084ed1e6e05bc0d98d671ac21a9415184351ac618746b5405b80b61e8c3d3878b0f421eb403f808f0f6202243d9866b101632fc3898f95203644b43cf408980fa02042ad825f05660222047c62700fa020403486770f66202c12f82b30aaa022662185a680b7100c04480a11f8e016c3e187c1014a1acc35186b70e7e023c3e790910d5e19ac3e48cbf1015023e31382b30b4e155404740a580fa02047b687c904be01a43e740899a120222047c677101502260448c3112d205f40b98e9b0d490226044805b011e1f1424d87c2814301fc04187950f1e3dcc36e86a109721e62047c05b22321f0c3e2807f00fa202c66d83b51b1e05d46e9405b80b6022e076861e811301f404087770ed61dcc7b986db081a3db412f878300d21e1a03bcea700e720e425e881480b730bc7b94059905212f440340458ab200fa01bc03701860b4441e8962806f2bb402280031a1615642a78aa300b6016461881af12c6074c0f2822f006d0166022800315460d0c68585d901da040c039896322b61fbc0f284110512343c19187d301720164143807f032612c421382b10cfd01ce25f903d212e21ea02dc79d12c50116685912112c5010e8e884e31d6500de28b8a6921e22c52017c03705aa010c611812f07fa032c825802f046244a402283f50412311c80a402f808604bc0174043806e0b5411b8fd1043a010c61d883b19d6196469a403785aa00dc11b82131e1a016c18b82170472308c03987910a1e306a039c037042604bc037807305aa08dc786805b062e166c8e284390911016e16a8d210142207c13f403785aa04bc047835705aa3a9c6118037014a022c044812f0452029c03b83f5087e110c02d91851a1a3482053c2d51852028413f843f2309029609780b1025e) (ReplayFast.packedGroup 6 0x1dec02c407381aa013400b82570a1a342c19b807300d206d44f4896d17be02ac079cfff0e9a1b5c78d91e30661035602680171a1603540cd80c881ab013400b8d0b066e18bc0da874513a603545604073809a005c0d2404d971a013468488c4809b01345308ac5068e04140078bab067a342c4f582e1171a005436786cb05fe1ba40ce81b523062c3a026c04d020a0cf45c681031ee10136082804d00022b14039868702320ecc5c1810917ae0e7c68589eb05c203cc0ee810e8233003c5d5810917ae15442de8be081e704140268b8302122f5c000839f1f462f8c2ad8da717c101ce0008d0b13d62e0c0848bd70e261b0439a8cbf1fee0ecc0ee8fa317c6156c8658be0809b04140078bab0bc6024468589eb158a0b845c6810917ae07fc2d28be109f2013436086d31fee03b458e81dd08de115c2e285cb0b9e0e643208f43042e01cc1e580f2809b04245eb810501222e340ff8be109f2003c5d585e31a1627ac56282e10d1246dc22b8b1d0da61b1c345851308862f8c8df804d04760f22082cd0b13d62b141708b83097e2e340848bd712de079468488c505ee1b0474086cd1f2a045c0828a60822f17941a38ee1002a3f8c310817f061d041608c8b8d0002342468589eb02122f5c4b781e5158a045c1cc844312d211a45f185cb0066041208bcd0b13d6042408b8bd682332e0c0848bd7073e342c4f5811792de079456282e1021f1c6c5f0410997c204242b9810f06062f8a087c1091bde0ecc00788a91756000401090d50c9504264b7810917c62b145f08d0b13d60b84195833f06862c3c6168b8c821301a45c6410593d62c3c15983228117022c03bc3450d821b0c74086e700ee31da045c08b1d9d04063ab86ad0e9a1b5c8c1901110ee459207ec6f314bd03de313857303f63102075c4f91cd502ae5618069157902764b582d117a502363798ba880eb342c4d8405f8d821b0c74086e712921882026c54d0321000668580751d4e000200ac5e3068e3b32000c04d00022b8c89f8075002a189c000805f0b8a175c2f8846b146603b41a28ecf0d821b0c74086e70c4601de908835c80bf005473e8074802b0054026cea500e9005605580018002017c68580eb1315000603b805f002a000403a804d0de63a240fb87630ed2342c36b86ad11fe02740fd82c0809b01d437586f3068e0134744405f80ea1bcc0468077068e0b7c2f085271d1207dc3b187650d861b2c369830f01da017c30f807480bf0c2403a8c3100be3a9c1a783d509b2395203bc015123a01dc744857d0a4e2a3419e800100ea0c347e3408d811a01dc744408d802a01d407b890d23ba005407b891d0b3a0d0c046804d809a477a07bc57d0b3a149c00080f7067a0c3430d40f780ea18a43138617151a399c005c57d0bc2002a00ac0f700ee3a2400a8075011a30040f282dd05c228142f8872e81ef342c03b8e890afa00542f080751316266407b8eeb134d03de159917281d701d446e89b880ef1bcc03a40158bc201d43798e890afa01dc159801480ef01dc03a8eb91ccd027603a8d0b1d4e269a000c0011d7201d2000cd0b13720004046861900ea184400086eb21223a2403b80eb15ca18546aa892d05be027453e40eb8c32184400086eb0c2a35548a186190c220004375807521223a24159808d07e64094327911916bd000603b80eb15b203ac03a80f71d122cb400085830cd62caa000c0eb00ea03dc744800112760794769878480170d0c005915481d701d407586f31d1103ae07580f78c2a01d462f80f681cf15f407340f78002450c15981e506461d7450240eb897e00042ce80770c2a01d44968adf03ca446462f8ae3194601342be8464800300040758b2709762c92075c001097e1eba070c11301d5000600088dd00e9000630c80750c223114744807701c228a459687e915b20b7c2bd84f921b20d1476980eb0ec61da40f481e10d861ab4859800081d743648b08c3281c314341c084bd145a0b7c03a861507b2017c8e1807715ba1854056c34500e101de75380759662342c070801701d61bac0d8807713a602dc3a9864921963a2403a8d09238501de59880eb0dd606c405b87530c921d3436b86c301c2005c056833d0702470c03a80771d12432c57280d3153102b659880eb0dd617640d88017224202dc3a687150e96251c66984f907323da405640eb96620384075850d002e054c04640eb80d23a24685814d13a5038607086eb166203ac05b874d0d8603dc0649219151903de68589b881d703843758b31002e342c175815312c5038659881b11a16005c32789b901c23a2411380ab1a3e2a32070cb3101b3141405b40d3a42a06741a18104819f17941a382ff1f0d033655191e71759031e217821081830a7c0a840a5986210c2035c0c102b1016e0c6896280ab01540358bb712be07940698b0100b62efc15983231569016e0358bb700b6342c4ef895f03ca406c5278bbd09f2034c58090190d861b9c3608e8121e212b466184e50149016e0358bb712be0ecc685805b13bd01ae06380d31602257c68589df019e2374527806b0d821b0c74086e70199034e75380550766031c5db80c3016e1d340018401175e16ec417895e818f0ecc68580c713bd033e2008bae814b207463b834519863f0c213835b017a063c14580a4819b189c63b9211198501ae2008baf05be))) (q (q (ReplayFast.packedGroup 6 0x3f7400586010e961c0c0248a6311be3b1c0078bac80fb112c039c017061501c668580c3088d012625d800a8083390c1318e50806b171c589400b80e200d40058aec806b00d420180710016021c5848041113a01cc50d804900022bec66d812b21f501de2be845480e33a9c01a4049806a1a0401a8071009200d40388ea70016286c03b8b07203e2c3449984d51612342c87289ac80ef0ccc01a4071806a3ae401a8ea700e6002c57d8b051436010444e91eb1501002e685800b006a3ae44b14055874e0ebc3f1400b8016010608a8034801701c4005805500fa01040d1803505be17941a2828d00fe3b6409980ed03ba082c6188ba3066602d2038c07322260102005c07d0082068c00581e500fe01cc8524055801601f402a8041034607947cc807100fe2b0c01a901b141101c603e80410346002c02a81e500fe00d42ce86810135015603e80410346002c12a803500e20b7c1a2828d198604cc07686e518623a0402a8f8b011901c603e80730082068c005803500e203f452d857d0666028c026c555000101060058035009a01cc020807114ae03f41998627000219dc52d80770afa155439a80a31d0206748d48fb08083002c01a809d0082189c0454041806a2f243798041179902760058035010e1bcc5e682b3204a2f2a043d119006901de01a80fd14b6155445a404d810e00d4313800b03ca01dc026901b006a19ac7748a5b0b8a13dc235846901da0e6465782fc809b002c01a862700ee013488c809b8a1a002c52f82bf01ce296a043c00b03ca021c5e682b306462a8a043c00b00fa079417a80351546016c17086c11d021b347ca901b022e295a038c07314b1002e038800f001501fe16f83450d89002e01a8681001601fc5d0807d06ae295c44f82df194a1b3c365812b0d861ba4767835d01da067423783fd027901fe03e80732132068c2638cbb214901c60058357006a259403f8071013632ec340891080e3002c1ab807f186203b469289208017002c0268911068a0b7c01a862700fa0f64038895a8017021c02680350c4e01f404e83d9001629640538ba2801700d4221862707b202ac73e85d72232002a055c0350c4e01f452f80a71751002e01a8627067a002c0ce84f3098234440558a5b019e2f62005c33d0156002c8388fa0815700d4313807d14122abc053c2df0159027604e8035067a0d5c05386f71889029e00080a7068a297c51e863114b9029e00080a70156297c52e8a4b0ab6178c31d40ab806a189c03e82df015601c45d440ab85be01f401a81550c4e01c488c847e814f100c01a409d806a01f45e98a59013a15c45ea80e108062e8a04ec035067a0d5c37b8fc6810f00d40438627013a07142e48e64813b021c03e807312220b7c4888345006a189c19980710cee070c4ad4087806a1bcc199844a80fb236403e8851006a01cc43e86f30b7e236a03ec2551172214419e803500fa18942b881311dd101f600788c7006a12fc469807d01ee235203ec8d911b615ec25f88d3006a13e488c88d70b22153407a83751cdd01ce3408034809b237401ac035009a01cc01d407780ee4062039c04d010e01cc16880a680e701cc059808700fa0274120804d000600d45838d0b1f72279204ec0730b3a02aa043c0730b3a027404380ab81562a8a043c09d010e0cf402680b70e9a1b5c3618003006a029c7fb81dd0192034c58340a7813a342c03980af13c90276685807d009a02dc3a6871500e6027405389cb19a200042218962814f01f402680b70e9a1c540018cd3073213e43a585d91ed1027603e804d016e1d3438a80731542334400084431545021e4908035126601340019215016e1d5c3569011017a1e5c3a58e811d66063c039859d005a0a2c03e8585011d01f6043807d009a02741b94087816601ca03ec07d17a60134039822f016e1d3438a808716fe2f6465f84430001021e06c800f009a02dc3a6871501d60134039822f0bb22de45518bc9104a029c65f867312c6021c00040eb816e1d2c74084bf154247245b540d9806a2c2a03ec257009901ce026807304ae013401a807d007602dc3a98649002e036468590cb13d103661b9807d80e60cf412a804d006a00ec05b874d0e521b5c36187150e96005c2ec807d161a20dc5ef8bd51b4213e466981e907322e0477680d3073a104c0f5864280fb01f4560804d002e00d406c803a80fb013401a8073067a00ec05b87530c921d3436b86c3002e034c8658b0a80e7013401a803b00fa040c03980eb126625ac2bd802d124103ae026803520f22c1c0758bd280e7041403e804d006a00ec05b874d0d86040c7fb8ac1002e42140268035007602dc3a686c302063fdc17a807d12420acc039410585520132081c07d009a00d468589ad13a6240c075c2b304e901f603e8d0b13d101f6026801705ea01f41548035009a00ec05b874d0d8603aa079cfff0eae1ab43a58e810e9a1b5c9058fb9242a3acc808802d032a0a4405e84271ab503ae7fb8ac280e700d44d68ff7150100d603980eb064e03cc163807301d62af468589e5009a0cdc0da8deb002e0cfc01a8ffe81e701cc0758abd1a162794026833712ce040c5e381b501e5040e03980eb16f503ce00b80f317a503ae19b80eb105e18f408340eb9a16258c551804d018601cc02680b70e9a1c543a580030bb241cc075856281ab) (ReplayFast.packedGroup 6 0x1560018a00809f000c5c6404980062f12022c00312b1010e00189d6807f000c5bb403d80062be201dc003173d00de00189b68067000c4d2403180062652017c0030ac100b600189848053000c4bb402180062ab200bc00314f50056001890a802715440004007a26a000e00b85f90006031400340038016001c01480c9040207c43db81dd04ae005c03980b70e9a1b0c00180011a1612f4010802d0bea004c06d80150f262aa2009c0131a1644ec4d480b9120100b601685d4804303240ee8257002e01cc05b874d0d86004c6858055017e25a489d89d3004226a2016c073000633c2014c0c904ae342c48781d8804301cc05b87530c921a340018001016200a4010875e805302dc3a686c31a16005200bc017000f002c009803b016e1d2c740874d0dae001c68584bd15e22a9404589ce802f325c00b8080802700a40168c3d066e02dc3a686c31a1600f4009402d847a01cc685802d01920ea400b81f10402325c2ec80310bfa1d3466286c300fd00b600383268053001c016807304ae00342ec802f105e0884300874b1d021b343d58033005200dc8ff8aee806f001c4574033800e20640668a62805f00b4039800d00f20b12016c02f03ba00b412b81ad00863fb4240402f805a06dc05b874d0d86342c02d402d84ae002401880091a1633b401940298ffe001e04380070a1a00b42ac802f018602dc3a687150d8620f404e8029007e010c0ee85191eb205ec1cc85f5017e00da021c2c7013a01640d6877b01c6314a01fc029000e02443db4029805e030c003850d007e171401480250036027402c8301035a3c94240403f805e001c04e80c30a1a016439882f2805f06c401685591a16001c19e800f0062013c017403783961752016c02d000e003c01b822f1846005c5758af31ffe1d2c7408af50016132c4134037800e003c016850d15ee030c04e882f006e0cfc16380d4805b005c7ff874b1d021d3438a8007001e00b401f84f919a60e642ae8aa30bb23da44b1403f96e62e248e48aa8805b0d5c01d80171ffe1d5c356874b1d02001c0078255007e20345b98aa91d66460c808802d09a2133c05e8070807f005c7ff874b1d021d3436b86c30e2a001c66983990aba00fc7a18443044e002c2e5800108da1e4c0768aa70da6274201fcaab011644ea01bcb7510822e2a017c0b70e9a1b5c36180031552274c0698af4802b2a9c7fb89d0800f001c00a8037007e342c017860710b100fe6858037002a030c05b874d000616ec4e94037802a030c00180b70e9a1c5465481dd0fb2001c017803f006e181c8538852807f001c3f58014800f005401f80c3016e1d3438a874b0006342c003913b0bb2010c27c8cd307323da44944043807e260c003c03f0086001c493404380860052003c045002a030c05b874d0d863fdc0f4803f0da61b5c38a874b00060c242ec80570092001c03e4049816e1d34394857b221244ac257800a800f087c0038247182e1ed406b80a0808b005468589d30087030c05b87530c92000c865403f802a030c05b874d000616ec021803f1a1615ec4e9403f802a030c00180b70e9a16ec01f4043802a030c00180b70e9a16ec01f8015018602dc3a98649029500560218037008a01240019121002901260248043008a017483c81e505d20bdc3608f951d0223a4045d20b1d6612c40054049809201760228043002a00da024c043008a41e42d940438086021c4974043808a010c024801480af13ec1b791b6809301140d88003016e1d2c74087530c921d3436b86c30086012449490cb124d012690a80d31d66067430b91a8808706c405b874b1d021d343618003008a342c02485d915460d0c0218c4d12c61e6c051805a809325d40218928808b08bc0228049001501160d8800300ae00dc2dd8044809306c405584bd0092247c02e802c80af1d3405b81b0809301140d880032242246c1178d1f126d011668580a7045e2194024804508861764000839f00ad01162ce89010f52266c4e883431fea153c3398cdd242a3c4c74381e703be067c0d08443084e160c2c48001020202541cd82e70131005668580152276012402280871335012604389a8808b176405b874b1d020d0c62689d2802b029c685913b10ca176400a88f9130e22fc4c440158bb244ec00a88fb0922265a00ac0451ffe1d2c366913b05ca029400a88fd0092022a038c28b011d012600584bd0a1a012476e896909aa0e6466e8070815712ec83d40a7a0de3efc8cf40a586121182051c1e101e5027604e8611066e0b1c166409d8c1e0cdc037822d06e247bc475842f0e39026e386904e81270794093408d810e2baa045c25520f226ac19d810d043501fe076801280fb25fc05d898280e7012412b803b028e00046858017007601cc03e89d310ca12946858ccb1f260ab42dc896280fb012400b815300fa00ec00b81dd02c203b43f78337036a22c431791ab01260ca4247407380e6342c03e801703ba44ec2ec85ff0e9a1b0c7fb807f1425021e25e800a80ff01cc685913b002e054c024407d81920122039c03b009215bc61d842f05aa18b4034917b0e76120a038c95322422742024c03b009201c4061800100e61294052887f01da005c781407380e201240618ee700e6071c076800b0e961c0c61884bd16de3b1c45e407381862a12024c14700e6030c2ec807d0c0e)) (q (ReplayFast.packedGroup 6 0x763058002803718240014019800e2c5200bc0070106258c58a8b11143a2c4c04087670bca15f416f84f708e642aa007c6810005003675280028017004466d40079d4e000e685800d003a0174008802505c2000c00380268007013c0518002800f178c1a18007001e000c62687630dae0cb400584cb09660062007c00d003a002c25e8045097a008425e80030022013c01f806900760acc00d4003801a007400580250686003c00b82e10006004400384f9097a00fc2f184590e15009e043803e801f0044007800a804b021c010401d810e00f200dc0a71a09005e685805c802b1a743644011828a013c004c00912d23b5c037400d987a013a004cc97049e05140068d0b0006016427b800908ba25a4235839901da006c61e80110126016c00b4011800e00c400a803300da004200bc0930052005a00dc969028a00241a7888f000a38ea004c0090216002400d83af1871002622e846b01f6002400d801d1dae25a41d384c50c2605a44238cdf00f6103c264401d992e006e6858681186203ec00e8969021600241cc80970036000c0768217039201640128087008500960039047002a00cc01b805500da012a00ec009003630c40858ed70bee11744b487e720a210dc3fa848d01360c546b7401b986203ec0278337001225a40da8fbf02d2060a00cc6fb00f1005e0108073056d003e26584bd007d00160028ea5003d001600f8019000a006c00e83ab008e01446ab8c05002e057c11285c502b6031c2a040058032003c1d4801f0a020e9c00285f50fc6147469183a101521752002c00f003e0ea41d3800501a2032c0128781002d00960f88898802f01bc02740058032003c1d48005003e37bc7df8501074e013c227842b085e15147f9821900561e0404883fd002e037c038888f0405005e0278fbf01be222a002ce9b1fe20012007c0170006003c04083f10746013c22283f7003e1fec10c854510b606d419b862f1af603041b140178006003c0128080801f003c00c801f07e2342c1cb913b08d603b4012802d0a4e00bc3928f510006093c2998ed5009206f407c900f00e2178c00b86c105be044c366831105263292012c01f07e20e5c1fb8533043207b411a400f803e21347ad8c0f1ffa009400c8017009e003c1c08049025a01c41fe8098804b007c00c8f5b109a303c7fe8d0b2276000c02b801705be0e6403e4019804a007c01380191a46087c01a8d5718090066013801f1aae301400c85450b5a027a00cc027008e007c01c8d57180a014c00c821d00ee17142e785410b5a08e201cc0ff021600e2013c1e3004a342c00f805f043a087c10c87b700ea17042f9853b00d6009c1c4800700fe3efc31c824d00ee0b54303812b00e20ff42c6806306aa1dd402d856480ef223c1a780771daa01c41fe81291ab901de0278441036501d600f805f043e078c0128d0b00ee0ec403a8b6880ef007c02f821f004a342c602806b00ea0e342a04075885e3a6c41f81371b46059404e8fbf220901ae0f183b080bf009400f805f0b8a173c22e910a80bf078c7ad8035804a007c2a2842f0b1e16ac2d48fdf0c36007c7b38941112a3b548d1900101f605e403883fd025234d2012c01f07ee0eac1f881ff043215142d68236803f007c050804e803f1bcc050801f0895004e58f80131635008e89b888b08a5007e0508023003e3a641fb8ea706120e941a98145022a135c09590dd004a0d1458a808d114a125c2638d30804b03c46ae88ce8047007c34086f301420d8200fc0a1003e008c2a686810221008e00f80a100460ea4340905c80471674050844a803f1674050844b01423a641fb83ab07520e8c00f854d0b3a3a9c18483a506a6008c2bf859f0b0200d41848345004a31dc3b287690d961ab402f806b06be01d43ae8089186501d60a1808501ca258a035ce310236397a02fcd5102363502012c4c11f5a11fc07480f0804715342ce8ea706120e941a98ad3004a02ac1a28e611aa6017c04280e50045017e0a1870e804b17942a682df004a0d14769908100be22147308e5b1aa607840f482af1d9e05041b640259d4e00d200fc59d1d4e0c241d2835315a601d400f8b170afa3a9c3fd8025022a437445081251b71007e00f859d074a2b4c1848ea706a60b7c2be8345110a082c03540758b3a2b4c18480751a1627cc1a280a500ee0ab46d440a5868a01aa050c0a108860ea405240ab9a1626ca052ceb90149029e265800a814b021c5c740a19d72028204cc08f0226370404c8d2e81430164050804d014701a4043803a814301640098002812303bc095406f87fa01bc0508eb900e202446a480991c7e10ac1c38c050e5a3ac46188d5708ba028c69a848501ba118c6348f051b4902461fe806f01423ae40388091012a35142158387180a1cb47588c311aae11740518d35090a118c74d90630016351c8c9818a814711746ab8c3109da13c4875906308c5028675c807107fa35347268879028213b46cf8e511d3605ac723800b096e3742017c3db005d00061f7800081330f94000409587c20002048c3ed0001023e24d800081170ed4000408389260002040c55b000101de2f0807680ff3d0c027407d8e36001a014c4bf0051010e02181e5008901e66f780588007000c44d40738006020a038c00311890176001906680b7000c125405980060eca02bc0032239) (ReplayFast.packedGroup 4 0xe85c5001a0004726801f08d10006000801d0b8a003c01b8011006a0034001846b08d2007c26b87df07ee37847288c811ec6019a001c01d0b8a003c01b8011004611ac234811d09ae3d6c3ef80050081000601c80030022001c006802f006e135c000803101061de2000c039006e001c017800d19b600040118d0b009a022c2be80e90012032c229842f002e39a2004c007005e000401a8023001a3d8c69a8027005a022c27b857d057a1682003c0390536001c01c80090895001e0068cdb006a001c0309167012a279a003c03500720344225844f00661932000c039006e001c000800d0022002c074801314ea294c00a8a688027135c1a28012802b020c0458e3e802700d401c8e371bb603c471c84e71765000601a8023001a00e46858025004200a400980190066002400d8cdb005e17140458e3f011e00ac234846b1ec60e6407680651d9e005400040198072003401280190022002c01784d7011617ea00bc017005d00d601b803b001e0b6400e85c5029e11aa011c0350c2a076a001c0030895001e00380228027001c009403b800e4372001c8dd000500e63798002806f3ae400140358c1a000a019c627000500c60038b12805f001c046402d800e2282015c007114900a600389b4804f001c4514025800e2c7a010c0071449))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30279 : (runProg 6 (evenMask 217) (s30279,get4 s30279 0) p30279).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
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
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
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
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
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
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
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
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h63 h64 h69 h78 h79 h84 h92 h93 h102 h104 h106 h108 h109 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s30279 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4506,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z906 84),(R Z5413 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1879,Z5866,Z1879,Z1879⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7590 u28 28) u92 92),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4808,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1128,(R (R Z5513 u93 93) u109 109),Z1128,Z1128⟩,⟨Z2212,Z6264,Z2212,Z2212⟩,Z3428⟩,⟨⟨(R u78 Z478 78),(R Z5197 u102 102),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R Z1337 u92 92) u122 122),Z5620,(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨(R u121 Z2535 121),Z6600,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3663⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z5305,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u1 Z1668 1),(R (R Z5729 u102 102) u109 109),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u63 Z2834 63),(R Z6990 u116 116),(R u63 Z2834 63),(R u63 Z2834 63)⟩,Z4026⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4603,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z958,Z5438,Z958,Z958⟩,⟨(R u7 Z1993 7),(R Z6024 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7656 u108 108),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4832,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5534 u93 93) u102 102) u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2260,Z6348,Z2260,Z2260⟩,Z3501⟩,⟨⟨Z529,(R (R Z5227 u93 93) u109 109),Z529,Z529⟩,⟨(R Z1390 u92 92),(R Z5647 u117 117),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6712 u116 116),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3787⟩,⟨⟨Z775,(R Z5335 u93 93),Z775,Z775⟩,⟨(R Z1736 u42 42),(R Z5789 u109 109),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z7155,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩,(R Z4259 u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4662,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1032,(R Z5458 u102 102),Z1032,Z1032⟩,⟨(R u104 Z2064 104),Z6100,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3326,(R (R Z7751 u28 28) u92 92),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4855 u102 102) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1213 84),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2401,Z6440,Z2401,Z2401⟩,Z3563⟩,⟨⟨Z561,Z5251,Z561,Z561⟩,⟨Z1554,(R Z5680 u109 109),Z1554,Z1554⟩,⟨(R Z2660 u116 116),Z6830,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3833⟩,⟨⟨(R u1 Z817 1),Z5357,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1793,Z5809,Z1793,Z1793⟩,⟨(R u121 Z2954 121),(R Z7274 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4786,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5486 u109 109),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6188,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3375,(R Z7793 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z421 65),(R Z4885 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),Z5592,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2454,Z6512,Z2454,Z2454⟩,Z3611⟩,⟨⟨(R Z620 u14 14),Z5282,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5699,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2691 u20 20),Z6920,(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z3881⟩,⟨⟨Z873,Z5387,Z873,Z873⟩,⟨Z1826,(R (R Z5833 u109 109) u117 117),Z1826,Z1826⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R (R Z7451 u28 28) u92 92) u116 116),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,Z4457⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4531 u102 102),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z915,(R (R Z5423 u93 93) u109 109),Z915,Z915⟩,⟨Z1897,Z5964,Z1897,Z1897⟩,⟨(R (R (R Z3120 u92 92) u108 108) u122 122),(R (R (R Z7595 u28 28) u92 92) u116 116),(R (R (R Z3120 u92 92) u108 108) u122 122),(R (R (R Z3120 u92 92) u108 108) u122 122)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4813 u93 93),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u7 Z1137 7),(R (R Z5517 u93 93) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2237 u108 108),Z6284,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3443⟩,⟨⟨(R u106 Z482 106),Z5205,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1341,(R Z5627 u109 109),Z1341,Z1341⟩,⟨(R u121 Z2548 121),(R Z6640 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3739⟩,⟨⟨(R u7 Z707 7),Z5314,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1692 65),(R (R Z5734 u102 102) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2843 63),(R (R (R Z6999 u28 28) u92 92) u116 116),(R u63 Z2843 63),(R u63 Z2843 63)⟩,Z4042⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4623 u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z999 84),(R Z5443 u102 102),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6040,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 Z3303 126),(R (R Z7690 u28 28) u92 92),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4840,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5538 u93 93) u102 102) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2264 u42 42),(R (R Z6364 u28 28) u92 92),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3519⟩,⟨⟨Z543,(R Z5232 u93 93),Z543,Z543⟩,⟨Z1461,(R Z5657 u102 102),Z1461,Z1461⟩,⟨Z2614,Z6725,Z2614,Z2614⟩,Z3803⟩,⟨⟨(R Z782 u14 14),(R Z5341 u102 102),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u106 Z1752 106),(R Z5793 u109 109),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u104 Z2907 104),Z7204,(R u104 Z2907 104),(R u104 Z2907 104)⟩,(R Z4269 u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4768,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1047,(R Z5462 u102 102),Z1047,Z1047⟩,⟨(R u104 Z2076 104),Z6124,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3335,(R (R Z7758 u28 28) u92 92),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z366 71),Z4869,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1220 84),(R Z5567 u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u63 Z2411 63),(R (R Z6456 u28 28) u92 92),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3569⟩,⟨⟨Z573,Z5256,Z573,Z573⟩,⟨Z1574,(R Z5684 u109 109),Z1574,Z1574⟩,⟨(R Z2664 u116 116),(R (R (R Z6844 u28 28) u92 92) u108 108),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3854⟩,⟨⟨(R u65 Z840 65),(R Z5364 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1799,(R Z5818 u109 109),Z1799,Z1799⟩,⟨(R u121 Z2958 121),(R (R Z7333 u28 28) u92 92),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4399 u93 93)⟩⟩,⟨⟨⟨Z163,(R Z4791 u109 109),Z163,Z163⟩,⟨Z1108,Z5491,Z1108,Z1108⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z6208,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3385,(R Z7829 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z428 65),(R Z4890 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1265 121),Z5596,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u46 Z2467 46),(R (R Z6544 u28 28) u92 92),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3616⟩,⟨⟨(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),(R Z5287 u109 109),(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109)⟩,⟨Z1641,Z5705,Z1641,Z1641⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6930 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3886⟩,⟨⟨Z884,(R Z5394 u109 109),Z884,Z884⟩,⟨Z1833,Z5840,Z1833,Z1833⟩,⟨(R u57 Z3033 57),(R Z7508 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4469 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4543 u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z942 u20 20),(R (R Z5427 u93 93) u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),Z5984,(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,⟨(R u126 Z3197 126),Z7604,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4819 u93 93),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u7 Z1145 7),(R (R Z5524 u93 93) u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2241,Z6304,Z2241,Z2241⟩,Z3469⟩,⟨⟨Z493,(R Z5214 u109 109),Z493,Z493⟩,⟨(R Z1365 u28 28),Z5632,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2576,(R Z6660 u108 108),Z2576,Z2576⟩,Z3763⟩,⟨⟨(R u7 Z716 7),Z5321,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),(R Z5740 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7023 u108 108),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R Z4210 u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4633 u109 109) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z5448,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨(R u71 Z2016 71),Z6056,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3315 u127 127),(R Z7701 u108 108),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z334,Z4844,Z334,Z334⟩,⟨Z1196,(R Z5552 u93 93),Z1196,Z1196⟩,⟨(R u46 Z2299 46),Z6400,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3528⟩,⟨⟨Z547,Z5238,Z547,Z547⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5661 u102 102),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2629,Z6761,Z2629,Z2629⟩,Z3823⟩,⟨⟨(R u78 Z798 78),Z5346,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R Z1761 u102 102),(R Z5798 u117 117),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u104 Z2924 104),(R (R Z7250 u28 28) u92 92),(R u104 Z2924 104),(R u104 Z2924 104)⟩,Z4291⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4776 u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5477 u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6144,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z3351,(R (R (R Z7766 u28 28) u92 92) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4874,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1224,(R Z5574 u93 93),Z1224,Z1224⟩,⟨(R u63 Z2420 63),Z6472,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3575⟩,⟨⟨(R Z593 u92 92),(R Z5262 u102 102),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5689 u117 117),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨Z2669,Z6853,Z2669,Z2669⟩,Z3861⟩,⟨⟨(R u65 Z849 65),(R Z5368 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1813,(R Z5823 u109 109),Z1813,Z1813⟩,⟨(R u121 Z2962 121),(R (R (R Z7360 u28 28) u92 92) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4422⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4796,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1118,Z5496,Z1118,Z1118⟩,⟨Z2189,Z6232,Z2189,Z2189⟩,Z3412⟩,⟨⟨Z454,Z4895,Z454,Z454⟩,⟨(R u121 Z1277 121),(R Z5602 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u104 Z2500 104),(R (R (R Z6564 u28 28) u92 92) u116 116),(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3635⟩,⟨⟨(R u78 Z683 78),Z5292,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1654 u92 92),(R Z5720 u102 102),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u126 Z2813 126),(R Z6957 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3990⟩,⟨⟨(R u84 Z894 84),Z5400,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u104 Z1845 104),(R Z5847 u117 117),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u121 Z3048 121),(R (R (R Z7527 u28 28) u92 92) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4479⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4590 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z947 84),(R Z5432 u102 102),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u46 Z1942 46),Z6004,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u126 Z3208 126),(R Z7641 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z308 7),Z4826,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1158 71),(R (R Z5528 u93 93) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2250,Z6324,Z2250,Z2250⟩,Z3491⟩,⟨⟨Z517,Z5220,Z517,Z517⟩,⟨Z1386,(R Z5639 u117 117),Z1386,Z1386⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6692 u108 108),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3780⟩,⟨⟨(R u7 Z723 7),(R Z5328 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,(R Z5745 u102 102),Z1712,Z1712⟩,⟨(R Z2876 u127 127),(R (R Z7097 u28 28) u92 92),(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4223 u109 109)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4643 u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),Z5452,(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨(R u71 Z2022 71),Z6076,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3321,(R (R Z7738 u28 28) u92 92),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4851 u102 102) u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1205 u20 20),(R Z5557 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2321 u61 61),Z6416,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3545⟩,⟨⟨Z553,(R Z5243 u117 117),Z553,Z553⟩,⟨(R u126 Z1544 126),Z5675,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2655,Z6795,Z2655,Z2655⟩,Z3828⟩,⟨⟨Z804,(R Z5352 u102 102),Z804,Z804⟩,⟨Z1788,(R Z5803 u117 117),Z1788,Z1788⟩,⟨(R u57 Z2945 57),(R (R Z7256 u28 28) u92 92),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4319⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4780 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,(R Z5482 u109 109),Z1079,Z1079⟩,⟨(R u57 Z2095 57),Z6172,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3357,(R Z7780 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4879 u109 109) u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1228,(R Z5587 u102 102),Z1228,Z1228⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6492,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3593⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R Z5266 u102 102),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨Z1614,(R Z5694 u117 117),Z1614,Z1614⟩,⟨Z2677,Z6903,Z2677,Z2677⟩,Z3866⟩,⟨⟨(R u65 Z856 65),(R Z5382 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1817,(R (R Z5828 u109 109) u117 117),Z1817,Z1817⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7428,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,Z4442⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4801,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1124,(R Z5503 u117 117),Z1124,Z1124⟩,⟨Z2198,Z6248,Z2198,Z2198⟩,Z3422⟩,⟨⟨(R u78 Z472 78),Z5193,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5606 u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2512 57),Z6580,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3647⟩,⟨⟨(R u78 Z690 78),Z5298,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1658 u92 92),(R (R Z5725 u102 102) u109 109),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨Z2826,(R Z6978 u108 108),Z2826,Z2826⟩,Z4002⟩,⟨⟨(R u84 Z902 84),(R Z5408 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5857 u117 117),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z3071,(R (R Z7578 u28 28) u92 92),Z3071,Z3071⟩,Z4493⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4518 u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z907,Z5415,Z907,Z907⟩,⟨Z1885,(R Z5869 u117 117),Z1885,Z1885⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z7591 u28 28) u92 92),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4809 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,(R Z5514 u93 93),Z1129,Z1129⟩,⟨Z2214,Z6268,Z2214,Z2214⟩,Z3430⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z5200 u109 109),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R (R Z1338 u92 92) u122 122),Z5622,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R u121 Z2541 121),(R Z6616 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3716⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z5307 u117 117),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u1 Z1672 1),(R (R Z5730 u102 102) u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 Z2836 63),(R (R Z6992 u28 28) u92 92),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4027⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4614,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z961,(R Z5439 u117 117),Z961,Z961⟩,⟨(R u7 Z1995 7),Z6028,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7661,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4833,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),(R (R Z5535 u93 93) u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2261,Z6352,Z2261,Z2261⟩,Z3503⟩,⟨⟨Z535,(R Z5229 u93 93),Z535,Z535⟩,⟨(R Z1391 u92 92),(R Z5654 u102 102),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2611 u122 122),Z6717,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3789⟩,⟨⟨Z777,(R Z5337 u93 93),Z777,Z777⟩,⟨(R u106 Z1740 106),(R Z5790 u109 109),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7167 u108 108),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,Z4263⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4666,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1041,(R Z5459 u102 102),Z1041,Z1041⟩,⟨(R u104 Z2073 104),Z6104,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z3327,(R (R (R Z7752 u28 28) u92 92) u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z363 71),(R Z4856 u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1215 84),(R (R Z5563 u93 93) u109 109),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2402,(R Z6444 u116 116),Z2402,Z2402⟩,Z3564⟩,⟨⟨Z564,Z5252,Z564,Z564⟩,⟨(R u63 Z1557 63),(R Z5681 u109 109),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2661 u116 116),(R (R Z6839 u28 28) u92 92),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3835⟩,⟨⟨(R u1 Z823 1),Z5358,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1794,(R Z5811 u117 117),Z1794,Z1794⟩,⟨(R u121 Z2955 121),(R Z7287 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4375 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4787,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1103,Z5488,Z1103,Z1103⟩,⟨(R u121 Z2123 121),Z6192,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3376,(R Z7796 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z422 65),Z4886,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1245 57),Z5593,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u46 Z2455 46),Z6524,(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3613⟩,⟨⟨(R Z621 u14 14),Z5283,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1634,Z5700,Z1634,Z1634⟩,⟨Z2732,Z6923,Z2732,Z2732⟩,Z3882⟩,⟨⟨Z881,(R Z5390 u109 109),Z881,Z881⟩,⟨Z1827,(R Z5835 u109 109),Z1827,Z1827⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z7452 u28 28) u92 92),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,Z4458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4535 u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,(R Z5424 u93 93),Z917,Z917⟩,⟨(R (R (R Z1919 u69 69) u102 102) u109 109),Z5968,(R (R (R Z1919 u69 69) u102 102) u109 109),(R (R (R Z1919 u69 69) u102 102) u109 109)⟩,⟨(R (R (R (R Z3121 u92 92) u108 108) u116 116) u122 122),(R (R Z7596 u28 28) u92 92),(R (R (R (R Z3121 u92 92) u108 108) u116 116) u122 122),(R (R (R (R Z3121 u92 92) u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z270,(R Z4814 u93 93),Z270,Z270⟩,⟨(R u7 Z1139 7),(R Z5519 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2238 u108 108),(R Z6288 u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3445⟩,⟨⟨(R u106 (R u78 Z484 78) 106),Z5206,(R u106 (R u78 Z484 78) 106),(R u106 (R u78 Z484 78) 106)⟩,⟨Z1358,(R (R Z5628 u109 109) u117 117),Z1358,Z1358⟩,⟨(R Z2556 u117 117),Z6644,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3752⟩,⟨⟨(R u7 Z710 7),Z5315,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1694 65),(R Z5735 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2848,(R (R Z7000 u28 28) u92 92),Z2848,Z2848⟩,Z4191⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4627 u109 109),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z1002 84),Z5445,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6044,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u126 Z3304 126),(R (R (R Z7693 u28 28) u92 92) u108 108),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4841 u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),(R (R Z5539 u93 93) u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2267,Z6368,Z2267,Z2267⟩,Z3521⟩,⟨⟨(R Z544 u79 79),(R Z5233 u93 93),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5658 u102 102),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2619,(R (R Z6738 u28 28) u92 92),Z2619,Z2619⟩,Z3805⟩,⟨⟨Z783,Z5343,Z783,Z783⟩,⟨(R u106 Z1753 106),(R Z5794 u109 109),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u104 Z2912 104),(R (R Z7217 u28 28) u92 92),(R u104 Z2912 104),(R u104 Z2912 104)⟩,(R Z4270 u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4772,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1070 u69 69) u93 93),(R Z5473 u109 109),(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨(R u104 (R Z2077 u102 102) 104),Z6128,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨Z3337,(R (R (R Z7763 u28 28) u92 92) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4870,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u84 Z1221 84),(R (R Z5568 u93 93) u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u63 Z2413 63),Z6460,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3570⟩,⟨⟨Z574,(R Z5259 u102 102),Z574,Z574⟩,⟨Z1584,(R Z5685 u109 109),Z1584,Z1584⟩,⟨Z2665,(R (R Z6845 u28 28) u92 92),Z2665,Z2665⟩,Z3858⟩,⟨⟨(R u65 Z843 65),(R (R Z5365 u102 102) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1803,(R (R Z5819 u109 109) u117 117),Z1803,Z1803⟩,⟨(R u121 Z2959 121),Z7337,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4406 u93 93) u117 117)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4792,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1109,Z5492,Z1109,Z1109⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z6212,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3386,Z7831,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z431 65),Z4891,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),(R Z5599 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u104 Z2488 104),(R (R Z6548 u28 28) u92 92),(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3617⟩,⟨⟨(R u78 Z679 78),(R (R Z5288 u109 109) u117 117),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1646,(R (R Z5717 u102 102) u109 109),Z1646,Z1646⟩,⟨(R (R Z2743 u54 54) u61 61),Z6931,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3983⟩,⟨⟨(R Z887 u20 20),(R Z5395 u109 109),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1834,Z5841,Z1834,Z1834⟩,⟨(R u57 Z3034 57),(R Z7510 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4470 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4546 u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z943,(R Z5428 u93 93),Z943,Z943⟩,⟨(R u46 Z1929 46),Z5988,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u126 Z3199 126),(R Z7627 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R Z4821 u93 93),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R u7 Z1146 7),(R Z5525 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2247,Z6308,Z2247,Z2247⟩,Z3470⟩,⟨⟨Z503,Z5216,Z503,Z503⟩,⟨Z1379,Z5633,Z1379,Z1379⟩,⟨(R (R Z2581 u54 54) u58 58),Z6664,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3775⟩,⟨⟨(R u7 Z719 7),Z5324,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),(R Z5741 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z7043 u28 28) u92 92),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R Z4211 u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4634 u109 109) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5449,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u71 Z2018 71),Z6060,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3318,(R (R Z7734 u28 28) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z335 7),Z4846,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1197,(R Z5553 u93 93),Z1197,Z1197⟩,⟨(R u46 Z2304 46),Z6404,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3530⟩,⟨⟨Z548,(R Z5239 u109 109),Z548,Z548⟩,⟨(R u126 Z1539 126),(R Z5672 u109 109),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2632,(R (R Z6769 u28 28) u92 92),Z2632,Z2632⟩,Z3824⟩,⟨⟨(R u78 Z799 78),Z5347,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1765,Z5799,Z1765,Z1765⟩,⟨(R Z2926 u116 116),(R (R (R Z7253 u28 28) u92 92) u108 108),(R Z2926 u116 116),(R Z2926 u116 116)⟩,Z4303⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4777,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),Z5478,(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,⟨(R u104 Z2081 104),Z6148,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z3352,(R (R (R Z7768 u28 28) u92 92) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z387,(R Z4876 u109 109),Z387,Z387⟩,⟨(R u84 Z1225 84),(R (R Z5577 u93 93) u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2423,(R Z6480 u108 108),Z2423,Z2423⟩,Z3579⟩,⟨⟨(R Z594 u108 108),(R Z5263 u102 102),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5690,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2671,Z6855,Z2671,Z2671⟩,Z3862⟩,⟨⟨(R u65 Z851 65),(R (R Z5369 u102 102) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1814,(R (R Z5824 u109 109) u117 117),Z1814,Z1814⟩,⟨(R u121 Z2963 121),(R Z7379 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4426 u102 102)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4797,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1119,(R Z5499 u117 117),Z1119,Z1119⟩,⟨Z2190,Z6236,Z2190,Z2190⟩,Z3413⟩,⟨⟨(R Z461 u14 14),(R Z4898 u117 117),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1282 u93 93),(R Z5603 u102 102),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R Z2503 u108 108) u110 110),(R (R Z6568 u28 28) u92 92),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3642⟩,⟨⟨(R u78 Z684 78),Z5293,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z1655 u92 92),(R (R Z5721 u102 102) u117 117),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u126 Z2816 126),(R (R Z6961 u28 28) u92 92),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z3995 u93 93)⟩,⟨⟨Z895,Z5403,Z895,Z895⟩,⟨Z1848,(R Z5853 u117 117),Z1848,Z1848⟩,⟨(R u121 Z3058 121),(R (R (R Z7529 u28 28) u92 92) u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4485⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4594,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z948 84),(R Z5435 u109 109),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1977,Z6008,Z1977,Z1977⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R (R Z7643 u28 28) u92 92),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4829,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1161 71),(R Z5529 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2251,Z6328,Z2251,Z2251⟩,Z3493⟩,⟨⟨Z519,(R Z5222 u93 93),Z519,Z519⟩,⟨Z1387,Z5640,Z1387,Z1387⟩,⟨Z2596,(R Z6700 u108 108),Z2596,Z2596⟩,Z3783⟩,⟨⟨(R u7 Z725 7),(R (R Z5329 u93 93) u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1715,(R (R Z5747 u102 102) u117 117),Z1715,Z1715⟩,⟨(R (R Z2877 u117 117) u127 127),Z7112,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4225⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4650,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,(R Z5455 u102 102),Z1023,Z1023⟩,⟨(R u71 Z2023 71),Z6080,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3322,(R (R (R Z7739 u28 28) u92 92) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z340 7),(R Z4852 u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1207 u20 20),(R (R Z5559 u93 93) u109 109),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6424,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3546⟩,⟨⟨Z555,(R Z5247 u102 102),Z555,Z555⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5676 u117 117),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2657,(R (R Z6808 u28 28) u92 92),Z2657,Z2657⟩,Z3829⟩,⟨⟨(R Z809 u79 79),Z5354,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1789,Z5804,Z1789,Z1789⟩,⟨(R u57 Z2946 57),Z7258,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4322⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4781,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,(R Z5483 u109 109),Z1082,Z1082⟩,⟨(R u57 Z2097 57),Z6176,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3359,Z7781,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z398 1),(R Z4880 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1232,Z5589,Z1232,Z1232⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R Z6496 u28 28) u92 92),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,Z3594⟩,⟨⟨(R (R Z598 u92 92) u108 108),(R Z5277 u109 109),(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5695,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2678,Z6905,Z2678,Z2678⟩,Z3868⟩,⟨⟨Z859,Z5383,Z859,Z859⟩,⟨Z1818,(R Z5829 u109 109),Z1818,Z1818⟩,⟨(R u57 Z3020 57),(R (R Z7444 u28 28) u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4446⟩⟩,⟨⟨⟨Z189,(R Z4802 u102 102),Z189,Z189⟩,⟨Z1125,Z5506,Z1125,Z1125⟩,⟨Z2204,Z6252,Z2204,Z2204⟩,Z3424⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z5194 u93 93),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5617 u109 109),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u57 Z2515 57),(R Z6588 u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3649⟩,⟨⟨(R u78 Z692 78),(R Z5299 u117 117),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1659,(R (R Z5726 u102 102) u109 109),Z1659,Z1659⟩,⟨(R u63 Z2827 63),(R Z6980 u116 116),(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R Z4006 u102 102)⟩,⟨⟨(R u84 Z903 84),Z5409,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1871,(R Z5858 u117 117),Z1871,Z1871⟩,⟨Z3079,Z7587,Z3079,Z3079⟩,Z4494⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4523 u102 102) u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z909,(R Z5419 u93 93),Z909,Z909⟩,⟨Z1893,Z5956,Z1893,Z1893⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z7593 u28 28) u92 92) u108 108),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z247,Z4810,Z247,Z247⟩,⟨(R u7 Z1132 7),(R Z5515 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2233,Z6272,Z2233,Z2233⟩,Z3437⟩,⟨⟨Z480,Z5202,Z480,Z480⟩,⟨(R Z1339 u122 122),(R Z5625 u109 109),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u121 Z2542 121),Z6628,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3725⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5310,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u1 Z1677 1),(R Z5732 u102 102),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u63 Z2839 63),(R (R Z6995 u28 28) u92 92),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4030⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4621 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z969,Z5440,Z969,Z969⟩,⟨(R u7 Z1996 7),Z6032,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3301 126),(R Z7674 u108 108),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4835,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),(R (R Z5536 u93 93) u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2262,Z6356,Z2262,Z2262⟩,Z3505⟩,⟨⟨(R Z540 u79 79),(R Z5230 u93 93),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1392 u92 92),(R (R Z5655 u102 102) u109 109),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2612 u116 116) u122 122),Z6719,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3793⟩,⟨⟨(R Z779 u14 14),(R Z5338 u93 93),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1741,(R Z5791 u109 109),Z1741,Z1741⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R Z7192 u28 28) u92 92),(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩,Z4266⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4679 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1044,(R (R Z5460 u102 102) u117 117),Z1044,Z1044⟩,⟨(R u104 Z2074 104),Z6112,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3328,(R (R Z7753 u28 28) u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4857 u102 102),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1217,(R (R Z5564 u93 93) u109 109),Z1217,Z1217⟩,⟨(R u63 Z2404 63),Z6448,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3566⟩,⟨⟨(R Z570 u28 28),Z5253,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u63 Z1560 63),(R Z5682 u109 109),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2662 u116 116),(R (R Z6841 u28 28) u92 92),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3837⟩,⟨⟨(R u1 Z825 1),Z5360,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1796,Z5814,Z1796,Z1796⟩,⟨(R u121 Z2956 121),(R (R Z7288 u108 108) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4387 u93 93)⟩⟩,⟨⟨⟨Z141,(R Z4788 u102 102),Z141,Z141⟩,⟨Z1105,Z5489,Z1105,Z1105⟩,⟨(R u121 Z2125 121),(R (R Z6196 u28 28) u92 92),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3382,(R Z7827 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z424 65),Z4887,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1248 57),(R Z5594 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 Z2458 46),Z6532,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3614⟩,⟨⟨(R Z623 u14 14),(R Z5285 u109 109),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1635,(R Z5702 u117 117),Z1635,Z1635⟩,⟨Z2735,Z6926,Z2735,Z2735⟩,Z3883⟩,⟨⟨Z882,(R Z5391 u109 109),Z882,Z882⟩,⟨Z1828,Z5838,Z1828,Z1828⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7483 u108 108),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,Z4459⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4537 u102 102) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z938 u20 20),(R Z5425 u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R (R (R Z1921 u69 69) u102 102) u109 109) u117 117),Z5972,(R (R (R (R Z1921 u69 69) u102 102) u109 109) u117 117),(R (R (R (R Z1921 u69 69) u102 102) u109 109) u117 117)⟩,⟨(R (R (R (R Z3123 u92 92) u108 108) u116 116) u122 122),Z7598,(R (R (R (R Z3123 u92 92) u108 108) u116 116) u122 122),(R (R (R (R Z3123 u92 92) u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R Z272 u14 14),(R (R Z4815 u93 93) u102 102),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u7 Z1141 7),(R (R Z5521 u93 93) u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2239 u108 108),Z6292,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3446⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z5210,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R Z1363 u28 28),(R Z5629 u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2560,(R Z6648 u116 116),Z2560,Z2560⟩,Z3754⟩,⟨⟨(R u7 Z713 7),(R Z5316 u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1695 65),(R Z5736 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2857,Z7003,Z2857,Z2857⟩,Z4195⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4630 u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1008 84),(R Z5446 u109 109),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6048,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u126 Z3305 126),(R (R (R Z7695 u28 28) u92 92) u116 116),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4842,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1182,(R (R Z5540 u93 93) u102 102),Z1182,Z1182⟩,⟨(R u46 Z2296 46),Z6380,(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3522⟩,⟨⟨(R Z545 u79 79),Z5235,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5659 u102 102) u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2620,(R (R Z6754 u28 28) u92 92),Z2620,Z2620⟩,Z3806⟩,⟨⟨(R u78 Z796 78),(R Z5344 u109 109),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1754,Z5796,Z1754,Z1754⟩,⟨(R u104 Z2914 104),Z7227,(R u104 Z2914 104),(R u104 Z2914 104)⟩,(R Z4271 u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4773 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5474,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R (R Z6132 u28 28) u92 92),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z3339,(R (R (R (R Z7764 u28 28) u92 92) u108 108) u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z368 71),(R Z4872 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1222,(R Z5569 u93 93),Z1222,Z1222⟩,⟨(R u63 Z2417 63),Z6464,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3572⟩,⟨⟨Z577,(R (R Z5260 u102 102) u109 109),Z577,Z577⟩,⟨(R (R Z1600 u79 79) u93 93),Z5687,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2667,(R (R (R Z6846 u28 28) u92 92) u116 116),Z2667,Z2667⟩,Z3859⟩,⟨⟨(R u65 Z845 65),(R Z5366 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1805,(R Z5820 u109 109),Z1805,Z1805⟩,⟨(R u121 Z2960 121),(R (R Z7356 u28 28) u92 92),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4407 u93 93) u117 117)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4793,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1112,Z5494,Z1112,Z1112⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z6220 u108 108),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3388,(R Z7850 u108 108),Z3388,Z3388⟩⟩,⟨⟨Z440,Z4892,Z440,Z440⟩,⟨(R u121 Z1271 121),(R (R Z5600 u102 102) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u104 Z2489 104),(R (R (R Z6556 u28 28) u92 92) u108 108),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3619⟩,⟨⟨(R u78 Z680 78),(R Z5289 u109 109),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1652,(R Z5718 u102 102),Z1652,Z1652⟩,⟨(R (R Z2744 u54 54) u61 61),Z6940,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3985⟩,⟨⟨(R u84 Z891 84),Z5397,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1838,(R Z5843 u117 117),Z1838,Z1838⟩,⟨(R u121 Z3046 121),(R Z7518 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4477⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4547 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z944 84),(R Z5429 u93 93),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1931,(R (R Z5992 u28 28) u92 92),Z1931,Z1931⟩,⟨(R u126 Z3201 126),(R Z7629 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4823 u93 93),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1148 7),(R Z5526 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2248,(R (R Z6312 u28 28) u92 92),Z2248,Z2248⟩,Z3471⟩,⟨⟨Z514,(R Z5218 u117 117),Z514,Z514⟩,⟨Z1381,Z5635,Z1381,Z1381⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6668 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3776⟩,⟨⟨(R u7 Z720 7),Z5325,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),(R (R Z5743 u102 102) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2874 u117 117),Z7050,(R Z2874 u117 117),(R Z2874 u117 117)⟩,Z4219⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4635 u109 109) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R Z5450 u117 117),(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R u71 Z2019 71),(R (R Z6064 u28 28) u92 92),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3319,(R (R Z7735 u28 28) u92 92),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z336 7),Z4847,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1198,(R Z5554 u93 93),Z1198,Z1198⟩,⟨Z2308,Z6408,Z2308,Z2308⟩,Z3531⟩,⟨⟨Z550,Z5241,Z550,Z550⟩,⟨(R u126 Z1541 126),Z5673,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2634,(R (R Z6783 u28 28) u92 92),Z2634,Z2634⟩,Z3826⟩,⟨⟨(R u78 Z800 78),Z5349,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1773,Z5800,Z1773,Z1773⟩,⟨(R u57 Z2939 57),(R (R Z7254 u28 28) u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4313 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4778,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,Z5479,Z1076,Z1076⟩,⟨(R u104 (R Z2082 u102 102) 104),Z6160,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨Z3353,(R Z7778 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z389 1),(R Z4877 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1226 84),(R Z5578 u93 93),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2432,Z6484,Z2432,Z2432⟩,Z3589⟩,⟨⟨(R (R Z595 u92 92) u108 108),(R (R Z5264 u102 102) u117 117),(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z5691,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2672,Z6866,Z2672,Z2672⟩,Z3863⟩,⟨⟨(R u65 Z853 65),(R Z5370 u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1815,(R Z5825 u109 109),Z1815,Z1815⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7392 u108 108),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,Z4434⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4799 u93 93),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1121,Z5500,Z1121,Z1121⟩,⟨Z2194,Z6240,Z2194,Z2194⟩,Z3415⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4899 u117 117),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1288,(R (R Z5604 u102 102) u117 117),Z1288,Z1288⟩,⟨Z2507,Z6572,Z2507,Z2507⟩,Z3644⟩,⟨⟨(R u78 Z686 78),Z5295,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1656,(R Z5722 u102 102),Z1656,Z1656⟩,⟨(R (R Z2821 u102 102) u117 117),(R (R Z6972 u28 28) u92 92),(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,Z3998⟩,⟨⟨Z899,Z5405,Z899,Z899⟩,⟨(R u104 Z1851 104),Z5854,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z3059 121),(R (R Z7530 u28 28) u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4601,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z950 84),Z5436,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1990 7),(R Z6016 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 Z3231 63),(R (R (R Z7648 u28 28) u92 92) u108 108),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4830 u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1163 71),(R Z5530 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2252,(R Z6336 u108 108),Z2252,Z2252⟩,Z3498⟩,⟨⟨Z522,(R Z5223 u93 93),Z522,Z522⟩,⟨(R Z1388 u92 92),(R Z5643 u117 117),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6704 u116 116),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3784⟩,⟨⟨Z758,(R Z5333 u93 93),Z758,Z758⟩,⟨Z1718,(R (R Z5748 u102 102) u117 117),Z1718,Z1718⟩,⟨Z2878,(R (R (R Z7133 u28 28) u92 92) u108 108),Z2878,Z2878⟩,Z4254⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4654,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1025,(R (R Z5456 u102 102) u109 109),Z1025,Z1025⟩,⟨(R u104 Z2061 104),Z6092,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3323,(R (R (R Z7746 u28 28) u92 92) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z342 7),(R Z4853 u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1209 84),(R (R Z5560 u93 93) u109 109),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6428,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3547⟩,⟨⟨Z557,Z5249,Z557,Z557⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5677,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2658,Z6818,Z2658,Z2658⟩,Z3830⟩,⟨⟨Z811,(R Z5355 u109 109),Z811,Z811⟩,⟨Z1790,(R Z5807 u117 117),Z1790,Z1790⟩,⟨(R u57 Z2947 57),(R Z7261 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4334⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4782,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1088,(R (R Z5484 u109 109) u117 117),Z1088,Z1088⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6180,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3372,(R Z7783 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z415 65),(R Z4881 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,(R Z5590 u109 109),Z1235,Z1235⟩,⟨(R (R Z2452 u79 79) u127 127),Z6500,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3595⟩,⟨⟨Z599,Z5278,Z599,Z599⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5696,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2680,Z6906,Z2680,Z2680⟩,Z3875⟩,⟨⟨Z864,Z5384,Z864,Z864⟩,⟨Z1820,(R Z5830 u109 109),Z1820,Z1820⟩,⟨(R u57 Z3021 57),(R (R Z7446 u28 28) u92 92),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4450⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4805 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1126,(R Z5509 u93 93),Z1126,Z1126⟩,⟨Z2207,(R (R Z6256 u28 28) u92 92),Z2207,Z2207⟩,Z3425⟩,⟨⟨(R u106 Z476 106),Z5195,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5618,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2518 57),Z6592,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3651⟩,⟨⟨(R u78 Z695 78),Z5300,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u1 Z1663 1),(R (R Z5727 u102 102) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u63 Z2830 63),Z6986,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4014⟩,⟨⟨(R u84 Z904 84),Z5410,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1873,Z5860,Z1873,Z1873⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z7588 u28 28) u92 92),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,Z4501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4527 u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z910,(R (R Z5420 u93 93) u102 102),Z910,Z910⟩,⟨Z1894,Z5960,Z1894,Z1894⟩,⟨(R (R (R Z3119 u92 92) u116 116) u122 122),(R (R Z7594 u28 28) u92 92),(R (R (R Z3119 u92 92) u116 116) u122 122),(R (R (R Z3119 u92 92) u116 116) u122 122)⟩⟩,⟨⟨(R Z268 u14 14),Z4811,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1135 7),(R Z5516 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2236 u108 108),(R Z6280 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3441⟩,⟨⟨(R u106 Z481 106),Z5203,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R (R Z1340 u92 92) u122 122),(R Z5626 u109 109),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨(R u121 Z2547 121),Z6632,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3729⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z5313 u93 93),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u65 Z1689 65),(R Z5733 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u63 Z2840 63),(R (R (R Z6997 u28 28) u92 92) u108 108),(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z4039⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4622 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z997 84),Z5441,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1997 7),Z6036,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3302 126),(R Z7676 u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4838 u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),(R (R Z5537 u93 93) u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2263 u42 42),Z6360,(R Z2263 u42 42),(R Z2263 u42 42)⟩,Z3517⟩,⟨⟨(R Z541 u79 79),(R (R Z5231 u93 93) u117 117),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1393,(R Z5656 u102 102),Z1393,Z1393⟩,⟨Z2613,Z6720,Z2613,Z2613⟩,Z3801⟩,⟨⟨(R Z780 u14 14),Z5340,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u106 Z1746 106),(R (R Z5792 u109 109) u117 117),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),Z7203,(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩,Z4267⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4709 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1046,(R Z5461 u102 102),Z1046,Z1046⟩,⟨(R u104 Z2075 104),Z6120,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3333,(R (R (R Z7757 u28 28) u92 92) u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z365 71),(R Z4868 u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1219 84),(R Z5566 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u63 Z2407 63),Z6452,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3568⟩,⟨⟨(R Z572 u28 28),(R Z5254 u117 117),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u63 Z1566 63),(R (R Z5683 u109 109) u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2663 u116 116),(R (R Z6842 u28 28) u92 92),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3841⟩,⟨⟨(R u1 Z827 1),Z5361,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1797,(R Z5817 u109 109),Z1797,Z1797⟩,⟨(R u121 Z2957 121),(R (R Z7322 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4390 u93 93) u109 109)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4790,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1106,(R Z5490 u117 117),Z1106,Z1106⟩,⟨(R u106 Z2171 106),Z6200,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3384,(R (R Z7828 u108 108) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z427 65),Z4889,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1254 57),Z5595,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2461,(R (R Z6536 u28 28) u92 92),Z2461,Z2461⟩,Z3615⟩,⟨⟨Z625,(R Z5286 u109 109),Z625,Z625⟩,⟨Z1640,(R Z5703 u117 117),Z1640,Z1640⟩,⟨(R (R Z2740 u54 54) u61 61),Z6929,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3884⟩,⟨⟨Z883,(R (R Z5393 u109 109) u117 117),Z883,Z883⟩,⟨Z1832,(R Z5839 u117 117),Z1832,Z1832⟩,⟨(R u57 Z3032 57),(R (R Z7491 u28 28) u92 92),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4462⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4539 u102 102) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z940 u20 20),(R Z5426 u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R (R Z1922 u69 69) u102 102) u109 109) u117 117),Z5980,(R (R (R (R Z1922 u69 69) u102 102) u109 109) u117 117),(R (R (R (R Z1922 u69 69) u102 102) u109 109) u117 117)⟩,⟨(R u126 Z3195 126),(R Z7603 u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z4818 u93 93) u109 109),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u7 Z1143 7),(R Z5523 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2240 u108 108),Z6300,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3447⟩,⟨⟨(R u106 Z486 106),(R Z5211 u102 102),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R Z1364 u28 28),(R Z5630 u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2564,Z6652,Z2564,Z2564⟩,Z3756⟩,⟨⟨(R u7 Z714 7),Z5320,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1698 65),(R Z5738 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2858,(R Z7018 u108 108),Z2858,Z2858⟩,(R Z4199 u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4631 u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5447,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6052,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u126 Z3306 126),(R (R Z7696 u28 28) u92 92),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z4843,(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨Z1191,(R (R Z5551 u93 93) u109 109),Z1191,Z1191⟩,⟨(R u46 Z2297 46),Z6392,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3527⟩,⟨⟨Z546,(R Z5236 u102 102),Z546,Z546⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5660 u102 102),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2623,(R Z6760 u108 108),Z2623,Z2623⟩,Z3821⟩,⟨⟨(R u78 Z797 78),Z5345,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u106 Z1758 106),Z5797,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u104 Z2920 104),(R (R Z7248 u28 28) u92 92),(R u104 Z2920 104),(R u104 Z2920 104)⟩,Z4286⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4775,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),Z5476,(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z6136,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨Z3341,(R (R (R Z7765 u28 28) u92 92) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4873,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1223,(R Z5572 u93 93),Z1223,Z1223⟩,⟨(R u63 Z2418 63),Z6468,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3574⟩,⟨⟨Z583,(R Z5261 u102 102),Z583,Z583⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5688,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2668,(R (R Z6847 u28 28) u92 92),Z2668,Z2668⟩,Z3860⟩,⟨⟨(R u65 Z847 65),(R Z5367 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1808,(R Z5821 u109 109),Z1808,Z1808⟩,⟨(R u121 Z2961 121),(R (R (R Z7358 u28 28) u92 92) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4411 u93 93)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4794,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1114,(R Z5495 u117 117),Z1114,Z1114⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z6224,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3390,(R (R Z7851 u108 108) u116 116),Z3390,Z3390⟩⟩,⟨⟨Z443,(R Z4894 u117 117),Z443,Z443⟩,⟨(R u121 Z1276 121),(R Z5601 u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2490,(R (R Z6560 u28 28) u92 92),Z2490,Z2490⟩,Z3620⟩,⟨⟨(R u78 Z681 78),(R Z5290 u109 109),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1653 u92 92),(R Z5719 u102 102),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R u126 Z2809 126),(R Z6955 u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3987⟩,⟨⟨(R u84 Z892 84),Z5398,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1841 u40 40),Z5844,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u121 Z3047 121),(R Z7520 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4478⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4589 u109 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z945 84),Z5431,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u46 Z1933 46),Z5996,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u126 Z3203 126),(R Z7639 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4824 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),(R Z5527 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2249,Z6316,Z2249,Z2249⟩,Z3472⟩,⟨⟨Z515,Z5219,Z515,Z515⟩,⟨Z1384,Z5638,Z1384,Z1384⟩,⟨(R (R Z2585 u54 54) u58 58),Z6672,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3778⟩,⟨⟨(R u7 Z722 7),(R Z5327 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),(R Z5744 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2875 u117 117) u127 127),(R (R Z7072 u28 28) u92 92),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R Z4221 u109 109)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4637 u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z5451,(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R u71 Z2021 71),Z6068,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3320,(R (R (R Z7737 u28 28) u92 92) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z337 7),(R Z4850 u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1203 u20 20),(R Z5556 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2310,(R (R Z6412 u28 28) u92 92),Z2310,Z2310⟩,Z3534⟩,⟨⟨Z551,Z5242,Z551,Z551⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5674,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2635,Z6794,Z2635,Z2635⟩,Z3827⟩,⟨⟨Z803,Z5350,Z803,Z803⟩,⟨Z1787,Z5802,Z1787,Z1787⟩,⟨(R u57 Z2941 57),(R (R (R Z7255 u28 28) u92 92) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4314 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4779,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,(R Z5481 u109 109),Z1077,Z1077⟩,⟨Z2083,Z6168,Z2083,Z2083⟩,⟨Z3355,Z7779,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z392 1),(R Z4878 u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1227 84),(R (R Z5581 u93 93) u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z6488 u116 116),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,Z3591⟩,⟨⟨(R (R Z596 u92 92) u108 108),(R Z5265 u102 102),(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨Z1606,Z5693,Z1606,Z1606⟩,⟨Z2674,(R Z6878 u108 108),Z2674,Z2674⟩,Z3864⟩,⟨⟨(R u65 Z854 65),(R Z5371 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1816,(R Z5826 u109 109),Z1816,Z1816⟩,⟨Z3018,(R (R Z7413 u28 28) u92 92),Z3018,Z3018⟩,(R Z4438 u109 109)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4800,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1123,Z5501,Z1123,Z1123⟩,⟨Z2196,Z6244,Z2196,Z2196⟩,Z3417⟩,⟨⟨(R u106 Z470 106),Z4901,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5605 u102 102),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2509 57),Z6576,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3645⟩,⟨⟨(R u78 Z689 78),Z5296,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1657 u92 92),(R Z5723 u102 102),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨Z2825,Z6976,Z2825,Z2825⟩,Z3999⟩,⟨⟨(R u84 Z901 84),Z5406,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u104 Z1857 104),Z5855,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z3060 121),(R (R Z7568 u28 28) u92 92),(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4487⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4602,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z952 84),Z5437,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1992 7),Z6020,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z7650 u28 28) u92 92) u116 116),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4831,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1165 71),(R (R Z5533 u93 93) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2259,Z6340,Z2259,Z2259⟩,Z3500⟩,⟨⟨Z523,(R (R Z5224 u93 93) u102 102),Z523,Z523⟩,⟨(R Z1389 u92 92),Z5644,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2608 u116 116) u122 122),Z6708,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3786⟩,⟨⟨Z764,(R Z5334 u93 93),Z764,Z764⟩,⟨Z1724,(R Z5750 u102 102),Z1724,Z1724⟩,⟨Z2885,(R (R (R Z7135 u28 28) u92 92) u116 116),Z2885,Z2885⟩,Z4255⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4658 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1030,(R Z5457 u102 102),Z1030,Z1030⟩,⟨(R u104 Z2062 104),(R Z6096 u116 116),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z3325,(R (R (R Z7750 u28 28) u92 92) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z361 71),(R Z4854 u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1212,(R (R Z5561 u93 93) u109 109),Z1212,Z1212⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6436 u108 108),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3548⟩,⟨⟨Z559,(R Z5250 u109 109),Z559,Z559⟩,⟨Z1553,Z5678,Z1553,Z1553⟩,⟨Z2659,Z6823,Z2659,Z2659⟩,Z3832⟩,⟨⟨(R u1 Z814 1),Z5356,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1791,Z5808,Z1791,Z1791⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7262,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4342⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4785 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5485 u109 109),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6184,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3373,(R Z7791 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z418 65),Z4883,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),Z5591,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z6508,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,Z3596⟩,⟨⟨Z615,Z5280,Z615,Z615⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5698 u117 117),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2683,Z6919,Z2683,Z2683⟩,Z3880⟩,⟨⟨Z871,Z5385,Z871,Z871⟩,⟨Z1822,(R (R Z5832 u109 109) u117 117),Z1822,Z1822⟩,⟨(R u57 Z3022 57),(R (R (R Z7449 u28 28) u92 92) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4453 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4807,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1127,(R (R Z5510 u93 93) u102 102),Z1127,Z1127⟩,⟨Z2210,Z6260,Z2210,Z2210⟩,Z3427⟩,⟨⟨(R u78 Z477 78),Z5196,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R (R Z1336 u92 92) u122 122),Z5619,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨(R u57 Z2524 57),(R Z6596 u116 116),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3658⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z5303 u117 117),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u1 Z1666 1),(R (R (R Z5728 u102 102) u109 109) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u63 Z2833 63),(R Z6988 u108 108),(R u63 Z2833 63),(R u63 Z2833 63)⟩,(R Z4017 u109 109)⟩,⟨⟨(R u84 Z905 84),(R Z5412 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1874,(R Z5864 u117 117),Z1874,Z1874⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7589 u28 28) u92 92),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,Z4503⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30279 ok30279)
