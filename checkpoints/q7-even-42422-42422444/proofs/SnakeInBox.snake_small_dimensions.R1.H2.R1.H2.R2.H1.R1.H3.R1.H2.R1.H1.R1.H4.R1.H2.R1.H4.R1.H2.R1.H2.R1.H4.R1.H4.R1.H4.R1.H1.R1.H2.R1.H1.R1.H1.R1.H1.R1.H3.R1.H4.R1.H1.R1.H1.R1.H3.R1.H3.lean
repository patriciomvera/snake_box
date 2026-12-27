import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s39305 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375473) (lf 8781442895090918227990) (lf 155653)) (node (lf 12013887651) (lf 8264952085320225423400) (lf 12013887651) (lf 12013887651)) (node (lf 954875284410613892) (lf 8855473103149164445786) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 136355080093864) (lf 999910175803162698) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 1400971) (lf 1080956278606266408) (lf 1044957169676173338) (lf 1400971)) (node (lf 90068884478223274941366282) (lf 1035922479141011500) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510062301381) (lf 1130485979237498892) (lf 121510062301381) (lf 121510062301381)) (node (lf 1085498367919390896) (lf 6272640657369000624136) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10403094675) (lf 112155958018059) (lf 7969903258232626429990) (lf 10403094675)) (node (lf 62125695672337) (lf 9150620987438333214772) (lf 62125695672337) (lf 62125695672337)) (node (lf 48934106587159) (lf 765696606900404250) (lf 48934106587159) (lf 48934106587159)) (node (lf 3318163) (lf 6124985642184786214924) (lf 3318163) (lf 3318163))) (node (node (lf 8043618172539877081226) (lf 1117015861950873696) (lf 1044946176975650878) (lf 8043618172539877081226)) (node (lf 8120606761) (lf 8855473088855513284672) (lf 8120606761) (lf 8120606761)) (node (lf 6376054863) (lf 1130522265135022122) (lf 6376054863) (lf 6376054863)) (node (lf 3506485) (lf 7674737324360576057356) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597575) (lf 3187075) (lf 7969885235038023893014) (lf 1597575)) (node (lf 774711505958748292) (lf 8633941009990616088616) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 126457193447558) (lf 136355548954736) (lf 126457193447558) (lf 126457193447558)) (node (lf 9224444023324234498250) (lf 1103512765085892696) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 7526974222789667537028) (lf 1116987274916986924) (lf 7231979450987862016036) (lf 7526974222789667537028)) (node (lf 8633913991695749628042) (lf 9150666019036560490540) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449747535) (lf 936825696159399948) (lf 7449747535) (lf 7449747535)) (node (lf 2023635) (lf 7969759126551875895304) (lf 2023635) (lf 2023635))) (node (node (lf 117110136283283) (lf 1008922873824018516) (lf 7674701312056231444522) (lf 117110136283283)) (node (lf 132503030833321) (lf 116560715481146) (lf 132503030833321) (lf 132503030833321)) (node (lf 8120901717) (lf 1130496975964553252) (lf 8120901717) (lf 8120901717)) (node (lf 3244303) (lf 7969669056758351577100) (lf 3244303) (lf 3244303))) (node (node (lf 1302559) (lf 1080992560946429959) (lf 1044953873959813188) (lf 1302559)) (node (lf 9224227823600260169882) (lf 9150639015030982262860) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101321425) (lf 1130522265537675312) (lf 15101321425) (lf 15101321425)) (node (lf 3408201) (lf 7453178241490100633620) (lf 3408201) (lf 3408201)))) (node (node (node (lf 2483200005) (lf 774704907143184412) (lf 7231871359099246788634) (lf 2483200005)) (node (lf 1035923583015338118) (lf 8855419032465845207080) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979639883) (lf 1130488177992351752) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211023) (lf 7969624018563054534664) (lf 7584211023) (lf 7584211023))) (node (node (lf 1302673) (lf 1116991672963498036) (lf 1044957170347261988) (lf 1302673)) (node (lf 130304007577765) (lf 7822338320538517733428) (lf 130304007577765) (lf 130304007577765)) (node (lf 132505178579089) (lf 1130507970007253012) (lf 132505178579089) (lf 132505178579089)) (node (lf 16712130791) (lf 1044939576281907208) (lf 16712130791) (lf 16712130791))) (node (node (lf 14563860629) (lf 123154631229526) (lf 7231979457584931782704) (lf 14563860629)) (node (lf 3959857203) (lf 131953878499386) (lf 3959857203) (lf 3959857203)) (node (lf 122610379350219) (lf 1130534359360454692) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326235) (lf 6494001588452941152268) (lf 3326235) (lf 3326235))) (node (node (lf 14966579351) (lf 8855274910680699322396) (lf 8781650092559614853200) (lf 14966579351)) (node (lf 105565935485086) (lf 131955623329876) (lf 105565935485086) (lf 105565935485086)) (node (lf 61029808136231) (lf 972881980969123902) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424597) (lf 7453367392674450538516) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1122439) (lf 1116978478555529244) (lf 7305766421785276301338) (lf 1122439)) (node (lf 128104984289447) (lf 7084387488397454164012) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535388921925) (lf 1103492968507588616) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856716849) (lf 6125012661583527231496) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1187981) (lf 918839882200645643) (lf 7674701309857208188966) (lf 1187981)) (node (lf 4228243495) (lf 1053941275965440052) (lf 4228243495) (lf 4228243495)) (node (lf 14698569875) (lf 1130507970141470742) (lf 14698569875) (lf 14698569875)) (node (lf 2007277) (lf 7969903241739952013320) (lf 2007277) (lf 2007277))) (node (node (lf 85231410240267290920763402) (lf 1035947770123173978) (lf 1044953872617635888) (lf 85231410240267290920763402)) (node (lf 134152566636692) (lf 9150539929242110165056) (lf 134152566636692) (lf 134152566636692)) (node (lf 15101304989) (lf 134705745018918) (lf 15101304989) (lf 15101304989)) (node (lf 3326247) (lf 7010555458514021908492) (lf 3326247) (lf 3326247))) (node (node (lf 1843393) (lf 136349911810076) (lf 1843393) (lf 1843393)) (node (lf 13356277955) (lf 15704342614) (lf 13356277955) (lf 13356277955)) (node (lf 135805726941383) (lf 138004280148036) (lf 135805726941383) (lf 135805726941383)) (node (lf 3440993) (lf 7010510428015306260502) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 286739) (lf 3506545) (lf 7674701301061115166742) (lf 286739)) (node (lf 29140078370853) (lf 9150395800859894513704) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630279) (lf 128657893703776) (lf 1630279) (lf 1630279)) (node (lf 61030076801099) (lf 972891876573773904) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 80999653353768227677749252) (lf 810742494416699403) (lf 7453232293481722200100) (lf 80999653353768227677749252)) (node (lf 102816082665643) (lf 8486484153190006341676) (lf 102816082665643) (lf 102816082665643)) (node (lf 130306155323533) (lf 1103473177566429196) (lf 130306155323533) (lf 130306155323533)) (node (lf 958547) (lf 7305658325498614562824) (lf 958547) (lf 958547))) (node (node (lf 14161207443) (lf 1008918476045942860) (lf 7969930279830390702118) (lf 14161207443)) (node (lf 91882494649641645491191848) (lf 7822284280641524072506) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 52232641372183) (lf 1130511268944838682) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178761) (lf 7231790286609372577804) (lf 3178761) (lf 3178761))) (node (node (lf 156132597514252) (lf 15704342539) (lf 8191327250706466537534) (lf 156132597514252)) (node (lf 32439015923739) (lf 116561923440716) (lf 32439015923739) (lf 32439015923739)) (node (lf 123160269373598) (lf 1130534359763107882) (lf 123160269373598) (lf 123160269373598)) (node (lf 3359035) (lf 7674755338759085572108) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335443) (lf 3416479) (lf 7969903249436533407766) (lf 1335443)) (node (lf 6912548903) (lf 954855485751328808) (lf 6912548903) (lf 6912548903)) (node (lf 5973352519) (lf 9150666053121420951658) (lf 5973352519) (lf 5973352519)) (node (lf 9224444022773874507946) (lf 1130534363252768862) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 139275) (lf 918833285130780683) (lf 1044939578160955428) (lf 139275)) (node (lf 24741897609229) (lf 8633913994989921583156) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 999876090942701580) (lf 6375989319) (lf 6375989319)) (node (lf 2056371) (lf 7305703361494888349704) (lf 2056371) (lf 2056371))) (node (node (lf 14295408773) (lf 14228217940) (lf 7453367404769078444074) (lf 14295408773)) (node (lf 106114751733905) (lf 981886979388653626) (lf 106114751733905) (lf 106114751733905)) (node (lf 16711885013) (lf 1103489671851704356) (lf 16711885013) (lf 16711885013)) (node (lf 3195157) (lf 6272586616372495335436) (lf 3195157) (lf 3195157))) (node (node (lf 4228112407) (lf 6641584557038233780252) (lf 7969930297422576746566) (lf 4228112407)) (node (lf 532543) (lf 14227783764) (lf 532543) (lf 532543)) (node (lf 1013431976714764496) (lf 138004279984176) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3244363) (lf 7674593213570546450452) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221568645) (lf 954848888546885643) (lf 1044926383350136858) (lf 13221568645)) (node (lf 22542605918217) (lf 126455112319016) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291233317385855918090) (lf 1130494775062216712) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 110620845065368920025317422) (lf 7674512142180183867400) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1302663) (lf 918836583665713163) (lf 8191120071929467584550) (lf 1302663)) (node (lf 1062946280693907620) (lf 9150503893848021368884) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1080987069898653840) (lf 1130514567077117972) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 136905775456473) (lf 7674728314962298044424) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1220745) (lf 126453166162006) (lf 1044939578966261808) (lf 1220745)) (node (lf 12148170899) (lf 8855491099955487916090) (lf 12148170899) (lf 12148170899)) (node (lf 120410684874907) (lf 1130507971215212582) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490077) (lf 7969741114352389636108) (lf 3490077) (lf 3490077))) (node (node (lf 15100797085) (lf 116558702215196) (lf 15100797085) (lf 15100797085)) (node (lf 175926223028272) (lf 8855491114249139077204) (lf 175926223028272) (lf 175926223028272)) (node (lf 1612349146650951718) (lf 138004280098878) (lf 1612349146650951718) (lf 1612349146650951718)) (node (lf 3424599) (lf 7969930269934786052116) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1122313) (lf 810740295393411083) (lf 8781505947684724785178) (lf 1122313)) (node (lf 128104447385737) (lf 8486340038001930223660) (lf 128104447385737) (lf 128104447385737)) (node (lf 1495239061920104516) (lf 1130517864806744072) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507192107241) (lf 7674539163777948139528) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11879456905) (lf 105562445103168) (lf 8781505954281794551846) (lf 11879456905)) (node (lf 11879702695) (lf 119858847760436) (lf 11879702695) (lf 11879702695)) (node (lf 12544308436063486623812) (lf 1130512368188047382) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7449862207) (lf 8191291192222633558024) (lf 7449862207) (lf 7449862207))) (node (node (lf 85232590957989897410068490) (lf 1053962166686400523) (lf 7453367415764194721854) (lf 85232590957989897410068490)) (node (lf 516119) (lf 119859653066816) (lf 516119) (lf 516119)) (node (lf 8265136760400524181660) (lf 1130500274902138922) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3260715) (lf 7231979437793722482700) (lf 3260715) (lf 3260715))) (node (node (lf 2617548835) (lf 7084324435803647606824) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 1080990361923141718) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394278) (lf 1103496271203270726) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424615) (lf 8191102048734865047574) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1106053) (lf 3424627) (lf 8781505945485701529622) (lf 1106053)) (node (lf 99517145063587) (lf 102265856147496) (lf 99517145063587) (lf 99517145063587)) (node (lf 6912925767) (lf 8855491120846208843872) (lf 6912925767) (lf 6912925767)) (node (lf 1630363545429098538) (lf 1130525566220091472) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 112709673787525) (lf 94567328825388) (lf 7453250307880231714852) (lf 112709673787525)) (node (lf 129205167038635) (lf 126455380754476) (lf 129205167038635) (lf 129205167038635)) (node (lf 8117504253868195217548) (lf 1130500272888872972) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1666395640378834994) (lf 8191102041038283653128) (lf 1666395640378834994) (lf 1666395640378834994))) (node (node (lf 1220629) (lf 1080976068271767563) (lf 1044953871946547238) (lf 1220629)) (node (lf 97318524526761) (lf 8633941019886220738618) (lf 97318524526761) (lf 97318524526761)) (node (lf 53332287348821) (lf 1130514567479771162) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293449) (lf 7969660049559096819724) (lf 3293449) (lf 3293449))) (node (node (lf 10537361549) (lf 16643981319) (lf 7674737355146901635140) (lf 10537361549)) (node (lf 1414162721943142426) (lf 8855419052257054507084) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332690018385) (lf 1103490772168654896) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522875) (lf 8781559983183671934988) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1089541) (lf 3539325) (lf 1044949472826228758) (lf 1089541)) (node (lf 96218610196643) (lf 9150539916047970631720) (lf 96218610196643) (lf 96218610196643)) (node (lf 5436383241) (lf 138003608412254) (lf 5436383241) (lf 5436383241)) (node (lf 16175177933) (lf 5534653800828964536328) (lf 16175177933) (lf 16175177933))) (node (node (lf 90119) (lf 98961818288139) (lf 7969885242734605287460) (lf 90119)) (node (lf 1351104630041640972) (lf 864790090273521716) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 62127843434573) (lf 1130534357749841932) (lf 62127843434573) (lf 62127843434573)) (node (lf 9224480056518695862450) (lf 8191147077034557440008) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 117110136283269) (lf 1117009264881107028) (lf 8781541985277836836906) (lf 117110136283269)) (node (lf 7084346957107568115856) (lf 8486484160886587736122) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 52232909905947) (lf 909817292534661156) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211543) (lf 7674539165976971395084) (lf 3211543) (lf 3211543))) (node (node (lf 1302683) (lf 9150341751067296202780) (lf 8191327255104513048646) (lf 1302683)) (node (lf 4228341791) (lf 119860995244116) (lf 4228341791) (lf 4228341791)) (node (lf 15772475619) (lf 1130511271360757822) (lf 15772475619) (lf 15772475619)) (node (lf 3440973) (lf 7453250299084138692628) (lf 3440973) (lf 3440973)))) (node (node (node (lf 11074183301) (lf 981870486713761803) (lf 7453250302382673575962) (lf 11074183301)) (node (lf 3288670245) (lf 8634112146776456478760) (lf 3288670245) (lf 3288670245)) (node (lf 129207314784459) (lf 1130500272620437512) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407411994799) (lf 7231799291609604079624) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1187857) (lf 981886982677020730) (lf 7453277330577507614758) (lf 1187857)) (node (lf 1433647) (lf 116560312827956) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 1130525562193559572) (lf 6107603027) (lf 6107603027)) (node (lf 1121531563521933528) (lf 8781532959386884407304) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 118757323341960) (lf 131950455947350) (lf 7969876242132420296752) (lf 118757323341960)) (node (lf 1482805) (lf 8486421113790339317824) (lf 1482805) (lf 1482805)) (node (lf 9224362949183415074970) (lf 1130512369261789222) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195173) (lf 7231889365801174908940) (lf 3195173) (lf 3195173))) (node (node (lf 1286289) (lf 1053928081825906716) (lf 1286289) (lf 1286289)) (node (lf 4765294659) (lf 1053962166686400598) (lf 4765294659) (lf 4765294659)) (node (lf 135805726957799) (lf 1130512371275055172) (lf 135805726957799) (lf 135805726957799)) (node (lf 3391835) (lf 1044957169273520148) (lf 3391835) (lf 3391835)))) (node (node (node (lf 756683911430455428) (lf 11275395112) (lf 7674755346455666966554) (lf 756683911430455428)) (node (lf 8560081976655523119240) (lf 9150449846254446313516) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912724082885) (lf 1130525561388253192) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192074417) (lf 6493992579054663139336) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14027202705) (lf 12885426187) (lf 7969876236634862157862) (lf 14027202705)) (node (lf 12819226795) (lf 8634085131775761973300) (lf 12819226795) (lf 12819226795)) (node (lf 121510599237843) (lf 1130517865746268182) (lf 121510599237843) (lf 121510599237843)) (node (lf 3162371) (lf 1044953869933281288) (lf 3162371) (lf 3162371))) (node (node (lf 120407060603027) (lf 1117012563684425818) (lf 8781532989073698357310) (lf 120407060603027)) (node (lf 532533) (lf 8486511185782886891584) (lf 532533) (lf 532533)) (node (lf 6510338135) (lf 1130511270018580522) (lf 6510338135) (lf 6510338135)) (node (lf 3457325) (lf 7969849200743446724620) (lf 3457325) (lf 3457325))) (node (node (lf 6644129827) (lf 8264916056523206393896) (lf 6644129827) (lf 6644129827)) (node (lf 15235375299) (lf 8634085152666482901082) (lf 15235375299) (lf 15235375299)) (node (lf 9076870067985174806694) (lf 1103503967784779846) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3441003) (lf 7453250300183650320406) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 7969876227838769135638) (lf 1597573)) (node (lf 99517145063557) (lf 864783493203755048) (lf 99517145063557) (lf 99517145063557)) (node (lf 13356253318) (lf 131956831289446) (lf 13356253318) (lf 13356253318)) (node (lf 130307900137643) (lf 1130534362313244752) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 95118293049477) (lf 11543085067) (lf 7453277329477995986980) (lf 95118293049477)) (node (lf 6862972516324592599178) (lf 8634112148975479734316) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898083468) (lf 1103490769752735756) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007251) (lf 7231889363602151653384) (lf 2007251) (lf 2007251))) (node (node (lf 10182981059645083369476) (lf 116554004594699) (lf 7453277332776530870314) (lf 10182981059645083369476)) (node (lf 132503030849705) (lf 8043699252721969889338) (lf 132503030849705) (lf 132503030849705)) (node (lf 66526963769431) (lf 138004279803930) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293453) (lf 6272568601973985820684) (lf 3293453) (lf 3293453))) (node (node (lf 10537312397) (lf 1053968763756265479) (lf 7969930296323065118788) (lf 10537312397)) (node (lf 1126004372998078634) (lf 126457528238156) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 193520556769360) (lf 1130514568956166192) (lf 193520556769360) (lf 193520556769360)) (node (lf 3457347) (lf 8781650055176219508748) (lf 3457347) (lf 3457347)))) (node (node (node (lf 4630585349) (lf 3441023) (lf 7453223280784909303834) (lf 4630585349)) (node (lf 783718705347707014) (lf 1116985074618384424) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1477229061658411016) (lf 1103463281693196296) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 1957999) (lf 7231754255613330292744) (lf 1957999) (lf 1957999))) (node (node (lf 647215) (lf 12080021515) (lf 8781559996377811468324) (lf 647215)) (node (lf 95119232770189) (lf 8486367063997741006900) (lf 95119232770189) (lf 95119232770189)) (node (lf 7584096337) (lf 1130494775867523092) (lf 7584096337) (lf 7584096337)) (node (lf 958517) (lf 7305766411889671651336) (lf 958517) (lf 958517))) (node (node (lf 10256777031044682629126) (lf 119852807929867) (lf 1044946175633473578) (lf 10256777031044682629126)) (node (lf 8855301943827497287824) (lf 123157785346106) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1558297154224275482) (lf 1103500666968145956) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195163) (lf 7305649320498383061004) (lf 3195163) (lf 3195163))) (node (node (lf 10671579287) (lf 8633886960198017777692) (lf 1044953874362466378) (lf 10671579287)) (node (lf 864796144299262110) (lf 8634085149367948017748) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15772442787) (lf 1103492972131467326) (lf 15772442787) (lf 15772442787)) (node (lf 3211601) (lf 7231979442191768993812) (lf 3211601) (lf 3211601)))) (node (node (node (lf 73735) (lf 10469212171) (lf 7453277323980437848090) (lf 73735)) (node (lf 97318121824421) (lf 7084360466799689891884) (lf 97318121824421) (lf 97318121824421)) (node (lf 1053962173263995018) (lf 1103489669972656136) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 131957436268718) (lf 7969669054559328321544) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 3288473609) (lf 1053944574500093963) (lf 1044931881713664038) (lf 3288473609)) (node (lf 7449485359) (lf 9150539922645040398388) (lf 7449485359) (lf 7449485359)) (node (lf 14698586323) (lf 1130493676490096662) (lf 14698586323) (lf 14698586323)) (node (lf 2056379) (lf 8191246156226359771144) (lf 2056379) (lf 2056379))) (node (node (lf 50029725442067) (lf 1008926169741606923) (lf 7674755358550294872112) (lf 50029725442067)) (node (lf 99517816152213) (lf 8043735284817523802176) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832853197) (lf 1103496269055787046) (lf 14832853197) (lf 14832853197)) (node (lf 3211559) (lf 7969759128750899150860) (lf 3211559) (lf 3211559))) (node (node (lf 15100780689) (lf 123155772080156) (lf 15100780689) (lf 15100780689)) (node (lf 6644359235) (lf 1053965465221333078) (lf 6644359235) (lf 6644359235)) (node (lf 135805324288167) (lf 1103500669115629636) (lf 135805324288167) (lf 135805324288167)) (node (lf 3539291) (lf 8191048005539336503318) (lf 3539291) (lf 3539291)))) (node (node (node (lf 352267) (lf 1035920282600914984) (lf 7969930273233320935450) (lf 352267)) (node (lf 1400875) (lf 116559775957036) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 1130534357481406472) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057660081) (lf 7674584199774221926408) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1812127763) (lf 1080969471201902603) (lf 7969885243834116915238) (lf 1812127763)) (node (lf 16040583343) (lf 131953475846196) (lf 16040583343) (lf 16040583343)) (node (lf 9003002018649834406036) (lf 138004279771158) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3227907) (lf 1071984263790706696) (lf 3227907) (lf 3227907))) (node (node (lf 6862900449933387776138) (lf 1035951068658057312) (lf 1044943977952362558) (lf 6862900449933387776138)) (node (lf 991297) (lf 128655746220096) (lf 991297) (lf 991297)) (node (lf 52232909938767) (lf 1130514568553513002) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244337) (lf 7453367388276404027404) (lf 3244337) (lf 3244337))) (node (node (lf 15235063971) (lf 9150359772062875484200) (lf 15235063971) (lf 15235063971)) (node (lf 5704884293) (lf 128657491050586) (lf 5704884293) (lf 5704884293)) (node (lf 136905372803241) (lf 1103512763877933126) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162479) (lf 7674638250666331865110) (lf 3162479) (lf 3162479)))))) (node (node (node (node (node (lf 286725) (lf 3408241) (lf 7231979443291280621590) (lf 286725)) (node (lf 15235113123) (lf 98967321215016) (lf 15235113123) (lf 15235113123)) (node (lf 112163408068740) (lf 8855491117547673960538) (lf 112163408068740) (lf 112163408068740)) (node (lf 1117024664621465768) (lf 1130525565817438282) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 1663115) (lf 1116985075625295912) (lf 8781650062872800903194) (lf 1663115)) (node (lf 90068884532267570048622602) (lf 1053936877918928940) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130306155323589) (lf 1130488178260787212) (lf 130306155323589) (lf 130306155323589)) (node (lf 1085498367650955440) (lf 6494001586253917896712) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14161191059) (lf 112159514869836) (lf 8191264187117543702566) (lf 14161191059)) (node (lf 62126769446953) (lf 8855491096656953032756) (lf 62126769446953) (lf 62126769446953)) (node (lf 52232775721031) (lf 1130496975293464602) (lf 52232775721031) (lf 52232775721031)) (node (lf 3416479) (lf 6272559594774731063308) (lf 3416479) (lf 3416479))) (node (node (lf 1286173) (lf 1117015862219309152) (lf 7969930293024530235454) (lf 1286173)) (node (lf 1405189058732654632) (lf 9150620994035402981440) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 6376054815) (lf 1130525563669954602) (lf 6376054815) (lf 6376054815)) (node (lf 3227961) (lf 7969885229540465754124) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1204363) (lf 3219847) (lf 8191246163922941165590) (lf 1204363)) (node (lf 810740302977712260) (lf 918826688732299304) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5436399685) (lf 8855491124144743727206) (lf 5436399685) (lf 5436399685)) (node (lf 9224444023324234498218) (lf 1130534362850115672) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 7527046280383705464964) (lf 837768490630152203) (lf 7453340379872779288612) (lf 7527046280383705464964)) (node (lf 1417261) (lf 7084387492795500675124) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 1103496267310956556) (lf 5302214727) (lf 5302214727)) (node (lf 2023603) (lf 1044928581165465608) (lf 2023603) (lf 2023603))) (node (node (lf 12147990677) (lf 1008922874092453972) (lf 7969849217236121141290) (lf 12147990677)) (node (lf 106114751766673) (lf 8634031091878768312378) (lf 106114751766673) (lf 106114751766673)) (node (lf 8120967257) (lf 1103478676735262756) (lf 8120967257) (lf 8120967257)) (node (lf 3293455) (lf 8191029985643268849676) (lf 3293455) (lf 3293455))) (node (node (lf 2080595991) (lf 1080992562489983082) (lf 8781623064364780814404) (lf 2080595991)) (node (lf 1564735) (lf 9150666036628746534988) (lf 1564735) (lf 1564735)) (node (lf 123709890961617) (lf 999895882152001584) (lf 123709890961617) (lf 123709890961617)) (node (lf 3424585) (lf 7453223277486374420500) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4630683653) (lf 864776894657298443) (lf 7305658335394219212826) (lf 4630683653)) (node (lf 1384489) (lf 123156577386536) (lf 1384489) (lf 1384489)) (node (lf 58829979607107) (lf 1103472077786349576) (lf 58829979607107) (lf 58829979607107)) (node (lf 7584210991) (lf 8781280757807751200776) (lf 7584210991) (lf 7584210991))) (node (node (lf 1433745) (lf 864793387331960839) (lf 1071984265669754916) (lf 1433745)) (node (lf 130304007577741) (lf 112162266251316) (lf 130304007577741) (lf 130304007577741)) (node (lf 131956429430988) (lf 1103489670777962516) (lf 131956429430988) (lf 131956429430988)) (node (lf 16645021926) (lf 8781505937789120135176) (lf 16645021926) (lf 16645021926))) (node (node (lf 1237129) (lf 1106006) (lf 7453340386469849055280) (lf 1237129)) (node (lf 483379) (lf 136351925076026) (lf 483379) (lf 483379)) (node (lf 121510733439179) (lf 1130496976098770982) (lf 121510733439179) (lf 121510733439179)) (node (lf 3375389) (lf 7010510422517748121612) (lf 3375389) (lf 3375389))) (node (node (lf 14966841503) (lf 8043645193033766928412) (lf 1071984269159415896) (lf 14966841503)) (node (lf 105015844126878) (lf 136353669906516) (lf 105015844126878) (lf 105015844126878)) (node (lf 1612349146651181126) (lf 1130522266477199422) (lf 1612349146651181126) (lf 1612349146651181126)) (node (lf 3490133) (lf 7453376399873705295892) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1237127) (lf 1116978478823964700) (lf 7453340374375221149722) (lf 1237127)) (node (lf 128104447402121) (lf 7527109346167288709164) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535388921869) (lf 1130514566271811592) (lf 44535388921869) (lf 44535388921869)) (node (lf 202317723713616) (lf 6493947543058389352456) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 11879456909) (lf 954868679756480523) (lf 7969849215037097885734) (lf 11879456909)) (node (lf 7449468967) (lf 1080962874132316212) (lf 7449468967) (lf 7449468967)) (node (lf 981901281160872082) (lf 1103489670912180246) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2007261) (lf 8191264170624869285896) (lf 2007261) (lf 2007261))) (node (node (lf 85232590831888008332066826) (lf 1035947770391609434) (lf 1044957171152568368) (lf 85232590831888008332066826)) (node (lf 417831) (lf 1008911876090413120) (lf 417831) (lf 417831)) (node (lf 14832804045) (lf 138004279902246) (lf 14832804045) (lf 14832804045)) (node (lf 3162411) (lf 7453277316283856453644) (lf 3162411) (lf 3162411))) (node (node (lf 15101075601) (lf 8855473069064303984668) (lf 15101075601) (lf 15101075601)) (node (lf 13624713411) (lf 16107044950) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 1103512763743715396) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490145) (lf 7305658333195195957270) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548883) (lf 3539313) (lf 7969849206241004863510) (lf 548883)) (node (lf 88253503491431971867082756) (lf 7084387486198430908456) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5839052867) (lf 131956428636256) (lf 5839052867) (lf 5839052867)) (node (lf 61030076604459) (lf 1103500669920936016) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000833945388945089052676) (lf 837764098019508268) (lf 7969741127546529169444) (lf 81000833945388945089052676)) (node (lf 129204361732267) (lf 8634058105779951190060) (lf 129204361732267) (lf 129204361732267)) (node (lf 121509793800333) (lf 1130494775330652172) (lf 121509793800333) (lf 121509793800333)) (node (lf 811091) (lf 7453232278088559411208) (lf 811091) (lf 811091))) (node (node (lf 12013756563) (lf 13691314252) (lf 8191291208715307974694) (lf 12013756563)) (node (lf 91882494582086001678942224) (lf 864793388808405050) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12617996333166656897094) (lf 1130512368456482842) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 3211529) (lf 7305577262904345001996) (lf 3211529) (lf 3211529))) (node (node (lf 1279038238836817932) (lf 16107233392) (lf 1044953873557159998) (lf 1279038238836817932)) (node (lf 1414164371814629418) (lf 981896874993303628) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15034212510) (lf 1130507971886301232) (lf 15034212510) (lf 15034212510)) (node (lf 3391803) (lf 7969903243938975268876) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597587) (lf 3441021) (lf 1044946174291296278) (lf 1597587)) (node (lf 6912532515) (lf 8265096200508301541416) (lf 6912532515) (lf 6912532515)) (node (lf 5436399625) (lf 138000521404464) (lf 5436399625) (lf 5436399625)) (node (lf 16175177963) (lf 134706148212846) (lf 16175177963) (lf 16175177963))) (node (node (lf 253969) (lf 918833289358835764) (lf 7453367401470543560740) (lf 253969)) (node (lf 26941055082509) (lf 9150422829054728552500) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 1130525561656688652) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 7453277314084833198088) (lf 1859795) (lf 1859795))) (node (node (lf 14295670933) (lf 1035944471588290644) (lf 7674728333653995716650) (lf 14295670933)) (node (lf 132504104607913) (lf 12482953274) (lf 132504104607913) (lf 132504104607913)) (node (lf 16711950553) (lf 1130511269615927332) (lf 16711950553) (lf 16711950553)) (node (lf 3227925) (lf 7010456379322219577356) (lf 3227925) (lf 3227925))) (node (node (lf 6375596055) (lf 8264898035527627112476) (lf 8191291226307494019142) (lf 6375596055)) (node (lf 4362592287) (lf 1053958868151484500) (lf 4362592287) (lf 4362592287)) (node (lf 1859683) (lf 1103512762401538096) (lf 1859683) (lf 1859683)) (node (lf 3260747) (lf 8191102047635353419796) (lf 3260747) (lf 3260747)))) (node (node (node (lf 10000375941) (lf 954848892238331932) (lf 7010528444612839030810) (lf 10000375941)) (node (lf 3288670247) (lf 128654135607336) (lf 3288670247) (lf 3288670247)) (node (lf 99740291233317385788735498) (lf 1103475376321282056) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192090855) (lf 6124994647185017716744) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1433735) (lf 102260353220619) (lf 1044928583178731558) (lf 1433735)) (node (lf 1062946280693907596) (lf 954862082821095476) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 131956429430928) (lf 1103496267847827476) (lf 131956429430928) (lf 131956429430928)) (node (lf 1121531563521933528) (lf 7969876220142187741192) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1777813) (lf 128651921014870) (lf 7305793455477668479024) (lf 1777813)) (node (lf 12550824099) (lf 9150639005135377612858) (lf 12550824099) (lf 12550824099)) (node (lf 9224371956933029675210) (lf 1103489671985922086) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522845) (lf 8191102043237306908684) (lf 3522845) (lf 3522845))) (node (node (lf 1581215) (lf 8634031075386093895708) (lf 1581215) (lf 1581215)) (node (lf 12953575601) (lf 9150639019429028773972) (lf 12953575601) (lf 12953575601)) (node (lf 131407277777123) (lf 1103512763341062206) (lf 131407277777123) (lf 131407277777123)) (node (lf 3473751) (lf 8781587009179482718228) (lf 3473751) (lf 3473751)))) (node (node (node (lf 2751602697) (lf 837761893560287243) (lf 7453367395972985421850) (lf 2751602697)) (node (lf 128104984289417) (lf 8633913990591875072044) (lf 128104984289417) (lf 128104984289417)) (node (lf 1495239061920104460) (lf 1103500665089097736) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132507192107217) (lf 1044919785072312328) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14026940553) (lf 981890277923356683) (lf 7305793449980110340134) (lf 14026940553)) (node (lf 12819243183) (lf 8634058110177997701172) (lf 12819243183) (lf 12819243183)) (node (lf 12544308436063486623764) (lf 1103492969447112726) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 25636487262) (lf 1044949471886704648) (lf 25636487262) (lf 25636487262))) (node (node (lf 87421711769747) (lf 1053962168901124186) (lf 7674728344649111994430) (lf 87421711769747)) (node (lf 319511) (lf 8634058116775067467840) (lf 319511) (lf 319511)) (node (lf 1826911) (lf 855777395541000234) (lf 1826911) (lf 1826911)) (node (lf 3309867) (lf 7305766414088694906892) (lf 3309867) (lf 3309867))) (node (node (lf 2885984291) (lf 7822194198753371848744) (lf 2885984291) (lf 2885984291)) (node (lf 14161600707) (lf 1080992560946430038) (lf 14161600707) (lf 14161600707)) (node (lf 8781695141208057757862) (lf 1130517868967493702) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3457383) (lf 1044926383081701398) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1138821) (lf 3473779) (lf 7305793441184017317910) (lf 1138821)) (node (lf 99517413499043) (lf 8486340035802906968104) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630151012419) (lf 9150639026026098540640) (lf 56630151012419) (lf 56630151012419)) (node (lf 1630363545428901930) (lf 134705745363024) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 95118293082253) (lf 981879282806915083) (lf 7969759141945038684196) (lf 95118293082253)) (node (lf 102816082649251) (lf 128654404042796) (lf 102816082649251) (lf 102816082649251)) (node (lf 8707800064226900869260) (lf 1103486371706159116) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023669) (lf 1044926382142177288) (lf 2023669) (lf 2023669))) (node (node (lf 46732801187861) (lf 1080976070084001868) (lf 8781623047872106397734) (lf 46732801187861)) (node (lf 106114751783085) (lf 8855301948771138011194) (lf 106114751783085) (lf 106114751783085)) (node (lf 5973401685) (lf 1130517866014703642) (lf 5973401685) (lf 5973401685)) (node (lf 3178765) (lf 8191020978444014092300) (lf 3178765) (lf 3178765))) (node (node (lf 14832345243) (lf 16644104312) (lf 7969885260326791331908) (lf 14832345243)) (node (lf 105015911276715) (lf 9150566957436944203852) (lf 105015911276715) (lf 105015911276715)) (node (lf 1585320401457315920) (lf 1130512369932877872) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3350935) (lf 7969930265536739541004) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3359103) (lf 8191327228716233981974) (lf 872488965)) (node (lf 127004935774371) (lf 1008898681950879784) (lf 127004935774371) (lf 127004935774371)) (node (lf 5973254153) (lf 138004682154094) (lf 5973254153) (lf 5973254153)) (node (lf 16175177901) (lf 6051162634893771505672) (lf 16175177901) (lf 16175177901))) (node (node (lf 253963) (lf 981883680853491723) (lf 7674755351953225105444) (lf 253963)) (node (lf 1351106279510409228) (lf 8043645206227906461748) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6510223437) (lf 1130485979774369812) (lf 6510223437) (lf 6510223437)) (node (lf 2007157) (lf 1044931879700398088) (lf 2007157) (lf 2007157))) (node (node (lf 7822230220957683957892) (lf 1117009263874179083) (lf 7674755355251759988778) (lf 7822230220957683957892)) (node (lf 8855301943827497320616) (lf 8634058113476532584506) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 52232909840411) (lf 1130514568150859812) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227927) (lf 8191048000041778364428) (lf 3227927) (lf 3227927))) (node (node (lf 1302679) (lf 8043591149838238384156) (lf 1044953874094030918) (lf 1302679)) (node (lf 516127) (lf 8634058127770183745620) (lf 516127) (lf 516127)) (node (lf 15504007363) (lf 1103490773108179006) (lf 15504007363) (lf 15504007363)) (node (lf 3457357) (lf 8191120062033862934548) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221666949) (lf 1008892087498440732) (lf 7674611231267590848538) (lf 13221666949)) (node (lf 26940786647049) (lf 8855473075661373751336) (lf 26940786647049) (lf 26940786647049)) (node (lf 129207314768067) (lf 855758703843328008) (lf 129207314768067) (lf 129207314768067)) (node (lf 131957436268774) (lf 7305586267904576503816) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1140957193) (lf 12483354682) (lf 7674638259462424887334) (lf 1140957193)) (node (lf 3288719403) (lf 8486457135990288580660) (lf 3288719403) (lf 3288719403)) (node (lf 5704933443) (lf 1103512760522489876) (lf 5704933443) (lf 5704933443)) (node (lf 136905574121688) (lf 7453376393276635529224) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 1269787) (lf 131948912230411) (lf 7453376415266868084784) (lf 1269787)) (node (lf 3557187605) (lf 8855355995265201438784) (lf 3557187605) (lf 3557187605)) (node (lf 9224371956382669815962) (lf 909818392046288934) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227941) (lf 7305676342096147333132) (lf 3227941) (lf 3227941))) (node (node (lf 1581213) (lf 1116978477548617756) (lf 1581213) (lf 1581213)) (node (lf 5033730115) (lf 1080983764853276758) (lf 5033730115) (lf 5033730115)) (node (lf 131407277777095) (lf 1130514570298343492) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440987) (lf 8781650059574266019860) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1138699) (lf 11274616843) (lf 7969903251635556663322) (lf 1138699)) (node (lf 1044928033423917192) (lf 112161729380396) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 121510062301387) (lf 134705744773128) (lf 121510062301387) (lf 121510062301387)) (node (lf 132507191877809) (lf 7231862342004387381256) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1204243) (lf 1035933476472012864) (lf 1044942876830105638) (lf 1204243)) (node (lf 16040452267) (lf 9150593965840568942644) (lf 16040452267) (lf 16040452267)) (node (lf 121510599237829) (lf 1103500666028621846) (lf 121510599237829) (lf 121510599237829)) (node (lf 3187075) (lf 8781623031379431981064) (lf 3187075) (lf 3187075))) (node (node (lf 120409073885339) (lf 15033491552) (lf 7453376422963449479230) (lf 120409073885339)) (node (lf 434217) (lf 8634085138372831739968) (lf 434217) (lf 434217)) (node (lf 53332690001951) (lf 1103490771766001706) (lf 53332690001951) (lf 53332690001951)) (node (lf 3522861) (lf 8191210129628363997196) (lf 3522861) (lf 3522861))) (node (node (lf 11208532131) (lf 94569274638376) (lf 11208532131) (lf 11208532131)) (node (lf 8338874188302428700867) (lf 8855446081551400173658) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136905372803303) (lf 1130525565549002822) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457387) (lf 7969759134248457289750) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1138823) (lf 3424633) (lf 1044942875756363798) (lf 1138823)) (node (lf 99517413499013) (lf 8265006128515753967656) (lf 99517413499013) (lf 99517413499013)) (node (lf 126457193447558) (lf 136354877866086) (lf 126457193447558) (lf 126457193447558)) (node (lf 131407411962059) (lf 1103503968992739416) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 112711552835717) (lf 11543863340) (lf 7969786163542802956324) (lf 112711552835717)) (node (lf 8633859947400709554314) (lf 8855473077860397006892) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436465227) (lf 1130512367516958732) (lf 5436465227) (lf 5436465227)) (node (lf 2007219) (lf 7305676339897124077576) (lf 2007219) (lf 2007219))) (node (node (lf 12147925139) (lf 116557561380948) (lf 7969786166841337839658) (lf 12147925139)) (node (lf 132504104607919) (lf 112162668904506) (lf 132504104607919) (lf 132504104607919)) (node (lf 8120901719) (lf 1130534358689366042) (lf 8120901719) (lf 8120901719)) (node (lf 3326221) (lf 7010438364923710062604) (lf 3326221) (lf 3326221))) (node (node (lf 14832345229) (lf 1053968765702455398) (lf 8191291225207982391364) (lf 14832345229)) (node (lf 1126004372998078618) (lf 128656551526476) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025212113) (lf 1103496269726875696) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162439) (lf 6272568606372032331796) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409392645) (lf 3473791) (lf 6272640667264605274138) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 119858042454056) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663051) (lf 1130484879457419272) (lf 1663051) (lf 1663051)) (node (lf 62129856929895) (lf 7305541231908302716936) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 81605370723245044590002182) (lf 1035926879402246196) (lf 7969930278730879074340) (lf 81605370723245044590002182)) (node (lf 130303739125925) (lf 8633941016587685855284) (lf 130303739125925) (lf 130303739125925)) (node (lf 101553901350691461298487312) (lf 1130496974890811412) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2040053) (lf 7453340364479616499720) (lf 2040053) (lf 2040053))) (node (node (lf 86871553228934) (lf 119856096297046) (lf 8781559999676346351658) (lf 86871553228934)) (node (lf 8855301943827363070096) (lf 8634085135074296856634) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1558297154224209946) (lf 1130525563267301412) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244315) (lf 7453223273088327909388) (lf 3244315) (lf 3244315))) (node (node (lf 12819095707) (lf 9150395794262824747036) (lf 8191327260602071187536) (lf 12819095707)) (node (lf 105565935583406) (lf 9150593983432754987092) (lf 105565935583406) (lf 105565935583406)) (node (lf 1892455) (lf 1130514569895690302) (lf 1892455) (lf 1892455)) (node (lf 3342673) (lf 7453340371076686266388) (lf 3342673) (lf 3342673)))) (node (node (node (lf 188423) (lf 1035913685262712860) (lf 7674638252865355120666) (lf 188423)) (node (lf 92919941079177) (lf 98967589650476) (lf 92919941079177) (lf 92919941079177)) (node (lf 8634058123378647646346) (lf 1130511267736879112) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131957436235950) (lf 8191029983444245594120) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 5435957257) (lf 1053944576715079738) (lf 7231979452087373643814) (lf 5435957257)) (node (lf 3154468903) (lf 981883680853770292) (lf 3154468903) (lf 3154468903)) (node (lf 14295916739) (lf 1130494776001740822) (lf 14295916739) (lf 14295916739)) (node (lf 3113076) (lf 1044943974328483848) (lf 3113076) (lf 3113076))) (node (node (lf 50031738724379) (lf 1008926172627337306) (lf 8781560002974881234992) (lf 50031738724379)) (node (lf 134152566751396) (lf 8265096213702441074752) (lf 134152566751396) (lf 134152566751396)) (node (lf 14832853149) (lf 1130517866820010022) (lf 14832853149) (lf 14832853149)) (node (lf 3227943) (lf 8191120057635816423436) (lf 3227943) (lf 3227943))) (node (node (lf 15101075613) (lf 126454307012636) (lf 15101075613) (lf 15101075613)) (node (lf 5570650179) (lf 1080987063388209238) (lf 5570650179) (lf 5570650179)) (node (lf 128108608413863) (lf 1103503967650562116) (lf 128108608413863) (lf 128108608413863)) (node (lf 3318163) (lf 7453223278585886048278) (lf 3318163) (lf 3318163)))) (node (node (node (lf 614411) (lf 1053934680841994280) (lf 8191291202118238208026) (lf 614411)) (node (lf 32438613270563) (lf 9150539918246993887276) (lf 32438613270563) (lf 32438613270563)) (node (lf 112713566560397) (lf 1103463281961631756) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789224625) (lf 7969732104954111623176) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3422773267) (lf 1116998269764829248) (lf 8191246172719034187814) (lf 3422773267)) (node (lf 1450033) (lf 136351522422836) (lf 1450033) (lf 1450033)) (node (lf 9002984002601856041108) (lf 1130534358420930582) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3252619) (lf 5534689831825006821388) (lf 3252619) (lf 3252619))) (node (node (lf 8043492070650799079562) (lf 1035951068926492768) (lf 8781541996272953114686) (lf 8043492070650799079562)) (node (lf 991273) (lf 131954281152576) (lf 991273) (lf 991273)) (node (lf 6376087639) (lf 1103496269324222506) (lf 6376087639) (lf 6376087639)) (node (lf 3260721) (lf 7674728317161321299980) (lf 3260721) (lf 3260721))) (node (node (lf 11476983971) (lf 7084360464600666636328) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289283) (lf 131956025983066) (lf 117111747289283) (lf 117111747289283)) (node (lf 136355549880550) (lf 1130534361642156102) (lf 136355549880550) (lf 136355549880550)) (node (lf 3244399) (lf 7969786155846221561878) (lf 3244399) (lf 3244399)))))) (node (node (node (node (node (lf 286727) (lf 3457393) (lf 7305766419586253045782) (lf 286727)) (node (lf 8338730055520019054755) (lf 8486313014205142695976) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 116561454579844) (lf 9150639022727563657306) (lf 116561454579844) (lf 116561454579844)) (node (lf 136355549880488) (lf 138004280197194) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 1155085) (lf 1116985074618007563) (lf 6494001601647080685604) (lf 1155085)) (node (lf 90068884532267569981440010) (lf 1116987273641639980) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724033677) (lf 1103472078054785036) (lf 114912724033677) (lf 114912724033677)) (node (lf 1085497268139327664) (lf 7010510420318724866056) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10403111059) (lf 981896874993221643) (lf 1044946175365038118) (lf 10403111059)) (node (lf 62126769446929) (lf 9150639001836842729524) (lf 62126769446929) (lf 62126769446929)) (node (lf 52232775720983) (lf 1130500273828397082) (lf 52232775720983) (lf 52232775720983)) (node (lf 3482023) (lf 6493920523659648335884) (lf 3482023) (lf 3482023))) (node (node (lf 15944730714125) (lf 15436144742) (lf 1044949475510583358) (lf 15944730714125)) (node (lf 1531963) (lf 9150639008433912496192) (lf 1531963) (lf 1531963)) (node (lf 15034212570) (lf 134705745051690) (lf 15034212570) (lf 15034212570)) (node (lf 3277113) (lf 8191246158425383026700) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1335435) (lf 3375485) (lf 1044943975268007958) (lf 1335435)) (node (lf 810742502000967812) (lf 112161460944936) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5973270597) (lf 9150639029324633423974) (lf 5973270597) (lf 5973270597)) (node (lf 9224444023324234301610) (lf 138004280361054) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7527046286980976582794) (lf 864790093561856052) (lf 7674701308757696561188) (lf 7527046286980976582794)) (node (lf 26941055131685) (lf 8043618184630142189620) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 1130517865075179532) (lf 6375989323) (lf 6375989323)) (node (lf 2056419) (lf 7010555456314998652936) (lf 2056419) (lf 2056419))) (node (node (lf 14295474325) (lf 14228185172) (lf 1044939578563608618) (lf 14295474325)) (node (lf 132504104607917) (lf 8855392020763685584954) (lf 132504104607917) (lf 132504104607917)) (node (lf 136904298930389) (lf 1130500274499485732) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326223) (lf 8781325796003048243212) (lf 3326223) (lf 3326223))) (node (node (lf 4228112411) (lf 1080992560946429963) (lf 1071984267817238596) (lf 4228112411)) (node (lf 4362592315) (lf 981901273039814740) (lf 4362592315) (lf 4362592315)) (node (lf 15101305041) (lf 1130525564072607792) (lf 15101305041) (lf 15101305041)) (node (lf 3162443) (lf 7010510426915794632724) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9463472261) (lf 918820090991050763) (lf 7453232287984164061210) (lf 9463472261)) (node (lf 26940786663461) (lf 8634085125178692206632) (lf 26940786663461) (lf 26940786663461)) (node (lf 99739700883462732043010058) (lf 1130493675550572552) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449960551) (lf 7305577260705321746440) (lf 7449960551) (lf 7449960551))) (node (node (lf 1302667) (lf 864793387331960843) (lf 7010528451209908797478) (lf 1302667)) (node (lf 130303739076749) (lf 8486421107193269551156) (lf 130303739076749) (lf 130303739076749)) (node (lf 123159329734800) (lf 1103490770289606676) (lf 123159329734800) (lf 123159329734800)) (node (lf 2039929) (lf 7305793433487435923464) (lf 2039929) (lf 2039929))) (node (node (lf 1777815) (lf 126452897726550) (lf 7674701315354766327856) (lf 1777815)) (node (lf 12550840499) (lf 8634112156672061128762) (lf 12550840499) (lf 12550840499)) (node (lf 121510733373595) (lf 1103478676869480486) (lf 121510733373595) (lf 121510733373595)) (node (lf 3440925) (lf 7231871351402665394188) (lf 3440925) (lf 3440925))) (node (node (lf 1302685) (lf 105563585773596) (lf 1302685) (lf 1302685)) (node (lf 1581121) (lf 8634112170965712289876) (lf 1581121) (lf 1581121)) (node (lf 1612349146651181094) (lf 999903578733396030) (lf 1612349146651181094) (lf 1612349146651181094)) (node (lf 3359063) (lf 7674755343157132083220) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1368199) (lf 774711497837576203) (lf 7674701303260138422298) (lf 1368199)) (node (lf 97318121808009) (lf 8043618180232095678508) (lf 97318121808009) (lf 97318121808009)) (node (lf 42336231399437) (lf 936823497136144392) (lf 42336231399437) (lf 42336231399437)) (node (lf 202317723713584) (lf 7305604282303086018568) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 14026940557) (lf 105562176667712) (lf 8191210143922015158310) (lf 14026940557)) (node (lf 7449600047) (lf 1116991671688151092) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 1130511268676403222) (lf 1744981) (lf 1744981)) (node (lf 1941725) (lf 8781559980984648679432) (lf 1941725) (lf 1941725))) (node (node (lf 85232590957989897477251082) (lf 1053962166686400519) (lf 1071984266475061296) (lf 85232590957989897477251082)) (node (lf 417815) (lf 12885606464) (lf 417815) (lf 417815)) (node (lf 14832803997) (lf 1103512761730449446) (lf 14832803997) (lf 14832803997)) (node (lf 3195179) (lf 7674638245168773726220) (lf 3195179) (lf 3195179))) (node (node (lf 1008911880251736208) (lf 9150638988642703196188) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 14161584323) (lf 16643981398) (lf 14161584323) (lf 14161584323)) (node (lf 135805189808295) (lf 1130534361507938372) (lf 135805189808295) (lf 135805189808295)) (node (lf 3514795) (lf 7453232285785140805654) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548899) (lf 3359091) (lf 8191210135125922136086) (lf 548899)) (node (lf 10773132748219717271556) (lf 837761895439482920) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 5839118407) (lf 136354475212896) (lf 5839118407) (lf 5839118407)) (node (lf 58830516477995) (lf 1130522267685158992) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 81000834017446539126980612) (lf 918828887084204043) (lf 1044926384021225508) (lf 81000834017446539126980612)) (node (lf 102815948431523) (lf 123156845821996) (lf 102815948431523) (lf 102815948431523)) (node (lf 130305886822541) (lf 765688910319009804) (lf 130305886822541) (lf 130305886822541)) (node (lf 811059) (lf 7674593206973476683784) (lf 811059) (lf 811059))) (node (node (lf 14161240211) (lf 13690830859) (lf 1044949473899970598) (lf 14161240211)) (node (lf 91882494649641645491191824) (lf 8043645209526441345082) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12617996333166656897046) (lf 909811794976522266) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3227913) (lf 7453151215494289850380) (lf 3227913) (lf 3227913))) (node (node (lf 156132597465100) (lf 16107044875) (lf 8781623061066245931070) (lf 156132597465100)) (node (lf 1414164371814629402) (lf 1035940071327055948) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14967062686) (lf 1103489672657010736) (lf 14967062686) (lf 14967062686)) (node (lf 3473723) (lf 8191264172823892541452) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597603) (lf 3473789) (lf 7969930271034297679894) (lf 1597603)) (node (lf 6912598055) (lf 116559507521576) (lf 6912598055) (lf 6912598055)) (node (lf 5973270537) (lf 138001460928574) (lf 5973270537) (lf 5973270537)) (node (lf 15906726093) (lf 138004683096174) (lf 15906726093) (lf 15906726093))) (node (node (lf 385041) (lf 954862082686615563) (lf 7453376408669798318116) (lf 385041)) (node (lf 1351106279510458404) (lf 7527136372163099492404) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449862223) (lf 134705744805900) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 7674638242969750470664) (lf 1859763) (lf 1859763))) (node (node (lf 99516339626117) (lf 1053958868151468043) (lf 7453376411968333201450) (lf 99516339626117)) (node (lf 132503030800529) (lf 8265123232001670463546) (lf 132503030800529) (lf 132503030800529)) (node (lf 136354476007636) (lf 1103490771363348516) (lf 136354476007636) (lf 136354476007636)) (node (lf 3293461) (lf 7305604284502109274124) (lf 3293461) (lf 3293461))) (node (node (lf 6375858207) (lf 92369446043676) (lf 1044949476047454278) (lf 6375858207)) (node (lf 4228341791) (lf 1117009263874195540) (lf 4228341791) (lf 4228341791)) (node (lf 7181492323) (lf 1130534360165761072) (lf 7181492323) (lf 7181492323)) (node (lf 3342667) (lf 1044926382947483668) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074117765) (lf 85767678558219) (lf 7231889373497756303386) (lf 11074117765)) (node (lf 26940786663433) (lf 131952670539816) (lf 26940786663433) (lf 26940786663433)) (node (lf 120410282221763) (lf 1130496974085505032) (lf 120410282221763) (lf 120410282221763)) (node (lf 132507192090799) (lf 6493929528659879837704) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1433759) (lf 981886982408585274) (lf 7231916401692590342182) (lf 1433759)) (node (lf 1062944631225090188) (lf 8043735278220454035508) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728595) (lf 1103500665894404116) (lf 1728595) (lf 1728595)) (node (lf 136905708437736) (lf 8191237149027105013768) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 14563844233) (lf 128649974693899) (lf 7453367408067613327408) (lf 14563844233)) (node (lf 12550824083) (lf 9150666026733141884986) (lf 12550824083) (lf 12550824083)) (node (lf 9224371956933029675162) (lf 1130511269750145062) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522847) (lf 1044926382410612748) (lf 3522847) (lf 3522847))) (node (node (lf 1843359) (lf 1008892084881113116) (lf 1843359) (lf 1843359)) (node (lf 12953567408) (lf 9150666041026793046100) (lf 12953567408) (lf 12953567408)) (node (lf 128108608643271) (lf 1130534361105285182) (lf 128108608643271) (lf 128108608643271)) (node (lf 3490135) (lf 8191327227616722354196) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9740061023700435124228) (lf 864783491727163403) (lf 7453376403172240179226) (lf 9740061023700435124228)) (node (lf 792726454291169416) (lf 105564659515436) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1495237412451287052) (lf 1130522262853320712) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507192107185) (lf 8781343808202534502408) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1450129) (lf 1008911876090232843) (lf 7453367402570055188518) (lf 1450129)) (node (lf 16040468655) (lf 9150566944242804670516) (lf 16040468655) (lf 16040468655)) (node (lf 12544308434414017740820) (lf 1130514567211335702) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 25636487230) (lf 8781587002582412951560) (lf 25636487230) (lf 25636487230))) (node (node (lf 102815008792731) (lf 1080983764853276683) (lf 7969876249829001691198) (lf 102815008792731)) (node (lf 4228276263) (lf 9150566950839874437184) (lf 4228276263) (lf 4228276263)) (node (lf 53332690034775) (lf 1130507971483648042) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375405) (lf 7453340366678639755276) (lf 3375405) (lf 3375405))) (node (node (lf 2886000675) (lf 774711500656181288) (lf 2886000675) (lf 2886000675)) (node (lf 15235342531) (lf 1117021358502264918) (lf 15235342531) (lf 15235342531)) (node (lf 9076843046387410583718) (lf 1103500669249847366) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359083) (lf 6494019608349008805910) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 7453367393773962166294) (lf 1204357)) (node (lf 99517413531813) (lf 8633913988392851816488) (lf 99517413531813) (lf 99517413531813)) (node (lf 56630687948871) (lf 9150666047623862812768) (lf 56630687948871) (lf 56630687948871)) (node (lf 1630361895557480490) (lf 138004280246352) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 112710479126669) (lf 981879286095626284) (lf 7010555471708161441828) (lf 112710479126669)) (node (lf 129205167055019) (lf 131952938975276) (lf 129205167055019) (lf 129205167055019)) (node (lf 8707854109071898132620) (lf 1130507969470382092) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056437) (lf 8781397851398063046664) (lf 2056437) (lf 2056437))) (node (node (lf 10182836931262867980292) (lf 1117004867103031372) (lf 1044957170481479718) (lf 10182836931262867980292)) (node (lf 132503030849709) (lf 9150449853951027707962) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526426882133) (lf 1130522264061280282) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195149) (lf 1044916486805815308) (lf 3195149) (lf 3195149))) (node (node (lf 86322065875085) (lf 16643981323) (lf 1044943978355015748) (lf 86322065875085)) (node (lf 105015911276699) (lf 123158993305676) (lf 105015911276699) (lf 105015911276699)) (node (lf 193520556818520) (lf 909823889604427824) (lf 193520556818520) (lf 193520556818520)) (node (lf 3522881) (lf 1044953870201716748) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409359877) (lf 3383707) (lf 1044953870872805398) (lf 1409359877)) (node (lf 127005338443943) (lf 11274993704) (lf 127005338443943) (lf 127005338443943)) (node (lf 5973352457) (lf 1103458883646619656) (lf 5973352457) (lf 5973352457)) (node (lf 15906480301) (lf 6124949611188743929864) (lf 15906480301) (lf 15906480301))) (node (node (lf 385035) (lf 1008905281637974068) (lf 7969903257133114802212) (lf 385035)) (node (lf 97318390292645) (lf 8265006135112823734324) (lf 97318390292645) (lf 97318390292645)) (node (lf 7583965261) (lf 1130488178797658132) (lf 7583965261) (lf 7583965261)) (node (lf 991349) (lf 8781442887394336833544) (lf 991349) (lf 991349))) (node (node (lf 1237015) (lf 1117009265149542484) (lf 7969903260431649685546) (lf 1237015)) (node (lf 8855234388183685070992) (lf 8855419042361449857082) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 50033349713947) (lf 1103496268921569316) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277079) (lf 8781343810401557757964) (lf 3277079) (lf 3277079))) (node (node (lf 1564831) (lf 98966515908636) (lf 8781623065464292442182) (lf 1564831)) (node (lf 106115691405487) (lf 9150566961834990714964) (lf 106115691405487) (lf 106115691405487)) (node (lf 15504007331) (lf 1130512370872401982) (lf 15504007331) (lf 15504007331)) (node (lf 3490125) (lf 7453277320681902964756) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221798021) (lf 1008892084880637963) (lf 8191120065332397817882) (lf 13221798021)) (node (lf 2751766537) (lf 8855491090059883266088) (lf 2751766537) (lf 2751766537)) (node (lf 981896882577490058) (lf 1103486371437723656) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1080995317913796782) (lf 7453160220494521352200) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 3288473613) (lf 12482723851) (lf 7969786164642314584102) (lf 3288473613)) (node (lf 3288719399) (lf 8634031088580233429044) (lf 3288719399) (lf 3288719399)) (node (lf 6107619411) (lf 1130534358286712852) (lf 6107619411) (lf 6107619411)) (node (lf 2056427) (lf 7674737322161552801800) (lf 2056427) (lf 2056427))) (node (node (lf 32437673631771) (lf 136348502523990) (lf 7674737344151785357360) (lf 32437673631771)) (node (lf 3557072917) (lf 9150503900445091135552) (lf 3557072917) (lf 3557072917)) (node (lf 15101305051) (lf 1103492970520854566) (lf 15101305051) (lf 15101305051)) (node (lf 3309861) (lf 7453250294686092181516) (lf 3309861) (lf 3309861))) (node (node (lf 1843357) (lf 119857237147676) (lf 1843357) (lf 1843357)) (node (lf 5033746499) (lf 1117012562409111638) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777063) (lf 1103496271069052996) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473755) (lf 7010456384819777716246) (lf 3473755) (lf 3473755)))) (node (node (node (lf 106507) (lf 11275427880) (lf 1044946174559731738) (lf 106507)) (node (lf 1044931881915957384) (lf 954857684774584364) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 130306155323595) (lf 138004279656456) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057856721) (lf 7305649318299359805448) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1543675923) (lf 1053947873035026439) (lf 7453376409769309945894) (lf 1543675923)) (node (lf 12819226791) (lf 126455917625396) (lf 12819226791) (lf 12819226791)) (node (lf 121510330671253) (lf 1130522263792844822) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195139) (lf 1044957168468213768) (lf 3195139) (lf 3195139))) (node (node (lf 120409073901723) (lf 15033171979) (lf 7674737351848366751806) (lf 120409073901723)) (node (lf 991285) (lf 9150593972437638709312) (lf 991285) (lf 991285)) (node (lf 6510338127) (lf 1130512369530224682) (lf 6510338127) (lf 6510338127)) (node (lf 3178801) (lf 1044939576550342668) (lf 3178801) (lf 3178801))) (node (node (lf 11476967587) (lf 8486276985408123666472) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 9150593986731289870426) (lf 1613893) (lf 1613893)) (node (lf 132506789404841) (lf 134705745281094) (lf 132506789404841) (lf 132506789404841)) (node (lf 3506539) (lf 8191120063133374562326) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 7453376400973216923670) (lf 1204359)) (node (lf 6641602578041397330052) (lf 105564391079976) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 126457193447558) (lf 131957099724906) (lf 126457193447558) (lf 126457193447558)) (node (lf 131407411765419) (lf 1130525566756962392) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 112711552966797) (lf 1035922481624170540) (lf 8191147092427720228900) (lf 112711552966797)) (node (lf 8633913991695816810634) (lf 9150620983040286703660) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5436465223) (lf 909804098395127820) (lf 5436465223) (lf 5436465223)) (node (lf 2056439) (lf 7453250292487068925960) (lf 2056439) (lf 2056439))) (node (node (lf 14295408787) (lf 981901273039798283) (lf 7231979454286396899370) (lf 14295408787)) (node (lf 106114751766697) (lf 8486421110491804434490) (lf 106114751766697) (lf 106114751766697)) (node (lf 6510288981) (lf 1103473179177041956) (lf 6510288981) (lf 6510288981)) (node (lf 3162383) (lf 7231799293808627335180) (lf 3162383) (lf 3162383))) (node (node (lf 121506572181645) (lf 1080990363466727526) (lf 1044949475913236548) (lf 121506572181645)) (node (lf 1126004372998013082) (lf 131955086458956) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123710025179345) (lf 1130517867491098672) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227975) (lf 7010438369321756573716) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483134469) (lf 3506559) (lf 6494001596149522546714) (lf 2483134469)) (node (lf 1035920284480454790) (lf 8486484150990983086120) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 50032947060803) (lf 1103464381204840456) (lf 50032947060803) (lf 50032947060803)) (node (lf 7584211051) (lf 7453115184498247565320) (lf 7584211051) (lf 7584211051))) (node (node (lf 1187979) (lf 1116991672695062580) (lf 8191327236412815376420) (lf 1187979)) (node (lf 130303739125901) (lf 8855301945472603127860) (lf 130303739125901) (lf 130303739125901)) (node (lf 132506252353741) (lf 1130500273425743892) (lf 132506252353741) (lf 132506252353741)) (node (lf 2007253) (lf 7674701293364533772296) (lf 2007253) (lf 2007253))) (node (node (lf 1237141) (lf 123154362794070) (lf 7969930282029413957674) (lf 1237141)) (node (lf 1466419) (lf 126456320278586) (lf 1466419) (lf 1466419)) (node (lf 1558295504352788506) (lf 134705745002532) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277083) (lf 7674584201973245181964) (lf 3277083) (lf 3277083))) (node (node (lf 14966579355) (lf 102265050841116) (lf 1044953874765119568) (lf 14966579355)) (node (lf 105565935583390) (lf 126458065109076) (lf 105565935583390) (lf 105565935583390)) (node (lf 61029808365607) (lf 936853183950094398) (lf 61029808365607) (lf 61029808365607)) (node (lf 3375445) (lf 7674701299961603538964) (lf 3375445) (lf 3375445)))) (node (node (node (lf 319495) (lf 1053928081825431563) (lf 8191147086930162090010) (lf 319495)) (node (lf 128104447402149) (lf 8633886968994110799916) (lf 128104447402149) (lf 128104447402149)) (node (lf 1053962173196812426) (lf 1103490769484300296) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 131407344877742) (lf 1044917586049024008) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 5436219409) (lf 1080966172666970123) (lf 7305766428382346068006) (lf 5436219409)) (node (lf 4228243499) (lf 1008905279020646452) (lf 4228243499) (lf 4228243499)) (node (lf 14295916691) (lf 1130496975025029142) (lf 14295916691) (lf 14295916691)) (node (lf 2056429) (lf 8781541966586139164680) (lf 2056429) (lf 2056429))) (node (node (lf 32437673615379) (lf 14630838362) (lf 7969930285327948841008) (lf 32437673615379)) (node (lf 134152566751380) (lf 116561118134336) (lf 134152566751380) (lf 134152566751380)) (node (lf 15101305045) (lf 1103500667102363686) (lf 15101305045) (lf 15101305045)) (node (lf 3260711) (lf 1044928581433901068) (lf 3260711) (lf 3260711))) (node (node (lf 1581201) (lf 128653330300956) (lf 1581201) (lf 1581201)) (node (lf 6644392003) (lf 1117015860944044118) (lf 6644392003) (lf 6644392003)) (node (lf 131407143526599) (lf 1130525565414785092) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375457) (lf 8191093041535610290198) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1155211) (lf 1053934678895296523) (lf 1044949473094664218) (lf 1155211)) (node (lf 58827831877675) (lf 1008900880974135340) (lf 58827831877675) (lf 58827831877675)) (node (lf 121509793849485) (lf 1130484879725854732) (lf 121509793849485) (lf 121509793849485)) (node (lf 1085498367919587536) (lf 8191093033839028895752) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5570256915) (lf 1116998268757737483) (lf 1044943976341749798) (lf 5570256915)) (node (lf 62125695672361) (lf 8634112153373526245428) (lf 62125695672361) (lf 62125695672361)) (node (lf 9003002017000365523092) (lf 1130493676758532122) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3285391) (lf 5682263784414951669772) (lf 3285391) (lf 3285391))) (node (node (lf 8043618172539944263818) (lf 1053965465221333003) (lf 7674755366246876266558) (lf 8043618172539944263818)) (node (lf 4362510377) (lf 136352327729216) (lf 4362510377) (lf 4362510377)) (node (lf 6376087631) (lf 1130517867088445482) (lf 6376087631) (lf 6376087631)) (node (lf 3309873) (lf 7969876222341210996748) (lf 3309873) (lf 3309873))) (node (node (lf 12013854883) (lf 7822230227550390878248) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289221) (lf 136354072559706) (lf 117111747289221) (lf 117111747289221)) (node (lf 1117024664621465768) (lf 1103496271471706186) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3285391) (lf 8191147084731138834454) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 548871) (lf 3482023) (lf 7453340372176197894166) (lf 548871)) (node (lf 1351717) (lf 8633886966795087544360) (lf 1351717) (lf 1351717)) (node (lf 116561924366468) (lf 126458870415456) (lf 116561924366468) (lf 116561924366468)) (node (lf 1925227) (lf 1130534361910591562) (lf 1925227) (lf 1925227))) (node (node (lf 42334217805837) (lf 1116985075893731368) (lf 7305658340891777351716) (lf 42334217805837)) (node (lf 96218878664867) (lf 119858310889516) (lf 96218878664867) (lf 96218878664867)) (node (lf 121510062301325) (lf 1130493675819008012) (lf 121510062301325) (lf 121510062301325)) (node (lf 958563) (lf 7231871349203642138632) (lf 958563) (lf 958563))) (node (node (lf 12013723795) (lf 1008918473160097803) (lf 8781559997477323096102) (lf 12013723795)) (node (lf 91880723694654925561987088) (lf 9150666023434607001652) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 48934106488855) (lf 1130507970409906202) (lf 48934106488855) (lf 48934106488855)) (node (lf 3383707) (lf 7010429357724455305228) (lf 3383707) (lf 3383707))) (node (node (lf 156132597514260) (lf 15435874315) (lf 8781587032269226901566) (lf 156132597514260)) (node (lf 34638576050203) (lf 9150666030031676768320) (lf 34638576050203) (lf 34638576050203)) (node (lf 123160269373598) (lf 138004279935018) (lf 123160269373598) (lf 123160269373598)) (node (lf 3309881) (lf 8781541968785162420236) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1597579) (lf 3391869) (lf 7674755344256643710998) (lf 1597579)) (node (lf 810742502202318980) (lf 9150503887250951602216) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 4765294601) (lf 9150666050922397696102) (lf 4765294601) (lf 4765294601)) (node (lf 9224435015574619766954) (lf 1071978764957499486) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 7527046286980775231620) (lf 864790088797028363) (lf 7969849213937586257956) (lf 7527046286980775231620)) (node (lf 26941055131661) (lf 102266661453876) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 1103500665357533196) (lf 7449731147) (lf 7449731147)) (node (lf 2056403) (lf 7231916385199915925512) (lf 2056403) (lf 2056403))) (node (node (lf 12147925125) (lf 14227767307) (lf 8781505956480817807402) (lf 12147925125)) (node (lf 132503030833297) (lf 9150539925943575281722) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101272277) (lf 1130507971080994852) (lf 15101272277) (lf 15101272277)) (node (lf 3178773) (lf 6125012663782550487052) (lf 3178773) (lf 3178773))) (node (node (lf 6375596059) (lf 1117021359777448042) (lf 8781560015069509140550) (lf 6375596059)) (node (lf 4362592315) (lf 1008922871206690900) (lf 4362592315) (lf 4362592315)) (node (lf 15101272273) (lf 134705745100848) (lf 15101272273) (lf 15101272273)) (node (lf 3195211) (lf 7453232284685629177876) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074084997) (lf 918820095219302428) (lf 8191102050933888303130) (lf 11074084997)) (node (lf 2751782949) (lf 9150593959243499175976) (lf 2751782949) (lf 2751782949)) (node (lf 99740291179273090748661770) (lf 1103473177297993736) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449960527) (lf 7453151213295266594824) (lf 7449960527) (lf 7449960527))) (node (node (lf 1433739) (lf 918836587625283642) (lf 7453250308979743342630) (lf 1433739)) (node (lf 792728653582860428) (lf 8855355988668131672116) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 131955422757008) (lf 1103492969312894996) (lf 131955422757008) (lf 131955422757008)) (node (lf 206716307144792) (lf 7453367386077380771848) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 14563860617) (lf 126450683002891) (lf 7969849220534656024624) (lf 14563860617)) (node (lf 12148170915) (lf 8855473085556978401338) (lf 12148170915) (lf 12148170915)) (node (lf 122610245001371) (lf 1130500274633703462) (lf 122610245001371) (lf 122610245001371)) (node (lf 3473693) (lf 7453232280287582666764) (lf 3473693) (lf 3473693))) (node (node (lf 12953313437) (lf 9150503880653881835548) (lf 12953313437) (lf 12953313437)) (node (lf 4362592305) (lf 8855473099850629562452) (lf 4362592305) (lf 4362592305)) (node (lf 1612345298024710182) (lf 1130525565012131902) (lf 1612345298024710182) (lf 1612345298024710182)) (node (lf 3408215) (lf 7969903248337021779988) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1630343) (lf 774711504212951080) (lf 8191210137324945391642) (lf 1630343)) (node (lf 128104984289445) (lf 102266124582956) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535388872717) (lf 1103496267042521096) (lf 44535388872717) (lf 44535388872717)) (node (lf 202317723467824) (lf 7453178234893030866952) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1187977) (lf 105558888153099) (lf 1044939578295173158) (lf 1187977)) (node (lf 11879702699) (lf 8265123228703135580212) (lf 11879702699) (lf 11879702699)) (node (lf 48933972254741) (lf 1103490770423824406) (lf 48933972254741) (lf 48933972254741)) (node (lf 137455329968348) (lf 7969930263337716285448) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 85232590957988797898440714) (lf 1053962168632688730) (lf 7305793463174249873470) (lf 85232590957988797898440714)) (node (lf 516135) (lf 1116998268757917760) (lf 516135) (lf 516135)) (node (lf 14832738461) (lf 1130534359494672422) (lf 14832738461) (lf 14832738461)) (node (lf 3244331) (lf 7969786150348663422988) (lf 3244331) (lf 3244331))) (node (node (lf 1335331) (lf 6641602578033813061672) (lf 1335331) (lf 1335331)) (node (lf 15235326147) (lf 1053968763756265558) (lf 15235326147) (lf 15235326147)) (node (lf 9076870068535266394310) (lf 1130514570432561222) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408231) (lf 7969741119849947774998) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391859) (lf 1044939577221431318) (lf 77978150488493595035746308)) (node (lf 95119098552483) (lf 8043618178033072422952) (lf 95119098552483) (lf 95119098552483)) (node (lf 6912860231) (lf 9150621011627589025888) (lf 6912860231) (lf 6912860231)) (node (lf 1630363545429098570) (lf 1103503968455868496) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 81000834017453136196747268) (lf 954857688331354156) (lf 7010528450110397169700) (lf 81000834017453136196747268)) (node (lf 129204227498147) (lf 9150593961442522431532) (lf 129204227498147) (lf 129204227498147)) (node (lf 8707854109071898132676) (lf 1130496974353940492) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 679987) (lf 7969741112153366380552) (lf 679987) (lf 679987))) (node (node (lf 7748434236364146507923) (lf 1053954470104891403) (lf 8191327237512327004198) (lf 7748434236364146507923)) (node (lf 91882494649641645491159056) (lf 105565599039546) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1777753) (lf 1103492969715548186) (lf 1777753) (lf 1777753)) (node (lf 3260681) (lf 7674512144379207122956) (lf 3260681) (lf 3260681))) (node (node (lf 10537361557) (lf 16107266160) (lf 1071984267414585406) (lf 10537361557)) (node (lf 1414164371814563866) (lf 8265123241897275113548) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1843297) (lf 1130511270421233712) (lf 1843297) (lf 1843297)) (node (lf 3506491) (lf 1044946173620207628) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 8191291199919214952470) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 8634031081983163662376) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973352517) (lf 138002266234954) (lf 5973352517) (lf 5973352517)) (node (lf 15906726061) (lf 5460866824533992112136) (lf 15906726061) (lf 15906726061))) (node (node (lf 647185) (lf 98965106901044) (lf 7674737337554715590692) (lf 647185)) (node (lf 1351106279510458380) (lf 7822284277342989189172) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1712209) (lf 138004279689228) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 7969786148149640167432) (lf 1728691) (lf 1728691))) (node (node (lf 117110136348821) (lf 1053958870366240852) (lf 7674737340853250474026) (lf 117110136348821)) (node (lf 132504104607889) (lf 119859250413626) (lf 132504104607889) (lf 132504104607889)) (node (lf 1794139) (lf 1130512369127571492) (lf 1794139) (lf 1794139)) (node (lf 3162391) (lf 7453178237092054122508) (lf 3162391) (lf 3162391))) (node (node (lf 10551960982613777399830) (lf 8633832917002489233436) (lf 8781587036667273412678) (lf 10551960982613777399830)) (node (lf 516155) (lf 8265123246295321624660) (lf 516155) (lf 516155)) (node (lf 6913024067) (lf 882809988421550142) (lf 6913024067) (lf 6913024067)) (node (lf 3375437) (lf 6494019607249497178132) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13221601413) (lf 85771235803164) (lf 7305676349792728727578) (lf 13221601413)) (node (lf 2751782921) (lf 136350717116456) (lf 2751782921) (lf 2751782921)) (node (lf 129206375243971) (lf 1103478674856214536) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507192058031) (lf 7010438362724686807048) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 783713206245867654) (lf 981886979388424203) (lf 7305703377987562766374) (lf 783713206245867654)) (node (lf 1062946280693858444) (lf 8265096207105371308084) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5839167571) (lf 1103503964429336596) (lf 5839167571) (lf 5839167571)) (node (lf 136905708437720) (lf 1044942874816839688) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1777801) (lf 128652189450326) (lf 7674728336952530599984) (lf 1777801)) (node (lf 837768498751226002) (lf 112163071557696) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9224371956933029609626) (lf 1103490771497566246) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178789) (lf 7010528436916257636364) (lf 3178789) (lf 3178789))) (node (node (lf 15101075615) (lf 10469687324) (lf 15101075615) (lf 15101075615)) (node (lf 1597507) (lf 14630469718) (lf 1597507) (lf 1597507)) (node (lf 128108608643239) (lf 1103490773510832196) (lf 128108608643239) (lf 128108608643239)) (node (lf 3359067) (lf 1044953870738587668) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11342585993) (lf 92368037134376) (lf 8191246166121964421146) (lf 11342585993)) (node (lf 1044931881915957412) (lf 8633941012189639344172) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1495239061920055308) (lf 1103503963624030216) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132507192074449) (lf 6125057697579801018376) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1712273) (lf 12886007872) (lf 7674728331454972461094) (lf 1712273)) (node (lf 11745452199) (lf 123157382692916) (lf 11745452199) (lf 11745452199)) (node (lf 12544308436063486509076) (lf 1103496267982045206) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 25636356158) (lf 8191327221019652587528) (lf 25636356158) (lf 25636356158))) (node (node (lf 120407194837147) (lf 1117012562409111563) (lf 1044942878440718398) (lf 120407194837147)) (node (lf 4228177943) (lf 123158187999296) (lf 4228177943) (lf 4228177943)) (node (lf 6510338139) (lf 1103489672254357546) (lf 6510338139) (lf 6510338139)) (node (lf 3391789) (lf 7674701295563557027852) (lf 3391789) (lf 3391789))) (node (node (lf 3422904355) (lf 8043555127638289121320) (lf 3422904355) (lf 3422904355)) (node (lf 14161633475) (lf 123159932829786) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266164902) (lf 1130522267014070342) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391851) (lf 7010528442413815775254) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 7674728322658879438870) (lf 1335429)) (node (lf 95119098552453) (lf 8855274917277769089064) (lf 95119098552453) (lf 95119098552453)) (node (lf 98531217821735768159698950) (lf 128658296356966) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407546245323) (lf 1103512764549021776) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 112711552868493) (lf 1008900883859898412) (lf 7305703376888051138596) (lf 112711552868493)) (node (lf 129205167022243) (lf 136350985551916) (lf 129205167022243) (lf 129205167022243)) (node (lf 8707854107422429315212) (lf 1103489670241091596) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007267) (lf 6494019600652427411464) (lf 2007267) (lf 2007267))) (node (node (lf 10182981046450943836164) (lf 116557292945492) (lf 7010555475006696325162) (lf 10182981046450943836164)) (node (lf 106114751783081) (lf 918836584336949306) (lf 106114751783081) (lf 106114751783081)) (node (lf 6510288983) (lf 1130525562596212762) (lf 6510288983) (lf 6510288983)) (node (lf 3244301) (lf 8781316788803793485836) (lf 3244301) (lf 3244301))) (node (node (lf 121506572230797) (lf 16644137080) (lf 8781541999571487998020) (lf 121506572230797)) (node (lf 105015911211163) (lf 9150593979034708475980) (lf 105015911211163) (lf 105015911211163)) (node (lf 193520556818512) (lf 1103492971191943216) (lf 193520556818512) (lf 193520556818512)) (node (lf 3547567) (lf 1044957168736649228) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483101701) (lf 3408255) (lf 8781623039076013375510) (lf 2483101701)) (node (lf 127005338427555) (lf 1053934678895673384) (lf 127005338427555) (lf 127005338427555)) (node (lf 1477229061658427460) (lf 1130480481410842632) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 1080994218401956012) (lf 6493884492663606050824) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 647199) (lf 12080701492) (lf 1044946175230820388) (lf 647199)) (node (lf 97318390292621) (lf 105565196386356) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192781) (lf 1103473178103300116) (lf 62128917192781) (lf 62128917192781)) (node (lf 958549) (lf 7231979435594699227144) (lf 958549) (lf 958549))) (node (node (lf 5838725143) (lf 119855827861590) (lf 8191264189316566958122) (lf 5838725143)) (node (lf 8855301943827497320592) (lf 9150566947541339553850) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1558297154224275530) (lf 1130517866685792292) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162395) (lf 7010501415318493364236) (lf 3162395) (lf 3162395))) (node (node (lf 1826975) (lf 8486313007608072929308) (lf 1071984267951456326) (lf 1826975)) (node (lf 106115691405471) (lf 123159530176596) (lf 106115691405471) (lf 106115691405471)) (node (lf 15772442819) (lf 909831586185822270) (lf 15772442819) (lf 15772442819)) (node (lf 3539277) (lf 8781442893991406600212) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1105927) (lf 10470088732) (lf 8781415875692177211418) (lf 1105927)) (node (lf 3288670217) (lf 9150638995239772962856) (lf 3288670217) (lf 3288670217)) (node (lf 1053954476615417994) (lf 1130507969201946632) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1080995317913796782) (lf 7674521149379438624776) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5435957261) (lf 12483387450) (lf 8191147093527231856678) (lf 5435957261)) (node (lf 4228259887) (lf 8855392017465150701620) (lf 4228259887) (lf 4228259887)) (node (lf 6107586627) (lf 1130488178931875862) (lf 6107586627) (lf 6107586627)) (node (lf 2056411) (lf 7969885227341442498568) (lf 2056411) (lf 2056411))) (node (node (lf 32437539397651) (lf 136347495612427) (lf 7969885249331675054128) (lf 32437539397651)) (node (lf 11363716796102272647188) (lf 954868679890862144) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14832853205) (lf 1130514568285077542) (lf 14832853205) (lf 14832853205)) (node (lf 3162407) (lf 7674611223571009454092) (lf 3162407) (lf 3162407))) (node (node (lf 12953297041) (lf 9150566931048665137180) (lf 12953297041) (lf 12953297041)) (node (lf 5570617411) (lf 15033172054) (lf 5570617411) (lf 5570617411)) (node (lf 135805324288199) (lf 1130517868833275972) (lf 135805324288199) (lf 135805324288199)) (node (lf 3490139) (lf 7453178242589612261398) (lf 3490139) (lf 3490139)))) (node (node (node (lf 221195) (lf 1035920282332479528) (lf 8781559990880253329434) (lf 221195)) (node (lf 1044931881915941000) (lf 8265096202707324796972) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 114912724082829) (lf 1103512759717183496) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057856689) (lf 7453223270889304653832) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1812111379) (lf 1053947873035026443) (lf 7674737338654227218470) (lf 1812111379)) (node (lf 16040452263) (lf 128654940913716) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834406084) (lf 1130525562327777302) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3219847) (lf 8781650052977196253192) (lf 3219847) (lf 3219847))) (node (node (lf 120409073868947) (lf 15033524320) (lf 7969885257028256448574) (lf 120409073868947)) (node (lf 532521) (lf 126456722931776) (lf 532521) (lf 532521)) (node (lf 6510338079) (lf 1103492970789290026) (lf 6510338079) (lf 6510338079)) (node (lf 3211569) (lf 8781505939988143390732) (lf 3211569) (lf 3211569))) (node (node (lf 12013838499) (lf 8633850937998068514856) (lf 12013838499) (lf 12013838499)) (node (lf 46734412128323) (lf 126458467762266) (lf 46734412128323) (lf 46734412128323)) (node (lf 136904835915945) (lf 138004280164422) (lf 136904835915945) (lf 136904835915945)) (node (lf 3539307) (lf 7453277321781414592534) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1335431) (lf 3506553) (lf 7674737329858134196246) (lf 1335431)) (node (lf 810742502202319010) (lf 8486367057400671240232) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 15436669062) (lf 136355146301546) (lf 15436669062) (lf 15436669062)) (node (lf 129207851638955) (lf 134705745428568) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 6346382602072256233604) (lf 1053936880133685292) (lf 1044931881579446308) (lf 6346382602072256233604)) (node (lf 8633913990596238000266) (lf 8855491092258906521644) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6376005711) (lf 1130514566540247052) (lf 6376005711) (lf 6376005711)) (node (lf 2023651) (lf 7674611221371986198536) (lf 2023651) (lf 2023651))) (node (node (lf 99516339626131) (lf 981901276328181844) (lf 7453340383171314171946) (lf 99516339626131)) (node (lf 97318390276241) (lf 8633995063081749282874) (lf 97318390276241) (lf 97318390276241)) (node (lf 66526963769429) (lf 1130494776941264932) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211535) (lf 7453160222693544607756) (lf 3211535) (lf 3211535))) (node (node (lf 990878240020267148) (lf 1117019160754192486) (lf 8191327254005001420868) (lf 990878240020267148)) (node (lf 1126002723126591642) (lf 136353133035596) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101321433) (lf 1103500667773452336) (lf 15101321433) (lf 15101321433)) (node (lf 3260743) (lf 7453160227091591118868) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630618117) (lf 3539327) (lf 7010510430214329516058) (lf 4630618117)) (node (lf 1035923583082487942) (lf 8634058103580927934504) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 58829979623499) (lf 1130485978969063432) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584211047) (lf 7674476113383164837896) (lf 7584211047) (lf 7584211047))) (node (node (lf 1187975) (lf 1116991671687872523) (lf 1044953871812329508) (lf 1187975)) (node (lf 97318390243469) (lf 9150449850652492824628) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085556881) (lf 1103486372243030036) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007221) (lf 7969849198544423469064) (lf 2007221) (lf 2007221))) (node (node (lf 10134659209) (lf 123151745466379) (lf 1044953872214982698) (lf 10134659209)) (node (lf 434227) (lf 128655343566906) (lf 434227) (lf 434227)) (node (lf 12765570287405265141786) (lf 138004279885860) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293467) (lf 7969732107153134878732) (lf 3293467) (lf 3293467))) (node (node (lf 12819095703) (lf 8633913981795782049820) (lf 8781623070961850581072) (lf 12819095703)) (node (lf 864796144299262110) (lf 128657088397396) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 56631493189671) (lf 1130517868430622782) (lf 56631493189671) (lf 56631493189671)) (node (lf 3391829) (lf 8191210134026410508308) (lf 3391829) (lf 3391829)))) (node (node (node (lf 581639) (lf 1053928084040663068) (lf 7231979445490303877146) (lf 581639)) (node (lf 97318121824393) (lf 9150395803058917769260) (lf 97318121824393) (lf 97318121824393)) (node (lf 1679437) (lf 1130512367248523272) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 8781325793804024987656) (lf 1974385) (lf 1974385))) (node (node (lf 9731940489) (lf 1116994971498381370) (lf 7453340380972290916390) (lf 9731940489)) (node (lf 7449468971) (lf 12080300084) (lf 7449468971) (lf 7449468971)) (node (lf 14698569923) (lf 1130500273559961622) (lf 14698569923) (lf 14698569923)) (node (lf 2056413) (lf 7674755336560062316552) (lf 2056413) (lf 2056413))) (node (node (lf 50031738740763) (lf 14630469643) (lf 8191327243009885143088) (lf 50031738740763)) (node (lf 1098977826827436180) (lf 8634031095177303195712) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101305037) (lf 1130525563401519142) (lf 15101305037) (lf 15101305037)) (node (lf 3309863) (lf 8781415867995595816972) (lf 3309863) (lf 3309863))) (node (node (lf 1843345) (lf 131951865233436) (lf 1843345) (lf 1843345)) (node (lf 97322144410151951708749891) (lf 15435874390) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 127008828350631) (lf 134705745264708) (lf 127008828350631) (lf 127008828350631)) (node (lf 3408225) (lf 1044925283570057238) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1269899) (lf 1053934681110429736) (lf 1044953871141240858) (lf 1269899)) (node (lf 90067113590792198824411146) (lf 11543429164) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886871693) (lf 1103464381473275916) (lf 130305886871693) (lf 130305886871693)) (node (lf 1085498367919587504) (lf 1044925282630533128) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10134659219) (lf 954875280517398604) (lf 7674755353052736733222) (lf 10134659219)) (node (lf 62126769446957) (lf 8855473082258443518004) (lf 62126769446957) (lf 62126769446957)) (node (lf 9003002018649834291348) (lf 1130494776270176282) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3293443) (lf 6051198665889813790732) (lf 3293443) (lf 3293443))) (node (node (lf 8043618171440365453450) (lf 1080987063388209163) (lf 7969903271426765963326) (lf 8043618171440365453450)) (node (lf 8120705077) (lf 8634112159970596012096) (lf 8120705077) (lf 8120705077)) (node (lf 6376087583) (lf 1103500667370799146) (lf 6376087583) (lf 6376087583)) (node (lf 3424565) (lf 7453376395475658784780) (lf 3424565) (lf 3424565))) (node (node (lf 15235080355) (lf 810740297675210792) (lf 15235080355) (lf 15235080355)) (node (lf 116561924366530) (lf 8634112174264247173210) (lf 116561924366530) (lf 116561924366530)) (node (lf 131957033582760) (lf 1130517869235929162) (lf 131957033582760) (lf 131957033582760)) (node (lf 3342703) (lf 1044931880639922198) (lf 3342703) (lf 3342703)))))))
set_option maxRecDepth 524288 in
private def p39305 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b8417a806525b201f400386d90dae1b541d182fb24660eec1e1831d064a070c0dd82391c52346c016845d1c0e14cc52088050dd94bce2dd8416a4674b7c97080651a824b64919824304aa4b5c63c52e1a5be35046b3824725be001c36e86d925c2068496d82c925c70bc41e152e19ace1b649718dad05d60f0c0df92e0a5c74b7c6b392d900fa001c15186dd0db21b5417d82c905e20a8401492d11a3601dc97992f101b24b8c63c52f38db20bc436a92d900fa0a8400f92332542033c0e18e28a5e30b5402e86d925dd4b7e0da92dea5df4aa4976c3c507754bae1218238a5d30bd41e152cfa59e1d5a972c19125a94b7e96c8007057e36b496f8c7901b20ae46c482d305461b641dd83c3078a0bd46b38257060e1de437d870d06d64b9467d52e7806a01b2972c059027a01b401a8cd4a5bf4b7c6b392e382864b861b58cfaa5bf4b6402680612466096c03852dd90421d5a96cc00725934b6c95652c590461ce2956c6dd0db21b5416582cf01020bc41de5233800e1b7436c86d5017a030406183bf06460384165879b859e0ef60fa82a0800f4b1c6c483bd25b636b41538cb101c24b1c6c492db1b5a0ef41538cb100fa0a946a0804d013e064468d8183000e4b2467d4007a58a0ef49638d8925b636b41538cb100fa0a946a0804d013e028c0da80070f36381c2998e29036a4b023cdc6d70daa48ec23d84771bf637942118e188dfb20843cd40079b5a0a9c658819919aa03dc16980790dae1b540038e07247611dc6fd8e1900be127437e8e29034e058c05d87390f57208c38f46fd8dae089a003cdad054e32c40cc8cd501ee117c169807d00f24b6470c849b000e4ab471486d703aa48ca003c1630e721cf437b86fd0e3e1eac05d800708894b6622f86d723f612147148de52542069c96c52c5a5b64b249628cfaa5b706d495a52c5a58a36b2964c1b50db24b2296cc3d302c6111439e87fd0f554b5e0228070a5ab1b6436b92d380fe05f2968c1bb0e0d4b3e4108708a59b208c39452cb88be1112964c3c305ea0dac6b352c78db21b54958c08125614b1606c814318f14b0e23b8458a5831b5c2c652bf8db20f0a95ec08308b94aee36c83baa5731c043af52b7a5021fb23f7c83710521fba95ac6d905d60f0a959c75f01761c0439152ab8db21b5c95552b185e20a72113c1d50b11087e10f8017044d4abe03f92aaa55b1b6436b81ab034e33ec68d92ab820a0602954c307254f02ec3ba92a590421c72951c04b013d4a8636b86d50952129494fcdfb2476381a94ec6d90192032c1e149ef8dae27bc2bd89eca5371b6494cc0c101860f0a94bc06505ea4a560f98238900b20ec33287058e0a2012949c019005a08728fac04923f9209607483348e0f1b6436b870380fe06021dec82507461c1c54b83bd101e1c0c543c8370dd9209636b8a87151a15bc9348e28877b1b6436b8a87077a0f0c0e18e290af629fa1dec6d914ce0d0c36b8a870daa2a4c619869d0d2a0bd41758dad077a2a442d6869109a229e429286ce877b359c352869d0bd217dc12589f287770ef406683ba8e0f0e8c37688330e0e20948fa529183fa07fc358528f8a524992946c6bd0dcd4a2e0ee80cea513148c36352878d8e1ad4942d27910314a0e07781e4a5031c1c93fc8250db549be93d8592904f104428545978db6165c9378826a4fb165493dc7df24f31c0c41386da8d971aec3655277a45200ba93ac12324e71aec1a2835ca4e31efc937c8290fbd49b61ba8a5aa4d71af41a2812b06b949a60e1858aa4cf156437352658d761b3a408c8110d21498e3a287c1903a1f023e7c7cf106a1d0a930c6bb0be61b04366525f8fae1f943c7525d8f7a496e41a87cea4b31f3c41a88168d9717cc365525781da0cc292ac50b0f7a1f1641a87c4a4a71b641cd839d06960a6a3bfc81d0efd0cbe197831b019d49461788298a49f0bbc14d524d8c5a1564228848ea4971bac3318833106a2002924c6c70b26491e40d881d0fc1491635b8513099e13a2921c1f703ea0e7a920c39b073e48fe04081f505e20a6a91ec3e908a948ee04183e908b948e635f835aa46f0c2c3ab923590421dd21cfc6d9073d48ce0e08586a46310a476d47358ffa1cd2917c41b245b17342eb86b0a4570d141ad522983ee07e4358522780ce1062271c2ed019d040e08184e2a44b157c24a5223836e161a910c6c10da1487e2b78596a43b14bc8fd9200a437157c24c5219817e03240f252178c6a1b9a369c6bb0da548562d084caa4270ce4908c0cd03c9483e30285ff0d821b3a906c06101d20994038520b80c209a403852098236084c017520785da196a22ac08308a948162d286e68b37166c373520381821622900cc630a6631c28fbc08307c647da8ffc06707c2106a8fec06101d601c28fdc1b70b4216228fcc061083547de2388454a3e718d48f951f58d6a1b6a8f9c6a70d3247c62b386e6a3df10fc8f6c53723d71b6c3e791e9906a20928f3c2f3053947960fd8298a3c70ab48f0c6db0ee2201c41651df8c6a47762af86e6a3b710fc29e51d98bc6472a8ebc8351065475635086990a561b3a8e9c10d02f5474626d84dd005d473e17f8666a39b0d0c1d2838aa39707ec1778240a39315b48e3c4d50a6d2d8e28d852316c528661bc837b1432146450d46c78d6a1b1a5cbc4b509722e5a8e2c411086d) (ReplayFast.packedGroup 6 0x9e436e86d70daa1a9434e853317fe2a2c2f485f705920854602837515d51fee03c81bf25821b5436b923b255634446ab8e03034e12b497880d90286318a180c07925821b5436b923b25560b6412182a3054a0a9c3fd865f0cc20bfc18089651a22355c70181a700ba4ca425692b292cb090c36b86d5094e182c4cc89e300ba29a44b249e38486129c305899900f21b5c36a934700fa2a0437d875b2652356c67f8d1f01ca14cc02684cb13c62daa540c07d0dae1b5439080bb034e15dc2bf8cfd1a262fc45b5804d01ca278e0ed809e933301e46558d3b1abe384403e804d00ba0394051932908be12143ac8ddd0dee0f4c97c47fba5824aac16c824313c6129c30586490ff61bec3ad89991abe268602e93289333090c36e86d70daa268433f85f513322a045ff49a18dae1b544d08c0315034ca4534c53319fd278e15382a5054601e496086d50dae48ec95582d9193e34446ab8d331c060174994804d095a069c3ac875b0dee1bec39c87210ff602ec32480dd04fa37fc03e86d50dae48ec9558d1101ca027c96081831c06069c0b080f725463322320c1bf2556001c97e92d90dba1a9434e85f11b022a0403e89e305460a943208a690cfe1a0407292c3168e182c6f38d33009a09a40518c63090a109c6e94b478daa305a320c2a5054601e499582d904861b5c36a8661168a0c0413e8bff168e190407292c3184602ec0af857f23f6345a611c07d00f24cac38f87210dee1bec3d3875b265235446ab8d1f07aa111c0269338968f01e49958d5b1bd6344c99484ab26921d6a534c6d90daa4cdc61149e39502360403c92d926561a7435285f1037e4aac00392fd05b2090c36e89e319fe07b499487570eb21bcc37b87750eca0a043058d1125861a0468980dd0cc24cea4f1c6dd1b0229a4540807925b24cac34e86a50be2001c97e82d9048648dc3408e1d168e278c3308d5b03da4ca43ac86f70eca18f414049e380fa1b5c36a89e3013a11625a3c0790db21b5c6ff934b1aae037433092f11802057c5a352379b022a0403c92d926561a7435285f1000e4bf416c8243258638746ab81ed26521d6437b8765050218f40a18a989c3b1b543058c16953f1bbc54ed28110652a666ab8c632652036491b4a699502360403c92d90d3a1a942f881bf25564bf412180070dba1b6436b86d5151229a454c8a9d0c16191c34092c31aae34440af92f101b2050c90e4a81a5fa001c36b8a9f1502128425684ab1bd647ec6f94a9f81b2035454f4a81a55a360496c869d0d4a17c497e8243000e1b745408681153a0a9c64d8ca508562a7e0a18c36953b1b5454c863d153d2a0699581bf25560b6436b869d0d2a47ec9a382a7151205143678a9d150215ec28d8e1ca68f01e46458c8319564d1c9944d81a5b2050c9a08d75189a10b40a28d80a6a31c744108712a6831b6436a808105e20a749a092aca69f0354155830aa69b01f4022809e968b1b6436a863d1689278e36c86d718022d1c0ad89e2953718f454d534b894e12ac6f353498df6057c9a153478eb6069c9a2c6fb26871c8405d534180fa1b6436a82f1053a0ae4136533f902a1e7299ec75726514cee36c86d518462d1c13e830aa657017402f8d50a65307b411752fda5b2001c97e932b2652050c6a381bf266635a40f692ab1a0a018c06880a905c6017412186d718a2036c6ce91fb04da3694026933b0dee1d6411785bb0b82107c6c9533b80fa4c943b287a725863664305853305021124151933988be028a961c07d0dae1b549615329a5b24ca46a3533784fa2d1a998c3d50a12105a995d2d91a8e4cac0df9328a6574bf403e92d91a8e001c99893331ad24afc065932903da4c94171805d04861b5c36a92ab1a0a4cdc11785bb0b82364c91d932b1b3202ec305871f0dee1e9c9608da50a66112c1e7841aa66f4aac682932505c601743ad86fb0e424cd605d81a725823692999c6d925c54cc636c86d500ee01e46828d690e0e0bc4997c02905414ca61b58cdea64f0bc415052fd800e4c9496c8d4705c6017436c86d7255a324496380751ad20eec9939329036a02ec9958cdf25fa06ac96a8da5265b076c2c4532b8dae4aac68281a70b1a3692994c1ed00ea0b8c02e82430dae1b5438e871f0e421bcc37b86fb0e121d943ad822f0b8236a46c9923b1b32182c14082a91a4a09a4628803300d94c9e64892d91a8e034c628836b0286337a992c6d70daa129c25593239b3248ec6c953218c160f54299844aa55701fc9554a9f8daa2a6c3228a9ea63f016c98ec03301a64a92002c079054e0354002531ba47637ca98ccd0b2476344298bc04724154c1e06e84a1260d4c1698280baa62b011c038531381120c1c988c715261f208c3bb530d8106033a985c8150e654c2639988150e414c1e05d8661260b1c8c18687018e021df2981d3031a2e06ac66b53038346069c67b400585b21b5c36a830725521dd4002805b00be1bcc66e8ce90ec648ec140860b19d94c0603b80791a054bfe06e80d918d14bf668281a319bd4bee68181a319b94a8e03e819925454be63d384468e5f208439752a580da02ec9528708a5ef1ff439e52f583a6027a96fc1d3077d34ae6958c45084e34ba509c6d904fa191450952d985ea48ce36c8805836a0f0a003c6dd0db21b5400392d900fa4b7c97082f5100a0b240fd82a0900b)) (q (ReplayFast.packedGroup 6 0x4e0e25e8680a7030a143b38765102a208c3ad877726520ea42dd830f0cbe194a9bdc63f18394dde2b886eea6cf0ebc9bb92ab25be33849c0937b26cd4e0696f92ab26ff0dac670537d9b76129c6e6537580fe1b5436c9374a6cf4aac96f8ce100b601fc15186950d3a1b5436c8d4926fa349c12d81f304ba096462b829f0d9a362c9b28d6d01b20a9c0368c950e164d8c4118cc10e5203d49b3837106ea2e129bed37d03621c1a9bec6a90d2a081c1ad92df00fe0a8c34e86d50db200a4080829f198235b41aa82a51576362c1bc82610d9a2c129bdd2df00fe0a8c36a86d906d60f346a481b1062e0964972829d1a4e32541548d6ca6f306ec1e15377875e341c9b09232a6eb0a7c14e8029019a1c1a9b9c1e7053d4dc61a18390a6df0d9c67f536d8362074c0be536b83624b929b4c34307194aae0dc92aaa6cf01fc36b86d926c6330408a818302fa05fc0608015013d4d8e03f86d70db24d8a9b2c07f0dae1b640198035192a33049b1c101032a05fa96fd3610dae1b6403f81bb25be05f29b0c2f905d600129afc2f907854d761a183af07194a8e07092a2a6b71e443cb87d90a714a061c68789a5021e229acc6d505f219bc32c4833906a20cc37753558e52208c38549f3a6724d544f953579a06182c6885355a5b24ce494e824b04a2095c68f8c49008e039c0385353849633fa9a4d201188115fe0af857f1a2d4d1e36b86dd0daa47ec3428658a6830d54105533b885635f299cc2fb000a0be4919532d895212944b2531f84a6347a987c0df26994c0e08092d0a5ff1b5432e52fd8502348605d87ab0ec933264108762950334845408c8e8df71b5c36a8d79247635d2379c05d05b202ec39086fb0eb61c7437987750db2332499452f181020bc436c86d5053a0a8c97852f5902a1d6a690c2ab054e3482976c8150e194b9e36b86d518c648ec62f4d8180ba09349734cf58c16355a672c6d70daa129c25589659aae48ec6a843018dae33d2002d2d9000e090c97e830112ca33940028d5699eb14242c68d5e800b1b5436b923b1aa212ac66d805b25fe0b6436c83bb036a48cc1e282f11b02350c0028079191602ec961871d1ab61bcc3308775061d339618086d70daa48cc06392ed247611741f1836b19d233942138425187e053c67a52ed860225941b58ceca53718f41875237906a1e2264dc6d70daa020c91d8459193611dc6f54dd383da1b6414087630de61dd49768306990f1d94987830a92cb259400384a706024bf412186d907764a6c91983c5018e0bc46438cdd246e00146408dd305460a9466c804d25e9374e305807b05b2090c6e989e2a46f001c180923305e2321c66e860b036a1b641dd92fd0dae1b5491b92d525ca076c9568c810b120a9c67b857f151548de0558007060248cc1788c8719ba182c4b284a700f64bf416c82430dba1b5c66b930323f61a0491b8cf0a5df14145e852378cc248da643c36b12c92a061528c8692cb001c253807b06024bf416c824325b21b6466d89651a86182c1dd929b036a0f145408d8125de31241348d62a5df016c06c80bb25524c7c38e82a319161bcc951870925ce32e26c0c6d7034606ac67f8d5f265a4b52540cd430dba1b5435486950592347c136835b054a29741aa814919712596178923286034b644b283008ff7355c2e08de686030c040df92ab000e4b649808a811b024be43fd8d570c8a4bba99bc8230e294a9e953830aa5df4b6497e92ff000e358c31f92eea5ff037406a8d5b2586322a977c00725b21b5436b923b1aa212ac99592fd05b2090c36e92ff06161dd437992ef1516300c95692c30d014bfe36a86d72476354415282a71a3e322c13492c3189210ac6ad47fb800e4b640df92ab0602360497c8a8126024bf412186d90dae1b5497f923b0ff60a8c15282a71a66327c03e804d07764a6c97a52ff800e17040f692fd05b2090c36c8de725fe4cdc14087630de61dd41dd83c506120c1c33080d51bd64b0c64d53378c8a001a97fc0070b8237dc97e82d904861b7415282a71a5e326c13492c30d0237ac97f84a10cc2191491bc1ed00ba1b6436b86d5180648dc379877525da0c3a97cc6d70daa33fc68885c12476342a6c0c1bf25560c042dd92d9000e360467f85c11a16018c20f52ef8e3a1d8c140828303d6057c68f80bb04d203646244d81837e0e8c6c08a9f258230c28f4c6910db647a440652378e3a1d8c05d815f0509387635a8a9e9ba707b430582d904861b6414087630de61dd41dd83c50c7e0c226c0c0071502182c36b86d50a662fe2415c82b0db52a060df92ab26020c0400392fd05b2090c96c86d90dae1b546a18d0300ba17046ba923b25822a046bc8d83094e069c05d871d0de61dd4664c3bb078a18fc1874c2381ca1906026809e860306fc955800725fa0b6412192d90dae1b54320923b25820c044b28d431b06340c6bc84ad168f01ec540805d037e4b046c186d9034e4bbc0df92c11b0614cc0d3807b00ba1bdc05d8a8181b229a60a18c4c8def0a8c03d805d0db21c7c39086f70df61ce43d3875b045e0024006929b0786058c22280c70306117c04380a5191d25960a19340860306fc32092c12556001c97e82d904864b6418087fb0c16278c67f89651abd278e03c805d03da4ca414087591333208c3b24965800e4b6412192fd0c8206fc18087fb0c16) (q (ReplayFast.packedGroup 6 0x47a2979c1a127ee02ec39088150f3a4bcaa02c60b27094d2e9a58dfb0946381aa01cdc703823382a00c71d01754ffe9618dbaa7fb4f5c16b8d6c8e4706cc39153198dae1b5425284a926314fee6d485d31b254fe69d78d18a7ef1b5c36a84a5095236ec9fad23b1b694fc69f882e305ca35229f8cd6705c237329f7c4271bc94c6e98d8e02a7d714cc6cc53bf87c6109c68453bd8dd235b2982c60b1666112c959c38927d90db61b691e8a467182c5994723836e4c140d881a1019a031402c86d50db2335c66d8cf700ee4fac9de872319ba0a8401681f519b209249198cfb05c64acc3af80d901a64efc66f52b3819216ec2e0841b19d148ce98281b119ae06dc67b80c50daa1b64066872319ba0a8466d81f519b209249de93eb00ee068402c865d0cb216ec9f9875f05c248ca3afd2b3045d1c8e98281b719ee4ef466d93eb0362335c03b81a1019a016436a82db27de33ec32e86590b764fc4117875f0fb61c8c05d93f381b2036c66f867319e14fc61268cdf275e33e29f7d305036e33dc06686e9246748cc67053ed87b60f748f453af819a1b549d753eb819a031436a86d903ce07b41508cdca7d3182c6b6530586d64c129f2c829101f203c34853e38cf60ce2996c1b71a2d4c1606692331a920ea40db8d5f265a03349198d49036233fc03b81a1018a016436b86d50db24f8c6b386590cbe4f946a182a1053a00b4151845d1aae14cc9f383251a8e036416b9304a7cf1b5c36c83af16194f960db8d5f019a48cc6a481b119fe1b5c36c838703962c342bd8b0aa7c706dc6af80cd24661ba46a453e180b209249efc03700d94f769768778a7b70f8420c53d99b124e946a053d785ba0b4c6c553d59c06377691d845d1be60f8c2138ddca7a7033436a84a3094e37cc71493d18bc619729e7c60b1c054d8e2e98d62997300cc01a8c8b26c632e29e6c4271a994cb636b86d526594f2e1728d88a7930da46dd4d2b818a01a436b86d51a6648ec22e83e31a554bce06680c9018a1b5c36a8dbb247611746da802d079e14249798240a78f0da46b653c586d237329e1c0cd0daa175432e52a1895a4a829e0c3af11894efe9d88c80a77b1b5c36a84a5095233b491d8ce8a777362c1b78cdea7731b6417593789a4b0ea458847ab801e02ec3d586f48ed71f6c3b546558ce219521dec6d50db234946b4808107794ede1768658a76b0bb432e53b3a766346a9d2c1f527494ece1c38d88a76301f436a86d9056e0a729d7c6710cb14d469a880baa75b1c7c05d5355a6aa04529d5cd69070e362a9d4c08126cd4e9e0718330a74b1b5436c8081056a0a7a9d1d2ed0e2d4e8626a856d0a714e7e0329294a73b1b7436a86d9059e0b3417382a0a6cf1b5436c9366a73720dc3c5c8290f154e663fe8768a72f16743ddc42b1a251c6e3dd87930e354e56140808927271dac3ed8718a723038c15f8330a71f176c20f538d80fa038c15f8640a7174b6c682536d8af62b829b3c1fb05de0a829a9c76b001e1f6c37f52d199ee1ba467d46a785d208e20bec17d075e4b420bed35302fa335c09e86a691b719cc32c417d8daa1b6446d86d726ce06c40be5367831e1a9e36c86d50d2a1aa4353835d15511a9e1b986a6a6a70da4968529585d24a52968d36d0d4e1a5436b86a90db24b44683807f03624d9c0c0810106b94b4612186d925b606d41e182f525a24d4c68252d1836a4b6c34a86a926064b44972835d00520054956821ca6db1a54354835b26cf1a9c34a86d70d3a1b541bd837315d62c14367852b15c22bc426a857b26ee297629c8a07906e1f4641487d08d4f1a5436b86a90daa1b6452e887f0d4e28849b381b1030204041b8835d140d4d9e36a8a5d0db228543538a21074e0eec68346a78d4e1b649b3936d1a0e06d41e1836b05ea33fa9b6c6d70daa297443f86d926d94d9e36a86d914ba0ebc50a481b903a206a353c6d50db2297450a86a7075e4e1a353c6d514ba1a9c50386a90d2a0d740889366a7131c8c05d5367827a4d9a9c3cd0725563382353c3510daa1b6452e8a1510fe1b5c3538cd703624b940c0817d005200540808cb306aa336410e81d314420e9c9648ce08d4f4aac52e86df0d2a1a7436a86a7028a04f43678d1509f2295c5178515146d4d9e66b930319652a0e3e687e510791efe41487be94bb4d9c5358a8314ba4e1a9c2c45d1b754b7e36e86d5019e196432e80e50bea1a1252ed2df270a4e249558ce100b6362c36b86d50db206c40c0817d25ca00a4015810103063254660807501aa00ec044871510461c7c3bb8a5d05420b44179845d061637346dd8661094e36fc05d91fb0356371a52ec6950d521b7436a82cb14de0d741b88a5ca713362c36b86d50db20f140d8818102fa4b94014810103063254660807501aa00ec044871510461ddc18382d105a60a846b6538587524e129c3ca831a0e0ea45418d0714d64e161e69338a46b1d8c91a8306a6731b5436c9338a6c319845a45339875e2c4296fc6dd0daa020403e82cb113d2a0e53592df26723412535d36714d64b7c9b38a6b26c21b5c36a86d907760f0c18e81c31516345c2bd8a8294d74e1468383af14d54e169558a6b075e33841b58d4904c23722535c6950d521b5436c8a6b063a2c4495d938525560ea4670836b06e23524554825906b54e161d48d06a6cf4d9c36a86d9167d) (ReplayFast.packedGroup 6 0xf6e09a80db01a6036439180cd0dae1b5436c81b5036e0f6c64d932126a64fcc5948dc71c0638a41c3923296534fcc990813501a6036c1ed8c9b036a1b5c36a86d919c22ccc59486e919b12ca699086d90dae33840668723026a036406d83db26a606cc67d8e19165214142b88e230b4e2cb2670d3f3019a1c8c09a80d901b60f6c9a9932101a6326c0da81b30dae1b541c38ce11b9a36ec305940b25de370aa05c1b50e4604d406c80db27e60e1c6df93a9275603042d384cb0cf637229f9c0cd0e4604d406c80db07b64d4c0db81b527db4ea4a0e53538daa19649e88d930ce637aa990c13501a6036c1ed8c9b036e06d406c8723019a4bcc990940b28360f6c0db80cd0e4604d406c80d301b64c84a0593a9252a06d497983870daa1b6430581cb1a494c8636a865927a24d4c6f543db836e06d40d9813501b6034c39193a90dae1b5436c932107b650749f9838716662ca49ff860b27da4c029ffce290a1233ea9f9c6d70daa371c6708dcd1b7e325428492c319b22f421edd321036e06d409a80db01a603649f593ed260214cc1ed8da4a7db4f543748cab258638429eaccb125863862980d41b1c0d0f6e39193a9026a034c06d81b7277e06d49f5838703664f5407c9321015a06c498080cd07aa14cc7148cab0c160f6c69d8259271a071c9c853eb9b8e36fc64a853327fd4f56a078c81258633c29dfcd83191e35f429992c31af14c860db81b3036a04d406d80d90e464ea406686d70daa1b6432c93f326424efc9f5867327564f546d253eb8dae1b646df8e11070e4f562848b28a77f04d406c86d5019a19640db80d327aa4d4e3398c911b4a4b0c9f553219ad219cc6be43db80b200dc0f59353050904d639181b1019a1b5c36a813507b6342c91d93d128310f6e09a83db03621c8c9d493010342033402c9321036606d40db9403277e02ec38f88230e721d943d3942527a21b5436b942524765074a11942101f205a41c38389185a36ec9f69414a84733eca118dcca84b33a46ba8db5284703e41c38168a8433384676844328294f3e37493cea83b507c6b647258e4a02ea990c13507b606c439193a92602068406680590dae1b540da81b725e6500c94a93bf01761c7c41187652642501c91d940b2822506e3748e02a8230e1c30585330a6a0a14618941aa81f33dc2998ceca81738a4299929ea80f37ec3748df2a807500c16e82df1b6a4f446e65403a75235b46ba93d127954f4e1e78418a78f205437c53c58df6129c6c452d1a7964b429e1d3c719b94efe06686d70daa4efc9508df327a60f729dfc6d50cb24f443398df3093e37aa94fc6d70daa4a7a990c1350e4603349e193d11bed4bce36b86d51b6a371c91d85331b754a5637d85331b0504d609a93be99b3182c6dd4135826a3364a03872327521b5c36a81b5278a35b46e6929519c214246dd860b0a662f42968cd6d05be373209accd92816501c0d8872327524c040d08059026a06fca018d6d1b9a0b7c05d871f10461e9c94a93211b754a5666c80c50dae1b5422e8e0d884e0f8c6d84d2b8a1204e266cd40b280e0f6c0d8872327524c040d080c900b24f2c05d871f10461ce43b293bf036606dc7068d2b25a20584a0f800901ee03e413f8cb305464a549518cd905523202968c723275206c49d98387282138369808e0d02d203e49684e0da7660e1ca074d2b830606c439193a92602502c0d08059280e4f2c05d93bf036e06cc979871f10461d9439c83db02b6507c706942128465074a1282a31a55509606080c50dbe1b5c36e86d5013e029400c804f08ba123aa11d38d283b50743748cb0a84302140c2941d0dd23352695c1b10e464ea4980827f050607ac6a0860b1a553836979842d0856052c706541fa81e362294ac25925294efea0381b1018a1b5c36a9419277e11729efc45f08b14bce39193a9280e4bcca088d88a5e7501c979941903621c8c9d493012816068402c93cb01761c7c4118765070e4f7c13f82a3283d4f7ea0381b10e464ea4980940b034201649e580bb0e3a208438483db019a03240f393df0471507ea0381b10e464ea4980940b034201649e580bb0e3a2084384840907b6030406680c90d4a1a749ef8335047e19ec2f353df80b2090c12c826127be34faa0eccf719a232ac07c818502c1506e0f881ef23d1506639193a90362505e0be93571a355056305844aa8271ba47035411836e503e3748d82a7970b749e552f3818a1b5c36a843b08b211c4979540d884e35c2979d40725e6109c3748de4a5e706dc979540ba80e12ac25481b71c51502622e8d78a80f0f6c36a80cd0cb219cc9eac723278610ac70a53c5836e06d46e343db8e460f6c9e292d91b154f4636a93d088870b741c3800b001a05a42218284a78b0f6c6d483db0e464f0c6d686e91b4a07041b48cde8f3b1ba46d243db83621c8c9d493010342033406280590dae1b541ed865d278616ec2f193c505ae06cc0db93d501761c8440a879d1bee389467c93310a12381420b83cf08b94f566fb84a91c494f161ed8723278606d46e443db83621c8c9d493010342016496c93fd07b606dc0d9872325b24f14374836919ed4f160d993c519f54bce06286d70daa4f521eed23b1c050f6e0db8d07185a37346b68dc703664fdc67080bb01f21c7c41187390f4e4bcc305853308960f6c0b483dd0712)))) (q (q (ReplayFast.packedGroup 6 0x4cea22dc88b0036116c6a68d8f01b2034c06d93eb05d64afa6c7c01b1116320c22d8d4d1b9a020c36b86d508ba0f8c168923b2542069c03b8e2305d6502c6c785c12799388e9c092f29a9b020c36b86d508ba0f8c91d8e2299b3034c06d86e927a9116e445845b19b2036406980db27d64b6c95f4cd99906006c22d8dcd05be1b5436b888b24764a840d3807700b202ec39088152812502c16f8083026a1b5c36a856f08564fbc8fb8cd908b2117401080cf1a9a12fc322863f1821502e6e68db51aa230bc6c9540988b6222c09a929527de4fce36a86d7247610ac96d8db4a52b020c36b86d525294fbe09a86d9277f0f0c6df445b8036222c64181a700ee0e1c374845aa68b0f8c071849888b7116c06980db27a9116e6b381ed05ba1b5436b923b01064a8402c80bb0e3e208c3b2827f267636b46f082a707c632c423d845aa6771b5436b923b1bf6020c09a842b1c324a560788e0da6761172641d2951116020c36b86d519064d14178845d1c1a4bca9c0c4271b614d16641888b01061b5c36a86d9054200b422e4dcd800e3732641c88b01061b5c36a845d07c6320a96fc0d901b64afe64892c31b394a5600d86d50dae222c91d808308ba0f8c711c6e91bc34fbc6fd4ddd803e033a6ebc0330119222e299801b2542069c03b8e071bba222c6bc8de11b760bd41758dc31bad3786299801b2825222e6ee801b0a66222a6e1c0d91b85377600d8533026a1b64a098e229baf355c6cc8c2f849a1bca445ce0705e21ba46dd415f86ce355a00dc6d70daa057c00d85318106377200dc15f003601dc02c86d51c0614c461782d105da0bdc17c82f31b4a357c6e38d8301b207b412681a5111611049c0488b80b21b543af85bb1116194a617c53102be1b5432c888b8cde3892298c15f1c0614d4618801b00ee016470880db093614c416882f705f20bcc6af8dc71b0607b40d280bb0e3e208c3b282850c1a0db2298c15f1c221b5432e815f085637cc2e98e2482bf057c44582f305ee0bb416880c70a66069c03b86d70daa30bc91d8459258611c46418c910a6219bc6fb84271bc114c602c86d50ca616ec6c78d511b2609342984d8f80b212a49a28d4c992303640698c909a9b01643ad84271a9a363c0f6824d045d320e299940d0df530be17982f705da0b4402c8d791b32355c06c824d190614c60f686d50ca616ec2be875e82bf222c17c815f25e610ac6df415f91160bdc17682d1018e14c429981a7003601dc36b86d502be30bc91d845d07c6375c21584311ba1375e6eb8dea9a6f07b4697c24d0ebd30be02c8c2f1bfe36646ab80db093e07b412680bb0ebe1c7c4118765050a16b41b6415f91160bcc065853302bd222e29981350daa222c32c866f1c0a336636b86d519b1222e44581350dbe1b5c36e86d51a6e4a54041923b08b21174016802100320f8c0678499012e038c96f82211a5e10ac6ebc4271bad4a5644585331b7604d495f4e23878636ea6e1d2db1b3134de29981a700ee1b5432c8d3719c24a5269bc1350daa1b646dd8dff1af20efc06d849f01024d9c14e8d57064a366412692f0911714cc09a86d70daa222c32c8d3719b3020c22e802119b134de36a8659190719bc7024b2d8daa1b6404082a1003e320a445c1350dbe1b5c36e86d51116020c22c845d00422cb2445c88b0a66503c6ff842b1bce4f441b78d569653020c010845c911714cc00d81350dba1b5436c8063165219643398c8319b235e46cc80ef019e01f464f82cb054e222a66cc6d70daa020c66c845899071b7436a86d901020a7415080cf03ea370a594c063026a1b7c36b86dd0daa2ca4041845908ba2cb606783e301c21262594c5330daa37fc32e842b1bce174c702415f96521bea00dc15f165a006c06582f91906371a00dc1350db2006c1e18dc680371b5436c83871906360c00f801b05412cb60ad815f00ee01645968d37095e388c16882ed05f20bcc9f58d6d27ee362c0698033054e4d440444e239a6e04d436b86d50cb2388c041845908ba130499dc021019d388e69b86d50cb219bc2998e049a6f2cb436f86d70dba1b54711808308b211741f18499010a34dc17c93eb08564bca69bc6dd0daa388c04186d708b21b7c22e83e309320064010802d19c248ec5968533026a033c04b80e325be088494a8d2f085634dc6df93211b3934be9798d2f1b264c8615289f2a52b4cec37d4e23965a14cc94a4b2d8a661b5c36a86d9070e2cb400f801b0042032c1509408990701dc09a86dd0daa1b641c38d8301024d9c179829d19c20a846af8e0303ce07d41708d3b0492320c7118e109907016436a80db0936320a977c6d926bd4a5609a86d926be36ea66cc4c1019d2cb6299815f00ee04d436e86d50db20e1c596929501024d9c179829d0542079c0fa8ce119b2388e32c80cf0ce6370e07282ce99c31b6404086d505e60a8401686d708b9336602c86d51bfe355c69980db093e0b841248c838cba16ec3af4b2d870e14cc0ad815f00ee04d402c86d70daa10242548b29095e03bc3918d79277e020c22c80d30066033c22f808b05a24d42594c533026a1b7c36b86dd0daa0f6c041845908ba0f8c24c80e10856033c1798d7c8e471a9434e86d501024d9c17986590cba19bc2f643db885637fa09ac6d5019a06c409a80d901a6036c1ed8d051906344c96188db2831) (ReplayFast.packedGroup 6 0x1b641e183dd026a10ac6168df7256a4b046e352df92c636ea95ad3a92567006c09a92338dae37be2c68dd18dae1b5436c8df31b0638a491d83872466380a616c07700b20f74174842b280602ec38f88230f4e4ea400d86d70daa1b646f78dd1185937be96f83dc82b3006c03b8e291b06056469f8e029ba30f7417493a900ca006c0a981350dae1b6407680cf11a21ba49d94d3f87aa50525f8cbf10ae22f42616cc2d1ada36d46e6923b1b76182ca0692b31665320e3748c8291b706940d38dc687bb04d495a801b026a1b5c36a8d3f07ba36fc0788dd10b7e4df446d93f49ba30f7409a86d71ba237ae2c68dc69ba334fc1ee8dbf01e230b400d8077026a016436b86d50db2069c2df93f11b9a02ec38f88230f4e236c6da8067247636ec4b180cf05ce4c146b649638dae1b5404093e912d5236e6e68d490dae1a9434e86d50db210242e085f112c2258c5ff8b31019e18f41738c011ada0c5413e8a888b7f1b5417688da87bb34fc09a85bf25820f72619c6d7026a16249a58deb23ee16746e884331bdd0f7636b86d518664a8471484ab094e0f74a034c338dae1b5466c82ed0cb248ec3398e11094a37fa2dfc5311a7e50a4a0581a500ee016469f942927e202ec00d86d70daa1b642df8409247630cca158387279e2ccaa15c067026a38163748e111b0603c4a104c33834a01dc02c80bb0e3e208c3d387650e72006c36b86d91c32320c94f80f1070e07b4221844511a2059413f845f010e060c15180a5196116fe00d81350dae1a9434e86d50db217c4a0385bf0b8225845ff8b31070e1ba431e8d831c0a30022dfc71f10461ce40d2801b00ee1b5c36c8c3319060e1c0b48b3101fa03ec2df91e8a8530bb471154278b820ebc5985425966605a430680fd01f647a2a11c8230f4d34fe2988d3ea843020417380cea83b020c22c53d3870e234269fc01b00ee016436b86d50856506469f8dc71b6a069c033923b1b7650749f88dcd01761c7c41187a727a65032a0ec6d505da19643388dc8a8331b5c36a849f09364c6a69fcd3f06ce502a702c2e7282534fe09a86d70daa336417686590cba019c91d86710b76504c69f8d63034a006c03b813500b21b5c36c82e101761c7c41187a71c0a361c2228463070e32bc46880e3019d34fe69f8d62a8271b5436c8081053a504619380ce9a7f00340d2807700b20b8405d875f0e3e09244118e051a7e1ce43b28443274a361aa06d415088a35b4231843d1929502e6af86e91acd50266a1843d19154fee64a843d1ad94fce0d2801b00ee002c1ea8169070e0f6a9f7c6d723f54fae25786dd0d021a9434e86d51aa2364c2f8824d0cc2294a984c0bb261204e222dc6d708b54f7e352869d0daa0b4432c865d0bda19bc6ad82d51b39116e8fd8dbe80371b5c22d801aa7ab038c9d853d18dae47ec96d8dbea79b1b5c36a92bca53b4a740674a5394a6191452a53bf94a218f45294b1f85b20b8c6a34b1d8dbe1b740428463092a1b5436c8b1f0c8a2c729d8c06505d2033a9c0c6d723f636729b3c6d723f63296652843d1af94cee6c4843d19613366352869d0daa336270ac2611c29353617b8d4d0cb14cce04186d70daa11741f1802108b21b741749295019e038c90d52f385ee4f426fbc6d505ee4f4432e85d51bed4b7e17486d527a219643388df6a57f01642dd875f049a4fea711c6d50cb219cc3388e149a9b19742ea868499b30bb432c865d0ce217b2641c71d10421c246c4808126ce359c9f093d8986319742ea8d868de70b5c1708d468b7b1b7436a82f30cb219742e98b2d0d0915fe02c86d50db235446ba8d9301020bcc150824d03ce08ba298c6d708b704d42c643db881235e439183da8037116c00d81598daa1b5c298401b8036116c71480771c06056406880d901a6036c6d28cab1c224b6c6e3843d1b06182c1c3857f1c4a0ba436a86d904c219ec50a833504aa0afc69d457f8daa1b6406c8da501a632ac21e8d8301b638440568e291abe07b41428767102a1d6c2bf863f169219ec712457f815a01640359328887b0b9c9d841598036116c7148e03094e04d436c81591b8e0b946c1860b087a4ba46af443d8036116c71482e51b0601dc0a986d50db20db46d28005049a1bcc2bf8a1486db04d495a42e5826a4cca0acc01b08b638a4253807700b2069417280bb0e3e208c3b28159275250446c141598036116c71484a700ee069402c82e501761c7c41187651abe05646c1860b070e07b4142415988b6357c00d8e29094e01dc0d2805905ca02ec29a81591b4a09341b6865f0cc2384421e80c3098e117c2de488b8c1247a22dec4a701761c7c41187a70c7a18fc223800d0ebd10f609a8b2c86db02041728c310daa1b6495382a3053e079c3af85bd06d90566040871f10461bd438e88210e26116c03b80590daa1b6417393b1053a0a8465582a303ce00cc6eb8089087a0564007445b8036222c641845b19b2353406980db25b24faa6a6cc830036222c22d8cd91b9a0b7c04192a1034e01dc02c86d70daa02ec38e88210e26353496c8d8b25e610ac6c793ea9a9b006c641888b08b6336409a86d905d24a549f993be99b3069c03b8cd905d24b7c66c82e91c45336666c8d4d1c471ba495082dd00b202ec38e88210e261b5436b923b1bf636b421580830dae1b549ea8d8f854e4f7c6eb4d4d8dd2)) (q (ReplayFast.packedGroup 6 0xa8c953479d87b61e7446dcd670a624a7a3cec01b07ba03ec1ed857f0d3a1a9420485f10e4601dc02c93f101761c744108775077a04d412688db165a030c07e869d0d4a10242f8801b0dae1b543ce85c125be320a3cec01b07ba03ec2bf840900ee016405d871f10461e9c36b8de123ee381c1ea879c91b71b5c36c94271b11110e221829c8aff1a7435284090be21b5c36e86d51ab61a0470c85c125be30021edc0fb0e460f7403b86d507b615fc9eb88db12ca35240f692bf0ca619bc6e4496580ee016405d871f10461d9439c83bd07ba006c36b86d9070e23440b481650012060c13f82a3054e0a94520860d80b202ec38e88210eea1b54126860c91b703ec391807700b20f742bf93d701761c74410877507b60ef436a8d5b1b7e09340f6860da57e03f4329457f81f61c8c1ed83dd026a15fc6da85bd1ad915fe30680fb0e460f6c1de83dd00ee016416b80bb0e3a1c8441088150eea1d6c2bf86fb1a86093407e807700b202ec38f88230f4e0f7400d86d50cb2194c06192bf098e00349654723834a116c46d43db87b61c8c1ee93d7077a006c03b80590dae1b6405d871f10461ce43b289651a920e1c468816902ca00240c1827f05460a9c1528a419916308c68f49658e4220543ad871d10421dd402c86d5049a4ca42dd86530cbe19bc18783a91b911c8e1ee80fb00361b5c36c8dbf070e0f341d48b0c87b7102407d83dd003601dc02c86d70daa183439193df1ada069405d871f084e208c6c38d710e721e9c33791f727e619641ed80c30f3b111422f84c68c1b0ef407d86d50db2356c6be8dbf05c20204179829d034a110e1518964877b03ec1ee801b026a1b5c36a8d9d0c1a1e746d692d9000a351c1de84430fce35a4305824f147d1f9e1788b2c877b4b646a380051b5a1b5c352869d0dba1b5436c84090b8217c45ff8b31147a09241de82790c1609f46cc8a8925860b2a1decd6905e20ef23cec60d01f60f746ce93591b5118361ee860d07ba03ec6ce86d50f3a0bdc32c866f1b511e761ee8d8b034a30ac00d8077026a016436b86d50db21bcc05d871f10461ce43ce8d93088616f46b493ab28491e761ee8d8b034a03ec6ce801b00ee102439193ab02d210b407b80f9185903ee07d849d0a625062221c6d70daa4c8a07dc4af07ba006c36b86dd01f61a0422192d925c20014520842b07ba03ec22192d925c200149f58b1f095e1b743408077026a016499a81350db21c7c41187a70f3a4b8c6b4479d8daa1b5c91d8d99003601dc3058449096a300a221c4af07ba1b7407d86810856006c09a86d70f3a1f9c9d48da108861ba46f7444381f61f9c9d492d100ee016400d842b095e0f7436e86810f3a36840d280bb0e3e208c3d387650e72054c36b86d908851f9e09a86d71bee03ec9f8879d095e0f7436e86810856006c03b80590daa1b643f38dcd1a92368433092b5049a02042dd92a70ebe0a8c9b947e781f64fc403b805901761c7441087750f3a12bc1ee86dd0d02006c36b86d90fce19843748b35074e0c3c12685311abd1f9e07d801b085612bc1ee86dd0d021e743f3806708624f6c6f24da18dae1b546e68db51ada198491d8da0a53f1ba46af496580ee0164407c24d07524aa2221d29f1b124ecc2218b35096a11123f3c6a50d3a37ec2f892b48f3b0f7407d860d9b1636b4298879c81f704d436c935f095e0f746a681350dae37dc21580fb07ba006c03b813500b21b5c36a860d1b6a352491d85bd049a0b546dd8d6d017607b438f92bf1046197432987390f4e031c061865f254e0a8c15382a5192a349c02680a3013e117c0c1844904fa0592306c01b0dae1b643068387165d18361ee84af0dba1834342807700b210ac07d82d701761c8440a875b0afe35d403385d30862106c1f08d708aff04d436a82f30b7a19742dd857e8c1b01dc02c842b01f60b5c05d871f10461e9c39c83dd00361b5c36a86d90ca618341c38169166a002c00484b5257e11144b2460d88561b5432985bb0cb20bcc03b805901761c8440a875b07ba15fc2e98d8681fb197c1d4830e81f718e41ee801b00ee04d402c86d70daa1b646c58d931856069491d85bd1b324bcc6b493ab1a8e1bcc0f68b33257e02ec3068b310e3e208c2e187390fce05a441480fd01f6203a96fc63d17fd4ad63308c82a567362c3ce8dac9a9b1b7436a8d4c9b4336ec3058c02997b18f459a4c838dae1b54601864518012906330825714812c7e9f88b1f25c130b666f8da1028232f21eec01b026a1b5c36a82fb07ba01949d482e9185a320c95a935325424acc6e684a71c4603c4067864712d54ace95092b2a56b320c1748409094612a471192950b7e4d2a711c6d71c2237fc999858899071b5c24e84a10936506494f858925e64ccc6f34c2d985a320c0d292db27a2236a641c3dd05d204d436c83c3190630b41ee82e92752019417d801b026a4d4c96f92b5260a388a96fcdbf1b9a03c494a92df019d4c1636b86d926f9388e9de8d889ba31ba46e84c8387ba0ba409a86d9078630b41ee82e92752006c03b813500b2388c96880bb0e3e208c3d39305190614c40ac4c8380ee01641ee93a905d230b471192d10176019400d81350dae1b64641937d870e234437480cf01e23862982cd6d1b7e373494a8d3f1b7530b609a86d7185a4b6c6fbc58d11b530b61ee82e9026a) (q (ReplayFast.packedGroup 6 0x3f42c4842d272e345207ec00d19fe09340ac82f31a0607b4251807b05ae036402c86d5003602ec3af871d0b762084329877501f90566204800d0d4a1a7436a865d0cb217b433787ba81f74f5c9fe8d6880d700340be81350dae1b5436c80fb02b2341c6e6807f030200aca02815900d60b9c6b6415981f604d436f86d70dba1b540b293a905d2056446688d1095e020c22c845d268a4ec21edd2ab001a05f430586fa82cb1b5c09a858d01f6003409a86d70daa0f6c041845d00561c1c0b243db81f600340be813507b60564173941f279e236e955872282b31b5c36c815891a30034a0b48cd801a05f409a8d131a364a549ab43bd8dd20ef2405cd510fcf0dbc67447a79aae1e761b78cec8e4733ec1b78d668df7350c2dfc36f19b915fe0d48cfb19da0f763058cdc87b700340b2cd1b0dd2345a07dc5bf05da003409a86d70db203ec689815980fe060400e815881f7003409a842b02ca4bcc07d8d0a82cb1b5417686590ce200340b2807f1a31059666c806705da04d40acc0ed019d03ee03f80ed276101ae00681350dae1b5436c8d071ada01fc9978180803706a40d68cf72556345a006c1350dae1b5400d800d01a2036406d80fb02b232446ce807d2586370c0b28007000a1f9c6b4860b00d628fa0b2c2f9253905661b680fb801a036c06c80fb0afe0f6c09a801b001a036406980db01f6059406886d70daa0f7464a8dcd00fa4b0c6dd860b12ce033c0ac8a3f06220c6418b8a8b18062dac1e487950f2e202c8e743dd8dae04d400680d10db2006c1ed838711a22334067815907ba283a37bc3671acd0f6e00680d901b603ec1ed857fa7024aca1edc00d01a6036c07d936727f64fb400680d32812036c9b380fb267604d400d83db280e019c70243dd862e110a1edc6d70d4a1a7420485c10be2258470241658dae1a9434e86d50db236746df8e19194a0e1c3748b330c1619146ff8b312476388c2f840fb81f616fc00680d9003611246c540fb801a036c06980d900361b5c36c8d9d1b7e32941c380fb02b23854507415980d6003207dcdbf06ce356a006c01b026a0f7400680b90afe056400392d9000a059407d84ab19ca1f9c9e2824d07b505660ac857f801a04d436b857f27ee37aa2bfc01b07ba11261e6844387524f9a1dec6d70daa4c6a172c6d723f638a207dc00d254203ec36b86d51c32384425584a7186648ec6ff4165a64a36b2006c3dd00360ef40068165000e4b640028b1f05ca095c1edc05900d21b5c352869d0daa1b645078a3f0c8a09f4305863d147a2a6491d85f085cb0f74006816525b22c7c0028007077a03ec00d807702a604d402c86d70d4a1a7436a82e50fce350c1268a3f0c8a18f451e85f108121bec5a392fb01761bdc95342e585ca35f20b2c00d02b304d4977400d877a03ec1ee801b00ee04d402c86d70daa1c8c1ed93a927fa02ec38f88230e721d943d384430afe05640b28dbf1b9a36d491d8dbb12c6182ca0a84490016003422f81630502060c15182a7192a03940524165a7fa1c8c03b86d70db20e1c468816902ca1e7400480f7030609fc15182a7054a236c374923282b315fc22180fb0e4601dc02c83bd07ba0f6c9d493fd01761c7c41187a70e3a2084389801b0dae1b540ac8dbf1b9a34fc6dd80832586363c64a41598afe110c07d872300ee01641de83dd07b64ea49fe80bb0e3e208c3d387650e72006c09a86d70db20e1c468816902ca002407b818304fe0a8c15382a50f3a236c374858d02b1236e66a8cb11a8201444b2479d8db21b5c36a8b330dba1a0465e8e188aff110c07d872300ee01641de83dd07b64ea49fe80bb0e3a20843ba801b0afe36223adc065271d15fe6b693fd0dae1b541e683c704ae4a6c5b5444381f61c8c03b8059077a0f741ed93a927fa02ec38f88230eca1ce436a82f7088615fc32e85d51b9115fe17b806507ba006c03b81350dae1b5436c838711a205a4004827f054e353432e80cf0baa0394657444385ee4ea436a8c3087b703ec39183bd003601dc02c86d70daa0f6c9f880bb0e3a1c7c39088211046205438487390eca1e9c3ad857f08861e746da8d491b9a48ec1268dbb265250542dd83d323fe36c23cec01b01f64fc439180770dae1b5436c8387166605a4004827f054e326c3ce8cf51acd1e7607d872300ee006c1c3816900020164126806c888715fc07d872300ee01641ed93f1077a0f7400d81350dae1b542218dbf1b6a35246b6806724762cb41268dbb0186107c04080bb0e3e208c3d386d50db216ec3af81e7001a0a7c22282a308be4a9c32f84c688870f6c46d857f01f61c8c03b805907b64fc405d871d10421dd41de801b049a2904221879d019616ec54486d70daa1b64322863f16660e9c1874a89883e37ea520c57f07b6006c6c485311ba11e7604080bb0e3a20843ba86d50db21d7c0f383a9053e0a8c183444381020ef436a86d9088515fe07d872300ee01641ed93f101761c8440a875b0e3e208c3b28739077a0f7400d84090afe1e7452083871a92373412685c12651290634e86a50be2006c03b86d70daa1b6459988d102d20594598800901ee060c322827f19aa378415182a700a632c44b2c0e5013d1e7634e83db0d4a10242f893f101f61c8c1de801b00ee016436b86d50db21e746a48d6d1b9a093404085c117fe1d7c0f3863d053e) (ReplayFast.packedGroup 6 0x1b6414e82a305421a7435285f12656079c13c845b044e0dbc6788c81075e2c7222dc07719f6386499d93d91bf603e422d45bd81e2033a1edc6d9001a1b5404082e707b60a822bfc6e918e1117600686d90daa020417382a1003e504c32c445b87aa00f423180d7011a003c9e3871688b31b7436f84950dae1b64a078cf11902107623183af16310f6e014801f02750e960028c4918d2311461b82e1007a118c06b836da6a20232006c00d05ca01aa180c24300e10b961b3822786d2336a0b2c26b00e104d60028c4906de30fa035d37f1a91006e299940f06de357a006c00d0036505c0a1806a81fb19ec2ff406b800a1b5c36a86d918ae318c63c83870c162ccc960934880370034031800505da03b406792c10286310400286d70db24d249e98c56801b00145344007a6de341a002c6d9026a006c97481350dae1b5436c80fd0106059400d800d026a1b6400292e31a050016035800d1a0a33fc12686d50dae03f491d8d0b0876006c0be86a50d3a0db400380050be24be450989f5255a4b0c3dd40fd803604d436b86d50db2089c03f818100524c9c36b86d9044e01fc09a8181002a00a4035801b001a05f41b68007000a0c0497292ad13e62a0410e835101fa182c1538c9e81fb1b5c36c807f026a060407992d50306006c981806b01fa02ac65d8459006a4d52113c01b026a1b64971801b026a1b6411340fd81fa006c09a86d925d2006c17283a527721dd21d2c0d9003600349c542e5803604d436c82e505a20f0a172c2e5003600340be836d0c8e001a1b6c6d9026a4d7c00d42e580360db417882e500f201ec6bc42e5801a05f4035801b05ca0db417882f90602001c02c80bb0e3a208438484590c1630bc6ab436d8db204d41e1801a85cb01ac0068d051a2233fc17284a50936345c9f78d1285cb09340068d1100f6006c09a86d925e2089e9af88d080d70db400dc00d026a1b5c36a86d90036341c03f818100564e14006801b270e341c36b86d900fe04d40c0801d005201ac3ba936502fa01ec1138d49275235b407d860b1b9a0bdc1d282e50356371c8fd8d4c85cb016417280ba874b128c9798db485cb016438e88210e124bac036422780f6003400d93871a0e1b5c36c807f026a06040808cc125aa060c035877526ca362c6c0870b10461c5411381ab1b8e116c9728c9508c6022a113c06b0036362c0068d070dae1b6403f81350302040466087751b021c24410871d05aa01ec02c80bb094a37aa00dc0fd003505960c0802b08b903f636a86d72476003409a93cd00560f8c3838d09084e342a00dc0fd00364ea446886d70db201fc09a8181005605941138de700ca1062113c0fd00364ea446886d70db201fc09a818100560594006817d27520194113860b083235d2113c0651bf638b42ed841c8037059407e806b001a04d436b93f1074a4b54172822700350b9603580fd02ca4fc41d292ab0f4e03f49f8806b02ca0e941ed857f094a129c24d82e51c3115fe9ba82a300f604d496a81830eea4aac02c80bb0e3a208438987090afe16f465c8089191601b415c931e8b7b01ec02c82a3101d15fe66f836f1a8d0f6e95583db0e450e9600681351a3623446828d111a1633fc03d84a7119a0364006805901761c744108709074a14c61b78cd6874b093406c800d074a03fc6c08cb4874b019c040800d00b24f840368cfd006200e40fa802f07c234220b2c0fd00d600340be81652752234495587750afe4f2c29888d10dae1b6403f8135030203cc9558409269600340be8059074a01ec05d8721102a1ccc1ee85bd0c164ffc09c45bd80b234ac6c143dd87ba33ea1d2c0591af233b470180790a124c22180cd991ad2182c6d6416592c21b5c09a858d01fa4fc4035816500fe4aac3ba86d70db204d40c080f308124d2c02c85bf01761c8440a8733060203f403593f102ca4aac2df877508124d2c2de93bb26ea0a8c1d245bf8d3a102435285f100f6381c6768e030ff614244a343a5849a102434e86a50be2016446d92a9254e17041d28b448b7b05943ba84092696016437d941f11b6366403c81ed0ff634ba0b2c00d26dd03f6035800d026a03f40b280651a9a0bdc9798d0b083701fc4b1416592c204d436b858d00d603f40b2807f026a1b5c36c8181003a00ac2de8d5126c6106a2dec06b01fa059403f92ab026a1dd436b86d9030200742de82f300561bcc2df87e708361e740f68079257e12941b78cf68b7b04d436e86d50cba196406780ef0d0a174c40541658de6003409a86d71a2233fc2c6800d026a342c2de8d0303da01ec68280d90036345c98c860c81fb01ac09a86d70db203f403f8181003a05946a682f712c703bc067416581fa4aac4b0806b0eea059417986fb0f4d25860068135119b1b5c2c6801a8eeb04d49728c908df70f54251807b0de61b5c36c807f026a060407992ab00b202ec38e871f0e42208441188150e121bd439984590df60c0666d830102711bee36b86d900fe04d40c0810101e64aac02c81ed001e00d41b78cb288b31b5c36c807f026a06040808d69197636046a141658dae1b6403f81350302007401492ab08121a9434e86d50cba196406782a10b7617b4068866f0b1a1bcc006801b0f4e016403d84a3085635f46ad8d371b3903f600686d51a2203f417b865d02b3175468c40fd80d6003468281350dae))))) (q (q (q (ReplayFast.packedGroup 6 0x3604384870b0e1a208441188150e3a1c543bc80bb011612c4220830e8963117c32f84b108b244ca39bc13d05ae01e439b8fa1208a399c79781ed054e0a043b2c767102a1c3437d4737827a0b5c0d2838706ce1cda39ece47030a38f239bc0791e8e3e9c15380f7030a0a0c22d81608de71b3c37987368e7316dc017473786ce431a391c62d0dcd1c7e40387708de70d9c37946fb81b2360237bc48924091bce070807905ae1a542248e8b208a016406c81a5070e04f47d38257006a03dc036870910421cdc3b1816103061832367c36721a11a560a184488cab18d416446418c5a123a298c079034a0e1c298816088930f74224442180ba190421087090b76208499e4647805a0892320c06d00724f6c8b4453580ee14d2306c07900fa0a1414181eb0546190484445bf8b4e132a2bfc067084114d60b48531850a116e9cc873c88b303bc263441d84961072224d0df08870dac8034441878e446220ec24f1d550f761b383691fc90ec696d800683031e4c3d641658e2603ee4108736800f001c9558647000e054c0be807f000a1b5c36c81b10302007407d8c5701ce05949d48d6d0c1637341adc2f7019d0596003835b01f7001c955841d079a06c497292d5031e054c0be8443088210fc0b293a901f60da436e93a9059601ec36c8cdf1966320466e83c70076035415383dd14c20ec41b643dda7521b5402f88f519d24bcc1ee441d800e054c20e8459048629ac12f844888b31074032800700fe1b5c36c81b1030200a43534449883a4ea40028c63189a11243058c78887b00ac00a8404883b001c0b2835b82a610f49c342e581d209fe0308070844f04040174165800e4aac1724159808e4832003c00727520594a0b82f702b24bfa0b2c00702ca10740b28007044e362c9d48d6d1b761b7436a827f1b9a182c1ad8d2705920a9412889f686b7001462b80e700ca4c5213fcd8b275235b403286dd05ee08e411f81f30baa349c1649347054a09444f78dc6844f001462b845b04be019407386dd275214d496b82cc82cb001c9d486950d3a1b74298857f070e09fc0b2826304b61b341e682c908b20d6c2df8143044e18322dfc2f7268d116636c8d990caa34ca1adc6a90d2a0d6c1c385bf08b21b6469d8655878e0a9453045bf9b4a1166299845884ff15fc298800702ca09fc0a185bf0c1a089c323d3c919d918361b48cfa8b7f0bdc0328443047e17549a3940f279214cc712427f8a620f320b2c57f070e14c400393a9000a1b5c36c8c5102ca0f3413f83c7161909fe002921d1a9905960028c5118c61b5c36e8c7902ca47ec340827e8a63001c0328531275216fc12f845b0dba14d4166804501da01c229ac25f01da0ba429a83308b7f001463c8165036e4b022bfc007275200146268143278514d612f80ed00ca072c3538025276114c600383a5089111760d980ce88b7097c9cf44598dae1b645868b3706fe2a92224c00518ea0ba436a85d50ca910760028c5704c6372220cc1f304410e96074825f00ca0e9435343db800a31d20afcd210509003604091e6800f001c0068d49000a315c0a1937e80370bcc32e400d8036003436e86d702be47ec34083cd0dee0f6c1e384190db20ebc58944198c7a4ce21edc3671a8d089e36a86d9070e089a1dec53523d109fe00286d50db2313463483870c164d820afc01b02be4c020b2c0050afd04d604086dd0daa1b643cd829c8037003436e86d50db2006c04082f3053a0a8400f81f5059e038406786dd001a1b5400d808105e61b6414e82a103ea0b3c070802d003e1a9434e865d0cb204d40b2827e826b06cc09a427f883217b200dc01b04fe355c0d9879c84ff006c0d981b707790596022806a82bf00341b383da80d717d4038401b82be0034035816508921b5c8fd81430035059636b91fb001a00149a4844880d7003437981a500ee1a5436b869d0db201ac0b28d5b1a86351c24d80dd070e0f6c2c4859f083a09fc15183cd0d9e0f1c46192a906f62c5220ecd471a86356c36f86dd0db20b2c24a8c8b08c60a9c53143db883a357a0b2c00d00d64b040b2427f81ce07549a6416580ba1bcc0d2816507b60e1c0f6841d1c22126c07380771b4a037405d871f10461ce43b2827f05464d34951818319a203dc0b043db883a360a0b2c6df0dae1b7436c82cb092a05941c3845907b6367470882a70a66299222cccab083b14cc22443db8dae1b642318a6316320a9c2998da482cb1b5c36c8c8f1b0635f4299841c80d71bcc0d28077000a31246348c4d18a2017406e849b070e07b405d871f10461ce43b2827f05460a9c1528c37188a01f402692a301c230ec04f80f703060582006c00d00d6341c9fc8d1b0dd24cb2035c16500d600321d2c01700e105961ed8d570f3a05941ed8e07074a0032113c60b1a49059600693af02ca089c1b78cf880d706cc035443d86d635221edc00d036e059400683bd8036072c22143a58382506a0b2c1b3001b003467f8d0707b614c2006c6d9001a1b5404082e7054200141d28c5702ca37221d2c07708ba1b6400686d501020b9c150801f053a0a8c21e93a5034a116c20492c10b7a0e940a1816508b20ef4703445988b20dbc6b1416581d2007c00b8164874b0014631800518f2129c624805d0749116e22e86d9001a1b5404082e70542007c1ed85bd0f4e10f404082e70daa) (ReplayFast.packedGroup 6 0x61407b803b01121c5c280c72b06e604521b2cf4701aa0a9c16983651f4e061401d88231e8e3e9c01d80d5030a022438b872b01ee1c321b2cf4701aa0a9c6a982d302923a2c019813d029601b47f291010e12068c07c872f19920d9409c82810a0207c48f44a8184ae3a2a37bc0a10dee0792535ca650dcd29a61f383e50d61299602682c5091a028a531c2c50dcd28f607083c503a60c1c151809e8af316842c5407180e23a2c12b80711d16036407082d714c2422402685791f4e06640508a63029601b48808039086a43b424290fe8af3422402680d901c2355c6aa80f7006a01b4384870b19924b3453181830336074c08b85791fca051488084e721da28f415180a3091a1b9a51ec2d3147a0a0a531c7110e02013407081b51aae3554169809f01420a8c1628307078a47740f24579806a0364036870b259a03dc08b870901f61cbc02c8d5305a601e40d181390fca058c267857923d9298606c82d3006e0a940f5873185021d9c180d2ed00d901c66ab81491f4e01c41288143220a42247f287bb0602037487f407185ae355c0a48fa701ee01c40c1819b02863f940d1830101ba43fc0a7910103a61cc409c85050a0e440c87a91fb244e137c2a847318e624b14520c161147b0e141dd4a1385a60a9402089f480e3355c6aa81491f4e0114070930f01420a8c0a186351fca01c406e90ff141f121c37349f583d60d54140820b0ea61d9a4f7ca9d0dd5278e0c2882c92cf1f8c2c9483581de1312418c2a3043920be26586f7098d20b607b8530905310ac88546f385a61bca323c0190c8d208e03a931286db01d41b6475f80ba1d7a410c067245d207609392088a630b74298481580f634fa252c4a52661204e36c9240902303b4909406b80c201aa2dec0670b79203603a8dd6900f0b6c4f147ff800a4d223fec43524611fe6002920080db0164036416180ee0582046c0750119023e03a808e850301e4140416380ee058a0b4c07702d1022603a8088888f01ec223441780be105a117c05d045d04e602d8138888b01ec222408b80ea022a1abc6b906ad13be35b84ee89db1adc27644eb8d6e13aa142c0790509112e03d844a89d31adc274428380f20a0a0b3c07702cd1fce40e88108fd320743f447c9903a1f223d1c81d0f451dbe414876e8df3205437c4783902a1e0a3a9c8150ea51cae40a872a8fcb2084a0046f190421bc23d2c8210ff11e5e41087a4835f1e5c0d747958f2e1e523c8c7970f211dce3cb87728e971e5c3a547e38fca1f8a3ebc7e50fad1f363f287cc8f871f943e147b58fca1ed23a4c7e50e910f7e40383de8fdb201c3f947eb900e1faa3d9c8070f651bfe41a86fe8fb720d43f647938f261ffa3c3c7db0f0d1d563ed87548f0b1ff43c246f590461bd23a8c8230ea11b6e41886da8f3320bc36d474d905a1b6a348c8130d211bfe406869087bf1e641ef41af8e9a06ba007c6ff001d1be637c800e8deb1bd400746f18de2003a353c0650d4d2596040924e92c3020492849478b3e488a47ac6bb2441236e02a920a91a303bc90a40a780fa029a051c07d01450d7e35f835e919b01948ec423980ca08e222bc08308ad188e36a862284830194120423d80ca08f211dc065047508fe032823e85430204150429981020a6214dc08105350a76040829c918702048f2429f81020a7a1cdc6d9073513e635e84f88a9b1b5c2a646278daa189a2a7c6d70a9d154636b85508a971b5c2a5413b80c604ea050c07d0141027e03e809e814b01f405244ff8d7a13fa27dc6bd09f513de35e84f689fb1af427e46258daa1892314c6d50c51188636a862086bb1afc1ae43618d7e0d82366c6bb0d991b4635d86d087431b641d0439d8db20e721ccc6d90731203e03f91d282f701fc0bd417980fe05e20bfc07f02fd154e36b8552883f019c20f43b188760ec2405c00525cd1b2e36086ca8ff71afc91547e787d2489a3ddc0eb262d1eb603291ca8f4f001463c479d800a31c23cdc00518d91df60028c688eeb00146314771800a317a3b1c00518b51d5e0028c508e6f00146264733800a3122394c00518891c860028c3e8e2b001461b46cf800a315a180c04501be018418082d7208a011406f90d1218e01c41528728817712243734071836a011406f81a300b64344169807900e20f14367818303aa1ccc140828300060e1438a83b9102a0be43908779220e02ec18584a10cbe132c87f47338ece205438a80410e53422490591048d9f06d402280df00fa35549a680a123be0792038c14f220206d402280df00c201f407c81a300b6434416980790de60c1c36781eb0ef2060c8448815019e01c49a682690e660be41628139220e1414983910321fe19fc90a471d85f2033a38ac0f90e561c361b881148d9f06d407c81a300b60c1c95487790efa20543ed80cf0e661cfc17c813902c6441c2bc852f260e440c8fd90fe85af112416b86cf21bd1bce91a82808d9f447c0f6906300ee450c16a813d1f761b3c7b680d5054e00ec0c293948d9f418c09e8fbb01ee447c0f6807722860b5402e8db700fa03840a18ebb01b2093401a8d810e121c2c41088230de21d5c3b18729001e4ca414085af06c60a8c15290a3009a027c34ac1830963045c220c4d323d10b5e22486950de61b3c39b90511eaa04f47d88185218e3a7412680d900ba069403b803505ae)) (q (ReplayFast.packedGroup 6 0x45205bca69080901c63c4838a801f01c400780b701b208ae1808e9c816f01c4007824b20a2298474e836b1fe202dc7aa803300da1c2c9668145027a44d47d880f7030a045c27391291d3a1da4216912c816f003c03890510496298474e836b1fe2018c16b81b500fa0384018845b016e069c89b871d227604f47d880350df61c2438587a50455127e015813a8457414407b807705aa08ac32486610af244ca115c05d0b7608ac2e086f5225a0f3c2bf43df87be1a42018c031009601340368fb121221c2c0f483550ea2083222dc0e100fa0b54125836b1fe2018c0da807700ba04f47d880f70df61c2438880fb0fca1c0424f8a3d019e44cc17c913b095a44dc2d0845b24452cde1aa8717811204543958716966b0dac7f84b338b6217b2598c62b0c4d2986038800f06030dac0a18ff0801f01c40f682d514c20a9c140876725da0214007824b06d63f5c09e83010286399a530c071001e2cc40078f2f00e2092c58f8e6714c240e402680e103da0b547d086fb0e123324140836b05463f5c04f80a3166641c40a2843520e52cce0cd8d0f1a2202ea598c13d06d63f5a58fc36b02863f5a537c70919920a141c283c28e1b0aa43864a4186820e2a509c467011501c68228071218d20be070882e941f19d4373445b88b6079224fc49f093a019c896419d81ca067424380a08f771224384476987c2489a3b2c3e108011cc601684028def1aec373449f893e1bdc0e191368def128406782f922751a5617c865a8963070c38e400f80e2092c007448983da33241428363870a0ee2180c0d90df601b40198f0c801f0c0400780d900e207b41698363027a2c6415380330e610d8e180800f01b201c40f6805d05a601e41b58695054e327478680f7006a1bec384870b25da4b7466486f1259a268414285af06c612c42dd83cf08261222258d34302aa12c234ac1ed05a6201c14085bb0ece4bb434a44898afe3dfa22dc52f0306058a220c1bf02750c160b0845b05090c06007807105ae03840da80d9000a0c1402684412546066409e814b05460c041e2836b19d640a437b843515391106182804d01c207b416984410eb24ae44cc871105021bec3b282a301460dac2428f9f1f8a05142444441860a013407081ed00ba0b4c03c89a10b760dac1b186950e121c2c66492cd05020a8c04f80a30306066c3b480f7006a045437881170d7211023b4c005198e3e7c0a28fc7086a02ec7e246958df61a540a28f9e8d2b1bec3b28fc7085a47fc7e1430594c207b402e82d300f20dac7ed8145027a42d41828fa3054603dc37d80350e121c2c37892dd259a26841b185af0d2a013c21990aa8d2b34c40708695013d1d9606c86fb00da00e47e044418b5e1102244c4351f8d0c1606c81ed05a62a0414087651f45003e038800f01aa0c1471e841582862c62184c13d1e190c1600780dd01a201c420a877518c23b7c3dd804d060a0a8c04f80a3033602ea182c2d700e210543dd804d01ba3b7c6308775036a02ac06881ed05a60a043b4899925ee1ddc1b58e55027a391c07b830506120f1437b818314810c1606e8edf036a02ac068865f060a283c0c181d503a605841c283b905f2132404e84890c4a29ba507c04d18c21dd404f80a1058a283a3ddca130f76391a509ca131ced10560a4804501ba0344038841502862a7458f819b14420b14596c489014528861b58a20963f050c54e804501422c76243836b16392a761b59026882b050c1b58fdb14263e7a1e8c62f0591003e03883d103da01741698079153a38f41538807050216ec3b3876b26161c6458f813d1caa068c07c813927121054769857f079e0f84007803f1d8d2c7e71e873d14d6391a54ec14902862c641538a9c96330dac78f4a9d83da0b4c140876b0e320dac7cf8f1f007606140444a6b807602221e8c07107a229960a487bb827a0dac72a46f385a6321c14043d180e20b5c07083d10eea318472380f706d6284c72a8e77009a1bcc151809f0146066c3dd81450dce3b847238a650c5a18c476384ff09ce2f223ddce47142639dc02680e101ee0dac72a86f30546028c04f819b00c606d403e82ff0f7605147708a6b1dbe12242428ec709fe139c5af871d0c4929ae330871d1dc91eee02680e103a6027a379ca131cee31843ba80e103da0b4c03c82810de61d9c1e2872b06e21eec0c1819b022a010c5358ec68f770134630877501c206d40f2809f0142157c531464185f20f021e8c0e100e20b4c0228a9d05460a9498780a30306066c58c80f70286053c0e9836b1fb640a432083d1205609a43dd43d183da017403c8485202a010c27381170e4e4b7437889a1079e0f442dd91f9203928866758ced0dcd190617f864120551eee46d848f0c5a18c452a464184d21eec46d864114412c766768ceb0176409a58cc14316270dac7cf4b0d85f20ee254ec0e105ae01c40f682d300f20a0437987670e562a741b58371154a03dc509811500862c340a18fdb11b64052586c14320552a960a18f9e953b07b416980790de60f146e9804501c206d40c1930f03ca02840a1855f0c6a0dac67586e69533037c13f430185a601e418386f30ef2000c1804a8b81ca12140514a8987c21012540c1eb006e1cc2411c62f05951c3601e81eb01124e4c140436580f20a940f586f280e301c47a382a701aa0d9454081491f4e) (q (ReplayFast.packedGroup 6 0xce485b82a30cf619c414090b30e1a42e2000c00102be0022045d3a3011500060578009049e02bc00482db03da01e402e800f150200040d283891eda00cc03687090e16332499b92cd050a0a040aa815d055204f404586f121463eec22f83cf022e13941fb871d22d10e260d28db705b607b403c805d05f602141eb92a31f7603dc01a806d0e121c2c96e8cc90de24b344d08285050216bc1c48155022e134c37f876d08b60aca1efc19b0dcd00060078009015e2a0416d81ed00f20174000840f050a0e1c1c48db71eda00cc03687090e164b743f29337259a26841ef813d1f750f7e07d83de881f0b6c03c805d0ece266497692f5275a01b44d080390066103c2dd8f7923fe3dfa000c00f001202bc54082db00020f5c20944d785da1922210c62d0c4d104e03182db03da01e402e92a31f7603dc01a806d0e124b743f286f113420f3c209842122e5000616d81ed00f201741c38001050a060c3b38999271a4bb497a93ad27c201b44d08039081e16ec85591ff21590f7e07b81850de2058c04581170b5e104c26b83f707bd2a0616d81ed06d6401c1c38001050a060c3b392ed27c201b47ed8033271a3c7a1ebc2a3057e2a0485140af8012003c05783d7163f2c7c7334a6b85d60f021ebc0ed07ad1c364cc84a127590f5e1eb82eb07960dac72a81bf078104661e581bf05d60b6c0c1813d028a391c39e8ee101ee4e3473b824700820d5424489f50e4e0a8c08c809f09ce013c76343d78e1a0f5a389c36b1fb51c360a181b507960bac16d84890e262a9438683631fb609940a483311f3e0a8c5354aa5830a052458949e3848e3f6a1ebc14307ad0d8e0da83cb05d60b6c0f681a301f20d8c18243d7836a0bac58c806107ad02be00780ed001202bc0afc36720c502be00480af03da057c75d89e306de2ffa0afc15f154930ae17686710669057e0f689e302bd300e04281850a623aec39e836f027a3952298c15f02923eea0afc36f028605247cf40af815e00240f6815f1d7614c41b780f717ff395409e8e46895b12b4552c143088512b60f6853106de03dc552445d827e110a057c0af0012057c75d8e3d00fa0dbc72a83dd80c611720afc00902860f7422140af8306002400782ed019a0b6c0f6807900ba30ac0f280af0b422ffc75d8ee51dc60e1c0d284ad02bd2ffe0078143185a0f747b640af801e0bb403c80af180630b475d8bff1dc930b69878045062209fa057d17d015e3b7a615c31318560d9c7b64c2ba61e308e1b38eba980701e47b68f9117ff0e1c0d284a102bd1cfe1f085d30afd0b76078867b098d0026007875300110b5e33c86e6850703ec39f400985063a2c86390df05ba0b5c7a380d318061c348448033208a002400082430e26022c04482a318462ffc7d34c2380121c9c07b89e3022a045c0f3835107f2087402a90ec98070b5c8228f47030a3e9c5ff90de980316840f24bff827a0f72280c67b09950b5e5ff82d70486003c07182831d16355c86390451aaa300c0cc819b1f4e00d460090df05d60f2c2808330980303dc00485310e4e079c0f5811521120d446004bff85ae003c1418e8b03062ffa601c2831d160b5c0078bffa71a095484443b983860ee2418c063037e033a417c5630dcd0006004870900da0004001853080130e1c16e80fb19922ffc004828485af003c14190c7208a20c416b882e8deb0f2c17580e3271a013415f86f48c93192419b42d79d160b5c0cc8fa701ee00d42988bff03ce07ac39d90890e56013415f811506a2087413391049803013415f821c97ff0e1c0d281609063003c14190c7208a060c16b882fa1be1d4e17583cb0c1b06d41e042d79d164e34844803701c6355c6aa82dd070e18343b392ed00da036c87f82d71f4e4a8c025819d0a030b0c37342d78c1a1d9c3a9803703d60d541064283801e0b5c41790451e8e090c86381491f4e03dc01d81850506437c17583cb036a050c7f281a30a021cec39fc36302c1140607b85008507061401d80f705ba0e1c0d289e302c2079c0f5873b0e7e4224395876b008e0454141835110612cde31982cc905f0b5c121800f01d2011413f47a5876e033a3c9c2c10c4e1ab40fc835d04451d8632d86590e2316c431343d9827e0f7216bc00f218e411416b83cb07b23d1c0a181491fca3e9c3b080ad0e2215e601d85788ec3061407c82eb01d21d8416f91070f26422413283390ce244123c9c03b05522cda3b0c70d0e23056484443d985d603a41ec46f581460cdc0cd86498c621b9a1ecc061036a0f5e03e80ce85af437c057c14307b9003e007905921a20b5c3d28eab083a02ba07fc0ff027502be88c836b1fee07b403b82db00ba365438880d1015e036c06991591ec601f45a2915b105e454c2e0880713420a8c3ac8761254626643c98fb5050a192407b803507121bd41ec83d70cce1c14348482f80fa2d148ad911905b6365c6cc841f0b7626843b087930c92197c417471183da01dc16d805d0e223d8c019806d0e121c2c6649337259a0a04154813d21323ed407b81850de2045c04583cf09ca117c1fb914d0e3b01542004711837e018c03e80e10e2216ec38e841f22b617048a9471185b6201c4d082a325724a8c3888fb5168f00d40364b45837e018c38e4a618b76107a51ec04704fd1e9600790d106d6050c7fb4579855227d222dc04106aa) (ReplayFast.packedGroup 6 0x321e267851109d531d62678c74990715c49bb8c818b2a31e63f1883c98eb14449bb84eb0f8220e2234c3f908d131c6091835c8de715943794c6d8d4631a6095835c98c71a8c1ae4c5f8aba13da62dc10102f1315e31e86ec98a31fb44fa4c4d85e20f02624c4d909ed31162928c00988318ac3734c3f87d215fa61dc6b7185a13ba61bc0530805101e416846c87ff0ffc00c8406986711dc2614c318e9a1c143334c2f81ca028a23dc47b07c61002616c7c30f31308e3d9846a980715bc2ca4c018aae136427c4bff868a0e7a29fc57b0a7d2cd61d3838e965b1b5c3734b1f8daa1b9a58ec34506bd1c3604e870c96330d141ae4b13a4fe1f6c3094aa5865619fa54ec74d0fda1852540c6bf0dcd29be148839e94cb13ac3e18a21903e1b1a4fac63d0c25278e34d86e692c71564228854a9063156c3aa482d8fb61eba3ddc7bf0ae21d9e3ef85928eab05cc2a647538ade14ea39ec4d10e731f4c396c7c109d51c9e28f86c68e3b0bc41df47198e961b6a389c51f09d20fd4386c499095e166237fc31528211be634c86e6839307640e480ce8deb04bc1af46f3824a13e2378c2ff055d1a46089818a8cf31dcc1584649896a11aa2f0c391246e1d0a2eec2910c4516be3eb853c8af349fc1a09237072114c694286c689a70a441cc44ad852212261a2839888bb0c94340445b86820e42221c1f50535105603d8075081d104e0978360881f12dc23543f780ee01d40c443ed8fbe16521ecc4d10a790f5e178839726f10d8e3d9874686a701ec25387e4861301f407080ce843b005410e43058ab21542180c5c50fd61a42161c04f01410ab6a0e92bd07c6486a141c2ad03460a0a156c2ad1faa06ac83342ad835206940d68fd8850b03bc6004283834e0694806422b81b6034c06c8f64841b06dc4b1419d8d7e088a0b3c5b10c4105860b091570866452a0b0c427085a45420afcf910b823dfa08cc0450141045631a849681f7042c1a28178808303a40248040817704040d8818f02f102be10f8221068e0d72056c2a503d61bca055c5b90e7100c62ee85e10d61003e2b1928c80131594373400587da0fac3584001801e002400080d1015600146bb8d7900623a7406d80d322663d5407d90511af235dc05780ad212102be7d88d791aee0a1417583cb036a44e433d8337058602bc902818303c902be07b80af05061c9a018c009060200160008009001e00c406d80d3000a41c405d8f2e81f7012c0b040bb80fa057c17581b50b7a41b4213842d20ea41ac839867b090a169c26140ada71a01340cd8118800b000401880d301b60344004800f000a3e241b38f6d05d60f2c0568243081e3e3a056c3671eda2c641e582eb028a3e2c7c78433085a19ec7bc8f7f066e47fc15185bb100d0016000803101b6034400480050096066409e80a1163a2a72002c00f0ea600c4004824f000200c406d8005015a0344004800f02ce067407b803506ce36e410680fb009a428c4fa82a301760f7c33c81d3067503ee6dc80ad01a203ec1ef938d013e0454851420d806a07b4115804d21460d544fa82a3041a02ee6dc8005014a121c05d422b806a07b4115826721460d544fa82a3013e08360c1845b0e5a1d54106422b81f636e4002806904e60f7c9c6419d86ce3eea0b3c36722f900c60048031163d01760da80ce80630004004800f0062299402e4161833a046637380fb85862cb202ec2eb03da02ac05680fb00ba391c39e80f7060a0e14047c3cb036a0efa02ec14307960bac0f680a9015a034402e811904860cc415182810ece1dac3958719162603dc58c80d7030a00ec1b181170df2023c81383f723ea405208cc0ad16322a941b18f9f0af205647ed40fb815a034407d8e4718c21dd417583cb036a1bd473b848906d61c9c72a8119015d05763f987d30a6d03ee06880ad01f6060c1b183cb036a0bac244872702864b6c1eb80af1f3d03ee0da83cb008a050c0f2930f0142157c1618a20808309ac13f4031801200c461183d908b900c600481ed001e00040568031095a3aec4168e46806300c40c18c03008203ec0a18e3c81f74e340a182471ced0106020938d08860dbc4f140419eda0dbc78f40318306308c6018031271a1052018cc230306300c01881430e2603ec58c8041261e045615189f481f73aec1b78e54806314c472340018002003c004822b02ba00c47d8813d166900c612783a320a20bec07b803500da1c2438580fb266e4b3401880af022a045c1a983091eaa0224156876d246e496c1c5816102ce069c268853686134144127803500da1c2c9668031015e42446bc8d770de900c6127803500da1c2c3a88183030a3d540718031271a027c84882a303d24d02142c367223d08ae000822b00110576000911f06ce0022057c0f708b50006004800f015e00040ae83091e5e093c142440f81e24f8a142c0331a1a0e8c16d81ed00da1c24664828506864a02184c15d06110e2683b85c120d90c26071807d05d60dac4188fd682bb093c184815d03460bac002807d01c60e2441883d78e2633ac37a438983420bac16d81ed14de4f820aec24f02ba0c2617582db079606d4244870900da00cc01a83091631057617582db079606d43dd81b50796038c03e82eb000a4f840ae806d006a033c03187130dea4e340cc8cc682bb038c16d81ed00f2017412193910662)))) (q (q (ReplayFast.packedGroup 6 0xf8c029802e92b70ba415b81fb0535253e084813a92931afc90b461b8c360fc422b47d58fda1f524a0c5ad173124ee36c86e6925f06d466a47ef8ade24bc345860f0fde1baa497c56f193a227248fc451092d246e043874d0f6611ba44ec56f0a6d221e31a809d059521d602780a68e23020c04087108caf235c1a78d1f018e031443a889d110e21e448d89230786197432b83af0c7e0dac808491b90ea1b341a78d690bfd227e1e682fb0cc9221e44380c7004a08e446b8d1f018a25240f083c30b1625ec1d785711095221e114834f10ea227c4438657869e35a4063865711ae21d444e80250472347c06280270afe0f0c48d86c9075e3f8487490dd21c618ec283894e9237020403f90cb20920e1c87348879ad2221a44fcd691246221a44ecd69131d221e2ff86cc90eb0d3c6b485fd110e0dec43a4887818e009411c88d7018a020403f899f110e08a48659049070e0f0c873489180fa020418e8215058d223e29092868b431684262485f82920d821a7c8d7069e2244447885f0a564994491889f0c0e347c06380c50d82227432e83c30c8a0ebc481d011112b0dac874485f911e076c68f80c7018a020444a892f10be09f41e183af120522564478d1f018e031403f891b0a5e056c295926512460f0c2c68895123e09f42bd894e923f020403f903b06ce412a48dc3af123609f448f892f9b26248e063808301021a7c3608d80923f020c03f896b0aaa47542a8491b911e347c06380c501020f0c481d0c506d63fba448cd87132d213e2d691e8869f361c1a78996908f1adc1a18d8a869f074c48f834f111e347c4238d4d1122213a423c34f109e247c1a7888f1a3e211c448c0c500fe24ec2c3892e908f223c68f807d004e004c6b8889112361b344238903010e0fe42008922908f156442349239e3a0dac7a2491f869e02f4041807d004e004c03f856b123e35342a788ab11222504427891b0ab210042628903010e0fe42598f7a923f0d3c48f893a860308a4180491f8ade2502455c08300fe156c2a7434f83a60d3a447c0c7004a090444788418d821b321a7cd1f018e0314012834f0b0e21043608241078622ac1d7884ba01a0dac8724841a4ca14a4366888f018a0d3c2c38d1f00fe21044258923123e15b4497c15b112b3f641b590469083347c1a788410d9a223c932850f018a161c44a88ab8ae215ec4ad48978cde132a44ac3431a3e031c062807d112a225c1b583690786439244bc4cf0d6e02f4041808100fe14347ec8ff50f8e09f415382a927ca34dc7fe8fdd0b5618a41338c2a912b3c8c1b58f4a911f031c01282390bee0902420c0c50b0e0d0c03f88971082223c44a815b09a215b429c8fd906d2349c3ec434f810601fc6a68d71069e154435788aa91ff12dc93748ab8d9a24a442388ab12ed211e05e808300fa009c00984050922125c33a84ca869f25dc44d85590dca35c4932850f1a9a0d0c68f808300fa0204423834f0d561abc31388ab109624bc043827d191a35d2455c6b7185a365a423c5591a9a23fc35b87990f86211c643434f9a9a24a4932850f0d76355401180250d6e133c8f487990b561f0c3588c87069e04444554d71818a020c03f86a10b16154a455c08300fe0d7435785530ad649f2423c6b70ab21e643f18847022635c44554d97899e144464384e902220d746cb811307f2211a6cbc3f9115536566168c869b2714ac9324d578abe355a6c3cd8703c225da6c7d1d70dd935b6041807d004e004c3168d6c99370ebc64d4d8b875e34126c4c5670929361e35a8d83a4f220649444d818c4e18a4315865a9afb18e43764d758f1235d26bcc51f250d35de325867e9aeb0d0c13e8d0507220da478c8ff3030a052c7cd4d71810601fc088835d0b2a1abc2b585529a5f056c69786da9aaf18c46ab4d6d880a125a6b4c07d01020c946a14d678db61d2c0c54d6385520a947b04d5b9e6e0a9c84a4d57810601f425e84949aab031c06280830786001a69bcd3710bd354e26884ea9a9b020c03f85571a99354613e843f223e3fc41b790c69a9b13642a84d49806601b22e5c5cb0d61351e3a687050cc5350e31982ca9a8309f41c886111a7f1fb43c64d3b810e3cc269bc15b12d534ce10a82cc9a6315bc8f74d2f8f224d72695c0d326aa01b2693c7910719349626584949a4315bc29c4d1f8046031409d4d198e0a1d3268bc4d11a2b1cb44154d13985a13a2687c2ef03f608ea686c2e903e6096411d4d09809e028a683c645150f49e45434d0584fa01c2100c20104061ac21f6d1c90a3215b43e883ec99fb07cc12e823a99f7167c2c54cf981f2330267bc12706c133d60dd839702f133c6076805c99db157c23c86e699d703b40db80ce99d30b9c15a81f5053120ce4198eb3049e4362419c24b04ae3a4a40bc833102d339602a80b692170fe44854cdf9f6a3edc3058fae99bb03bc0708f0e99b710d4218901899b3178c1204cd78c16111a044d3a30111335604082f1019d33463168622999303d407c8efc998f042c3814cc180b64c2265ec055005d32ee061865899730c8c31a8cb5812e0b2a659c2d303d60a941404cb18cc20c3a082c1b9020a04ea657c1bb072e1c72655c39712c1329630883a304f20e6264ec7d7107a0cee31e86ea86670cec0618332993709f431e9126992b14ac3694c918ae2209a645c3691fcd) (q (ReplayFast.packedGroup 6 0x294437829b053e0bc417982e71f6e22644398407141e09c2203c45f014a028c026804b1f6e3424341840709fa1abc0c8839a9f6f01dc03d81912071101e03d807500f2226443985f5130e16b47db84070c293f6e0b9854e9f6322e461186791f16117c3728fdb283a115c00c83e307de15347d18fa7014e065427e88b91f16117c7d880a69fb73e2c22f8fa31fb3028c7ebc01908ad3f1e3728fc382e63f062a686af073d3ec67c58fb11f6f0fe44934899841222627d8c07700f601d403c846d209a1ebc0b9923711aa3ebe03b807908b53e9e0618f63853639de01684568cf3262445c8c230d7201d403c8fb71cee3d8c10386db0cf23e9a7b1c07900f6424403a8f551f163e8c22f8faf014e012c7b14faf80f601e403b905100ea3d540ca8f6386aa3ec273bcfb71172308c7d78fa300f601d44378fc101860a6c00b802d03ea0e2433b80e31f1d0e2603d80750712381c79d8f63048a21cc07382710bea19a44c3857f02bd0e267c5845f00ee01ec06f80a70322411473b887304e217d433489870afe0e227e0c8b91f16308c7d1886f1f6e3ebc22f807b00ea3f047eb8fc7043e3f0c7c74fd780ea01ec33b8f8e9f8f01d403d8f3b00ee3cbc0de8e0700e63d8c12288731f8609c40308fc50b421a0a7e2c2f3019d3f0e03a807b0bea19a44c386451f213f064378f8b08be01dc03d80a50146005c022804d05360b9c0c890451cee21cc35c807b00f209c4755c5f51f76261a73bceab1cee093484c4eab848a09247554fb79172308c7c58fa308be01dc03a807908ae5074016801907c60fc41f485471f6e3ca4826904f185e108c8294fbb8b5a2a727dbc07700ea21bc14f829b01860bc417980a307363cd47968f270d463ed62e085f1130d3ebe7c58fa308be18da7d3c8991f4718cc4c64c23984622e21b1c41506c60fda611cf8b0d7201ec03a874d184612d47c54f7b80f625348e489688c9301ec03a8f7b0fea1ed43244fa182e63b4a7cfc6b9256d3e6e611874c855f47841574f8b8d722434318862d131a262495b8f7b80f601e44fa4f798bee21027b2c2e9047d3d860f9823c9e8b1ab42f64f37868a0e6a791c259273d3c762ae84f89a6f10ac6ff47fd81d20ce23afc75f1dd61ff4778475f8ebe34da772c11318e9022601980888233037c08c4ee384ce0ad476cc1f504413b4e26c854c9d6706f462d4e9d8d6229a4733c5b5005d25961cf83c290df07ec4b2408981a60224036410d821a1524381472b90de09343954e558a8e1622723c62d0b6e113c3104e2d806a03640364e2583e6090249ec04f013d245e49e89210a32245a49ec51f0a2a24f2711c56309f9349e0f48d2688f3008400884790805386693d85989c2b1af42964e118b461b9a703c07500f63d1a702c1ab1c07142409c4dffa32a10c48d64dfb804200442ac84f308011cee2ac84948e57092484b41178076061408b41658e561cea021c04302c937de03380611db63b3c2118eea9bdf108c72b47ff8ad6032403180610042007436b8721279a1c1c28487ff126d37ae00e80110a4e04ca6f3c2ab0119379613e91cc9bc318fc6ebc3a90dd9374e8ca843323653746213842d234137266f484311b9d1d7e216842b237907b60f6875e93430b6c4d04dc38ea21dda6dfcedb084a3b3a6ddc4251d5136e697a822e9a4f09146934db58042004435e84049b634c8439b4dad87621dd2232cedf08ca38fa485c90b124936a6215902e9a6f46b421a91b28bdf1afc8f845eb8bde1a7c2f54cf988a218824a2c635013a126245dc1a319f1140645d85290a02251469b850100ce0194215843111e643aa69bc06700c60084008836b080a10ac2189012928b25140648061004200442c584051d9925e62ac8a80928b1404064806700c2108c2c58ed891e700840088404917722ec280806700c223cc777842b236124ae26784e89177140447984291b4921be8438253219d216e12282491d5d1406032806300c223cc2808e5b06d63a42280c85b24ca216c47980bf0d821b4c280886f0bf2132c45d486f90de21dc2088da48a0302fc032824f04ae442c28090d691e703242c548978dae02fc262926710e302fc26586310989216e479885b0192019c03280610b1624ac2fc887122163a4487d867b21ae095c6c3487190b623cc064858b125617e42dd8945112e19ec438494580ce018477491ab049e361a495c5bb019602fc03380650996196c88591ab0b824702479c85b0192162c05f88bb099617cc4c248bb80ca018c69b485b908203242c5850f019601940318da510b60f0442588bb0822251245dc3a911e5216e064858b1b4a14a428786cd0d461b044a2841112f224ac2c987df0f7e074c0a58c8710b60d7408988ba928b03242c58065127a25142c987dd23ae1bac2e091149b4b019c032806320460dac87d4da18dde259e4b3883c9b3b0ad41984d998ab61b9a6cbc41121f9361e208886e90e3261403088710b821044437824b049e3ad2438c87100ce0184125824f1d5135d626788270b2635563e287dc9a6f442c1b5902e912f02fc44b419d833a0b32693c2d50ebd284e35586af0409059606b81a7030a14cc509816502c532360f482e3045d30b6061865c82c703dc0c28162933f4a4411c498f813e47c405141698a6605a24bdc05b03564e224bbc0e10322027a4b5c0bf017a) (ReplayFast.packedGroup 6 0x31d41bf8b648bc327847728be4817f145436340578c7a2be201fc03f0d1a015c49088990dae156421d827902a63ec404188b519ea381c37386b90bc239dc05f81131381178635c89bf017e044c75540bf999e32fc3748cd280af1a342ac844d0dae09e4041843b0dce02fc70385e1051a05dc2ac80568bc300444928899131502fe36b85590dce0a340bb868d089a020c25e85a90bc202fc04b8fa3005d178628781530106214c03080671bd6249442b85e1022633142138c3893371fcc3f8498b80ca1a5c34980670be21ae44c588571346266c089863f19a51a360a9827908763e9c583868c9f6f1ad435b8ad89f6b18fc376468d95a21adc3464fb1916a12f40d8817900520074150942105e61a02583c0831f4e22d467a88b7160e0f327d3c559089a020c0bb828d116e015e429802f097e025c02b4fa389820c9c24c8055059d31463a68c5118153e866098f9f86fe2dca7c7cc0d06fe2dba7c5c40509313e2608989d89ec70dfc5e14f5da46e1f721c8c6db0e9a1e443f683909eaf28b41c08bc29ea335b45bd4f3d860630c24c5c74d18a2262a6dac37d145926fe2bc89be8bc3044c2779263030d00fe041803f124236d42f04f3b86ea2f0a79cc5171751374628b8baa9b6b22d467a84cb19260db2661c6b90af22c2265bc37516f9324e19283cc98ff07ec17782a0960f06c4a104921802e005415080cd02f122d606180c1054200a40bc4899820204ca430cabd06f22c1a2f0c5e10ab2126422684048d1b1d3493f87ed246e0e446f38aba86db06c40f2403f8bc2156422686d701060a8c0bb8397051a1b9c01f8853005e03bc02bc49900aa03b4167403f8d76117c0088133113211c445b868d00ce019403080570d7622d401f811306ea218201fcccf197e330c65b8cc5187206b401f82e10952034c1b648b580ca018c6498c7f06de322244ccdb509311a361ba89308bc315642268085056e11dc04d80970bc2020c0a9868d116a484444c48b599ea0f32429c28902ea033a346c8b510a6359c49045e1856e02143468dd10bc12c961d7935d27361bb22f0c5e115a1270635c927f0af21f6c4fa8b248bc31ae4041815304f210ec2f08f390db627043a581889e731a0417982a1003e22622f0cb2313960d042f0818899eb0bc467a81bb003a033a771c6b91d5715e45914dd1810605dc1468925005d1a3635b82b7010a054c13c868d1ba205dc75549c18af249fc4e087db13e93aae6b38e778af226f272ac37f13c138ce1bf89929acf1adc0898d669c0f0bcc32c4dd199ea0f346e88dd3836205e26e8c17503c91a3615b86d704f210ec6e9802902ee0a841798dd0872318543468391154d374635b86e70d021aec6e84de7966a2aa26e8cde70a6237426f3c6b70a3e37426e9ccf5056e06c41e681e49ba32c1c5828d6da56e27d24c7c6d9131d358e0e0813a833b1b840ce4d5b9ac6356a658c0dd196134de2578d36822f03dc08b4d1b807a379a688cdd11ba51fbe31e87ee82d3069c0b4491f8ab2247a678c2eb19e133ee0db8cfa8a7f135429f481589462052252c05f0949342e2ad8fda9a07155c7d04cff80aa3b8a670c1bd1ca925162b3894499b3157c6b64cab85ee3362611c3a90ddd2a660e18640850b06dc142480d81a62032461c0770daa1b5c03d8d112476342c03c8d03275233fc6708d1b0d4a1a747da48738dae1b640bf802b0daa4b4c95e81bb000d1ffe064806100ce1dc436b87ff0b1a1e7233cc04515310e2617788c2857b186423f82bd02bd09c6897912b084e3a7a0afcfa71fb101ae035862b18462632035cc23131a19e4138806b195601d403d8f8d11721b9437086dd0712057c5078f8e871301d403c807b1eaa18cc43780c30536005c0fa8f3b10e60cb41c44cab8c6601dc03a807b1e5e01e47aa8f8d005a0a6c65582f31eda1ba47c8415f80ea01ec7c4815f1efe18cc03c8f55117238cc79d821f03ea381c14d82f305ce1a0a719c06700ea01e403d8f550c6601dc79788731c663e447038683284206ec3748f6c9c0f17d42bf415f80ea01e403d8f550c6621bc45c815f1e7607d41128047085638f20afc4091c0e18cc03d807510e610ac71e80611c66057c4c385f50bd538ce03b807500f63cbc03c8f5500e60bcc44cc1b1019d01ae45c8c231f16117c7d1806b0c6d1d56a0e845709b20f8c27e406b9172308c7d182711f16117c37286e10dba01d403c806b1f4e115c1f183e91ea23d4c3aa8a0f1eb91d5603a807908463d5a335d41d08ae00b41f78755053d01ae45c8f8b0d7201ec03a806b0cd612bc7cd466b84e222e47c5845f00ea01e47ab845707c60fa47a884231ea501ae45c8c231f4626247c5845f0dca1b8436e807b00ea01e44378fd700d612bc3358a0f08d6115c3d783e91f6101ae45c8c231f4621bc4c48f8b08be226471982f308ae0fa40354e339f16117c7b1406b80d601ec03c86770bd638ca035c07b00f21a0c0358e33930e3e7c684489991723e2c22f8e771172308c7d1827113123e2c22f80750536089417982e708ae1a0c1f48eab10e63cf479c842b1c6521ce44c88729d571ae403d80791d553ec62f587db130e34262d6861484e322e46118fb101c209c2203c68b0a7909c64c48fa31f16117c31b8f8b0dca1b8436e845f014a01dc03d807904e20644828427188be028c0268045002e))) (q (ReplayFast.packedGroup 6 0x170c5a18ff1167212f422e837f161d170e13c843b15c217cc59e85ad0c8a170c68445c59cee2ec44ea81130b8a2ff43bfc37f13722da22e2cb2f068209e421d8ae10bf217cc51d8bf70b5a191468487f10efe1fa41ab82470b893e8613c843b17f23e8459189cb02b6116c3c787d70a7e2eaa7d0cbf904f210ec4ee8b3f17a3056c1ec925f08b52b863ea867f05ce252a4dfc37f16d626e619283cd03ba24ba3eac2f312950e460b7803f0721101e20386870d1218543ea853c880f49fc54e925b080d0e4613c843b15a21adc93f925b13720e445538ae902b626d24dccaa915d626e40ad83d892970a8401692bc90232b347d08ad48e7b0dfc5b5457981de132a0b7c81102de00fc21d82790af2157c36c86e70d661a6c39e894b137e1acc6b6472d953a1cb441549bf84f226fc4d1827913be044c5708bfb09a22992570c5151315252e4a58bcb06fe07845ae494b95c227742af811317a21344415927f0f82496c27583d90a1e14540a985a912960e6c25f892e97a314c428a8bd095c33014268927f24b614dc2bd8bec8e7b015c5828ad50a62145457045798af21ae47f989a30d72314439e8ff50fde27527fac6b9022626fc54e882b0a3e1cb6345872c8e7b277c35c8113137e147c39e8bfa9fe71ae47f98bb9179614c428c8baa9fe71ae47f98c130a6214545ec4ff38d723fcc28f85309fe73f4c6024ff1996e134428f87388af315e45778af90fde2ba22bccb0515d62bc42bc8ad49fdf39544e24fe782a60e6a7f2c71903193f7628e873d8e7a32da70cc4b91c313f6e35b8fd3a3d632da7e5c33d0735170e3f887c10fd213b427584250b853ec631f86ea9f432b5c3f78ace9f17052c9324b039f162f22408c03f257a0fc40b78e070d760a3414486d924761b9c2af847d08e620445818cd30da609040a78f3984ea0ad41394cd38d82179a581c43b04f2381c95e802b003204cc2fb8b031f421ae462886b9134635b45fd8c1913be15bc32281131fa52c0e95e802b003204cc7038b0318121ae47038cd31e722e9493e4cd399a63e8e28e8de78ae21ae493e48119bce4af400c828d044620441674fa195a21adc02b4f8b8c7e2f126f3d2bd0042379c19181cb2841379e95e8021079a0edc0ee8cd4978f18f43228bc6974b15bc2b88ba496072c0c57e8aeb15e218fc2b784b92381330e1be8a4e996f134444e457989a2227428f8cc289d313a428584230b250fb65758af1160a134428f889d24ba13a2180c4112361071e02a840482df00fc2bc816f1bce0adc58881c708e60c041f68371196d3d767c58c1287db10ec1f6430186420c041b8837314390c0695e83f106420c9c010923b15a23d74497828d05120e6c19e86a304720c0433e85ed00350c062f986b714062ba457a84d10b5a19141804f5d88762b445758abb15e213442b7889d1d571f5c41e8c22838f4af41f182b700420c9c36c8499038e0b5a6f3c28d007e4af400c816f1d560ae41118f5d257a0f8c01086d9093213046f34f8f86e22de27c5c56f18093d7623986810d0a17d400d4eab807e4af40b78021059e025c23e8eaa9e7b475c6114eab8db2379e37381c7925e071a0b7c03f257a00ac0b74db586fe2d7a661d2590d8d32fe2fc86f708e61a1259dd25b0fb90fb65748aef15f60fb456f4b11897a0ab23e7cb6f138a2d745b487530f9e1a422bcc2890db2020c19292bd004200ac1f783f107c605bc2bc8b110dc611cc340868519260e4c35885d100352c4636c86e709321a6c26087a5073515e636c8083012e11f406786e7076e071e34d839a82df06c40bd403f810611342ac803f013a2cec75581c71bce054c0b8816f1b6a15e466141c985e207222bccb110d7209e421d85791f152c460418e77013a2c441739421054212fc7ae4b11813a09e416781f5197e085c02a8b49128a12bc5884cc3810611342ac809d1d56379c0b88b3b1f1e330c1674b498d7215e2588c6b916922c4479e8a149f1f020c2268559013a3aac6f3816f1cee03b4a104f8b8d7235b45a04db5810611342ac809d1d5636d46f3c19f0a9a13846f382cf03ea014465f4de79cee03b40e294209b6b071c59d8eab02a609e46da8de70d6e2b427aec0171f15379e13c843b00ad36d656a8abb0d6e1e246f34cc383ea0a8465f80c31b69071e7558e77013a020c66181d7038e3b96a1083cc998739dc17881c7198539de00f80cb054136d602a84cb1289330e15080cf03ea0c8c1674b3b813a113413c80831d5639dc0a9817102de2cec77282a1197e0bc417382cf042e0f345688db5198539de2ac8e769677020c2268eab013a156436b82790876054c0b8816f1dca0a8465f82f105ce0b3c02a8945097a0f3437386bb16763d747d14b3b8d762cec57b4f5d9eba116c3c787e31f623e3a7aecb0f06fe2d0a59dc945095e2cec7d0845b1eba3ec628e870c96772cec5a5851d1f4f1b1c92385989f471adc1c84ee5803e07d437f82ce9d5715640b98e77a3e615324cdc99b1a1137ae4908bc299eb10442e1405780ae2c4a583c113190d00fe01f8b0699a727445f58bd917ce044c31f84b91f95333e91385f0997f0a84065802e80e30d040384b078ab227062a68699165926fe6b68c20934735b45e0498b9ada2f8a490c37f16b922d635c88998226345242bc37116f91a367c785e10d1a0de44e2468d8226) (q (ReplayFast.packedGroup 6 0x133c68a47cf981a14445f245e18d723fbc08985e116ca36545b745e186fe0ea42f0468d8d1a1f3a4e5c6d915a2282437b85550d6e2bbc56f85111395282656889d195f602fe35b927915be206405f49cb95de2b7c4e1c57124f9262e1f484569243460c8bb842322d91f3e2a686af07351a361cb868c8bc32f0c2f08c0c8e7b156c0b9868d8a9a1a6449d41f78ab200847e1809a82df0ddc504409b8042026c4c581f708fa0b2c1668315064205bc1e081bb257a490c3f8416f87320d2c0b7822283ef008404d8b2901061a3425e893b13a21a6c0fb83988d1b1b6437b80210136262c21d868d0e7a2edc35c87cf0752272a3e7cb59138615bc1d18799073a1f5c0a9853a8e7b2b345578acf15b215bc1d48e1c8d1b008404d92bd07c6248424c8085003200b436c86f7131610ec39e87cf07461a324e8c1b1036a0e72490c019005a11dc49082cb064206724d9c4cf179d1f3e1ce81530d6e1f3c6b387990fae0f641bc89d68e7b026c39e8021036a4af41f1843b07320e7434d81531242126404286b70db61e643a587d707b206244d9473d80421cf41cf869b12751cf604d873c93971ae44e1837f13962ed24e1c9cb16b11f3e35b87cf0642088c16680850f32359c3eb83d913851f3e16580850f9d272e2b78a9e93171b6419282c9059611f453192bd0d3600ac1cf895d873206ec0bd49218db2262a04dc083004215647e0817512ba248490c809a937f004400f89a385960b341908222931711dc16b82ca8137020c01085591f8205d40bb844d0135248625e893b0d360e640fb80cb078107de37f898b1241026e37f892101360b2416581f708ee0e644c5c2f90d01026e37f802f01360b2a4aec5590db2020c373832519721a6434d82c9059615341cc8477013605d41da845d0d0a033c32e801f129717d411149218dfe32d406748b79e563cd43748f3290371b042f848118d7a24ea3bfc57b153d1d9e2ca92470d8d089e04184f709f20f8c113473d8b8a05ea22dc571179d05be00c92bc826b14a427b40718d6a2bea02bc5230a362f6201fc8b71c6623ba010c03f04f210ec0b78021026a074c0ea805700e2116c21d881080e309e421d8ad516462d7c5dc8bb3175647243ec8791074e290202bc1d503a6015c038809d0ace0df42e28703033e044413c843b0d6e35b435b8f5118a2262c5a083a718e9171601592bc80e3027403881d303aa10ec2e2873c86fb03344a540718faa074c35b827906fa2d2c0388b8486fb02742b386f706fa054c0be43ed85e20e460dd83be86fb067c0a492c90f3a1e9c37486ce80e30e9c03842878fa21d9a02bc6b704f210ec02b8af6826b00fc010816f03a604d45688921050e2f0a09ac03f02de00840e9813506fa027421d877f072225721bec43b03aa0df42b381d307da0a1c7ed8c0c850f02742b38083050d0fb65b487d517fa2cbc37b83a715c237342f983818c8a2fda09ac09d03aa10ec09a8ae907222bba09ac1d315d22adc0ea8567154e2bec57783a70dee15bc6e38ae105e204d21bec38103a6027421d837d07da17161bf839116e50fb659489be86fb074c2b3837d07da02740e9837d0ace09e4041843b0b8a0a1e37b8ae10bf204d414392bd273a1fc600c8222826b02741508135002e00b433d8405128917165a58c13074e32dc92f8a4087db1f5463f923b170a2dcc37b856f15c238a41f685f316fd0df66028b6b15c217e41be8a3e8703074c04e843b15522aec1d385c516220e02393c0290e05171657587d518fe159c91d86f715c237342f98afd26da0fb66f985c11abd00860b7803f04f210ec2e283ed1396008422dc6b91345008639389d11396171414482790876116c01089f506fe2dea393c9d113960a2413c843b03b61c9c5d88bc10fde2eda393c1db013a10ec393802113ea0e44605472797f627d43f8881b0e4e2fba4e8c9cb0b8a1ae413c843b13a2268a22dc6b908b527464e5828904f21b642b386f70876274401089f51841274636c85670dee2ff24e5c5c51396074c6da85c51396074c04e843b13a20e440ea8f9e93a3272c2e281d30e79272e2e286d90ace272c4e886f71795274621d8fdb03aa134435c843b24fe496c29b857b17b1272e2b386f7180925761bf81d516dd1dfe4ae877e87db00fc1f6816e93730de455c45c5851209e421d83ed13722ba42e2802115a117164fa8af88043134404e8567010610ec3f887f50f821f5c1ec8153033e044427683f5128a4af401085c493731b642b3843b0dee07541c0499b95b21c4e1bc8aae8e1b0de455b45c581de170e0e280ce87db0a2436c856701064af401083e3128a130406786e702da1a6c0da839a87032bac1c08ad4872313442b38cb70fa61f443e087df0e250e06582856715e20fb428f8cb707ea1f443ef870c8683157c37b416f807e05bc13c843b07220d041c085c30d7235b45e089df17a22d022e1c6b904f210ec22dcd6d17f50e060b7839108760e0422d89cb09a21ae493f925b0a6e15ec4e8445b84f210ec59f815b08b61e3c3eb83d91dc50e0601f8bf886831f5463f923b04f210ec7d085c506822c844e4815b08b61e343f68d09177a17ac2fa85f31ead0d067d0843b04f21ae42e287d518fe48ec26885c3137a0d044cd89db0bd617d42f989ad070227824cdc5ad1335170e21d827902262f4426887d50876) (ReplayFast.packedGroup 6 0x3edc56c860f0392360c567460f8c620c94307445d8c6611721f8c0211bd6266c010c03f004218c4a0e43418bce17c42fa823882bf1bac0af8592804300841f8803f0db20d0435d941d055a10ec35b89d91fa62752156c6d923e1078e26886b71a6107260ed81e280430084346803f139612f45948083257a0ab400c80e1131e25dc04f869b073e07241cd409b87c6071a010c68d007e507425e80210136251404e83e3038e0b32429c6450dd51f6e2688aa88d1b00fc21d888f141119ae1bd8a028c1f026c010888687e3183c1f8803f0cd6060c57b81131132078c6048bf908763f72335c3f11f1e2bda1a0c3412839183e01f8183013650722f0c32b197d0fc644789cb0cd6044c01f86d907e2157c25e85a90a1e0d0435b8d1717f90fc608986b7247610ec50492bd07e220ac93f87c10fb6214c2f086390c1e1a2c275850f0d961a322f0c5e117ee3f746034a098d6e30347e98bfc93bb038404f49cb807e50724d1ccc316f9078e95e80191622078c04f49418d261a5c2f3473d8abe2822335c6b7007e10ec93f925b15d2134429b857b15bd00fe01f8bbf0e7a19ac01f843b13951cf61ba866b95a200fe01f86310c6619ac39e89dd0c6218cc35b8b9b15ee2a4c04381131fc91cf601f86330c6219ac4a089a30e7925064a0873d148200fc31886e5010e359c0a9854d07de115a4a0c73d007e18c435b843b0e9a1fb442983751281290601f86330e7a29041ba9261152d290621d86b70c6613b4548473d807e18cc318866b0876290456189b5010e1adc39e4a41807e18cc52d49258ae21baa335c6e50cd63f1a3cac229211914c62d6864519e900fe3ca803f0ab21b6429886f701062b8425e892514822d72570cf6306f22b62298c03f0ab21b6437b879515c214c45788bc295fb146c5d54af18a462eda298cbc30d7214c2575c32b07992b863ca8ad08f874ed434244e98fc61f343e184cf0ae213a2566c3690a192aa635b8d12948324ec0f1869b14812a7619586809483073c19780cf0d020ed45204795807e1e5454e855901060dcc0fb88571326293c19583cd076a0edc9454a9d807e0dd43ca4a4185e60e62504c4bd0b511e562ac879487431abc1d049db865a0c6406749d18a1e14c20afc4af0c7219f201fc03f177e00fc0af49cf809a029a0afc43b02be2b444e5c6b90e9a1fb44298bc324c22ef20afc37515a100fe0af80bf007e27740af80bf007e26d44d1c3750d6e10ec3a687ed13c2214c93089da817f156c7e1403f807e02fc44cc6b708762a4c5cd80870e7913b63a687ed10a502fe05f803f0d6e10ec3cc87b506ea22644d1808709d926fe2fc86cc93471adc3a687ed0876214c4a0cb9f24c22e6244cc6b70e9a1fb421d8a9710a6498454848538b5a191430740bf82be262c05f87950a8a0e741cf83a30d5a1adc57d8d0724f22bd441b8d7d0bc11e5605f86d90dee2bea39ec7990f6a13b61fc846c83ef1aec49d415f82be07dc39e89c883ef057c01f84ed177e1ae44378279131610ec0fb44ed82be2b420fbcb8914f2021c7dd8b130db62ef431c87730bd60ac42fa82091459057e13c898b0876057c39e81f713ba1cf44f086b7153a2c4c7dd85ab0c7217844ed41f782be0dd40fb855b136907de49d86990a9a05cc4da415f807e07dc7eb815f04f2262c0c181331346226427681130d6e1e52276c2790876044c35b8799153a2c4c3e1868b0c7213b427589bf0aaa0fe42d588530bc225024dfc6d90dee24ec54b8b9f010e31ea44ccaf70d6e262c21d8b13153a18e42d588990bc22bea4d1c375017d1e565498b9b010e3f921e4c5550ded07de0158456830f0134050403f8db207dc39e803f030e1bdc2a2839d073e0d2c4d1879507920f024d1c0c108ae006405089a28e270dd4389418783ee1cf40c3803f0792252e6f58ad0830f07dc39e803f0792061c4e28e551369061e01f8083030e15547e0815302ea27446b38085059626fc37f418783ee1cf401f83c9030d1e56061831508ae0b2c00c80a087930c9416482cb08ae013401680a10186039422e8685129619720c6c6451571061e0c38c0d16de0dfc5774187807e1cf46bc89e116fa1adc57d86db02261e543a58187031a054c042839d05960e8c1e4478181ca02821e4c2fb079111a61bd89fa86af09dc08c82ce807f00fc4e5832503ee1cf436c8469177e27740898375183e1bdc93085550f5a30241ab87810f86321c5f04357867e0d5c1038373059e292c08c85f91e7111a64e586b904f207dc4c5843b08d22a745898fbb0b5618e45de85e11e7511a601f89cb064a09e40fb843b1412498423489cf1731282601f89cb04f207dc50484698d7210ec2344a0986ea2e7a4e7c2790c8a34243f6883b0dda0e8c1e6446996261e6431c87b508ba12bc234489995ee3eec57a4853973e147c5ca403f939609e40fb898b087600fc5ae86b9177e3eec5de8a9d162616ac31c8f630bc317cc669403f93961ae413c873d0db210ec01f86f70aaa178428786cb0d1a3eec396cbe10a223022346cc070a222f7a2f0c5e117c2379c60445e18d7217845b289c516de044c6ca45e18d7209e42f089d924f2273c2b888371845178635c81130e5900fe4e5873d010617842aa868d1132143c2d480ef007e214a44cc6b914122d944e284cf1131282650481131ca9282635c837f17ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e945d3438f874e1bbc9cd838e95771314340418d831a2aea565c51d0a2e2b2a6c4c19f038a1c0a6c1c09d1b112ebe091836096eb2b3c1b88b5b96b62d8428e8b7496b714845ad4ba7974e15ec5d74d798daa18bc6cc45c3836e162a0e8c1d10b8504562b381149adb156c2a54d21874e3ed258fc4b3163d11a6270854c82df11a40b74b1f87f214748cc49a38c5e2c7a0b7c9a302dd11a61ba84688f4b0ed43d24d0789be115a5f0c63d24952bf62908afc9767146c5ab447588ea1b9a5d5d0171ca210ac8094b9582e61542559c6d9003e15843734a5d818603041e0499b8c0a179a386c6a324c916d6304923889d718dc3734341868222f20edc1db003d12fe2bd84d514ba1baa0eccbe1003e05cc4e581d91bb90d061b888fa831f12fc067401f8682063c606801f068a13aa00fc34117ae0d0400f8bef031e303435a85b489d70dd45774341831e0d0460f870d1766063c1a08c1f177e266c5fc84eb0e19266e1a0818f183e266c3578d070e1b0dd457b434183a60d0438683410d162eac1a0868b0682341c1bc8b5d09d62da2386c3450d170dd43864341831e2acc57d86b906821a2c5fe856f172a49e45cf883711320cee19d8c2095670d1455945b58af616d2689c5b31ccd16d626a87990efe1f5c1d18fe70a7108ce2da82330bd92f4628d8adc96ab0fec27e4af3805a0882576ca830a192ace5d5834093171a3c29c488b8a32147c53a468b89b2266a304c211043200ba1dec3c105f20bd42f54341831e30345e18c1f0d6e0ef4357833d0d361ab41a59279106e0d045fe84d10d16222c6904341983e05cc2ad88310aa215ac429833b0dd6306c610863903ae262c1a043bd831e30345e186b7183e49e441b8ab317fa1a2c6908609077a2f92559c17307360e8c9bb8be4876f0edc5aa4a718c621262520ca4115e527561bc83751565213e538837114bd0ede1b88ac885ff275457641d78c620ab20c7c2ff031e2f445db418f83ae1adc17f8c0917de13440c78aef067e213c6038f7906e6290a0c7c3451a26063c1ae41d785fe35b40b981d712e6266c357839b073e0edc66a48019b1e20026b6c2ff16de49d46b3c37115dd357e26a857b14ba1bba698c57b1d5614fa692c0831c191fce19f87f285ff074c17f4b2999021bba4e8c5670bc10bfe00f82ff0b0a34946af927508b634c44e886b915ee10fc5948e0100422be2698cd311585357e22d927515d234c635c89d09a4b2de45a78b69087e116c5ca941d1c010ef693f925b24f220dc9bb93a1077a0e8c0a98fca9a4315bc35b89ee86070c0c3324bd38c7a2bda26bc56f0ae22f4a17fc01f0db2159c2f086bb0b0a49d422d82ff0d72274422d8b7919862dea17fc567156e296c57c8af705fe18f4375883724f2368c71381d109ad345e092852909f12a6e3228a9a803f05cc4cd86af139607441cd839f003e24ba4cdc1731062266c2c54d0782e6341a50dc3711435340e17b899e901320242c94ca5868a31c20afc7df106e057a41cc2fd0cc913ae2b784d1068a147c27587d310723294377815307463cda275c7c11a0613aa689c3451a0f204c3fd4cb7a3d632da3ddc51d0f764912681c11106b9057e2b8815e90131f8c4044aa987f22aa267ac1b5189b0e7c626839a99a70bfc3324cc38c7a27ba65fc3f9248932e60fa8b6c996f134429c4cb5833e03840514ca589a23482234c37908d1315e1a5839896b7148c5ad4acf959e2bcc28e8ad8959f148c2908ace933703144cd4bdd80fa020c05e8d2497b3133c5544bbb977614742918bd897772eec2908bdc97772e9c28d8bba98a3489c2f54c3780c601840a84be180fe00944e54bdd8a262f725ecc51717592f462b281250a522b5427c4287a74215b41434b3b8b262cec29d4bb58bda179c11a865897670d145d5c12f06b92b6e2b8856f15b505be0b78abe972b10fc3454b7f87360e740408b7e970b01fc040839c96ff0d2c1a6802e96e701fc03e819e96db0b9c14d4b6b86e6286a5acd27f24b6476a59fc3e308ad2ca621f87ee8ddb16b43228ca50dd92c8e91385ec933703340e192528d1749fc92d874d0fda15bc3a9889d02a61a2c30a8a9f04f2266a589c57b0dd52c461d48c56960b17dc47a4ae18db200bc1a58e9c95ab1a849474a938a161f243e94811831e05ea2f0c6310ded0726319893a804300840e488992839116e2b7845a839300840e488110a521782408c0210aae20424bbc3a926ed07260e48977283929061b88b74941315ec2b78bdc93ab0dc45b649d187522a7a1a0c9cb0d4617c41a0886f05ea0e724e5c39f07360bc414d48118c6220424cdc3a3073925de01088998d7a18c42b1893a8e9315ec5eb460f8d5a0e620e4c0210d7a10ec26c85571a0615340a9893b0c6618c4307874900e226ec56481c914bd1d2630780211a06278430780210d72155c35e893b0c6218cc54b8b9f010e2e7c21d85e10a4e30342598f9a8c1f00842ab86bd127618c430745e18aae13642f0468d846616d4102460f89b2155c1f885e189ee3004236c3e3186d0fc635a89d083931e6404387490f6a11b40c583f5022213f201fc55709b2015402884fc8043272c318802103922b5436c803f07e217841b98a2e87e30dc45af41c987e200fc010926103910fc60108ad0839310ec35c84ed177900fe0108f3b139618c41f88021007e) (ReplayFast.packedGroup 6 0x1afc3898b6106e22b92389c5210d7a1afc3894bad95ca1aec35e8bad0226274a851c6bb0d7a2eea3e7c7cf17852bc62908af0a13f1af45444ceb99d619f202bc0571825426631785b10c45425e14882970441425618f82cea1271f9c40d40098d7a0022848d0890be1423e11c81fd2471422617a899e9d670c14759854aa10f39e421690ae8e63005c398507f868e48e2685c4511a153cfe0de8f3e9b631b741648db09b87036416981eb006e0a9412983071b86082a808d00704a640427f7c6bd0dae3fba83bc56d24912bb657686eea0eb133c9bb85710a222bb22b0c5550ac205ea839c6e50595037e02280de9c0338041f18006a0db014c27b506b9256133c92a438b875e0d0c1c54d1b8b62346a831c56509f9416631f924aa0a3192c0b3504f8c3a0a6a826c2f50471411617982a0a07740ec123825121b140ee84f824b211940e62fc86d2a05f03bc2d4502b8d6e49e2599c6591666196a813c20915f5401e01b9006a0470be432c501d804e100a80bc20105314056297817aa0270a9c1698306a0234f74183500784a601b27fec6e709060b5c7fac0f1098d3fce06084c69fcf00547f34ff1837a05e27f4c07900ee3ca21b2cf051dfe0d947814fe78056100a7eec5bb03d208ba3ffc36b0ffd2ad61bb837315693b960fd82ef04713b4e31982c89cb711441824dff85ee08fa6fdc7a51dca1222556c37906ea2ab26fbc56d0b2936a617b8e249b4b3654017811b06b92e0e36b855b0ded227e36a862d0ded200e1d18803113d2c06095836092f31b3436989558d463e8249bc7eb1075245e1d189809217114c2a5426f85ee09ba47dc7ad04dd239636b8978917b015471348af97060dc4580441b8362106a433c08100fa0b1c43348a58bb647fa438c1f3047120be04082ef019d205e30e8e068f430c8411245c98aae3b4a28cc2290b9113363df87a0826b18c44174011899a04d400880c90b1625cc2b88fe70a1e15c440b44cd914a04d609a89428683133468a41358022143c064858b12e604d46d285950fba475c7f39376826b21c44b9401180c601840a880c90b1625cc28c80110ae2140448b88fa802300740088519026625cc09a88af11ca22f41a048e58a02255445ec37f03a6239228cc0c90b16146445e89730a2e23ee0328063221e0dac81948bd8a022554452c375115d14664b981350ae222bc947837512a90d069328da4826b04d445285190a020d0228cc135114a22f428c8371115d22f64b988fb0a0215c447248a5826a0de41ba88a48a3315c44b941358a320dd409a4897899e142a28cc973115e15c4064858b026a14647f38816826b25cc09a88bd115e21c62b885008fff0da486e413592e604d43ff8da50192162c4aa891700ca018c438910f206632041b786ee90e304d429687ff8a0236a436489370d26019c44b87ff10e223cc6fb8dff1a6e109c8ce48978d26019c6fd8559112e37dc4858d37233924de4b985710ade24da6d4c06300c200740088fdc9053019c032806320223f842e0900488f30f2c13a41358d4225cc064858b1fd21b9443888291b4a15c42b789370a9611e409a4da58ae22552414c0c90b1625cc03280610a0225546d28da906d620a47484da980c601846d48e5a9fd303242c589731fd225542b886b91fce2a7a6d2c5711b491ffe3ff86e69fdf155c3734fe992e614043ff85710ade24dc2ab86f69fcf01940318fe586d20d9c7f44fdd82a2074c0994fa182960d72532c4cf14c93d5e31983250cfd260617d83cc92631774148860e8bbb18bc2ee4917922e24c4288898099630b646584d1b8c563d5a68bc5f51f41045604e8114972b156c5ca4c498aca345a3eac61d0fa9247e06a8d1a8f2718b448f44698ab611a23aec557189101c635c807089270ad43c9449189261b9424840038eba1c3c0368003045d3f6e1918313019d3f5e10a92389fa704ec1a4835c9e3b149c78e4fcb842a1fea675c2ed19d51f0e3e1867c902f205c3634fc78ade1bba7e1c0cd0cb13f0603e8083092d3eee03f80830aa13ede6888ef09f430c6432786829ec71a84351810e81bf037c0514b619ec62d827cfc3a7153d3e6e0da871c97eb15940928b72974f192c32782a0941328245d38bf4862b0b34167831505413e3e2598f378ae249ba67accf51e6d3d8e2898b669eb319347338680976714845d949f38a46280238ac75713e61c527abc64b0c453d461c48e9c9ab701fc040839e8e4f1c9c14c42ab9ab6445c7a782ab211d389e0418e269e7f070c1cd4f3b9e76446c7b382a921353cee79d82a505563d6279dcf3f054e424a771c3a7071936c63ab80071b621ca2198c0bd018e0cc274ec7e70bd511a60b884689cef162c2a74e6785ce0bb43114e5585ce0a62728c0c1098938ce175833093e74b1c4f982a70e6d38a60fa829e843b00a410e4e2787c600ba706c2f1054136c636a92b11b610a0630582809c034f340034df38d5e0d726f5c2f90cb922ee28488ba9b1f038c6c74de79d5a453c21391549b331b5c6cc4a47898a1a12518ca310a3a291a58ac3a9162937766ca8c709b9b0f846ca4dc7a28e429c15291229b6b030c06083be9b47189c3268298823f047c0174d95868e0d240174d8f985a1a02545c04f15152a3e547851d14f5282e1d483af14152f5689f918b070e41fa58ac3af16292e9e2b88bd4974b)) (q (ReplayFast.packedGroup 6 0x60678881ad1c5e10cc2168f090e7e3c2a084c66f0b7d03ce7fe8f0881a3131c2af84ca817303c4271401d8272008c00e802b02123bec2258f0b01a23bf405c84ab0952128c24e8f171e263c34787854708aa33840c782f705f2092205cc1091df647ac10682ef1e0601e405c82e91e0a17440848efb00b60bd478381a90e4a060417b8f17070a3c4c0688efd08963c2c07985071e22167c67092231e1a14bc40a40f3841a0ba478285d102123bec17a8f0703520bbc781807901e508361068e2f0052475411c420d88963c2c21583851e260074011820d1e1d0e16014858d1e020e1417a823907ae174490543d781a23bf41c283d71e0601e40848efb0356112c785850901e702e40798cc083471874822410f895222ea068c1091df647ac06882f507090346068802904810346014838505ea08e42ef8f0502a60e1417a80d102123bec0d1807708963c2c02d80b923e23c5c08791d50956097471787e51dfe1c2480345df805248643534385870a3c1a087cf630f56179c355810e8b1b04248e7444b82123bec8f591d9005615fa1c2c10924110c8e175920082130424083802b035a38bc19191df1e150c8e63e8c7b10423c52170c52f0b190b7e95e84570ab21532068c01d004604e406880ce82d3177c2f286b081730b440b48f17005202e48f8824082d30b6478280b905a200a490c823881730b4400e8023005204e478082e305aa0b6c78b8f051e0602e414d86ff0cb102e678082db1e060b8478382df072e0b8c78b813901723c4c6c084e10b1902e678082db1e060b8c78b861d1e1a181c1708f0705be0e5c77e8385017203cc015853302d21d040c0844b07aa489c78542df9e020b54782813900460b441708f07003a033c16d8f0300522584191871c85030b7c140521da3d63bea909c0db243904e609c92131df504e609c8f01037e4802909c13923d5380e33984ca8eef0804150413982721ddc7834cc98182132a3bbc1b32411174606c921c82731ddc39781a1037e06ec7018efb19923c2c2e881391e2e484c655521d835a38ba701c1a1037e06ec0e18efb1992380c78947778e12487471791d50eed48763bb8f1504c209747828eff24370364803521984c23c5290bc5db04751dde0da8f07036e3c4c3bb80cd23e208fa2e8c1b51e0e06dc2e85215856a0cd2909d1f1005a15fc78585090a0e3c4c67d8f10a41b10ac785520b9e2a0984782477b8f0a1dea904c3691df51dde3748f16835b3c543bb80e7035a3c0413191e9003209fa900c3671e0d1dde3bb8f0a835b0dac0d642499e020dbc783422f83d60b6c124822ea3f345cc12051f388563c3a8edc50923b547c62ea8f149b03070c30e8d810b1947ae1b58f00a3d3176c2bf51e780c203a406751e5885610b4787859d1e2147862188f08a3bf05142168f10997b29a465e51db82763bea8ecc5db1e2947561318f148eef050c77d836b1e02098c0a78f1101ce454c2128f08875710ac2148e2f029e3c42186c60b05a601e465982a513321ddc9d683ab061907b603c81ec967f11c459f51d38c6219fa0d6c1431df506960d681a51e26151c77e51cf86d63bea2e8c6e91e25172e2e885ca9d97473c765842b2331473e21184271dcd446e31983212235472e1d483af161d47068e0823e990b34d4694846719093fe606c80db1ff147067128276a357180433e517d8b4e38528b9c02d0afd43d687a8e0aa2b74f849678c8ca2b3012c099447b809e1af423d515580a604ca8a9c04904fd453e190832521d145360998c38a13f013c84f514387c61012846d08d04aa3a4a7f2cfe510951ce61cf81bb073114de26887390a6d44ee2c48e95019d44e60858178a26f10ac2118ecea26b46141b49030a26714ac2c2512f802e00b42024d418b5a056c6a0512d865609da59bc12f0aca2dca3d0c12316e514e659b87a10a712aa62678aa8a257020c0408b30a25315646ab8e949a6701f40408d32966f01f40408b368f43004c01287a104453d1603e808110453a56062808300fe39da6a1c63523e114f692f853c91232ffc448834e8f571a8c35685e68a7301f40408d4282af135429c415582aa055c3d54e818d463d126b8c6d3029a318e63186cc8f3f020c03f86a10f3e35c26c0c58b0f3f15542a84735818e020c0408d80894b3a043058e9481f3068c07c8509094a1e7c39a813897ff020403f8bfea24f08545d74ff18c661bda182c02b09be0c147f8854a96ff00bc0bb8b7ea23f038c050511b842a0b2284bc7fb1632014484b51198d2e1a4c35d86050bf609842f8510398e6440c709480da74620325b0c6bb22321afc5b08ae4a2331c4c94351178d361b84040807d1ab60b2c1a7510f8be217ea885cd69069d441e25c8ae2a20b078429650c5885610c48628df4a20710ac6fa4b6196c22d9e1b88b669c2b1aec70a4b6183a62d82880c379156143fe2138dd8a1f719c430250f5885637b2876c0db01b2366a515c523145543a635d86bf02dd437e54682091485437635f8047044607d410f86e10cf2056416550d98cf61812863c47701ca131a862cddf00aa427a85ccc43216f34b42158d34a16b1aec35e90b383c22eea857c433086a37526d5c2e305aa36aa856c42d1b9d42ae24282c2a14f1aec35f8afb022627825d6c24104d9215e42b8afa96c31aec35f8bac8e27428c0f086bb0d7a) (q (ReplayFast.packedGroup 6 0x3da48b3923d22d2118c141cb8b0ae22e3a0d3c4e50ac6159427984f10d7a36740d3828322d6417c8508e5101de130c0bd836d19262bac10e4283884e360c0d8817b0056042c620900922ea15fc0b4836b21c1045e2b58b1906ba0d246e9828315ce10c46c181171b3b31047b74d8398824192573d05f022e3da24eac20706c2275256dc0e1030e0d8456d89d51f7210c42628fbc95b7428421884c5214927561aa8adb15cd069e0d3811685ff18847e2862682cb0384161416393aa0bfa08bc16302ca045a0d4c05124ed016e02d81a9271136062a392bc87570eac765842d0852109476443ab87563604219842f1da936068c884351d890eae1d591929a2b157429285a899ff0bd411f4cfd8ae23682004c633001133e600f8635055933ae208857120d533862b883af153d33760fa904499af18fc4004cc18c623fba28cc4110a3132f635b8d14984f149427c4c258aba14945c3c94f01fe13e2430c63512751cbe360926487570eac8d446fda05e131c2d444a997221eb41cc441787fe10140279224845b21841b88375170d06ae0d58c270c8a30a20d5c63d0c7e309202cc07500b24c72005c0d3006601b4384872f0dfa01d402c81ab0952381428492a5001608b420b4cb7848619fc4198d0f0c9631fa659c6270c420bcc32d48019002198a64ecceb0d0931f62b184f698f701e497e4c418b4e20d2102c29704092fe60b989ca97e709b45c8c2f504812cfe0dd83c08e1b1c3491c4b318c5a0ab253ac51d0a2e29d256ec30b0d56396a4fbc3a726ed262e0558b308cdb19b4373495b8a2e15b4937478b8baa37fa1c6c8370f161f444c5838c894f019c6e6417982f205fc0de854a8213129c08448bb9d92118c763487f90fe2892452c005244d21fe1fc8a2c90f3014c05b40a581c2029211dc25f047520be073892e833f0144026819e904302f406281e48f0346f48d084311de10d7e2ae812b09f21abc26d84dd0c120d7a00dc01b1bd60e62080c10102f5012e0258780902b012c0504811897212cc5c847e5a20e2b723b5d08d049e091c73f47418c5a33e2393c02d05320a7c1798e468e4b16e41854487890e283a303c029002a08822efc62f05220b322ecc63123b90e061c08bf88ba31b5462045cf8c660c94342458d8c9a033a29dc3fd1c45128e028804702a1112e31a82ce86b7020c032835a87af11dca0e43d389ae2fca1d5cecb08623b5a16dc43f193a14ea0f6c2db03d90e2e13e838a86cb1a8c63843538c5e0a4431343238f260fec186c02f0b720a5c185c45108410bbe072809e845f06c43938b19020220420d6c6b7196d069631a8d8280bb0be402e413985da19cc19b410987a6335a07ec01d056e256c17480e30f5a03f40b3862b0c5a0cdc0e980a481fb03f400e8ee504c21eb415b83890fce1eac1cd40fd803a01f40d893d4815b18b40b3401d815a0072079c5e3083d02b666e81ad1c5e10c478483ab0ed23c2a00ec01d027204ec90e81ad1c5e02b4787920d015a3c3c0d68e2f1e2a22948f040ad9e2a02b43ad8f0a815b02b41778f0300f20bd478382f71e2e0b4407985d1035a38bc02c84ab021203f47868b3f07c611c48fb86070806069402a93891dfe1dac65940fd815a0bd478382ef1e060bdc78b80f30ba20bec30580fd048609741e3836481fb02b41778f0305ee3c5c07e84ab05ea3c1c07985d1035a38bc02c8f611dfe0c3432f85de821306b43928e2e81fb02b417b82ef05ea3c1c16880c700ca03cc0d68e2f0bb2173c11a823701fa3c3439285e51a362cfa07ecf1709563c0c03c82fb035a38bc21d860b0c5203f42138f0902123bfc16382a513ed04262e881ad1c5e016400e8c7d18f6015465e822304420d141518a15078e0eb495440fd835a095c71740ad80ca03cc0d68e2f02724c3478680fd1e16095c05640fd80ca04e4067802723d23c52056c0fd1e1e01940798139087608bc789882f019e3c0c0848f170c1602b40d68e2f23ca132a056c1091e2a3c0c2e8865f0cea02b43128eff04ba21fa117c0fd1e1e03cc0d68e2f085a3c540848f111e2e0f5c16c83d5094601ec2e881ad1c5e016400e813926864cfc11791db082d08be16c85d1035a38bc02c83530e1216ec67e90071dfd03f678a80fd08950836169830a81fb176c8fc40f39e0a3c542c680f31e020ba42ed820c81e706b4717824f1e0a1634033813901e63c340418323019d03ce1178eff01e63c0c78280fd0e8216340338f15027210ec1b38f0705d6033c43c85cd0ba618a478b860b10fd03ce0798f0f1e0a3c540d68e2f19fe4782117c0f31e1e3c142c6806701fa06b47178139045d1d060798f0f1e0a163403380fd1e2a06b4717813904ce098477f8f01045f1d0438492dd045e50847814741835a38bc90993e081e73c1478a81ad1c5e31f463d867b01a2132c2d38f11086603ca2c6cf151e16163433d85de8e4b109c78445e588e2131a2efc1ad1c5e10b426585a71e2116fe17392148b1b112c78744e385ce367207ec1ad1c5e03f47808a611e16170478b810923e50f5e0d581451df503f62dd8f1504c20f5c07e8f0e87af16ec1eb844b87563c2a1ebc2e904190c2e152830a870b09fc124c019244d083678a826122e6485a0c0c5d30bf5042678a81090cde0604780836b1df6007409c813a8303030c106410982120602106c5d50cb5) (ReplayFast.packedGroup 6 0xd8404781dd0396061c17f887520e511e60b283cd03963f6a1c3cc690d5e04ac1a4816506c23ef402b850f02521a8c94786ad0d5249ac35e8479094e3d8432b8f570d8e33a416081590c46074c2cc8dd307961d9c1c38e6b049e41221c3c387250e06ac8c74767a196093c751459982560d8435e8c690d5e1aa435186ad251e015c0b28fbd08f2195c7ab83492262086c0178b550d8e0b0478e850f1fde166452746c78d7a31a435786a90d461ab4947805702ca04ac1b08fbd08f2195c2538f61069244c410d850f1e3a49ac0ee81d31d9220cc1e686af005e2d540c386ad0d8e18bc49786228d8f1abc0178b5510ea41cc7fb88bd02f21d9c52746578cae04ac1b08fbd0d7a31a435786a90d461ab4947816508f249ac46d86c68ecf290c5128a3b146a12cc83b46c78d7a129c7b086a319262cca2ccc6c7103e1f8c52187670b3215bc408465786260be41e644a78d5a1a8c35486af0bda340c3d544798c0a180464981dd00ba42420b2cc690d464a3c35686a90d5e49ac35e8027018e22441a79227133e195c6b486050bd9015e0958361186e015c05e88911a3e28f40a8405782560d8463486af09f6015425384f90ac61b9493586f30692300478e81290d464a3c89886bd117a1fcc40c84c308f2015c7de816480af130c02a86ad0d461aa435780af118e234c02a80af0d6a0cf41d18db102a2096c1348f1300ae341428d8a7c88f30d8435786a306921b9402a84a71032130c45e86ad0d5205947de88c7100a234c23c825d221d11e62f38b9108f2050c46b48d3879a099c132875e900b1ab4351880504ce3c8c2f68652900b234c40283cc91b7072c1e148d78a463c4a469c2ed1ec5231e310862705e6405a0b2c6e500aa1ab4110860502ca18842498f6282cb05941e681590ebd059643a83cb02ca0b2a43ac2f11b99206602a8819044220d4463481986562bac0ee8a4711b611040a847f386c20d2445e8055094e05fc35686a30d521abc60687f3106a3ef443a834902fe30345cf89e117fa2a5c259815b1a751fce02a822110322e4c51389c702b61fcc4638605174612e483e48c782ca284240cc4b313c22ff4527815b10321fce3f989bc903341c483e843f0c0a18045738c1e8253078463486a3251e49ac5a1812b06c2246c63488d3227249ac46b926b0d5e04ac71184fb0a1e13f42ab8b2f069220644638b170252182240cc4b3174d04a636388190fa21ab435781292392102421d83f2974f2cbc83b8b2a923749ac63486a3251e2d0c935891a94cf299c69b91371db5299e775919d084e46b2469d26b18d21a8c94788d31685284619286330b9e11741658ba70c0126f626191f5064a324c31982cb19f232dc848860091a749ac09588d31f7a246e1bd8a1091a704ac1b08055227249ac46b8c69069244c448d88d3005d246e09583f518d21a8c94786af24d62d5458d81d314ce2d0c25989bd0d6a246a89cd26b167144c61a38c68a20f039c0a7915309fd29de8c791810c164492445c88b14fa145453b50e1a3a6131286fd0df15dd42ae56883f91585096e02381f304b63d62800d1a12366108c8de408d811a12ea797c2d305b244c21dfc07500f63cba084d423021103160628bff077d1c6e35b8bc2811b1c6c0464ff7a3a213f2087c077021d3fb67f690010c163fda82fc6d70d62138627084df005d1c5e38b8a4f06ee2df238bc37b06f2287201dc03b0e2d414636e93a90595147e28a851f146540be24e84a10936469a80ec0ed07960cda809c1b70b51403e3d6826ca00f302c2b88be29ffb18bc2dc828f0c453fa62ce84c29f8b0a444114fbd842a0d827dcc0811f890e560dd839522713d8e1e681dd00b93d6613f80c304713d4e1b5900e9e2f2c641dd4f15808e02ba789d0351e230dac8884f0f8dca189a786c03b01aa0a9c38bc0f7030a1c5a785d139021603242ac83051b293c2603c82d326853c1e07884ca9e0b01e403a8f529e07157c25e8685092a038c77f4f018d461ab42f44eff892a24f42474efd8a26491426684369df71f742c94ed5a4be1d4a6bbc5f51aed3b2e48f9311269d3b260738a3c9d8b004c80e4ebb8c7a351a099c02b003204ca73fc15b09a24d6c9b44e2f80aa2a2210bc20f042e00ba6a4c0d31a91303e60788531825320625e8684984732046114e0584c231fc1634aad8c3e1ac21dbcaad076d380e57c837518413736351869b0d521abc3bb4db1820e11026d1c6ad0d461aa4357820118fe41142f4417982f21542085c10b02fd142e26a850a9b3b0ebc9bb4a21875e1bba285c57b0a1504d635e8134825313542b6850b0f9a288208ec11d025200ba67cc0ef00b92cc65988cf889d3144c2744305889a0c126c1c0d52025333e36c8db0984f15746134b8f81e2380a417c061105d239631a88e484770ba411d413981e204e25aac56316a91c56956871497170c94769408f85d6023a573c62b20a12b6e03a8fe8837306e495749d58daa1a7435286530bda1b5c91d9023000d1fce07290aa89e718ac6d143158c660c52278c6c1199d139635c87f2850718ac7ac41a787c20fac27e41178d9e158c2b284f3022e3adc0d38eb908463af47608e5101de130c0f2867b0799069e91e8ebb18823af42308282822f13cc2b181171f7210c46208fbc822f158c2b284f315b613944ea811709e6158c0d384310856)))) (q (q (ReplayFast.packedGroup 6 0x2a4459e838b182d26e61ba89b896b70cac13b82751c4a0bd41e641bb872a06ec096cc5b06b9047e09682190422047a096d23906c204b440f4b418d063c8c2f5411f903e047c1ae4b3f868a1fec5a08b3f10252d061a287fb08860e6247dd11b042a0c8447d4b33805620c2597c9db059128fe5368b7907162c3a1dec489102606ec1de4a158aaa05e24d7ca45142a26bc1c68a3e961b146c2908ba895c32bac1dd81e103960f0c3278984954b2a545e08a7d908e2d02197c3cd03960cba515c2ed04e9147e28f8a2a948f1c540034a1183762c324f1ce512505276e0c382ca8f473b240a845cf9eae173c46b8c928ddb13040674611973229cc5cd86450b5a1bb4308827d163513b636c87a2887f10fc27649cd89c2154a4e3c5550dcd234e016801904411fce5ef8c07190e2ef23a4c74917dd13fe060858a87fb1b84342422791a6089a098c6311e0504860988120823b158c1fe84f909ee0fec08e43fd8ac6136c3f9811d07fa13fa4dec58b037a15424d8c5590e76152c04884e084470b2411182ca91a741b427c473d91a61cf24cec6e50cfd264e0e180ce8243048401749918ffe48e24c5c45306a50e361d78fc70ade056c1c6498586562a94341863110690d7e293835e92e718c464049518c6217ba4a1c37916b524be1bc8bb29237157c4a4490b8ca2033a111c04d0445240e100829e822f01543f940578256015c08b48f386220c7c067446581864842230c2ed0669019e033846508c2119c71e48ef82f604043038b1c802300447dc48db8022417a270c01109c1045e0088116835300440d442178022085a08ec0110239235e0088cf891a7004464e48bd8022276a45dc01113150d7e008835e913f0044689458d8022163244ac011117902e600880b880bb004402e488380222dfa440c011227521ee0088fda8837004420d487780223772425c0111bf520c60088da483a300440e848298022389a3d2c0110f49207e0088d94831f00440c746098022182240ec01115c1089e008822690330044497481180223352402c01119e11bfe00886fe8613004418444b1802212c2197c011065d1ffe008881c819f0044067402f802200ba3f9c01123a11ede2d587408f6318d437b47a38d7e17623c9c567113d1dce0a58fbc8ecf18d404e82cc861b0fec1fe830c8deb004472d817712c6114431583971316189425884c101221cea307c2910c1e0d4a191c01106460ff43c946c79cce038c19b419f833e0e5c72d419f8c5a114418586250b621a520b2c55b002205cc0cf8831025a05922dac01109c2242c017419f963a0d140b98d0b033e29bc65a430d8022100c72d8177061902ae00880aa8a03046c206c0110b6902fe00880bf10620a34270412987f631f208fc011025a047a033c8bb1c710196386806382960d82030c42721dd0046008840d0a0225cc2b88942802301940f08011132625cc25785231f4d004620680670022018403183f102a1019e00880670d8e019409488828023019c095801080cf019c03086f502960184031840d0a5a054237ac8f307551b1e1bd89928caf04bc37a86af09f1166681e90cd1e82434c868804321ad15ce7468e79048a3ab227ec3af1651129e3178622881b078403242b38ad21b9a065c09d089503260978df320c501964778379132623bc06580c905660f0420685f30bf20ea403283771b0e21da206c0cb01920f0447783a900ca0acc2538377081a17dc360842b110213f431c880080cb019c032806308f113f6033806500c617c42d8887b0c7a240a253c0cb01920f0447783a900ce019432d84a7133a20a43ff841112a1129e47783a9130a019431f8895105111e63ff9004881b019403180611d0a0dac72742b3819603241e0840d056511be1258e708893181421cc72f0bfd10de3198a80881b019403183ad86d20d9c7f543878aba16a2159c06500c60a1e7a990e684f71ffc80283671fc506be3a086ab12c505fe1298e8e82cb1abc2708155852e0e7a09bc6d90c5e278c537412980ae0784008405798d20d8402b81650692143c29481290c124a1c4c941299f7a0d8410c8c690d5e2d540e980a7079e015c29485270a1e081c094824302fe26444ca8c0d173e2f9454b89e10966021c00e813707ea13f42ab8bfd02b60a1a09bc087096611bc3d887b70f461dcc21c843705660ac401a8e2d081a0b4c06c827b25da3c240aa8573075a04dc0d742ff8dca231a0bfc3f100ad045e17f8c690d5e04ac1b08117034e13f208bc11705fe015c287812b18d21abc78e86a3251e0d24898836124d61af42b2855702fe088478a8019009a489c2538f610b0a4a1c50490811f2e3bd488a8fd1030a093c4d8411785fe31a4357812b06c2069c08b84fc834f01540574117a4d604ac08b8c69011e1abc78e86a3251e1b942b181dd03960f0c17c84c50d02181208bc057025631a43578f1d02520d24898836124d60f343538159034e22f427e90630aae05fc0a283af0aae16142ab884b070e045c2bd856f02b627320d3d13118d21a8c94783cd0d4e1ab40d386050c0219c42f841a780ae04ac63486af1e3a04a41a4913106c249ac91381a703a6155c1e6817f0b0a1a9c0ac814508920ebc1c3884b0a66045a1c3d03f06d63f5217fc16518d20d24357913102560d84935821b005e2d541c381a707d2159423c86e50d5a) (q (ReplayFast.packedGroup 6 0x9541279084883b39d473c84231ce5019e0338e8c8087019471286c124ca1afc0f080430396052c939835d01f61abc35486ad1e4615e49db80a1a71a1b042f887e71c5e33ec24885530ad21b9c160863680cf3a1c2118e8880873894360926504e20f340a5835d07261b04932814b06ba1aa435f83cd03ba49cc3568e270916086c1519297037607842658145039616ec1e28351008601f4050830914c60174168847d00ce000e0018257049e37ec869400387061e0c3c287790e1e000c20e843101b60c1c866400380060dac7fc441da1a638b47d44067894a361c033824b083a3ad43058e9680cf293425c8a4280871b04932814b06ba1aa424583cd03ba1abc35681e109960f141a890730f62010c2e9805d1c0a020c71180670c76242425c891280871afc1a890910fce15444a380431aae095c127859919bd010e6d284a51b0e21fc6e8824b083a337c73180431d61122e1ff8949091641ca713d297015e0d3c00c805d09e1389613885fe821f390c72f8e6d1dda3b7477b80d7021d01860308431085643aa030c06121ed007601a80330039388e71c8e3f084638ea702cd5704ae093c6f38dfb886243326f9cea11de6182c7704de19d4e108c7544ddd9c963984744810f1d21374671a824b1c6d12962528e8a9b9b09d45c883cc9b7f07842bc427183c209c26d2ce991da2182c7634da38862109c80f4bf397e60f326abcd570e1e1e141c14d9580a601541b0463b9d5a39a474f8f0d1c9109c631d8243078a0d441c187830f0a1e1c3bc870f12f23de458e82710af2349620f83aa84572a941158d4900da150601c8f7c84e31dcc6d28d250c6e368c5d481dd0ee6027c7bc8243078a1afc1a883cd0396052c0a287150dce49cc1ae8d570ad20d3c95881bb0d5e1ab41a3881f17222f6c56d8b3d0fce150413880cf01ae0b446ca4da583ba132a692cba903ba1dcc04f82430922020c3f3840d089a16146928da384ce018a692c083078a0d441e681cb0296051440c87a501f634946ab8adb05a20bd41388bdb01ae36564bd8ea91cca3a6c7868e4492f7108c24e8bab12f63b325edce3106d638d2138c2711bce360c71f463b9ef247fc1ff8243078a0d445d481dd196e0e0c04f84050f061e141f187790e1e25e431d850f24ca1c3434e826704d2194c1e6923f17b6365421684351a923e026cacd87085238ec7548d831d35361e7768edf0c163a7a4aac9550d9918ee31d8b1d84d227660a7870c8c772ea40ee83ff196e027c7bc8243078a276436f8559090218ec932870d0d46099c12e865306ba2a9409e8d491e420dac7a4463b9752101435f86c914d22c7431d49d983ba132c0ee83ff196e2ea404f8f7923fe090c1e289d90e1a099c3298c65954a35247c9842b1f052a967738eaf19623bca4eccba9080a0f8c0ee83ff196e027c24a86dd07ca00ac35f86c914d22c740bc863b8c76018a333c4b90ccd18ee5d48405004e0ffc78583e3196e077404f8f790486099c1ac8d570b0a2a946c3863b18ca27626c3cc0718cb12e46328e189aaf08ac6a0cd49168e0072688cd111b7d1df63be876308461dc2400cbe50af62ff229dc63d10010fee1fd853a89af470c8b0866123790f4e26b83d297d31ab41f94a798c7a2f1c322851317d109f6590827d14f12f6e24184810ded2026088927287a72f6c2bd83d28ccf202433349d986ba1abc19e855313b22ce269dc0ef09912f165178229178930462898bec9773015c0f0872d8e5a37445dc4bc998222fac63a8bc89a6f12e46044d138986107c23983f2967b107c1f94b2b87f23bf24fbcb2b0a622cf2193cbdf13ee2cf218ac32701420c52166c4fb02a206cc4a7412d810201f416640fb81f604b25b1c3790a2924be4978d12854b0b4c15289b88a2b2d8c5b28b5d0a2a4a1a689c6bf0c663ef47e5821506423f5c2ec8127059e0c9c0504b638d1623a45b14101873e1ce40804d0396ba2d9465f8b4e96c72d8c943453b8a760d7267cc81f24712b1e2598ac697132e2425b8bb6928b4a5c7728488834b251441481a4864f18cc06183271b9a0b22678cc1d1bc2305a66ac2e90481041e083835c94ff29fc6f28b2a970b15fc1f584f68a771abc29d4501868a140205fc8ab017d0596455816490eb1a6c6d146578aca195a38dc2eb20390c162ac8304877f01dc1df46b58d6a1c6a1c9c39310e92d5626d8b5490972ffc42543239a9a0c8a441cb8511052a3e2ac8eb29373036480848af937222ba445c88b151d32de7de8fcb042a0c7432a8c7f029209b265ac235062209b264ec635012e42522f6c3f30d4217b2640d1791d82109c8b74c698ece032c18882a0986f17d470285db04c60fcc86383aa95e346648a8866123452b8682285ea925f1aa47eb473d8bea2b82304c4bd0c62355c39e40c5818e03121afc35f00ae4a1c0f08af086bf4a1c28d835f0c11203e4078c4c91d304ac6f98f1c86bf24bc1bc88e906bd18261bc8b62824304843048360963b0d1435f80b710f2086458e453b868e048429d881e881b207c4188029081914062808b189753086467b4749868a2ea222dc45b0e9127360ba89cc977b05d45d9854f0d5e3cfa5d9c1750aa1276e31989db17152ea637f82b50e712e9e79f8c4c93230d144c88b189727470413a49d993b22a346048bef1a82301a5bfcb21177e29e46f28b5c8717) (ReplayFast.packedGroup 6 0x2ee400185f300861cb2081c0030456000c192800b177217cc028822102fa00b42bf832500a2088401680250c0e17cc686867b0cee0eac03086c9178a0c3c9e686bf150206a42a18102861f1adc1928051044200b401281110c0e1afc6d683410351002e00185f30d8a002c28792650b961a74351835d00a2106c09e847d044205f476c92a3005a15fc18744679d4e3ab47548eb51c6e119c2e08b9888af115c507430f8a1e197c1e286bf06a20eac3378a0f08ae122c25182d504960e0c3c18779061e0dac06c80d51c61128e28781611b76369222bc47308ad122e28784a5091610b4797816088fb0f34287926503ba1a7422ec6bf08b9106e28792650d460d7402885f3064a19ec110817d005a15fc1d5400b800611f493285cb0d460d74028872d044205f476c802d00150f0e1e1824b049e3aba1e1ce8f04ae4352005d2650d460d742f9857f11b60f3495181cb0d420784362865f078a0d441d5866f0582002c40983b50835002e09e80bb24d20f0c16f800b05a237cc12580d909450b061608e8e91b719ec1d547f98ff20dac1b3900a8ff3322c871472d8f361afc64981dd08b9002e7578ffb22ae457c7b3824f0015121e74790f90856442222ec6331ad20c9440c805d05962cbc243845c88fb000c2f981e10d8a197c1e283510086181c2e5814b24e60d740578e290d5e069c00c804d0afe11f41e681cb028a374c93483c305be0b4417c872c8f0b3eac86b90471e963c34864477b81b20934036c30f27ba01b2396c48b0e5a092c1c187830ef20c3c06c80d517b51cb61b58fec8917129424580d904ae128e187877b0705122e8668427219d11f6001814b045749cc047d10b011e0cba021c003064a35a4109821b0c66324c0ee814b10620d7435786a90d5a0e4c7f889db09160b2c23e8b3c8007000c42f80430006019c11584a3183d1c3e764885e8457000c11583f184d2217a115c00310be3b24001410f97960fe45d0406792122c746b8400383c2010c00186b50e5a4a1c3cc8bed179613a46094003800625e2030c06100cd000e00183610086052c386822b183d000e1158043183e043c0018243078a0d44021822b07061e1438787830ef2099c0f0872d042a08646df92650e5e07741e686a30ca6027c1d1835d154a04446a48bc91a6e3e4a087c00304860f141a8822b07061e0c3bc826703c2085412e82190a5a36fc7bc81dd079a027c0e5814b028a48fc9398d5703762f6c31d80d70ca60f0c934841f05a237740878cb106d63932189cfd302a1000e001835106260fc491c8361068e18142df446195fa30445e543f180060c4c30280fa862710e436940a193ca2f2c5a58e7f1809000e03180031b2a02840becaf3080902de61d8bca8143028400183ff016e14b41ed891a816f2554050c0031b2a010c35f8a890bfe18141ff84050b6600b411088db11ca028435485cb10364114189848a814310141f1852b0d8202dc0be91330ff22fc43ce400387e2010c60f89550456000c30288db0c0a17fc2e5852b0c0e1afc0ee814b1ba60d7435786a90d5a389c2bc83cd08c20282001c6050006236e0a592728007000c3548fa08b9b1264a0e40038c0a17fc2e580430a5616ec1518351078a236c3f385cd0ba627641ae86af069215e450b83cd08820e4c0dd9269039600042a983c305a2000c5ea8d3718392f567748e690a6714cc5f84a1786ba0d24357852b0d7e374c05049d98d7e0d6413848db8d82052c1ae86ad0be2408c1e68313862619622e5cf23252e0f3219ac60b23850b06878842721f1010e02182c1066a217c251c6c5008e096c0f08bbb0a5a44447648891081a00ac251911108820dac81a435f84d23b22160c04306be0d4402186c505820d8491c8347066a16fe1e281e1029604f45dd90351de242fc2df91611b860dac89f8ee5222116fe1e586a723160dbc88844a386ce462a19ac22b00850c1e35f8bff068a236a160c0430d8a08ac1af80fb83c214b45dd8ef103960b0407d86070276128c174d03508323c4207dd16101b2095c0f081cb078a0a8c10980fb22220b54183877925da2d1c7e7836b027a40d207dd2971dca251411c80fb05ee2f542bc84d7142d0b060f0852d177607741e5918b05820cd417489d8858314b41ed86bf04360b042e586e7080a0ffc24083e10ebd08ae362835f0c09010e2df8361029216fc02183610456072c0ee81e102962eec61b827704e622449d84c37a17e3bc412a8a4e93b30d9c88845bf83c20f141a885bf04860e0c3c2870f0f061de40218215043208ac5dd852d03ba027c4ec814902b22c647148c3693b314b45dd824313b130de7ca913f1b0645824eccef11a923e522dfc22b0086072c0ee8ec903c22eec2968ef10b7e458412b8a4e8b7f0f2c2df848901f62f545a14947856a32e22e5cbbb0a5a468477884311e0e46f2115c947045622445d4840d06c248e435686af0ff6010c2fd85cb03c22eec296814904da31fc4ec8a9725463cea4ecccb707fe30da2e5c94707cb224418b83290396033a115c043128e17ec10a82690432099c12183c50d7e0d440f08383177614b43c187850f361de43878dbf0396077404f822b1512101401583e5027605441ac85cb18c908ae11585d30755251e021860484e3175c452404384e224240218978922743f4215910c92133b244ec459984ae))) (q (ReplayFast.packedGroup 6 0x326c546449389262a52251cbbf07f22e6a249cbc114fa3072245c6df0dae1b7436a80071c02173223ec07d17ba020c05e80d10921119e4f08bfd1a5e2d0a22ec51f146102867ae80a088af09dc2ed826c88370ffc53343fb97fe264219ad1b9066a44fa1f2c05502f90e563af876506b10e4e6888fb6834f0e4c0d38427086245d21c9d16b1d6e10ac8b341bb837639721c1ce510b110d7e218842b22950d663c08359086610bc77543599d9e10d48ce43418cea3842192cb37025e0fea08bc31707fe3b14398812f0cae045c27c431b9d5e45742159156862f15942b383fe8627235c1e6400183a60002138c135080506ee81884312035069e75c84231d79000602b800082ff0dac033cbab1b4637bc72940638fce291c138400180c6000442f406584d6097c740400180c6019410a930f00ce000206ac083089e1032033c1e100ce2eec2968269037603540bf84c307fe46f48d08423083e46ca0bfc2690376019c0ac81e1177614b403782150422011c265817f080a00ac2db81a7079a0bc414c8149163105fe8de91a10922108c3f391b281ab0564134806f042a084412d889102fe035474e417f8b620f343d2896100ba18a206ac1cb1215018e03280d524721fec1a3806306561cf45f9406380ca03544489239068e018c13b826d02fe07740e585fb046a033a0bfcf7917e5018e0328ba901aa224491c881f068e0d2435687fb06c2000418e83171caa069c03182730482052c0f0817f07561f9c2f1862880c700040328ba901aa48e43568349068e1fec18e8e55034e224440f83130bf6018c0f0817f07561f9c2e9862886270354386806381aa018a0d3c3ff1052108206ac065000203540e581dd03c218ac5d48891081a163454e8e471069035603280d5034e09d444881dd03960f3417a80ce834f0f94032417f89862e3c72340d580ca2ea400086d503c203542fd852d02fe07740e5831313b22244206890b1c8e0ffc1d5417f80ca078406a85fb175200042618cc90c5a1c440ee840d1216391a06ac065175200046df8f79112210342db80d51a4a0ffc8a1862d1965035600080651752099c12e8891081a16dc10a81dd013e072c1e68f791b7e1b140f0821102960d7493986af072a107c4b080d507fe450c21040d580ca0f34108821512c200ac22080010b6e224412183c506a20fcc229844f0b0e017406782d115b601846ab838308ce388c3c3836b0c7603544bd8e5280cb1c3c03240fb86d640b2057cb9717462f3458f8c1480cb01940d380fb00ca02bc08d8127000218ac0ee81cb01f205fc2c6802504410c3e77a824f2229019600086bf01f61744315806524720d843fd86ad068e049c885883103ba07840e5858d0c42391c174c4530ad1019603286bf0ba207740f081cb220a0c4c028811b05d21804315864b06362b9a174c62b064a19c40bf406580ca078435f85d10c5607740e5830f0296499434f89230b1a188c310909705d10c6e0218680861f1afc2e8862b06ba49cc88586ad0b1a188431182e9808633a4340417f9db202aa07dc0fb06a248e41b0834702fe16fc302817f80ca03ee0bf80fa85bf196c311417f82fe18142ff86c105833e2c58c422b85e60a620bfc17f01f725e407d40ab8c46189404180aa82ff181435f920f02fe00042ff85b1079a07740a5835d1c4e2064317821b165e3d14313844f103d05fe0008ce90c0a03b40e5817f029610e20bfc35d1e461ab40bf8c2b0c52424c2ff417f8436124c041887a8207040c42d8e7b049a426a081d0d502fe422a029ce7b217610ac858400380a61012000c0030002040c42f81bb82b23b240a481e1079a2c640e5889103764d7c34141bb91ae2612081c0010006040c89681a7a4720d1c05786a30d9a0d442df410380060004057810315d60cac13a82f50396077444880ce815f0d7435186cd015d040e001800102961b4c0f0813d00a203e45dd82e881f335a42e7408f805a489a021c473098900ce749836b1cb90006000835f10bd0006001800103c20cac2fa85f90a5a072c189803324720d1c5f94033800600040ee8aeb039600cc42581ba8067000c000813d06b22ea40ee8215013e2bac91f825d0bf207842968bbb03960cac019804305f22592021ca9d0c620ffc005c00b02060dac66d902c80671e6c1e286bf141e00cc24083fe8003000c35f8001008648e41b086af0d521a8c0888127011e07841e68bbb0a5a0774844839307862e2c04f8f3b13f227b453289ea811f010c3fd808f0005010e00081e10a5a072c18980510006000402181e10a5a2eec3cd83cd252e03e40be92a3027a0d641e2803282c340641b590f080671e6c32f86bf006609c420f4033858200cc081c36b1cb100ce0b082d50ef600cc2a040f983ba11741e640438002010c057c1e10a5a072c189404380060c9408d831b0886010c1e584891ba5010e001832506b2204c047400b9d1e43c421891088003019400185f3008607840058bb902060f341d1822b015e00642bf804d0b960d746d881a70d521abc93981bb221648fc0ee830f00c249a416f855300ba03e4000430f879a06ec35f83510cde115c00092690aa60c3c07cc9af049e092c7268ea91d6a3ac473185c101f10c3e187800124d2154c2998784861f410c82084271cc108ae0888051029610641e18a2f146e31d452240438016) (q (ReplayFast.packedGroup 6 0x2c540874219975203542d88121042208aa085c0a111d200041dd8ba92396042c193852b0e1a1b4c932821104d20ffc10c8dc118a610cc6d7421984320ffc000882b05be1f0468142198d7e1b243cf82190c6d0b7e93f91d70e9a1fb436d87910d4600048e58a9f150e15ac16f838119e20e2c21f861085bf1a7c295841f0dfa1b9416f80c3098e0eaa193c10b0002472c05088e90d6a49fc8eb8327168630845be8d2118350c9e1bc8b7b1f6a2dda085c0a102160bfe2958b04821700048e580a111d21ad40858b63021d042e5d480a111d2042c10882e90432265c447892885d31ad419382ff250e119a085c5b1014223a435a8ba906c248e4088810b05d20c9e59089c91a5e2ec2174c6b510561f0417482ff8a2614845f242e9a50e354c5fe429583562c545434219881a138401585cc82171b5435786a306920bfa050c0010776042c05082e9064e086481c89bf0c62143c34e86a30dee0d7491c8559022238a48e5827d10561b6c3e0879116fe32f46a989b28433042c05082e9092600048e58ba9064e0864582865307760a541088e29060a09f425286db09721e445bf851d231a49bc2b78380852b472c1dd86bf06c248e4088811b0d5e1aa43518347052a240c13e84a510561b6c3a684b90f821e44382866316fe0e0428e8d528433042c05082e9092600048e583271ef2194c28783bb08fa084410c8e29060a0d0a23ec10b01420ba4249800123960c9c7bc86530a1e0eec35f83612472046c09386af0d521a8c1a3829512060d0e25284b9068609f635b8d6b04fa2efa1a1c45b24dd0cf62d9923b17690c9e05082e9021600041dd83ff068638a41939039160a130c32991cb092611f425286db0f222dfc58f8532864f000405091cb064e26fc351835d029a1b042fc810b07fe0eec20f8c80864f0ba41a18e29021600041dd84c323960cf43298493094a11f4415927f0f82475c6818fb5064d11f635b8b891b790d0e050810b05d200041dd86bf06c248e409386af0d521a8c0538903137e130c1a18b050ca6472c24984a5097242948c18f6f22420aa453a4343814248e435189bf098600041b0810b07fe0eec0a6833d2396069c35686af0fce2cf42bf427384ee3354139433d9ef20282174c0a102160ba4090821104320cf406a89bf0d3e13ca090c6d506c248e409386af0d461ab409042e981420ba4582841f0686028481c84c302160ffc1d582690da21a8c0a4835c8687028438682e98256028408583ff00020ba41a18211043220c44919227137e15921a1c3ff06850ba6050812b02160ffc00086bf05d211f47bc841f0acb130c1dd81a7028e09a412d873d08f111f600083bb0256006405086bf02160ba42db802b0a1e1b541b0923902221abc35182ff0b0a3de423e86b7174a371223ec82b24fe1f048eb87f31f6a15921a1c3612472046c093814d0d461ab41a3802f137e1cd491384c30bee299a174c5b7005a13cc17485d0825700048e5410f9686307c1a186de8143028410c8211021611f4087812b060b0a541828023106104ae35a8466821f02841088629053e11f40008b1502160eec1ff812b177645b408791228c5311f43bb80a10432084431480d509e61aac35685b706ba20c4547898311be218c1c689708c5311f40008b1502161ddc050821904220eec32b86290d05195e050810b07fe1ddc32b800108fa2c5410c821107761d7c35685b706ba20c42bf814d017a13140d3475f88fa000408580a107fe1ddc32b86d5162a086410883bb0d7e13cc8958c3f081a114c2b48779029e069a341c9cf07fe195c36a821904221afc279912b187e103422985690ef2069c0ac82690d061874800875f11151de626282d7141e030c0378b928eef0004050810b0d6a086410883bb08fa2c543bb8543053e1de43bd835d02361e123bdc6b506921e123bcc3ff09862e5c8b59121021f043c3c3827c8eef000423e8b150142042c1dd833d07fe130c09580af0f9e460a314c5b7132e20c223ec00102161dda19ec6d50432084435f80d50c5a08ac356869f0b6e0d7443c847d106108ae316842104561882050c12b24720d1c35686a3067a1aa43578361024e046c000810b07761ad43bc8b150ef60a7c3148783052a1b7c050478387fe029c3c390a11ed245b43c1911c8f0f0fe45cf477b8d6a049c08d877a8f0b0a5423347838552222a3bdc2ff08cd1de6000877792864a1a3aac847183d0bfe35f82ff0106114c20642ff85fe05e236fcb431a0a2a5a314c6df14f504ae085852c82431afc06a862d118d042e00083bb02562c041ae82110d5e1a8c1a48777251e2c54410812116aa18a44e7810b141216146e290671f7e3dcc0c289d30efe275a314cb550aae18a43aa81788eef00045b1476584b63a023afd12522920a9c7ba473da26a1cb6211916e8e471b7459f4711a2fe448c305918c8dbf2f2c6828b268dbb1b5439146c98dae271a32bc5f51a362b9c3258f508c771b5400744f38c5613cc31046298056155c22981788c0f0334060833682f705ec62645cf884e45da159c63705650a5618285591d2a00ba117c34507320e6c14a822e85bf0a6416f45cd88a628522e5c44f084116fe2db86288b0f162c2a645659782354c5fd4543954230a45a688471799150616382cf0c5e1dda299cb1b1736211c539451fa3fe1d7a252cb391812) (ReplayFast.packedGroup 6 0x3f2c280802b0062012c05083e107d6018c2af86dd167e030c066809f02f61244142854a8143012c018845f007a2ffc280802b068a0004031855f09da02840bd813b09be152c08c81df02ce391c0008bff0a0214bc2c787fb079e49ac05386d3160a09a412e8267050a02dc06a8a791606144c5f3863f17d50356243831b01f640bc33080dd09761ee4a11844506d640a205bc0b701aa10a421a8edc81ab3bb421691ae816f46fc8da842b1de5029e0008b6317fe14041a286d90d7e029c36185fb035629a48db91c3084a4692053c56b17fe140426f8b19022249ac2d983f307ea029c41b86eb016e035423040b781aa02da0b3ca9900220e6208cc03100c6157c025803d17fe1404000802b068a02840bd84df0a9615ac2768b19022249ac7e58ba90d7e143c295859d0dba2d8c59f80c3013e12441fa80b7014e20dc19d40d58c7a3082053d02b17850286000803d00c600c42af8fcb0d7e03343914063809600c401e8bff0a0200b47e583451752000403180cd1e7e27340508b3e80c700ac1a2817b0ab2137c2c5854a809700c401e8bff0a0200ac7e583451752000406a844d167e03340bd4031807a3f2c5ff850116320d1436c80010d7e018c1f483eb000a046401886d300961b0c0b48ae7167e0c640a48274809700f49358063023200c436983450db21afc5ff8501000a0fac58c8ba90d8605a40a483951fea09d2018c04b00c6046401e83450db21afc5ff8501000a0fac1f48b1924d63f2c000852b029a0504053803102d209d40b38ae706322cfa0b3c50f07fe00ac3038c4d02f615842a58fe90d9218dc2df8caf250e06040dd90f306de45ba08cc03d068a1b6435f8bff0a0200142eb841e814f14ac3614063807a2c640a4803d17fe140401683451f96018c02580a702ce12a436c80010d7e046413a831905ae22f459f85550141059e3fd800102ce17ac12c82350cfe18ac59f4119807a2ffc280802b005a3f2c1a280010d7e073462685610ba222f459f82751a2e12a2053c04b00c600f493583ff0ff62c6436c86bf04d2097405383ab0db2169450740a782820d0408c4063807a49ac1ff804b16322ea40318bff0a0200ac0168fcb068a000435f80a7072601bc263810ba00205fc8ce84292329029e36c814d14ce168c7088ff30b3a18dc2da817a80c700f493583ff00961fec13480630a5611641d54063807a1fec12e826924d60ffc0258fcb1752029c5ff850116320d1400086bf0bf616cc085845900c5042e1ff802b005a1b640a0810b07e604647088ff30c6e114c0bd410b89c205ec7f98118809700f45ff8501005a2c649358fcb068a000435f810b03d626fc81c85f90d421a7c360814d07fe12a413a8319167e012c2e841eb807a042c5ff8501068a1b6435f81eb0432082c01e926b07fe2c64117814d04e62eec800427380de1312117c20b007a49ac1ff852d0725082e01e8bff0a020d1408581eb24d600043fd86d90d7e09a410582198d860012105c3ff0a5a278c1d541eb8ff62ffc2808fcb000217d40b381eb07d22b9c59f80c3098a345a0f5c9e31681059e325864f167d042e01e8bff0a0200b458c926b068a042c2548167083e130c20d814d027e130c1ff900102fe43cc1b5901a82ff10bc21291ac82cf1fec134841f098649ac1ff83ab24d62c640a084c302330ffc030c17f00c1042e01e926b16322ffc28083450db21afc08585f70d822c141ff84c3000a0534533410b807a2ffc28080011f962ea405387fb24d60d1436c86bf07fe130c2968bbb0216137c031878102b2096c08c803109ae2d8c61041198b660d142f685eb08a6205c1de406384d2099c03183aa821700f49358bff000214040158fcb068a1b6435f817b056602860da822e807b028410a803d0e1a1dcc05040659a26069a025c56908a62cf201ec0a102163f5c354891b021602847eb8347042a00f4190892f0c66446c1ab82cf051617d408c8bac807b028410a8b0100020eec1ff91cb00ca2d8c0c0803d0bf606ac32991a4807b3f5c1a386a30d521abc7de821517521afc1a885bb009600f4850404b82ce012c2a04167829232d201ec2a304860c4488f82a11ed2447401e81eb04161d3c3a892dd0e1626846a490db074a3ada032c001014208545808fbd23960ffc0858fd7068e0eec5d4862f1a66103413982950c5e472c1ff83bb063e08640b383e900ca131c0d342738bf605241394295859e012e08c804b08ae069a10cc31f039a242a085c0a11fae042c0008ba9068e0c1410a8b010776472c5b181218a5a2eec2c28a092311042e050821516023f5c1a38fbd00020eec5d4810b16c60c5458a83ff098604840c0c787178504868b5814b015d042e05082150c5e042c190911b06ae0b3c2fa8119201d042e5d480a10c5e34cc206821516023f5c356862f0d520004540856908a6189c3108fbd0d5e0ffc1f98181119a3ce40a68bbb0776462c9438b14814302840858121042314ac81c41218002028447486b5021e028408586bf0ba223a42aa82e8821f2d8c087410b8142042c09088e900020864108852b0e1a38a41dd91cb04fa20ac93c86db0fd220dc3c88b7f2396194c1dd8a3f19e227dc53f8de50a262a6c8c6421180022d8c35a8294824323a45d480d519b2048420682110b6e08aa10cc0a105fe0004085821916c6028447486b5021f))))) (q (q (q (ReplayFast.packedGroup 6 0x4a1c0f0803101ad0c561ba866a840b16e4102404b8ab6012a188c03112890c162db85ca8253136c09442ff96e60742174c0bd13610b7e5ff874885af0a642da419f8dea067a159c149220d0abe22a8352854318e4498429980fe020c2a74295971a348458b42198e56086473a428b86ea0dec4f9427d86ea035e2918bd0811b035c0464275901a3522139c151036604ea122c0e722a508d62288cb2845f0304264422b872619bc1d542198e563a241228ea8842b00c484b402f8236049c017420b868a00c41cf873911dd07ae018823d1ec241fa0f1c37913d106ee07884c48347379c1af8de0831f063c912417f852204020b4c01302d105ee2c6862282d3009c2028fc082cf0e441dc854c822f045c8954165805e114c45d412f84b6054208fc4af2499045e3558fba821f18b431d40fb82e62e9c0b240c998fe2b8205bc443014d02be04382ae814f0e6439c83c0811314a481c406583662e1a031c92100c645ac214916680c710942179174809722ac270854c806300c40ea8031194a00c40008063023e0204009802300961e8437280ab1a66159c5fa8083004a100403291cb011101960188063023e00045fa87a10ab6159c37280810026008c02580ab16c6019405e84c5080217dc8e5857f014d01964d38971122a260c0f1893480c702dc031804b00ca02bc7eb911b10ea23ea057c0010062018c07d804b016e01945b18b15077603241f080af025e463a064c00116c6032407d816680cb18ac2db80650c423f5c47d83e90f5502de031804b000200c42fc912700ca2d8c08780b7064a059a05bc0630062449c000804b00ca2d8c2fc80b6821f00c403191270002012c0328b63025617e42fa83bb0d7e043c1f183e107fe0c5c0038413141e09a408b812f9836191460f4117a2f6461c2158ec280cb0064015802d1c8e18ac05582991caa030c55d406380c600c4016804b1c8e045c393806500020eec0958169064a04ba0b4c031019204ac031802d0096391c08b872700ca00041dd812f84fa124c252874d24f21c1441b84b90cc618f46788b7882432f1c58140a780020eec0534117842a31a2032c04b00ca00c40008b6307763de458a80af07c203245dd852d231502be3d58c7080cb018c01880010096391c5b185f7015e01941f08115016f03240b340af800200c402580631c8e2d8c2fb8b1507761afc057832507c6001c2f78d4309061c9c2a18bbb0a5a1c448c184b9182502be2fb85b30032009c01680c9015e0fcc2708120815f17dc226812081130eec14f916f14ee128a031c089083e018a044c06307c200c406480010776130c5b18f79177614b458a80af2305018e018808900020eec0318007016e1afc08b40b780c600c405b8c7082331a8434f83f2822f0c5c1ff812f1f7a13aa05bc6af17d1029e1f881a6811300640158027005a012c01885b700c618842df86e50c5e0a6406180cd0146045c2c585b480c7018c1f184c300020eec8e591790e5a4612031c3f107c6130c00083bb00c5012e00083bb0062012c0328007014e159c3d0811f07c2032408c895100022d8c1f583bb0ca63de404440a78062012c0328001077602dc08f80250102347c65587a10dca156c699816916c6029c7bc89a712e224544508d5111bd05a63d08081018e1b943b08ae70afd02de02580b71ef2107a05bc03100960f8406483eb00ca00041dd8b6301132c5405b812080cb020c1f4811e809700041dd80310096019400389510111059e5a18a970eaa2f0a044c065009600c404481671ef2194a0b3c1191b2a0c94202802d00560f9c1158215034a2e3c06541198c5a159c7e08115023e16dc39385ca811300041dd8065000e00c4025856703061afc12189490dba17bc5b1800d0ca632ec58a80d502320c9424684830a8631c45d786a30d5a2ed41348c0d097244848a28f6f1d7a0a9c0444119806231c409186af0d5a2dcc1f9811e80cb012c01880650232274434e89be823300c4041811f005a068c02580652236000422783e3021f032435a810e80cb00c40008083023e113c5b1844d0056196432982f7023201942fb86c10679019600083bb162a01942f741198ace11fc08bc1231b11019635489d50d9e09a491c404b8062012c03280fb86ca26fa05bc55b137a35b2053c11f018e1972032c04b00ca00c45d48c7102461abc3568c4907fe0fcc43b8081018e2dcc78786588143030c32d404b80020eec0188baf00962d8c58a80a1022e029c05b40a1800200c4032804b16c62c541dd800116c62ebc00386bf014202dc76283170cda053c13a82f703a102de064818122dd028633480a7062e1b9a025c031175e028426181170095028607d8031175e31c403280a11d8a053c05b8e81046a0742050c6ad0d5e0fcc050811f0e6a194a07dc031175e00048938c710776019400386bf0bf6028476283170dce18dc32881d08143000406480a081ab0bb419b40b78cb60bdc5154065806202dc0918c63016e00c48938c710d4626fc0008baf0246020c08f83e307de0064015861b077617dc134865b0ca6030c22980a31b1204ac03240b780622ebc041811f07c602dc41a804a816f00c4041811f07c6032429640a78cde09a40d340a1898602843b2841a81430eec1348063a396069a025c3ab04d2042a01ec3af07522c2a018c0010d7e2ea401e8bff068a) (ReplayFast.packedGroup 6 0x15643188029002a0d344418f3f073e204437f8289012e0b3c23780150dae1732080c559053204042ac854b0d3218c45964101833e239401040458c620b2c1678a71051a2252005c00b009a04f43fc400b809a29741dd80450ff6011c0058a3d0785002e02283bb163204f41dd80450ff605841a28239014e0be46388b19009a43a400583fb02fe2d8c0da81e3060e483c52b8e9d0669002e02283bb24d60d1411c8b19014e31c452e87fb147a058417c810100a2013411088d302fa07e40058741036a078c27884568017131c0054161877601141a28c710472029c93586d9009a43a423285d910fe0ffc0b0423994ba20620f1c5cb14a506d6889836b206d011e2718520808b078c52e882f036a0f04175827f008a011c1638f3b04aa0ddc1b98a5883c7013430682eb078628741b8804d0c1a0bac1e18a02809b013417a860c809b01340f1870d03c601342f282511dca08e46e3825524ca1b4c360878b047a46347fe85cb1da6294a11cc251141608e47728c5684ab279c1b889e884730134397823c83c7175c026c2511dca05bc2e88489141608e443881f31ec2096c06382f71d7e013410d909910622d8c52b802b0e2222541f485cf22d901361288ee502de17442448a0b04723c8c8a3912303c60a9c7b8804d083108e60b78baf04a23b942e884891416095c6e382550472030c0f182c70caa20541b041e383c627e212ac867002e09522f5cf2304af41fc3534255805a33e2128c7170bca094412b82550bae426a2f2c72f1ec90946128872f047a08fc00b80c304fd094675782511cf6175e3978f608ba30eec94b87fa8b9b09c40e345439ef2150a09bc55b026d094e8b28ef904a6430a2e5c63f0c7a29422dfc9bd0b09003630e800c8b6f1aec59845b58dda1cea09bc173026d0d7e1af801e87a30dc44fe42d78c5e0b3c1e8809905ad032e9db80cb19ba221a2d9c5130635169636c837d0e0d05de2b78be082cb05dc0b245a38ae2145c2ca451f88e247dc2f284c30e620ffc7f3896b18890d6628f83588b3700c43874599868a029a290c3450a410936884915d049a3b9a2c3c1e102dd15a62b889671249159e1b9837b15c90eb651c837513fd0c6e18d8b6715c907f611881fd014d0a1e1d682868a5f14bc2c243db8c5a3bfa1ebc21f1a7a0ec65279027152d063e39d818f2405001e00c802d0db21b542b383b107ae001c6d683bb1c1a00041918cce87af1b5c36a8019005600b491d88290efa0f5c1ed867b0cde1c543d386cf0dd247ec3ce43b18032159c36b86d50db200ac01683b1209a1a9c3678007079a1d5c91d8829141609443be8729218e414420c43b18032159c36b86a50d3a1b54015802d0e6615a42c38dad076248ec414880b0be21d8c3be842501e2132c1ed879b0a56180a2c3c0190ace1ccc2b487a70daa1b6401687570496161c003877507460eec70680010e6e333c305929314aa0a8c3308cd7100d161e3d387330dae1a9434e86d5087648ec40585f10b824efa2b4c6d520460d9c36745678db219e413f80eb2532122a2b2c50d06d24dda188c52b1b26159436943078b66086c10986c10d7e1b6493a9273068a0c44183817f0d62001440d8fc3101d159636085fe82bb13542bd815c8a8740e42fc814f16b5014e0299087086a10a473a454186e62b220c3c0e1030d082650e8ab7041229b214ec01f0539124e0fa822500623b62192c493064a478a1a0ca6f0d5a0d4a04ac55b0dae18b422883411a162ef434c86ab0b360252299c69b073d11d62e9841e88e711cc23a4531819a030419c452380623b9405382f50911148605382eb0911146e07683388a2b030c26245018b7a17c21f3c3f907cd13ce36b85590f6113b660192711aa513ae2b885171651135e2b884d689c315c420ec4b90839136e074915289af214c49b85308993145c7c744bb883e46c2252c43b238d128e28e8571077a1f243f085948927346441c44918ae21072246c6b70d722b5a20ec59318f23ec20d1c1a304a2095c20e44878d72280a209c41304aa0944758447d89662e72237c6ed14e111a635b86b915a1119e414849482ff16dc0bf44618496458a0bfc98b02fd115e3028c5088ab133c2898cbc88871aec6a1443f8ae233f448b8666883735542864413a13a095c73e440d881a16642378e6e881b094412382551d05100625c8cfc87df1f7c1f742ef809a0bba1f9c63f1a8d0fc628e8cea87df15c42ca43eb8fce1da424b43e789661eea1dec51d099e32421cac4b9072715c482c43818aae0e02193c6310dda033c6168326872349fc8eb8852837b258c3a0830b1cb613fc0de8010871714a4582438189b2161a11ac62d0469047e08f8af682f718ac0bd40ab80ba02aa16bc28f05ad0dfe33c827f009212621b2c25504e9025631692250c42108404a801086bf18b42b386d50df20d0216bc55b08d20b5a1abc1f504d90d0e2e28702868311445ca433da1fe37b2191c02d0fe10c3626c8d4d11321af43168e5b0d920c340bb84cb01ca0c8a186c4d9061a493219dc5591d2a067a193ca9d2355067e22883530c1e1aac0cf43258c7209e46684321963208541a28100863f10ec44e40d78d8a0c7c01880d70e2d0c7e190837f063e2b7a102c34b04090c8606b8514863f146c943431b86ea4402145c62b1aed035e06b81e100020a2c94340d786ea)) (q (ReplayFast.packedGroup 6 0x230c1af8c8f033e327a1afd36b11850cd6462837710d503f607e8995065b14ac029419f8b8a067a18cc873118503f618c897501fa255c4ba831901fa0cd403d807712de0cb449983d90fa61f243e0851112562cec211850a866b0c644ba80fd0ade25ba196c31912ea03f402b88bf12de01dc03d8753026b1f5c09a40fd800201ac19688b300a614a448e89390d7601d403c858507ce15c427489050f1e20f47d7892526ee233c31c83a3055a0f340a58851028a3f9408980fd1f650cb60298529065a1f443ef850f18050cb603b807b07b2472448c431980ee01d44ca86bb00a60c64000832d15de14a449f8bb700d607dc6cc855910aa241c3489263197d0cb618c80010d760cd419681f71b3215641af884507ce21321afc55b0aae212219ac0530a1e01ac0fb8fef0ab20cd435c835f138624621afc0530a1e01dc03a81130d221d143e084ef190e0fe44804335915a22a41f388b08633000446a831911710cb6000806a864f3cfc440431980ee01e45a4430780f601d403c840f105a27d2162c3450a45043e0878af6854f18c49c142998d16215a146c79b0e42141c3b8426f858a0f7a11ac3ff080a013c22540538002014c56f86d3046a00042fc805314061b4c11a80010bf2014c146872f03c22bbc13782290822145c20f90f8846b000411a805315bd08d611a828d00a60e540f08aee846b014c0008af880a708d41538be3046a0a9c0298bc1051a0a9c11a81e10946302a029c23500a60a9c93286a118be1d742c283d318fa0a6426183071dde46ec218919e860f0c1c219842f1dd10c1e8cd84351d9908d636992650d42014c0f085f90d720a341b98a35148613245128c7d094628b2029c351051a1b4c932869d0e5e08d42fc824523fe07840e981e304e6455427a8ff1043e0c1c33a86770c5609bc029840d21be28d426b8a4a860f499434e82350da617e412281e304e6074c1a8915509ea1bda11ac2a7051a499434f872f23fe2f8c208830703c2302c80384d72362307427f8585099608d423e91a8860f2f8c28b82ef83c2302a153c28d0c7e1ae415341e383c63f9a174c36906d645dc5c890f8854f2a1c93c88028533052427d428d8da60a642fc872f14920dcc146429983c20a3435c92650d3e1cbc6038bdf1832145c2b884b911fe2f844ad8b99182e08d45fb42938a2622d2146c72f00022bd213ec5710a2249ba137ccff1eca0f3212bce591dde142476b425584aa07845b1425584fa00c412a805714310956362803106f61172128c31d1521008e6748215128d005609d80290046005459942398a2e15a2110c4b90a2e02520fcc517080107be25c8517075e33f20f1c0290046047421e41d9805a391c5b641b5895e15ac68a419f8dae16920bdd12b02f5063e07785a082fb3b0412790e682eb056c29e8b3482cb2ad450d8a0082c31b6c3c88f9f1dc62cd42be868f03de2d6463d41358d721e62098ca3d0ff5045e63981019bea109c6ef40958c7a15a2048c55f10c1011652b837315ed00fe2a08a2680431b64540400f808a0404318800f0ab21b5c1af8173012a04c2007c1010dae15643188a81008a003c22880910926191c01f8116801f040436b85590c622a0402286470042003c6c081318dce1a6c409400f808a040436b85590c622a04323800f022f18c408b81c7091d008636b85590c622a04010819e822f18c40e382ef092d04062ac86310202024408b86d7150200842268d8102c1045e08091290ab204d408b84c1019a05d40fc89930a9d045e09a86ed0202024409886d70ab218c454085e1022e0ed40b741358c62156424a8045020202440da8eff01c61a0434281d90baa04d42a58a1305d104d63188559092a123c0808045012206d477f80e30d021a140ec85f30e7e4c3c09886d7150215ac3738117074642e470e83b0822f1b9c34d8398812318c42ac8451022e2b7439284210c4a05940ba86ab0c9a1634376854b0122063a098c17d008a18c408081b5026a04c42ac8e9503c60cb418c8eff0dda05d40fc92690a9d078e0228631020206d42ac817d026a04c474a867f0d0a078c0fc826f0dd907e60ba83a11765078e260855909620be42a781750dd904d6318810102fa15642fa85f9026a226449d8bbd02d21a6c1cc83b5064d04d65b1813483b318c424a8d8f1dfd06d60b98533156504d62fa817d008a18c42ac8135092a123c0278d8f1dfe263c34c8b94826b05f425e85f90dae15643188a8100e217d466081350ad6067e37c854a826b49fc8eb8c1b181e214c09a417d82021b5c2ac8631150200842a381618a661b9a09acbcb0a3a49f2080c6d7026a1564318810108a201140b086e70d36272c14989c11e7e0764226869b1e7e1a6c4e5801705260204376840513ba29c20b0c6d70a8e1b9c35f8020820318c42ac86d70dce18c42ac86991766152c08081610e75040634c85590a962ecc0808161897a162a080c699172a01142ac863101c23bfa022c6310ab21b5c0228bbd11ca1b9c29c914f02020b3c16480970512004437686808203011431885590dae1b9c4728539026a2ef408085e102c20a2415c85b482c3453c34d85390ad618c41658399012e0e8c2588681095e12f43d28b7516c636845204045820218c42ac86d70a8e0584373869b229e3cfc1cd839f1022025c260804482c3040422685470106) (q (ReplayFast.packedGroup 6 0x1c62049c00910b201ce03d807907ee1d1c3a587ed00e5012e006899500120c6407e88f711c2192447c8ff10c663fbc2aa88e311da0f9c473400d8ab2265400483190f61002607e800911fa003445f803106ee2212006c0fd00120dc447e400981fa0754006800911e2012c4788093003f0ea400f409380ee01ec698893e80970dc4459401f80ee01ec3a98a071f8d003693a800c80130024006801f009601ac5c1404b868a03ea006c8d5001a012c1dd807b074e36dc03b80790151012e03b88c511da4d743c8883f1b3a239a006c077001a15ac02588c526ba4e6c510404b801a15ac03b8079009600c41c78334809700342b5807700f20dc41c788a2807b49844c3400d801a00f4025807500f20eec0c88f4e80e7185434386da807b0ea49e0400d8096002435d807526ea0e2400683ed00e60a741af80cd02e2152448186c1027630fc4c3809306fa00f43748f430b823daa01ecf771f0e3c94284803c812700241af855b26ea0af437b40738096002430c93750d76064c373404b801201cc006800900e60e2403b8099053e00b410184f1130e30fc04e80ab256201dc834804b0ae2024a055d2b1071201dc05585c10dd240fa055d2b100ee1ba4830409da106411c2e0906e813301cc004807700ea01e430c861f013a3ccc841809920f602ac363905d0cc223e41c788dc813b01cc30c80090712027446186bb00ee01d42bc926107be261c61f8f271e6a1704796409d80e6186446186bb00ee01d404e83df1e6102ae34082830cfa17e49d3409d80e6187c30c8009071225d404e80ab0d020a0c33e85f924ad02ae2b88952813b164425b80ab013a23842b7874111d502ae44687410ade224a04ec07500f21bc43b6876f23ae0e840d7845309e20fbc14a407380ee01e482a8073013902a63c48b34813b01e403b90570dd20eec825407395b6230c00486bb00e6185c1ef409988ee0394262407395b6230c07083df08fe3f62025c07700f601e44768b3912fa2cd469f86128013002403983bf00ea01ec03c8f55013a012c1f68f6c809701ec03980750012012c04c8f908097002403a807b00e602741df8a111eda012c0dc8f1f01523e3404985091efe107c03a807b0bc60dbc7a3409981520262039c0a9013a012c00480b101562b6c059807500f2323c0398a111e9e04344e88767110e032c05a816b017d043603c807515b606e478c8f5b247a3c142848092817f274422782170a6102d647986ff0a3502ce06682ed10460d0a055c09d0776002405480aa816302a404e804b001201d43ea80b50d820eec4c38c3f0f5a02cc1be81b9016102d604e804b0faa1aec0e2871d0166331c086835f0daa2ab2059c0a9001201dc03a88b6816302c404980750dd23e1c2848f24816301d47b98f6b1e36142449f856f127102a60258584813b16dc04e804b01520a44a0e40a98096002456d816d016202a4a0e40b1a83a29ac7e240ab80ea01e47af8f5b0dd23d3a054c0730bbe3f141488931095a2b6c30d816d055e23cc191409d801201d403d83bf00f23d541cb8f6d02da0a4436c804b013a064c7f8409d80ea01ec03c8f551c0e16247c880998dd23e32025c00900e601dc03a8079009605cc794828903a1012e36b844300961b5c2ad8ff1001201dc03a8079013a02a404c8f291f363cac05583c700ee01d425b8d3b1e61026636b855b1fe2012c04e8099015102ae1d388dc815301dc03c8b39176e2cd435b878881331b5c2ad8ff10132065a04ec8f9051e23b2049c8e7074e232a025c6d70ab63fc4049804b01331aec6bc40938b9206dc1c0404b832e0e62004c1951186012c3198009170601dc4ba895f124e15bc0d6404b813a0a8c05480b1016602d403b807b00f2012c05f8093013223b4483895916722cd40b0878f0d1216ba04cc07700f601d403c83a10f5e103c1da88e08127065402580bf0126026404e80ab11da256409b82db0af624fa09bca6f068a359a055c073026e29bc3178291069a02ac1ce413780f60e7c48287ef121d02fe03b807b12fe23e44b687530ade3aaa025c195013a156c025822f026e23e448884b3075202742ad822f0126026403b807920a6419415c82b705e2059c05f81c31101059e0cf83b905ad04de2ad8099013a01dc03d8079026e0a3c1e184b920e2414c83282b9056e0bc41dc816705ae341a1e1c09d078612dc1e3c3a711910f0e03b807920a60adc1e3905a845f30cc1178e76851f01dc03c88e1118a10543d7923726e104de09b80bf0ad60a3c470830711ed0a3e03d8079051e0e54487428f882a3cf43d7404b832a026403d807911da25fc0258137072a25f2025c8ed00ee01ec03c8b39166a1e343c887ed107e27d44be828f009615ac510428f80ee01e41478d010db50ed646489051daa2cd21d0c07700f248dc1d088eb166a233a1d0d25b00ee01ec3a942db80ee241c4be897f05b625621cfc07b00ea103c18387af24b63dea0cbc173032d0e6603d807911da25f44bf839593ea1fb441d8b10832f065c259819f80ee01ec03a8079033e23e446e8b3508d61ed43c7419f80ee01ec03a8079081e1ebc91b830711b22cd447b419780ee01ec03c88e11222243c4fa87ef0fee24143c88173166a23220cac195032e1aec4d1819f0dce298c1b0806a86fb3d2c7cc85c11f090d7e1be8342833f01ec03a80790dae) (ReplayFast.packedGroup 6 0x2b7c2b8858b1fc902c601d8079048617fa055c099048600ec03c85ff0d82051493240a9813a33e41098830813b086c67b4099807601e4121860480eb460c1b39108807701e401d824b048e0d9c03a8099013a05f40ac9148813b01e401d824706ce01d404c836b0496090c04e88331ffe04fc0548107043902a604e803b04960dac2208ffe813b01e403a871a8133090c81d876b21520bac412407580760dac12380750ed6050c7ef407580760dac1258075056a20cc0a18ffe80eb00ec1b5836704520ddc1b9824300ea02640b78ab9192a23d45588aef0a5241d4557409980ea00ec1b5824b048602640238f17106604fc7ff409980ea00ec1b3824b00f20dec121828702fa452409f87fd06ba051c17686a30d5a463c2538f010da206aa03ac03b06d6093c12580751ffe056472e407580ea050c4194075879600ec1b38287028605f201dc373013a01a4846883301320a1c09e8fad00ea0a8c15f8f4d01a600ec082904880eb02740348243211a087c0008074813301d404e8069079620ca03ac09d00d220cc03c82430a6229ac04e8069211a20cc121807906660ad41bd837706e605f403a8abf0a422c5203ac09d00d20a1c121883300f214c41998075211a0ddc1b98c9501322ac42c58aef0ae2445204ec37706e6090c749809d015205bc64a8ab115de15c488a858524d20a1c09f8147222230042888aae81533a4c0a1809d1d26090c14383bb14ba04c204ec1dd04863a4c51e809c810f090c035837b06e62bbc2b88ad9159e133c04340998426086c24f883080f3026400080788127008c1e6407986f60ddc03c8b7c808f0eec52e804680f30ddc9308b7700f22d9404c804516ba1a8c638869f0d42090c28980a90a56024a054c09906ee2d945b784d70ae213a41f38b79107a2d3c37781bd0642472a03cc099008a49841bb8d9324ca143c5ae8b6516de2ddc1f383f1077a135c2b88b4f07ea1f245bc8d750fc212bc9268df700f1029610a848881330dcc1bb8ab701320dcc121800d014a1804029801f0a1e14ac5778af515a22b7c2b883f107ce135c6ba83f5023e2b0a052c37306f6029204cc37306f60264052d26115f502661b98377048602647728cff1bfe08fc11e8f611eca031c06180cd002e07fc0bd832f04fe0634129409d8ed640ec1e58143050d02661b9837b06ee090c04c80f9043e02741d887951835027612180f9043e1dac0a7805281332ae41148ab1083e365a011c7fb00461222049c00b06b90116636928e803f14a4029400d80f2090c006805306e60dec460806b09aa007c56c851303c22bbc2b68087097213a457c883d0dde0e8c197401f83c201e4006805306e6090c0358aef0ada145c00f813d0b0a40cc1b48b28803f007c00682cd03c609ca00fc243001a0dcc1bd81d300a626ec159856304860dec0068053007e0dcc57784b300f2060c2b7838d1556011400f80a5012632841c18ca8812715bc2cb40458966011441e87e3243d01162b7837b06e6090c7e386eb074618e4649893115f205dc0224077a17a0d547e6400d80ee14ac294850f00f20dcc0498adf24c20dcc577856d09aa0dcc5688af504521044006882720d610ec3e583f90fd62b0c28c85c70c6218e42d585ad0c422bda049c07706e614ac5778adf00f2143c57c856d09aa12e42c987e10f9214341b481f880ef0dcc0f080770a1e01e41218aef00d614b426a856d062a181404984b315922264555838d03a626ea049c06b010f2bbc6d0859306d2106a03bc07b0a562104899845b048601dc7b08f65029e104a03dc243062a0dcc57d4077a22a091c03b90c080f30dcc574800106ee2da203bc30f222a05642304075817a031c19c40738576124a035c5670759012e01885f50bf20cac457403d85fa0c9200fcac91376021c52f400980120de400f800100120dd445c401f8012007c453837b006221b200fc375001303f4478801f00120dc4444803106ee219200fc01f00620dc445c401f80d601dc03a818900ea01e43a3871f003e081c158401f86ee01e43a19237239a21ac1b887fb10d100362b691c909aa104428b8a9280130024006807700f6007c4ac803d0e86496c025403d8012007c006895901fa23b403b803d16720e9c6af893e807b002400f800d00ee256403d803d009714fc49f403d932a002400f806b00ee01d40c5811124e604d4577401f801a257c00f899500d61aec03b807b00ea01e401e80731346157449383d909a21f640ba874b11aa1a440c58809117100f607e88f100ee01ec698401f801a01dc03d8079003e1fd43eb803d080e012a039c0fd11cd012e006895e807b01dc03d89690a7e253200fc99500f601e44c489f51a1200f44c64009801a002407e804b1086007c428404b801a01dc03d83f70e86496c3a9895e801b03f4478800d132a01dc03c806b07ee1d0c3a591d7246e2cd4025898d11aa18bc35d81c91fde01cc1a284690db501ce148862f14de134c2a283a31afa1892025c07700f2012c03583f70e8648dc59a87470f66163c006807b00ea103c486833b11a901ae004885880970034317899500120c641e48974801b26540048319001a012c0498073013225f42aa86f700d600c41bb887c813301ec03c839480e7026418380731089026642e8363121d024e4ca80090632024c42e89a51fe2155c49683f70d6e)))) (q (q (ReplayFast.packedGroup 6 0x12e013804100920a8c02580a32206010415180270092012c051826101a6018635e86bb0a5a010415180270092028c07181d5127a051403040d381c61af41d5843d127a0664139404b8dc61b8498780df00961f9c055d09f091d012e1358df504d61aec35e842901a6387a024c6e30d7a1b84651804b192e0ffc1f5849519320f8c2158405009230d2025c431195a09ac61a4041804e012c05580fd008219e464b8ca3085e053c65340fd8546009c02580c70d761afc072c0b31885031e37186bd0dc202f4651842b0862326464b83eb07fd02f635d86bf01fa1aec35f842b014602cc69640a381c61b8c37087e7213e123c12480a28157384c6568679220631cc047d09f0161012e15181070095009e01386bb0d7a023c15180270d761af435f811f076234e4859816e811f14b435d86bf0b0d012e35f8315018d009e01382a30096021404780e51bea02f41fa80aa81cb0b9c00986e30dc20fac91387e70b7a107c0168ff315ce0a6a055c2e70dc61aec37082610cf617ec0728ff307d6125c40b9118811f012c04286e30d7a1b840478e131bea0fac1ff8ddf086210bc639814f1c3d023e02580850dc61aec35e86e104c209ac0558499011e04dc62c40d383aa14b2047c6970dc237243f384750c42023c5b640ab810a004c37186bd0dc20ffc1f58d4f06ce20146d9404b84860b9c04286e30d7a1b84204804b00d2034c213842b017a440c6ea8d3504c20ffc6ac849527c20f8c384840525ba005c82780aa817b0b9c0788147017a377a025c409010a1aec35e804b02aa02f40b3cddf084a058670f85a70a59055607882e7028f19ec19b9119027f07845c7404b88120b9c37186bd0dc204d41358c67084631641ff849507c6000c2028c39002e2d8414d84110c3a012c88c41358dc61af43708e1318e6108c6ef83ff087a44bc0248466817b0b9c00986970d7a1b841ff912f08e20a6c310807d817204e40e78b8e804f1b8c37080850d7a01f41ff83eb004e02f426d8135085604fc1548d3d020e34d209fcd85020e35ea09acc4b0552310a05ec6e30dc2021435e807d07fe0fac01386bb0d7e02f45dd81e1025b16cc4a540bd817a1aec151812d07ea1a6c35e86b30d7e2f0c57d8be5183e133c208833f1836362c34687db116a2d0c5fe8bf913c104b637186e10d7a0ffc21e86971cce0c1431384510006101421d82ff009209cc28786bb0d7a2f0c5fe8801214e14da05ec6bd161a4a1a03ec0850dc61b8409a808107d601f401340818d761af409b407d826a1094213807d055234e40a78c4280fb35fc0a78c4a804f34b41548d7280271af435f80250102004c013807d080a02f4112812d027e04d464b413f8d7a1b8437181690d7604de06b8180826b34a41548d6e825b226c05ec027244e04d435e86e10dc605a405e914f025a131c1338265220504d60098081004a01f40ce869b1ab60d3c19840ab9ab202ac6468e1682630ec469c411f8d7e0c52086cb151b95041e35d90d881fb0c541d88d3481f71b8c370837e81f31aec35f884e81cb1b8c35e86e101e203940b484c681cb1a5c34980b90a01031e35d86bf07ad0316322937a817f305c31e8c1881670c541d840b18862377a055cd591c2e17046f4409d988e31742e08c76813302d457740878696055203dc005149d01e60e3823480d7145c67e406790761c14181405b9b6a122a01fc697221d0026004805a80770024693400d80124a9a002c03b00020dec1bb800d000a2df2006c03b001a090c003c871211d0016006803b03d608dc06680c3018e1b0412185d10d7e01e46c984cb007e0d7491c811b005e096c0038a69000a04ec033403f80760d243548079001a07ac3608d930186132c0228237019a090c2e886cd0bb604ec01f86e500d600ec0068243013a25247ac83ff00cd00fe01d800d03d61b043548d9304863b9401f86bf00d60b24165826f08c901ae066800d007607ac3608d930b160d2409d92650a1e1b342ed86af00f2011406184cb046e090c77285d1091200fc0358361175e04440938c5b029a068c20983f5105230ec2a98ba480d70034121825b07ca019e0d3836900cd00fe01d800d048617aa01dc37300f22be405981e101660dcc57784b900f6014c287843f15bd003603c824300760264006801f0c09003604c81e106e602c405583a300f2003457b8aef007e2b8c3f2853a807f4ddc0fc8837091a49e2006c00d007e156406280ab00f21144035862d0f2607dc94c84cb07b500fe058837315de00fc05f837301620264029850f15de02ac1d180ca807f0dcc577807906f6090c57c803f010d032e67e8ade80d70dcc0588aef01560e8c121806b159e320a062c00d06e602c457780ab074600ec03c82430c0a2b2c56f84f3017e33f2006c0990162003205fc07906e602d625c8ac68163000404cc0b301560eec03c809905f2408c10a8598813302c405980ab018a0eec3fd8b1900a2046c44f83450db21afc04c86c1114a206a055c03b00f2090c3028079048600ec0558529087102ae03c80ab06ee2dec055807904860c44059803b0bfe0ddc05a8bb709721cbc2878b5703de025458480a516bd02d6055807904860c441bb8b6f015602cc1bb84b90a3a2d940f78095161e02945bc40b386ee0dcc55b40ab8156026201fc4b7007d02ae1b980010396014c2958aef0156) (q (ReplayFast.packedGroup 6 0x1afc1ff843d1c2617ec2dd804b038e015401683e30c8e12540d282b922aa35ec66589a1259e2d1a030c0030092090c01386bd086210ac0308d611a96353c1ff909f1c5e1cfc22f8c891a3a359416c86611d95018621584310006012412180370d761afc02590c50bf616ec0308dc90ba6027c6f140618dc61af437086bf07fe10f40e380551c5e00b41f18647092a069415c81331ae633144d092cf0df5012e024802700c1000e0248243004e00dc00986bb0d7a366c6278d4521da000c38492dd086210ac6c68d911b4e38bc39f85fb1a4636ac7ee4003802610c46c686bd085636441f0909f00063502024c6bb006e0124025807d0c0a384a03ec6bb0c0a4312025c6bb0095012635d80490097181463940498d7600dc04e86051c26023c03e402780261aec37086bf010a009c2fe8d0f009234f416480b28093004c37086bf03e60122013c013004e02140258276804f07cc12e808500261a6c35d8da9172212a46e68b63004e0432042c03700261aec35e86e10d7e021404680ab016231cc63385db0baa097462e8c77059e310c211866118b22be4116843d009e0d540e9914c816302ac151808d010a00dc00986bb0d7a1b8435f80b10bb6175412e82cf216e02e470b8de905b212ac213842d1372375490d83c507fe01e423d87091296117c1e78dfd0f2e1f6c22240b98d761afc2158df905b219844dc83c5045902c601b808d010a384c0588e2b0bc6440a058c2430d2e1a4c31c80b90bcd02ae0468243010a00dc05580b10bb6178c7098e2b017302e48628d3c8173198416c86bd0862377c1ff909f08be3b2c65640b1806e02ac04680852206175412e90b7016237e42158e1681631a5c35e86e1016237a425584271baa486c1ff87090e16117c3cb9337123e328c23d86211bfa21bc1ea84470c1635ea058c6bb0d7e027a055c085006e1aec35f8c7318ce1754051cc77013f1984701409d806e1aec3029102811b027404280370bb6178c709808d1c55027601b809d0baa440a04ec6970d261aec4cd408d8cc200145264085806e004c6d38d9b189e176c2158d9081031874437407d9a7a004c35d86e10d7e0b3c059406983860f02030c01304d9012e35d85fa8093088c10f403f8d7e1aec0028315149d00de35d86bf1b7e0a62013c6970d761b843d68623035500661898013807e1aec009801904c243ea00cc013006e0e946394013803200fc01b8013004e09ac623804106520dac1b38c3d168a3152020c6bb0d7e0a62013c019007e0bb401b80130d761afc63991e7004e012401b8c7301d200fc0e580d4804f009c8a7832b16c603e200cc0370d2e1a4c020804b164631cc00c82e4808300fc01b86bb083e18046fa8c730cf204d43399206807f00dc35d86bf007e01043008c731c5603a413f8017003208ec2bf8d611bea170418a8c1a808300dc020826100c1010601f841f008209ac01f80270d761afc6fa8e2b1ac2170412888ae8083020401f80370d76306c20f809c807f00dc01386e30d261aec37085bb00d201f4121826704c209ac2fa803f18ee310c62387e703d23234630875913320a04625808100820fac15b81d9244d020601386bf16c60c74936407d80d2012e01b86bb0d7e041c302914f043e039435f821f0d7603a426d867901f6012a034c0370d2e1a4c2f4894100d201f46394041806e1aec35e804080fb03a41c24069806e018612f8c7280830ffc0c08c58806f00dc37186e100820fac84f87e700d2045435f8061063a004c479869b056e1ce4913802b0d3205e435d86b316c62c5418d877f02c501a601b86e10fce1b8c02083eb213e123c042807d00c101060308243006e1af41ff804104ce098423a82dd010229846ea8d291a96378c06d915a80831af41ff80411fea01a2020c6bd07fe027c03080270d76453c195804116c629ec5548a8480c300dc03081070d761af43b480a280c300dc3f386e30dc2018405583ea80c3018435e83ff00d302c47094061806e1b8c35d86bd0dc21afc302914f043e02f41f583ff009701040598c848083009c5394037804e1aec35e86bf009601040308de91b9210d41ff8df51bda117c302852d0cbe453c338858f043e37e469680c7094200dc04640618082012c01386bb0d7a1afc21584271c26375430283ff229e117c10f80c706ca34d2020c04b020e0014020404b8026090c020804b0cf6446405c81cd171d012e1218041009609846a786bd1b9210f41b38db308820dac673404b8486010413086bb0d7a10ac2168427009637546ac8e0b087a14b40e6813b06d633ba025c2430082009c00986bb0d7e19ec88c80b91fe6117c13a806100930c7414c404180d2009c35e810107fe117c881848504ea32b2013c6970d261af435f82a3004e191c10f8159038e099c12c8b230afe045a013c2a3004e010412180490096018491387e70ed2107c00c85bb00fa30d46218c5918c230bc22f8c7304c211d46238c7703b2323462581090eb101f603087690d761af403e80a382c2027e2198dde80fb489c00c80f10dc61b8433d82dd1e0e0fac0ea809e80c3012c00980610cf601f488c4061995a2a2c08b404b84d6012c35d86bd195a37d454581668097097c13586970d26107c2f4813f02710126020804b009209ac70940498096009c02080490546028c6338de9085a384c705826100c1) (ReplayFast.packedGroup 6 0x2e7c0438c0d09922f92043c08103c22df203dc03100f5021635a805700e102061e2871700620a6203ec635006f157c01b4003800611ca03cc00319c901be001922c80db000c36e4067800606a2030c0031149017e00185d880bb000c0e4405580062072027c0030559012e001899e8093000c1004041800633b201fc003141d00ee00192288073000c902403780061b9a01aca09183e00ae6618c20804f1564006401980ce375a008c00303ad0036008800d15d20dc45b4401380060242008c01306ea00445fe4013801a2ba2008c0530a5600345748bef00223e8c5e74011803e2ec2006c031000a28ea004c5b900520a5c1a5808706162572001c0030d761af435f812d216a000e0048143000500260068e1f0012003467980030d7600443024009801200340098cf300061b8433f803f0023098c1b58d5c801b053c00140098d761afc02486bd0d7614b4001800900de004c35d86bf0532445c009805d07990026002800300261aec35e86e10d7e19e486e8315059e28c4098400380720044004800d085a10cc21a8003005612f46f44011a1460022006c0090006003400884bd2145004600486bb0d7a0ffc62c825503010036004800300261b841fe868118ce10a42178c5d0e7e3162004c0190d761af40138c6b008231740048c59084600d46334009804e006435e843d0012358c61e40098d7a0ffc0138c6b0082317402f8013189e000c370803b009601540308485009e11ec3408c67080a00dc036800905aa0b4c62387ad189500266218c610936090c0098c4f0006197c34b86e1001a00446258627041a37ac380800918a9004600c869b0e4e0bcc79f8308801b090c001865f00261b841518c9d059200340d0801080db1af402784050006004c37083ff090a1a0402586e302d2006435f864704ba025c62384b106de3152030c055004e00ec02582430d7a0ffc635801300061aec03082a70a59018661a86bd07fe117c0098c4f0006197c37186e10cde12541f181c700f2310c76582d505a6311c0408c4a80ab009c639404b8d761804639403b804e00ec002804a807716ec35e83ff0026313c00186e10d7e1214027847b07fa1a04633840518c217d432785d5006e126c1918c47188600ec0d0830880971af437086e307fe117c0138c6b0082006400180130d361afc02581c70c8e0c8c01683e3059617d414584950cfe25cc06484c10c9e0c9a025cc350026313c001865f0dc2310c1678ecb05aa0b4c16c8c47189631dc325886e8083006400180130dc238542ce8040804f009c01cc04b0072000c00c84bd0dc61a643f385be8097000c00986e100830ff423a86808073063c00c40278032009c0158431084e063c6f4402b8d7a0ffc00c818f00a9009e01580270026109c6c88003020210c46f4866f1bf20b6432f80050026109c6c8803900c20f140204027804e1af400c86bb00aa00d62ce852c805700ac6f686bd0d7614b42cf801880570064215802b0b3e1af4215802b0d7614b2015c01900061b8c34c8e0b097a11c42df4027867a10cc8564019809600ac01380030cbe004c0028d1f00da0f140f0813d0032051403e8035214638846cf82d900c101f635d86bd17763332036c6bb0d7e1af44a580030056012c036807d07fe05146ec85130e2501f6001802700261aec35e86bf097a2dd403e852d1b3d01f635e86bb0d7e009c00184bd16ea1304015804b00da001406c845f028a06cc09e8dd9199a079424280351c5a060c0458ca680db010401c8d1f000a197c1e281dd028a01b403082d107b901b600984331b3d018606c806c809700ac01380030096018470d807d1be21aec35e852d084e12f41ff8dda80fb1aec35e87690a5a376c25e81e116c60602030c04b005610b46f887690866376a025c02b00fa012c030842d19cd01863b4843319c5012e03e802b004e000c35d86bd009633cc030852d084e12f41ff8ce280fb009c00180130dc2012c282850900c237b41b58d5d01e61d6c33f40618d761af429684af0d761af435f84bd03c20edc595894a8097012c00986e30d761af435f86990636445c0ee83cd08b614b42a681510f4a02ea025c1e10d761afc18d402b8d761af435f8c6f005630f40258c6b0a0a01f45dd404ba2fa009a015cc6f005604f461c402b828a31ac088871304e6140c015922718b9009e02580270006004c370868107fa11d40308c3d028a31aa030d0f5028a33bc2158ce68097004c001803f07fa1b8434084750096015401386bb0d7a1afc0308c6f18d6021462e406180260ff4370868108ea17d435d86bd0d7e01842158e0b1c1e0216296850900fb078418d40618d761af43708ded0a5a0dac0e681df1a9e0bdc120835b005a105a02acdcf1baa10ac62c404b8026000c1fe86e10d0211d435d86bd0d7e0fd4115852d0093078414c4037802643b406e8c4e804f1b8c28785a92145000e0248027002609b435e804b00c2316421e83ff000600dc63380dd004e311c02482430dc61aec37086bf038e015401683e107c6191c62e8495034a0ae424e842922b2312c6358c73187217ec2dd8b6103da0684296813b0b3e30f42848c6e80c300dc0258c6700061aec35f842318ba31cc2fd85d30145012e013803700c2356402590af1c160dac0a28cee809700dc01380611ab2004c876804904861b8c35d86bd0dc2))) (q (ReplayFast.packedGroup 6 0x132c526800f0016006c1f283ff062e252200dd14122e219848b5400f9d863a943308ebc8017109c21891850bb645d2003c0030002008c2878007018603340f28123025e2eba001c011003600c40048005008a000c7f0800b16323e741ae8349068e1abc1b0801d14522834017900b010a2ca42b585770aea003c0138a23188212cc804402f80123e74018850f09ce05441229002803b0024275801a8017006c0018009000a0004011814b0016170c8068011008a00c42b8851d1451006e0088003006200140228001004628cc5db801b0296144c005401b804600247f08b1906ba3e741b086af068e0d242e18011167200c40228bb71466403400d85830b02003c04b80271356374c0c380ba801f003401a81531ba6064444a8b251e36400c171805909ce393c0a7900a8007004400e800f000a011400480230ff20dac0a78e850296000c1b0835d19f61abc1a48fe51ba6006c052809b0fce436c2138478803b00440188023000a01142e18fe50a0a28a428e8a32801f00c40918baf001e143c3d1400f804600240028123005e03d463886af03060d443fc836b029e3a1400e81910336003c297801b21c9007600e8d2b1e8500be1b58fa4800f00c4003402180020082011c0090022166c0008d930d8214ac00183bb000a1a7402280310622017c1ff887f22da3adc216841f22cd008600183ba803700c42bd856f1465003e2e1800c801304ac001c011000200c41a2800f0036329401192391632000c33c8a3d008a046c0a680c101d6042c6269015225e25ac06983e48007000c0088b19001e1b4c0a0803280070044011801b001e1b6401086cd0006046464a834524722c640288023194a003c5ff8001006220c43ff81f5001202dc24480c305f2021c05940218046120c240802080470044011800f163200bc019814d0da500ce00d800f00020b14019891306d6409421590308067003c00082c50065008e008800f192a00441a292391632014400786d90002130c28a9261014e085403980c50ded006e008834500361b0420f401b8db20182007c011068a1b640008031000a48e4058802f0046011493a803f10fe1124007805f08ca006c05b403f85820042017c13d1631008e0588b19068a48e436c80010062046c03c80230b3633d40e685610892017401f88d3244e0eaa011c01100f22c6400080b100160d1491c8051058a00c401191fd262e030452e926500220004360858b083e3f9413d85030852022c8b5402380222c645ff834524720004058927508ca029c0fa802f00f2046c36c8cf506da031c077809d075601bc20f401b80222c6493a834517fe02a40bf802300f202c436c8031089210dc319801a80470d1491c8001008e008a00dc0110d82006c34080ef0085006e00886c1003501e6008804501620d1491c86d9006201e41f283ff01361a7c36083530c6a2524224848105be006c34040b182962c62049c0110da6004402280930aba014c058852f01ca037c008805316ca024c2ae85630ada145c06e86cb083e0c045bb40dd8022014c26180dd23750396008804506e2038e0028a0281bf2dac57740dd896612e45a940b1802201142ae85630bf217dc00880530162037435c837116ca2d3c2648b6e81bb2bbc57c8adf01320e4a058c0b115e9010e20f80430231020e932801080ff01fc04140a38ac601c405185bf014602e603880b881b715c42b240d9a4e224aa06bc92b099a471206ac6d9000a4aec50586ce81a718d401384948193009c051848e818f06c480a40c58f8614540dd865d133902fe8e5807b22f6461c214918c817b280c1b88a1c8107020c05540bb9e3606147ea40b9812600d2059ca5d099502c61b88b76815f01c404984f8801b153400640ab8aa20032052c5530019028e228800c813f151c006409d89be003204bc55b0019024e2ab800c81231554006400b8062002a047c1fb03f9011e0188046811b149c08e408b87522d92043ce3321c102162b784fc81030ea467e401181ae004203ecbd315f101ee06280be80e31364006406d8abe01b2007c00f0641016e36c805a80af0a8457b40358a960032015c5c9001900460438be5181a00445a1802b0d723382015c07b15f500460158be501022df400884cf09aa2f0c006830d00ae022a008c07100562f94008800d010e30342b8882b13de2a7c31c83a3014a2bec04587b709c9004601a89e117ca15ec0088a9701022df4015927f23da27bc54f925b087618e41d1815702a60e741cd82790d5a18843168b9f130202ba01ac08103a62df2015c01101022df401581db13c100ae01a807d15f600ac0068bc317ca1354149403580e22f94015800d09aa200460f808116fa078401a91ef11322e7a03ec02b00220d146528b192472082c093849280e302040428b7c805702045be808517ca021c6068571183e02045be89ef153e18f41d18c21001e024c045401197ca01ec038808d183e0044043808b181a003c2b8802a8023023460f807b15f601c45f286d9001a200426a807d181a023c00889e1006a22645e18bbb022613b2008c01104423082047cc1f001a20045f284d5011d01f603e808fa3de2e7a046c07b15f601c45f2808116fa0cfc04681e1001a18bc1488c0d011e18e4312843b0bba16ac0ae408f89aa249425f883702a61f4418f8340811b021c19d808b80e2) (q (ReplayFast.packedGroup 6 0x22e00380be80b7001c02d401195aa0042044cd930021021e0038a0a810b001c053407d9a2a004203ccc25002101d681c801080e7001c8e5406f960a0042036c00714b901ae40d801080d3001c1b64067800e0a12030c6cb0021017e295801080bb1b4c00840598d82004202bc5f90021014e0038b6480a3001c5ae404d800e2d42023c007169d011600389c48087001c1dd403f800e2dea01ec00716dd00d600383c08067001c55b4031800e2dda013c0071701008e2fb8010803b14a40084013804e0024008801d06e2008c000838b0752004c5ef803103aa01ac5774013803a0dc4000803315de075400989b48067004400e83a900020dc40118089071614a40198cfd23062b8c34a863f237d00ce28b8cd715c5008e00e8001000a009c011803506e200ca01ac0110a52024c0928c4909ba0acc1394033802626a2018c013136d009e0038011003a0014000837100620ea44ff851319fa05942958d930d82281420f8026806300741b8800100622be4000801d06e20ea40198cd715e900ce7bc80108063004400e8371000217e436982110a1e2bbc1d480ca804f10448d44023800a0f42010c37115e900760038021003a2d92010c0110e5e004401180210062442401386d28063024c1b3836b230640b40df8b868043001c0108b5c804f009c01187ad04c60974130913d1dce42ec152915c8043001c0138023004200045b2841f2352104455c833f006246fc32d869505ee01d2018c00717022d9426786430c7a00c48c1803322120dac83a8aed16e215ac2bd80910b5100ce00383bb011e2e42018ce090dd20ecc1b48367075e2b348dd902d22121f1c08281c101fe1eb49f2907905c23f2489e81f101ee14d2013c007004600840028a1f149a013431f9109237e0dac1b3902d230606fc32040238022001c00080230d822c146c981650a2e2d92011c023000e00445b2851316ba024c28b842d0822141c5b88d9320261a845c384f90292395a011c011000e2d942898b5d012600540118d1520262e1c80f800706d60da487b917505ea01a2011c0070a2e2dba010c007002200145b2801d2072287200ec011000e143c294852b16ba133c5b780210ae23bea00dc04900ce0b1a00cc6cd0021005604991ff1709004e0088015003a149400986090bf2006c00885250ac612f48098c250c1217e415981290d9615fc14685e080272b7c0038ab715f2008c00a801d0032004c00885631b261a8403f802680272c4c25f883b02b61c145538cd30026296a013c0110a4a364c3508c5f005e15ac013402f802214941c3851f0171009e0088525023a364c3508c2703be158c375924b107612bc382901319a619940a480cf05f608c4136820f14b5008e31e802315ed006600e8015003218f40174019804e00642434027804e00be0368af6804f004475d81b513dd008e00e806d0029007600a8aef003a2b7c2b885170046168c3ef87dd0fa2475c492802715f2107457a40238112004200ec01b00462bbc00a85710a2e308c00e40278c722bbc2b8807d015a1294051401d800e2bbc28b8571157a27ec25c81ef012a124411c8da115462bdc55c8639074624c42d8801d14b2082401e40238022498457780150036168c3ee91d7124a043c3228005140900760028486802b038c00880150422007456184b515f1007e56284b515fd007600e8af5000e2adc00f8af8802b004400e8529207202642618aef002a001c5b28ae317be007e1d48cd6803b00441c5801124c2004436085291b262bbc26180990036005628b8e091e6d00260048015000a00044fe40158062003e0038b5d06e22b42005c42904310026003837116b9001e0088007002a002435c80530a1e003c5db8e19000e002c5e0800f8016003c5f18011001e002c0e9800900a6143c17785710b2a1f7c3df8b0713bd003e00784b9003a002435c801f001212e435c827c803f0fcc5ef400f802a001c5db800f003d002e00885430015007e22a8bd68017001451a8005000e28b400f800503a6002c00887bd099e007c029850f00431f148eb80da803f0044002832d1485002e0058008803b00440048f7903a600144d68007145a044c22a8a34801f07840e98009000e3e245db400b960e26b2004c00115be0044000832d15de002c00e801f016a3de400380530a1e003c0048ac101ae2b1200fc543002100260088001065a2bbc007801d1ef2001c029850f003e002456b401f80220cb40008aef09660044000832d15de003c00e8f79000e014c28785710922164c06c8ad2803b00140008a02801f002c00080072155002e000800b003a003c57c401da4c20042007c01100163de40078001000e11a452d8a0305fa30c40f084b915dd003e008865f00a6143c0008adf002a2bbc25c800f19fa02542b483a300ad006e00289fe801700040038ad10022000400d83f5003e18c456f8af50822002c00886b700a6143c0008571112e0e443e48af70fc2007200fc01100a6143c000801515de2b7c57c84e115e900762c98df7095e032200dc0110002002c00880530a1e000456f8ceb15e900561968010801f2b7c57c81ef154d002e1968aee801333ac57f4007803e0042001ce5306d23ae2000c021000206cc00a8001802200040028009004600c40228003000e01342cd80d502960d844388f611e46030c17b846524c2) (ReplayFast.packedGroup 5 0x300020092001c007000a00240058001001a359c00680030a1e15c40088411001d0046001850f183212e4040400d8006143c01e803109c200fa002c0090016000c003800d000a143c0088053002600f402b857117b2011c01886310822057c44b87bf0f9a2c1c41e804526ee013c0394013800200ca008c0090016000c003850f00020dc45778af515be10442b8800f92ee2a0c44b40098012003600e80028017016400280230031001e02f8003800600160008005000d000e03780750002000c0068093002a003c00581d5039a02240ef86a10d3a13dc008802f00fe019c06780130052024c03f84f7005e009478e814903aa10ac24e80270816005c04f8ee100360b0c00f8e4108c60dc4026401b85a2090c22f808d088a079c11887a91b723a3a008c09305c201f400d86fc80170174037800d002a000c03a80010af2170c00980112362002c2bd805306e21f92005c09300e200ac05c86f3044e002c0344011801e00542158027004a008412b814904d202bc2bd8076801f024c032400d800601bc03a8001083e003400780110af207340128411005340841b4836b22ee43e417a80348023003c000807500de000c006841f0022009c1749020804f1044012402195de12e457f400f80de0004010400d883e050c0d9894f020a04ec0f183ab01de2344068800d004a003c2088021804200c2007c57b0975000e000800303660094289802900f2003a001c06f0002009c009843508520094289841f001e024c01481cd0112077c03e86a105c23c7403f8149019e394c001836b05ea3a22014c51715de0dc401e40278002009403a857901121a7435080ef01a211640008513001e006c27b402580a60dc456f401b890600e2008c02d0afe004200bc0ab008211b2008d12f0016005c1d5810b04fe4c5c131801b040a010c008401b8756042c009826300ae09ac2cd86530036009457891a3232643c42e0802706e22bfa012c6530852452c8cb86610242144c029837115c5006e3298423085e01ec8da401180e6018a005c02d244e039c077801100160d62008c0ef01ce0eac897800b01de039c1d5808301c2016c016801704e217fa005c0ef01ce0eac04180e100b603b4061802d0052009400b805900c2227c89784030126004427c80490076012c02a801b00da002c0358013149a021c32c84b9055618b401b89f0801701440058102810703bc073802d244e0eac00b808f0806024407380ef06b2015c03680a10186020c351869f19a202140454091811e039c07687ad06ad023e02c8023046501461268219085a15ca023c05107f2011a003c0070179)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39305 : (runProg 6 (evenMask 217) (s39305,get4 s39305 0) p39305).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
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
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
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
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [30, 33] [57] 0 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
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
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h36 h46 h50 h52 h54 h63 h64 h76 h80 h91 h94 h100 h103 h107 h114 h127 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s39305 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3826,Z7247,(R u1 Z5 1)⟩,⟨(R u65 Z854 65),Z5081,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1760 u100 100),Z5829,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2716 u100 100) u114 114),Z6661,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4178,(R Z7395 u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1046,(R Z5280 u107 107),Z1046,Z1046⟩,⟨Z1961,Z6036,Z1961,Z1961⟩,⟨(R Z2928 u128 128),Z6806,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4519 u107 107),Z7619,(R u65 Z418 65)⟩,⟨Z1198,Z5410,Z1198,Z1198⟩,⟨Z2193,Z6245,Z2193,Z2193⟩,⟨Z3326,Z6888,Z3326,Z3326⟩⟩,⟨⟨Z651,Z4666,(R Z7785 u52 52),Z651⟩,⟨(R u28 Z1409 28),Z5644,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u63 Z2418 63),Z6480,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3569,Z7017,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3866,Z7274,(R u65 Z27 65)⟩,⟨(R Z913 u114 114),Z5123,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R (R Z1817 u103 103) u107 107),(R (R Z5860 u50 50) u114 114),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2766,Z6698,Z2766,Z2766⟩⟩,⟨⟨Z295,Z4248,Z7531,Z295⟩,⟨Z1075,Z5310,Z1075,Z1075⟩,⟨(R u7 Z1987 7),Z6081,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2956 121),Z6825,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z476,Z4562,Z7655,Z476⟩,⟨Z1221,(R (R Z5545 u50 50) u114 114),Z1221,Z1221⟩,⟨(R u36 Z2256 36),Z6356,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3385,Z6913,Z3385,Z3385⟩⟩,⟨⟨Z705,Z4709,(R Z7813 u52 52),Z705⟩,⟨Z1499,Z5748,Z1499,Z1499⟩,⟨(R u80 Z2489 80),Z6520,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3653,Z7062,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4056,Z7324,(R u1 Z43 1)⟩,⟨(R Z969 u91 91),Z5169,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1885,Z5968,Z1885,Z1885⟩,⟨(R u63 Z2833 63),Z6727,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 Z320 71),Z4308,(R Z7564 u52 52),(R u71 Z320 71)⟩,⟨Z1115,Z5363,Z1115,Z1115⟩,⟨Z2072,Z6136,Z2072,Z2072⟩,⟨(R u121 Z3046 121),(R Z6854 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4596 u107 107),Z7697,(R u76 Z576 76)⟩,⟨(R u57 Z1242 57),(R (R Z5574 u50 50) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2323,Z6400,Z2323,Z2323⟩,⟨Z3449,Z6960,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z749 71),Z4976,Z7847,(R u71 Z749 71)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5776 u50 50) u114 114),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2632,Z6585,Z2632,Z2632⟩,⟨Z3710,Z7146,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4114,Z7363,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1003,Z5222,Z1003,Z1003⟩,⟨Z1925,Z6006,Z1925,Z1925⟩,⟨Z2888,Z6766,Z2888,Z2888⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4427,Z7600,(R u80 (R u71 Z362 71) 80)⟩,⟨(R u7 Z1146 7),(R Z5386 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2128 121),Z6200,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3204 126),Z6870,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z620,Z4630,(R Z7728 u52 52),Z620⟩,⟨(R (R Z1340 u92 92) u94 94),Z5615,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u126 Z2390 126),(R Z6442 u52 52),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3506,Z6983,Z3506,Z3506⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R (R Z5045 u50 50) u114 114),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R u65 Z1689 65),(R (R (R Z5803 u50 50) u107 107) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2656,(R Z6624 u52 52),Z2656,Z2656⟩,⟨Z3760,Z7218,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3831,Z7260,(R u1 Z15 1)⟩,⟨Z875,Z5086,Z875,Z875⟩,⟨Z1765,(R (R Z5839 u50 50) u114 114),Z1765,Z1765⟩,⟨Z2731,Z6673,Z2731,Z2731⟩⟩,⟨⟨Z268,Z4191,Z7495,Z268⟩,⟨Z1051,Z5287,Z1051,Z1051⟩,⟨Z1966,Z6050,Z1966,Z1966⟩,⟨(R u57 Z2936 57),Z6811,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4528,Z7623,(R u65 Z428 65)⟩,⟨Z1204,Z5511,Z1204,Z1204⟩,⟨Z2207,Z6264,Z2207,Z2207⟩,⟨Z3351,Z6893,Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R Z4679 u50 50) u114 114),Z7791,(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1464,(R (R Z5711 u50 50) u114 114),Z1464,Z1464⟩,⟨(R (R Z2451 u103 103) u127 127),Z6492,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3589,Z7022,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,Z7279,(R u65 Z31 65)⟩,⟨(R u27 Z926 27),(R Z5148 u107 107),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R u36 Z1823 36),Z5869,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2771,Z6708,Z2771,Z2771⟩⟩,⟨⟨(R u7 Z302 7),Z4271,(R Z7537 u52 52),(R u7 Z302 7)⟩,⟨Z1082,Z5336,Z1082,Z1082⟩,⟨(R u7 Z1995 7),Z6089,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2960 121),Z6832,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4568 u50 50) u114 114),Z7661,(R u76 Z481 76)⟩,⟨Z1225,(R Z5551 u107 107),Z1225,Z1225⟩,⟨(R u76 Z2284 76),Z6370,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3413,Z6920,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z722 7),Z4905,Z7823,(R u7 Z722 7)⟩,⟨(R u63 (R u27 Z1560 27) 63),(R (R (R Z5755 u50 50) u107 107) u114 114),(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨(R Z2501 u128 128),(R Z6528 u52 52),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3665,Z7102,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4083,(R Z7330 u52 52),(R u65 Z65 65)⟩,⟨Z973,(R (R Z5178 u50 50) u114 114),Z973,Z973⟩,⟨Z1895,Z5980,Z1895,Z1895⟩,⟨Z2848,Z6743,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z327 71),Z4379,Z7575,(R u71 Z327 71)⟩,⟨(R Z1124 u94 94),Z5371,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2080 u103 103),Z6148,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z3105,Z6858,Z3105,Z3105⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z4604 u107 107),(R Z7703 u52 52),(R u80 (R u76 Z583 76) 80)⟩,⟨(R u121 Z1271 121),Z5581,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2339,Z6416,Z2339,Z2339⟩,⟨Z3456,Z6967,Z3456,Z3456⟩⟩,⟨⟨(R u80 Z788 80),(R (R Z5015 u50 50) u114 114),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5783,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2638 u52 52) u59 59),(R Z6596 u52 52),(R (R Z2638 u52 52) u59 59),(R (R Z2638 u52 52) u59 59)⟩,⟨Z3719,Z7163,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z141,Z4127,Z7369,Z141⟩,⟨Z1012,Z5230,Z1012,Z1012⟩,⟨(R (R Z1945 u46 46) u54 54),Z6012,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2905,Z6774,Z2905,Z2905⟩⟩,⟨⟨(R u71 Z366 71),(R Z4436 u107 107),Z7604,(R u71 Z366 71)⟩,⟨(R u71 Z1161 71),(R (R Z5391 u50 50) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2157 u46 46),Z6208,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u63 Z3231 63),Z6875,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z625,Z4635,Z7770,Z625⟩,⟨(R u28 (R u27 Z1347 27) 28),(R (R Z5626 u50 50) u114 114),(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨Z2396,Z6452,Z2396,Z2396⟩,⟨Z3522,Z7001,Z3522,Z3522⟩⟩,⟨⟨(R u1 Z814 1),Z5060,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),(R Z5808 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2661,Z6634,Z2661,Z2661⟩,⟨Z3787,Z7224,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3837,Z7264,(R u65 Z19 65)⟩,⟨Z892,(R (R Z5109 u50 50) u114 114),Z892,Z892⟩,⟨(R u36 Z1773 36),Z5847,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6680,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z286,(R Z4220 u107 107),Z7506,Z286⟩,⟨Z1058,(R (R Z5298 u50 50) u114 114),Z1058,Z1058⟩,⟨Z1972,Z6060,Z1972,Z1972⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),Z6815,(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩⟩,⟨⟨Z440,Z4543,(R Z7628 u52 52),Z440⟩,⟨Z1209,Z5517,Z1209,Z1209⟩,⟨Z2243,Z6272,Z2243,Z2243⟩,⟨Z3357,Z6897,Z3357,Z3357⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4685 u50 50) u114 114),Z7798,(R u80 Z680 80)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5729,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2459,Z6506,Z2459,Z2459⟩,⟨Z3596,Z7026,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z35,Z3879,(R Z7285 u52 52),Z35⟩,⟨Z944,Z5155,Z944,Z944⟩,⟨(R u36 Z1831 36),Z5942,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u126 Z2812 126),Z6714,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z307 7),(R Z4279 u107 107),Z7548,(R u7 Z307 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5343 u107 107),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2033,Z6100,Z2033,Z2033⟩,⟨(R u121 Z2964 121),Z6836,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z486,Z4582,Z7672,Z486⟩,⟨Z1229,Z5561,Z1229,Z1229⟩,⟨Z2308,Z6377,Z2308,Z2308⟩,⟨Z3424,Z6927,Z3424,Z3424⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4919,Z7827,(R u80 (R u71 Z733 71) 80)⟩,⟨(R u63 Z1569 63),(R (R Z5762 u50 50) u114 114),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u121 Z2544 121),Z6572,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3674,Z7112,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4091,Z7337,(R u65 Z69 65)⟩,⟨(R u28 Z981 28),Z5183,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1905,Z5988,Z1905,Z1905⟩,⟨Z2864,Z6756,Z2864,Z2864⟩⟩,⟨⟨Z334,Z4392,Z7582,Z334⟩,⟨Z1129,(R (R Z5376 u50 50) u114 114),Z1129,Z1129⟩,⟨(R u57 Z2089 57),Z6160,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3121 u92 92),Z6862,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z4610 u107 107),Z7708,(R (R u76 Z596 76) u92 92)⟩,⟨Z1288,Z5603,Z1288,Z1288⟩,⟨Z2346,Z6424,Z2346,Z2346⟩,⟨Z3489,Z6974,Z3489,Z3489⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z5025 u107 107),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R u1 Z1663 1),(R Z5792 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2644,Z6604,Z2644,Z2644⟩,⟨Z3735,(R Z7170 u52 52),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4166 u50 50) u114 114),Z7383,(R Z190 u100 100)⟩,⟨Z1019,Z5245,Z1019,Z1019⟩,⟨Z1951,Z6020,Z1951,Z1951⟩,⟨Z2911,Z6795,Z2911,Z2911⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4447 u50 50) u114 114),Z7608,(R u71 Z370 71)⟩,⟨(R u71 Z1169 71),Z5399,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2163,Z6216,Z2163,Z2163⟩,⟨Z3317,(R Z6879 u52 52),Z3317,Z3317⟩⟩,⟨⟨Z632,Z4644,Z7775,Z632⟩,⟨(R u28 (R u27 Z1395 27) 28),Z5633,(R u28 (R u27 Z1395 27) 28),(R u28 (R u27 Z1395 27) 28)⟩,⟨(R u63 Z2407 63),Z6464,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3531,Z7005,Z3531,Z3531⟩⟩,⟨⟨(R u1 Z830 1),Z5066,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u65 Z1704 65),Z5819,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2665,Z6642,Z2665,Z2665⟩,⟨Z3805,Z7232,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,Z7268,(R u65 Z23 65)⟩,⟨Z904,(R Z5118 u107 107),Z904,Z904⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R Z5854 u50 50) u114 114),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨Z2755,Z6688,Z2755,Z2755⟩⟩,⟨⟨Z290,(R (R Z4231 u50 50) u114 114),Z7516,Z290⟩,⟨Z1070,Z5303,Z1070,Z1070⟩,⟨Z1976,Z6074,Z1976,Z1976⟩,⟨(R u121 Z2952 121),Z6821,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4555 u107 107),Z7637,(R Z464 u12 12)⟩,⟨Z1215,Z5534,Z1215,Z1215⟩,⟨Z2248,(R Z6288 u52 52),Z2248,Z2248⟩,⟨Z3378,Z6905,Z3378,Z3378⟩⟩,⟨⟨(R u80 Z689 80),Z4693,Z7808,(R u80 Z689 80)⟩,⟨(R Z1495 u94 94),(R (R Z5738 u50 50) u114 114),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6512,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3627,Z7035,Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3883,Z7314,(R u1 Z39 1)⟩,⟨(R Z964 u91 91),(R Z5163 u107 107),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R (R u36 Z1844 36) u52 52),Z5958,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨Z2825,Z6723,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4291 u50 50) u114 114),Z7556,(R u7 Z316 7)⟩,⟨Z1108,Z5347,Z1108,Z1108⟩,⟨(R u36 Z2047 36),Z6120,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6849,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4591 u107 107),(R Z7676 u52 52),(R Z515 u12 12)⟩,⟨Z1233,(R (R Z5566 u50 50) u114 114),Z1233,Z1233⟩,⟨(R (R Z2318 u46 46) u61 61),Z6386,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3443,Z6952,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z742 71),Z4948,(R Z7838 u52 52),(R u71 Z742 71)⟩,⟨(R Z1600 u91 91),Z5770,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u121 Z2551 121),Z6578,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3690,Z7137,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4099 u50 50) u114 114),Z7347,(R u7 (R u1 Z89 1) 7)⟩,⟨Z997,Z5195,Z997,Z997⟩,⟨(R Z1921 u103 103),Z5998,(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨(R (R Z2875 u103 103) u127 127),Z6760,(R (R Z2875 u103 103) u127 127),(R (R Z2875 u103 103) u127 127)⟩⟩,⟨⟨(R u7 Z340 7),Z4407,(R Z7586 u52 52),(R u7 Z340 7)⟩,⟨(R u7 Z1139 7),Z5380,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2115 121),Z6180,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6866,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z606,Z4623,Z7718,Z606⟩,⟨Z1322,Z5609,Z1322,Z1322⟩,⟨(R u126 Z2382 126),Z6430,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3500,Z6978,Z3500,Z3500⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z5036 u50 50) u114 114),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u1 Z1675 1),(R Z5798 u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2648,Z6614,Z2648,Z2648⟩,⟨Z3741,Z7185,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4172,Z7388,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,(R (R Z5271 u50 50) u114 114),Z1023,Z1023⟩,⟨Z1956,Z6028,Z1956,Z1956⟩,⟨Z2920,Z6801,Z2920,Z2920⟩⟩,⟨⟨(R u1 Z398 1),Z4459,Z7614,(R u1 Z398 1)⟩,⟨(R u71 Z1175 71),(R (R Z5405 u50 50) u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2185,(R Z6228 u52 52),Z2185,Z2185⟩,⟨Z3321,(R Z6883 u52 52),Z3321,Z3321⟩⟩,⟨⟨Z646,Z4654,(R Z7780 u52 52),Z646⟩,⟨(R u28 (R u27 Z1401 27) 28),(R (R Z5639 u50 50) u114 114),(R u28 (R u27 Z1401 27) 28),(R u28 (R u27 Z1401 27) 28)⟩,⟨Z2412,Z6472,Z2412,Z2412⟩,⟨Z3547,Z7010,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z847 65),Z5071,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1723 36),(R (R Z5824 u50 50) u114 114),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2710,Z6650,Z2710,Z2710⟩,⟨Z3818,Z7243,Z3818,Z3818⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3827,Z7257,(R u1 Z6 1)⟩,⟨(R u65 Z856 65),(R (R Z5082 u50 50) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5832,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R Z2717 u100 100),Z6664,(R Z2717 u100 100),(R Z2717 u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4182,Z7396,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1047,(R Z5281 u107 107),Z1047,Z1047⟩,⟨Z1962,Z6040,Z1962,Z1962⟩,⟨(R Z2929 u128 128),Z6807,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4520 u107 107),Z7620,(R u65 Z422 65)⟩,⟨Z1200,Z5412,Z1200,Z1200⟩,⟨Z2194,Z6248,Z2194,Z2194⟩,⟨Z3331,Z6889,Z3331,Z3331⟩⟩,⟨⟨Z652,Z4668,Z7787,Z652⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5645,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R u63 Z2420 63),Z6484,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3583,Z7018,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3868,Z7275,(R u65 Z28 65)⟩,⟨(R Z914 u114 114),(R Z5139 u107 107),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u36 Z1819 36),Z5863,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2767,Z6700,Z2767,Z2767⟩⟩,⟨⟨Z296,Z4259,Z7533,Z296⟩,⟨Z1076,Z5327,Z1076,Z1076⟩,⟨(R u7 Z1990 7),Z6082,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2957 121),(R Z6827 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z478 76),Z4564,Z7656,(R u76 Z478 76)⟩,⟨Z1222,Z5547,Z1222,Z1222⟩,⟨(R u36 Z2259 36),Z6358,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3388,Z6914,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z716 7),Z4710,Z7814,(R u7 Z716 7)⟩,⟨Z1553,Z5750,Z1553,Z1553⟩,⟨Z2491,Z6521,Z2491,Z2491⟩,⟨Z3654,Z7089,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4071,Z7325,(R u1 Z44 1)⟩,⟨Z970,(R (R Z5172 u50 50) u114 114),Z970,Z970⟩,⟨Z1888,Z5974,Z1888,Z1888⟩,⟨(R u63 Z2834 63),Z6730,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u71 Z321 71),Z4369,(R Z7566 u52 52),(R u71 Z321 71)⟩,⟨Z1118,(R (R Z5367 u50 50) u114 114),Z1118,Z1118⟩,⟨(R (R Z2077 u100 100) u103 103),Z6138,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z6855,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R (R (R Z4598 u50 50) u107 107) u114 114),Z7699,(R u80 (R u76 Z577 76) 80)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z5575 u50 50) u114 114),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2326,Z6404,Z2326,Z2326⟩,⟨Z3451,Z6962,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z751 71),Z4983,(R Z7851 u52 52),(R u71 Z751 71)⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5777 u50 50) u114 114),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R (R Z2634 u52 52) u59 59),Z6588,(R (R Z2634 u52 52) u59 59),(R (R Z2634 u52 52) u59 59)⟩,⟨Z3713,Z7152,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4116,Z7364,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1006,Z5224,Z1006,Z1006⟩,⟨Z1928,Z6008,Z1928,Z1928⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6768,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4431,Z7601,(R u71 Z363 71)⟩,⟨(R u7 Z1148 7),(R Z5387 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2131 u107 107),Z6202,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 Z3205 126),Z6871,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z621,Z4632,(R Z7730 u52 52),Z621⟩,⟨(R u28 (R u27 Z1343 27) 28),(R Z5618 u107 107),(R u28 (R u27 Z1343 27) 28),(R u28 (R u27 Z1343 27) 28)⟩,⟨(R u126 Z2391 126),(R Z6444 u52 52),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3517,Z6986,Z3517,Z3517⟩⟩,⟨⟨(R u80 Z804 80),Z5048,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u65 Z1692 65),(R (R (R Z5804 u50 50) u107 107) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,Z6626,Z2658,Z2658⟩,⟨Z3762,Z7220,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3832,Z7261,(R u1 Z16 1)⟩,⟨Z885,Z5102,Z885,Z885⟩,⟨(R u36 Z1767 36),(R (R Z5840 u50 50) u114 114),(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨Z2735,Z6674,Z2735,Z2735⟩⟩,⟨⟨Z269,Z4200,Z7497,Z269⟩,⟨Z1053,Z5288,Z1053,Z1053⟩,⟨Z1968,Z6052,Z1968,Z1968⟩,⟨(R u57 Z2945 57),Z6812,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4530 u50 50) u114 114),Z7624,(R u65 Z430 65)⟩,⟨Z1205,(R Z5512 u107 107),Z1205,Z1205⟩,⟨(R Z2210 u59 59),Z6268,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨Z3352,Z6894,Z3352,Z3352⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4682 u50 50) u114 114),(R Z7792 u52 52),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5717 u107 107),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R Z2452 u103 103) u107 107) u127 127),Z6500,(R (R (R Z2452 u103 103) u107 107) u127 127),(R (R (R Z2452 u103 103) u107 107) u127 127)⟩,⟨Z3591,Z7023,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3876,(R Z7281 u52 52),(R u65 Z32 65)⟩,⟨(R u27 Z932 27),Z5150,(R u27 Z932 27),(R u27 Z932 27)⟩,⟨(R u36 Z1825 36),Z5910,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u126 Z2800 126),(R Z6710 u52 52),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4272,Z7540,(R u7 Z304 7)⟩,⟨Z1088,Z5338,Z1088,Z1088⟩,⟨(R u7 Z1996 7),Z6092,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2961 121),Z6833,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z482 76),Z4570,Z7662,(R u76 Z482 76)⟩,⟨Z1226,(R (R (R Z5553 u50 50) u107 107) u114 114),Z1226,Z1226⟩,⟨(R u76 Z2287 76),Z6372,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3415,Z6923,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z723 7),Z4914,Z7824,(R u7 Z723 7)⟩,⟨(R u63 Z1563 63),(R Z5757 u107 107),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2507,Z6530,Z2507,Z2507⟩,⟨Z3666,Z7104,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4084,Z7334,(R u65 Z66 65)⟩,⟨(R u28 Z975 28),(R (R Z5179 u50 50) u114 114),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1897,Z5982,Z1897,Z1897⟩,⟨Z2852,Z6751,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z328 71),(R Z4387 u107 107),(R Z7576 u52 52),(R u71 Z328 71)⟩,⟨(R Z1126 u94 94),(R Z5373 u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2081 u100 100) u103 103),Z6150,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R Z3118 u128 128),Z6859,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z4606 u107 107),Z7705,(R u80 (R u76 Z585 76) 80)⟩,⟨(R u121 Z1279 121),Z5582,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2342,Z6418,Z2342,Z2342⟩,⟨Z3458,Z6968,Z3458,Z3458⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),Z5017,(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨(R u80 Z1640 80),Z5784,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2640,Z6598,Z2640,Z2640⟩,⟨Z3721,Z7166,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4135,Z7371,(R u36 Z160 36)⟩,⟨Z1015,Z5231,Z1015,Z1015⟩,⟨(R (R Z1948 u46 46) u54 54),Z6014,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2907,(R Z6777 u52 52),Z2907,Z2907⟩⟩,⟨⟨(R u71 Z367 71),Z4439,Z7605,(R u71 Z367 71)⟩,⟨(R u71 Z1163 71),Z5393,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2159 u46 46),Z6210,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R Z6876 u52 52),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z626,Z4636,Z7771,Z626⟩,⟨(R u28 (R u27 Z1349 27) 28),Z5628,(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨Z2401,Z6457,Z2401,Z2401⟩,⟨Z3524,Z7002,Z3524,Z3524⟩⟩,⟨⟨(R u1 Z817 1),Z5063,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1700 65),(R Z5811 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2662,Z6636,Z2662,Z2662⟩,⟨Z3789,(R Z7225 u52 52),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3839,Z7265,(R u65 Z20 65)⟩,⟨Z895,Z5110,Z895,Z895⟩,⟨Z1777,Z5848,Z1777,Z1777⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6682 u52 52),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z287,Z4223,Z7508,Z287⟩,⟨Z1060,(R (R Z5299 u50 50) u114 114),Z1060,Z1060⟩,⟨Z1973,Z6066,Z1973,Z1973⟩,⟨(R u121 Z2949 121),(R Z6816 u52 52),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z459,Z4544,Z7629,Z459⟩,⟨Z1210,Z5518,Z1210,Z1210⟩,⟨(R u36 Z2244 36),Z6276,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3372,Z6898,Z3372,Z3372⟩⟩,⟨⟨(R u80 Z682 80),(R (R Z4686 u50 50) u114 114),Z7799,(R u80 Z682 80)⟩,⟨Z1484,Z5730,Z1484,Z1484⟩,⟨(R (R Z2475 u46 46) u64 64),Z6508,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3613,Z7027,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,Z7287,(R u1 Z36 1)⟩,⟨Z947,(R Z5158 u107 107),Z947,Z947⟩,⟨(R u36 Z1833 36),Z5950,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u126 Z2813 126),Z6717,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z308 7),Z4283,Z7552,(R u7 Z308 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5344,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u36 Z2041 36),Z6104,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2965,(R Z6837 u52 52),Z2965,Z2965⟩⟩,⟨⟨Z491,Z4583,Z7673,Z491⟩,⟨Z1230,Z5562,Z1230,Z1230⟩,⟨Z2310,Z6380,Z2310,Z2310⟩,⟨Z3425,Z6929,Z3425,Z3425⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4944,(R Z7828 u52 52),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u63 (R u27 Z1572 27) 63),Z5764,(R u63 (R u27 Z1572 27) 63),(R u63 (R u27 Z1572 27) 63)⟩,⟨(R u121 Z2547 121),Z6574,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3675,Z7115,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4094,Z7338,(R u65 Z70 65)⟩,⟨Z982,Z5184,Z982,Z982⟩,⟨Z1914,Z5993,Z1914,Z1914⟩,⟨(R (R Z2872 u103 103) u127 127),Z6757,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4398 u50 50) u114 114),Z7583,(R u7 Z335 7)⟩,⟨(R u7 Z1132 7),Z5377,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2091 57),Z6166,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3123 u92 92) u128 128),Z6863,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨Z599,(R Z4611 u107 107),Z7712,Z599⟩,⟨(R u28 Z1291 28),Z5605,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2347,Z6425,Z2347,Z2347⟩,⟨Z3491,Z6975,Z3491,Z3491⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R Z5027 u107 107),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R u1 Z1666 1),(R Z5793 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2645,Z6608,Z2645,Z2645⟩,⟨Z3737,Z7171,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4167 u50 50) u114 114),Z7384,Z194⟩,⟨(R Z1020 u92 92),(R (R Z5262 u50 50) u114 114),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1952,(R Z6022 u52 52),Z1952,Z1952⟩,⟨Z2914,Z6798,Z2914,Z2914⟩⟩,⟨⟨Z387,Z4450,(R Z7610 u52 52),Z387⟩,⟨(R u71 Z1171 71),Z5401,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2173,Z6218,Z2173,Z2173⟩,⟨Z3318,Z6880,Z3318,Z3318⟩⟩,⟨⟨Z635,(R (R Z4650 u50 50) u114 114),Z7776,Z635⟩,⟨(R u28 (R u27 Z1396 27) 28),Z5634,(R u28 (R u27 Z1396 27) 28),(R u28 (R u27 Z1396 27) 28)⟩,⟨Z2408,Z6466,Z2408,Z2408⟩,⟨Z3534,Z7006,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5067 u50 50) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1706,Z5820,Z1706,Z1706⟩,⟨Z2697,Z6644,Z2697,Z2697⟩,⟨Z3806,Z7234,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3860,(R Z7270 u52 52),(R u65 Z24 65)⟩,⟨Z907,Z5120,Z907,Z907⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5855 u50 50) u114 114),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2757,Z6690,Z2757,Z2757⟩⟩,⟨⟨Z292,(R (R Z4232 u50 50) u114 114),Z7518,Z292⟩,⟨Z1072,Z5304,Z1072,Z1072⟩,⟨(R u7 Z1981 7),Z6076,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2953 121),Z6822,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4556 u107 107),Z7639,(R u76 Z469 76)⟩,⟨Z1217,(R (R Z5536 u50 50) u114 114),Z1217,Z1217⟩,⟨(R u36 Z2250 36),Z6292,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3380,Z6908,Z3380,Z3380⟩⟩,⟨⟨(R u80 Z693 80),Z4694,Z7809,(R u80 Z693 80)⟩,⟨(R Z1496 u94 94),(R (R Z5739 u50 50) u114 114),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2482,Z6514,Z2482,Z2482⟩,⟨Z3642,Z7041,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3884,Z7320,(R u1 Z40 1)⟩,⟨Z966,(R (R Z5166 u50 50) u114 114),Z966,Z966⟩,⟨Z1871,Z5960,Z1871,Z1871⟩,⟨Z2826,Z6724,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z317 7),Z4294,Z7557,(R u7 Z317 7)⟩,⟨Z1109,Z5348,Z1109,Z1109⟩,⟨Z2054,Z6124,Z2054,Z2054⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6850,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4592 u107 107),Z7677,(R (R Z545 u91 91) u107 107)⟩,⟨Z1234,Z5568,Z1234,Z1234⟩,⟨(R (R Z2319 u46 46) u61 61),Z6392,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3445,Z6953,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z745 71),Z4950,Z7843,(R u71 Z745 71)⟩,⟨(R (R Z1601 u91 91) u127 127),Z5772,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2613,Z6580,Z2613,Z2613⟩,⟨Z3696,Z7139,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4102,Z7348,(R u7 (R u1 Z99 1) 7)⟩,⟨Z999,(R (R Z5202 u50 50) u114 114),Z999,Z999⟩,⟨Z1922,Z6000,Z1922,Z1922⟩,⟨(R (R Z2876 u103 103) u127 127),Z6761,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨(R u7 Z341 7),Z4408,Z7597,(R u7 Z341 7)⟩,⟨(R u7 Z1141 7),(R Z5382 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),Z6184,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z6867 u52 52),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z609,Z4624,Z7722,Z609⟩,⟨(R (R Z1336 u92 92) u94 94),Z5610,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u126 Z2384 126),Z6432,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3501,Z6979,Z3501,Z3501⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z5042 u50 50) u114 114),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u1 Z1677 1),(R Z5799 u107 107),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2649,Z6618,Z2649,Z2649⟩,⟨Z3756,Z7209,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4174,Z7389,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1028,Z5275,Z1028,Z1028⟩,⟨Z1957,Z6030,Z1957,Z1957⟩,⟨Z2923,Z6802,Z2923,Z2923⟩⟩,⟨⟨(R u1 Z404 1),Z4462,Z7615,(R u1 Z404 1)⟩,⟨Z1182,(R (R Z5406 u50 50) u114 114),Z1182,Z1182⟩,⟨Z2186,Z6232,Z2186,Z2186⟩,⟨Z3322,Z6884,Z3322,Z3322⟩⟩,⟨⟨Z647,Z4656,Z7781,Z647⟩,⟨(R u28 (R u27 Z1403 27) 28),(R (R Z5640 u50 50) u114 114),(R u28 (R u27 Z1403 27) 28),(R u28 (R u27 Z1403 27) 28)⟩,⟨(R u63 Z2413 63),Z6474,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3548,Z7011,Z3548,Z3548⟩⟩,⟨⟨(R u65 Z849 65),Z5075,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1743,(R (R Z5825 u50 50) u114 114),Z1743,Z1743⟩,⟨(R (R Z2713 u100 100) u114 114),Z6652,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,⟨Z3821,Z7244,Z3821,Z3821⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3829,Z7258,(R u1 Z10 1)⟩,⟨Z859,Z5083,Z859,Z859⟩,⟨(R (R Z1762 u100 100) u114 114),Z5833,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R Z2718 u100 100) u114 114),(R Z6668 u52 52),(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩⟩,⟨⟨Z247,Z4183,Z7490,Z247⟩,⟨Z1049,(R Z5283 u107 107),Z1049,Z1049⟩,⟨Z1963,Z6046,Z1963,Z1963⟩,⟨(R Z2930 u128 128),Z6809,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4523,(R Z7621 u52 52),(R u65 Z424 65)⟩,⟨Z1202,Z5413,Z1202,Z1202⟩,⟨Z2196,Z6252,Z2196,Z2196⟩,⟨Z3335,Z6890,Z3335,Z3335⟩⟩,⟨⟨Z657,(R (R Z4674 u50 50) u114 114),(R Z7789 u52 52),Z657⟩,⟨Z1447,Z5648,Z1447,Z1447⟩,⟨(R (R (R Z2448 u103 103) u107 107) u127 127),(R Z6486 u52 52),(R (R (R Z2448 u103 103) u107 107) u127 127),(R (R (R Z2448 u103 103) u107 107) u127 127)⟩,⟨Z3585,Z7019,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3873,(R Z7276 u52 52),(R u65 Z29 65)⟩,⟨(R Z915 u114 114),(R (R Z5142 u50 50) u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u36 Z1820 36),Z5864,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2769,(R Z6704 u52 52),Z2769,Z2769⟩⟩,⟨⟨Z297,Z4262,Z7534,Z297⟩,⟨Z1077,Z5332,Z1077,Z1077⟩,⟨(R u7 Z1992 7),Z6084,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2958 121),Z6830,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4566 u50 50) u114 114),(R Z7658 u52 52),(R u76 Z479 76)⟩,⟨Z1223,Z5548,Z1223,Z1223⟩,⟨Z2280,Z6360,Z2280,Z2280⟩,⟨Z3390,Z6916,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z719 7),Z4711,(R Z7817 u52 52),(R u7 Z719 7)⟩,⟨(R u27 Z1554 27),(R Z5753 u107 107),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u80 Z2495 80),Z6524,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3661,Z7098,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4079,Z7326,(R u65 Z62 65)⟩,⟨Z971,Z5174,Z971,Z971⟩,⟨Z1893,Z5976,Z1893,Z1893⟩,⟨(R u63 Z2836 63),Z6741,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z324 71),Z4371,Z7569,(R u71 Z324 71)⟩,⟨Z1121,Z5368,Z1121,Z1121⟩,⟨(R (R Z2078 u100 100) u103 103),Z6142,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨Z3071,Z6856,Z3071,Z3071⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z4602 u107 107),Z7700,(R u80 (R u76 Z579 76) 80)⟩,⟨(R u121 Z1268 121),Z5577,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2330,Z6406,Z2330,Z2330⟩,⟨Z3454,Z6963,Z3454,Z3454⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R (R Z4985 u50 50) u114 114),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1606,Z5779,Z1606,Z1606⟩,⟨(R (R Z2635 u52 52) u59 59),Z6589,(R (R Z2635 u52 52) u59 59),(R (R Z2635 u52 52) u59 59)⟩,⟨Z3716,Z7158,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4123,Z7365,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1008,Z5227,Z1008,Z1008⟩,⟨Z1931,Z6009,Z1931,Z1931⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6772,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4434 u107 107),Z7602,(R u71 Z364 71)⟩,⟨(R u7 Z1149 7),(R Z5388 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2136,Z6204,Z2136,Z2136⟩,⟨(R u126 Z3207 126),Z6873,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z623,Z4633,(R Z7732 u52 52),Z623⟩,⟨(R u28 (R u27 Z1344 27) 28),(R (R (R Z5619 u50 50) u107 107) u114 114),(R u28 (R u27 Z1344 27) 28),(R u28 (R u27 Z1344 27) 28)⟩,⟨(R u126 Z2393 126),Z6446,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3519,Z6987,Z3519,Z3519⟩⟩,⟨⟨(R u80 Z808 80),Z5052,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u65 Z1694 65),(R (R (R Z5805 u50 50) u107 107) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2659,Z6628,Z2659,Z2659⟩,⟨Z3763,Z7221,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3833,Z7262,(R u1 Z17 1)⟩,⟨(R Z888 u50 50),(R Z5106 u107 107),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u36 Z1770 36),(R (R Z5841 u50 50) u114 114),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2738,Z6676,Z2738,Z2738⟩⟩,⟨⟨Z270,Z4211,(R Z7499 u52 52),Z270⟩,⟨Z1054,(R (R Z5292 u50 50) u114 114),Z1054,Z1054⟩,⟨Z1969,Z6053,Z1969,Z1969⟩,⟨(R u57 Z2946 57),Z6813,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4531 u50 50) u114 114),(R Z7625 u52 52),(R u65 Z431 65)⟩,⟨Z1206,Z5513,Z1206,Z1206⟩,⟨(R Z2212 u59 59),Z6269,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3353,Z6895,Z3353,Z3353⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z4683 u50 50) u114 114),Z7793,(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5720 u107 107),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),Z6502,(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,⟨Z3594,Z7024,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3877,Z7283,(R u65 Z33 65)⟩,⟨(R u27 Z935 27),(R (R Z5151 u50 50) u114 114),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u36 Z1827 36),Z5918,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u126 Z2806 126),(R Z6712 u52 52),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4275,Z7546,(R u7 Z305 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5341,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),(R Z6094 u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),Z6834,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z483,Z4575,Z7667,Z483⟩,⟨Z1227,Z5559,Z1227,Z1227⟩,⟨(R (R Z2289 u100 100) u107 107),Z6374,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3418,Z6925,Z3418,Z3418⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4915 u50 50) u114 114),(R Z7825 u52 52),(R u7 Z725 7)⟩,⟨(R u27 Z1565 27),(R Z5759 u107 107),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u57 Z2518 57),Z6532,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3670,(R Z7105 u52 52),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4087 u107 107),Z7335,(R u65 Z67 65)⟩,⟨Z976,(R (R Z5180 u50 50) u114 114),Z976,Z976⟩,⟨Z1902,Z5984,Z1902,Z1902⟩,⟨Z2855,Z6753,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z330 71),Z4390,Z7580,(R u71 Z330 71)⟩,⟨(R Z1127 u94 94),Z5374,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2083,Z6154,Z2083,Z2083⟩,⟨(R (R Z3119 u92 92) u128 128),Z6860,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4607 u107 107),Z7706,(R u76 Z587 76)⟩,⟨(R u121 Z1280 121),Z5584,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2344,Z6420,Z2344,Z2344⟩,⟨Z3467,(R Z6969 u52 52),Z3467,Z3467⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z5022 u107 107),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5786,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2642,Z6600,Z2642,Z2642⟩,⟨Z3722,Z7167,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4139,Z7377,(R Z162 u12 12)⟩,⟨(R Z1017 u92 92),(R (R Z5241 u50 50) u114 114),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6016,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2908,Z6778,Z2908,Z2908⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4443,Z7606,(R u80 (R u71 Z368 71) 80)⟩,⟨(R u71 Z1165 71),Z5395,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2161 u46 46),Z6212,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z6877,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z628,Z4639,Z7772,Z628⟩,⟨(R u27 Z1352 27),Z5630,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2402,Z6460,Z2402,Z2402⟩,⟨Z3527,Z7003,Z3527,Z3527⟩⟩,⟨⟨(R u1 Z823 1),(R Z5064 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1701 65),(R Z5812 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2663,Z6638,Z2663,Z2663⟩,⟨Z3801,Z7227,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,Z7266,(R u65 Z21 65)⟩,⟨Z901,Z5111,Z901,Z901⟩,⟨Z1782,Z5850,Z1782,Z1782⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6684 u52 52),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z288,Z4224,Z7513,Z288⟩,⟨Z1064,(R (R Z5300 u50 50) u114 114),Z1064,Z1064⟩,⟨Z1974,Z6068,Z1974,Z1974⟩,⟨(R u121 Z2950 121),Z6817,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z461 u12 12),Z4548,(R Z7630 u52 52),(R Z461 u12 12)⟩,⟨Z1212,Z5519,Z1212,Z1212⟩,⟨Z2245,Z6280,Z2245,Z2245⟩,⟨Z3373,(R Z6899 u52 52),Z3373,Z3373⟩⟩,⟨⟨Z683,(R (R Z4687 u50 50) u114 114),(R Z7801 u52 52),Z683⟩,⟨Z1485,(R (R Z5732 u50 50) u114 114),Z1485,Z1485⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6509,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3619,(R Z7032 u52 52),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R Z7288 u52 52),(R u1 Z37 1)⟩,⟨Z950,(R (R (R Z5159 u50 50) u107 107) u114 114),Z950,Z950⟩,⟨(R u36 Z1836 36),Z5954,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u126 Z2818 126),Z6718,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4286,Z7553,(R u7 Z309 7)⟩,⟨Z1103,Z5345,Z1103,Z1103⟩,⟨(R u36 Z2042 36),Z6108,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6838,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z493,Z4584,Z7674,Z493⟩,⟨Z1231,Z5563,Z1231,Z1231⟩,⟨Z2313,Z6382,Z2313,Z2313⟩,⟨Z3427,Z6931,Z3427,Z3427⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z4946 u50 50) u114 114),Z7829,(R u80 (R u71 Z739 71) 80)⟩,⟨Z1581,Z5766,Z1581,Z1581⟩,⟨(R u121 Z2548 121),Z6576,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3677,Z7122,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4095,Z7340,(R u65 Z71 65)⟩,⟨(R u28 Z984 28),Z5187,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z1919 u103 103),Z5994,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R Z2873 u127 127),Z6758,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4399 u50 50) u114 114),Z7584,(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),Z5378,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2095 57),Z6168,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6864,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z602,(R Z4614 u107 107),Z7713,Z602⟩,⟨(R u28 Z1302 28),Z5606,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u126 Z2377 126),Z6426,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3495,Z6976,Z3495,Z3495⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R (R Z5030 u50 50) u114 114),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R u1 Z1672 1),(R Z5794 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2646,Z6610,Z2646,Z2646⟩,⟨Z3738,Z7179,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4168 u50 50) u114 114),(R Z7386 u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1021 u92 92),(R Z5268 u107 107),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1953,(R Z6024 u52 52),Z1953,Z1953⟩,⟨Z2916,Z6799,Z2916,Z2916⟩⟩,⟨⟨(R u1 Z389 1),Z4453,Z7612,(R u1 Z389 1)⟩,⟨(R u71 Z1172 71),(R (R Z5403 u50 50) u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2180,Z6220,Z2180,Z2180⟩,⟨Z3319,(R Z6881 u52 52),Z3319,Z3319⟩⟩,⟨⟨Z641,(R (R Z4651 u50 50) u114 114),Z7777,Z641⟩,⟨(R u28 (R u27 Z1398 27) 28),Z5636,(R u28 (R u27 Z1398 27) 28),(R u28 (R u27 Z1398 27) 28)⟩,⟨(R u63 Z2409 63),Z6468,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3545,(R Z7007 u52 52),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z843 65),Z5068,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,Z5821,Z1712,Z1712⟩,⟨Z2699,(R Z6646 u52 52),Z2699,Z2699⟩,⟨Z3808,Z7235,Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,Z7272,(R u65 Z25 65)⟩,⟨Z911,(R (R Z5121 u50 50) u114 114),Z911,Z911⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5857 u50 50) u114 114),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2761,Z6692,Z2761,Z2761⟩⟩,⟨⟨Z293,Z4236,Z7519,Z293⟩,⟨Z1073,Z5305,Z1073,Z1073⟩,⟨(R u7 Z1984 7),Z6077,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2954 121),Z6823,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 Z470 76),Z4559,Z7652,(R u76 Z470 76)⟩,⟨Z1219,Z5537,Z1219,Z1219⟩,⟨(R u36 Z2253 36),Z6350,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3382,Z6909,Z3382,Z3382⟩⟩,⟨⟨Z696,Z4698,(R Z7810 u52 52),Z696⟩,⟨(R Z1497 u94 94),(R (R Z5740 u50 50) u114 114),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2485,Z6516,Z2485,Z2485⟩,⟨Z3645,Z7044,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3885,Z7321,(R u1 Z41 1)⟩,⟨(R Z967 u91 91),Z5167,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1876,Z5962,Z1876,Z1876⟩,⟨(R u63 Z2827 63),Z6725,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z318 71),Z4306,Z7561,(R u71 Z318 71)⟩,⟨Z1112,Z5349,Z1112,Z1112⟩,⟨Z2070,Z6128,Z2070,Z2070⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6851,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z4594 u107 107),Z7678,(R u80 (R u76 Z573 76) 80)⟩,⟨Z1235,(R (R Z5572 u50 50) u114 114),Z1235,Z1235⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6394 u52 52),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3446,Z6954,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4973 u50 50) u114 114),(R Z7844 u52 52),(R u71 Z746 71)⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R Z5774 u50 50) u114 114),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2626,Z6581,Z2626,Z2626⟩,⟨Z3707,Z7140,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4107,Z7350,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1000,Z5204,Z1000,Z1000⟩,⟨(R Z1923 u103 103),Z6002,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R (R Z2877 u103 103) u127 127),(R Z6762 u52 52),(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩⟩,⟨⟨(R u7 Z344 7),Z4411,Z7598,(R u7 Z344 7)⟩,⟨(R u7 Z1143 7),(R Z5383 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2119 121),Z6188,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3197 126),Z6868,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z611,(R (R Z4626 u50 50) u114 114),Z7723,Z611⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5611 u50 50) u114 114),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u126 Z2386 126),Z6434,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3503,(R Z6980 u52 52),Z3503,Z3503⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R (R Z5043 u50 50) u114 114),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R u1 Z1678 1),(R Z5800 u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2651,Z6620,Z2651,Z2651⟩,⟨Z3758,Z7212,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4175,(R Z7390 u52 52),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1032,(R Z5278 u107 107),Z1032,Z1032⟩,⟨Z1959,Z6032,Z1959,Z1959⟩,⟨(R Z2925 u128 128),Z6803,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u1 Z405 1),Z4463,(R Z7616 u52 52),(R u1 Z405 1)⟩,⟨Z1195,Z5408,Z1195,Z1195⟩,⟨Z2187,Z6240,Z2187,Z2187⟩,⟨Z3324,Z6885,Z3324,Z3324⟩⟩,⟨⟨Z649,Z4659,Z7782,Z649⟩,⟨(R u28 Z1405 28),(R (R Z5641 u50 50) u114 114),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u63 Z2415 63),Z6476,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3550,Z7012,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z851 65),Z5078,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1756,(R (R Z5826 u50 50) u114 114),Z1756,Z1756⟩,⟨(R Z2714 u114 114),Z6654,(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z3823,Z7245,Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3830,Z7259,(R u1 Z11 1)⟩,⟨Z864,Z5084,Z864,Z864⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R Z5838 u50 50) u114 114),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2719,Z6672,Z2719,Z2719⟩⟩,⟨⟨Z267,Z4184,Z7494,Z267⟩,⟨Z1050,(R (R Z5286 u50 50) u114 114),Z1050,Z1050⟩,⟨Z1965,Z6048,Z1965,Z1965⟩,⟨(R u57 Z2935 57),Z6810,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4527,Z7622,(R u65 Z427 65)⟩,⟨Z1203,Z5415,Z1203,Z1203⟩,⟨Z2198,Z6260,Z2198,Z2198⟩,⟨Z3341,Z6892,Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z4675 u50 50) u114 114),Z7790,(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1461,Z5650,Z1461,Z1461⟩,⟨(R (R Z2449 u103 103) u107 107),(R Z6488 u52 52),(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,⟨Z3586,Z7021,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3874,Z7278,(R u65 Z30 65)⟩,⟨(R Z916 u114 114),Z5146,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u36 Z1822 36),Z5866,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2770,Z6705,Z2770,Z2770⟩⟩,⟨⟨Z298,Z4263,Z7535,Z298⟩,⟨Z1079,(R (R Z5334 u50 50) u114 114),Z1079,Z1079⟩,⟨(R u7 Z1993 7),Z6086,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2959 121),Z6831,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z480 76),(R (R Z4567 u50 50) u114 114),Z7659,(R u76 Z480 76)⟩,⟨Z1224,Z5549,Z1224,Z1224⟩,⟨(R u76 Z2281 76),Z6368,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3412,Z6919,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z720 7),Z4716,Z7822,(R u7 Z720 7)⟩,⟨(R u63 Z1557 63),(R Z5754 u107 107),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u80 Z2498 80),(R Z6526 u52 52),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3663,Z7101,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4080,Z7329,(R u65 Z64 65)⟩,⟨(R u28 Z972 28),Z5176,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1894,Z5978,Z1894,Z1894⟩,⟨(R u63 Z2839 63),Z6742,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z325 71),Z4378,Z7572,(R u71 Z325 71)⟩,⟨(R Z1123 u94 94),Z5370,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2079 u100 100) u103 103),Z6146,(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R (R (R Z3092 u52 52) u59 59) u64 64),Z6857,(R (R (R Z3092 u52 52) u59 59) u64 64),(R (R (R Z3092 u52 52) u59 59) u64 64)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4603 u107 107),Z7701,(R u76 Z581 76)⟩,⟨(R u121 Z1270 121),Z5578,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2336,Z6408,Z2336,Z2336⟩,⟨Z3455,Z6965,Z3455,Z3455⟩⟩,⟨⟨(R u80 Z787 80),Z5010,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u28 Z1611 28),Z5780,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R Z2637 u52 52) u59 59),Z6592,(R (R Z2637 u52 52) u59 59),(R (R Z2637 u52 52) u59 59)⟩,⟨Z3718,Z7159,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4124,Z7367,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1009,(R (R Z5229 u50 50) u114 114),Z1009,Z1009⟩,⟨Z1937,Z6010,Z1937,Z1937⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6773,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4435 u107 107),(R Z7603 u52 52),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u71 Z1158 71),Z5390,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2151,Z6206,Z2151,Z2151⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6874,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z624,Z4634,Z7769,Z624⟩,⟨(R u28 (R u27 Z1346 27) 28),(R Z5623 u107 107),(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨(R u126 Z2394 126),Z6448,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3521,Z6988,Z3521,Z3521⟩⟩,⟨⟨Z811,Z5057,Z811,Z811⟩,⟨(R u65 Z1695 65),(R Z5807 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2660,Z6632,Z2660,Z2660⟩,⟨Z3786,Z7223,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3835,(R Z7263 u52 52),(R u1 Z18 1)⟩,⟨Z891,Z5107,Z891,Z891⟩,⟨(R u36 Z1771 36),Z5845,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6678,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z272,Z4216,Z7503,Z272⟩,⟨Z1056,Z5296,Z1056,Z1056⟩,⟨Z1971,Z6056,Z1971,Z1971⟩,⟨(R u57 Z2947 57),Z6814,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z436,Z4539,Z7627,Z436⟩,⟨Z1207,(R (R Z5515 u50 50) u114 114),Z1207,Z1207⟩,⟨Z2242,Z6270,Z2242,Z2242⟩,⟨Z3355,Z6896,Z3355,Z3355⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z4684 u50 50) u114 114),(R Z7796 u52 52),(R u80 Z679 80)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5725,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2454,Z6504,Z2454,Z2454⟩,⟨Z3595,(R Z7025 u52 52),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3878,Z7284,(R u65 Z34 65)⟩,⟨Z940,Z5153,Z940,Z940⟩,⟨(R u36 Z1829 36),Z5930,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u126 Z2807 126),Z6713,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4278 u107 107),Z7547,(R u7 Z306 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5342,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2030,(R Z6096 u52 52),Z2030,Z2030⟩,⟨(R u121 Z2963 121),Z6835,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z485,Z4576,Z7668,Z485⟩,⟨Z1228,(R (R Z5560 u50 50) u114 114),Z1228,Z1228⟩,⟨Z2295,Z6376,Z2295,Z2295⟩,⟨Z3422,Z6926,Z3422,Z3422⟩⟩,⟨⟨(R Z728 u16 16),Z4917,Z7826,(R Z728 u16 16)⟩,⟨(R u63 (R u27 Z1566 27) 63),Z5761,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨(R u57 Z2521 57),Z6569,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3671,Z7107,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4088 u107 107),Z7336,(R u65 Z68 65)⟩,⟨(R u28 Z978 28),(R (R Z5181 u50 50) u114 114),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1903,Z5986,Z1903,Z1903⟩,⟨Z2858,Z6755,Z2858,Z2858⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),Z4391,Z7581,(R (R u71 Z333 71) u103 103)⟩,⟨(R Z1128 u94 94),Z5375,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2086 57),Z6158,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3120 u92 92) u128 128),(R Z6861 u52 52),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R Z4608 u107 107),Z7707,(R u80 (R u76 Z590 76) 80)⟩,⟨(R Z1282 u91 91),(R (R Z5602 u50 50) u114 114),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2345,Z6422,Z2345,Z2345⟩,⟨Z3488,Z6973,Z3488,Z3488⟩⟩,⟨⟨(R u80 Z794 80),(R (R (R Z5023 u50 50) u107 107) u114 114),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1659,(R (R (R Z5790 u50 50) u107 107) u114 114),Z1659,Z1659⟩,⟨Z2643,Z6602,Z2643,Z2643⟩,⟨Z3733,(R Z7168 u52 52),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4154 u107 107),Z7380,(R u76 Z184 76)⟩,⟨(R Z1018 u92 92),Z5243,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6018,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2910,Z6793,Z2910,Z2910⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4446 u50 50) u114 114),Z7607,(R u80 (R u71 Z369 71) 80)⟩,⟨(R u71 Z1167 71),(R (R Z5397 u50 50) u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2162 u46 46),Z6214,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z6878,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z629,Z4643,(R Z7774 u52 52),Z629⟩,⟨(R u27 Z1358 27),(R (R Z5632 u50 50) u114 114),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u63 Z2404 63),Z6462,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3528,Z7004,Z3528,Z3528⟩⟩,⟨⟨(R u1 Z828 1),Z5065,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1703 65),(R (R Z5817 u50 50) u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2664,Z6640,Z2664,Z2664⟩,⟨Z3803,Z7229,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,Z7267,(R u65 Z22 65)⟩,⟨Z902,Z5112,Z902,Z902⟩,⟨Z1791,(R (R Z5853 u50 50) u114 114),Z1791,Z1791⟩,⟨Z2748,Z6686,Z2748,Z2748⟩⟩,⟨⟨Z289,Z4228,Z7515,Z289⟩,⟨Z1067,(R (R Z5301 u50 50) u114 114),Z1067,Z1067⟩,⟨Z1975,Z6070,Z1975,Z1975⟩,⟨(R u121 Z2951 121),Z6818,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4554 u107 107),Z7634,(R Z462 u12 12)⟩,⟨Z1213,(R Z5533 u107 107),Z1213,Z1213⟩,⟨(R u36 Z2247 36),Z6284,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3375,Z6900,Z3375,Z3375⟩⟩,⟨⟨Z687,(R (R Z4688 u50 50) u114 114),Z7802,Z687⟩,⟨Z1487,Z5736,Z1487,Z1487⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6510,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3620,(R Z7034 u52 52),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,Z7289,(R u1 Z38 1)⟩,⟨Z956,(R Z5161 u107 107),Z956,Z956⟩,⟨(R (R u36 Z1839 36) u52 52),Z5956,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R Z2821 u114 114),Z6720,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4290 u50 50) u114 114),(R Z7555 u52 52),(R u7 Z315 7)⟩,⟨Z1105,(R (R Z5346 u50 50) u114 114),Z1105,Z1105⟩,⟨Z2044,Z6118,Z2044,Z2044⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6848,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u27 Z512 27),(R Z4590 u107 107),Z7675,(R u27 Z512 27)⟩,⟨Z1232,Z5564,Z1232,Z1232⟩,⟨(R (R Z2316 u46 46) u61 61),Z6384,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3441,Z6950,Z3441,Z3441⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4947,(R Z7832 u52 52),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1582,(R (R Z5768 u50 50) u114 114),Z1582,Z1582⟩,⟨(R u121 Z2550 121),Z6577,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3679,Z7127,Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4098 u50 50) u114 114),Z7342,Z88⟩,⟨(R u28 Z987 28),Z5188,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z1920 u103 103),Z5996,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2874 u103 103),Z6759,(R Z2874 u103 103),(R Z2874 u103 103)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4400 u50 50) u114 114),Z7585,(R u7 Z338 7)⟩,⟨(R u7 Z1137 7),Z5379,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2100 57),Z6172,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6865,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z605,(R Z4615 u107 107),Z7714,Z605⟩,⟨(R Z1313 u30 30),(R Z5608 u107 107),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u126 Z2380 126),Z6428,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3498,Z6977,Z3498,Z3498⟩⟩,⟨⟨(R u80 Z798 80),Z5034,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u1 Z1674 1),(R (R (R Z5796 u50 50) u107 107) u114 114),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2647,Z6612,Z2647,Z2647⟩,⟨Z3739,Z7182,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4170,Z7387,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1022 u92 92),Z5270,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1954,Z6026,Z1954,Z1954⟩,⟨Z2917,Z6800,Z2917,Z2917⟩⟩,⟨⟨(R u1 Z392 1),Z4455,Z7613,(R u1 Z392 1)⟩,⟨(R u71 Z1174 71),(R (R Z5404 u50 50) u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2183,Z6224,Z2183,Z2183⟩,⟨Z3320,Z6882,Z3320,Z3320⟩⟩,⟨⟨Z644,(R (R Z4652 u50 50) u114 114),Z7778,Z644⟩,⟨(R u28 (R u27 Z1399 27) 28),(R (R Z5638 u50 50) u114 114),(R u28 (R u27 Z1399 27) 28),(R u28 (R u27 Z1399 27) 28)⟩,⟨(R u63 Z2411 63),Z6470,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3546,Z7008,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z845 65),Z5069,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1717,(R (R Z5823 u50 50) u114 114),Z1717,Z1717⟩,⟨Z2701,(R Z6648 u52 52),Z2701,Z2701⟩,⟨Z3809,Z7242,Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3863,Z7273,(R u65 Z26 65)⟩,⟨(R Z912 u114 114),Z5122,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R Z5858 u50 50) u114 114),(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨Z2764,(R Z6694 u52 52),Z2764,Z2764⟩⟩,⟨⟨Z294,Z4240,(R Z7520 u52 52),Z294⟩,⟨Z1074,Z5307,Z1074,Z1074⟩,⟨(R u7 Z1986 7),Z6080,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2955 121),Z6824,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z472,Z4560,Z7654,Z472⟩,⟨Z1220,Z5538,Z1220,Z1220⟩,⟨Z2254,Z6352,Z2254,Z2254⟩,⟨Z3384,Z6911,Z3384,Z3384⟩⟩,⟨⟨(R Z703 u94 94),Z4704,Z7812,(R Z703 u94 94)⟩,⟨(R Z1498 u94 94),(R (R Z5741 u50 50) u114 114),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u80 Z2487 80),Z6518,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3647,Z7047,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3886,Z7323,(R u1 Z42 1)⟩,⟨(R Z968 u91 91),Z5168,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1879,Z5964,Z1879,Z1879⟩,⟨(R u63 Z2830 63),Z6726,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z319 71),Z4307,(R Z7562 u52 52),(R u71 Z319 71)⟩,⟨Z1114,Z5350,Z1114,Z1114⟩,⟨Z2071,Z6134,Z2071,Z2071⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6852,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4595 u107 107),(R Z7683 u52 52),(R u76 Z574 76)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z5573 u50 50) u114 114),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R Z2321 u61 61),(R Z6396 u52 52),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3447,Z6955,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z748 71),Z4975,Z7845,(R u71 Z748 71)⟩,⟨(R Z1603 u127 127),(R (R Z5775 u50 50) u114 114),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2629,Z6584,Z2629,Z2629⟩,⟨Z3708,Z7142,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4108,Z7362,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1002,Z5206,Z1002,Z1002⟩,⟨Z1924,Z6004,Z1924,Z1924⟩,⟨Z2878,Z6763,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z361 71),Z4416,Z7599,(R u71 Z361 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5384 u50 50) u107 107) u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2126 121),Z6192,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3198 126),Z6869,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z615,(R (R Z4627 u50 50) u114 114),Z7727,Z615⟩,⟨(R Z1339 u94 94),Z5613,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u126 Z2388 126),Z6440,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3505,Z6981,Z3505,Z3505⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R (R Z5044 u50 50) u114 114),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1680,(R (R (R Z5802 u50 50) u107 107) u114 114),Z1680,Z1680⟩,⟨Z2655,(R Z6622 u52 52),Z2655,Z2655⟩,⟨Z3759,(R Z7213 u52 52),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4176,(R Z7393 u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1044,(R (R (R Z5279 u50 50) u107 107) u114 114),Z1044,Z1044⟩,⟨Z1960,Z6034,Z1960,Z1960⟩,⟨(R Z2926 u128 128),(R Z6804 u52 52),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4516,Z7618,(R u65 Z415 65)⟩,⟨Z1197,Z5409,Z1197,Z1197⟩,⟨Z2188,Z6244,Z2188,Z2188⟩,⟨Z3325,Z6887,Z3325,Z3325⟩⟩,⟨⟨Z650,Z4663,Z7783,Z650⟩,⟨(R u28 Z1407 28),Z5643,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u63 Z2417 63),Z6478,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3566,Z7016,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z853 65),(R Z5079 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1759 u100 100) u114 114),Z5828,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R (R Z2715 u100 100) u114 114),Z6656,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨Z3825,(R Z7246 u52 52),Z3825,Z3825⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39305 ok39305)
