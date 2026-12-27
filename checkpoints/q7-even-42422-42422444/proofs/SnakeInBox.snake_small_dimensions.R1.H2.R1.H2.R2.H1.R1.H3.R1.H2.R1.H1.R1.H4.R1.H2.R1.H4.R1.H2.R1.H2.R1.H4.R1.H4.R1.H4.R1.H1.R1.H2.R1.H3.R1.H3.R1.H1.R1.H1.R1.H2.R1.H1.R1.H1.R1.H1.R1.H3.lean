import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s26068 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9150611967044938924060) (lf 90117) (lf 90117)) (node (lf 125906229502117) (lf 882787995705966614) (lf 125906229502117) (lf 125906229502117)) (lf 1062970472097415308) (lf 64877763379250)) (node (node (lf 95118293049477) (lf 9150539922645040398388) (lf 95118293049477) (lf 95118293049477)) (node (lf 1417261) (lf 1071961172301643838) (lf 1417261) (lf 1417261)) (lf 122609976631447) (lf 3211535)) (node (node (lf 117110136348821) (lf 1035944469373599828) (lf 117110136348821) (lf 117110136348821)) (lf 34638307581975) (lf 53332690018385) (lf 92368036757528)) (node (node (lf 990879889489035404) (lf 7969849198544423469064) (lf 990879889489035404) (lf 990879889489035404)) (lf 14161633475) (lf 66528037642343) (lf 837768490630152216))) (node (node (node (lf 1597587) (lf 8855256902879259574312) (lf 1597587) (lf 1597587)) (node (lf 100616656707747) (lf 8781442900588476366880) (lf 100616656707747) (lf 100616656707747)) (lf 16040714439) (lf 8121147447)) (node (node (lf 647215) (lf 9150666023434607001652) (lf 647215) (lf 647215)) (lf 1433647) (lf 66526963769431) (lf 3178789)) (node (node (lf 118209782145171) (lf 9150593984532266614870) (lf 118209782145171) (lf 118209782145171)) (lf 8120623129) (lf 1153045214430691488) (lf 1116991672695062580)) (node (node (lf 10671579287) (lf 7305577262904345001996) (lf 10671579287) (lf 10671579287)) (lf 125908377247941) (lf 16040878283) (lf 1035927976698888216))) (node (node (node (lf 11074183301) (lf 8486511172588747358248) (lf 11074183301) (lf 11074183301)) (node (lf 26940786663433) (lf 7010528451209908797478) (lf 26940786663433) (lf 26940786663433)) (lf 963886882651390098) (lf 1153058410315284696)) (node (node (lf 3288473609) (lf 8486466144289054965814) (lf 3288473609) (lf 3288473609)) (lf 12819226795) (lf 16711885013) (lf 3326257)) (node (node (lf 1677893641) (lf 8855473108646722584676) (lf 1677893641) (lf 1677893641)) (lf 12752216218) (lf 468429893160960036) (lf 1117018060974129252)) (node (node (lf 123156108132508) (lf 720652913172807692) (lf 123156108132508) (lf 123156108132508)) (lf 127008023044291) (lf 15906676941) (lf 1035945568885194776))) (node (node (node (lf 9740061028098481635332) (lf 8486511174787770613804) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 97318121824393) (lf 999895881279586352) (lf 97318121824393) (lf 97318121824393)) (lf 1761367) (lf 17249018097)) (node (node (lf 10403094675) (lf 9150548943038434689100) (lf 10403094675) (lf 10403094675)) (lf 132503030800529) (lf 53332690034775) (lf 3342673)) (node (node (lf 102265185853586) (lf 8191029983444245594120) (lf 102265185853586) (lf 102265185853586)) (lf 516145) (lf 131407143526599) (lf 954855485616750616)) (node (node (lf 55528894308389) (lf 7453367392674450538516) (lf 55528894308389) (lf 55528894308389)) (lf 13893214411) (lf 62129856913489) (lf 1117024657037197336)))) (node (node (node (node (lf 155659) (lf 8412490009113151242280) (lf 155659) (lf 155659)) (node (lf 8412490009117514285188) (lf 6493974574551758274586) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 6376005711) (lf 2023651)) (node (node (lf 774704907479523460) (lf 8486466143189543338036) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 24741830492172) (lf 1071975465952673872) (lf 24741830492172) (lf 24741830492172)) (lf 135804653068439) (lf 3326223)) (node (node (lf 954862087519248530) (lf 8855446078252865290324) (lf 954862087519248530) (lf 954862087519248530)) (lf 135802505322647) (lf 53332622901328) (lf 116557292929048)) (node (node (lf 4228128799) (lf 8781541966586139164680) (lf 4228128799) (lf 4228128799)) (lf 55531042086981) (lf 62129454227497) (lf 98962086723608))) (node (node (node (lf 872488965) (lf 9150503887250951602216) (lf 872488965) (lf 872488965)) (node (lf 127005875298467) (lf 8191210140623480274976) (lf 127005875298467) (lf 127005875298467)) (lf 12396644407632502292496) (lf 7986667575)) (node (node (lf 1433745) (lf 8412553067204515938358) (lf 1433745) (lf 1433745)) (lf 7449485359) (lf 53332287332377) (lf 3227943)) (node (node (lf 963870385950048390) (lf 1026943867054456922) (lf 963870385950048390) (lf 963870385950048390)) (lf 3557105689) (lf 1876195) (lf 1080963973643681803)) (node (node (lf 14966579351) (lf 8191020978444014092300) (lf 14966579351) (lf 14966579351)) (lf 56630687883331) (lf 130857723248842) (lf 1026932871938015256))) (node (node (node (lf 73735) (lf 9150611973642008690728) (lf 73735) (lf 73735)) (node (lf 57727112241161) (lf 855775194034716710) (lf 57727112241161) (lf 57727112241161)) (lf 396363501956268052) (lf 2105589)) (node (node (lf 5436219409) (lf 1116992771199811638) (lf 5436219409) (lf 5436219409)) (lf 16040583343) (lf 51683154083914) (lf 3162439)) (node (node (lf 5972893705) (lf 1103463281961631756) (lf 5972893705) (lf 5972893705)) (lf 516155) (lf 1099008066820260004) (lf 810733698323546136)) (node (node (lf 2617548835) (lf 8191210129628363997196) (lf 2617548835) (lf 2617548835)) (lf 14564253833) (lf 7584211047) (lf 125351037190168))) (node (node (node (lf 11342585993) (lf 9150666019036560490540) (lf 11342585993) (lf 11342585993)) (node (lf 92919873962120) (lf 882809987549134910) (lf 92919873962120) (lf 92919873962120)) (lf 52232641470535) (lf 3187075)) (node (node (lf 14161240211) (lf 8855464088253328293964) (lf 14161240211) (lf 14161240211)) (lf 1080961229026328720) (lf 6510338079) (lf 3318163)) (node (node (lf 15944730714125) (lf 7010483398720960593928) (lf 15944730714125) (lf 15944730714125)) (lf 4161142816) (lf 135805726941351) (lf 1026913080728420376)) (node (node (lf 95119098552483) (lf 7010483406417541988374) (lf 95119098552483) (lf 95119098552483)) (lf 1679437) (lf 62129789796432) (lf 8264952078723155656732)))) (node (node (node (node (lf 548883) (lf 7896017203845363302440) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 7969849208440028119066) (lf 1368103) (lf 1368103)) (lf 7449731147) (lf 2040053)) (node (node (lf 918828892453707908) (lf 1116991671688183860) (lf 918828892453707908) (lf 918828892453707908)) (lf 130304007577771) (lf 9076798002144061571222) (lf 3277079)) (node (node (lf 47830836387863) (lf 9150666041026793046100) (lf 47830836387863) (lf 47830836387863)) (lf 135252682399894) (lf 141302345490649) (lf 126452897726488)) (node (node (lf 6375596059) (lf 5682263784414951669772) (lf 6375596059) (lf 6375596059)) (lf 15369543875) (lf 13282160193960349040680) (lf 1080962874132037656))) (node (node (node (lf 4630814725) (lf 8486457129393218813992) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707362447494) (lf 1071944679627030560) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 5839167571) (lf 16577781975)) (node (node (lf 1695879) (lf 7896161326730020814902) (lf 1695879) (lf 1695879)) (lf 4228243495) (lf 123709622509781) (lf 3162411)) (node (node (lf 18143619768329) (lf 1117018059967332442) (lf 18143619768329) (lf 18143619768329)) (lf 991257) (lf 15504007363) (lf 1035944471588290644)) (node (node (lf 6509830175) (lf 7453160222693544607756) (lf 6509830175) (lf 6509830175)) (lf 12027736550504854511622) (lf 130857051963562) (lf 1008922871206674456))) (node (node (node (lf 1122439) (lf 8264952087519248678956) (lf 1122439) (lf 1122439)) (node (lf 7046766629) (lf 7969849220534656024624) (lf 7046766629) (lf 7046766629)) (lf 117112149942421) (lf 2007261)) (node (node (lf 10805715081) (lf 8855464076158700388406) (lf 10805715081) (lf 10805715081)) (lf 7583703085) (lf 15101305045) (lf 3293511)) (node (node (lf 85231410240267290920763402) (lf 630578719991365640) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 105015911309487) (lf 1892455) (lf 1035913683047514136)) (node (node (lf 11476967587) (lf 5903633724897170210836) (lf 11476967587) (lf 11476967587)) (lf 13289160840) (lf 16175194319) (lf 1035951066443415576))) (node (node (node (lf 352267) (lf 9150422829054728552500) (lf 352267) (lf 352267)) (node (lf 90067113590792198824411146) (lf 909831585313407038) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 119311441748119) (lf 3178761)) (node (node (lf 46731190542357) (lf 9150666036628746534988) (lf 46731190542357) (lf 46731190542357)) (lf 3557187605) (lf 123710025162911) (lf 3342697)) (node (node (lf 17594132365324) (lf 720650714149552136) (lf 17594132365324) (lf 17594132365324)) (lf 5033746499) (lf 1108016365720846502) (lf 810742494416699416)) (node (node (lf 125906229436579) (lf 720658410730946582) (lf 125906229436579) (lf 125906229436579)) (lf 44535388872717) (lf 1153054011731837104) (lf 9150404801462079504412)))) (node (node (node (node (lf 1597573) (lf 8855247895680004816936) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 792721500716531744) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 13893198023) (lf 2023543)) (node (node (lf 253963) (lf 9150593965840568942644) (lf 253963) (lf 253963)) (lf 1062946280693907620) (lf 1777753) (lf 3195163)) (node (node (lf 84023517546404981246148614) (lf 1117010363385856086) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 8120623157) (lf 1153045214564942040) (lf 136347495104523)) (node (node (lf 10805829787) (lf 6272559594774731063308) (lf 10805829787) (lf 10805829787)) (lf 13758931077) (lf 16040960203) (lf 954863182198259736))) (node (node (node (lf 13221568645) (lf 8486466136592473571368) (lf 13221568645) (lf 13221568645)) (node (lf 2751782949) (lf 8781650066171335786528) (lf 2751782949) (lf 2751782949)) (lf 14295916739) (lf 2039929)) (node (node (lf 927837191354318982) (lf 8486457137089800208438) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702695) (lf 136904298930391) (lf 3178801)) (node (node (lf 48929945346057) (lf 9150612004428334268512) (lf 48929945346057) (lf 48929945346057)) (lf 34638576050203) (lf 1876069) (lf 126450683035659)) (node (node (lf 6509830169) (lf 6493974566855176880140) (lf 6509830169) (lf 6509830169)) (lf 15503777987) (lf 1941677) (lf 1117009263874179096))) (node (node (node (lf 1122313) (lf 9150539918246993887276) (lf 1122313) (lf 1122313)) (node (lf 57727649128457) (lf 999895880608383024) (lf 57727649128457) (lf 57727649128457)) (lf 9003002018649834406036) (lf 7919747166)) (node (node (lf 1204243) (lf 9150503897146556252218) (lf 1204243) (lf 1204243)) (lf 132503030849705) (lf 14832803997) (lf 3178833)) (node (node (lf 102815008776339) (lf 7969660047360073564168) (lf 102815008776339) (lf 102815008776339)) (lf 105015844192414) (lf 65427989127239) (lf 810740295393411096)) (node (node (lf 1017906985415508131) (lf 6493974571253223391252) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 1663051) (lf 16040911055) (lf 1080989262411497496))) (node (node (node (lf 81000833945388945089052676) (lf 8265096207105371308084) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550774955) (lf 8191327250706466537534) (lf 12550774955) (lf 12550774955)) (lf 135804250415303) (lf 3326217)) (node (node (lf 117108525670547) (lf 8486466160781729382484) (lf 117108525670547) (lf 117108525670547)) (lf 1499191) (lf 123160269275294) (lf 3342703)) (node (node (lf 720662262378037388) (lf 8781397851398063046664) (lf 720662262378037388) (lf 720662262378037388)) (lf 15235326147) (lf 9076870067985174806694) (lf 1035922479140667416)) (node (node (lf 99517145063557) (lf 7969849206241004863510) (lf 99517145063557) (lf 99517145063557)) (lf 990904631520952460) (lf 140753663525040) (lf 1116978477548650524))))) (node (node (node (node (node (lf 155653) (lf 9150620974244193681436) (lf 155653) (lf 155653)) (node (lf 125906229436549) (lf 909809593470238742) (lf 125906229436549) (lf 125906229436549)) (lf 1695823) (lf 2023669)) (node (node (lf 112710479093893) (lf 963869282344288308) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055131685) (lf 8191327255104513048646) (lf 26941055131685) (lf 26941055131685)) (lf 118211661586583) (lf 3244303)) (node (node (lf 117110136283269) (lf 1117009263874228308) (lf 117110136283269) (lf 117110136283269)) (lf 65424633159703) (lf 53332690018337) (lf 92361661284363)) (node (node (lf 1302559) (lf 855758702970912776) (lf 1302559) (lf 1302559)) (lf 15235375299) (lf 62129454243881) (lf 918833285130780696))) (node (node (node (lf 1597603) (lf 9150404808059149271080) (lf 1597603) (lf 1597603)) (node (lf 127004935774371) (lf 7231979448788838760480) (lf 127004935774371) (lf 127004935774371)) (lf 16040845519) (lf 974951)) (node (node (lf 81605370723245044590002182) (lf 7822257256844736544822) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 3288719403) (lf 53332287348761) (lf 3195173)) (node (node (lf 118209782210711) (lf 9150611998930776129622) (lf 118209782210711) (lf 118209782210711)) (lf 434217) (lf 1859683) (lf 963870384875814966)) (node (node (lf 12819095707) (lf 7453151215494289850380) (lf 12819095707) (lf 12819095707)) (lf 125907840311429) (lf 16040878251) (lf 1080963973643681816))) (node (node (node (lf 13221666949) (lf 9150593959243499175976) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128487) (lf 7010555472807673069606) (lf 57727649128487) (lf 57727649128487)) (lf 48933972254741) (lf 140754200477940)) (node (node (lf 5435957257) (lf 8855401025763917086774) (lf 5435957257) (lf 5435957257)) (lf 16040452267) (lf 16711950553) (lf 3350935)) (node (node (lf 2214797321) (lf 9150621013826612281444) (lf 2214797321) (lf 2214797321)) (lf 104466155389082) (lf 55531914428452) (lf 1117019160485757030)) (node (node (lf 123156108132496) (lf 7231979437793722482700) (lf 123156108132496) (lf 123156108132496)) (lf 8486466157489704943750) (lf 15906676909) (lf 1080981565829988376))) (node (node (node (lf 9740061028098951421958) (lf 9150593961442522431532) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 97318121808009) (lf 8781650074967428808752) (lf 97318121808009) (lf 97318121808009)) (lf 52232775721031) (lf 17249018081)) (node (node (lf 14161191059) (lf 1117004865827717196) (lf 14161191059) (lf 14161191059)) (lf 797232803100295312) (lf 6510338139) (lf 3277145)) (node (node (lf 1286173) (lf 675614717875765256) (lf 1286173) (lf 1286173)) (lf 516129) (lf 131407143526567) (lf 963862685005709336)) (node (node (lf 55528894341157) (lf 882786896194338836) (lf 55528894341157) (lf 55528894341157)) (lf 13758980291) (lf 62129856913457) (lf 8264898035527627112476)))) (node (node (node (node (lf 286731) (lf 9150359772062875484200) (lf 286731) (lf 286731)) (node (lf 8412526037914533249156) (lf 7010483408616565243930) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 7449747535) (lf 2023635)) (node (node (lf 918820095555379332) (lf 8855401024664405458996) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 26391299260428) (lf 122052770775120) (lf 26391299260428) (lf 26391299260428)) (lf 135804116066455) (lf 3162391)) (node (node (lf 954862087049461892) (lf 9150593983432754987092) (lf 954862087049461892) (lf 954862087049461892)) (lf 135801968320663) (lf 53332622901280) (lf 117656804573208)) (node (node (lf 6375612447) (lf 909801896888844296) (lf 6375612447) (lf 6375612447)) (lf 11953940561512599404548) (lf 66527500738601) (lf 1008905279020367896))) (node (node (node (lf 2483101701) (lf 7896161319033439420456) (lf 2483101701) (lf 2483101701)) (node (lf 127005875364007) (lf 855771897110446112) (lf 127005875364007) (lf 127005875364007)) (lf 12396716465226540220432) (lf 16712130791)) (node (node (lf 1695889) (lf 8486340043499488362550) (lf 1695889) (lf 1695889)) (lf 3154468903) (lf 66526426865689) (lf 3260711)) (node (node (lf 963870386419851398) (lf 1035951066443415642) (lf 963870386419851398) (lf 963870386419851398)) (lf 8120606745) (lf 15369789635) (lf 1116992772206690358)) (node (node (lf 14966841503) (lf 666609717644263436) (lf 14966841503) (lf 14966841503)) (lf 12027664488512300269574) (lf 130857723248810) (lf 1035940071326973976))) (node (node (node (lf 188423) (lf 8855473075661373751336) (lf 188423) (lf 188423)) (node (lf 26940786647049) (lf 7969849215037097885734) (lf 26940786647049) (lf 26940786647049)) (lf 46734747664404) (lf 2105581)) (node (node (lf 9731940489) (lf 8855446061760190873654) (lf 9731940489) (lf 9731940489)) (lf 1450033) (lf 51683154083866) (lf 3211591)) (node (node (lf 1269787) (lf 5460866824533992112136) (lf 1269787) (lf 1269787)) (lf 516151) (lf 1099004218327990436) (lf 819740897712504856)) (node (node (lf 2885984291) (lf 855760901994168332) (lf 2885984291) (lf 2885984291)) (lf 14564237449) (lf 62129856897071) (lf 126450683035672))) (node (node (node (lf 756683911430455428) (lf 7896026217641687826484) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 96768366002312) (lf 8191246185913173721150) (lf 96768366002312) (lf 96768366002312)) (lf 52232641372183) (lf 3252619)) (node (node (lf 945840594210685075) (lf 9150611993433217990732) (lf 945840594210685075) (lf 945840594210685075)) (lf 1080961229026295952) (lf 6376087639) (lf 3178857)) (node (node (lf 18143888187405) (lf 7305631303900850290696) (lf 18143888187405) (lf 18143888187405)) (lf 1597507) (lf 131407143297191) (lf 1035920280117379096)) (node (node (lf 99517145063587) (lf 7305631311597431685142) (lf 99517145063587) (lf 99517145063587)) (lf 44535388921925) (lf 62129789796400) (lf 8412526031313100505116)))) (node (node (node (node (lf 548899) (lf 8264952085320225423400) (lf 548899) (lf 548899)) (node (lf 56628003282983) (lf 8191327230915257237530) (lf 56628003282983) (lf 56628003282983)) (lf 6375989319) (lf 2007269)) (node (node (lf 253969) (lf 8412724202890844700724) (lf 253969) (lf 253969)) (lf 95119232770189) (lf 9076770979996205891734) (lf 3293463)) (node (node (lf 47832447000599) (lf 1026938369496268886) (lf 47832447000599) (lf 47832447000599)) (lf 135252212498582) (lf 123710025179297) (lf 126450682494987)) (node (node (lf 4228112407) (lf 5903624713299868942348) (lf 4228112407) (lf 4228112407)) (lf 117111747289283) (lf 13282196222757368004648) (lf 1116991671687872536))) (node (node (node (lf 9463472261) (lf 9150539916047970631720) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 8191327234213792120864) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 6107603027) (lf 16577781943)) (node (node (lf 1433759) (lf 954863182601158710) (lf 1433759) (lf 1433759)) (lf 7449468967) (lf 14564384981) (lf 3195179)) (node (node (lf 2214797335) (lf 1117019159478976602) (lf 2214797335) (lf 2214797335)) (lf 8120508441) (lf 15504007331) (lf 1035944469373550603)) (node (node (lf 2214830105) (lf 675616915288408076) (lf 2214830105) (lf 2214830105)) (lf 98531217821735768159698950) (lf 1974509) (lf 1026937269984591896))) (node (node (node (lf 1237127) (lf 9150395803058917769260) (lf 1237127) (lf 1237127)) (node (lf 57727112224777) (lf 8191210149419573297200) (lf 57727112224777) (lf 57727112224777)) (lf 121510599237781) (lf 1941725)) (node (node (lf 11879456905) (lf 8855473083357955145782) (lf 11879456905) (lf 11879456905)) (lf 7583703081) (lf 15101305037) (lf 3342663)) (node (node (lf 85232590957989897410068490) (lf 7969624018563054534664) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 105015911309471) (lf 57731273482311) (lf 1080949679992307736)) (node (node (lf 15235063971) (lf 7010438369321756573716) (lf 15235063971) (lf 15235063971)) (lf 118760544960648) (lf 16175194287) (lf 1080987063388209176))) (node (node (node (lf 614411) (lf 8412634130898297126964) (lf 614411) (lf 614411)) (node (lf 10994466657705893576714) (lf 972881979022901310) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 122610110881991) (lf 3227913)) (node (node (lf 46732801155093) (lf 963886874530332756) (lf 46732801155093) (lf 46732801155093)) (lf 16376045732) (lf 123160269340878) (lf 3162479)) (node (node (lf 88521223397525) (lf 6494001586253917896712) (lf 88521223397525) (lf 88521223397525)) (lf 13356277955) (lf 1071983720075411622) (lf 954857684640038936)) (node (node (lf 99517413531813) (lf 7969741119849947774998) (lf 99517413531813) (lf 99517413531813)) (lf 42336164282380) (lf 132507124990128) (lf 8412670146501176623132)))) (node (node (node (node (lf 1204359) (lf 9150395800859894513704) (lf 1204359) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 7969786161343779700768) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 14966972619) (lf 991351)) (node (node (lf 385035) (lf 8855464075059188760628) (lf 385035) (lf 385035)) (lf 1062946280693907596) (lf 53332287348821) (lf 3244315)) (node (node (lf 84023517546408279848181766) (lf 8412724221582542372950) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 450601) (lf 1013431976714764448) (lf 1035913683047514123)) (node (node (lf 10805829783) (lf 6493920523659648335884) (lf 10805829783) (lf 10805829783)) (lf 15369674949) (lf 16040960171) (lf 963870381587218456))) (node (node (node (lf 10000375941) (lf 9150548923247225389096) (lf 10000375941) (lf 10000375941)) (node (lf 22542605918217) (lf 1071944679627227168) (lf 22542605918217) (lf 22542605918217)) (lf 14295916691) (lf 8121147497)) (node (node (lf 1187857) (lf 8855392018564662329398) (lf 1187857) (lf 1187857)) (lf 12819243183) (lf 16711885015) (lf 3211569)) (node (node (lf 5972893719) (lf 8855473106447699329120) (lf 5972893719) (lf 5972893719)) (lf 34088820293658) (lf 57731139018789) (lf 1035951066443415563)) (node (node (lf 123705863954589) (lf 7010483400919983849484) (lf 123705863954589) (lf 123705863954589)) (lf 14430101703) (lf 16175177957) (lf 117653784674328))) (node (node (node (lf 79790579942186610048679940) (lf 9150548925446248644652) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7046766601) (lf 8191327243009885143088) (lf 7046766601) (lf 7046766601)) (lf 9002984002601856041108) (lf 7919747134)) (node (node (lf 1543675923) (lf 8855401027962940342330) (lf 1543675923) (lf 1543675923)) (lf 97318390276241) (lf 14832738461) (lf 3211601)) (node (node (lf 837756402579759250) (lf 5903633718300100444168) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015844126878) (lf 57731273252903) (lf 819747494782369816)) (node (node (lf 1351717) (lf 7010483405318030360596) (lf 1351717) (lf 1351717)) (lf 12175202411205714526218) (lf 16040911023) (lf 1117018059967332376))) (node (node (node (lf 81000834017446539126980612) (lf 8412670159695316156468) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550791339) (lf 972881980096708670) (lf 12550791339) (lf 12550791339)) (lf 119311441649815) (lf 3178765)) (node (node (lf 117110136283283) (lf 8855401042256591503444) (lf 117110136283283) (lf 117110136283283)) (lf 4228309031) (lf 1008928926440472734) (lf 3252619)) (node (node (lf 990879889489084564) (lf 792708306576998408) (lf 990879889489084564) (lf 990879889489084564)) (lf 13624729795) (lf 62129454243941) (lf 1080958476085461016)) (node (node (lf 125906229469349) (lf 8191210135125922136086) (lf 125906229469349) (lf 125906229469349)) (lf 1062962225558880396) (lf 974947) (lf 8412724189696705167388))))) (node (node (node (node (node (lf 286725) (lf 9150666010240467468316) (lf 286725) (lf 286725)) (node (lf 6641602578041397330052) (lf 8191327228716233981974) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 5436465227) (lf 2007267)) (node (node (lf 112711552835717) (lf 8265105214304626065460) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055131661) (lf 972886378143219782) (lf 26941055131661) (lf 26941055131661)) (lf 135804653068487) (lf 3260687)) (node (node (lf 810733704834072708) (lf 8412724220483030745172) (lf 810733704834072708) (lf 810733704834072708)) (lf 105015642742935) (lf 53332689952801) (lf 98965106622488)) (node (node (lf 2214846491) (lf 7453367386077380771848) (lf 2214846491) (lf 2214846491)) (lf 8338874188302428700867) (lf 66527500754985) (lf 954862082686615576))) (node (node (node (lf 873787397950718084) (lf 8412553059507934543912) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 100617059377319) (lf 855771895499833376) (lf 100617059377319) (lf 100617059377319)) (lf 1071978770998051014) (lf 974935)) (node (node (lf 1187975) (lf 7896044233139708969014) (lf 1187975) (lf 1187975)) (lf 3288719399) (lf 66526426882073) (lf 3162407)) (node (node (lf 819742003734659206) (lf 9150621006130030886998) (lf 819742003734659206) (lf 819742003734659206)) (lf 434201) (lf 6913040483) (lf 1008906381149601846)) (node (node (lf 14966579355) (lf 666609716033650700) (lf 14966579355) (lf 14966579355)) (lf 8412670172895966150788) (lf 16040681643) (lf 1116992771199516696))) (node (node (node (lf 13221798021) (lf 8486529186987256873000) (lf 13221798021) (lf 13221798021)) (node (lf 2751782921) (lf 792724800862027814) (lf 2751782921) (lf 2751782921)) (lf 48384216547396) (lf 136905708437720)) (node (node (lf 3288604689) (lf 9150548930943806783542) (lf 3288604689) (lf 3288604689)) (lf 12819226791) (lf 1117015867454570708) (lf 3195205)) (node (node (lf 48930482233353) (lf 9150666049822886068324) (lf 48930482233353) (lf 48930482233353)) (lf 12550750362) (lf 57181383196708) (lf 1117019159478976523)) (node (node (lf 123156108116112) (lf 7453340366678639755276) (lf 123156108116112) (lf 123156108116112)) (lf 14564253893) (lf 15906480301) (lf 1117010363385823256))) (node (node (node (lf 9731907717) (lf 9150611975841031946284) (lf 9731907717) (lf 9731907717)) (node (lf 96768366002340) (lf 1071953475720249392) (lf 96768366002340) (lf 96768366002340)) (lf 52232775720983) (lf 17248952545)) (node (node (lf 10403111059) (lf 9150593979034708475980) (lf 10403111059) (lf 10403111059)) (lf 1080961229026328744) (lf 6510338135) (lf 3342681)) (node (node (lf 18143888236565) (lf 7969687068957837836296) (lf 18143888236565) (lf 18143888236565)) (lf 4228259873) (lf 127008828350631) (lf 92365016858648)) (node (node (lf 88255274378863047984037892) (lf 909808493958610964) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 13893198019) (lf 62129856716849) (lf 9150341751067296202780)))) (node (node (node (node (lf 548875) (lf 6715425583125804515368) (lf 548875) (lf 548875)) (node (lf 8412526040113556504708) (lf 7969714100451206758426) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5302214727) (lf 1859795)) (node (node (lf 918828891648401540) (lf 9150548929844295155764) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318390292645) (lf 999917871512141912) (lf 97318390292645) (lf 97318390292645)) (lf 9076798002144061571270) (lf 3211543)) (node (node (lf 954862087519248516) (lf 9150611997831264501844) (lf 954862087519248516) (lf 954862087519248516)) (lf 104465886920854) (lf 53332622835744) (lf 123154362794008)) (node (node (lf 2080595991) (lf 74773770665992) (lf 2080595991) (lf 2080595991)) (lf 13758931139) (lf 66528037642281) (lf 1026919677798285336))) (node (node (node (lf 4630585349) (lf 8265096200508301541416) (lf 4630585349) (lf 4630585349)) (node (lf 6715398561535624495238) (lf 882793494874718240) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 12396716473473078771728) (lf 16712130775)) (node (node (lf 1302663) (lf 9150422830154240180278) (lf 1302663) (lf 1302663)) (lf 4228243499) (lf 66526963769369) (lf 3309863)) (node (node (lf 7896026205551422750854) (lf 1080987063388209242) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 335897) (lf 15369789603) (lf 1035940071326973963)) (node (node (lf 8191210140627843104918) (lf 8781316788803793485836) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12027736546106338197510) (lf 130857723052202) (lf 1117004865827602456))) (node (node (node (lf 319495) (lf 9150620980841263448104) (lf 319495) (lf 319495)) (node (lf 57727649128485) (lf 8191210143922015158310) (lf 57727649128485) (lf 57727649128485)) (lf 48384216432660) (lf 2105565)) (node (node (lf 10805715085) (lf 9150593966940080570422) (lf 10805715085) (lf 10805715085)) (lf 3288703017) (lf 51683154018330) (lf 3227975)) (node (node (lf 50031738724379) (lf 7231754255613330292744) (lf 50031738724379) (lf 50031738724379)) (lf 516127) (lf 9003074083391570215076) (lf 963856087935844376)) (node (node (lf 2886000675) (lf 8191327223218675843084) (lf 2886000675) (lf 2886000675)) (lf 14497136836) (lf 13503521126143398363182) (lf 136347495645208))) (node (node (node (lf 106507) (lf 8264961099116549947444) (lf 106507) (lf 106507)) (node (lf 96768365985928) (lf 891817186803892286) (lf 96768365985928) (lf 96768365985928)) (lf 4353854988144777773078) (lf 3318163)) (node (node (lf 1220629) (lf 8855473095452583051340) (lf 1220629) (lf 1220629)) (lf 1080961228892078224) (lf 105784551419033653416149022) (lf 3228009)) (node (node (lf 17594132414484) (lf 7969714090555602108424) (lf 17594132414484) (lf 17594132414484)) (lf 4765294659) (lf 135805189808295) (lf 1080956277062172696)) (node (node (lf 125905424130211) (lf 7969714098252183502870) (lf 125905424130211) (lf 125905424130211)) (lf 44535388921869) (lf 62129789599792) (lf 9150395794262824747036)))) (node (node (node (node (lf 1204357) (lf 8412526037910170271784) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 972862188887408666) (lf 56628540203047) (lf 56628540203047)) (lf 7449731143) (lf 2007253)) (node (node (lf 385041) (lf 8486511179185817124916) (lf 385041) (lf 385041)) (lf 97318390243469) (lf 9076798002144061472918) (lf 3326231)) (node (node (lf 84022336846697872777953286) (lf 1035945568885227606) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1107989974220062870) (lf 123709890961569) (lf 136347495104519)) (node (node (lf 6375596055) (lf 6051198665889813790732) (lf 6375596055) (lf 6375596055)) (lf 14295867589) (lf 13282196226605860044840) (lf 837769590141796376))) (node (node (node (lf 10000343173) (lf 8265105207707556298792) (lf 10000343173) (lf 10000343173)) (node (lf 1384489) (lf 972865487422292000) (lf 1384489) (lf 1384489)) (lf 6107619411) (lf 16577650871)) (node (node (lf 1695903) (lf 8265096208204882935862) (lf 1695903) (lf 1695903)) (lf 7449600047) (lf 136903762043093) (lf 3244331)) (node (node (lf 48930482233367) (lf 1117024657037197402) (lf 48930482233367) (lf 48930482233367)) (lf 1531963) (lf 1859779) (lf 1008923973335646294)) (node (node (lf 53328528777241) (lf 7010456379322219577356) (lf 53328528777241) (lf 53328528777241)) (lf 13893165251) (lf 1941733) (lf 1035944469373550616))) (node (node (node (lf 1368199) (lf 9150404810258172526636) (lf 1368199) (lf 1368199)) (node (lf 3288670217) (lf 855780693203468336) (lf 3288670217) (lf 3288670217)) (lf 119311307415701) (lf 140753864851676)) (node (node (lf 11879587985) (lf 9150620988537844842550) (lf 11879587985) (lf 11879587985)) (lf 91882494582086001678942224) (lf 15101304989) (lf 3195211)) (node (node (lf 102815008792731) (lf 5534689829625983565832) (lf 102815008792731) (lf 102815008792731)) (lf 860289795624386718) (lf 61029942616135) (lf 1116978477548142616)) (node (node (lf 11476983971) (lf 7010456383720266088468) (lf 11476983971) (lf 11476983971)) (lf 14497136776) (lf 132507192058063) (lf 1117015860944044056))) (node (node (node (lf 1155085) (lf 9150503893848021368884) (lf 1155085) (lf 1155085)) (node (lf 10994520702000933650442) (lf 999903577189777470) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 135804653084887) (lf 3260681)) (node (node (lf 46732801187861) (lf 8265105231896812109908) (lf 46732801187861) (lf 46732801187861)) (lf 16376045716) (lf 1008928926440472734) (lf 3285391)) (node (node (lf 86322065875085) (lf 7305658325498614562824) (lf 86322065875085) (lf 86322065875085)) (lf 13624713411) (lf 1108012517094375590) (lf 963864884028997656)) (node (node (lf 95119098552453) (lf 7305766419586253045782) (lf 95119098552453) (lf 95119098552453)) (lf 121509793849541) (lf 1153054011731837104) (lf 9150539909450900865052)))) (node (node (node (node (lf 1335431) (lf 7896026211044618059816) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952419553286) (lf 8191147090228696973344) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 16040714443) (lf 8121147495)) (node (node (lf 385055) (lf 9150611980239078457396) (lf 385055) (lf 385055)) (lf 1062944631225090188) (lf 66526426882133) (lf 3277083)) (node (node (lf 84023517546408279781031942) (lf 8486511197877514797142) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 450585) (lf 1153045214564941984) (lf 1080956277062172683)) (node (node (lf 12819112095) (lf 7010429357724455305228) (lf 12819112095) (lf 12819112095)) (lf 14295801989) (lf 15906660523) (lf 1008906378532012056))) (node (node (node (lf 11074117765) (lf 1026913080728829992) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241189) (lf 792723701350400036) (lf 57727112241189) (lf 57727112241189)) (lf 14430134467) (lf 8121032793)) (node (node (lf 5435957261) (lf 9150539923744552026166) (lf 5435957261) (lf 5435957261)) (lf 16040468655) (lf 15101272277) (lf 3244337)) (node (node (lf 18143619751945) (lf 9150621011627589025888) (lf 18143619751945) (lf 18143619751945)) (lf 105015911211163) (lf 57181383442500) (lf 1117015861950873696)) (node (node (lf 123705863938193) (lf 7969714092754625363980) (lf 123705863938193) (lf 123705863938193)) (lf 15503843527) (lf 16175177933) (lf 1008923970718318616))) (node (node (node (lf 9739988966106397196292) (lf 1116987273641672748) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 97318121824421) (lf 972874283515314224) (lf 97318121824421) (lf 97318121824421)) (lf 9003002017000365523092) (lf 7919616062)) (node (node (lf 1812127763) (lf 9150611983537613340730) (lf 1812127763) (lf 1812127763)) (lf 132503030833321) (lf 1008927826794610844) (lf 3244369)) (node (node (lf 86871888846994) (lf 7010438362724686807048) (lf 86871888846994) (lf 86871888846994)) (lf 105015575691422) (lf 61029808136231) (lf 837761893560287256)) (node (node (lf 29140078370853) (lf 7969714097152671875092) (lf 29140078370853) (lf 29140078370853)) (lf 12175256455500821782538) (lf 1080995317645164718) (lf 1080990361923141656))) (node (node (node (lf 95118293082253) (lf 8486457135990288580660) (lf 95118293082253) (lf 95118293082253)) (node (lf 12550758563) (lf 999903577860980798) (lf 12550758563) (lf 12550758563)) (lf 135804250415255) (lf 3195149)) (node (node (lf 99516339626117) (lf 9150548947436481200212) (lf 99516339626117) (lf 99516339626117)) (lf 4228309015) (lf 122609909481630) (lf 3187075)) (node (node (lf 990879889489084556) (lf 7969786148149640167432) (lf 990879889489084556) (lf 990879889489084556)) (lf 14161600707) (lf 66527500755045) (lf 1116987273641295896)) (node (node (lf 125905424130181) (lf 855766399552307222) (lf 125905424130181) (lf 125905424130181)) (lf 1062970472097464460) (lf 974931) (lf 8486511165991677591580))))) (node (node (node (node (node (lf 548869) (lf 8264916056523206393896) (lf 548869) (lf 548869)) (node (lf 8412526040113757855906) (lf 972859989864153110) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 5436465223) (lf 2007251)) (node (node (lf 112711552966797) (lf 8412679166894570913844) (lf 112711552966797) (lf 112711552966797)) (node (lf 26391299309604) (lf 118754235842640) (lf 26391299309604) (lf 26391299309604)) (lf 122609976533143) (lf 3293455)) (node (node (lf 954848892909928580) (lf 8486511196778003169364) (lf 954848892909928580) (lf 954848892909928580)) (lf 135802505322663) (lf 53332287299617) (lf 100064618266648)) (node (node (lf 2214846487) (lf 882780299124572168) (lf 2214846487) (lf 2214846487)) (lf 1613893) (lf 66528037642341) (lf 963869282075574296))) (node (node (node (lf 1089541) (lf 9150422822457658785832) (lf 1089541) (lf 1089541)) (node (lf 127005875314855) (lf 7969849211738563002400) (lf 127005875314855) (lf 127005875314855)) (lf 62128917192781) (lf 974903)) (node (node (lf 1302673) (lf 8264979114614571089974) (lf 1302673) (lf 1302673)) (lf 4228259887) (lf 66526963769429) (lf 3211559)) (node (node (lf 963857191810515078) (lf 9150666042126304673878) (lf 963857191810515078) (lf 963857191810515078)) (lf 991285) (lf 15504023779) (lf 1035927978913873974)) (node (node (lf 12819095703) (lf 7969660049559096819724) (lf 12819095703) (lf 12819095703)) (lf 1630279) (lf 15235375275) (lf 1116994970222805016))) (node (node (node (lf 7231862348606289805445) (lf 8855464068462118993960) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7046766631) (lf 7305766428382346068006) (lf 7046766631) (lf 7046766631)) (lf 48384216547348) (lf 140754200461528)) (node (node (lf 5436088337) (lf 1080963973643976758) (lf 5436088337) (lf 5436088337)) (lf 16040452263) (lf 52232909840411) (lf 3227973)) (node (node (lf 5972959257) (lf 9150666050922397696102) (lf 5972959257) (lf 5972959257)) (lf 1564735) (lf 1099008066820260036) (lf 756690501989793816)) (node (node (lf 1335331) (lf 7969849200743446724620) (lf 1335331) (lf 1335331)) (lf 13356277897) (lf 1957999) (lf 123151745499160))) (node (node (node (lf 11342520453) (lf 9150620983040286703660) (lf 11342520453) (lf 11342520453)) (node (lf 792726454291169416) (lf 8191237178713918963774) (lf 792726454291169416) (lf 792726454291169416)) (lf 48934106488855) (lf 141303889133792)) (node (node (lf 14161207443) (lf 8486529206778466173004) (lf 14161207443) (lf 14161207443)) (lf 8855234388183685070992) (lf 53332690001951) (lf 3277151)) (node (node (lf 18143888236557) (lf 6125039683181291503624) (lf 18143888236557) (lf 18143888236557)) (lf 401441) (lf 135805726941383) (lf 1008898681950502936)) (node (node (lf 88255274414891845003001860) (lf 6125039690877872898070) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 113263389532354) (lf 62129454063665) (lf 9150359765465805717532)))) (node (node (node (node (lf 286739) (lf 7822230227550390878248) (lf 286739) (lf 286739)) (node (lf 8412526040113757855876) (lf 7231979445490303877146) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 6375989323) (lf 135256306630866)) (node (node (lf 918828892453732493) (lf 1008905279020679220) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 97318390292621) (lf 1071975465952804952) (lf 97318390292621) (lf 97318390292621)) (lf 8191327264458147414166) (lf 3227927)) (node (node (lf 1237015) (lf 9150621005030519259220) (lf 1237015) (lf 1237015)) (lf 135252682399910) (lf 53332220182560) (lf 125353386082328)) (node (node (lf 4228112411) (lf 5534689831825006821388) (lf 4228112411) (lf 4228112411)) (lf 14295802051) (lf 13282196226605860044900) (lf 1035926877187244056))) (node (node (node (lf 4630618117) (lf 8412670153098246389800) (lf 4630618117) (lf 4630618117)) (node (lf 8486285992611741450374) (lf 909815092638990368) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1728595) (lf 16712130743)) (node (node (lf 1433735) (lf 9150503894947532996662) (lf 1433735) (lf 1433735)) (lf 7449468971) (lf 12691900407449987498008) (lf 3326247)) (node (node (lf 1677910037) (lf 1117015860944044122) (lf 1677910037) (lf 1677910037)) (lf 991273) (lf 1892579) (lf 1008922873824018516)) (node (node (lf 1318945) (lf 7231799293808627335180) (lf 1318945) (lf 1318945)) (lf 12027736550504384708614) (lf 129757540335786) (lf 963886874261880856))) (node (node (node (lf 581639) (lf 9150666016837537234984) (lf 581639) (lf 581639)) (node (lf 2751766537) (lf 855777394668585002) (lf 2751766537) (lf 2751766537)) (lf 119311307530389) (lf 2007277)) (node (node (lf 11879456909) (lf 8486529194683838267446) (lf 11879456909) (lf 11879456909)) (lf 62125695672361) (lf 50033282596890) (lf 3260743)) (node (node (lf 50031738740763) (lf 7453115184498247565320) (lf 50031738740763) (lf 50031738740763)) (lf 4228341815) (lf 1099008066820014244) (lf 1026906483658555416)) (node (node (lf 11208532131) (lf 972854492306014220) (lf 11208532131) (lf 11208532131)) (lf 118760544960648) (lf 16175194343) (lf 1026943867054456856))) (node (node (node (lf 221195) (lf 9150404814656219037748) (lf 221195) (lf 221195)) (node (lf 1400875) (lf 7969903271426765963326) (lf 1400875) (lf 1400875)) (lf 119311441748167) (lf 3350935)) (node (node (lf 29139004497941) (lf 9150621000632472748108) (lf 29139004497941) (lf 29139004497941)) (lf 3959873587) (lf 123710025162959) (lf 3309929)) (node (node (lf 17594132414476) (lf 8191075019440519381000) (lf 17594132414476) (lf 17594132414476)) (lf 5033730115) (lf 1108016365720846534) (lf 1116985074618007576)) (node (node (lf 99517413499043) (lf 8191075027137100775446) (lf 99517413499043) (lf 99517413499043)) (lf 42336231399437) (lf 140753663541484) (lf 6863008536317934354460)))) (node (node (node (node (lf 1335429) (lf 8486313014205142695976) (lf 1335429) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 7969741125347505913888) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 7449862223) (lf 2007221)) (node (node (lf 647185) (lf 8855446060660679245876) (lf 647185) (lf 647185)) (lf 792728653582860428) (lf 9076798001593970114710) (lf 3162395)) (node (node (lf 84023517438318590189256710) (lf 1080981565830021206) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 450613) (lf 141302345441441) (lf 136348502523928)) (node (node (lf 6375858207) (lf 6124985642184786214924) (lf 6375858207) (lf 6375858207)) (lf 15369609413) (lf 13282196226605860028456) (lf 918834384642424856))) (node (node (node (lf 11074084997) (lf 8412679160297501147176) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663461) (lf 999887085186564128) (lf 26940786663461) (lf 26940786663461)) (lf 14430150867) (lf 1117028512710705334)) (node (node (lf 1695919) (lf 8412670160794827784246) (lf 1695919) (lf 1695919)) (lf 11879702699) (lf 15101272279) (lf 3309867)) (node (node (lf 1677910025) (lf 8486529217773582450784) (lf 1677910025) (lf 1677910025)) (lf 34638576115739) (lf 1859747) (lf 1035945571099918422)) (node (node (lf 6509830173) (lf 7969687071156861091852) (lf 6509830173) (lf 6509830173)) (lf 14430036163) (lf 1941709) (lf 1080980466318344216))) (node (node (node (lf 1630343) (lf 7896161321232462676012) (lf 1630343) (lf 1630343)) (node (lf 7046832169) (lf 972874282441506864) (lf 7046832169) (lf 7046832169)) (lf 9003002018649834406084) (lf 7449862207)) (node (node (lf 792721505079361672) (lf 9150666024534118629430) (lf 792721505079361672) (lf 792721505079361672)) (lf 132503030849709) (lf 14832804045) (lf 3342667)) (node (node (lf 102814874558611) (lf 5903624711100845686792) (lf 102814874558611) (lf 102814874558611)) (lf 105015844192430) (lf 61029942616103) (lf 774711497837576216)) (node (node (lf 15235080355) (lf 7969687075554907602964) (lf 15235080355) (lf 15235080355)) (lf 14497120392) (lf 132507192058031) (lf 1035953265466703896))) (node (node (node (lf 42334217805837) (lf 7896161325630509187124) (lf 42334217805837) (lf 42334217805837)) (node (lf 11611234467) (lf 104460584615998) (lf 11611234467) (lf 11611234467)) (lf 122610110881943) (lf 3293449)) (node (node (lf 99516339626131) (lf 8412679184486756958292) (lf 99516339626131) (lf 99516339626131)) (lf 134152566636692) (lf 123160269340830) (lf 3309935)) (node (node (lf 121506572230805) (lf 747672311913824264) (lf 121506572230805) (lf 121506572230805)) (lf 14161584323) (lf 1108016365720617126) (lf 1026915279751708696)) (node (node (lf 125905692598437) (lf 855766397941694486) (lf 125905692598437) (lf 125905692598437)) (lf 1062970472097464516) (lf 140753663541424) (lf 9150548916650155622428)))) (node (node (node (node (lf 1335443) (lf 8264961092519480180776) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 792721502327144480) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 14966972615) (lf 8121147479)) (node (node (lf 647199) (lf 9150620987438333214772) (lf 647199) (lf 647199)) (lf 1062946280693858444) (lf 48934106603545) (lf 3326235)) (node (node (lf 100615985488019) (lf 8855446079352376918102) (lf 100615985488019) (lf 100615985488019)) (lf 991287) (lf 1153045214564909216) (lf 1116985075625295912)) (node (node (lf 14966595743) (lf 7231790286609372577804) (lf 14966595743) (lf 14966595743)) (lf 15369543813) (lf 15906463915) (lf 1026920777309929496))) (node (node (node (lf 13221601413) (lf 8412724196293774934056) (lf 13221601413) (lf 13221601413)) (node (lf 3288670247) (lf 8191210142822503530532) (lf 3288670247) (lf 3288670247)) (lf 14430134419) (lf 66528373178456)) (node (node (lf 2214731785) (lf 8412679167994082541622) (lf 2214731785) (lf 2214731785)) (lf 11745452199) (lf 136904298930389) (lf 3309873)) (node (node (lf 2214797333) (lf 9150666047623862812768) (lf 2214797333) (lf 2214797333)) (lf 12752216234) (lf 57181383442468) (lf 1117015860944044043)) (node (node (lf 88521290514576) (lf 8191075021639542636556) (lf 88521290514576) (lf 88521290514576)) (lf 15503909063) (lf 16175177901) (lf 1026938369496236056))) (node (node (node (lf 9740061023700435124228) (lf 8412724198492798189612) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 92919941079177) (lf 8781623053369664536624) (lf 92919941079177) (lf 92919941079177)) (lf 9003002018649834291348) (lf 7382745150)) (node (node (lf 10134659219) (lf 963882476483821644) (lf 10134659219) (lf 10134659219)) (lf 132503030833297) (lf 1826911) (lf 3293521)) (node (node (lf 102265051635858) (lf 7969669054559328321544) (lf 102265051635858) (lf 102265051635858)) (lf 860289795624386718) (lf 4353927054535982596134) (lf 918826688060915736)) (node (node (lf 55528357437477) (lf 720657311219318804) (lf 55528357437477) (lf 55528357437477)) (lf 12175256455500754599946) (lf 1974385) (lf 1117019159478976536))) (node (node (node (lf 112710479126669) (lf 8855392017465150701620) (lf 112710479126669) (lf 112710479126669)) (node (lf 837765199746654370) (lf 8781650082664010203198) (lf 837765199746654370) (lf 837765199746654370)) (lf 122609976631495) (lf 3162383)) (node (node (lf 117108525670533) (lf 1008922871206723668) (lf 117108525670533) (lf 117108525670533)) (lf 3691307031) (lf 1843297) (lf 3219847)) (node (node (lf 990878240020267148) (lf 792708308187611144) (lf 990878240020267148) (lf 990878240020267148)) (lf 15235342531) (lf 57731273498665) (lf 819754091852234776)) (node (node (lf 99517413499013) (lf 7453367393773962166294) (lf 99517413499013) (lf 99517413499013)) (lf 8707854107422429315212) (lf 811091) (lf 9150593952646429409308))))))
set_option maxRecDepth 524288 in
private def p26068 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x46a08ac04b02290f7603983dc80f301b403c427580e209d21efc07307bd190630886408ddb1bec37646f58dfa2dba379c6fd0de51b0e36186f88de31b0c37846e58d861b92370c6c30dc11ba637486f68ddf1ba437746e78dea1b9a371c6f50dc51b1637f86c48d471bfc3514b0f809a2c3a591c0dd00962c8a5dac0cb00662c7a5a9c05516a52bfe0288afe8c8f18443234ab98c222ae22a4c6130a912a7602a8a9c845b0154116423380aa08ca117c055045d08c602a823088b3185422c412580a60492095c053025504b6029812c8253014c094412780a6049a2a3c6130a8d153e309854e8a97184c2a5454d8c26153222fc61508bd116e30a845a88af185422b445d8c2a117217bc61705ed190e308864285e7185c1794a9580aa2a525d9c19b0d57014c3554bb18a6a00925d7c05303360492320c4bb0c5a1902031c0c100c52eb628981c08787015c1e14bab833e13f25b4c24101822da25d4c2ff0d591b5e36186d68d2f1bf434b4ba780420e925d2c01f02c12e8e0698b1e95ab00dc56a4ba1833602e25cfc1cf04112e761df849297270ae417546b38d6609d2342c04d1725028e34280a297370fb447348ab869222aa3f7c34b0fdd1a3e21080b88d07034c05c467f8092028c024867f0d061bf437d86710d1e016c08a823505f208b25ccc07116812e5e36486708cdb0124039866d167d2cb659680a2961f0aac58746d58dfe1b525cac2b701712e4e17d821e97230124051867f0dfa19c402f8005041d0b7e16f80b89667028c5998116971f015415c80b8970b063c0378b84971b13fc2144b8b807a02425c4c4ff08592e1e18086ac970b03741808b40970702ac1754b8185f20d7a5b9c0c1081a2dca59fc40500922cfa5bfc04907592df6051867f0dfa1b64215405d8092001c02e46898d12028a5bdc0490262045a5bcc37507a12dde2828aaa96eb19cc36e4b7384b219ae024866a96e311ac209866d07612dbe33f80a296db01240314b6b814619fc37e867100bd083e107821896d304dc35648a586962292586cb0d00c52d9e09880bf04820a943564b65809201725b1c049005a017259cc50508592c662ef82ea8d5b012459c86e90d5a085c007800516312ce602486770d262ce2596cb2d04391ade37486b696c3014c0d48477024d1b1e37d86c68da71b0c36946818d02028a555c0a3085a2aac33f4b5f857a17ba5aec0a705c509c619c827096b710d427084ca960f01545834b5980e209c25abc2b905c52d56028803515fd2d4e15c822c80d7029c056806a960f0ae45834b51966a1ad2343c68701452d3e3128b4d89ca19725a5c1a306bd2d260708160869f0bbc1a7833a96372174275885a8cdf032c3374b0b814e2c2a359c0a316361aca358c6fd0d612d1e0e6855d043d1aa637d86a88ce71bec3394b418096028c599811c8d771acc35d82d48cfb1bfc33e46b98d720b52598c6ff0d652cb659886a88d4b01345a0466f80660222336c6d3014619bc34446698d4a1ab4334866d0ce21b4459646cd8d06028a335c0a30cfe1a0c334866b0ce21b34596cb2d00bd2d1637d86cc96871ab437486d09683073410c4b3f86e20eb259ec13716512cee02580c104aa04dc051867f0d0619a433586710d1e2ce602d800302291aee37f86ba80d700d40354b379666028a597cb2f01452cd637d868e96671a3c598c6fb0d052cbe3428acd02291afe33686be965b001c1d6468b8dfa1a2a595c04b005602fc0988b2980b62c360518b0d0ce11a7637a869c964f068c1ad4b2585820d6a58acb150d492c8e0c6811496431bf43524b1f80a201aa34cc6ff0d312c0e0538b028d931bf43644b1d81461a6458dc6ff0d011aae06f81248d231a4437a86aa9633045402d8b178d162c5637e8670962719b43564b11858a0c4a107c6ad014619b43434207840e005c1074b0f839a085a35cc0a30d722c3637e867e961700ec0444b0980aa0b14583c1cf04592c1602a82c5039e08ba581c0a906b52c0630d865a95ff03440354afd872e0fda1acc41f09f90d5e1ac80b306ad2bee30a839509ae115a57cc1d70c1d2bde0da850a82db05340b64af58c36197217ac61705e9191630884bb0c892bce25d8af18c5e2bb2577c6110cc21902576c6110c892bae564802495d3189432e4ae78c4e1972572c6110c56190a571c0d505c52b86308864095bf13540be4add822611b256dc2c104fd2b6630985470ca6115a56bc48708fe03aa56ac05101a6098c03548e986f61252473c8e711d215ec2c388ee91d323c42be88ec91cf23ac474858111cd191e331864695a71a9437e86b895a3029c05584f8959f1b3c566c6f50d212b2e05880249593074c3074ac780ae1904315862d07852b162f785f9057a2b0e21180b89583038c2204abf89a60ff255ec6090c1a124255dc19f09e92ae63158644956f0ddc1bc860e8a1b138c2864ab581be041a0e2c4d3080107060e280a703812ace2618646956318443234aaf81aa0ba2556c6c915571bf436c44f7857a177224ac41907cd123e24a860b091d13ce27b80b509e52aa610181f100492a9e26d8654954b075413f4aa389a61952550c60b0342068c1884a9f8c0e03f417a4a9d8ad62a5254dc0e902b92a6654c8909093a247a54cc4a1094e23ea54bc4390876009254ac1d5057e08ca549c4e1086a1322548c2d1050d) (q (ReplayFast.packedGroup 6 0x19d4367805d0755334e152820e975304dc5d446698cd20862668c1c9199f0acc10c4b6796ce1b72666c755064e1d22665c0b50156070a664c5d9198f14bc2b74cc586ea0f9a661c089154e02320a9c4c702a533060c680dd023932fe21e8cbd8706183a2fbc2ab043d17ce2f9864b0bed32ee0738483025932e60c9811c985b1b0c2e64b49985a173240dc32d064a206a43dc3310f451fce0be8b4918451fae3f5887b0e9e03cc3f9487b81de03d43d947eb8f1a1fac078887a996f014c05c4cb58f4215f43cf4cb380ee05c2658c437195f18d43074cad89aa1472655c19d18e132a630d863e994f149c2a34ca58c6a1232651c4e309910e7e1c8839f00492e9e00a8ba6807f00fc0484b15962a017a500c0f10c5126ce2928600935f28044d983eb135d28061f683ef140132864fd82ff1499318e2618ae0897312e463143fd89b60ff264fc5c70cb52e763188b9c993713442588c50985b1ba43434a0b89522752314c431093e111a236c6290226127c23649bb881a30b24dac9b51936276c0b489ba936b26d45054c9d89c6132a508ca11144e059c4e349d58866111a4dac9d502d626d264dc16502ce267264cc1691379325e15f81d5045d325658b811499270ae40e7825d045d324628984fa991f15741d84c8d81ba2cca507ca2302ce283a645c2b1032e1b324e2c3eb07e22712644c6230cb5321e06a8c85833a02e2641c0d5033e02e2640c2b7051a074413f4a45804230e454b810692ef25dc4bf8245148931fe0688037163d25de12b823f04aa25da63ec3b7004931ee1f683eb133d307e60f83aa8273269c09c898e98f316c42db83e698ef03344d24c29880e30a41d84c758ad608ca639c0c3080a2cca638c2c1017131be2db85aa81b7036c06e89909667012c5994c3b808a009261cc531186718cc30742738546072c1418272966f10542aa83ac93e70684072812c8e8b061c59b811a8e770b041aa4739867a2b6a176c0cf01190b9617680a905c91cce26d808703011cb617e89f28e37149429f471386962b9a267c4d10ca91336268845687e718bc0adc6610c850436070815a8213043400a810882df1c4c3a2816f0cc6133439d416f87e61c6c037806d02de06bc61c84cd0e7630ec29043f3899a1cec26a8c390e7201bc039806d18661ccc2678afb08ae0fcc39644cd80e601bc266873898db115c622c60d0a8d30e639c87130e8a01bc0398c450e7612fc61c4c6b85820d72634c5b30ca9319e330865498cb16ec2fc4c638c5a2b82389c3310e2531862728b4f18bf0d8c28543f3870e0fca62ec0870801316e31a849698b318d4188445b886e116a62bc0d50a32067c5624c558cca1952629c6650a41314621b8458989f137c57a4c4d897a115a2a6c3a10a99312e10082f2989314a42d44c47868e0d0256cc39b15b131160378073099b138c26644cf80de01cc21784ce98871b1436d42df8a5a14ac01242d785ae0b7a267c4cf0e7131060de81bb017130fe0fd82f2987b12f428c4c3b80de01cc2688739187330cc3994c3784f216aa61ac1b702dd30ce21984ce96970b0419e8b4a986301343688b4516261b340058218985f0054102467d8cfa1b2a616c37118570eb4614cb9700bd2a6e20f819908fe2a6c0de84f4984f00b4060825900bd309629785a8984713540c04c21805a0eb460fcb9716c9022e019808a983b03945d743ff8b8a0ffa60dc5e10aaa173228fc2fd0229146e28f864d0a3530660c98301022901ee05e802f07e201ea60bc63d0b291aee14181cb0d752d0e5a18b0e8d6b0aac0e6833906021ad260ac4b70a31304e232811c976314dc5d84c118042038c1e18c0f8ac2159c3074c0d85760ba2605c37f06fa183a604c6d307551ace03882ad06721aca58acb1504312dbe5b78218980f09145874c058056018235ac6b504e9300e5a1821a9803107c1e14bff835204925fec5b70b5d2fee294854697f30af41714bf785f62c3a5d0c05317412fd626b865482a30ce40c7815097e70d141ad4bf185ea082a561c1ab15852fbe2ee852f0b5d2fb6259843715f52fae1b683aa97d3174405c4be784322f9600983ac97c7108c5e84be18612183a5efc2a50aae178c2e64ac385922b0a5a1cb4307612f7617f8b230d2208725edc5b30b5d2f6617f8b2297af0fc403c4bd5959208225e9c46b02392f4616485dc979f03dc0f58024979b0dcc1e14bcb88c215441e14b7b9592083235acb7b0d692f262ad8bc786da0eb2355c1a70d552f16164868e8d770a8c35d8272978716dc32a4bc1803e0bd41064bbf8d162c8a5dec33506a92eee2dc829a97732c5c02d4bb780b62c5c5914b8585920d725bfc66115612dee3548b0e96e704c45914b6f96860eb25b3c67300bd018e02480628cff015433f420f809a083a596c04d16592d1e0398b728cdb10343364669809e19a2595c187165509c603882709673102459c4ac785622e12559c04f168d1bfe3088ac68dfb061c5bd46fb830e2d9a37cc40716fd1bde3088ab280bf012402f405b8092016a030c04900c105460378150842f013410b407b80da01ea139c07104e5054e0378152875f013c1d743ad809e0eb21edc07307b50eae02783aa8767013c1d943b1809e0ec210dc04d0435087e026821e8433013410c421d809a087208ec04b0239045e02581168233012c08c411b8096) (ReplayFast.packedGroup 6 0x28d42828a8c90df1e4c18e886e9bcb0cc43c34de382020bd2441c4e509c6220a6f0c3310f15377e6ef878b094a22126efc4ad09421e1a6eec3310f21376e3be84a310b531ce0398c729bb30c9c18b83250f49344621b84d91a21375e21b8d109a2713946894dd58c66089c29385709ba718bc2608aec9ba313ac68945e98b9216042f44dad873636b2674c41b19d213e46e7c1ab0681353e2e08d4e9b9b0c5c192879c9b970c943e84dc9868e354a6e3c62d15d9352603b8d489b8b10046e1c66f07a12bde2728af69b2f188c2e48d969b8316ec2a7491389c6244a403c1e303c2201a6dfc3250f9936f61a588c89b7718cc299860e9b7313ac27189209b6f0cc43c74db38c1a182c6d94db5816e35826d9c2290af136c6275891a9b5f14b40f685489b5b16ec6534dab8c62183a6d4c351067d311e0a58c469b4f1844317860e9ae313546b84da5886610c448c4d7f9afe19626d1c1af0a35354e1138d529b4318b43074d9f89a614626cec5c70be5366e23589a89b331bbc3684d9789ca19625afcb5f0bf13656319831295df18b45774d93816606fa6c8c899169e22326c7c2e10be5363617082d90171362e0db81b30f1536262618aee9b0f12641e64cbd870232f26c2c62f0c85360e33085ee95cb19845724d81993e17ba61ac5c70ae50da603b8288853706dc1a2833f02960d1c61a836900ea0b2c14d4d7f8b8e17ba6bec431088d35ee2188d79871211126bbc1b71aeb13942854d73879a00e41ea4d7182ba0d126b7c33f03460d126b6c4e30cb935ae0db81b30f9d35a629185469acf1894275865c9acb02ac05a81be9ac70c943ed4d61816a0d72489c4e51225357e21e80249abb089c2b94d5b82aa05f26acc1c302f9355e198878c847308e42af4d5585ba09926a9c633061d3546318856e9a9f0e5c65341f783ee15226a6c1a101ca0572270c4e10a15352e2938d429a9306dc0b84d478c4635162e486589a8718ac2b74d4185622ea2479c4e309ca23ca69fc64d0bdd34f61a58b4e9a77009469cc43f0c1d34de33285ee994710cc651491d89d6247269ac0df062534ce21f812118b534c60db850a96fb03245be4c678c22319a697c64d0bf134b6332851c993b10cc64e48db8692236a695c349169d34a62e48c888e8b012c3a24d278c12151a287c1b70a1d276e0dc874893b327641b089da8f5f12843d7439987321002692c793063e1dfa3f9c4d50fe52f3e0fc8bce8d67063c3594bc181be2f02691c0c319ed0176061805c975309145d44c8b809a322a614c0c31851306e20a8c1a982310846084b69854a2da2336c0c30cd90a662dc829882a706440a9481b8662206a658c6151961304e0ca8c12991f10546474bd7817a2f5a643c2bb190d11b6218846c9923067c648451f8326147a690c6650bf1347e2de85f884e30ab41384b39818e2ce2559c2af156531362688c4c99d306946744d1d834a0572181c4db0605346e2bd871a98eb0b1c63a4b8583562e1237bc6630ded31262da8c488973198c25c4aa5857e2a9268cc55d0cd1345e16180b89a2b03cc3144d138c4a1962688c4b308ad343e15c82308e6b1cd410d4d0d8a5216d42a44c7998f216aa685c1310aed342606086689a0f2c5c5b24b0784ba2c1a334c7350cd1341609b80609a07072411c82169a03108c64cc1ab09f117de0e685f692b30cc4193878082cb059464c8a0c825f27444af812f12b133fe268845899fb035428d4cfb819e0a541744cf984c6034c17548ef921e0e24477435988fe0d6267bc507085933d60e482b1042d022e065808a99e700d455a4cf183a20822677c60f156e33b6299802499d7129c31f438b806214ec1c54ce9883613e2673c5b70a6a0f8c2d44ce585c616fc1754ce381aa06fc0e182e305d6262e26a8665131533860d3835c99bf073c119429984f20a62555c2a70192179c5554cdd893e128c252890a999f15746674cdb886611124dbc2f9169505ae220860e82cb05ac0b289b699b3065466ac46b022d0c5631a8314991b183422e46fb86021bea62ec5c906963222615c1cd041d1a9615586a4931716fc32a495193160fbc4a84add8d9e2d1456686cd0012045a4b5c5270a91259e306860909251cde292853c8aef0ac45c345738aee18242b9472f830e263a393c68b02291c2630d86588607171462e413d86922bd2058c18d191902be66f84bb015e0c0c09b8303015a029405781c319be126402b8051016204f426083d10e120e1c397844988621122058c0b1015a014c393473580260014615472789f627ba181c0ad0162014c028830309f62582181c0ad014a02bc0e18cdf0932015c02a80510e6e0be408987350e5e130466c897112ce25ac66d855b06020c0c3938cdd12d11cde05680a5038602c4028873709f625ba39bc0af19ae3352057ccd7015a02bc1ae8cdf0162015402984bb09f6328438347318b76151a03cc67d00f11c9e39387310e6e10c456e4cdf80ae01441ea4c2186da308266ecb850aed336e05880ad0c5a13ea66cc0ad014a01440dc81c312dd32861a58ca092b704ec4ad4955826625524abc95b025e255a4e8c143028204dc4e84691843e1a4408e4cd780aa014c317831299ab06e4392472f83721cd2384c70903721cba351c05500a60c4a18cc5270ae9079e0e486cb0da21a8c58986ef03ce086c18c859280bb))) (q (q (ReplayFast.packedGroup 6 0x21142c18849109e15ec426484592823bac423858110893bae2be8587109525062c2858b0b1a25022c1ceeb128a160c4a14eeb8afe16244a34cff805633fa774c25916d93b9e0158b6492bf04cc0a1814712bd331620d8cc499ff092c02d433b897a33fa177c2ef06753b960d4812a92ab04fc0d789d112a91ad64ce898f1322265c35a8998948f0bfc5234205806e082c10285c30a8d1ff63fe81b90ea13b8e3c584e50f0d2ebe5d7801515fd3b860ea82bf04593b7e760803701522c7a5c9c0d317252f5e0728bd69dbb03440e14edb88320dec1e146f18aae334435786f10b21079e2ad81e707593b6661883ad1daf0034009820e8e9b06e40db874c97070af45c184f69d6f16d475b4ed581be04a2769c2c704613b46202842a9d9f01141064ecd8a620f042ba48598b0e17ee31f85fb0a7d1dce3b988589873185c61c4ecb8a5e15c2764ca9708ad3b1e2e885aa9d8b01147454d09854a34225b5c04916d53b0e17a82049d83097c0e7822c87170fac1c54c0785fe301a75fc40708ce2faa75ec2bf01713aee2068371075534760728d1c9d73063408b4bd3832a2f4a0fbc5b90a5207da75bc5290b553ad6060805e9d6719d45b24a4785fa291a385c4e50e153ac61cd87308e471394391473d8a4a15f429f47258c120c4a386c7250e7a0cc438647258e1a335c18e87248d4718cc3514c378b7230da757c38707a13a5e2b5891896d30bfc5b44e318b663a5a1ffc08707fd347e26b8e30965f198468f454d8b821532522c0231489079e12881e695bb012c59743fb80962b721fcc3fb0ca60fe260fc2fb19e90176098805d159a1bf40088003183d02c603780b09d5b151c6d7839e9d5707cc1794ea988663a9e07884469ad30af464142f1888e111417883871ad21802752c4e315cd259e09089669d4718cc113812106253a8612f83129d3f098c2f94a538c1603aa16cc2d90ba617ca065c0cb0119289e5298a5106ce289a437cd2510dd3a76186825d0a9218241884e578c36395a74dc5690c1d1e561a487949b7306ac1ad492f8c6615d2085c043021523fe6dc88ff125d3a660128157068139ae21e83849bff18d46ff481b9cd6206a284c4e50a1139ae1938e6a8beb174c74985f49d2f173c2d54d398c6234e25d2cba504fd3a560b0817c85c702dc1714e93856e0af42d54e91856e09fa5ebc1a1024d2d760598b5c85c702ac171402f805e2f5a747c1a101ca0492746c1a302c130be00f8c2e9d170dd40124e89822e002437a4e8787020f9a742c313061e3a0e0d381269c07184c65786131cde380a46ac65d15ce235271ec0a71c79395e3128e569d030b141174e7f88d602c273ec5290b7631242d781d11ce939de73b8aa89cf70c4c73cc0e70c1d39de07b82f49ceb16bc2e9827e9ce703dc0124e7188fa11c43074919858e08ba47fc4e5123123ce47988fe9cdf18d469c4d0189b22a5c01280f908b1315626a8c54862b340427c84f303520c5232fc65f191224cc271893c9cdb021c1fe48a58692229272ac4a71145235631188d494a70d841b18a1a91ff23d427588fe8f771eec3e384eb0f79287650e836106ce28a250eca5306c628726f4c6370c1d206e72a881b1bd139ae40d832f0eb1208e411831b063a1dba411c7a5065a208a734ce1f1179316e198831f065e1d6a456c34b069222b24bbc12318b525ce4bb825b04ae091c4b94e6781c6183a720c61b1c810ffe26d83fe95432a840be4e6583520c32359c1cd0d65398e1a48d289cc3310405c807d0fe52036193880c90af12943db477592221f8424f89268ee71dcc24e84ab0ee91dce42b84a50ee5397e318857090b3216442d849f0ef93976370842a9cb7124c5ff848c9a4b18e41988d249cb306ec0b98c6a91c313ac4704e578c46249272ac81b0f25394e05480a706b9394626f87129b03186c6c04e4f864e393619887849c9718cc2b84e499c520bca65fc43d197e0e12723c64b07ed391625b8c529c870c944404d898c5e3622720c6250c4e231271fc62b18c538f605584fc9c7718bc631c66318c510d6219843511f9246e3e784a5123538e62508e3898bf317c25384ad0f65317e62f833109c61f2271cc4ad0f7d38de2728c5e9c6b179c35c4e338c62183c676c53119d938c62de839507ed38be19287d48a6714cc11185749c5b36ec0124e2b89561d9a6ecc3310ee121be6ec886e98a312cc6284e2983d607e40124e278c66089c29883b90ae936fe1ae82c9058a15ca448cdbf1121389621e8c389c470cc43e74e21895612743de4e1f863e0c743dc4e1d91260c943e74e1b868e359a70cc26f050d384e26d8e129c2f01045cf4d5d877e357248bc4e309ca245a45fc6250c4e22fa3ddc4e309ca1eea70ac325062e0c8c3ad4e138b7a319a708c1df0eb1383e19287d89c1b015c3474b5b82962d6a705c82f065a1eca704c5f915aa0f42703cc0b078538161c48cda9c0710f45544e01887a0edc1c24dff887a183a6fec433094e111c6fdc0ed05e935fe31284e51afd164e377859298d70d1463583409bf30b442f54df7868e34a2322c62d0c8937d6330864095fb170457e4c5f98be2bd26f9c5270a9537be3198dee9be316ec4b54def877e15d20bdc433099503360bd817f019a02326f6c6130a4e30ca6f5c1fd0a9d203618f832f101937a6191876e9a4b37646924de7950e) (ReplayFast.packedGroup 6 0x18f409d86e5095d163e0688051080e0ec4230846708c6263c4d4819b15fe2f5c65b8d69158608d44c882c7133626740c789970192334a1fac039048e0dc44d18499080e0e9c4d681b10aaa266c31e858f076211842338463131e26a40cd8ee515fe049c1fa8af104c2039c22c85731dd5163e2f0855501a21b443778c17046a2c7a123cce1135a155459b85e10da21bbc60b863d046a091c128858f132e265429c8bf1839e2fc2670c0d1080e300c1d683ab0ab6119c2318997131e26a4163819b084632da601c0d100a2101c36786d1168a2b3458986dd1806307c4cd8f571eb1307e0688051057a35a464380b9174226a44ce8199131e036c17e8bd298072d1436e86d116261b3c37180d1080e02dc21189a908c614047ac899b0c7a12bc09d8ad5163e263c4ca823504c2265c2ad8c1f0392300c4ce82f919c13d6606485e708593d5e28089a9033e02e415082c3058e26644cb81cd0ab6090c10c4f55934e0f2c4cf4f5380e6268c0388999036216944d64f51850608dc16a4f4f8aaa3c5459b8d999b3216427a6c13316453d2e1b8836f13420f1c4cf420f809a1a2410786d700260f7a615c4190ae52d0e0388c2a8d7b2d2c4c844e9848626aa1a6c23f0bca03240ed82b30aba105476c8f4b0d7a1b7416a842d069a13a432e86250c4e2d0c1444f4b8aba10545a286a9075a004c6674f4981920acc12089dc9e8f101c4d246c38aae090c35286af0d862f7e5ef8f45881626927a1c2f906b930b62f1855704860a945a4800b043230b43574b49854a01345a44f418dd2173278cc557162a3c62767c09f134a06c44d085e311d20fa42158bdf0dd21b7a37dc4e9085915864d28551054a2c5402c82cb12922e44203840b081226844d689a900ae0d644c980d71586267437d898f0352158258ac00100162c5265dc073080a2e422b0c3bf0ac232ec09380e71865159e5b6894a86b315842b38949033e0d643074cbb9976303a5c3c98f02722e1a60dc9ab0363095c0d844e786ca26720d8c5550552101c0d883ad0da21ba460d41b18bca0aa40648555080e013c00681b107621b445a286ef0dba1b342ca842d069a13a457a41b1801a179415480c9080e013c0d886dd0d9a10b42738625069a19720d8c00d0bca0aa40648555080e013c376859518361b0c37986890db210b40d884e70942142a610c99b055217942038235019226ac7a08ecf0d7e0b541408c209d9f1b4433b8b37000e017a610c9dd132e073c2aa86ef0b22165429c83311842267c17a8ece9e8301641364f3b86ce264a797c247135506062f089a480fb01f40c04e558ad6108472a83c31db63cba72ace55035606746fa8f3b096e146a79fc2f305ea3cf602081069e7715ac72a83471e73171c32f4f2b86621f5a3c1c783064a0cc443a465f8cb6186c32f4905895612b448248a986960d2445448ab869622aa794c47908de183a23fc47f090a2be2793cf390461256e4ad896d026e27b24adc14912b53956163856b1e563b6c7948f2719be0bca453c8ad0692229c1a58e549e533ca479d4b5184e22d446604f3b9e5615ac76d82c71e4e08c279cccdf04d93cde65a87a49e6b122c3074f299e5615ac1638edb1bea3ca4110886e9e67048c798c63509213cae2b584211e560f0c797c37f17b53cb626d83f68f071eb4193878293c731ec4f149e59e5a27941f789a49e5b0fc41f589a29e5716cc7954b6781862d9c7684f2b8ad60b1c2d781d71e5308cc793c12318b13c96098811a9e4310847904f238c26185c0e7820a9e433a5c2b58023078523be47789429e3f061c233811a99ef101c67b4f1d886212742224f1b867a0d6a36dc3eb1da20f6e36d86d507b53b461f58ed09e330acc1248b909ddf2b3433a806096eb030c2168b7516c93b2e492858b1071331620b8b2a92af173c76547e38fc6255a4e8c4330991229e1a4834b114d1f8e0dc81b30fc5255e3b381b70e8d17d62d985f492ab27444aa895687eb0fd46624dab886e36aa422c3971ddd0bc621882f082cb05944224f17897a314a622c39b188a31325f7c639103528263258bee9373089c1354169937205a450449898ab6262278ac9950a76267a646cb4507590e8626b83a1191a1532789c5810bd53c0617982f500823c0260ac5191127194c2f7485f8faa109c3d6455f8422157a327c331064e1e32324c6490c9e17e2428c57d0fb9201e58b81188ca3204c44981df10a10776403885f03ba20fa301cf130c0606f43288649182a02e2303cb9700c1180e3018607033e066c2484c1589de3052789c6510c921482788c907095a1ed23fac4a709561f42079c7f501e61fb2787c4a709561f4a786c49907a93c2e092801f04653c262bd880298af1944324864f18ad3c1e6b485ee98af348462b8c529e0b12ac3df4f038b7214bc2d54f0184f209f41044eff9cce009277ec615061e0c4c0d38e7b1962049a77dc03b01213be62e1820112d53bde73780249ad3108c6b44ef58846106c6124dcf834a373a764c65302f91c2627187088197136476440338066032a148c29105c93bce64d84d109623bc602184569c6314bc7184eef8b82153a776c4d908b91d2e3aa831f0e95346668c8a2a9dd724943ef849f121d34661b3836314a914ce31885331d9a00924eec4151a31275e11382649283135c22f4845934e275c0b389dc8b07)) (q (ReplayFast.packedGroup 6 0x3c52237c19d058a25241308ce280c711ec4c78f631352065402b813700c6265c5b482451336321c4ce857701862692031c47b131e3d8c4d4819508c204dc08d8acd0cea2524237847915f23d944d68f5f1d2e266c11a80629ecb065409b811b159a19d402b84171ece266c6438f6513393d9e09b80c104aa0aa459d800100b5341615c8c93045e265411a802b1a093d961b0899b1ebe26b432b89a91ec711cc6484f5f81aa04dc2b58c93132a00ac12789a501862e3c5db81991321340e0ce83f498271084068805119560b0c4ce80b917420ac40cf8199131e26a418080db18261a4c5898d03132a3d7c7b0c36113353d7e131828d15c5304e6098f5d8792269a5e2c55b0aae26845e289ac9eaf03244d24f5186ca264a73cc19300960c0434886cd16821aa4007821e8d230024005869095a7179406482a1058a0b044cb8999069a13a44ca86a515a63d425bec5e516f91b060c381890d73263c182899c847701c42b589a1009e26ac05d80ab014e02a411d894b01a21a0c4d289931336101c2f382a30506093435c82d503161b044d486e116c233dc4d3423b935602ec015825300be19c433b823b0d7e266c151828305aa348e2f389a48477269411d8407081626842b589ac847703544c989a50176029c34586c90056154403889490476268461486f908c20044691809d055a0abc4ce89ad0ac615a473c898f026211ac08a89a905f22e1273cc3051cf204b2691c04916561bd44c78185031226444ce830513e508ee06a8993134a00ac2c7855103b619c433b867916421bbc370823b132e15ac4d689ab04a617842c88d231e2a3b9e1e289a68477072c155823b043111fe069894b005603544c989a5017602a40c381311eae265c7738405080e11fc4d189a1045e08cc76d823505f2118402d8b171e493b9e05d80d3129603544c98f57132e04c40c3802b00e202ac05489491dce26847ae822f046608d417c805b165619c4156868b133a046c18384611c0d3b9e06a899301a6252c098818700e201244d280bb0156029c02e846b1dce11844d486710cf219cc37a86e118860abc4ce89ad17c6177c5c4cb8909f53d7605d80d3129603544c980230262061c02480ab0786118477386710ce61a2c621811b1eb7267417c8e5288ff252420284070812268c4d089a908fe3b6a7abc18705562ea25dec131024a263a5acc2a305062ef45ac4f538aaa26aa14bc46108d60a5a60ec1950322062c4c78991183a264a347c2c51292007c347860f1cde18c4119468f81b2007c08781a308c20b1402a86090ac608bc119823505f21a3c08c8695159a1b4c33a8f4d1342168475d89a29e9b068c21080b91a3a02ec2b3468f931e04ec0998137134e264c4a58b6f01a21a3c24b4ee58d921a2c77282f9060a263c09b811a9dcb2a7454a89a10aa20ec2660c2f9060a33044c74e89934e2bb40a4863d0edd314e4d585e7059606bc06b80690792269c283814704ae314a6cdc48713512dde2048b769b3306ac27e473b867a06ac39d4d879752265a68ec0d31336347412b89aa9a3b03444c989a501a6266c03483c91356269c2f381350a0e314e3b687670cca17e43298c5299cb1b7436c8b351d11338635087348d0701443414cd385f20c147a6898e996f0d8c4ce4c23984634725cbc25b075a2e5c5b64c4380e20ab43664359880e1014204840b1342268c4d489ad06b23b6a61dc3631325307e55b8c3a980701544a48cff00b6265401381cf005a009455b899e96df014406883cb033e267c1e489a1134a0db420389ab03ce0ea44cd842301720a8416182c71332265c0e6855b04862dba5b0c183030e06144c7899108ee03940934b5796c2269a11bc23703920a9420380c9084610744d489a300e62d5c4c9818b0d42334a5abc073080e013c5ab86d1168a2c4c3668217032a064417c898f183a26425abc37110130eb4350c55b13550a7601589ba852f04b44c7427183aa073c14b80d30572339414e41e5881626b20ebc1cf132a2cdc0ea89ab03ae0f1c2a58f1510122e3c4cf8031079226640e38b570502079435086b1180606740cc899d04e22642601c9a5134e075401189930a0e20fc28d84f1034a06ac1e18345133a08a44544b57839e07544ca8b371356075c1e3854b1e2a2d5c404c999132a266c14b828310112cde0eb81d51332076c069899b052e0a0c1e389ab0a963c54404c24d10112bfe06880d31557264c365c36713351b165618d9a8b27073c12f822e87eb0d844ce432b86da101c1d481e70a76266c06485e70656156c4cb82c707ea0eac2c9841d13463b44621838a8b2703440288ba10172263c0cf8d9a87eb14ec018836d0d961b141c589a30da619e436886ef0b1e252c1d481e7083a266c2f383f50b21163e061805e87eb15544d6855b132e0b1c02a86d30cf22d14203804f0192309c7a9894b01a202e40c1819d0d9a0a9c4ce432b9b320eb20f3c3a9048e269c1e5899f06da03442038ad5132a3c54018825103ce265c1308b1f05ee005c48c85511be60eb440a87690da20cac2c943a9848e269c1e5899f06da26b40d885e113362b541fa8994848f091c1d443f584a23d3a1d4c3a71b0d091e0688051080e013c01c8247001a004c1b889a307ea300c20e858f0ab60ea44cb82c7174202e44c78183033e06744d4899d0a022aac4cd8c1f0d2a) (ReplayFast.packedGroup 6 0x26740cf89a90686046c35a4343932606744ce8199132211bc0ea899906860ce43ae4223929611bc05f8131044626b408d81cf132a00ac02d86710d1632dc0c181a3003a036c08b4223929604c405f846f03063d1411186ed0002000c0158add132a0aa41578cb713362ebc4cc46ed826211bc11180bf03061bb402d800919291bb637e804908de060c05f8223176e2ca44c882b503462672195c02b132900c6230846f014e0cac4d38467163e268401b80391e4226544d2803113590cae1e489a108d626a40d5832b133908ee05380b3047608b2237c0b318521bb4760846e8ddb30a468186ed131d340e73f8d03185139fe11a80b3045a073c2374d039a0608a408789ab04a237ce12b899a9a0702cc2c9846f88de2652614cc2913550b9e173899a9853096c4a5411b816608bc74b89a1045a0be42a88183185226a42098c1b131e11ac08d4c1b834e066c60d4cc5935230a60d58c288d9709443654c29833e306e65b89928237046c609c6950da603725efc9a7027205140cd89928dfb050c4c9819b0d8b04dc4c740dd88d60ec2056c23501ba06744c980ad02620a065d0894a81bb267414080dc846319c4345851e81bb252c09b894b133a0ad465b89930332067c4c889a9082e08c4015899504ba0374060899a8463066406d82351dde147a056c1a3132201bc5d0894b015a08c436286fc974309843654231835626a420b81a3132201bc06d81830166252c05f80ad1cfe2e844d040ad815a26aa111c2f9014e02cc1168ee10462073c4cc899500e20abc3a286c50446252a3a2c2fd13390fee1fd874500e200344cc83b30aa2325a5b9cb7313211bf60e789948b230d944cd40dd81ba01bc0c182fd15b902b605a80a7016602b44a58095055e0ad41548999133a266c0ea8cab034e068c0d58993131e264406d89a902622ebc4ca802b04a6016c5db86710cee0be434586ef04661bf466c855108ca26844d383c51e2a06042c84baf960e0d4c6404ba180de02c433f8465005a269c1e2899e8d87015c05c8c71058a0aec4cc89970d86266a37dc2b30492100c20f8419135226944d180c30df632ea303c5550c0e0ec2362c19d0356264c66289a88447088c11dc017163d00760ea8999039e265400e8ba10ad608ec36289a0974307544cc81cf132a1184011801d1726268423584671352269c2118ac308fe324406b4b9388420f0a5bac2af135a0a8c4cd823b08fd2dbe182898f026e2e5a39ac2490ab61cd25b4c41b135109460698261057208bc58f89ab006e00e46f98039006e3c544ca898f01a2264c130813304a21da2376c0d10d2f264c300c305196d156612789948aa703545d04469880e00ac2c786790dc219c436480c308d226b42f08555085a30a459f89a3083613944d44469816a00ac2c786710d2e1b2415c841d0846268c4d48b3f1d7611ac23485510ab2154c230898f024e3c2c5eb80d9060a26440a9899d066e1802371c98f07170c141fa4031826a141c4cf80310dc62684205838b12962dd4363c5e113550e2e063840b0d96267c0ed826105722e4c2ef842d0dba1b1c3768b6913463d2c1c589aa96d310640eb822f1356154478a85908dc7119c75f86cf0da62b3437186790b1e252c0688993030e141c09a811b063e12ba5a8c1b10bc2266c0698b5100722c7a5a8c99f06da3d3a571c2610de7306c4cd46eb81a23cea237c25113550cae0688c3a848f0dc41d640d19356003c06889a1048e0cac12f8b6913290ea617e898e865726ac123832b134e3d7c068c0d1048f08d44d58c7f04a22652068c00f08de267406882471352067c20f8b8f1ec1091e1d482468d6b195c4d643a9801e10841d481d71d2d0ea6007846f133a0a061308f60848f26b4007846f0cae2672007c247134e003c0f3c3c91341003e12389a716de26a41e5899f07520a0411a8997135603442ad836d08260eb43688b4516261b7435289990586003c4c78ba1083a26944d181e7133603242f38ed0801f265c14082351356156c12389a70796267c1b68b6f1352104c1d686d116261b3c56682ff0436003c5e94247934a0ea41408235132e26ac0688051048e26842108c130dd602e45d0819d03321ad2375c3a905920af47b0899c87530ea41e589a713560f1c7af43a99356265c4d68557050208d423c83a9134e2b8c131899b0c7a165437586f317bd0ea64d583c9134a0ea44d04479830226aa140c9971356034414089ad08f2266c56a8b1f132a00e411e8f1503021bc223cc479134226ac2f1824318fe0f1c571c9951e2a1bc2140c9970502266c23c89a1084203440288d0301720b241fa44799356090c1958f55134d0cae4d58c7f134a0f244ca832b13410a064d58281134a0f240f389a08503265c23c82f9134e01444d58d6913520af40688ae3050226940f389a10842304c6438683174226644ce8199131e07344c8846516a111e64d38051135635a44d482bd175e263c2328ae3050226940f389a10842304c6438683133226740cc81cd06022d444c8446f88f203442378b1e9ebf26847aac247134911be11a825f132a26ac23789a116d32694195c32b048e3d5223cc9ab0072267c01b899508de09444d0832b134911be02880d1033a0b1405c89a5084226b42f0841f1352100c237899b04ae03247ae863d0a0210b436e86ed0b2e305c2a88593078e)))) (q (q (ReplayFast.packedGroup 6 0xaac4cc82b1133a028406c8335067a26440a9869b168a20221edc149134d08ee20589a313ca08ec1b783da8df7155c159824904321abc37086fa974336cc6dd434386860452008c2c7005608d4061800f13562ebc02f8b8f0ce2035417086c90d16264c0a18bc9131e2e440088ba10bb92f264c98cb7060a394a5c8c993030e147c7ad8114821f064c339804b0186310c4cc86710d92043c007800900221bd415882a7132e266c5c8894b1742325c6498235132a26ac5d78b8f06c603544c94baf884211a44d04ba18aa215ac37c89a0972307541284b738326012c06181310dfa2d4433886730d921a2c792811508c2002400886e5135a3c844d084070df2310c2a88c9713312d460618b648dfb064c02580c30002001c001802b022a265434a8b3519261b4c2a886f9134215ac4d686e588160ad436646d984823ad2365c9a11ea626841b68407075a2d1436e86c7167112be4cf89a106da101c02780c3001e106c25789ad0d96264c1e8805101a61a0c5c78b950576265c4cc899d0aba06246468c428d97268420380c3001e034406a894b171e265c2ae82b3018912be20d800f057a1a0c1e844298da6267c06182231342101c67b836d17d6177c2f283ad08c626b42a889a917c6139a111c507044626a420482819eb226aa111c50713563d642058223135908ee06189a313ca1014214422380ae0d944ce8c531585084e210800f03cf0af4341411b8186265c4d081c9199e1abc37080d113261b1c67b40bf817e05145b240ad84c215ca04dc9ab08d22652018c40b0061007600782a105520072018c1870096030c28385e119ca10b200ec6831335003e4d2800f08123312007c9a5018600744cb81830062003c4c9811b1296026c109899d034e068c0d5898f01b626a42828133015a269c2328b33022e0acc34a86e5160212ba056c11b129602b40f34213801e30ea0d0c135134d026e4d280c3015a268400e899700de026c4c881a1034606944c7899d135239e42328f5c8237003c4c989a5018600744cb811b00de000400489910342068c4c7899d0262341c60c411b934a030c018801d132e060c4d5824917220ac44ce81a703460a044c78991018f2db4338868b17b1003e4d280c3003a265c0c1800f033606744a5898f1a822672061c0c3018e0182018c0ad1342269400e89970062252c0688993078e0f244d5899f134e155c28389ad08de02b44d089a5003a265c02681830236084c37a86d9085208561f488e8842700744cb82ab0b4a266208dc9a5134627941b783db085100c6018801d132e0ac410a8213133a0a041a18222806300744cb823b134e2f7c4d582490062000408d423b815a268400e899703060f144d5899f049208ec01689ad16d611be0388073133202c62d289a2815b269400e8997080e02b44c781a7033626744c982b1018e02c44a586a10cd20fee12489aa818b091433440b1934a101c056898f034226440378183003a265c026819b1326031c0d3899d05621b345a281a9135202d40598b770bbe06644d384630762323c2a885dd135902b64d28407003a265c0268183015a269c0628993018e02c423589a9035606944ce899101b60ac4180806f0d9a2b745a28131129606661e589ab1792267a058c9a5018a264c0638407033226740d1899107f604cc05843fb87f626940628993033226740d589a90a0a101c063805d129602b44d3801d132e0acc15589ad13320f2c1d8899f168a1b7421485a513c90fee00e86a1132d06664d280c51326101c063801d132e0ac43508e78818b2694203801d132e003c0cc819f033a252c4c889a9133a030c2358ac6815b2694203801d132e119c0568993001e06640ce894b132226740618ac6815b119c4d28407003a265c0268183018e141c09a80ad0d2a2cd436986e10dca0eac1d88c8f19ee12bc00686cd054a3c4a056c135003a265c78f80c501590a060ce81a7132604c44c74031803a265c124803113522db433886730d16322c4ce81a70346263c4c8846501b63ae208dcbdf003a265c0268183165201bc4c881a10346046a11dc24905663c62018c01d132e060c0d481ab033e263c018899c82372e1c4ce40ad86022672018cd0b1325007600e8031132603440cd86c5129500c601880ad0501030632985f8815b050c00ec03101821a2c08d899b04c200744ce8c3b03360ea41fd4061932603444a5401d81821a2c03080310306069c0d180c5131e036c4d080ad022e26b400e8c7482370d9c1b08993033a2672062c183034e068c0d5898f01b633544d440c1806219c406080c5129503064d5803108de03044cd825d180a2652060c0c11dd10186018811b1296018412e899b1356030411d86711dd108ee08d803100c2252c12e899b05f208ea030c11b12960be4237899500560184338868b0446267417c868b18760fee0cd8199131e2c8c4c8423b8d160fd4111c19d034e068c4c98b73131d075e0688aaa823700c4062c0d11742264a018cc1b044603144d086fd00610316068899308de02d40eb86ca806326ac11d82f901a2264c08d89ad131e060c20a8b5104a2266c06282a900620fea5a8c11b135a11bc0e78b5113490d0e566867516d9046e4c7834302361bf43aec13712951bf64c780d10ddb04cc4c94343814e005c58f8223931e252c1a18223131d0d0e09b8993033a) (q (ReplayFast.packedGroup 6 0x17321b7c4030759091e072899100de018c2018095132e013434486d7053a268c4d6840300de018c02686890dae1b343398b4506de131c4d4841f13421574123436f88060f7c1b8836f1342267c1e383c5129626ac1ed824916d90a762018421084610744d089a9082e268a107c095132e0134072899100de018c0c7829d055a083c20184210846107434489a11352268c36b8417898e0dc41ef420f853a0ab40728991031e02544cb806f01ce018c0078949082e154460789a11356122c5678999091216944d489a30826131c1074acf80c6073419c86a50d671a9c342cb3104e9122e00782430492266c341894a8913168c244860e882f008414e8417055a03944c88095132e039c207804d001e2524244860f0b461a12244c48909f9105e14e82ad01ca26440378063031e02544cb804d0042039c20786890dae105c34e80d9129226a435989a3098e054c19c89990b46183c1ef83711342122c5c946b3932201342d286858d662662207c9490d0a26a4209840f1342268c5c985a11e691a163428aab9e8e2682342c4871725105e14e82ad01ca26440c78095132e013403780e700c6252405183dd1352269420384051342268c2438c0f1db50f7620489a4853b0ab44d680e51322063c04a8997009a01bc031829d07ba1a1c3668b13168a105c230866b134215741d980130d0919ae2438290882f105c14846578aae26aa20bc095132e0134072899100de018c0c783dd0d9a2d143438b13004230044d0855d05f6087e5f2821e87bb039420b8415082226a44d089a315ae3b6a14ec0e5053a182431889ad068e007c32b89a907ba106c77a85b10b720d0413f43dd801e13f214ec0e7129214bc3074095801e252404a8305133a0a74113836106c6266c6718992853b0ab400f822f046a0a744d080e513220254182899d031e01bc03189a5080e0d844cd8c9304c226544a5802b16d50e9e20a823515c6252c7a9866a853b0254182899d01ce2524185860f024200842b28b93078626b420f82918cae26a204ac0e7003e25241198095134202b62b2856d0c1d02564a480e7003e08cc34f89ad045a03944c88063074e0254056894b055a0a440c889a90836268c4d2829d18410ab606189a48523252434f80ad129626b420a82350aa201bc33540ad874e03440568aaa812b2524073801f04661a7c4d6822d012a252c57189a4812b006c00780b901762524073801f04661a7c4d68415045a08d42a880e5132201bc031866b0036003c05c8191030a26a44c98c7719063082031c01f12920a841ee8291135a02541198063131e039c34f40638542006c0078291135a007c1ee80950466176405c822d00c6268404e80d9055a01a44a58137001e336408b89a908c2119c27d89a70a262e421a1c00f17a6045408e89a908c2119c27d89a70a261bb2156c2a1001e0a444d6801f07ba025411985d90aa2018c4d080a10d2a1b4c06e83b11352118427e4095852226b403189a107ba028406c800f12920be404a85510ac6176434f8e6f01ce263c27e89a918262f4a04ac2f9052226b41ee809d012a0a8406c801f045e08d4156899b054e2674182898f06861a36375894a868704dc1a142ad992609844ca894b00222692148c06313420f7405080950542007c2e382b5055e0aa44ce899913360ab44d18371053a0c144c78291045e09844a589ab026e15545cb4291984a089c2d98290853b2684119822d160e154411a80ad132a0a744a542ad856a2674150800f06ba0abc4cc85a70552266c15a899d0b8e018c1ee80950542007c4a482f9060a0c1c307898f01d226442b7822f192608d41308995129600ac09b8bb680c70f744a4806313460cac4d682b5055a2672195c021003e31d42b585a106550ab6150801b001e018c4d184190172394c154899b134a018c4d184190036321c00e83dd0142027404a80d905f20c144c78955022a23a434a86c707d23972031c3dd013a025415080d9003e0f6456782f9055a26741828063131e1a344d682af055226644cd8adb190216e44ca8c25045e094411a894b026e00ac5dc81148d1b263c010856b172610fc34780ea855b0f740108949056a0ab44d689990ad6168c195ce6f1725018e19a8acf05f20f7404e80d9060a263c031894b01a2264c09981150d1a1a641958421083e26b44d482af02a62664592c33d13210cae150801b001e347405c4063934a027456783dd060a263c17c80d9026e0454566867500b20bd418383d90542008400d801f001e0cac4d684211d2e15ac05c8235172634147a68ad7087e124403180d68657005400f85c7055e31244cc827916a208341954acf87b20f741508021002a006c00f8949046608b463a852f184a15b411a89ad189216dc4d582a91336060458382610c1e26944ca894b152e00ac5b383a5133d202608e8acf1d751a7e2b18e9a8d3713f44d443dd932e0aac4cc82b1133a2c9419e80210036005440482b3135a007c4a485a307ba26a46cc843f1a76122407543dd932e0aac4cc82b3135a16944d182b1133a2c9419e8991066a0a944cd800f05422024341894b0036321c4c989a50142036426381530d361a7c33986d707be0f74003837118f626841e280bf134d2c964cb800f056226741558b25133120264cb82b1133a0a84007835b056626b420e89a3084226841b884231352) (ReplayFast.packedGroup 6 0xc44d089a5080e028c56680d9001e0be46608cd317a6119c4c989a9134e03540a8c5130385045e01889a1012a263c037818d01b2018c5a08467134e11ac4d4804b0d021a640a8816306ca2eb44c94093933a00c44d08f47012a00c40a58093055a263c0c6806f1342012c03180d901462b340a7809797a626a421183428127294c2b7860d01d500c604a898f0096025c4a480310126265c08b8991031a018c03782ad0d0e1ba44d5856b135a15440c085cc822f03a405640e5812a0bfc4c74093812a263c17f8092812f024c04a898f134a10144d1818f012d00c64d2802101ca0f0c21f809305f202544c780630036252412389a908e61214018894b0272045c0c38193031a264c4ce8991190e266c307873b0a4606844cc41e5805a030c5b3842b042a268a0d0c94b134e030c4d583d71dd2179c12c83870cee1afc37782d5050618f42a18596822f008407283c3048e26a423980950062252c09c80c308c2263c03180d9022e07946398acd134619d40c78b6d07f6265a018c02101ca0f0c12389a908e6269c2308095131e018c06c80d10342264c4d581870062045c4d6869504261b84111899a848f030c01080e5078610fc2308095131e012c03180d909be065420481e5129603441e481a1132626ac4d384910a362ccc6728b390a0618b40b785810e7d079601080e50786118404a898f00c603640f28117048e2cca0f2c0950d89047619e899881cb024c17c8095131e007c05b8233012f0bfc4cb4093812a263c025806301b2024c201841f083210844d489a3134a26b40ca807301861a245a086e108ca269c1e2899f135617847684093812a024c566867503ca252c04b8997023a266c11f8139078a03944cf423f9eae3ba44d5418f9292102c19589ac823b252408e8f45031e269204bc1e51296024c56686750d262c4c031821d047e266c04b811c83cb024c34a86e101a20f1c1e48993134a269c214899b023a084c0f2423f80c60fec002c00500bd087612086d9000b001410b4093812a263c010800f12920c244ce83350126027c0ca8187031a04744d489931322266c06880e9129608fc4cb824106720f0c10e8c0f18ee031606289ac867302544c780d908c211cc09c8118843b04744cd80630042003c4a483c30aa2303c10e89ad0d5e17943708b88847f024c162823e866b02544c780d9022a06843ae4309812a263c03180d90042064c65c811508c20f0c2a881a1129604e409883c51326267c4d289ab06b200b4061811d0522266c4cb85e704b215ac5b585f30e3a089c394429184922c5459641a181a20f240d08992823b02544c7804b00c60364010829105720aec15b8997133a26640c98071023a0ab43664291812a263c03180d90036003c05c8683017603544a589930262061c08a8add048f2b340008eb2847f006c00780b9012a263c06c8021003e25240ca8187031a26a44c9899101a22a6c4a580ad045e0f0c11a846108e604e44038b6c831f10144d6832b1345053e04a83a8823b2cd4354811d179617da072cc271355025604a814f135a0af44cd82c7132e08fc164899d058626645fb8095029e26b4163899701ca2644164899d0586266419c81cd00c61aca0a7c095029e266c15d82b7057226744cc8997031e1a9c123855105f617da123c18f0d4e02540a7899b0572265c15d899d056e266412389a105f62aca123c095029e266c07282bb133a02dc01083c315ae0a420c7c0e5132202540a7899b0576267415b899906720ae44cb81cd00c61a120a7c095029e265c0a9c2c507e9053e7a2814f1eae30b44d5414f812a02dc05480e51322018c00d8093032206140c789a91326267456180d1190e0b144d6894b1336265c120814f13ba26820a7c00f018b1b0c4d540958036003c04a8997018a02e405d814f135a054c4d182471326154c4cd83091d9e26aa184c01b001e031405c8247132631dc0a789ad0aa6266c2f2840b017602544cb80e5132201bc1848b48848f053c4d68f45048d0c260a789ad012a195c4cb424781ca26440c28095132e053c4d68657012a265c02680e5132201bc031801b001e031405c80bb0d0e1ba40a789ad08f21732107c0d113ba252a0a9c14f135a104400d800f018a02e405d820f133a02544cb804d01ca2644037806301b2091c4d0830902422b5c1af89a9066a064458e81528613091c4d0814f135a1044184801b001e031405c80bb041e267404a899701ca264403180d900420f0c2a883db0d35091e0a789ad012a265c2ae83de829f0c2400d800f018a02e405d820f133a02544cb804d01ca264403780e700c600844a4840d1346105c123840f0c1e168c1ae899905f204840e68b0f0d4e1aa459886d50d9a09d40a7836e848f003c10782471339105e4a4800f01ce083c4ce840d1346154460783df134110362d082470c1d0f7e184801b001e031405c80bb012a265c072899100c6103476c818513260344334894a87b701340378191165a028c17c869d06be0cd40a9436f8a5e0f7c5c9837113410c260628095132e122c4d5424786120d72062c2ad080602544cb80e51322018c1238191030a26a44c98423083e03444d689a1129615740624247880602ac04a8997009a03944c8806f00c61a1c366868916261ba45a286d7053a26b41238419134215741b78013199e08d4274899b1632))) (q (q (ReplayFast.packedGroup 6 0x26a46b4899b009603444a586a11a11012e06e89ad00c2265c00689a90036012c4c980d11ad2252c120899a809703744d6846f055a026c03089970062268404a898f0096018c06c818700ba2ccc366894b026a2d140c740dd855a026c01889a1012a263c00a811113362694089823501ba264c02e8ba312950376089823501ba04444cd809b00c2265c03180311342157406a82eb191e177c7a086d0822700c44d08061132e1574156809b012a263c0318093030e083c4c941118062268403089970aba0ab404d8095131e018c2748093030e264c068894b1e92269206ec09b00c2265c01889a1012a263c03182ad01ba26b42ae8e79133a0aec4cd8ad31349037604d8061132e02544c7806301b20b24161899d1332064c1808b9881370ab401889a1012a263c23389a708c201844cb800d1352018c04d81871326034408b894b135a09144ee409b812a263c030899705fe00c44d08095131e119c4d38461001a26a403180d9013626b423781170dda2b7204dc09b00c2265c01889a1012a263c02580630aba03743668b450d52087a06ec00d1352006c00780731346106c71e80b8813700344d4800f016e13f2030c0610572266c162899d1ea2018404a898f016e00344d480311342026c23084671922269a04dc0d11296018415c899b1eae02544c782c5133a064c15f899900e202a400689a900c603640078b33012f054409c4061801a26a4030899101d202544c7806301b2006c00f800f12920ab404b809b135a1a7c2378423046602e417c8b41032626743478e3c8137025c4d2800d13520ab401889a1012a263c06c801f01ba252c02e8993013615441d886cf0da62b3433c8111045a0be409b8118822302544c78235014704dc5b6409b81ba252c01889a10036007c11782351842324c04d8c82812f269400689a9055a00c44d08095131e018c00f846108ce269c04b8111014626b406e894b0262264c28980e5134601cc33683a70aa208ba051c095131e025c0888113001a26a415680311342012c03180d908de108c0518acd0685025e4d282ad00c226440748095131e018c06c801f1292025c4a580d11326061c06e89ad0d3e11bc11982f915b9037601889a1012a007c4d582510362266a04bc031134202544c78467134e11844d2800d13520ab403180d9003e037404b81871326053c055800d1352144c00781c2829f118401889a1012a263c23389a7022e26b400d8c830de5045e2118c9081cb106c55d40dd801a26a4010800f00e600044d18b6508360f9c33c84f507d21b845c6409780962b74344867f05f21b4c00382330aa21be2006c061132203a401889a1012a263c00f894908d6025c4cb80e5058a003417c8233045a1a7c11a89ad01ba3d5c4cd8b0704c226544d5894b005604dc30340dd80c22644072800d05f2007c04b8997058a08cc4a480e90d3e2d2c4cc8071135a08b404a898f032a00c44d0806301b9003604b899701ca0b1404a898f032a00c44d0846b00c22644074806301b2007c4a48bd30d2a1b4c1568b4100e201cc006899913460ecc2a882330b4e0c1c30740e5855a267401889a101b202544c7814f032a11ac0318b4108de1ad204bc0e50062268404b89ad0aba02544c7819508d6018c06c82ad0d222d0204bc097133602544c781950062268423580611322018c06c800f057a0ab42378b41022e0be41808993133a03541aa8157037d045e1568095131e065401889a108d6018c06c8198812f02544c7819500622684235806301b23d5c04b894b01a2264c08b89ad08de06660998b32831f06644d341179eae02544c781950062268423580630aba13a404940979eae02544c78063032a2ea2049cc311dae0eca030c031134202544c7804b00c601bc0c680611336024c7ab8551012e2dc44d4409780c2266c08b801b001e3d5c0c780b9012a052c075843f1c79018604b89ad00c2265c04a898f031a018c00782bd055a063c3418ba91295063e04b89ad012a263c0c6806f006226840258063080610742118689134626a4369837108d60eaa049c095131e01844cb82ff006226847a3899b012626747ab8097135a02544c7818d00de00c44d0806301b2003c5a0846108d6119c4d489a708462f8c2d984fb0a2217e2049cf57012e26b40308997012a263c0c6806f006226840258063001e024c3408ac70daa118423584671352269c14e84f50a263d4208bcf57012e26b40308997012a263c01889a105920b0c4ce899906023d1c08b4097855a02544c78061132e0bfc01889a1082a02544c7818d00c601bc02586890da61a1c5898061132e157410f4061855a024c04a898f00c20afc16282b9133226744cd82fd022d018604b89ad00de02544c7818d00c6018401889a1003e08bc06ec3a71349025e0378095131e0634031804b00c2024c0518acd0062268406c801f058e08cc17c8096812700c45554061829600c44d080950036007c0078093058a0ab40c7899b01ba08b417c80eb087e01842018413017238f44d44061812a263c0c6806f00c6036456e8b3b0266018206ec9a5044e024c1568551012a263c0c6806f006226840258063080e0e9c34489ad0da603745c289a8831f0ab404a898f031a01bc01889a100c6007c4d2818f16a62c1c1d38261132a26b4008894a831f01bc04a898f031a018c04982ad0096) (ReplayFast.packedGroup 6 0x265c2ad8005015202ac05d80d30916266c4d28199054a101c06e872f1db1001608d89a11356075c4cb855b003a26b4068899300a2003c0f3800513360af40c789a50172268c203842306e226a41d68aad167100164cb811b135601440078243034202e400289a4834300744d680d10342264a0f3c9ab0bbe0134691899a809b00744d6804d057a0baa0ebc01d135a01344d580d11326014400782c71da6325c48c85930d8226644ca81d70172269413881e70bbe179c17341e781a2264c00e89ad134a108c4d480c300e2046c4d0804f009a2ddc15182e31335075e038811b1342013c4d580bb01a6266c4d282a3050609342038e34823700744d682131336046c4d280d118a6264a0c0cd9b131d046e00e89ad0842014400780b901a2264c00e89ad059226741098590803b26ac028800d003a155c2aa899713422694061840b0bc2046c4ca8037039e00941b5837306f6267c36d89a2823726ac00e85551342155c4cb8551009a046c0548b37045d046e4d5804d003a15442aa89a1134a178420580c30aae265c64b8999055e03444c9800f078e0f244cf89a70a0e10b411d86df08321afc5c7899b049a0a0c16a401d934a00744d3811b134226ac0d8899b0bc2030c06889930796267c03186cb168a26a436e84af03ad00760f3816f023626844d585e10186105402780d1132633dc36e86e1168a0eb41d8837108c2118c23389a31352263c0c0841b003a1a220f3c11b134226ac0d8899b01a6178406184150b8e03444c9800f0ae62e3c0f3899f0796269c67b86dd168a0eb41d8837108c62da44d141e7823626842e385731356003c0d8899b01a62e3c2f080c301a2264c03186cb168a26a436e841b03af3b444d1411b82360ef408d89ab134a17840688993083e26a428281d712760f2428d41d78b8e046c4d589a50bc2075c10780d11326107c4d4850503ce08542df85bb10c224dc0ef828a842b171c2f78661065e24f2107c0d11326107c4d489a50a0a01341de884b1082079e69686651125075e08d89a5135617842e3804d059617cc0eb83bd1095075e16589a5016e26ac1218997077a053a08dc9ab023637cc08d800f01a62e3c79789968237003c08d89970dd6266c0698b8e8237075c00e8051001e034c5ca868313320aec4ce86a50d4e2cc40e6834904e9013615686eb1336098c4ca8261132e07240698235135603444c98051001a003c0f386830806013404e82b305620aac4d289ad133a2664109818f08462f144d089a313520dc428283ad0d9e1b443738b1304360be414b84ed098e1af2026c9ab001e1bac4cd81e70d06100c1308997046a03444c9804d135a084c21189a11352156c0c58ed8809b26ac00786eb1336079c341840304c2265c0268263132a08d406889930aae3344354820f0d9a062c4d48b61083e269408d89a6841f26ac4cb85570b8e01cc0b78c2b1345079e375899b04c2265c11a89ab01a2264c15082bd05760adc4d6899d1332155c0c48f451685068616484e683330a94203855b1eb21b745a286a917cd063e20e81e68303264c007818b030a26a44c8841b184613d206ec0d113260034282850716ae26a2031c407178d00164d08997000a265411b89ad1e921a32002c2a50186100c1a689ad083a108c4d189a9000a1a8476c4005801a003c0c581951326263c068806312963aec36886d3162619e406e800482af26b420e89a3084626a4039804f0186100c0e781d5132a266415181570d0e1adc139415782a230720a7c99b0bce3d5c0a781cf03aa26544cc824d0d75053e20c89a3083e26a421089ad1eae0034119822f046a05440a7868c82a306540cb86b8829f012403982a908062df45b58c7b004e0dcc565412d80b226a420480c3192626540158119084210644d689a31356094c2f0805f16ce19e44cf86e1085a14047734059883e046409689a7083e0154024800f1336053c1e18487131e04e411f867302a202e402c89aa82a3030c16282bf058e26744cc89ad032601c4372414f8186008c1b5837306f6267c4d18405029e08d448c89ad0bca1b6a0a7c373133e00b41bd89a316ce04d62f389aa825b107c1e28473133e3b6c01689a3135604644cd82590bce2d9a08cc00f171e004606a89930286324c4ca802b01aa264c4d280bb001a04646878a95046a00444cc805b135a11fc33c86c7131e1b8459c8bff135104664d580d513260464300898e823302ec649899504a62db4338868b01aa264c17c847f164626644c88363192e07544ce82db0e7101664cd825900b2126405480a5001a25247938361133a0c1c744826d0442307c1eb40bf805602ec05f805f1326092c06a899a82270034007846108ce263c182812c822309041528f57001a003c33986a916da087409c80dd85f2049206cc2411eae158204dc98f03262e1a04ac14916d9018e006800f08c2049a02ec00d001e19ac093404b857208b402589a1045e0db402e406184b626aa02ec55113562694061840716dd012e15c822d060a263c11786330aa2015400689491d2e302c4d689ab04a23d140c0894b004a04dc12d89a5004e030c5a886770cf21bbc3708c170856269c1f483c5133e12544f240318b720a7a006c03113423d1c4d280dd135a11bc156809b012a263c03180d9001a264c0c38198801b00c44d08061132e006c06e89ad001a)) (q (ReplayFast.packedGroup 6 0x1c4c78193003a02ec17e8092801726740058997002601744cf800d00e226640ea8073134600740528ec5132a002400082f9000e263c0c980bb000a252c030899b01ae024c09c80950ce21a2c65c8461078a26845e989a90a26039204ac0051296092c02fc01d0176017a049c115162e33fa030c007131e0074002894b01aa00444c982270262093c381405d8026002400082f9000e263c0c9801d017600144a5805d133603544c98131192a2d9202ec0130012001c4c78193003a017463b8f5080bb0be4003898f000a252c02e868b026e045202ec005129619c412a80d880272694003898f032600144a582f900262cec4cd4013803a00144a58007131e0be406a80111326089c5b9400b800e08441864007803a00144a5800701aa264c0a1809700ba2c8400e8119017600144a5894900c20be431a8093132e004c11a8b0f1332002c15989ad0b46183c67084831341002e049899700ba2c8403082f9002608d45878999003a001c04a81190c6a025c06a8993017600144a58049042e002c37a830f030a2c92009c093132e00144a582450025025e4d28119080e10246cd89a08027024c4cb806105f20174590801d000e03544c989a5017600144a5804900261c0c58786731332025404b899d03120ac437286f5135a101405840978232007400380d513260cf417a8179103612e43f140958126265c02e8b2100c20be45878999003a001c640899519ea2c0c4ce409380c2007400380d50d2d0186007800d0249017600e800701aa264c08c80bb000a252c006800f129219c40308997002218c404989a708e22be404a8b53177a017204ac01d000e03544c980610c02265a049c119003a00144a5800700c2265c00886310ce203544c980bb014a00344a48145017e2d8c06840618ce200144a582450027007400380d5132602ec002894b02862db2003c119000e268424389a908f6269c002894b133601844cb81110dba269420485010501001e4cd8061132e0a94002894b0482046423080070ce21b2459086a10432004c1d74007801a003c09280051296266c030899704820464230801d01760be400389a908ee0252003c2a5000a252c120801d0826024c0c5899318ee163c10e800718121aba049c01d0176024a030c99b001e00341c5812480bb08d45b6401d801a003c03089a101ba007420f89a9032a263c09380dd00c2268400e841f1352065404d898e803b0374002894b001e03144c78195030e26a44c9809700c22684002894b00ba265c06e80c5131e064c4ce800f00ae31c44cc801d0ce22c8460340c5818a0466006800f024d0076002894b003a01744cb82411eae2db204ac095134d031608c899d01ba01844d08057001e026c4c7819513522b0c062409b934a026c03089a100ba265c00e8005129611ec24389a71352140408886dd0501046606e80611342064c0cb818081bb04644cc809b00c2268402b801d00ba265c1528005129609047ab8049001e037436680731346106405c82c3135a046c2a88b14823701744cb865702dd046604d801d00ba265c152800512963d5c02480710d9a0376002894b003a01744cb8241134a19cc06c899f00c226841e2811081b300b42c740c3830e264a04dc9a507ba26a400e805d132e0a947ab80051296090406e80c30136267403089a100ae102c56189ac8187030c03089a108e62694002894b013e01844d0801d00ba265c20289a301b23b6a06ec061134200340078127090e030e1ee89a881271a840494061934a007402e8997054a00144a582411eae101c350866880bb01740a9801c80bb269402a801d059600144a5800f1356096405c805d029e26840d889ad02ae108c20e82331352268c17c81510dc611ac4048ebb000604b202ec9ab00ba0ef44d0405d8aa2100c002894b003a179c00781b1135a108c20e89a913462cfc5a286dd1eb22ce427f81c3132500764cd801d1355014e5de8992803b00144a5801d0aa2037408c801d001e155c2ad89ad13420af4706401d803a00144a5805d00a6263c09b871080bb007402a80531b2a007402a80051296265c029898f026e0bfc383401d800a252c12d801d135a00144a5800f0186046c4cb85730566018405c82ad0576267402e898f03260c047a282908237030c0078b8f077a26844d28005129600344a4811b132a2c1c0e78633183e267c031802d025b1b4c33c858e818700144a580c30233265c08c8c93132a046c4d0812d1349063e57c822e823700144a584691349030e00e89ad000a252c00782b300c22e5405c8999055a0aec352899d164219c406189a1082a19a2061c00512962db402f802d00ba267c1e2813880c30acc002894b08060ab433489a1083e10644d289a91346178465d86fb0322065c0e68991133a266419e8c810392265200ec0051296003c15e89a50172030c2018421083a108c4d089a313522cfc03986d1168a2c4c03080dd137600ac4ca8c93003a265a06ec00512960924129899719262652030c9a5000a252c20e89a30842268459f86d30cf21b445898b4500e6108c4d4840301860af400e89970ad20374030805e81bb00144a5800d129200b401580d1933e2654026c1cf183d0076002894b001e322c39a8f43133900160078051003a26b40028aff0dd6266c15e804d0baa02e2002c11b134226ac068899303ae) (ReplayFast.packedGroup 6 0x126c6bd40d99e6232940908c7c81ab261c1f6898480f326bc4ff4029817a00a403c8b3e81a3005c00f8106818f02a46c940c581fa03dc676403d808200f40bf40c381c6357a05fc4ef0a3502ee61c8e2c816303840ae40a593820fbc51640a38cca31a2050c02304fe0b0c673409f803e0054104409d8b7a1994551409b8cca133a04ccead1b5e0b7c1cf8dea812f174c5f44095871214f2049c2f318b207fc090802480e717f4223406f8a620f042b7405f99ba017c25584ad11e9018e3fa8f1080c3097c63f405f99ba248466e84a911f9017602e8a8b0bc6296202ec5e10bca298202dc91509ca24aa02cc9171259014e02987d50f72126c3e2405380a638843d84053894e1eba025c04b13de04dc4b7404b828604cc4b04049816608ba018c055009900b64af895a8057185c32a4027872a250200ec1ab09f5004e2dc82790b5d00463268e46801f1714736400d91fe1962005c609061d00261648c84800f0d2c3ca40058bba10742d740038c660c42000c007131e00243a2800905f2004c4cb800b000e263c002894b0006264c0988001003a02ec006800f00222c1c4ca802b16ea016c4cc86710d1600b406d8b908023001400180d700390026003898f000a252c00189930262000400e80bb001a003c004899b05460a9c4cc899d13563ba40168671177e2642004c013132e0004003898f003a0294002894b001a25240088031133a009c4cc8b75055e26544d681cf04ba15a400440278062267400989970016001c4c780051296000c4c98131003a02ec006800f03aa00b44c88bb7004e00ac4ca825d051a3b0a018c01d134a004c4cb800b000e263c002894b0006264c09880010142027405d82b50dfa26b402d8671021e1c9a016c33d02c1004e000801d0152003c15882ab133a26640098f1b1321004e003898f003a002c002894b0006264c09880bb018d002e0028c288007000400e8005129603544cd82a5054e265c4ce80130006092c00589948027000400e80d513360a9c4ce82a313320aa44d682a5132e028404e8007131e00144a58013134200b43388ee508c2044c23589a7022e26a2016c01d000a252c003898f0176028a009c001054e26741518999055226b4152899701420274003898f003a02ec0558005129600344a4856b153a0c1c703813708c2300c77286708003000404f8007131e007405d8005129626946c38f47134200144a58409081626a44d6856b00b1002e00e80a9039e08d41178633014a00144a5800d1292307c12a899f0096266a000c01d014a00144a5800d1292002c0098997000208d4001830704aa093c4cd8995039e0026026804b133d000e11a800512962c242ac4001800e263c002894b026e001c4c780030186000c04986710d921ac4003898f032a26a40c689910016004c4cb800100a6266c0048307005a2684024899504e626640ea80310e71012600e8c77000e263c05480a5000a252c0068949039e01344cf806306da3afc2a883ab134e08bc2308c21022e26b2016c01d18ee001c4c78195135206344c880051296252402c8a9b0159002600e8c77035e000c04986790dc219dc37786710d62001c4c7818d132206540058013132e0004029899b0152003c5a589990012265466f85511356179c7ac8c170a1500260e58b588007002c00989970002014c4cd8007131e007405d8005129601245948027000600b40158add133e265417c80728003001c4c7801d017602a4002894b001e01c40378099000200244cc899100b60cf4338868b17020452009c007131e3cbc0098995039201743388b2105fe085a02ec013132a00144a5802b1e5e017a009c0051296001c4c7813700ba266c797800b000e263c00e80a9000a252c0078061002606340ca8187132226a44c98c77012619c433c8b210dc202544d08f49135a2e1417c835b161e047204ac01d000e263c0c3899318ee06544d4818d13223cbc05580a5000a252c0068949153602544cf813503c902560228373004a071c5648219090a15445e64093803a02ec002856680273cbc009801c80c3001c4c7801d017600144a5807100de02644cc8991136e1ab202ec007131e007405d8005129603544c981871751014e003898f003a03544c98187002702ec002894b00922c32005c007131e007405d8005129626740c98013133603544c981310016265c1fd85768017001c4c7800512960074009899b01aa264c098800b133a02ec58389950056014c595805b001208c2029c00512962c1c4ca802b003a001c4c780d5132604c44d281930176012411a8ee11332310c3398b508027002c002894b0026092c120805d132a073c4cb4013803a02ec002894b0092001c4c7899d0326004c36686a90dea19c4029899706020872029c00b000e263c4ce8193000a252c024801d0176004c37a867100a6267c030802700562654039c1cf003a02a40528005129600341198551004a3a2c1b989a313422d1c4d54061800e263c4ce8193000a252c024801d0176004c59e4053800a252c01680528027002c4ce8007131e00740528005129600340388073000200244cc89a3002626540e88ec5133e017402986710d1604dc28f405d803a02a4002894b046a0904116899680a7007405d80051296003400780d900b631dc0294013933a00144a58007131e04dc002894b0012))))) (q (q (q (ReplayFast.packedGroup 6 0xc4a203c2270c660c4c6a98405834e100e09383fb81be0bd21edc3db07d60eca1edc40307f60f6a201c58d07de0fee32782c38c660bd400d82f3044e0b0c187831303263a0a1fac52f07510fbe198876887d7160479543e985e607e475586170c66089c1898187055a0d3c605892e87bf048417343dd81be05921edc32f108d0ece19887d88763089c1d483af9cf63a121d6c34916990ea61138dee874f194c22b439f887a0d321c5c2f5070303840834119856e04621b8c3e300210dbe33285bd1b0103ce25880f286db199426985208057134c01543658bb2176c05c435f8bb2332420c8c2486bb0d0c17b4359870e151206ac079026e03544a883eb07e2253a067c2210049023e067808e80bf01dc4de405180a2017a10dc051043505be028816e84630144118421380a2084a0bfc05102fd046e028811a86ab01446c6409380a2024a061c05101850d3e0288cec869b014471940c580a2031206cc05101b102ee02880ba812f014404b434380a2307a19ec0511d890026028800885bf014416f433980a2180a19ac0511a75032e02880ca86570144299431580a2315a184c0511ad102660288098860f014474c430580a23a2a180c0511ced0be60288e0285df014468042eb80a23982173c0511c510b8e0288cee85b701441cf42d780a232aa16ac05114890b4e02882d6858b014462042c380a22f3a15fc05115850aee0288ac48573014455440b980a202e2012c05100490ade0288a96856b185c04e402b8b8a00aa159c61718d10ac630782af80a22ec2156c0511c9104661c981188557014407e8e72854f08a472542a381be049a06ac0d5129905e64b1814313e102be09b813312e1015e046817880a302bc02b805105460a9c198832d064a1c7c39082f30d46076c0fd87430e8214947578542854f02bc1518717065e0c9c380870505e61a8c0ed81fb0e221cf438742a385460c7c198870685471cac18e8716815f335c37b86450e1a02bc391831d0e150a8652389f4853f134428c429d8c9616a214bc4d11e2d0a461cd84c115c2192c3268c6c8517182430584c115b10a0e29681cf0a91006e010801b05ea2f3c17941dd83ba194212fc5e10bce297a123c883048e223a124c363143d082e1dc83cc814b02945174205859a0b4c43441318b7e3482030c4bd09a2117a02fcdff1ded014e02f8052809b0184098803704be2c7c0548593009a3c8c0e78051040a0bd406f82731c4a0092030c131006e097c58f80a90b2618cc5da8ad5009a018418886431606192c653824d173d081601b820b0a4e081203ec381187101e64d78079051626c2030c283026200dc12f8b1f0152164c3198051062201842938ced01c22fc2030c03704be2c7c09880a90b2618cc05580a700c2013479181cf00a2081430782f501d22a5c01a80c3020e0ee41c08177079a15bc03e81611c7a13141248d2d14110a0e098803704be2c7c05485930c662ed4030804d1e46073c02882830ad6158c1e682050d3e2a5c17a8e670186041c56f84c485170fc45014283826200dc12f8b1f0152164c3198cc7026200dc12f8b1f0152164c319804d1e46073c2b283b9040a00d417a40c98b8a0712026c03704be2c7c0548593009a0f2c55c82f510350136098803704be2c7c05485930c663c8c028804d0a5e399a038c0c900e10a0624e84a7106909de197874684eb213c168880a84e7037c035812684e32d5417a426186ce29920cfc521033e146212cc451158109561938ddc84a71f8419288a084a32a6449f892709362442127c24f12fe17944c6424f8bc2178c4bd424d84f22eea125c1f305ed05a61b1834706c205a44ec42499ae214720cbc49d10ad01ee0cb867d00f5091e2758884848b18545fa403580a200d477f403980720e92121c8691a52219a120c46d124d08fe11f82410f4a12743cd4241893e12ac462423f8f3222c425288bc8477102c5be42379512178c52b42318c1e0bd40718c1e80e301c415186cc845b10ec0824085887602120ecc2770a6e0762111c6231ad9087e2548ea8843b0e5c0c8421b804a14dc658414d829a0d3a10cc4f11e6508464ac8210842f0534177421586921fba109c1e903ea009207ac63516223162079c437099903be07a80f301e203bc44040f58f721d5407a8792842321c419287a6841f38bc44c41e783ce28642f18a3083cf179c2f08a2083cb24fc254891083af33340eb83310fd9075e1928ccc83ab07543b6832510310756191832d0f2102160428104839b1f4c0db8752839724fc0db88048393383c44d41c7838e20541928768838f0cb4191878c8363193c0d0c7db064a22720ccc6151b55065e2038bea80df18c403741938c623b3202ac0551d7906462da8bfa831f10dc779418d95ea23520c5c5b31ce906262118314830f00545e041858c2e32ba0c0cc5b104505fe2d485af0842345a0b7c04115d501f619e80a701523a345d280e100f905b62698afc82bb19946cf41578c3a33aa0a9c22f192614b42a4415187ae2f341ea414f86c217aa0a2c3bf0c6210dc246413989a230f204dc615013504d60788cb2822b045454a833e8263097c76f412d80ee0a2a08ec5af0b520b0c2ee411b9e0e17e208cc4d708ad045e1888313058a063a08ac2c50465044e0d9816c822312fc323410f8b6e2a9a072c5b50a9d03762808d4681b7) (q (ReplayFast.packedGroup 6 0x24400a85291a1a0804183835302fe01a41318267812e17ca100cd0d0b7602640108daf043a39f41f380b70ba209fc75b411b80060074075c5bb0132008400a8daf0c6a03aa078c6130a5239ba075c6130a520cd2048c01d000607dc31e8003003a30fc07580030b76007404c821d0c72131400a8091038203c413381d681e318e426281d702360e1c1938e4d089a3c740788786823716ec2a38dc107ae182475040eb8006007461f80030b76007404c8121021218e402f843f01d6046c0ac86350c76316418983470cbe19742e384df1b1e17cc69983bb171d046e62c80f5164d017e001801d007f184c319852707610076001801d007e3ac41cd8bef1b82080c02f403f97de000c686819107220c045f782f517de000c686820304020874048801d0a5207c417c819105b6038427981c10c72131401f811b08360c664e68a1302ce28ca0bfc15107aa02ac0bf4297992e24642d5428381560542133cbd707b9046e19887470b0a1d4202fc5bb0236017a0b2c2db05be151a097c121022d00fe0318585025e00fc2568760825f129c715400b8a5a08bc005403f920e1614416401d800616ec6538df107222fbc18086330c72000c10e85bb194e37c45f7839105723be41338dad007e007426280530382149c31986131bda399c07380e9025e059413b4267878e013418c41b78ffa06cc0db87d082370fec16f405f8c120c4c18882831d01007629386330c2637b4737803104ce0c4a001c11b003a11a4001401d823600742be80031bc61102001c11b00be106400184d10cca0a5c25e819f1aca0d542d98d2088e735f43df43db87b63c1447b411b8662046a184ce450612146208dc11b0c9e1ecc31e8dfb13aa1f22238c74f0f5201dc3bb446f807e00cc1eb442d88e623e425287b4823715f4001805f003a046c237842d0afa0ad42388473895612743e0447186621eac6bd87c0823715f400e842d00be12dc00e857d0006017c08d863d06621eac1c48cdb0f9511be2be844088db01341e944679db6371216ec4ad09421f0202fc05f1c46119c02f846900be0b7471c83310f7e35dc3a742dd88ce32c402f8419064e355c17982f503f203ec157429985ba0a62234c3271bc6355a233c05f1c46017c62f44658a6a0142231c7cf094e1eca02fc57d003a11442be8419003a118c31e805e88630e3c177405f866210c42598bed0f560c9c3c782f31d56378c0fc877903821d4404881b700bd118e19887b5064e1e3c6fe87ca88b30d1c627445186621f42220c3271b6d10c671b87c0885b0cc43da417f9db605fa215cd9d0cb5106600e8419003a15f42c5842986621daa20cc3310831107e0118019041110663b485850fad0fa66d88928854f16cc2e785ee803b0fa400e80030832040c07d834f0b9e0a9a20dc3310f75106617a83e886bf0fbc17a42a7854e0d7a208c6531a5d0d7e30a82b71865062630d8c9e815b01341e8406587721104056403990561284416401d8c66000c1af8039003a13cc032401d877e18cc001801d0b9e15ba00ec01d00ca062431980030c1a181429885630be60fa420881ab05e60bd4169809f02dd1046032841118b1007603280390832007473284fa883318cc1df892f062610461df812108ee35cc1a74065807218e403284c50006062431983e90c2e106c1148419083e10a479083d5079a35cc0268b1f01a6104455b8ac105ed10a630b8633000615bc2f983b91c62320417b8e67006a009402183d68847399c17a441f9e0238c220dc0030c66255a20cc5650ac60f546b98ba30be5105e1a8835301711046324869e80cb000c0c4863306be0efc6998bef0c2e38940328229004a104434f8a9f1e7d01961df8d330ae624bc2eb860d069e25dc05c806507a20116022804305ed10461df852f1aa100e600185cf0071103e17a8e671e7d0b5600c82d4880f0bd469a8f3e862b0f546b98b1e8073000c0c48d370b7e0fa401c82f51c2e0bca01cc0031a6e18cc0c480390be616fc5ae83e908060c4a01cc3bf096e0f541e683151ae6046c01c8ba7073d0fbe081840e87d306245f743bd8c1a159424b436f833a0c421b6c2ab05e90cae77884588183030428c411b8cca16f40ae811b06d90b0e329864d0be1099e3068483125d062600182c3044e35741de85d704ce062405c8355080d0626278818884cf0ea43068227077a0efc699897706560d540338267008a0f42161c0030586089c1f483bd064e0dbc1f7840b88161e14252887688171274255878686df0c9c00182c307d2089c1de83ef1c9a18cc19880030c721e343c384311af21e0c187834706dd102616e813087df199409c8bab052d0ef62ea83bd0ae50b0e19382c307d23782161c32705860fa46f242c3864e089c27284a10662102c16183e91a621d22161c2c30f110d7e2d9835e8007102400185870afa0fba204c0030b16161c1d983f5000615f42c383ef0812000c2c3858b076510261988327044e18cc001858708121e420afc0e102bd102e319840a87df0cc43ee43b386621db2001c3b30b023cac001858d07ea0fba001c0030765103e07d802487d70d3c497400380060faa206c4311d4d101e03489b887b7129424e87b28007000c19887be80070f6c203858d107a386c41e84eb00063534574834106922092205c4eb061e0d1c5744407880e193a204c30f080a) (ReplayFast.packedGroup 6 0x4cc51446758cea050c099895c8ceb27a409b896886330c643a5467394221d2a1c9c021020e0bd21b8c7db063e1e7a122c39306e209120c5c5b3031616a2338c62b09e6012c31e80ae814f02cc05382e88cdb3a3c35583408cd70cc418e87f0836f0d5c0e080071456073469481b68cd313cc3dd8a788caf016465088cb118e2a4c461465193fa04cc51546498f9a1ee43ed8e050f59191e6d28446826b21a409a87e0801b395c006463d87d2016231dc3650ae5141e64085068a3f09fc28f46218f4a152c650460792221f844028ea9126904d64788911026a2012280c42d0a65090628082408c0b390432e42419222090446b46038aee121a10bc7550f9a1e9410b87a68c030f8c5fe44ed89da24fa2fec4b3071e0edc1e945b18a6a16c2276c90b11ca24e4276893c8be314cc2f885f79a361f6a2f8c5331a3624c449c8a0b121917be1e5826a8bcf22f44648ca31199179634f836500d209aa236c3b9156e11b42ba45d784d615b41e945d58fbe243c254893c83cb07943f045cd8b3234a42e2c8030fbe243c75489328b33251c49a8223127d165e1c489108337066c4838ea51201164e0d187e08b231934325866f07961002154c2a90ab915ae5a787c088ff11fc3f089350ad624fa2c2cca90b0914ce49989d5121d0bee3078e7108ea163c17d857b0a661f6a2c7c9330fbe15ac49e458d8f9e15ec3e843e987d2016c2bd891287d3016c2bd83e88b17016402587c3169e1f4a2c2c545015e1f6a10fc805122224d43f0821f127d16061dc837f1bd111ae5038a35150a379c546846b02661ef22becedb06ea0f322bbc5810b0e1f5c19088ce8ad7138c02544f58c2e054c27f84f48acf2ecc17a42b3868205dc15945658a5e15722b1c6310a5e3ca42ba45618b6617e22aecd39073e00922acc9e513c627820ccc52f0331155e3dd8a8c8017149c0054553969e1f12263c4c70b3215ca2a7ca350266281a2a6cec707cd0fe61fc88af01aa1e922a5c7c509d61f322a4c0af0a660bee17d89750aaa25e2299c0af028604dc4f5855b13cd0a961528bdc8a5b33c4282451f800a16aa289cb4f0ecd141e28284f7000a14d45654505855e16aa17dc557131105e60bc82ff05f627e20bcc72d149502be05781788a07008400c81068a03249c2758934846f08dc5478a5d0bca2a1a02cc917123e13ac02c44ff85e60bd40208ab4887f0efc318849305e60bd421f8f3c89eb159418944ed8af6133e2928094893b187c24e44a789be368a24ec49d0c7d11ee23d8877094221e2058c3451ade02c219dc061067607bc17b43ed8f0a129c3c5430581fe03e416f400f86060c14007419b916a22e411188b2825707ec4224057825627cc76a80a70336015a1dec61718a90e866c584ce822f153408b83a0855318241de425986ee096205dc617017508ee154823a80530fb401444e98cca305219cc4b7067110b62168eea847b08f437844e79ad61d3c0dc87fa899f276c3f444c7870a182c2ba44bf956e010e02183a485cf10ec21c82e688070cec626434d8c2e10dc64d818f01f60d320d3c633044e0c3c18981a7097e100a173c2e705ed12fe31982270626389c09082ac89630ddc1e8448d8c7e17f4310848c895f0c7c11f4495863e0f72246c2f305ea076c0768859088e22da19dc39d071e0fbc15b833a84bf10e41f7423784be08da245ce39123512261c6830085db0a54176447f88fe0c84243c8510fb105162598144832f065c47d84ab0f850f761ee84a7095a1e62242c2d1025911fe00188d10afa234a23dc4a7093a221223cc3c31c11116e259845a835b0d5c0e081ac88bf0e74020845e88ef0bcc0f7836c88d3244c1f4446786820cfc0aa827b0171118e6e888b2884707bc179441b85c201a420ccf2704d50fee1708c6487bb1e7425588b480b7016c271891c87630b6c398433380c615f419943a78afa22aa1c8c003063e0cc465a43538b7a2fb426b839508ce347a19acedb1b850cce4828462821b043417a430185e607ac1b642b98356069c247428185e60bd404f8f3c84630c7c43d422f86621e7a100c1cf045d07f605582e883db0af413541539cce041a02fc06704d1007603185810345000e001805f0039047e1cd84bd189a054c21c843b02c90076193811f000634340fd801d0b0207b401f887c83db07f400e8581000606441c3811f1a1a07ec19381ed1e3a222200ec00303220e1c08f8d0d03f6007419381ed10fe3c7444541fd800600fc08f41ed800603c408f41a39e1e242425687b681e318d430985b51a1a06440788daf068505fe29383a882cb07f40f68024823f00740bf8165003a047c0bfc0030b6a000c5f7863312d607c430985270462151a0b2c58d0b0a0ccc3ee41538a96153c30683a6823f0cc408f41178a5614b41f7400b8c121834309811701be049c05981a70015047e3b585810ed9046e26283d6812313140a84039850200e200ec003012230fc001801d0b76024404c8d210cca03c41708d37188a184c2948d0d0ba2025c12e811f075e0c340d180090356294c65681088123000c2dd80911a1a2fbc0f8820302ca000c2dd801d1a4219945af815305ea037c18683471b01024600185bb17de184c65386331be2149c1c8842305710076001801d00bf0e6c0c8401d800600740fb86390236131402f801d000616ec6d780990042))) (q (q (ReplayFast.packedGroup 6 0xd40af82f507020d041a3816902b618643dd865c82d307ec17a834703f2076c3228617033605a430b819b0475057e17a82f303f20f4c01a801d0c8a07cc0f586170336057c003867f000e1eec573419b8c5604362978152806b00d400e864505e607e40fd81db07a6185c08682f50d0619b40768503070202d46e783410786066c33085b318d22dfc24c86610c8a070426e8b2f1c12098c1c3804b089a23ca0cdc3470c8a066c57681698c32068c32e81690a4a016a152c54f0c7a28cc133c1331409066e1a382f50932191407681a302d217fc2928447033508ee32281530a4605a40d1c8bf08d219720b4c53f0c7a05a2086c2f5006a007432282f303e607ac1e9810d02bf056c33085b30c1217d413f85ab0ba2057c1aa8560821b191476a835703f607cc0f581db03820434576802d15621824026864b0a3e02cc05b84fb023a0f6432b86771152346c455410d86ae191476a81c103b6126408684f30ced05a632e86250c4e188c460410d842a22a445585250a7e15ec2fe4035803a0bcc0fc83d30c56185c2978168803b0bcc0fc81fb03e607ac0ed83d30c2e00d417a86830cda041c58583810306373c0718341068a0d1c137801d021a068c24c80530922186424a81cd8faa35b43e641a3868e079c3ef877d0e2a1d543ea87190c460da428782870476196a086c1c10aca131402987bb0631007601a83d305e607e417a838106820d1c00e83450d06373c33681fb03d6070430b810d022a068c0168263039a17cc2e3826719121752133c4ab1c3e0f720e6c1c1020e038c2a781cd07220bfa0e6c4910c3210aa0d1c1f9020e038c0f98b0b098a068c13183c90be6125c2e381ad8c32196a0d1c1c1015e07ec1c884c50c2e3ce42c78549078a3ca42d3831d07f104362b285cf098a3a7c0164035803a0bcc1e981f9034600d427f810d00d2098c0d68266821b0f4c17981f303f600741ab81a3006a001c15284df03f2070416c82e1021a07340298283011219ca0e6c1f903f60732152c2a5092a2b9c3d242e187a60bcc0fc803509fe068c0d642d987a60bcc0fd81f9006a13fc0d1801d093213140d682a509be073617a81cd020d0a960f387130f49079e1c88ca8839b073416c8418839b0b841aa8097077610941e883e1174d06b60e6838b03590736003811389be063201ac1a305e60d5c00e81fb07a6070420881cb04c613fc3288035144e0ccc2ea85f30b8e322201ac357003a07041e982f303e607ec0d1841103d607e40e5826309fe01a42f982f5020e038404b850301da070420883570cf217cc1e584c50ca219bc30b81ad08ea00d42b085a10b220e44089866a839713fc33a41a3803a0bcc0f981eb1c620b6413f415985e607e40f5868e803b0bcc0fc81fb03e60f4c00e82f50d0619b408380b3016a05646e78b0b014e038c1a08347039a1a542ee81a30396079c2c98d290d11079e0e0856d046e0e443f041cb89321a3433f41a3890e072c0f380638d26018c69481a283cf08dc19886908397070424c83c9054a0e440f384e7039606cc78441e783ce1a42152c4970c3218fc2e641cd803a0bcc0fc83d305ea041c341815906820d1c0f980a7161619b40fd81eb0382185c11a85510aca14bc262805302a6121c2b1804d0ada0a9427381cd0b0e154e2a987d4854b283450b89ed054a286a2b6ca35139e1a1c50a456384d615b41ea448780a613140e0802d009a0cc417fc1b7036619aa0dbca1713da0bfc4668b4f1189049649f8b4f124d007617981fb003a0dc409281b7090e1f7c2bd87e0890f161c243412587a600740038357024a158c21f80530cd1158e1e982f30a5e07e430b84c50c6205a60a982f4824b0f4c27f401d85e607cc1ab83d303f207ac0e0812504c6158c0b484ff08221944513801d0d27175469481e482d30d5c0e084c5079205a420886510cf20bd40618331031a137c24b86190cb61784348c31d11ad05a6337835703823a3c67981688ac70bcc131835703820f4c2b184ff087e014c513456385e601341e986170ac61312092c35705e607ec0f981c107a61a4c3488695024a02bc1d386748d2b02cc05384188d2713fc016469185e607e40f583d3098a1a3e30b85648d1b0c7c2e6468980c61f7a0b4c169136a19aa0b4c1c102d208522fec8db081a0c7445d415f9daa057c27981ac8b03161c118444f9a5214ca208c33111590f4e17981eb03f20f4c201c2b708050f4e17981f903d6113c3448b7f07a6098c17a83ef056e0e3c2088456850b293c52a828513950e9e45483a711590f4e17a861707de0adc1c785fd0b020f4a344c44f05e607e40f58617098212cc17a82b701f61a2413185f30d170abc2e78de8898f28dc1b38a6088e307042738471137d113e17981f903d6185c22782f501f60fbc15b838f08ae193455882af079a183c1db83b90c6d114e1db83cc889f0bcc0fc81eb0c2e1304259866705ea03ec227845508a61a241e4804d0caa0fbc157860f098e18da344c4b305ea115422784c105e607ac30b83ef0b020f42343c1670e951a163f087d50f8a217c284468385ea0e046354125830e0492340c1331445029603c8133014919fe3d18d290f4119f642a82d111ad05260a489f9026e26020a4c13b02922572089c113138a19f2089c8d90226238a33eca0f138519e64fb8133144919de328863d13f6) (ReplayFast.packedGroup 6 0x25c0aa83450b4a06b40108eab05e6007400482f50b9e174c20d809702aa0d142d285d108ce0d1c0ce85c7060214d407b80ed03f2378c30b808d02fa193403680bd06e60ddc15c868a817b044c2b0406d893213141db8e6b070e2c042268e6880af02bc3244009803a008417a866d0c2e199c02b802f1ca60d1c30b8667021e0c0429a82f303f207ec0f58de30bb20ee42ae84c500a611b42b484f3001211ac0e1868511fe099c0db405786820cfc0bb859b0ca900be5e882c91ac1008600e830100ae00740178d8f003200840118ce70b661414755808d04fe3a4405982c300d900be02b8ce7005d01ee02c8d2900b501c66a180bc805f00bc1bf801d00ae01c403d40c783b614fa03dc0190042008c03d40a98152106205ec3751bc60e0c2b98d510ade0bcc262804d04ba175a017c0190042008c02b801d0a6a00bc03dc5a90b62194c2dc827f015202cc046806d82c23562027cde30a6a17bc73584c4805f14d402b811d1a8619142be801d00ae14d408e8d4316f2191427983750396378c00c802106ae058c24c8129009e07cc12585b901da141454a8265051e01b4017863d14ea29fc51f8a4d0bc2031c11e406d828222943148006809f13cc1ab816300660bd4076807b005e18f45358a7514ce29fc4e485550bc20fc4476402f89e62a045368a7714d2272c53e89fd009e105403680bd005e016c02c81950cf6172c37a411d86ea0f3424c801d06ea072c02b811d1bc60f646fd81e7115a13b42f386270337113c6b68934823b0dd46f185351aa213141054057803a0c0400e805700e2008c1bf8c75023a062c0f98d54823b015c0118c75003a066c1bf807108420ee427b811d04d6192c1e48ab0839707ec072419b80ae185c1db83b90c6e302a038c37b0601015e00e805700e2066a0d6c38d1e59066e24483ff016f0c0429a80a181421802038c01d00ae0f8c18040578b8e00740388057016e2dfc0ad84990c16182431682f501da04041808385070e07b40d640b780ae30fc038801d1bc6072c02283a5174e008c1bb837905e607cc10a819b07962ac432580b6842b185c31582e283db050422488a483970bcc17a81eb03f203dc157815f0c16190c3258eab030702b42ba80b7823a02dc28f40ab815202ac2ee40579d56007402b807105e607ac18081798a6a062a0afc3850601015e00e81831bc601c42e383d500ce00cc1e6838705e6076c0fd804d174e0e941bb805700a6229c0d68e5a80af0d5c02b815f14de29cc53d8b9b138d057e1d381ec80af00746f183570326015c17a817901da072c198815e83fb0af417441ed8a8a22a20c1c01d06023aac0c141cb889a22f20e1c581029a0c8411741439306050c515418380e200746f184c5087a060c1e585350709060e038818300460f441bc818a830701c400e81830a6a378c2628e6b0796066e0cd82c703d9066e2ee81fd0831060e00c8021003a185c6f1839f098901c6755801d06020dd46f1861705ea03b465e8071079a18642e384990cb601ee0a08d7d114901c630b85a1003a0c0465e82f303f60dd46f1819b079a18c423080230b4a0dd41b5847508fa070c2e98233046a0f44034803304c6177c1ec8357012e060c03d83a70722179c65082a1009e104c1d586d1168a1bbc2ca855b148629240388a4080f70d5c10a8a6d14d229dc4e5828500f5070e20e85c70bba13dc05480b30386072c1ab8d19042b1044003419b86ea066a0e5c3a70cbd068e1308a3a833718b465f4189889a23cc32e41878b66173c69b415191ba2514731894282830d241a588a2818f13cc29d863d14cd00761e9801d0dee031c17982f50cda3aac0ed81f907021a0c1a08345016a373c1a3819d04de05440c381410fc22a443be41418dee0bcc0fd81db1d56146c24c84b7031208c40a0848c83131dec42c8776830f3aac17982f504de06741a380ed0662061a0a0c1410bc60a1a0c3c51b0dee12dc120849903b6061c0a0844f009a0f2461a418780962c6c0a082870bc602ba0a8c2f303f20bd4281810703f6199415a85b3030e0a9c5d38478818f007437b8eab018d05362c08370818f054406387a70f4a1d540a687cc818f0544003801d018e16cc0c48d3682a30bcc0fd83d3003a031c179819b026e19941ab8617014616cc15385611a6e098c2e881510a2a072c1d380ae83370f4c00e80c7030f0bcc25b81f90cca185c1c98561013a0e94089c26307ad031e00e83d305e6076c0fd80c70226001c10b84af02bf08c442c83708227001c25b84ff087e044c0a4c7e11a521f7a089c31f0cfd031e17981fb022604dc1e981db02be0d5c063814904c601340c3831d047d061e1ab817914a20cc433e40c787a60bcc08981db03f6057c24c80c7066201341e481410b8e15cc0c38d29124a200c206890e830f249c488840d100904de0c38128818f0bcc0ed81fb02260f4c00e81eb02be0d5c1988617039606bc6b280c70ace145c28a827f155e10645e1852f026e04d20a0ce410cb504de720865b0b8e093c63c8141026e140c4e9415f842a22a4456815f02d30d2c11f415f90b217f2089c3d305e607ec0ed801d096e13fc21f815f06ae12dc0a4866f087e0d5c25b81490226123c0b483c7006a23a20b4c4b7091e2af41dd811d0c96194c28c415f915222ac1d3871a806b16dc0e2401d87a60bcc0fc801d0c8a)) (q (ReplayFast.packedGroup 6 0x88415b40d58c3a187c19887c0817f02e400340bd8b9237e205cc003195100261ca800881530fbc2db8244814f06cc0dc87fe814b199425e84d1009d02362ea85c480f7021c1c680c880f30b443ba4071871e0fba036c1970ee9016e3ed890d12623aa440040598c2e0d7202ace091db62e4c011837f0315013e0cf81bf0a4100ce25b8b9c805f040c201401d997a0092004c2e708b9001e30b801d0012135405180068043302c5658e06800f001c30b801d0602002437b8021006618dc55b8cbd18160bcc17a8e5903f207ec7558de300de00bc1e6849900aa013c3018ca880ab0d040ba814b0cda015433c865111ce01e44e2868080ab0154473807907220bf46de88c509d6016a02ac0a500aa0cc438988ae805f394c017808d0179015619888e11b7900ce003801d0012008417a866d1cb20c0425b83b7091e02fc019404f82920d2c3d240339b9e137c37b83d500d202e413d833f068e0632014c54f0276051c4f8400780121bdc00e82f50042001c08082f303f603b40ed802902a200cc2168d1b0ee900ce0278d1b0a65001e00e8301003a0bd408082f303f207ec75580210012135430b843d0a6a183c30c84b7076e01bc0198055091e137c003865c80ab3a3c2b3817c800f22b41d38141000e12ac31f403385da023401980a8805312bc0f34021803a002401482f51cb2378c71f815905e607e4755830109aa008402c8ce7077215cc036804d04ba0d0419f814b02aa05d41e880d706ea015421284df00b636f4302405b886a132a02cc159001238fc00e802905e63aac17a8e59060200840fc84d500b201bc02d83b900d9016e2ec8ed5068205540ba836509fa01a406b867504ba188202cc5d91daa39640ed834706820cfc0aa817504de0d9427e806901ae0b2c12e80591942012c3d24059850e2c6a010c01d00520c0400482f505e607e461f8eab1c7e056402d802119ce0ee472c8573009a3c3430d8ed509aa01b433a80588043016c01482f303f230fc00e8eab06020bd40048e3f02b2185c010837d181d008676a85d90bb60b142a884d500de01b41a0802102aa01a41b2406f871a16dc1f18f2c8043058c1a0833f0cea05d42d2814d004101b67298dbf011a356a02dc01d0012378c71f815902d2186c61f833100b3053431f4029803a00a4180404f922235f44934029877214c400e82f50202056475582f3187e04dc0f58357001238fc26a8617009e013413185750ae6182c30c85c70bb2176c162827f0c0200cc0be85e5034a0164014823f063a328418f854a80b3126432d88ad1152160431f404f803a3aac004804f037606f431d836507a22a941ba85b0809f002400e82f501ee3aac17984d50c2e013c552805916f216c202cc4b10d3d013e1358573057a029c67d8e9480530d5c5134021930629c45368a770052272a004c01d0c2e0c0429a8009009e16cc2d48cbd00b200846c1863680af1ec44e887c68043008417981eb003a378c18082f50cda3aac29a800919ce013c2d985a903f203dc28283e500b2045430b8ce906f609bc0fd81db00da123c24c8d8f08ce023416b8b4b02fa0b0c165826300b6015c79b831f050e1df202bcca900ad016e2a480af0722163a02cc37b00e1013e00e802106023aac0048ce705e607e40fd81eb05ea378c027805900de045402d8e531b6a02342be85b105ae02f202dc4f319ce14d4336834100b605cc1528053156215f414e406f809e00746f180591572014c755800900de0d1c7298c0d046e08c4092406f809e00740108de300b20c0400482f305ea0d040b983b91572014c2b9825d144d01660278021003a3aac180800919ce14d417981f903d6378c30b84c500b204540378e53011a3034135807b033a3b7203dc34700f602f629a85b10b522d2c764407b80f632f430c865c80df008417981eb003a0c0429a800919ce378c02784c500b2045417a866d03f6185c1a0817300b601bc1e48671181501be2798de3098a0c0417981fb00de01a423383e5084901be30b83d10ce22ada02dc4f30f7632843cd87990f2e1e7c06d879c80b30ee46a1404f80420bd400e866d0602013c02c8db519320edc2474059809e185c010801d06023aac29a843d0c1e18640368de3001201bc17a866d06820cfc0b9827b00b20edc24a848f0baa079426f8d4480b30edc2478ad105d2289a027c617003a0c0429a843d0c1e18646f1800919ce0bcc037806d03f60bd40768499009e0d1c02d839100b1013e0108617003a0c0429a8f2900da10f4333800905e607ac037811503f60bd433681db06820cfc0bb817304f619542cf804f070a33e41c384990b0a3ca4307847508fe15dc17d406d887a368202dc63f00b3066c2764009803a00841808eab0a6a0bd433680ed05e607e46f186170012191402c85cf0b66174c3308e1316fe056c633841b0566330c305861902ee0d1c1a285a50932016c1c3818880b712641c283c90cba1eec47980d513aa18a446f40598012191400e802106023aac29a82f50cda03b417981fb03d6076c6f1806d022a02ac01781fd06820cfc23381730b4a0ed402c838709e6287431e854508d10166322802f0b8e0f340af8499085e13cc02c8ca1088e118c458405980b2016c68d846880db002400e83010a6a0bcc30b862b07722adc05685748013008400e83010012173c2d985d30836) (ReplayFast.packedGroup 6 0xd8c06b40159d56046c004c0071d56008401485b7001218d402182f501b6044c11281950c1a0bcc0ed81f900b6134c06886350b6e041c00a80df06222c0c1ad81ab011225dc1e2840080133aac0148009003a043c076808d022e14046a385c91bf22c6a00ec0211d5603ec081811501410026004802905ee07ec0ed801c80130024010411b86a6008200ec177011a045c0b5871b1006243c499842d1d51004600e8010811b1dd4303405b843e016c68d808c80b71f6c0a5805a822f05dc0af857b121e24cc2168ea90fbd043e0958020808707ec08b8617039614a41d1815305ed008630b804305e60bd46f1830103d607ec0fc80f70042001c31784bf18161194048c62f015a3a12010c04305e607e40f583010c2e001c23280430042378c17981fb00523aac17a80ed03b6043c2d983bd098a014c27988ff0122296c32388fd12060d846b3410f80aa1dcc3ba842d05a20a1c137833f1a360d1c4988d6712450156323890f121a346c48840218086185c010800705ea0bcc07e80f703d6043a010c0430052185c02a811b000e3aac61f82f505e603b407e80f703b607ac157830100420fcc0bc8053098a3b6c27988ff0c8e2a0c487890d121623f438d85551a2500860ed80ed02a218bc6c284bf197a008432581828237015402180290c2e13540518007187e0bd417980ed03b638ec0a840559bc6010e08d864500aa001c08d82f303d60bd40fc861700a214d41af81fb008602c42ce85a3029a0974026812509ba19542f98666824b12dc1eb411b85e6046c17a81eb03f23aac09280070dee13cc31783f3171607ec0ed84ff02260704188804d04ba0d1c2c581470c7a012c2c684711a3615aa092c0fb056e0abc6d38006823700a408d812509ba194c02a82f5016209bc1798eab03f207ec0ed838106820d1c09a80911a4104d61218a910269046e014805505e60bd40fc8125023623fc72b865d068e0e041a0411b8052015417981fb024a3aac17a80b104de03b40fc81db0c2e028c08d88ef070204d46fb8340824b00a402a8eab05e60bd4058826f03d603b40fc81db0c2e03ec20182b7055e0564307861911fe029c32e816306c20a1a08dc16111d620041b4886481af395c32e4055800e01545798029000e3aac61f82f501da035c02a86350226089455282f303b607e412e8151020e038c0a04113880e001a06bc05509660bd407d80d708a60ab206bc2f501f60492027c4d1009d01560038617187e035c17a80550c5e12fc17984ff06260c44112804d06b602d470383d080ab00a40038eab187e035c17a80ed05e6076c0a881f903d6044c281805509fe046c026816882a305440b088ef1a3606220b4c5b306260c343048adb0a9a062a06bc029000e3aac30b82f5020603ec15780d70c5e186477d80ed05e607ac20188ff09e607040ac80a7137e058c32e8169069201dc46c41958442089428f418d8a6e0fba0c4c59711e105862a185ff0a4a112c48740a5924a243c24d893c80d3058403480a482ef248c3ed805b093e243209ac1350fc105ae3f085f70fbd05a605387f70ffe1fe425184e082c7216c42e88631bb613820b0c0a5097a0a0a09ac805036604d20afc8030af620020acc77d0f5a1d546a487d482972434254893880533aac61f8028817f2adc0b54029817e00a40038633044e255a08cc10302320fba092c38f0559035600180d480530bcc0f5812505ea02a405f802905ea0bcc0fc81eb000e185c0ac8051029a0abc12e814a82b318e405f8125056a001c001861b02a900a609282f3017e001c0148bed0277053412e80b7154a089430b81f903d6014430681408053049405f80291bc60d4a014c125017e001c00186390c2e02742628053016e13fc0e084f30052155a092c00702b20bcc0f581f9056e04ec0a681db00060bd403881251951056600382f30276053417a861b017e16cc0018639012234840aac0530c7d02460f585b30c2e098c0aa8043174e0cf429a85030b5231542e8809082ab098c2d983d7098a19941de8d371c12140c5c9414d83f207ac30b863500a20c4c29a83de80ab098c2d983d7098a199402a8d3682770bcc0fc81eb017e16cc00380030c2e0974026813b1bc60adc04d835f038214d4658860f061613cc0a3c4c7015e1eea09dc2f3009a097400381f903d602fc2d980030c72185c09d82f5028e0144157814b81c20d142d185f2828f34842628053050629741b0836714f628d466584168277185c17981f9000e07ac09d80510a6a1834552825d044a02fc18081418c6a13fc62c8db906b6125c72a85f2827702fc17981eb03f2044c026825d0c72046e2d98d21023504e604b85aa826f12646544129882e0d0208ec4990c7d044e5d383a5067a05e2050c2af0142009205fc007022604040038113025202fc17982f503d603ec31a861707de0d0c31a84990c2e047206dc0fb0206036a094c2f303f207ac0ed80bf000e044c00182b705ea01c4092c499099a122c29f852505ba1142089c007034e044a08ecc0b079904560f582f2822702fc24c80070c2e0bcc17a81db03d607e4089805101860abc0908f3108b23162089c63907b603d60cb8d1b0859005600a80e30242036462c80f51b71043e1578050820318cc113852f1df9036e1578cb0809f04e471e804e8013135c00440d581aa18fa06bc60f1dfa)))) (q (q (q (ReplayFast.packedGroup 6 0x2fb4034878300ee05c402b80ed073a116a015c003064e011c0a784d90055011e0998ca880573444628838f073a03e410d400f801e011c06380bf01b20bcc0f782f50082001c30b863500f63cfc27f814b1b2a00ac02884f5055214444b340d9808e02fc063800f05e607bc17a80410c2e051c071809d01b1038e79f80e309fe0bcc0ed80410c2e000c3198d95009a30cc27a852307a20e1c2a040d9808e031c17981db01ea02e205fc047001e0bcc0f782f5008202fc06184b701b20864277810105a604c2080c04705e6076c0038145065e10a468d83b2817f011c063800f05e60bd430b8539017e16fc0988d3715aa262c79f8ba718220f4205fc047018e0bcc0ed82f50c2e000c080863300cb14bc73383af017e013403283d08203186c31f80f58c7203d2063c00f0046011a033c1ef05ea010420140398c6611b2007c04705e607bc17a80671bc603dc01c8041001d00e6023861b05e6076c0038003023618fc0a2803880cf011c30d80070006031c0808067026e052a080c2f303de0bd4001811d0231031e023861b05e6076c17a8041000e000c063810709fe046c31f80e309322e7401c40c7808e001c17981ef03b60bd409c80710039019e31c815480bf2fb403440478c72206c02383f50882017c31c881b0812032c12a405f808e18e440d8067044e389c1d4872502420d3c109805e80cf0244001844100ce055c7274067888218e440d8067008e2fb42928003018d011e0238085811a02e2023c0470c72040440d40478006011c0468ca8808f1104042814f097a18e4023881a810b053c31c881b0a4a000c04280c6829f033c05c40c7818e01a203dc07b06d905362dc807d1849046e06e832f0235052e31a82f303de0bd428184ff01262c141894071896610dc179804106be01c406c83b715a22c7c1e7414781ee003a00ec32f0039051617981ef03fe1a3a09bc2f303de07fc17a80c3000613fc09b8b9c82830efc31984b3086e051407d849315a2048c58f84f9079e0e3c565413b9e0616bc2ec8e868273000c2fd40ff84aa1104065c5c91e260d8458040818c7e0c9c23d4067800e000c220861d023a011e02380cb044207a40ec4047810207d4033839d01fe011a09ac01f04423a12065c4310195038657d822d004d033e1938dde81933134030860b0c1a10ec21c80ff019e3bf2042c4bd000e0e5457d8027010a0322043c08709b61ccc070817c8107136c041839882170f8c1c685351c010386070810a82670fb425584ad10f104ae183827d067d04a6692800718b50496165812c823714fc2a28525071220c208bc2f5007a02c208ac5c9029e34a2034c2f300d101be198806e80b710dc0c2853500b501a6686864f05e601a206ec331065e1d7a034c0690c721e0a034c2f30c72206c03481c101ba000c30d8ca909320cc419380911bbe0e843c487091ada14342e38349084e35743c0825508820a6439b846f07e22702089c33104ed01a617986391036044c06e8101000632a424c84d10c3611042928737070e03cc22b80690c16183412a8efd0b92157a089c0dd0c72206c04ac0031952023472784cf012a0336066844080b7016c64d40dd81ba0bcc406410f8b8e17aa06ec639000e21ba06dc0dd0bd1035e29282390e35034e2d980b3058204e2066c523075102de145829081530efc032405780ae2dea050cdf113ae089c6ea826901a607f2048c3271bc10236193840a80730cbc01c40898c1a0c14776407f89462bda03cc0f70c2e07bc155834300fa0ffa037c32f0ed1018e102827480bb16243b7405b831a32c202bc0070c2e2f5202ac5bb1a41012e00e876f1076128c42140438eda109c3af403d800e3c0201bc03d019900be419890d0b122442014c03712e5008e19d802f0046008617981ef06bd00460f88010803b007425684a10ec5007641a84a50ecd006e5aa8520802b00e4421883b093620ca008c2df0761002604f852c800f00240d3800680130024008862d15da002425d80118012185c17982f5000e18bc008830101ee2adc605809080230044004800707e6005400d862f05ea0bcc0fc8c3f0c2e044c27f81530702070412e804d06220d141a385a309e6162c00e805d005100763dd83e9015d0046003801105e900560108015003900a627981a30c7a298c1b38a388023002431780210c2e03ec0818e85044236145768455002100760048c3f004216dc0038eab07e618bc00d801d1b0a2bc427981c105e613fc2c8811306220894552825d068e0d6c05a81470bba18f42d6804b07b2015c32e86230ad500760038dd30011006e37b80098c2e001c17981eb03f20074028800900360aba004c009000e0bcc0fc81eb0c2e007402882f503b603b461f8eab004200a42db80a9029a0e0412e8345068209bc2d385a3068e17cc121828900ea2afc2cc80630be10076004800705ea008400e85bd00860c0467383e30ba20ff40ba807f0251010e00e802100120ad417981eb05ea02a4029802903f213fc0e084c507020d041a384f311fe281451981331cae073200ec021003a01bc180401d801200a461f8eab05e607e40f581db05ea008405480ed07020d141a0826f068e090c02a8079050d00260108009002b3aac05b4009800e007400a80091d56008409d82f2803b005400480210052185c04e80530382131427988ff1466) (ReplayFast.packedGroup 6 0x324262804103de11b40124035817e02bc17981ef05ea00ac01385390042160c00781c100a2013405884c509fe00d4016805c8163185c16a83ee802b210c00a8c61107502be0158027004214e42c180bf05ea014470b8100804302fc013800f01ea02bc05f810b05e618cc0ff82f50c2e0b54010810c815f042c01380bf05e60bd400781c101fe02bc053828d016102be0158027017e003c165811901ae10140578bb5049903fe01580bf05e607bc17a80490c12070400780270b72046c0538b83051a16aa053c1c101fe287c0538148823700ac01380bf05e607fc007811901ae10145818b1f015d046601580bf05e607bc17a8049004e003c06b8119061a09cc1b081428233013418580ae81af1dbc3f080d70fbd042e080810b0c6600ac29c809f1d0a2e7c020811585ea02fa085c02b0202076c00780270a7e14944268105865a1f7a080c2f3017d0146319805081ff070412440a58a7e17fc292890f014a111a07cc5d5088e243a07acde3008f014c2628046817716e405d829680ff3a1431987df127a200c03f8924819b16e406640f38fca15fc40140cd84f20a6a05fc0270056206a013c62f18c6009a042c0cd05ea108c024406589363182013c62f0056021401382f505e607bc6e9864500ca0122056c62f0c8a0bcc17a861101590196317864505e60bd43088064815b031423b860f075e0ddc1dc80ac810b374c317802b017202fc0428aed0c8a126463080de81b335d409f8d7c81af162431185c901ad02166e980bf0056203c05c87590952191404240bf864600ac05c862f01e62bb4322849901b2345405f40f3864a1d82071c32d0f1d038606c881081bf0cb43c340d9864a1d8a068c6230c4a20e2063c76b064a205a013c62f005614e40138dd302b6031c32280c905010336064807505ee027c059ce85160a080418880b3024d032617982f501fa03dc5cf8e84818f00ac05c8539040e18bc17281d515da191424c80c7017e0c9404240c7818e16241678a3c818f0cb41918770817f31843b140b981720cb4191878a81731d9c1928812804f076c015853905e6009c0ee8325065a076c179862f00562bb43228499010b3184408407581a201260248e811a6a3a12024c311061e01241514027804e1d5c0f08770809f218c3be81b50fcd011e27988ff151900ae015864500561bdc01583f3000e013c5788499017201d40238085064a3184445407580ea0c946308888817302e405f85c90c461eec32c40bf8fa631843e140b980ea31843e04085864a225a03acdcb1129013e3178611044e14bc1d7402b805601d402786350b6612dc69b8d210ba20d54278812306de146a027c00f000e094c1fa804e80eb001c0078075012a00ac2d988911a6e171c6e84075801e001c03a808380f6094c04a85c91ba2224203ac00f000e0254312852f0c66089c2b885c70cb60d1c187402b801e01d40158085000e01ec107800700ae22441118c471939013e0278082810b003c03a802b000e01ec1088057041e224421984e30c4635b40bd8337136500ae007800700ea00ac03d8623010a083c003800f017100ae003802b001e01d403d820f012a13943118007001e19741a3834116b62242015c00700560214007807500f6188c10780b98b6622442718d6d0cb20d1c2e38d3f096610dc6eb832b071e3164090821a8057001c007802b041d025644683250f890216007800700ea013c1298083822a01ee3ef8325113d00ae0158211064a34ac3e2404f84a6013c2bd83250fbd01d61fa800f000e18cc113830f068e36443198227061e0d1c00783250aa5017e3be832510a5015e72187b8809f22842bd889e808f15ec08a4035927e249c1288c60805722644468d2b10e1009e0f18e10803f089c6ca400f803e001c0158027001e14e401a805b050100ee30b8437031e326c07d82b0806b001c198832f00061d8c01a849d0ec100d6003800f000614e426880b909320bcc0ed809f08be2e7c742860b06b2115a015c01f000e003c29c8de305e60bd40ed841f013e01041558cf1173e074c30d800306620cbc3b0802b0c6a0c3c1a3865b0a8a171c1c48c6f01b900ae0018e850c661c6c3b54027803e009c01a80070226186c007800306620cbc01587570fc60bd40768bed02e201dc06e4035803e186c00380031bc600ae198832f0ec233ac3b34027803e001c001801d1951007e29c800f0c7200ac0238027003e393c0eb8003064e0cc4654849900761e24219804f070e110c26985b707ee00d41ec80750992129c0b8404f8c72206c0018737019a14f201dce4f0c7201a43c181db0712151200fc18f1936041400f820d00bd009e05c808d0056011c05c849909a2015c03480e1072a009c01d84010c96013a02bc6391036003c001853903b6117c106871b026a18cc22040519b2a037c742404786620c9c0158047010a000c65484990c72206c04a878300ae1e042db810b010604ac1a8834706722c0404e85c700a1015e31c881b069204f458084df0b8e0574028cd5d01fd011e007832706621dc401586391036000c0238635031e326c07980f9070e1cdc220821b055e089c0c383c10af209542e38df8808f00ac31c881b000602e424c80c9071e0e1c1ce82ef026a18cc39b8440805700ac007814f0c6a000c19383a1008e0c9c19887710c72075c29c8615086e)) (q (ReplayFast.packedGroup 6 0xc014825480570c9c01140299952036c16e40278046001432740238012083c013802301d6002400281a0804f0024013888d000a22740c8879309460e6c06c8056804f008c00480270b7602543128191012a0e6c02982f100ad009e00280091ac5008e01480090046001444e817f113e22844298005113a0b4401340298012008c07880051ac5007e3198e27044e0284293801f061e05940738be0804f17242f68427043a21d2011c0230012184c04a82531b2e01ec31982270a4e0eba011c009000a2514491800509ca18946cb865d1b92250a010c22703263a8c0b24015865221d2004c0050012071c322801480130fcc00480210c5e3614326864b013218442948d0d043a183c73380e9006d008632280051c3a2bc424c8c610037221c19287be80271ea419288728013004c05c80091b0a192c0e08dd301322bc43178611021212640c88529070e0f2c307842f01ce11144aa87b0802f038419180de802b18bc3088d0d0a5206446178031075d004e3228af10932004c630874c8027142c3dd8325048d00260028e1d001219140028ab90932387427384690a150026322800509ce07046e980050fd60424578849913be18f42854005802a02fc30b802b0a7200140048013002e389423b401785ea031407e80f705e618cc30b841f19e208245cf8d95061e048c319816f1ce2120c2408ba105922fcc0b9851a802700240028015017e004c17a82f303fe07bc061802309fe00ca009c009000a005405f802b0a720d34140400f8ede005c3f24009800a18cc00a80bf0c2e00ac29c852f075e183c115822900120bcc17a84d501920aac03c85b900fa053409d80130bb20a4c1628aa105d5002600280bf0c2e18cc29783af0452005420786170a5e183c15b843b020601640304005817e008417981db05ea03f407b801509aa00ac0028635004e185c007853901460ac4157804f087a030c0168477039e0b94004831312e6192c738801a8043001431a8015017e00ac29c802100760a02010c05b0295001629c802b017e00846f180850c12182c17981db05ea03f407b801509aa009c30b800f0146013c01680290b7207bc05d802f186e00f46d48004805f16e40178973176a31fc03587f2805f3a4c283402989aa185c05180fd173e0b9400489730c9631fc58f8e3d0a39008600a80270056003c29c80290b0616cc0104029822a005405f80270c2e00ac0078539005216e417981db03fe07bc0248609052e00bc04e809b09fe140c08b830d1606034c58f835b016a0f9c5ed8c8112e6024a017c0bf05e607bc01585b9052e076c00a8027001e013c016806709fe0c341a3832d029100a608a8015017e009c30b802b001e14e4179828103b6010404f84d1055e028c0278029005b346c42640298c2e134405182e500822e7c00489730c9612f400d40218a72160c06880f301361dbc00bc83b140220ca004c2e50012082414b80288013005c0e7800912e602ac58f4015817e005401082f303fe185c0f78565017e008417981ef03fe0bd400a80c30c6a185c015802d029603dc158402d817e008417981ef05ea00540158070802b00bc05f802105e607bc0ff82f5004e185c015800f00a2013402584c500a60054023825b04ae25f414a8953005a0aac0628038805b070427f838112da00b44b281670ea9011e013800f017e008417a82f303de00bc023804b9bc602c2017c02f004e00ac00780d11076012c6308842805f00bc05f82f501da0bcc0ed800f004e0292017c02b017e00841798027001e378c0178073108603343f2402f805e01ce0ed80ae80bb0cb43d6402180e6008405f80270c2e00ac00785390202107c02e80a71bc60bd415581d303a2073c7188635062603b429c841f013e076c0b78e7109060f341c38160814f01cc080805d0c6a00ac05f8539014e0a02068c57f0209029e20f809f0c2e10dc0b782f480bb003c0158027017e14e402e8de30192014c31980150afe3b2c630893c80bb00ac29c809f001e009c05f805d0afe029c3198e85173e010417a40a79d9624f43ef807f8946318201ac035101501ce0108027017e00ac007853900e6378c17982f501da03f46788e3103b601fa039c073020202fc0158539014e0a02057c53f0a4a0412053c1db0a7e148c65840938e36213203fc53f0bfe149407c4073804e02fc015800f0a7201cc6f182f305ea03240ed80ed0c660292039c00f004e02fc015853905e60bd40ed809f00822e7c38d807e80bb1f8c421804b1aea20ea01ac32d0ef900be42180d110760eb44134021817e009c30b802b001e008431a802f1bc60bcc17a80f70082013c01a8477087a0ac201ac1db0a722e7c10481d3006a37bc2c140358c6a0c4c1728063006a043c72f404f909e0cb43f040359ce229740f28d1b0ba900be0108027017e00ac0078539006a160c1df804f05ea03b4179804103de030c0a081070a0600bc27f8d3301262e7426f8347093201cc32e404f8056009c29c80350b0600841df80bf05ea040404f8041173e0faa01ac021017e185c015803505ea0bcc02081ef0aca0bcc0f782f500e2052a01ac021017e009c015800f0a7200d4027809f03323cfa027c00f0056009c17280630382287c51e87e303be013a01ac2e500c6029a010c0bf0c2e009c01585390042160c31980351bc60bcc17a80f7018a) (ReplayFast.packedGroup 5 0x97c12c80a907a1002e004800b000618cc00380c9000a02b400b400b800a00240038017000618cc01180ed001a382c71d802515da1264005400d8006002402882290161002e196847280070024003800305e60bd407b80b3003607c42da82db1a4d000e00480070042312c0148023004e076c101800b001a000c007801101f603740898ca9003a1dcc0928054801f00a4006802b0012003430d80030042009c10181f1000e100c00e863e801b002c0048021004e080c0ed80230052312c003800d002203ec007400d8012008462580290016009c0f88203001a001c0ed800f806a003c02e832d00590036003806308060e6c0068034801700840118009072e1704003800b0a8d00b63aa82cd025900ae06a806d019610b2014c0210012008c003862f016e01d2013c2f30011009641b883f00ca20ba011c2f500110086004801b800e0014009801780de212419687da8027001c317808505ea03ec05982f2801300240098028802b042400a80ef0ab100563d6801510510026009800907e6206a004c0090036170c009881b017218bc0108ca715da19141e280171a96171c6894021802602e40ea881b004e19146cb8016803f184c306852b0c6a04bc012401b8046004e00980f1000a06c43228013802607dc004401380260fcc00d4013801207dc00986f7003700140d84013801207dc00281b1005600240028dd315e238740e48499003e006c0d784270026021c181401b800a18e470e801b00421422015c00903ee00143278e1d0036139c00f80218932128c57887da803f001400d8d751c39002600f8009000a193c01684d5005e008433285bb1a4212dc1848d368043007c31c881b000a193c0178021088200ac00180bd04a900be00f861b000a193c0018009005e18fa016c01f005618e4002864f0012075c016878300d2076c09682cb0062015412a4031803e00ac31c802d0f06075c03481db090900be31c881b023e0232016c01f000a0874327402b864e376200fc01f001200a671d881a804f031c19180e2804700140e340218042028200fc01f01e2009a00fc027003e16ec0048665005238ec69083fb1a6e008c0158cad05760afc0d48e9c805706ec04b40238046000200fc0270c26007c01540018f06017c0eb810901de0002015c0091c76020a014c027023e0022013c00500121bdc0d040239a9e008a000c077000219bc0478b8b04d9008e0b685c1072e0cd40e240098046002440d400d801a171c29485b501ca16ac0ed8e188047008c0488027005203ac0118027005200ac30d800301020cc41cd8eb1019e3b8c04483a10a1500a601480f1004d00a60118027007e))) (q (q (ReplayFast.packedGroup 4 0xd2c3bf8d53001500763c484b90f16138c6a3878f096a2ae200ccb4f0f0d005618e800d801a000c00a80191b9a21b41968007103d006e32280048033001400a800300320c94196864510d6001c40e401980fe005600280150982000c00a80170f3600343ce8b7f15721e8c6cb87a0802f12d46e34015800a000c3cc800d0f3a1914032879a801b1bdc002400b80060032002c00b0009004600286f7000a000c3bf815b0c5a1e1c69e878a801b3854006400f8c5e001c32080848003199428c86530bf2003c00080070cca0a7c0ae8cfd07aa0f5c5fc8373008a312c1d2400f8002001c138851a8017001c00540018cca146426a815d001e01a414f80010cca14643298d210cca14640ae851b053e13540078011079a23a46b2806919fa0f5c0458b1f00321bfc00a40118cca146426a851b1aca199428c86531a4200443328cfd062a0dcc37f881a8023199428c84d5053e057400780690003102437b8000801f1994007801115aa0f5421083730dfe0012008c00f15aa0f5a007c665018100363bf831b0eb1002e00181808013000c094400590de000e00580030012001429382f905e5002e004800500060bcc17a8007008207c400f82f8800b000c0048007000a191400b400380460024005800300a20bcc02686330a4e185c1148ded1cce) (ReplayFast.packedGroup 3 0x1d6c1a58ea50ec9003e00e876f0cc638fc0088019003a1dbc002876b001e31743ad40118012004400b811116fe2ae43b187670032365c3b5400980121dba002c0050dee087400f85df0ece010c0108499003614243b1401f800a00643b3801f1bea1d8a010c0050ece008400c85bb15de19846bf87628043001400d876315721dac6cb87668003130c6c480011ca21d6a00fc0190b7619846bf4001800213a200ec00318b500663b6831d00062082008c4c10009002e00e801900221e4437b800a8033007437b8018803b00243c9401980121e4c32287850f0e01943c5400b80121e4c3c5801d00323b8c1a38d470f1e)) (q (ReplayFast.packedGroup 1 0x60038005001a0c74000400586360032001c31700190006001800115ca0022000c009000600146fa876300261d6c000834b0a25000e00787670006) (ReplayFast.packedGroup 0 0x400a80030015))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26068 : (runProg 6 (evenMask 217) (s26068,get4 s26068 0) p26068).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h46 h54 h58 h63 h64 h69 h76 h89 h94 h96 h100 h104 h109 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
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
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s26068 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5045,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z908,(R Z7267 u104 104),Z908,Z908⟩,(R Z1976 u104 104),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨Z290,Z5380,Z290,Z290⟩,⟨Z1076,(R Z7796 u116 116),Z1076,Z1076⟩,Z2228,Z3384⟩,⟨⟨Z485,(R Z5763 u109 109),Z485,Z485⟩,Z1358,Z2459,(R Z3978 u76 76)⟩,⟨⟨(R Z704 u94 94),Z6852,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u65 Z1703 65),Z2671,(R Z4785 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5099,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z945,Z7443,Z945,Z945⟩,(R u71 Z2022 71),(R u57 Z3022 57)⟩,⟨⟨(R u7 Z316 7),Z5415,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1129,Z2248,Z3488⟩,⟨⟨Z535,Z5800,Z535,Z535⟩,(R u28 Z1404 28),(R Z2506 u104 104),Z4306⟩,⟨⟨(R u71 Z742 71),Z6894,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1755,(R u117 Z2757 117),(R Z4808 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5173,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z976,Z7569,Z976,Z976⟩,(R Z2131 u109 109),(R Z3118 u116 116)⟩,⟨⟨(R u7 Z340 7),Z5476,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1169 71),(R u100 Z2282 100),Z3551⟩,⟨⟨(R u28 Z560 28),Z5854,(R u28 Z560 28),(R u28 Z560 28)⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R Z2584 u58 58) u178 178),Z4686⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z6944 u116 116),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,Z1805,(R u126 Z2815 126),(R Z4871 u76 76)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5293,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1002,(R Z7730 u116 116),Z1002,Z1002⟩,Z2189,(R u126 Z3301 126)⟩,⟨⟨(R u65 Z418 65),Z5723,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1227,Z2402,Z3696⟩,⟨⟨(R (R Z651 u69 69) u109 109),Z6761,(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,(R u32 (R u28 Z1611 28) 32),Z2651,(R Z4758 u76 76)⟩,⟨⟨Z879,Z7146,Z879,Z879⟩,(R u117 Z1900 117),Z2884,(R Z4901 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5067,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z913,Z7296,Z913,Z913⟩,(R u7 Z1986 7),(R u121 Z2955 121)⟩,⟨⟨(R Z294 u69 69),Z5385,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z7845 u104 104),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,Z2234,Z3390⟩,⟨⟨(R Z489 u76 76),Z5771,(R Z489 u76 76),(R Z489 u76 76)⟩,Z1386,(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z4010 u76 76)⟩,⟨⟨(R u7 Z713 7),Z6868,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1729,Z2679,(R (R Z4791 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5146,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z958,Z7458,Z958,Z958⟩,(R Z2052 u36 36),(R u57 Z3034 57)⟩,⟨⟨(R u71 Z321 71),Z5425,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1139 7),Z2255,Z3501⟩,⟨⟨(R Z543 u76 76),(R Z5817 u109 109),(R Z543 u76 76),(R Z543 u76 76)⟩,(R u28 Z1408 28),(R u121 (R u117 Z2538 117) 121),Z4359⟩,⟨⟨(R u71 Z749 71),Z6898,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1779,(R (R u117 Z2766 117) u125 125),(R Z4853 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5181,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z980,(R Z7600 u104 104),Z980,Z980⟩,(R (R Z2160 u58 58) u170 170),(R u126 Z3200 126)⟩,⟨⟨(R u7 Z344 7),(R Z5486 u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1175 71),(R (R (R Z2316 u46 46) u61 61) u173 173),Z3642⟩,⟨⟨(R u28 Z566 28),Z6030,(R u28 Z566 28),(R u28 Z566 28)⟩,(R u63 (R u32 Z1557 32) 63),(R Z2608 u116 116),(R Z4735 u76 76)⟩,⟨⟨(R u1 Z814 1),Z7006,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u100 Z1853 100),(R u63 Z2830 63),(R (R Z4877 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z5310,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z7774 u116 116),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,Z2200,Z3318⟩,⟨⟨(R u65 Z431 65),Z5740,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1232 u96 96),(R u63 Z2411 63),Z3756⟩,⟨⟨Z657,Z6784,Z657,Z657⟩,(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),Z2657,(R Z4762 u76 76)⟩,⟨⟨Z891,Z7193,Z891,Z891⟩,Z1924,(R (R (R Z2899 u54 54) u64 64) u184 184),Z4945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5079,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z917,Z7366,Z917,Z917⟩,(R u7 Z1993 7),(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R Z298 u69 69),(R Z5395 u109 109),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1106,Z2238,Z3427⟩,⟨⟨Z500,Z5786,Z500,Z500⟩,(R (R Z1390 u89 89) u92 92),Z2486,(R Z4030 u76 76)⟩,⟨⟨(R u7 Z720 7),Z6885,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u100 Z1741 100),(R Z2689 u36 36),(R Z4796 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5152,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z968,(R Z7482 u104 104),Z968,Z968⟩,(R u57 Z2086 57),(R u121 Z3058 121)⟩,⟨⟨(R u71 Z329 71),Z5464,(R u71 Z329 71),(R u71 Z329 71)⟩,(R u7 Z1146 7),Z2269,Z3517⟩,⟨⟨Z551,(R Z5826 u109 109),Z551,Z551⟩,(R u32 (R u28 Z1413 28) 32),(R u121 Z2547 121),Z4570⟩,⟨⟨(R u32 Z768 32),Z6911,(R u32 Z768 32),(R u32 Z768 32)⟩,(R Z1790 u36 36),(R (R u117 Z2771 117) u125 125),(R Z4861 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5201,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z985 28),Z7701,(R u28 Z985 28),(R u28 Z985 28)⟩,Z2171,(R u126 Z3205 126)⟩,⟨⟨(R u71 Z365 71),Z5496,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u32 Z1197 32),(R u126 Z2386 126),Z3649⟩,⟨⟨Z620,(R Z6726 u104 104),Z620,Z620⟩,Z1590,Z2613,(R Z4746 u76 76)⟩,⟨⟨(R u65 Z843 65),Z7038,(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R (R u100 Z1867 100) u104 104) u116 116),(R u117 Z2854 117),(R Z4884 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5338,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1044,(R Z7785 u116 116),Z1044,Z1044⟩,Z2219,Z3351⟩,⟨⟨Z453,Z5750,Z453,Z453⟩,(R u28 Z1291 28),Z2434,Z3800⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z6791 u116 116),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,(R u1 Z1672 1),(R Z2661 u116 116),(R Z4768 u76 76)⟩,⟨⟨Z899,(R Z7200 u116 116),Z899,Z899⟩,Z1937,(R Z2926 u116 116),Z4964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5085,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z940,(R Z7439 u104 104),Z940,Z940⟩,(R u71 Z2016 71),Z3018⟩,⟨⟨(R u7 Z308 7),Z5401,(R u7 Z308 7),(R u7 Z308 7)⟩,(R Z1124 u94 94),Z2242,Z3443⟩,⟨⟨Z517,(R Z5794 u109 109),Z517,Z517⟩,(R u28 Z1398 28),(R Z2501 u104 104),(R Z4043 u76 76)⟩,⟨⟨(R u71 Z733 71),Z6889,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u100 Z1751 100),(R u117 Z2748 117),(R Z4803 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5160,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z972 28),Z7487,(R u28 Z972 28),(R u28 Z972 28)⟩,(R u121 Z2117 121),Z3071⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z5468,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1161 71),Z2274,Z3545⟩,⟨⟨Z555,Z5841,Z555,Z555⟩,Z1461,Z2560,(R Z4631 u109 109)⟩,⟨⟨(R u32 Z777 32),Z6935,(R u32 Z777 32),(R u32 Z777 32)⟩,(R u100 Z1794 100),(R u126 (R u117 Z2807 117) 126),(R Z4866 u76 76)⟩⟩,⟨⟨⟨Z141,Z5275,Z141,Z141⟩,⟨Z989,(R Z7724 u104 104),Z989,Z989⟩,Z2185,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z387,Z5540,Z387,Z387⟩,Z1215,(R u126 Z2393 126),Z3689⟩,⟨⟨Z637,Z6744,Z637,Z637⟩,(R (R Z1602 u96 96) u127 127),Z2621,(R Z4752 u76 76)⟩,⟨⟨(R Z859 u89 89),Z7071,(R Z859 u89 89),(R Z859 u89 89)⟩,Z1871,(R u117 Z2863 117),(R Z4891 u76 76)⟩⟩,⟨⟨⟨Z269,Z5375,Z269,Z269⟩,⟨(R u117 Z1058 117),Z7791,(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2223,Z3359⟩,⟨⟨Z473,Z5756,Z473,Z473⟩,Z1341,(R (R Z2451 u109 109) u127 127),Z3825⟩,⟨⟨(R Z699 u94 94),Z6817,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u65 Z1695 65),Z2665,(R Z4779 u76 76)⟩,⟨⟨Z904,Z7261,Z904,Z904⟩,(R Z1972 u104 104),(R (R Z2930 u104 104) u116 116),(R Z5034 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5049,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z910,(R Z7278 u104 104),Z910,Z910⟩,Z1977,(R u121 Z2949 121)⟩,⟨⟨Z291,(R Z5382 u109 109),Z291,Z291⟩,⟨Z1077,Z7827,Z1077,Z1077⟩,Z2230,Z3385⟩,⟨⟨Z486,(R Z5766 u109 109),Z486,Z486⟩,Z1361,Z2461,(R Z3979 u76 76)⟩,⟨⟨Z705,(R Z6854 u116 116),Z705,Z705⟩,(R u65 Z1704 65),Z2673,(R Z4788 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5100,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z947,Z7453,Z947,Z947⟩,(R u71 Z2023 71),(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u7 Z317 7),Z5421,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u7 Z1132 7),Z2249,Z3489⟩,⟨⟨Z538,Z5805,Z538,Z538⟩,(R u32 (R u28 Z1405 28) 32),Z2507,Z4334⟩,⟨⟨(R u71 Z745 71),Z6895,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1757,(R u117 Z2758 117),(R Z4810 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5176,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z977,Z7579,Z977,Z977⟩,Z2151,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨(R u7 Z341 7),Z5478,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1171 71),(R u100 Z2285 100),Z3613⟩,⟨⟨(R u28 Z563 28),Z5855,(R u28 Z563 28),(R u28 Z563 28)⟩,(R (R Z1497 u94 94) u125 125),(R (R (R Z2585 u54 54) u58 58) u178 178),Z4702⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z7001,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,Z1817,(R u126 Z2816 126),(R Z4873 u76 76)⟩⟩,⟨⟨⟨(R Z166 u36 36),Z5296,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1008,Z7731,Z1008,Z1008⟩,Z2194,(R u126 Z3302 126)⟩,⟨⟨(R u65 Z422 65),(R Z5730 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1229 u96 96),(R u63 Z2404 63),Z3729⟩,⟨⟨Z652,(R Z6762 u116 116),Z652,Z652⟩,(R u32 (R u28 Z1612 28) 32),Z2652,(R Z4759 u76 76)⟩,⟨⟨Z882,(R Z7147 u104 104),Z882,Z882⟩,(R u117 Z1903 117),Z2885,Z4914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5071,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z914,Z7298,Z914,Z914⟩,(R u7 Z1987 7),(R u121 Z2956 121)⟩,⟨⟨(R Z295 u69 69),Z5387,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z7846 u104 104) u116 116),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,Z2235,Z3422⟩,⟨⟨(R Z490 u76 76),Z5772,(R Z490 u76 76),(R Z490 u76 76)⟩,Z1387,(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z4014 u76 76)⟩,⟨⟨(R u7 Z714 7),(R Z6869 u104 104),(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1735 u36 36),Z2681,(R Z4792 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5148,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z961,(R Z7459 u116 116),Z961,Z961⟩,(R Z2053 u36 36),(R u121 Z3046 121)⟩,⟨⟨(R u71 Z322 71),Z5426,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1141 7),Z2258,Z3503⟩,⟨⟨(R Z544 u76 76),(R Z5818 u109 109),(R Z544 u76 76),(R Z544 u76 76)⟩,(R u28 Z1410 28),(R u121 Z2541 121),Z4362⟩,⟨⟨(R u71 Z751 71),(R Z6899 u116 116),(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z1787 u36 36),(R (R u117 Z2767 117) u125 125),(R Z4854 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5184,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z982,Z7601,Z982,Z982⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),(R u126 Z3201 126)⟩,⟨⟨(R u71 Z361 71),Z5491,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1182,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3644⟩,⟨⟨Z599,Z6713,Z599,Z599⟩,(R u63 (R u32 Z1560 32) 63),(R Z2610 u116 116),(R Z4736 u76 76)⟩,⟨⟨(R u1 Z817 1),(R Z7007 u116 116),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u100 Z1859 100),Z2832,(R (R Z4878 u76 76) u109 109)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z5318,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R Z1021 u92 92) u116 116),Z7779,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,Z2207,Z3322⟩,⟨⟨(R Z436 u89 89),Z5741,(R Z436 u89 89),(R Z436 u89 89)⟩,(R Z1233 u96 96),(R u63 Z2413 63),Z3793⟩,⟨⟨Z663,Z6786,Z663,Z663⟩,Z1659,Z2658,(R Z4763 u76 76)⟩,⟨⟨Z892,Z7195,Z892,Z892⟩,Z1925,(R (R (R Z2900 u54 54) u64 64) u184 184),Z4946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5081,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z924,Z7392,Z924,Z924⟩,(R u7 Z1995 7),(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u7 Z304 7),Z5397,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1108,Z2239,Z3428⟩,⟨⟨Z503,(R Z5790 u109 109),Z503,Z503⟩,(R (R Z1391 u89 89) u92 92),Z2487,(R Z4031 u76 76)⟩,⟨⟨(R u7 Z722 7),Z6886,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1743,(R Z2690 u36 36),(R Z4797 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5155,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z969,Z7483,Z969,Z969⟩,(R u57 Z2089 57),(R u121 Z3059 121)⟩,⟨⟨(R u71 Z330 71),(R Z5465 u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1148 7),(R u100 Z2270 100),Z3519⟩,⟨⟨(R u28 Z552 28),(R Z5830 u109 109),(R u28 Z552 28),(R u28 Z552 28)⟩,(R u28 Z1414 28),(R u121 Z2548 121),Z4571⟩,⟨⟨(R u32 Z770 32),(R Z6912 u104 104),(R u32 Z770 32),(R u32 Z770 32)⟩,Z1791,(R u126 (R u117 Z2800 117) 126),(R Z4862 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5206,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z986,Z7702,Z986,Z986⟩,Z2175,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z366 71),Z5500,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u32 Z1200 32),(R u126 Z2388 126),Z3651⟩,⟨⟨Z625,Z6727,Z625,Z625⟩,Z1591,Z2616,(R Z4748 u76 76)⟩,⟨⟨(R u65 Z847 65),Z7044,(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R u100 Z1868 100) u116 116),(R u117 Z2855 117),(R Z4886 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5367,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1046 u53 53),(R Z7787 u104 104),(R Z1046 u53 53),(R Z1046 u53 53)⟩,Z2220,Z3353⟩,⟨⟨Z456,(R Z5753 u109 109),Z456,Z456⟩,(R (R (R Z1336 u89 89) u92 92) u94 94),(R (R Z2448 u109 109) u127 127),Z3818⟩,⟨⟨Z679,Z6807,Z679,Z679⟩,(R u65 Z1689 65),(R Z2662 u116 116),(R Z4774 u76 76)⟩,⟨⟨Z901,Z7223,Z901,Z901⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R Z2927 u104 104) u116 116),Z5015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5086,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z941,Z7440,Z941,Z941⟩,(R u71 Z2018 71),(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u7 Z309 7),Z5405,(R u7 Z309 7),(R u7 Z309 7)⟩,(R Z1126 u94 94),Z2243,Z3445⟩,⟨⟨Z518,Z5796,Z518,Z518⟩,(R u32 (R u28 Z1399 28) 32),(R Z2502 u104 104),Z4103⟩,⟨⟨(R u71 Z736 71),Z6890,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u100 Z1752 100),(R u117 Z2749 117),(R Z4804 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5163,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z973,(R Z7488 u116 116),Z973,Z973⟩,(R u121 Z2119 121),(R u28 Z3080 28)⟩,⟨⟨Z334,Z5470,Z334,Z334⟩,(R u71 Z1163 71),(R u100 Z2276 100),Z3546⟩,⟨⟨(R u28 Z556 28),Z5844,(R u28 Z556 28),(R u28 Z556 28)⟩,(R (R (R Z1470 u30 30) u61 61) u157 157),Z2576,Z4655⟩,⟨⟨Z788,Z6937,Z788,Z788⟩,(R u100 Z1796 100),(R u126 Z2809 126),(R (R Z4868 u76 76) u109 109)⟩⟩,⟨⟨⟨Z162,Z5283,Z162,Z162⟩,⟨(R u28 Z990 28),Z7727,(R u28 Z990 28),(R u28 Z990 28)⟩,Z2186,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u1 Z389 1),Z5556,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1220,(R u126 Z2394 126),Z3690⟩,⟨⟨(R Z646 u69 69),Z6749,(R Z646 u69 69),(R Z646 u69 69)⟩,(R (R Z1603 u96 96) u127 127),Z2623,(R Z4753 u76 76)⟩,⟨⟨Z864,Z7073,Z864,Z864⟩,(R Z1894 u53 53),(R u117 Z2864 117),(R Z4892 u76 76)⟩⟩,⟨⟨⟨Z270,Z5376,Z270,Z270⟩,⟨(R u117 Z1064 117),(R Z7792 u116 116),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2224,Z3372⟩,⟨⟨Z476,Z5758,Z476,Z476⟩,(R u28 Z1346 28),(R Z2452 u127 127),Z3854⟩,⟨⟨(R Z701 u94 94),(R Z6834 u104 104),(R Z701 u94 94),(R Z701 u94 94)⟩,(R u65 Z1698 65),Z2667,(R Z4781 u76 76)⟩,⟨⟨Z905,Z7262,Z905,Z905⟩,(R Z1973 u104 104),(R u57 Z2939 57),Z5036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5054,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z911,Z7287,Z911,Z911⟩,(R u7 Z1981 7),(R u121 Z2951 121)⟩,⟨⟨Z292,Z5383,Z292,Z292⟩,⟨Z1079,(R Z7828 u116 116),Z1079,Z1079⟩,Z2232,Z3386⟩,⟨⟨(R Z487 u76 76),Z5768,(R Z487 u76 76),(R Z487 u76 76)⟩,Z1384,Z2463,(R Z3986 u76 76)⟩,⟨⟨(R u7 Z707 7),Z6857,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1706,Z2675,(R Z4789 u76 76)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5109,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z948,(R Z7456 u104 104),Z948,Z948⟩,(R Z2024 u104 104),(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u71 Z319 71),Z5422,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1135 7),Z2252,Z3498⟩,⟨⟨(R Z540 u76 76),Z5809,(R Z540 u76 76),(R Z540 u76 76)⟩,(R u32 (R u28 Z1406 28) 32),(R u57 Z2509 57),Z4342⟩,⟨⟨(R u71 Z746 71),(R Z6896 u104 104),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1763,(R u117 Z2761 117),(R Z4811 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5178,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z978 28),(R Z7586 u116 116),(R u28 Z978 28),(R u28 Z978 28)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z3121 u92 92) u116 116)⟩,⟨⟨(R u7 Z342 7),Z5479,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1172 71),(R Z2291 u76 76),Z3633⟩,⟨⟨Z564,Z5860,Z564,Z564⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z2586 u54 54) u58 58) u178 178),Z4703⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z7003,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,(R u100 Z1846 100),(R u126 Z2818 126),(R Z4874 u76 76)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z5301,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R (R Z1018 u92 92) u116 116),(R Z7732 u116 116),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,Z2196,(R u126 Z3304 126)⟩,⟨⟨(R u65 Z424 65),Z5736,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1230 u96 96),(R u63 Z2407 63),Z3732⟩,⟨⟨Z653,Z6775,Z653,Z653⟩,(R u32 Z1614 32),Z2655,(R (R Z4760 u76 76) u109 109)⟩,⟨⟨Z887,(R Z7158 u104 104),Z887,Z887⟩,(R u117 Z1909 117),Z2888,Z4919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5073,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z915,Z7303,Z915,Z915⟩,(R u7 Z1990 7),(R u121 Z2961 121)⟩,⟨⟨(R Z296 u69 69),Z5388,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1103,(R Z7849 u116 116),Z1103,Z1103⟩,Z2236,Z3424⟩,⟨⟨(R Z492 u76 76),Z5777,(R Z492 u76 76),(R Z492 u76 76)⟩,(R (R Z1388 u89 89) u92 92),(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z4022 u76 76)⟩,⟨⟨(R u7 Z716 7),(R (R Z6876 u104 104) u116 116),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u100 Z1739 100),Z2684,(R Z4793 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5150,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z964,(R Z7466 u116 116),Z964,Z964⟩,(R Z2055 u36 36),(R u121 Z3047 121)⟩,⟨⟨(R u71 Z327 71),Z5429,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1143 7),Z2261,Z3505⟩,⟨⟨Z545,(R Z5820 u109 109),Z545,Z545⟩,(R u32 (R u28 Z1411 28) 32),(R u121 Z2542 121),Z4535⟩,⟨⟨Z754,Z6900,Z754,Z754⟩,(R Z1788 u36 36),(R (R u117 Z2769 117) u125 125),(R Z4857 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5185,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z983,Z7602,Z983,Z983⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),(R u126 Z3202 126)⟩,⟨⟨(R u71 Z362 71),Z5492,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u32 Z1193 32),(R (R (R Z2319 u46 46) u61 61) u173 173),Z3645⟩,⟨⟨Z609,Z6723,Z609,Z609⟩,(R u63 (R u32 Z1563 32) 63),Z2611,(R Z4742 u76 76)⟩,⟨⟨(R u1 Z823 1),Z7031,(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R (R u100 Z1865 100) u104 104) u116 116),(R Z2848 u53 53),(R (R Z4881 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5320,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1022 u92 92) u116 116),(R Z7780 u116 116),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,(R Z2212 u171 171),Z3326⟩,⟨⟨Z440,Z5744,Z440,Z440⟩,(R Z1234 u96 96),Z2423,Z3795⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z6789,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,(R u1 Z1663 1),Z2659,(R Z4765 u76 76)⟩,⟨⟨Z894,Z7198,Z894,Z894⟩,Z1928,(R (R (R Z2902 u54 54) u64 64) u184 184),Z4950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5082,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z935,(R Z7393 u116 116),Z935,Z935⟩,(R u7 Z1996 7),(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z305 7),Z5398,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1114,Z2240,Z3430⟩,⟨⟨Z514,(R Z5791 u109 109),Z514,Z514⟩,(R Z1393 u89 89),Z2493,(R Z4041 u76 76)⟩,⟨⟨(R u7 Z723 7),Z6887,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u100 Z1749 100),(R Z2691 u36 36),(R Z4799 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5158,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z970,(R Z7484 u116 116),Z970,Z970⟩,(R u57 Z2095 57),(R u121 Z3060 121)⟩,⟨⟨(R u71 Z331 71),Z5466,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1149 7),Z2271,Z3521⟩,⟨⟨Z553,(R Z5835 u109 109),Z553,Z553⟩,Z1447,(R u121 (R u117 Z2550 117) 121),Z4594⟩,⟨⟨Z771,Z6923,Z771,Z771⟩,(R u100 Z1792 100),(R u126 (R u117 Z2803 117) 126),(R Z4863 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5220,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z987 28),(R Z7703 u116 116),(R u28 Z987 28),(R u28 Z987 28)⟩,Z2177,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨(R u71 Z368 71),Z5501,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1205,(R u126 Z2390 126),Z3663⟩,⟨⟨Z628,Z6731,Z628,Z628⟩,(R Z1600 u96 96),Z2619,(R Z4749 u76 76)⟩,⟨⟨(R u65 Z849 65),Z7059,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R (R u100 Z1869 100) u104 104) u116 116),Z2857,(R Z4887 u76 76)⟩⟩,⟨⟨⟨Z247,Z5371,Z247,Z247⟩,⟨(R Z1049 u53 53),(R Z7788 u104 104),(R Z1049 u53 53),(R Z1049 u53 53)⟩,Z2221,Z3355⟩,⟨⟨Z459,Z5754,Z459,Z459⟩,(R (R (R Z1337 u89 89) u92 92) u94 94),(R Z2449 u109 109),Z3823⟩,⟨⟨Z683,Z6811,Z683,Z683⟩,(R u65 Z1692 65),(R Z2663 u116 116),(R Z4775 u76 76)⟩,⟨⟨Z902,Z7258,Z902,Z902⟩,Z1955,(R Z2928 u104 104),Z5019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5093,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z942,Z7441,Z942,Z942⟩,(R u71 Z2019 71),(R u57 Z3020 57)⟩,⟨⟨(R u7 Z314 7),Z5406,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1127 u94 94),Z2245,Z3446⟩,⟨⟨Z519,Z5797,Z519,Z519⟩,(R u32 (R u28 Z1400 28) 32),(R Z2504 u104 104),Z4179⟩,⟨⟨(R u71 Z739 71),Z6892,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u100 Z1753 100),(R u117 Z2752 117),(R Z4806 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5166 u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z974,(R Z7520 u116 116),Z974,Z974⟩,(R u121 Z2123 121),(R u28 Z3091 28)⟩,⟨⟨(R u7 Z338 7),Z5471,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1165 71),(R u100 Z2279 100),Z3547⟩,⟨⟨Z557,Z5845,Z557,Z557⟩,Z1487,(R (R (R Z2581 u54 54) u58 58) u178 178),Z4666⟩,⟨⟨Z799,Z6942,Z799,Z799⟩,(R u100 Z1797 100),(R u126 Z2812 126),(R Z4869 u76 76)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z5290 u109 109),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z997,(R Z7728 u116 116),Z997,Z997⟩,Z2187,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u1 Z398 1),Z5575,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1221,(R Z2396 u109 109),Z3691⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z6755,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,(R (R Z1604 u96 96) u127 127),Z2632,(R Z4754 u76 76)⟩,⟨⟨Z875,Z7078,Z875,Z875⟩,(R Z1895 u53 53),(R Z2876 u127 127),(R Z4895 u76 76)⟩⟩,⟨⟨⟨Z287,Z5377,Z287,Z287⟩,⟨(R u117 Z1067 117),(R Z7794 u116 116),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2225,Z3373⟩,⟨⟨Z483,Z5759,Z483,Z483⟩,(R u28 Z1347 28),(R (R Z2453 u109 109) u127 127),Z3866⟩,⟨⟨(R Z702 u94 94),Z6835,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u65 Z1700 65),Z2668,(R Z4782 u76 76)⟩,⟨⟨Z906,(R Z7263 u116 116),Z906,Z906⟩,(R Z1974 u104 104),(R u57 Z2940 57),Z5037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5066,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z912,(R Z7288 u116 116),Z912,Z912⟩,(R u7 Z1984 7),(R u121 Z2952 121)⟩,⟨⟨Z293,Z5384,Z293,Z293⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z7844 u104 104) u116 116),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,Z2233,Z3388⟩,⟨⟨(R Z488 u76 76),Z5769,(R Z488 u76 76),(R Z488 u76 76)⟩,Z1385,Z2472,(R Z3990 u76 76)⟩,⟨⟨(R u7 Z710 7),(R Z6858 u104 104),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1712,Z2677,(R Z4790 u76 76)⟩⟩,⟨⟨⟨Z35,Z5113,Z35,Z35⟩,⟨Z952,Z7457,Z952,Z952⟩,Z2044,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u71 Z320 71),Z5424,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1137 7),Z2254,Z3500⟩,⟨⟨(R Z541 u76 76),Z5814,(R Z541 u76 76),(R Z541 u76 76)⟩,(R u32 (R u28 Z1407 28) 32),(R u121 Z2535 121),Z4350⟩,⟨⟨(R u71 Z748 71),Z6897,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1765,(R u117 Z2764 117),(R Z4824 u76 76)⟩⟩,⟨⟨⟨Z87,Z5180,Z87,Z87⟩,⟨(R u28 Z979 28),Z7598,(R u28 Z979 28),(R u28 Z979 28)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R Z3123 u92 92) u116 116)⟩,⟨⟨(R u7 Z343 7),(R Z5485 u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1174 71),Z2310,Z3635⟩,⟨⟨(R u28 Z565 28),Z5866,(R u28 Z565 28),(R u28 Z565 28)⟩,Z1553,(R Z2607 u116 116),(R Z4733 u76 76)⟩,⟨⟨Z811,Z7005,Z811,Z811⟩,(R u100 Z1848 100),Z2825,(R (R Z4876 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z5305,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1019 u116 116),Z7773,(R Z1019 u116 116),(R Z1019 u116 116)⟩,Z2198,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨(R u65 Z428 65),Z5738,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1231,Z2408,Z3754⟩,⟨⟨Z654,Z6780,Z654,Z654⟩,(R u32 (R u28 Z1623 28) 32),Z2656,(R Z4761 u76 76)⟩,⟨⟨Z888,Z7189,Z888,Z888⟩,(R (R Z1919 u69 69) u109 109),Z2897,Z4935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5078,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z916,Z7362,Z916,Z916⟩,(R u7 Z1992 7),(R (R u121 (R Z2964 u89 89) 121) u125 125)⟩,⟨⟨(R Z297 u69 69),(R Z5390 u109 109),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1105,(R Z7851 u116 116),Z1105,Z1105⟩,Z2237,Z3425⟩,⟨⟨Z493,Z5781,Z493,Z493⟩,(R (R Z1389 u89 89) u92 92),(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z4026 u76 76)⟩,⟨⟨(R u7 Z719 7),Z6884,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u100 Z1740 100),(R Z2687 u36 36),(R Z4794 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5151,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z966,(R Z7477 u116 116),Z966,Z966⟩,Z2083,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z328 71),Z5462,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1145 7),(R Z2267 u36 36),Z3506⟩,⟨⟨(R u28 Z549 28),(R Z5821 u109 109),(R u28 Z549 28),(R u28 Z549 28)⟩,(R u32 (R u28 Z1412 28) 32),(R u121 (R u117 Z2544 117) 121),Z4562⟩,⟨⟨Z758,Z6909,Z758,Z758⟩,(R Z1789 u36 36),(R (R u117 Z2770 117) u125 125),(R Z4859 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5190,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z984 28),(R Z7658 u116 116),(R u28 Z984 28),(R u28 Z984 28)⟩,Z2166,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z363 71),Z5494,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1195,(R (R (R Z2320 u46 46) u61 61) u173 173),Z3647⟩,⟨⟨Z615,Z6725,Z615,Z615⟩,(R u63 Z1566 63),(R Z2612 u116 116),(R Z4745 u76 76)⟩,⟨⟨(R u65 Z840 65),(R Z7032 u116 116),(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R u100 Z1866 100) u104 104),(R u117 Z2852 117),(R Z4883 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5325,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,Z7783,Z1023,Z1023⟩,Z2217,Z3328⟩,⟨⟨Z452,Z5745,Z452,Z452⟩,(R u57 Z1248 57),Z2432,Z3799⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z6790,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,(R u1 Z1666 1),(R Z2660 u116 116),(R Z4766 u76 76)⟩,⟨⟨Z895,Z7199,Z895,Z895⟩,Z1931,(R (R Z2925 u104 104) u116 116),Z4952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5083,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z938,Z7419,Z938,Z938⟩,(R u7 Z1997 7),(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u7 Z306 7),Z5400,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1123 u94 94),Z2241,Z3441⟩,⟨⟨Z515,(R Z5793 u109 109),Z515,Z515⟩,(R u32 (R u28 Z1395 28) 32),Z2499,(R Z4042 u76 76)⟩,⟨⟨(R u7 Z725 7),Z6888,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u100 Z1750 100),(R Z2692 u36 36),(R Z4802 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5159,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z971,(R Z7486 u116 116),Z971,Z971⟩,(R u121 Z2112 121),(R Z3069 u127 127)⟩,⟨⟨(R u71 Z332 71),Z5467,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1158 71),(R u100 Z2273 100),Z3524⟩,⟨⟨(R u28 Z554 28),Z5838,(R u28 Z554 28),(R u28 Z554 28)⟩,Z1459,(R u121 (R u117 Z2551 117) 121),Z4602⟩,⟨⟨(R u32 Z774 32),Z6928,(R u32 Z774 32),(R u32 Z774 32)⟩,(R u100 Z1793 100),(R u126 (R u117 Z2806 117) 126),(R Z4865 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5268,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z988 28),(R Z7723 u104 104),(R u28 Z988 28),(R u28 Z988 28)⟩,Z2183,(R u63 Z3231 63)⟩,⟨⟨(R Z386 u104 104),Z5506,(R Z386 u104 104),(R Z386 u104 104)⟩,Z1212,(R u126 Z2391 126),Z3670⟩,⟨⟨Z631,Z6733,Z631,Z631⟩,(R (R Z1601 u96 96) u127 127),Z2620,(R Z4751 u76 76)⟩,⟨⟨(R u65 Z853 65),Z7064,(R u65 Z853 65),(R u65 Z853 65)⟩,(R (R (R u100 Z1870 100) u104 104) u116 116),Z2858,(R Z4889 u76 76)⟩⟩,⟨⟨⟨Z267,Z5373,Z267,Z267⟩,⟨(R u117 Z1056 117),(R (R Z7789 u104 104) u116 116),(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2222,Z3357⟩,⟨⟨Z472,Z5755,Z472,Z472⟩,(R (R Z1340 u92 92) u94 94),(R (R Z2450 u109 109) u127 127),Z3824⟩,⟨⟨Z685,(R Z6816 u116 116),Z685,Z685⟩,(R u65 Z1694 65),(R Z2664 u116 116),(R Z4778 u76 76)⟩,⟨⟨Z903,(R Z7260 u104 104),Z903,Z903⟩,(R Z1971 u104 104),(R (R Z2929 u104 104) u116 116),Z5027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5095,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z943,(R Z7442 u116 116),Z943,Z943⟩,(R u71 Z2021 71),(R u57 Z3021 57)⟩,⟨⟨(R u7 Z315 7),Z5410,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1128 u94 94),Z2246,Z3449⟩,⟨⟨Z531,Z5799,Z531,Z531⟩,(R u32 (R u28 Z1401 28) 32),(R Z2505 u104 104),Z4182⟩,⟨⟨(R u71 Z740 71),Z6893,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u100 Z1754 100),(R u117 Z2755 117),(R Z4807 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5172,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z975 28),Z7536,(R u28 Z975 28),(R u28 Z975 28)⟩,(R u121 Z2125 121),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z339 7),Z5475,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1167 71),Z2280,Z3550⟩,⟨⟨(R u28 Z558 28),Z5850,(R u28 Z558 28),(R u28 Z558 28)⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z2582 u54 54) u58 58) u178 178),Z4667⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z6943,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,(R u100 Z1799 100),(R u126 Z2813 126),(R Z4870 u76 76)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5292,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z999,Z7729,Z999,Z999⟩,Z2188,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u65 Z415 65),(R Z5717 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1224,Z2401,Z3694⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z6760,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,(R Z1605 u127 127),(R Z2635 u179 179),(R Z4757 u76 76)⟩,⟨⟨Z877,(R Z7080 u116 116),Z877,Z877⟩,(R Z1897 u53 53),Z2878,(R Z4896 u76 76)⟩⟩,⟨⟨⟨Z288,Z5379,Z288,Z288⟩,⟨(R Z1070 u69 69),Z7795,(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z2226,Z3382⟩,⟨⟨Z484,(R Z5761 u109 109),Z484,Z484⟩,(R u28 Z1349 28),Z2454,Z3868⟩,⟨⟨(R Z703 u94 94),(R Z6837 u116 116),(R Z703 u94 94),(R Z703 u94 94)⟩,(R u65 Z1701 65),Z2670,(R Z4784 u76 76)⟩,⟨⟨Z907,Z7266,Z907,Z907⟩,Z1975,(R u57 Z2945 57),Z5040⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26068 ok26068)
