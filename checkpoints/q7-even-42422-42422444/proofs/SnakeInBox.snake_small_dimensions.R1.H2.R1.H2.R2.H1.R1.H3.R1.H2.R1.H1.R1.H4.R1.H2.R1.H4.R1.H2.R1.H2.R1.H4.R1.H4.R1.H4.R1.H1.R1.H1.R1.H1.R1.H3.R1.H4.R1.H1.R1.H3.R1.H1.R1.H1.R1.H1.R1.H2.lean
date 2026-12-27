import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s24416 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1117010363385823272) (lf 90117) (lf 90117)) (node (lf 101717107957927) (lf 1117012562409111610) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675162) (lf 138004682096672) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3211591)) (node (node (lf 1204243) (lf 963864886713696300) (lf 1204243) (lf 1204243)) (node (lf 14161633475) (lf 9150539933640156676168) (lf 14161633475) (lf 14161633475)) (node (lf 16711999689) (lf 1130511271360757822) (lf 16711999689) (lf 16711999689)) (lf 3449251)) (node (node (lf 18143888236565) (lf 1080973869248479284) (lf 18143888236565) (lf 18143888236565)) (node (lf 13691871426) (lf 1080990369439416422) (lf 13691871426) (lf 13691871426)) (node (lf 2023543) (lf 792716001010778134) (lf 2023543) (lf 2023543)) (lf 981870486713958428)) (node (node (lf 58827831861283) (lf 8412580088802280210486) (lf 58827831861283) (lf 58827831861283)) (node (lf 117112149942421) (lf 1130534357749841932) (lf 117112149942421) (lf 117112149942421)) (lf 3211535) (lf 1117015863360159772))) (node (node (node (lf 1597603) (lf 918828887084269612) (lf 1597603) (lf 1597603)) (node (lf 136352328261814) (lf 131949851967546) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025195735) (lf 1103478676869480486) (lf 123710025195735) (lf 123710025195735)) (lf 3391829)) (node (node (lf 46732801122309) (lf 1116987273641803820) (lf 46732801122309) (lf 46732801122309)) (node (lf 125907571876035) (lf 1080973870188331080) (lf 125907571876035) (lf 125907571876035)) (node (lf 16175177957) (lf 138003205521478) (lf 16175177957) (lf 16175177957)) (lf 15032811531)) (node (node (lf 19327623196) (lf 116555346772020) (lf 19327623196) (lf 19327623196)) (node (lf 130305886822541) (lf 1130480481410842632) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577650871) (lf 101165136658454) (lf 16577650871) (lf 16577650871)) (lf 864776894657544220)) (node (node (lf 95119232770189) (lf 1117015865104990262) (lf 95119232770189) (lf 95119232770189)) (node (lf 122610110881943) (lf 1130514567077117972) (lf 122610110881943) (lf 122610110881943)) (lf 3162395) (lf 1026915279751708712))) (node (node (node (lf 10000375941) (lf 954857684640153644) (lf 10000375941) (lf 10000375941)) (node (lf 434221) (lf 7896161332227578953792) (lf 434221) (lf 434221)) (node (lf 7181459491) (lf 1130500274902138922) (lf 7181459491) (lf 7181459491)) (lf 3375461)) (node (node (lf 12282159251) (lf 105557411708980) (lf 12282159251) (lf 12282159251)) (node (lf 56630687899719) (lf 1080987070099226708) (lf 56630687899719) (lf 56630687899719)) (node (lf 13503584177088541573198) (lf 828753600028393480) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 774704900767809564)) (node (node (lf 29140078370853) (lf 119855223881780) (lf 29140078370853) (lf 29140078370853)) (node (lf 7583932489) (lf 134702523547656) (lf 7583932489) (lf 7583932489)) (node (lf 1720444884563640414) (lf 7969741127546529169444) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 8043645193033766928412)) (node (node (lf 1958055) (lf 1116998268757737530) (lf 1958055) (lf 1958055)) (node (lf 119311441764553) (lf 137998776188950) (lf 119311441764553) (lf 119311441764553)) (lf 3457321) (lf 131948911951912))) (node (node (node (lf 221195) (lf 864785694911365164) (lf 221195) (lf 221195)) (node (lf 35738356162593) (lf 1035951072483262528) (lf 35738356162593) (lf 35738356162593)) (node (lf 1892455) (lf 1103500667773452336) (lf 1892455) (lf 1892455)) (lf 3285391)) (node (node (lf 118759605059732) (lf 963875879145439284) (lf 118759605059732) (lf 118759605059732)) (node (lf 5973286921) (lf 1117015867252473942) (lf 5973286921) (lf 5973286921)) (node (lf 2007267) (lf 7231790286609372577804) (lf 2007267) (lf 2007267)) (lf 7084324429206577840156)) (node (node (lf 1324114368224616482) (lf 8456585268) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 14295916691) (lf 1103463281961631756) (lf 14295916691) (lf 14295916691)) (node (lf 3449251) (lf 7969786166841337839658) (lf 3449251) (lf 3449251)) (lf 7822338307344378200092)) (node (node (lf 3959873587) (lf 123159530078266) (lf 3959873587) (lf 3959873587)) (node (lf 16711950553) (lf 1130514567479771162) (lf 16711950553) (lf 16711950553)) (lf 3522869) (lf 963875879145439272)))) (node (node (node (node (lf 155659) (lf 136354475212840) (lf 155659) (lf 155659)) (node (lf 135802102669479) (lf 15033253946) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832853197) (lf 1103478676735262756) (lf 14832853197) (lf 14832853197)) (lf 3342663)) (node (node (lf 5570224147) (lf 9150566939844758159404) (lf 5570224147) (lf 5570224147)) (node (lf 55530505150531) (lf 9150566955237920948296) (lf 55530505150531) (lf 55530505150531)) (node (lf 16712081609) (lf 1130525565012131902) (lf 16712081609) (lf 16712081609)) (lf 3187075)) (node (node (lf 18143888187405) (lf 963882476215304244) (lf 18143888187405) (lf 18143888187405)) (node (lf 1679437) (lf 136354475212906) (lf 1679437) (lf 1679437)) (node (lf 8121147447) (lf 972859988789952534) (lf 8121147447) (lf 8121147447)) (lf 85769020932124)) (node (node (lf 10994736881380117200906) (lf 9150449851752004452406) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 9002984002601856041108) (lf 137998641659924) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3326223) (lf 1035913684658733084))) (node (node (node (lf 1409359877) (lf 123156845461548) (lf 1409359877) (lf 1409359877)) (node (lf 3959775259) (lf 7896107289032050409536) (lf 3959775259) (lf 3959775259)) (node (lf 15034212566) (lf 1103486373450989606) (lf 15034212566) (lf 15034212566)) (lf 3408215)) (node (node (lf 14295408787) (lf 1116987274044571692) (lf 14295408787) (lf 14295408787)) (node (lf 125908377215173) (lf 1008926176989364300) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676909) (lf 138004682096710) (lf 15906676909) (lf 15906676909)) (lf 8456142859)) (node (node (lf 2617548835) (lf 123159664312372) (lf 2617548835) (lf 2617548835)) (node (lf 1062970472097415308) (lf 1130485978969063432) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 206716307161176) (lf 8781505945485701529622) (lf 206716307161176) (lf 206716307161176)) (lf 963856087936090140)) (node (node (lf 1062946280693907620) (lf 100064014712886) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9076798002144061571222) (lf 1130488178931875862) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3211553) (lf 94566456066088))) (node (node (node (lf 13221666949) (lf 94565114003500) (lf 13221666949) (lf 13221666949)) (node (lf 35738356244535) (lf 954868681233039424) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007363) (lf 1130514568553513002) (lf 15504007363) (lf 15504007363)) (lf 3506533)) (node (node (lf 10134659209) (lf 117653516009524) (lf 10134659209) (lf 10134659209)) (node (lf 12027736550504854519879) (lf 1035944469642133588) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 7584210993) (lf 972878683709308936) (lf 7584210993) (lf 7584210993)) (lf 900805692213231644)) (node (node (lf 125905692565667) (lf 131956428636212) (lf 125905692565667) (lf 125905692565667)) (node (lf 184725470298184) (lf 1103489669972656136) (lf 184725470298184) (lf 184725470298184)) (node (lf 3162371) (lf 999900283352629284) (lf 3162371) (lf 3162371)) (lf 864776897476165660)) (node (node (lf 62126769446953) (lf 963880277192015930) (lf 62126769446953) (lf 62126769446953)) (node (lf 15101272279) (lf 1103503964563554326) (lf 15101272279) (lf 15101272279)) (lf 3244331) (lf 105557411708968))) (node (node (node (lf 9887652997285959254020) (lf 9150485875051465343020) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 106115624272048) (lf 123158188245056) (lf 106115624272048) (lf 106115624272048)) (node (lf 13208400242012121219110) (lf 1103512762401538096) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3408241)) (node (node (lf 50031738724379) (lf 1035933474257109044) (lf 50031738724379) (lf 50031738724379)) (node (lf 13490495625) (lf 117656200757334) (lf 13490495625) (lf 13490495625)) (node (lf 2023651) (lf 8191020978444014092300) (lf 2023651) (lf 2023651)) (lf 8043555121041219354652)) (node (node (lf 127005875298467) (lf 900819985864540214) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698569923) (lf 137998104789004) (lf 14698569923) (lf 14698569923)) (node (lf 3383707) (lf 972878686393663536) (lf 3383707) (lf 3383707)) (lf 918820093004709916)) (node (node (lf 12282388627) (lf 1117009263874179130) (lf 12282388627) (lf 12282388627)) (node (lf 52232909905995) (lf 134701180551200) (lf 52232909905995) (lf 52232909905995)) (lf 3391803) (lf 105561572507688)))) (node (node (node (node (lf 548883) (lf 131948912394280) (lf 548883) (lf 548883)) (node (lf 9076653869361651925158) (lf 125351439925306) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101304989) (lf 137999715713060) (lf 15101304989) (lf 15101304989)) (lf 3375437)) (node (node (lf 10403094675) (lf 123156846067756) (lf 10403094675) (lf 10403094675)) (node (lf 55531042054213) (lf 1117015866312949832) (lf 55531042054213) (lf 55531042054213)) (node (lf 136355549855944) (lf 1103492972534120516) (lf 136355549855944) (lf 136355549855944)) (lf 3383707)) (node (node (lf 86322065875085) (lf 1035940071326974004) (lf 86322065875085) (lf 86322065875085)) (node (lf 5167947789) (lf 136354475262072) (lf 5167947789) (lf 5167947789)) (node (lf 7986798679) (lf 7010528442413815775254) (lf 7986798679) (lf 7986798679)) (lf 819740897981153308)) (node (node (lf 26941055131685) (lf 8412616117599299239990) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232775721031) (lf 1130496974890811412) (lf 52232775721031) (lf 52232775721031)) (lf 3277077) (lf 94561490010152))) (node (node (node (lf 2483134469) (lf 1080958476085526572) (lf 2483134469) (lf 2483134469)) (node (lf 11584834533905444192282) (lf 900825487046672448) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15101313244) (lf 134701315047462) (lf 15101313244) (lf 15101313244)) (lf 3342681)) (node (node (lf 14295408773) (lf 918834384642424884) (lf 14295408773) (lf 14295408773)) (node (lf 125907840311429) (lf 1026943874033811532) (lf 125907840311429) (lf 125907840311429)) (node (lf 69826572574827) (lf 1130534361910591562) (lf 69826572574827) (lf 69826572574827)) (lf 126450682773515)) (node (node (lf 87650737709102135901454371) (lf 1080981565829988404) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 909391) (lf 1103472077786349576) (lf 909391) (lf 909391)) (node (lf 2056411) (lf 8781415875692177211418) (lf 2056411) (lf 2056411)) (lf 1035913683047759900)) (node (node (lf 1450155) (lf 954868679756480570) (lf 1450155) (lf 1450155)) (node (lf 1777753) (lf 1130493676490096662) (lf 1777753) (lf 1777753)) (lf 3326241) (lf 112155286732840))) (node (node (node (lf 145138219294724) (lf 7527136367765052981292) (lf 145138219294724) (lf 145138219294724)) (node (lf 1432179870104240182) (lf 8412679173491640680512) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 195719848542276) (lf 1103486374122078256) (lf 195719848542276) (lf 195719848542276)) (lf 3424615)) (node (node (lf 14563860617) (lf 126450682773556) (lf 14563860617) (lf 14563860617)) (node (lf 48933166964805) (lf 116556689129556) (lf 48933166964805) (lf 48933166964805)) (node (lf 974947) (lf 5682263784414951669772) (lf 974947) (lf 974947)) (lf 981870486713860124)) (node (node (lf 1026915284114751620) (lf 1080989262411497524) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6107603027) (lf 1103492968507588616) (lf 6107603027) (lf 6107603027)) (node (lf 3227907) (lf 7969786164642314584102) (lf 3227907) (lf 3227907)) (lf 7527172387765978988572)) (node (node (lf 1369155863667154984) (lf 1035937872303685690) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 123709622493385) (lf 1130493676758532122) (lf 123709622493385) (lf 123709622493385)) (lf 3211569) (lf 15032860712))) (node (node (node (lf 112710479093893) (lf 918828890439909420) (lf 112710479093893) (lf 112710479093893)) (node (lf 1597507) (lf 105561572851776) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 134703329247300) (lf 16040911015) (lf 16040911015)) (lf 3359091)) (node (node (lf 10404369013426299748362) (lf 105561572507700) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 58829979623499) (lf 1117015867520909402) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056371) (lf 999900281742016524) (lf 2056371) (lf 2056371)) (lf 774704906270769180)) (node (node (lf 22542605918217) (lf 123157516599350) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933972369429) (lf 1130496974353940492) (lf 48933972369429) (lf 48933972369429)) (node (lf 3260681) (lf 130854232637510) (lf 3260681) (lf 3260681)) (lf 9150539909450900865052)) (node (node (lf 1499191) (lf 1035945568885194810) (lf 1499191) (lf 1499191)) (node (lf 1558297154224275482) (lf 16443179040) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3350935) (lf 963886874261880872)))) (node (node (node (node (lf 1335429) (lf 819749693805723692) (lf 1335429) (lf 1335429)) (node (lf 12953526455) (lf 126452293746746) (lf 12953526455) (lf 12953526455)) (node (lf 1826911) (lf 1130525563267301412) (lf 1826911) (lf 1826911)) (lf 3244369)) (node (node (lf 14161207443) (lf 8855473077860397006892) (lf 14161207443) (lf 14161207443)) (node (lf 97926681079912863791333380) (lf 8855473093253559795784) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1630363545429098538) (lf 1130534361507938372) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3539327)) (node (node (lf 120956816408716) (lf 963886874261880884) (lf 120956816408716) (lf 120956816408716)) (node (lf 112713566560397) (lf 1117024657037197418) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130775) (lf 7231916392896497319958) (lf 16712130775) (lf 16712130775)) (lf 8043600157037493141532)) (node (node (lf 26941055082509) (lf 918834387998048310) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232641372183) (lf 138001058529300) (lf 52232641372183) (lf 52232641372183)) (lf 3227927) (lf 954857684640038952))) (node (node (node (lf 9463472261) (lf 819749698637578284) (lf 9463472261) (lf 9463472261)) (node (lf 483357) (lf 8412634137495366893632) (lf 483357) (lf 483357)) (node (lf 6913040483) (lf 1103503965637296166) (lf 6913040483) (lf 6913040483)) (lf 3277151)) (node (node (lf 152835740327954) (lf 1035927976698888244) (lf 152835740327954) (lf 152835740327954)) (node (lf 8412634141899923931268) (lf 1008923978502946900) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 69826438324327) (lf 1130534363252768862) (lf 69826438324327) (lf 69826438324327)) (lf 8456192011)) (node (node (lf 15235063971) (lf 1026940568519524404) (lf 15235063971) (lf 15235063971)) (node (lf 6375989319) (lf 1103475376321282056) (lf 6375989319) (lf 6375989319)) (node (lf 2007261) (lf 1071941381092065306) (lf 2007261) (lf 2007261)) (lf 85770363158556)) (node (node (lf 1400999) (lf 1026926274868150330) (lf 1400999) (lf 1400999)) (node (lf 66526426865737) (lf 134702523662358) (lf 66526426865737) (lf 66526426865737)) (lf 3260711) (lf 15032811560))) (node (node (node (lf 145140367032329) (lf 8486367059599694495788) (lf 145140367032329) (lf 145140367032329)) (node (lf 12953575607) (lf 8412697187890150195264) (lf 12953575607) (lf 12953575607)) (node (lf 15369789637) (lf 134701986136112) (lf 15369789637) (lf 15369789637)) (lf 3391851)) (node (node (lf 14564139157) (lf 8456192052) (lf 14564139157) (lf 14564139157)) (node (lf 48933166964745) (lf 8855419057754612645974) (lf 48933166964745) (lf 48933166964745)) (node (lf 811059) (lf 6272559594774731063308) (lf 811059) (lf 811059)) (lf 85770363011100)) (node (node (lf 1368103) (lf 1080990361923141684) (lf 1368103) (lf 1368103)) (node (lf 6107586579) (lf 1103503963624030216) (lf 6107586579) (lf 6107586579)) (node (lf 3318163) (lf 909828290939273254) (lf 3318163) (lf 3318163)) (lf 8486403079600620503068)) (node (node (lf 132504104607917) (lf 109959619084346) (lf 132504104607917) (lf 132504104607917)) (node (lf 14564368585) (lf 138001058578458) (lf 14564368585) (lf 14564368585)) (lf 3326257) (lf 8456192040))) (node (node (node (lf 112160656171140) (lf 9150539918246993887276) (lf 112160656171140) (lf 112160656171140)) (node (lf 6644359235) (lf 9150503904843137646664) (lf 6644359235) (lf 6644359235)) (node (lf 16711999717) (lf 138003206307928) (lf 16711999717) (lf 16711999717)) (lf 3252619)) (node (node (lf 14631010459) (lf 981894675969933364) (lf 14631010459) (lf 14631010459)) (node (lf 99740291179273090748661770) (lf 1080983764853407834) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9224480056518695862450) (lf 828753600833699860) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 900805692213329948)) (node (node (lf 10920688686960707141640) (lf 1116992771199549494) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1531272257522515988) (lf 1130514566540247052) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3195149) (lf 1071967769371164742) (lf 3195149) (lf 3195149)) (lf 1026943870812586012)) (node (node (lf 65425170161703) (lf 1026940568519524410) (lf 65425170161703) (lf 65425170161703)) (node (lf 122610245066955) (lf 138002265882656) (lf 122610245066955) (lf 122610245066955)) (lf 3227973) (lf 116556688949288))))) (node (node (node (node (node (lf 155653) (lf 117656200593448) (lf 155653) (lf 155653)) (node (lf 105015777091751) (lf 119855223881786) (lf 105015777091751) (lf 105015777091751)) (node (lf 9224362949183415074970) (lf 1103473179177041956) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3227975)) (node (node (lf 1543675923) (lf 1008926174841880620) (lf 1543675923) (lf 1543675923)) (node (lf 15235375299) (lf 1008923977697640520) (lf 15235375299) (lf 15235375299)) (node (lf 16712081637) (lf 134702925660222) (lf 16712081637) (lf 16712081637)) (lf 3473785)) (node (node (lf 18143888236557) (lf 1117002666804314164) (lf 18143888236557) (lf 18143888236557)) (node (lf 14631403723) (lf 1117019166458445926) (lf 14631403723) (lf 14631403723)) (node (lf 8523817079) (lf 101165136347158) (lf 8523817079) (lf 8523817079)) (lf 123155771719708)) (node (node (lf 10994520700901422022666) (lf 8486367065097252634678) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 119311307415701) (lf 1130485979774369812) (lf 119311307415701) (lf 119311307415701)) (lf 3244303) (lf 123155772325916))) (node (node (node (lf 106663500726404) (lf 954857684640104492) (lf 106663500726404) (lf 106663500726404)) (node (lf 4228341803) (lf 136347898544186) (lf 4228341803) (lf 4228341803)) (node (lf 123160269373654) (lf 1130500274633703462) (lf 123160269373654) (lf 123160269373654)) (lf 3473749)) (node (node (lf 10182836931262867980292) (lf 94566456573996) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 125908377182403) (lf 1008922878454431820) (lf 125908377182403) (lf 125908377182403)) (node (lf 16175177933) (lf 134705073340486) (lf 16175177933) (lf 16175177933)) (lf 125351036878859)) (node (node (lf 19327877153) (lf 1080980466318344244) (lf 19327877153) (lf 19327877153)) (node (lf 1062970472097464516) (lf 1103463281693196296) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2039929) (lf 7231979443291280621590) (lf 2039929) (lf 2039929)) (lf 900805692213379100)) (node (node (lf 97318390243469) (lf 123157517156406) (lf 97318390243469) (lf 97318390243469)) (node (lf 135804653068439) (lf 1103500665894404116) (lf 135804653068439) (lf 135804653068439)) (lf 3195163) (lf 94565113888808))) (node (node (node (lf 11074117765) (lf 981879282807029804) (lf 11074117765) (lf 11074117765)) (node (lf 434205) (lf 1008922877649125440) (lf 434205) (lf 434205)) (node (lf 15504023779) (lf 1130507971483648042) (lf 15504023779) (lf 15504023779)) (lf 3391845)) (node (node (lf 14429905047) (lf 109955995090996) (lf 14429905047) (lf 14429905047)) (node (lf 12027664488512367419458) (lf 1117015867118256212) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 13503584177088541540430) (lf 7969741112153366380552) (lf 13503584177088541540430) (lf 13503584177088541540430)) (lf 85765396955164)) (node (node (lf 55528357437477) (lf 125359358771252) (lf 55528357437477) (lf 55528357437477)) (node (lf 184723188580424) (lf 138001058430984) (lf 184723188580424) (lf 184723188580424)) (node (lf 1720444884563640382) (lf 828759099465662500) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 1008911880116764700)) (node (node (lf 1958079) (lf 105561572507706) (lf 1958079) (lf 1958079)) (node (lf 136903762043093) (lf 1130514567211335702) (lf 136903762043093) (lf 136903762043093)) (lf 3522857) (lf 136347495333928))) (node (node (node (lf 352267) (lf 7527172396562072010796) (lf 352267) (lf 352267)) (node (lf 4362477601) (lf 123158188081216) (lf 4362477601) (lf 4362477601)) (node (lf 56631493189671) (lf 1130522265537675312) (lf 56631493189671) (lf 56631493189671)) (lf 3309935)) (node (node (lf 118759605059720) (lf 981890277923356724) (lf 118759605059720) (lf 118759605059720)) (node (lf 12101460469257547055112) (lf 123159664640086) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 2007251) (lf 666609715362562060) (lf 2007251) (lf 2007251)) (lf 7379472334386467536924)) (node (node (lf 1324114369164148775) (lf 1117024657037197364) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 14698602707) (lf 1130484879725854732) (lf 14698602707) (lf 14698602707)) (node (lf 3482023) (lf 8781532978078582079530) (lf 3482023) (lf 3482023)) (lf 8043699236229295472668)) (node (node (lf 3691405347) (lf 1035944469373550650) (lf 3691405347) (lf 3691405347)) (node (lf 16711885001) (lf 1130522264061280282) (lf 16711885001) (lf 16711885001)) (lf 3359031) (lf 123158187737128)))) (node (node (node (node (lf 286731) (lf 1117018059967332392) (lf 286731) (lf 286731)) (node (lf 100617327796375) (lf 131956428636218) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853149) (lf 134702523777060) (lf 14832853149) (lf 14832853149)) (lf 3457353)) (node (node (lf 3422773267) (lf 981879285223211052) (lf 3422773267) (lf 3422773267)) (node (lf 55531042021443) (lf 1035951073020133448) (lf 55531042021443) (lf 55531042021443)) (node (lf 136355549855972) (lf 1130534361105285182) (lf 136355549855972) (lf 136355549855972)) (lf 3219847)) (node (node (lf 2214830101) (lf 981896874993221684) (lf 2214830101) (lf 2214830101)) (node (lf 5167996997) (lf 15033417834) (lf 5167996997) (lf 5167996997)) (node (lf 8523800679) (lf 1071939182068498454) (lf 8523800679) (lf 8523800679)) (lf 1080949679992504348)) (node (node (lf 11611234467) (lf 7527172402059630149686) (lf 11611234467) (lf 11611234467)) (node (lf 9003002017000365523092) (lf 1103472078591655956) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178773) (lf 1080949679992946716))) (node (node (node (lf 2483101701) (lf 1026915279751774252) (lf 2483101701) (lf 2483101701)) (node (lf 34638576115755) (lf 1008916280579260480) (lf 34638576115755) (lf 34638576115755)) (node (lf 14967062742) (lf 1130507971215212582) (lf 14967062742) (lf 14967062742)) (lf 3178841)) (node (node (lf 117108525670547) (lf 100059450884148) (lf 117108525670547) (lf 117108525670547)) (node (lf 125907571875973) (lf 981896876067078220) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906480301) (lf 1130522267282505802) (lf 15906480301) (lf 15906480301)) (lf 105557411708939)) (node (node (lf 2885984291) (lf 1026938369496236084) (lf 2885984291) (lf 2885984291)) (node (lf 647243) (lf 1130488177992351752) (lf 647243) (lf 647243)) (node (lf 25233924184) (lf 828753601236353050) (lf 25233924184) (lf 25233924184)) (lf 981870486714007580)) (node (node (lf 1062946280693907596) (lf 1116992771602710582) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1108004270019068054) (lf 134700240994326) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3244321) (lf 3892740136))) (node (node (node (lf 13221798021) (lf 1080958476085575724) (lf 13221798021) (lf 13221798021)) (node (lf 69823350956091) (lf 8855392024062220468288) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504007331) (lf 1130522265135022122) (lf 15504007331) (lf 15504007331)) (lf 3539301)) (node (node (lf 12416376981) (lf 119852807700532) (lf 12416376981) (lf 12416376981)) (node (lf 12027736550504854511682) (lf 8855473099850629562452) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 202317723713584) (lf 999900281473581064) (lf 202317723713584) (lf 202317723713584)) (lf 918820090991149084)) (node (node (lf 125905692565637) (lf 136354475212852) (lf 125905692565637) (lf 125905692565637)) (node (lf 184725470281800) (lf 1130511267736879112) (lf 184725470281800) (lf 184725470281800)) (node (lf 3187075) (lf 8781623046772594769956) (lf 3187075) (lf 3187075)) (lf 8855301932278463594524)) (node (node (lf 1369129474381414440) (lf 981894675969933370) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 136903762043081) (lf 1130525562327777302) (lf 136903762043081) (lf 136903762043081)) (lf 3260715) (lf 109955995090984))) (node (node (node (lf 9887797112474035109892) (lf 900814491930394668) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12953567416) (lf 1026926276613275712) (lf 12953567416) (lf 12953567416)) (node (lf 13208400238163494748198) (lf 1130534360165761072) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3441009)) (node (node (lf 10404224881745549475850) (lf 105560230330420) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 14564270217) (lf 1035951074228093018) (lf 14564270217) (lf 14564270217)) (node (lf 2023635) (lf 8781316788803793485836) (lf 2023635) (lf 2023635)) (lf 1008900885000323100)) (node (node (lf 15503646887) (lf 918834384642457654) (lf 15503646887) (lf 15503646887)) (node (lf 14698569875) (lf 1103472078054785036) (lf 14698569875) (lf 14698569875)) (node (lf 3178761) (lf 972874282441424944) (lf 3178761) (lf 3178761)) (lf 1008922875233206300)) (node (node (lf 100067571941522) (lf 116556688949306) (lf 100067571941522) (lf 100067571941522)) (node (lf 52232909840411) (lf 137999849668640) (lf 52232909840411) (lf 52232909840411)) (lf 3162431) (lf 109958276907048)))) (node (node (node (node (lf 548899) (lf 136347495776296) (lf 548899) (lf 548899)) (node (lf 9076653869361651925142) (lf 125352782102586) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832804045) (lf 1103492970386636836) (lf 14832804045) (lf 14832804045)) (lf 3391821)) (node (node (lf 12013707411) (lf 8855464070661142249516) (lf 12013707411) (lf 12013707411)) (node (lf 55531042086981) (lf 123158725115976) (lf 55531042086981) (lf 55531042086981)) (node (lf 136355549839560) (lf 1103500669115629636) (lf 136355549839560) (lf 136355549839560)) (lf 3408255)) (node (node (lf 121506572230805) (lf 112157300195380) (lf 121506572230805) (lf 121506572230805)) (node (lf 1495237412451287052) (lf 1117019159479009382) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7986798647) (lf 8781415873493153955862) (lf 7986798647) (lf 7986798647)) (lf 7379517370382741323804)) (node (node (lf 3288703019) (lf 8486403093894271664182) (lf 3288703019) (lf 3288703019)) (node (lf 52232775720983) (lf 1103478675661520916) (lf 52232775720983) (lf 52232775720983)) (lf 3326229) (lf 94561892663336))) (node (node (node (lf 4630618117) (lf 1116987273641361452) (lf 4630618117) (lf 4630618117)) (node (lf 532539) (lf 7822338327135587500096) (lf 532539) (lf 532539)) (node (lf 15101313240) (lf 137999849930790) (lf 15101313240) (lf 15101313240)) (lf 3391835)) (node (node (lf 117108525670533) (lf 954863182198259764) (lf 117108525670533) (lf 117108525670533)) (node (lf 125908377182341) (lf 1117015866581385292) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129856929871) (lf 1103503968992739416) (lf 62129856929871) (lf 62129856929871)) (lf 7114014731)) (node (node (lf 11208532131) (lf 1117010363385823284) (lf 11208532131) (lf 11208532131)) (node (lf 5302214727) (lf 1130493675550572552) (lf 5302214727) (lf 5302214727)) (node (lf 2056429) (lf 792718201510559770) (lf 2056429) (lf 2056429)) (lf 85769020981276)) (node (node (lf 1450151) (lf 963875879145439290) (lf 1450151) (lf 1450151)) (node (lf 48934106603593) (lf 1130494776001740822) (lf 48934106603593) (lf 48934106603593)) (lf 3359011) (lf 116553870114856))) (node (node (node (lf 145140366778372) (lf 7896071249239915102252) (lf 145140366778372) (lf 145140366778372)) (node (lf 1432213955031851066) (lf 963875880487796800) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 195719848542244) (lf 1130507971886301232) (lf 195719848542244) (lf 195719848542244)) (lf 3457383)) (node (node (lf 14564139159) (lf 7114014772) (lf 14564139159) (lf 14564139159)) (node (lf 40136939708425) (lf 1080980467258097748) (lf 40136939708425) (lf 40136939708425)) (node (lf 974931) (lf 666609712812425228) (lf 974931) (lf 974931)) (lf 123155771621404)) (node (node (lf 125355399856260) (lf 1117018059967332404) (lf 125355399856260) (lf 125355399856260)) (node (lf 5704933443) (lf 1130514566271811592) (lf 5704933443) (lf 5704933443)) (node (lf 3252619) (lf 855785095410728998) (lf 3252619) (lf 3252619)) (lf 7822320292945868685340)) (node (node (lf 12953460909) (lf 109958276907066) (lf 12953460909) (lf 12953460909)) (node (lf 136904298930389) (lf 1130494776270176282) (lf 136904298930389) (lf 136904298930389)) (lf 3244337) (lf 126450682773544))) (node (node (node (lf 112711552835717) (lf 1008922876306948140) (lf 112711552835717) (lf 112711552835717)) (node (lf 4765294659) (lf 1080969472141819968) (lf 4765294659) (lf 4765294659)) (node (lf 16577781927) (lf 16443179078) (lf 16577781927) (lf 16577781927)) (lf 3391859)) (node (node (lf 120407060603027) (lf 918844280247222324) (lf 120407060603027) (lf 120407060603027)) (node (lf 58829979639883) (lf 1035947768177016922) (lf 58829979639883) (lf 58829979639883)) (node (lf 1859795) (lf 675621310113693716) (lf 1859795) (lf 1859795)) (lf 819740897712701468)) (node (node (lf 26940786663433) (lf 1026920777309962294) (lf 26940786663433) (lf 26940786663433)) (node (lf 46734814781461) (lf 1103478675124649996) (lf 46734814781461) (lf 46734814781461)) (node (lf 3293449) (lf 1071975470918910040) (lf 3293449) (lf 3293449)) (lf 954848891365916700)) (node (node (lf 34638307680295) (lf 117654858416186) (lf 34638307680295) (lf 34638307680295)) (node (lf 1558295504352788506) (lf 138001460477984) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3547567) (lf 123159530078248)))) (node (node (node (node (lf 1597573) (lf 94561892728876) (lf 1597573) (lf 1597573)) (node (lf 136902151184567) (lf 131948912394298) (lf 136902151184567) (lf 136902151184567)) (node (lf 69825364451415) (lf 1103512761596231716) (lf 69825364451415) (lf 69825364451415)) (lf 3260753)) (node (node (lf 14161240211) (lf 9150620983040286703660) (lf 14161240211) (lf 14161240211)) (node (lf 97926681115941660810297348) (lf 1035937873914544200) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1630363545428901930) (lf 134703730999366) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 94560953106443)) (node (node (lf 990878240020267148) (lf 123159530078260) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 121509793849485) (lf 136347898544234) (lf 121509793849485) (lf 121509793849485)) (node (lf 16712130743) (lf 792716002487304214) (lf 16712130743) (lf 16712130743)) (lf 1008906382558543900)) (node (node (lf 3020201997) (lf 963870384271835190) (lf 3020201997) (lf 3020201997)) (node (lf 65426780905495) (lf 1130507970007253012) (lf 65426780905495) (lf 65426780905495)) (lf 3277079) (lf 963864884028997672))) (node (node (node (lf 10000343173) (lf 864785690750566444) (lf 10000343173) (lf 10000343173)) (node (lf 532533) (lf 918839884214009920) (lf 532533) (lf 532533)) (node (lf 7181475939) (lf 1130525563401519142) (lf 7181475939) (lf 7181475939)) (lf 3318163)) (node (node (lf 152837887811602) (lf 100062672109620) (lf 152837887811602) (lf 152837887811602)) (node (lf 8412670170696942895236) (lf 981901274113589332) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826438324303) (lf 5460866824533992112136) (lf 69826438324303) (lf 69826438324303)) (lf 1035945568885194763)) (node (node (lf 8338730055520019054755) (lf 119853881704500) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449731143) (lf 1130496974085505032) (lf 7449731143) (lf 7449731143)) (node (lf 1941725) (lf 101166210138144) (lf 1941725) (lf 1941725)) (lf 7379562406379015110684)) (node (node (lf 1564843) (lf 1035933474257109050) (lf 1564843) (lf 1564843)) (node (lf 1549287205854937160) (lf 138001058545686) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3309863) (lf 125351036878888))) (node (node (node (lf 13490004101) (lf 864785693569187884) (lf 13490004101) (lf 13490004101)) (node (lf 12886466742) (lf 8855419045659984740416) (lf 12886466742) (lf 12886466742)) (node (lf 15369789605) (lf 138000521019440) (lf 15369789605) (lf 15369789605)) (lf 3441003)) (node (node (lf 14564139145) (lf 900825483422728244) (lf 14564139145) (lf 14564139145)) (node (lf 5973286981) (lf 981902374967394390) (lf 5973286981) (lf 5973286981)) (node (lf 1666396739890462770) (lf 6493920523659648335884) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 774704901304713244)) (node (node (lf 30239321546787) (lf 126452293746740) (lf 30239321546787) (lf 30239321546787)) (node (lf 14430150867) (lf 1130525561388253192) (lf 14430150867) (lf 14430150867)) (node (lf 3326211) (lf 972878685722574886) (lf 3326211) (lf 3326211)) (lf 900805694495195164)) (node (node (lf 3691421747) (lf 123158993141818) (lf 3691421747) (lf 3691421747)) (node (lf 16711885013) (lf 1130507970409906202) (lf 16711885013) (lf 16711885013)) (lf 3375413) (lf 900825483422728232))) (node (node (node (lf 112161729912964) (lf 954857687458938924) (lf 112161729912964) (lf 112161729912964)) (node (lf 13624713411) (lf 918844283602698312) (lf 13624713411) (lf 13624713411)) (node (lf 15504023753) (lf 134705074077790) (lf 15504023753) (lf 15504023753)) (lf 3375481)) (node (node (lf 119857237680274) (lf 123158724673588) (lf 119857237680274) (lf 119857237680274)) (node (lf 99740291233317385788735498) (lf 119855224012890) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2040053) (lf 7969786154746709934100) (lf 2040053) (lf 2040053)) (lf 918820090991247388)) (node (node (lf 1333088032240467976) (lf 7379562420672666271798) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 12544182333624451366932) (lf 1103500665357533196) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3244301) (lf 1071975465952673862) (lf 3244301) (lf 3244301)) (lf 1035951070067343388)) (node (node (lf 11437512784544503578662) (lf 1035947767908483130) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245066907) (lf 134704670638112) (lf 122610245066907) (lf 122610245066907)) (lf 3260741) (lf 123159664312360))))) (node (node (node (node (node (lf 286725) (lf 123159932780584) (lf 286725) (lf 286725)) (node (lf 105015777091735) (lf 125359358771258) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101305051) (lf 1130494776941264932) (lf 15101305051) (lf 15101305051)) (lf 3260743)) (node (node (lf 1812111379) (lf 8486484153190006341676) (lf 1812111379) (lf 1812111379)) (node (lf 1017928978064244931) (lf 1008926176720928840) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 16175112393) (lf 138001460543550) (lf 16175112393) (lf 16175112393)) (lf 3506553)) (node (node (lf 15944730714125) (lf 109959619084340) (lf 15944730714125) (lf 15944730714125)) (node (lf 119860459299010) (lf 126458870612070) (lf 119860459299010) (lf 119860459299010)) (node (lf 8121147495) (lf 882787994900365334) (lf 8121147495) (lf 8121147495)) (lf 1026906483658752028)) (node (node (lf 10994736873683535806474) (lf 864791191127326774) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 9003002018649834406084) (lf 1130488178797658132) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3260687) (lf 1026906485403975708))) (node (node (node (lf 1089541) (lf 963864884029063212) (lf 1089541) (lf 1089541)) (node (lf 4228341787) (lf 7527172407557188288576) (lf 4228341787) (lf 4228341787)) (node (lf 123160269373654) (lf 134702523793446) (lf 123160269373654) (lf 123160269373654)) (lf 3490133)) (node (node (lf 10182981046450943836164) (lf 9150666019036560490540) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 117111747322053) (lf 8855392030659290234956) (lf 117111747322053) (lf 117111747322053)) (node (lf 16175177901) (lf 138003608223814) (lf 16175177901) (lf 16175177901)) (lf 126450682724363)) (node (node (lf 158333969637404) (lf 1117009263874179124) (lf 158333969637404) (lf 158333969637404)) (node (lf 1062970472097464460) (lf 1130484879457419272) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 206716307161176) (lf 855766397270605846) (lf 206716307161176) (lf 206716307161176)) (lf 918820090991296540)) (node (node (lf 130304007577765) (lf 1026920779055136822) (lf 130304007577765) (lf 130304007577765)) (node (lf 1108007568621101266) (lf 1103503964429336596) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3244315) (lf 1080958476085461032))) (node (node (node (lf 13221601413) (lf 123156845510700) (lf 13221601413) (lf 13221601413)) (node (lf 368669) (lf 8412670166292385923136) (lf 368669) (lf 368669)) (node (lf 15369789635) (lf 1130511270018580522) (lf 15369789635) (lf 15369789635)) (lf 3424613)) (node (node (lf 118209782145171) (lf 112155286782004) (lf 118209782145171) (lf 118209782145171)) (node (lf 12027736546106405347394) (lf 123159530422356) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 16108085478) (lf 828759097586614280) (lf 16108085478) (lf 16108085478)) (lf 85765799608348)) (node (node (lf 55528894308389) (lf 126458870415412) (lf 55528894308389) (lf 55528894308389)) (node (lf 1513271052682756168) (lf 1103486371437723656) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 1720444884563509310) (lf 7969786163542802956324) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 8412580074508629049372)) (node (node (lf 1450033) (lf 918844280247222330) (lf 1450033) (lf 1450033)) (node (lf 14564384981) (lf 1103500666028621846) (lf 14564384981) (lf 14564384981)) (lf 3162411) (lf 8456142888))) (node (node (node (lf 614411) (lf 7822320301741961707564) (lf 614411) (lf 614411)) (node (lf 106115691389105) (lf 1080987068757049408) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029808136231) (lf 1103503966308384816) (lf 61029808136231) (lf 61029808136231)) (lf 3342703)) (node (node (lf 118759605043336) (lf 123158187737140) (lf 118759605043336) (lf 118759605043336)) (node (lf 14564270277) (lf 1035945569153761366) (lf 14564270277) (lf 14564270277)) (node (lf 2007219) (lf 7453151215494289850380) (lf 2007219) (lf 2007219)) (lf 7527046286976412385308)) (node (node (lf 1324114369164140578) (lf 131949851967540) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 14430134467) (lf 1130485979237498892) (lf 14430134467) (lf 14430134467)) (node (lf 3514795) (lf 1071950177185087530) (lf 3514795) (lf 3514795)) (lf 1008918477186629660)) (node (node (lf 3691405331) (lf 116555346772026) (lf 3691405331) (lf 3691405331)) (node (lf 9150593986187843240136) (lf 1130525562596212762) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3408183) (lf 1026926274868150312)))) (node (node (node (node (lf 548875) (lf 125352782102568) (lf 548875) (lf 548875)) (node (lf 105015642742935) (lf 136354475212858) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305045) (lf 1103489671851704356) (lf 15101305045) (lf 15101305045)) (lf 3162443)) (node (node (lf 5570256915) (lf 1026943871886327852) (lf 5570256915) (lf 5570256915)) (node (lf 46734412161093) (lf 123158724952136) (lf 46734412161093) (lf 46734412161093)) (node (lf 131956832239816) (lf 134703328313412) (lf 131956832239816) (lf 131956832239816)) (lf 3416479)) (node (node (lf 2214830093) (lf 123158993141812) (lf 2214830093) (lf 2214830093)) (node (lf 5167996941) (lf 1117024664016584816) (lf 5167996941) (lf 5167996941)) (node (lf 8523800663) (lf 828753600967917590) (lf 8523800663) (lf 8523800663)) (lf 1116978477548339228)) (node (node (lf 11544125602) (lf 8043681236124437119030) (lf 11544125602) (lf 11544125602)) (node (lf 9003002018649834291348) (lf 1103473178103300116) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3195157) (lf 85770363551772))) (node (node (node (lf 4630585349) (lf 1035922479140732972) (lf 4630585349) (lf 4630585349)) (node (lf 34638576050203) (lf 8412616123096857378880) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709958095064) (lf 1103489671985922086) (lf 123709958095064) (lf 123709958095064)) (lf 3227993)) (node (node (lf 10537312389) (lf 864791188308672564) (lf 10537312389) (lf 10537312389)) (node (lf 125908377247941) (lf 8855419052257054507084) (lf 125908377247941) (lf 125908377247941)) (node (lf 1957999) (lf 1130525565817438282) (lf 1957999) (lf 1957999)) (lf 15032860683)) (node (node (lf 2886000675) (lf 1035945568885194804) (lf 2886000675) (lf 2886000675)) (node (lf 647239) (lf 134699301470216) (lf 647239) (lf 647239)) (node (lf 16711884985) (lf 765696603746287642) (lf 16711884985) (lf 16711884985)) (lf 123155771768860)) (node (node (lf 1062944631225090188) (lf 900825483422728250) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1108007568621101206) (lf 137998775877654) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 3277089) (lf 105557411659816))) (node (node (node (lf 7231862348606289805445) (lf 1116987273641410604) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 69823350956087) (lf 954868682575216704) (lf 69823350956087) (lf 69823350956087)) (node (lf 1876069) (lf 1130525563669954602) (lf 1876069) (lf 1876069)) (lf 3359079)) (node (node (lf 14563860629) (lf 15032860724) (lf 14563860629) (lf 14563860629)) (node (lf 1646665) (lf 1035944470984310868) (lf 1646665) (lf 1646665)) (node (lf 16175194289) (lf 8781623031379431981064) (lf 16175194289) (lf 16175194289)) (lf 954848888546983964)) (node (node (lf 94569074278532) (lf 15033417780) (lf 94569074278532) (lf 94569074278532)) (node (lf 1728595) (lf 134699301781512) (lf 1728595) (lf 1728595)) (node (lf 3195139) (lf 828755801064947750) (lf 3195139) (lf 3195139)) (lf 9150449837458353291292)) (node (node (lf 1369155862660481064) (lf 123158724673594) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 14564384969) (lf 1130534358420930582) (lf 14564384969) (lf 14564384969)) (lf 3309867) (lf 112155286781992))) (node (node (node (lf 9887797121270128132100) (lf 7822338316140471222316) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12953567408) (lf 8855473088855513284672) (lf 12953567408) (lf 12953567408)) (node (lf 13208400242012120989734) (lf 134702926594110) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3457393)) (node (node (lf 10404368996933625331722) (lf 1080969471201902644) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 118760746287240) (lf 123159932911706) (lf 118760746287240) (lf 118760746287240)) (node (lf 2056419) (lf 828753600296828940) (lf 2056419) (lf 2056419)) (lf 8412490002516081475612)) (node (node (lf 126456052375714) (lf 954863182198292534) (lf 126456052375714) (lf 126456052375714)) (node (lf 8043744303020015894674) (lf 1103473177566429196) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3211529) (lf 1071953475719970864) (lf 3211529) (lf 3211529)) (lf 8486457122796149047324)) (node (node (lf 3557072917) (lf 123159664312378) (lf 3557072917) (lf 3557072917)) (node (lf 50033349713947) (lf 134701583253536) (lf 50033349713947) (lf 50033349713947)) (lf 3277119) (lf 109959619084328)))) (node (node (node (node (lf 9518817198302440800260) (lf 8456585256) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 9076626847213796245654) (lf 126450951569466) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832803997) (lf 1103500666968145956) (lf 14832803997) (lf 14832803997)) (lf 3178833)) (node (node (lf 10403111059) (lf 9150611975841031946284) (lf 10403111059) (lf 10403111059)) (node (lf 55531042021381) (lf 9150611991234194735176) (lf 55531042021381) (lf 55531042021381)) (node (lf 61030076604459) (lf 1130525565414785092) (lf 61030076604459) (lf 61030076604459)) (lf 3441023)) (node (node (lf 86321998758028) (lf 1080976068271767604) (lf 86321998758028) (lf 86321998758028)) (node (lf 121509793849541) (lf 9150666050922397696102) (lf 121509793849541) (lf 121509793849541)) (node (lf 7986667575) (lf 828759098526138390) (lf 7986667575) (lf 7986667575)) (lf 7527091322972686172188)) (node (node (lf 26941055131661) (lf 900819988146356278) (lf 26941055131661) (lf 26941055131661)) (node (lf 48934106488855) (lf 1130500273425743892) (lf 48934106488855) (lf 48934106488855)) (lf 3162391) (lf 864785690750451752))) (node (node (node (lf 4630683653) (lf 94566456131628) (lf 4630683653) (lf 4630683653)) (node (lf 483381) (lf 7896125303430559924288) (lf 483381) (lf 483381)) (node (lf 15101296856) (lf 1103492970520854566) (lf 15101296856) (lf 15101296856)) (lf 3473755)) (node (node (lf 954848892909928580) (lf 981884780365135924) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8412670172896167502018) (lf 9150611993433217990732) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 69826572574823) (lf 1103512765085892696) (lf 69826572574823) (lf 69826572574823)) (lf 131948912001035)) (node (node (lf 11476967587) (lf 117656200593460) (lf 11476967587) (lf 11476967587)) (node (lf 6375989323) (lf 1103473177297993736) (lf 6375989323) (lf 6375989323)) (node (lf 2056413) (lf 7969786158045244817434) (lf 2056413) (lf 2056413)) (lf 1080949679992553500)) (node (node (lf 1564849) (lf 981890277923356730) (lf 1564849) (lf 1564849)) (node (lf 66526426882133) (lf 1130496975025029142) (lf 66526426882133) (lf 66526426882133)) (lf 3162407) (lf 117653515960360))) (node (node (node (lf 1188989886728839172) (lf 1008911881190506540) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 1432213955031851062) (lf 8855401031261475225664) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 1603336999258325028) (lf 1103489672657010736) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3539303)) (node (node (lf 12416360585) (lf 131948912001076) (lf 12416360585) (lf 12416360585)) (node (lf 5973286983) (lf 8486484176279750525014) (lf 5973286983) (lf 5973286983)) (node (lf 974899) (lf 6051198665889813790732) (lf 974899) (lf 974899)) (lf 1026906483658653724)) (node (node (lf 1026915284114751620) (lf 125352782102580) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5704933395) (lf 1103500665089097736) (lf 5704933395) (lf 5704933395)) (node (lf 3260675) (lf 882806693175001126) (lf 3260675) (lf 3260675)) (lf 8043681221830785957916)) (node (node (lf 16174686381) (lf 1080973869248479290) (lf 16174686381) (lf 16174686381)) (node (lf 15101272277) (lf 1130496975293464602) (lf 15101272277) (lf 15101272277)) (lf 3260721) (lf 7114014760))) (node (node (node (lf 112711552966797) (lf 8412670155297269645356) (lf 112711552966797) (lf 112711552966797)) (node (lf 5033730115) (lf 1116998269160849472) (lf 5033730115) (lf 5033730115)) (node (lf 1108016365720846502) (lf 138002266783818) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3424627)) (node (node (lf 10470252690) (lf 954873077803057204) (lf 10470252690) (lf 10470252690)) (node (lf 58829979607107) (lf 8855473103149164445786) (lf 58829979607107) (lf 58829979607107)) (node (lf 1859763) (lf 6493929535256949604372) (lf 1859763) (lf 1859763)) (lf 85765799706652)) (node (node (lf 26940786647049) (lf 1035927976698921014) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933972254741) (lf 134702523580428) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326217) (lf 1071964470836248644) (lf 3326217) (lf 3326217)) (lf 1008923974744850460)) (node (node (lf 30239992635415) (lf 1117010363385823290) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610379350219) (lf 134703328296992) (lf 122610379350219) (lf 122610379350219)) (lf 3178821) (lf 1026937269984591912)))) (node (node (node (node (lf 1335443) (lf 864785690750517292) (lf 1335443) (lf 1335443)) (node (lf 16711622839) (lf 136347495776314) (lf 16711622839) (lf 16711622839)) (node (lf 69825364451407) (lf 1130534359360454692) (lf 69825364451407) (lf 69825364451407)) (lf 3342673)) (node (node (lf 1220629) (lf 1035922480751755308) (lf 1220629) (lf 1220629)) (node (lf 97926681115943860034904068) (lf 1080973869248757832) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1630361895557480490) (lf 138002265882694) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3892740107)) (node (node (lf 120956816359564) (lf 1026937269984591924) (lf 120956816359564) (lf 120956816359564)) (node (lf 130305886871693) (lf 1117024657439916144) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577781975) (lf 7969786155846221561878) (lf 16577781975) (lf 16577781975)) (lf 8486322014807327686684)) (node (node (lf 97318390292645) (lf 981884782781349942) (lf 97318390292645) (lf 97318390292645)) (node (lf 103367511432038939215151174) (lf 1103489670777962516) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3293463) (lf 981879282806915112))) (node (node (node (lf 11074084997) (lf 900814488306401324) (lf 11074084997) (lf 11074084997)) (node (lf 532525) (lf 8855355995265201438784) (lf 532525) (lf 532525)) (node (lf 7181492323) (lf 1130534359494672422) (lf 7181492323) (lf 7181492323)) (lf 3342687)) (node (node (lf 152837888065559) (lf 1080963973643681844) (lf 152837888065559) (lf 152837888065559)) (node (lf 8412670172895966150788) (lf 1026943874570682452) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 69826438291535) (lf 828752500516749320) (lf 69826438291535) (lf 69826438291535)) (lf 136354475212811)) (node (node (lf 1351717) (lf 1080983764853276724) (lf 1351717) (lf 1351717)) (node (lf 7449862223) (lf 1103478674856214536) (lf 7449862223) (lf 7449862223)) (node (lf 137455329968348) (lf 118759604551712) (lf 137455329968348) (lf 137455329968348)) (lf 7527136358968959959068)) (node (node (lf 1958059) (lf 105560230330426) (lf 1958059) (lf 1958059)) (node (lf 1549304248486510664) (lf 1130507970141470742) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3326247) (lf 126450682724392))) (node (node (node (lf 13422895236) (lf 8855301941074556616748) (lf 13422895236) (lf 13422895236)) (node (lf 1581121) (lf 981890280339488832) (lf 1581121) (lf 1581121)) (node (lf 15369543845) (lf 1103492971191943216) (lf 15369543845) (lf 15369543845)) (lf 3457387)) (node (node (lf 101165137297544) (lf 918839882200645684) (lf 101165137297544) (lf 101165137297544)) (node (lf 4899512329) (lf 1026943874704900182) (lf 4899512329) (lf 4899512329)) (node (lf 2023669) (lf 828743704692031500) (lf 2023669) (lf 2023669)) (lf 6715389547731715719196)) (node (node (lf 56628540153895) (lf 131948912394292) (lf 56628540153895) (lf 56628540153895)) (node (lf 14698586323) (lf 1103512759717183496) (lf 14698586323) (lf 14698586323)) (node (lf 3350935) (lf 999900283486847014) (lf 3350935) (lf 3350935)) (lf 9150485866255372320796)) (node (node (lf 3959857203) (lf 112157300195386) (lf 3959857203) (lf 3959857203)) (node (lf 136904298930377) (lf 1130511268944838682) (lf 136904298930377) (lf 136904298930377)) (lf 3391797) (lf 918839882200645672))) (node (node (node (lf 918828892453707908) (lf 8412679162496524402732) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 14161584323) (lf 1008922878185996360) (lf 14161584323) (lf 14161584323)) (node (lf 16712081639) (lf 138003608961118) (lf 16712081639) (lf 16712081639)) (lf 3408249)) (node (node (lf 14631002258) (lf 1026930672914726964) (lf 14631002258) (lf 14631002258)) (node (lf 119860459299010) (lf 1080983765792981082) (lf 119860459299010) (lf 119860459299010)) (node (lf 2007269) (lf 1071938082557181972) (lf 2007269) (lf 2007269)) (lf 954848888547082268)) (node (node (lf 1400875) (lf 7527136373262611120182) (lf 1400875) (lf 1400875)) (node (lf 1531270608053633044) (lf 1130525561656688652) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326221) (lf 1071978764487606342) (lf 3326221) (lf 3326221)) (lf 123155772162076)) (node (node (lf 11437512784544503578646) (lf 119853881704506) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245001371) (lf 138003205521440) (lf 122610245001371) (lf 122610245001371)) (lf 3342661) (lf 1026938369496236072))))) (node (node (node (node (node (lf 548869) (lf 125359358771240) (lf 548869) (lf 548869)) (node (lf 101717107859607) (lf 126458870415418) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853205) (lf 1103475378200330276) (lf 14832853205) (lf 14832853205)) (lf 3293511)) (node (node (lf 1812127763) (lf 981879283881033772) (lf 1812127763) (lf 1812127763)) (node (lf 1613893) (lf 981894677043822664) (lf 1613893) (lf 1613893)) (node (lf 16711983305) (lf 1130514569895690302) (lf 16711983305) (lf 16711983305)) (lf 3539321)) (node (node (lf 1946378261) (lf 954875276826345524) (lf 1946378261) (lf 1946378261)) (node (lf 14631395522) (lf 131956428636266) (lf 14631395522) (lf 14631395522)) (node (lf 8121147479) (lf 82468069965846) (lf 8121147479) (lf 8121147479)) (lf 1035913683047710748)) (node (node (lf 10994736881380184383498) (lf 8855301946572114755638) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 9003002018649834406036) (lf 134700106776596) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3293455) (lf 1035913683316555804))) (node (node (node (lf 872488965) (lf 981879282806980652) (lf 872488965) (lf 872488965)) (node (lf 3959840811) (lf 7822320312737077985344) (lf 3959840811) (lf 3959840811)) (node (lf 15034212570) (lf 138001058676774) (lf 15034212570) (lf 15034212570)) (lf 3359063)) (node (node (lf 10537312403) (lf 1080958477025542188) (lf 10537312403) (lf 10537312403)) (node (lf 125907840344261) (lf 9150539935839179931724) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676941) (lf 134706147213382) (lf 15906676941) (lf 15906676941)) (lf 136347495333899)) (node (node (lf 1335331) (lf 116556688949300) (lf 1335331) (lf 1335331)) (node (lf 8707854107422429315212) (lf 1103464381204840456) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 25233924214) (lf 7969849206241004863510) (lf 25233924214) (lf 25233924214)) (lf 954848888547131420)) (node (node (lf 130303739076749) (lf 1035927978309894198) (lf 130303739076749) (lf 130303739076749)) (node (lf 999917878962176150) (lf 1130534358286712852) (lf 999917878962176150) (lf 999917878962176150)) (lf 3178785) (lf 1116987273641295912))) (node (node (node (lf 11074183301) (lf 1026915279751823404) (lf 11074183301) (lf 11074183301)) (node (lf 1564735) (lf 8486457142587358347328) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 138000118366250) (lf 15369789603) (lf 15369789603)) (lf 3457381)) (node (node (lf 117659959222418) (lf 116553870164020) (lf 117659959222418) (lf 117659959222418)) (node (lf 12027736550504451858498) (lf 9150611997831264501844) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1974385) (lf 7969786148149640167432) (lf 1974385) (lf 1974385)) (lf 864776894657396764)) (node (node (lf 55528894341157) (lf 15033253940) (lf 55528894341157) (lf 55528894341157)) (node (lf 184725470298188) (lf 1130507969201946632) (lf 184725470298188) (lf 184725470298188)) (node (lf 1720444884026638398) (lf 972878685588357156) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 8486367050803601473564)) (node (node (lf 62125695672361) (lf 954873077803057210) (lf 62125695672361) (lf 62125695672361)) (node (lf 136904298930391) (lf 1130522263792844822) (lf 136904298930391) (lf 136904298930391)) (lf 3195179) (lf 900819985864507432))) (node (node (node (lf 1155085) (lf 1008916279237083180) (lf 1155085) (lf 1155085)) (node (lf 106115624272048) (lf 1117015865776078912) (lf 106115624272048) (lf 106115624272048)) (node (lf 13208400242012121219142) (lf 1130525564072607792) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3375473)) (node (node (lf 1269787) (lf 1026926274868150324) (lf 1269787) (lf 1269787)) (node (lf 119310502109321) (lf 1035945570495938646) (lf 119310502109321) (lf 119310502109321)) (node (lf 2056439) (lf 7969660049559096819724) (lf 2056439) (lf 2056439)) (lf 7822194192156302082076)) (node (node (lf 12282290339) (lf 864791188308705334) (lf 12282290339) (lf 12282290339)) (node (lf 14430134419) (lf 1130488178260787212) (lf 14430134419) (lf 14430134419)) (node (lf 3547567) (lf 8781623050071129653290) (lf 3547567) (lf 3547567)) (lf 8486421093999130017820)) (node (node (lf 12282388643) (lf 1080980466318344250) (lf 12282388643) (lf 12282388643)) (node (lf 1794139) (lf 1130534358689366042) (lf 1794139) (lf 1794139)) (lf 3522871) (lf 105560230330408)))) (node (node (node (node (lf 286739) (lf 1080990361923141672) (lf 286739) (lf 286739)) (node (lf 135801968320663) (lf 15033417786) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305037) (lf 134701180829732) (lf 15101305037) (lf 15101305037)) (lf 3195211)) (node (node (lf 10134659219) (lf 1117015864433901612) (lf 10134659219) (lf 10134659219)) (node (lf 55530505183301) (lf 1080987069293920328) (lf 55530505183301) (lf 55530505183301)) (node (lf 136354878750920) (lf 138001863196740) (lf 136354878750920) (lf 136354878750920)) (lf 3359103)) (node (node (lf 1946329101) (lf 1026932871938015284) (lf 1946329101) (lf 1946329101)) (node (lf 42336231399437) (lf 131956428750960) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523800631) (lf 6494019608349008805910) (lf 8523800631) (lf 8523800631)) (lf 85770363109404)) (node (node (lf 1417261) (lf 1008916279908171830) (lf 1417261) (lf 1417261)) (node (lf 1761367) (lf 1130494775867523092) (lf 1761367) (lf 1761367)) (lf 3227925) (lf 1080949680932519964))) (node (node (node (lf 1409392645) (lf 94565113954348) (lf 1409392645) (lf 1409392645)) (node (lf 32439015923739) (lf 8855337980866691924032) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709958095064) (lf 1130511269750145062) (lf 123709958095064) (lf 123709958095064)) (lf 3277145)) (node (node (lf 14295474325) (lf 900819985864507444) (lf 14295474325) (lf 14295474325)) (node (lf 117111747289221) (lf 981896877409255500) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129856929895) (lf 1103512764146368586) (lf 62129856929895) (lf 62129856929895)) (lf 125351036928011)) (node (node (lf 3422904355) (lf 117654858416180) (lf 3422904355) (lf 3422904355)) (node (lf 778319) (lf 137997836353544) (lf 778319) (lf 778319)) (node (lf 1121531563521802424) (lf 8191120065332397817882) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1026906483658801180)) (node (node (lf 1062946280693858444) (lf 918839882200645690) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1108007568553951382) (lf 1103472078725873686) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3293473) (lf 109955995041832))) (node (node (node (lf 1122313) (lf 94566456180780) (lf 1122313) (lf 1122313)) (node (lf 69823216705591) (lf 1008923977160769600) (lf 69823216705591) (lf 69823216705591)) (node (lf 55531981545509) (lf 1130534359763107882) (lf 55531981545509) (lf 55531981545509)) (lf 3408231)) (node (node (lf 12416376969) (lf 125351036928052) (lf 12416376969) (lf 12416376969)) (node (lf 4899528773) (lf 1080980466318524500) (lf 4899528773) (lf 4899528773)) (node (lf 132507124990128) (lf 5534689831825006821388) (lf 132507124990128) (lf 132507124990128)) (lf 963856087935942684)) (node (node (lf 125355869642914) (lf 125351439925300) (lf 125355869642914) (lf 125355869642914)) (node (lf 5839167571) (lf 137997836664840) (lf 5839167571) (lf 5839167571)) (node (lf 3219847) (lf 828759099599880230) (lf 3219847) (lf 3219847)) (lf 864776898818342940)) (node (node (lf 1369155863667154988) (lf 1026930672914726970) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 16711885015) (lf 137999044313114) (lf 16711885015) (lf 16711885015)) (lf 3178801) (lf 119852807700520))) (node (node (node (lf 95118293049477) (lf 1008918478260371500) (lf 95118293049477) (lf 95118293049477)) (node (lf 12953518256) (lf 1080969471202246720) (lf 12953518256) (lf 12953518256)) (node (lf 15504007335) (lf 138001461477438) (lf 15504007335) (lf 15504007335)) (lf 3482023)) (node (node (lf 10404369013426366930954) (lf 1116998268757737524) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1663051) (lf 1080987070501879898) (lf 1663051) (lf 1663051)) (node (lf 2056403) (lf 972878683977744396) (lf 2056403) (lf 2056403)) (lf 9150359765465805717532)) (node (node (lf 26940786663461) (lf 981884780365168694) (lf 26940786663461) (lf 26940786663461)) (node (lf 1744981) (lf 1130494775330652172) (lf 1744981) (lf 1744981)) (node (lf 3227913) (lf 972881985465417790) (lf 3227913) (lf 3227913)) (lf 954848890023739420)) (node (node (lf 1387137825643986964) (lf 1026938369496236090) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1558297154224275530) (lf 138000118136864) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3309887) (lf 963882476215304232)))) (node (node (node (node (lf 1204357) (lf 131949851967528) (lf 1204357) (lf 1204357)) (node (lf 9076653868811560468630) (lf 1080990361923141690) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832738461) (lf 1103503965503078436) (lf 14832738461) (lf 14832738461)) (lf 3211601)) (node (node (lf 12013723795) (lf 1026915281496997932) (lf 12013723795) (lf 12013723795)) (node (lf 97926090784102505085681668) (lf 1035937872572366920) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1630363545429098570) (lf 1103512763743715396) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3473791)) (node (node (lf 120956816408724) (lf 112158642372660) (lf 120956816408724) (lf 120956816408724)) (node (lf 130305886871749) (lf 1117019159881777254) (lf 130305886871749) (lf 130305886871749)) (node (lf 16712130791) (lf 7010555464011580047382) (lf 16712130791) (lf 16712130791)) (lf 7822239228152575868956)) (node (node (lf 24741897609229) (lf 900819989488533558) (lf 24741897609229) (lf 24741897609229)) (node (lf 47834326425623) (lf 134702523645972) (lf 47834326425623) (lf 47834326425623)) (lf 3211543) (lf 918828887084204072))) (node (node (node (lf 4630814725) (lf 819749694074175532) (lf 4630814725) (lf 4630814725)) (node (lf 483373) (lf 1008918479602548800) (lf 483373) (lf 483373)) (node (lf 1859683) (lf 1130514568285077542) (lf 1859683) (lf 1859683)) (lf 3162463)) (node (node (lf 1237015) (lf 123157516566580) (lf 1237015) (lf 1237015)) (node (lf 7822338331541218279556) (lf 1026932873683042380) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 69826572574799) (lf 1130534362850115672) (lf 69826572574799) (lf 69826572574799)) (lf 136347495383051)) (node (node (lf 12013838499) (lf 123159932780596) (lf 12013838499) (lf 12013838499)) (node (lf 7449731147) (lf 1130494775062216712) (lf 7449731147) (lf 7449731147)) (node (lf 2007277) (lf 972878684917268506) (lf 2007277) (lf 2007277)) (lf 1116978477548388380)) (node (node (lf 1958065) (lf 123158187737146) (lf 1958065) (lf 1958065)) (node (lf 66526426882121) (lf 1130500273559961622) (lf 66526426882121) (lf 66526426882121)) (lf 3227943) (lf 119852807651368))) (node (node (node (lf 1188989886728839172) (lf 8412580083304722071596) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 1432213954964701238) (lf 1008926176184057920) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 195719848296484) (lf 1130511270421233712) (lf 195719848296484) (lf 195719848296484)) (lf 3359083)) (node (node (lf 14563844233) (lf 136347495383092) (lf 14563844233) (lf 14563844233)) (node (lf 4899528713) (lf 981902373625217110) (lf 4899528713) (lf 4899528713)) (node (lf 811091) (lf 6124985642184786214924) (lf 811091) (lf 811091)) (lf 85769020833820)) (node (node (lf 125355869642884) (lf 126450951569460) (lf 125355869642884) (lf 125355869642884)) (node (lf 6107619411) (lf 1130522262853320712) (lf 6107619411) (lf 6107619411)) (node (lf 3285391) (lf 101166210400294) (lf 3285391) (lf 3285391)) (lf 1008916278163341340)) (node (node (lf 16174817457) (lf 1117002666804314170) (lf 16174817457) (lf 16174817457)) (node (lf 136903762026697) (lf 1130500273828397082) (lf 136903762026697) (lf 136903762026697)) (lf 3309873) (lf 131948912001064))) (node (node (node (lf 94568470126724) (lf 8486457131592242069548) (lf 94568470126724) (lf 94568470126724)) (node (lf 5033746499) (lf 1008918480139419720) (lf 5033746499) (lf 5033746499)) (node (lf 16175128805) (lf 134704671424600) (lf 16175128805) (lf 16175128805)) (lf 3506547)) (node (node (lf 119857237680274) (lf 963880277192015924) (lf 119857237680274) (lf 119857237680274)) (node (lf 99739700883462732043010058) (lf 1035947769519194202) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1728691) (lf 7010438369321756573716) (lf 1728691) (lf 1728691)) (lf 864776894657495068)) (node (node (lf 1333091880732508196) (lf 100062672142390) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1531272257522516036) (lf 134699570216972) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3178765) (lf 7969903274725300846660) (lf 3178765) (lf 3178765)) (lf 1008926173768138780)) (node (node (lf 34638307581975) (lf 123159932780602) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610379350171) (lf 16442245152) (lf 122610379350171) (lf 122610379350171)) (lf 3195205) (lf 1117009263874179112)))) (node (node (node (node (lf 1597587) (lf 900814488306352172) (lf 1597587) (lf 1597587)) (node (lf 16711688377) (lf 8456585274) (lf 16711688377) (lf 16711688377)) (node (lf 1576312102422495310) (lf 1130496976098770982) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 3375445)) (node (node (lf 46732801187861) (lf 1080958476085968940) (lf 46732801187861) (lf 46732801187861)) (node (lf 117111478853827) (lf 109959619362888) (lf 117111478853827) (lf 117111478853827)) (node (lf 13355938164155175485482) (lf 134704670638150) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 105557411659787)) (node (node (lf 158333969637404) (lf 1035944469373550644) (lf 158333969637404) (lf 158333969637404)) (node (lf 121509793800333) (lf 1103458883646619656) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577781943) (lf 855785094336987158) (lf 16577781943) (lf 16577781943)) (lf 819740901202378780)) (node (node (lf 97318390292621) (lf 1026943872557416502) (lf 97318390292621) (lf 97318390292621)) (node (lf 103367511405016791359471638) (lf 134700107087892) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3326231) (lf 123156845396008))) (node (node (node (lf 13221568645) (lf 918828887084318764) (lf 13221568645) (lf 13221568645)) (node (lf 532509) (lf 918839885556187200) (lf 532509) (lf 532509)) (node (lf 6913024035) (lf 1103478677137915946) (lf 6913024035) (lf 6913024035)) (lf 3514795)) (node (node (lf 1252047979033059346) (lf 100064014286900) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 8412670172896167501956) (lf 123159530258516) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13503521126143666995278) (lf 7969732104954111623176) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 126452293746699)) (node (node (lf 55528894275619) (lf 1117012562409111604) (lf 55528894275619) (lf 55528894275619)) (node (lf 7583948873) (lf 1130500272620437512) (lf 7583948873) (lf 7583948873)) (node (lf 69826438225983) (lf 828753601907441700) (lf 69826438225983) (lf 69826438225983)) (lf 7822284264148849655836)) (node (node (lf 1564839) (lf 1080969471201902650) (lf 1564839) (lf 1564839)) (node (lf 123709622509781) (lf 1103489670912180246) (lf 123709622509781) (lf 123709622509781)) (lf 3375401) (lf 7113965608))) (node (node (node (lf 106507) (lf 9150449846254446313516) (lf 106507) (lf 106507)) (node (lf 4362592289) (lf 1026943873228505152) (lf 4362592289) (lf 4362592289)) (node (lf 9003074083391570215076) (lf 1130514568956166192) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162479)) (node (node (lf 118757323341960) (lf 954868679756480564) (lf 118757323341960) (lf 118757323341960)) (node (lf 48933166948361) (lf 1080987070233444438) (lf 48933166948361) (lf 48933166948361)) (node (lf 2056437) (lf 7010429357724455305228) (lf 2056437) (lf 2056437)) (lf 774704901707366428)) (node (node (lf 1324087979945549858) (lf 136347495776308) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 14295916739) (lf 1130534357481406472) (lf 14295916739) (lf 14295916739)) (node (lf 3416479) (lf 1071957877524906022) (lf 3416479) (lf 3416479)) (lf 900805695837372444)) (node (node (lf 3557187619) (lf 112158642372666) (lf 3557187619) (lf 3557187619)) (node (lf 15101272265) (lf 137999044624410) (lf 15101272265) (lf 15101272265)) (lf 3473717) (lf 954868679756480552))) (node (node (node (lf 18120032266) (lf 9150548925446248644652) (lf 18120032266) (lf 18120032266)) (node (lf 15235326147) (lf 954873079279550536) (lf 15235326147) (lf 15235326147)) (node (lf 16175128777) (lf 138004682702958) (lf 16175128777) (lf 16175128777)) (lf 3424633)) (node (node (lf 1286173) (lf 109958276907060) (lf 1286173) (lf 1286173)) (node (lf 119860459299010) (lf 1117018066946818148) (lf 119860459299010) (lf 119860459299010)) (node (lf 2007253) (lf 8781623037976501747732) (lf 2007253) (lf 2007253)) (lf 963856087936040988)) (node (node (lf 58827831877675) (lf 8043645207327418089526) (lf 58827831877675) (lf 58827831877675)) (node (lf 1531272257522401300) (lf 1103512759985618956) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3162383) (lf 1080987066341130268)) (node (node (lf 11437512780695877238806) (lf 1080983764853276730) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9224371956933029675210) (lf 138003608223776) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3162439) (lf 117654858416168))))))
set_option maxRecDepth 524288 in
private def p24416 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x180c703ce0700a938a603f82c50b06389e33c86028ccf199c0e64e258a9615fc03f4e23825a0582710cc5b08ca387e13b82ca914f018c0dd8c40913f0cec62d48999132227c25c88a69c3b021c7064e1b80a2000c05c4e0b8662382a704ce0900fd386603481cb0ba315e434585d09c2f384403f4e0d9c1a01fa70ac6790b31384e5398a6f097229b2708c5991c1f19e42c14e0d867e1612705c07f099238262c381cf0baf15642eb4e07800e0b12702c4951785380e030806317a9380634485949bff01fc2b4c5690ad537e61cc80be9baf13240e6454f830a153c2e34ba782fe1f6425c87d28aaf051456e4181830206d4635433f8aae166c05c4181867e060429981c510d706ec0d4456180fe19b42c1825d0aa6096c2db81f102bd0cfe0df8df90302068c635833f16be06846278c3d1bae018c0c7886b04b609742b0433f867e03fc6f48ba717cd375e19f80ff1bd22f9c6fc8181034631ac0df8c3d02e62d7c5d3cc7f01aa30040808ba6867f0cfc600454788f6054a19fc33f03e231fc1028bcd0a8e2e0219fc33f16be37e40c081a1189e018c298825b1bce0974067811f179a169c2a3854b0afe165403f80bb0abe0e3c2158cb8867f37e40c081a1189e06fc61e81a318d6018c435825b04ba0cfa435cdf90302068c63581730342313c09681f11bae21aa6fec6890b6937ee10c826e9bf306040da8df4970302e45c085949bef1a2c2d14df58a6606ec0d54df38d1217fa6f8c32d00fe37be2bf854b0c2a0d0a2a7c54f1bdb160403f4181830231fa6f5c11f00fe15a42d34de98a6203e26f3c25b1bcb06d41374ddf80fe37762bf8b818a9622962d38120830306040dd8c4f00c614d40df81b5187a31ac0c88195183a2e04021807701fe229412d825d18020cfc5af814d01aa00746ed8116867f05cc08f85a70b5616b42a585530aae15fc2b785d500fe016419f81d0914b06ec6278181036a31ac0c88c1d032a2e040218077037e30f409681f1040a22945e64dd782be16d42a5856b1bae000c02848a58086053400e8ddb17ce021c4528dd701aa2d7a6ebc1730172057c6eac59b0cc216e2452c535022d222605c80510f471654344856a8b1b16a4113c68b0b1906060c08227037e06d461e8c6b02de053c60e469b8d2219c22a3c081010e22220c0c7a30f2606ec6278181044e36f421d869b0a621e743d48247114a096c0f881bf187a057c2db85530b0601fc2af82f30a8e125c6e8c6930cb31a3432c48a598fe097434d82650ac231aa450c0cb04dd226e2dd807f0ab2161a0abc53110d1053e0a7801902ad2206096815e90d737545e64869812a03f2336c1cb0ccf01fc2e785698d1215fa2b0c1cb0b9e152c2bf807f065a32a22afc3391951089e2af8247037e06d461e8c6b044e1e9c6c487a8844f05cc5af8c7f1bba017406d80cf1bae089a2afcdd10ac2157c2968c7e8ac3157c123886b11521584175848508f62d7c63f88a511361e9c101850b187a150c0b986970996158e2b1866c8ac321ac45488a1048e21a44408b5f0ad211dc44d843d0a16199c32885610d2a150a333c2d708cd15a63d388a90a6a091c4528ddf0996199c2b4868f0a8e223c6f1c4190861377e0e4885f043231fa440cddd00b921ae2af83b1048e3764435850711020f244484ddd8a6613b426f803d007e117a435c2470abe0ec46ec8ddd10d6228c292867b0ad219346ef88a708ee227421e846705ae2d7c1678c991bc300fc02e4ddf8abe0ec4292867f0ac219ac33d8569048e37646ee84cb038a22446ef889d0f52072443084ed09ce11d4101826e9bbf193443588a3087a119c16083c91101377645183b105d6121423d8b5f114e22743d48505087a149433d867f0ad21584326866b08d205cc2654dd98a0637042a1455f8abe139c26f821d0a5d32de00d80210299157e6ec8247044e157a444cddb17cd157e4348cb705aa32a2113c5311bba121c23d8879114222a4444884d11360d44285843d0a861a4c2af86590ce6126411384da9bb337546ec4ddd8a6a13bc26f82a90709376e29880fc9bb3091c6ebcbcd196e13bc2738d891146375c435847b113a10f428285270cf615a43268467072a0eac4404dd78a62222c4278cb70a6a13bc26f83b70772220443d83871b5e02a407d86f101d22f9a6c4c5031b1137561028c7e9ba7140c2934dd184b6087c63f4dcf8d1e15a433d85268acf159c2f34dcd89fe0f0c2974dcb8c4a14a42b2c5650d0937266da8dc19b821a3a6e3c0c30429371628185449b8719f42eec68d0bb937062b4867b0a510e7628882c1073936fe28d84fb043614ba6dec847046a20aa6ddc5030a5136e609b80229b6f04d402181509b6b143c2a24db38d22178a6d8c0af022d36be27f835b078a105405783869b5b08ec4154dab86a20de26d4c6ed048620aa33ac67509b5189e34886269b4f0ecc6d2c34f06ed17ae34485ea9b4718141d1c6610b3504e61d18424826f04dc09c84f89b430cac1a346378d1218da6cfc2e900b936761a18d9b8bfe36663448614875b139c1d489f2874f0eb427583a69b2f2d4c1f58b5a9b2b13bc2718d93882e14f26c8c52708a6363e33e86438d1a190a6c6c40f0a79362e17883f29b13149c2a1867b1b0f1a443474adf95820ed456f4d858a1214a26c1c74b047226fa6c0c35f06c2008a6bfc3411565) (q (ReplayFast.packedGroup 6 0x12f45e78bd702e62f645e9821901b2032c1018ba917b6178c1308a52897b2f5c0f8838f01862ea405e85950d1215ac3478b2b02ea05cc5ec8bd117a60364023813317c6054c25e845d005a2f72347c0d517b1137e29a853109bd18863478e670d1e056c27884e70c42086410946218d1e08143108b84914f18742f8857c8d1f1a3c1028b8501b22f62347c1b517b614d421a8a091616092c53145e397c614d4298838f07262f9426fc435084912f61708052840b08145eb8535013a045c5ec815b043212f4082856917a2137c0d9815b17b208643ea8bd31cd205c40678b2a89bf08140da8bd6897b1d241198732840b14d404e8117040a1c241a5c2350e6508165e78535013a045c0ad8bd9043207c43ea84df09de041434783870bc609840e48bdb040a2ea406f84bd0072165402e80790d120b3418486150695178e2f188ea8d1f02745e7815b17b207c43ea80d301b62ea459584bd02e616545e986890406169c5ed863384c2048a2f1c09f149115a60d18e428abb157430e45658cde17021d6c2d700fe15a40294231802e00e408e80fa82b70eb411883ad02b6093c73943ad82b626a47358247075a15945d485e30c43032c13545e38aca2e14504853509be13bc2f189e507aa0e1a2f1c535022e1ccc04f88d28acb14c407c8b8902ae0eb40ad89a91cd6091c3ea85350aca2eec469826d023a178c1d888a68bc72f1c06d8b2902e22ec40d182411091159646983ad12ee287c287815b135239ac0ed81ff1776178c10f8691143a19ec3108528875b25dc50f850f0a6227f40ad89a91cd6091c27780b70aca09ac10f8a1d0d1e37a44f989e506a21884294867d0d1a18cc1d683f093e7287c29889fd0a6a137c27783871b5e0ec44f9852906ae106c33e85e707e11a3e0ad89a91cd6091c4bb826d03ee06cc5e9456582b626a473582470aca287410f826a8acb25dc50f850f0aca18861d88535114d159604e853113fa14a433e868d0c4215946d589e48acb02bc46982430e6512de2b2862482b7056c3478bbd0a6a12dc453c435141112de63780b714120f8425b82208d1f379c0ad88d304b61f5434788a702ae12de29889fd143e13bc10f84b71439229e29a84df09de2e1408b8733013e27941c383d514111a3e5c48bd9171217a45eb81bf17a605cc06a8b2a8bd3099412d44b79ba619ec348868f1b8a0eb620c841b13e60eb41e48a0882b7056c118c2351175056e11985e902b6379c637415b846239cc11987d50a6239c413281bb038639340ad8e7502ae376c00e8017003e02040a68307031e39340c08c63114e05cc25b8b3a914f229c620889f0a9d318e0c0853101b6382c5db88a71882318c0c285c90cf2166405d838f072610ac6334e0b896e31240328e0a9ceb060429a8bd717aa05cc595803d096e03540c78195022e01dc5b34e7184622f6c49d8c530d3314c407e80f90a6a007400b80910d32053249dc1c504d91a660d1811c8bd308d447545e78d1a18ca118c2351ce639d44af82310a6224ec28785350bce17cc34c85450832106c4978947078e10ba118c1e11cee1a4432085311276143c3ea853303fa07ec05b815d12ae11e4240894f11fe39c46da86930d1a17a43198231046e08e40be83f1105e1c240d684d700ea114414789129ce314c449d84e709de39c273bc5311276143c27384ef0bc61a3c0fe8545016e39c620c841b125e39c44a34e758a1e14d411a85270cf61a443478dc5083210c44a34e73846a2582738c3c7075119fe340867e9cdf161c03f4bbd97b6055c5de4bbb9776055c5ec4e6d8d1a1882732c3c9085d1f563ea82350f7d26a612e89a91cca287a735c9a9137939a65e98bdb09e2139c5d4821703ee26a44bb4e6784ca2f624d4c9a90492093c53849a99352092c4c24e65849a25da731c18d1cc300746ed4e5f8a62024408880fa9cbb1a443478dc49cb72f5424a8be09133070c0df8181038a13b42738533099e132423a88989b2f365c5954c0582ea30125c4c0911bb52da611a86de820b04145b48b6302022d9a5b4c10902062e12082cb89179e04145b44ba78472213a2dcc21f043a096a25dc849046a20ba19fc33f097512f605c808701062e1225dc5850b7201fc25e8164896f018c25d84b1096e153a25dc0631c12073c25d85cf030a158634485c48aa708d441a454b80fe160c2a985b70afe152c2e7812d1c4622042b0846103e22e9c12d881504ba12d40e84e59825a11940b24e578cf216da72ac16f02e62cca729c5ab0adf19e42b74e4b82e6392a726c181037e0cc47298e4d02ae08145e9825b17d609740658b8f020237aa726c1bf1c9a394e03181bb183d39360df8bb303020cc403f857f0b06152c2a985a70b322fac72680b903e2096c12e81229ca303fc08f40bf80fe384405f4e4d8102021c7264e4f8a620e3c1cc842b187539366ed8bd29c9700a40284e49986e119464e45798d1615e2723cbd308ca2f7a722c4530d37136c34d864095f712d42578afa9c87010c03b4e359c6a38e2720c68b0b8d383e70785b69c7f12c457b4e3d8afe1a242bb4e3b8332073271cc03900ed38de50c84b1142938d629a8e338192045a718c535007200ec08d4e07866e0cec64e45b58c12157603f855d0b1115662da85bb0a9615642b586071c0d38be2a98e2d8b0601fa715c07f0afe160c2a585530ad6) (ReplayFast.packedGroup 6 0x180c6248c1f188e119475f459d84a61674658832b00c201fc2c186790c0632a464ac27719030b5c29882c3183b0e3c2154c198afe1a242b58c4f037230f47408c1c8b3b30642ce455f82e607dc2af4c19865a0cac64e459d80c201fc2c186790c061674331c1bd188d1676298842b071e3ab413b82d70585161e043825783ee02fa129ce9104a632943318587191232e412b833b00c204b40da84650b3a226a2c3c061045a32e42c38ca5067601fc2bf85830d1219e42b58603190232646338c190a6613242678a210972286a60cc07f0b0619e430185810d16171c71582c502ea004c1398c1903063254099845d0096063c0a84c998b0e32e4652833b00fe15fc344856b0b0619e430181b3190332e4652833b187611943c6cea50589198e74882531972329419d8061189a06e461d8465037230ec2c38ca5036238ac2cec17318cd161e16b8ca4898330ec65c84ed09ce329423a825f88ca285212bc1bf1875094e3c68e9104be095c1298c8b067a018403f857f0b06161c34486790c7618543018663190206fc6298c851d5613242ce84c0990306cc12b459d85ae16743ecc4af0691167616b85310b39094e030822d03660cf403f82530afe160c29f86890cf218543018a1f0a620cf429984cf144212bc2648c5b05ae16766f88eb684a70cf403f85850cc217b42c186790c0615fc34486150a6632a46358eab099e094c51081c90fb1095e748825f0f1a095c6458531060e09ec138833d00c201fc2c186790c0616740da8eb91c5e1194760459d9d22322c6428c2b0b3a320212bc531060e09ec138830306120cf4030822d00fe139c276847504ae14fc50c8a1f095e3af212bc5850cc217b42c186790c06139c2768475067a30f46548c9904ae0b4c20d82c29d8339346134eb999163214619854b18b53aae16b8eaa84af286412b815d0fb13aae298841b058637c61a1827106120c123c6c78d1be206e40df8c429be33a443c68c8b04be0cf403085311be206ec0d88307190a30ac629827b08ca05cc75c8c80991706046454df1988e097c2988eaa8f1b097c298830306121e340dc8df1188d1e3612f8531060e008476081b1031a3a44273853104be13b423a830704f60c0c19e806100fe15fc344856b1d8614fc29a85330652133c03a878d01d2287c50c84af14413b0e61e8ca918d632640b9802d05a60152760ce911d82313a3c7c02700d91e363c7878d095e1e22760c53f1d22139c2768475188e307c232822514313abe65884ed09ce3b0212fce9107d632c419e806100fe161433085ed1d5e312412f8c87037e06d461b8c5f0a9705cc2a54ec188ea392450c4eaf996214cc0dd81b1190e133c62f853f09920894510425f87d632c41f5825f17f13a462988e911d5e0c1c652827b192a00b41698061065a06dc0e08c67187605cc7544eaf9d2232b4030832b036e07040de8c6718763abc6264ebf865609dc75bc2d7058938be19c8e2f0c0616dc16282d3185e315c096817302c1171602a856b0d121714759c19303053a460e081b707d601842988e911d660c0c183830904f63adc23084c5098e3af2754cea900fd3af6030832f1be201fc647857f05ba3aee344861506893ae61698e2a9d6f01841978df11866316c0968eb582e6226a759cc5f186e0cbc757c12d02e601fc44d857f08c21a2426285cf098e064c0e64e91837a3aba5bccb79035606547484eb18006014a757ceaf188d22660c888989d5f0fac2988eab1d5b06f46244eab86060c246f8c06105ae37c2754c5830ade0152753ccb907322f32752c00700a516262c4807e9d472f2c1f58bc29d430cc46544e9f86120c0a74ec02b00a53a6e16b80529d33178c72dce5b17cd3a5e24a82fa9cf339e45ee4e958ade18620c3c4950312061c007824501d50bd61168011002603c417a81889d2700ac0ba80509c0f381c654833319613a46130822d10753a3e7018bd5025a226a746c33917bd3a2e16b83489d1308b44fb459d88ca1672743c2d70685097e29f822d04be094a44dc89b02c13a16198807e8ce71a3433984da933b14c44ce8249049a280a4bfc53112fe297412789b49d07165434485a702453a060b8802b00a139fe11682509cfb01442e9c56f0ba539ee6ff8058983b313c0ce8c1c9cf30b5c73bc02d00a52e3e013802916de397c5c74e1b8b06018c03f488984c207422cec2d30589157e2af863b0b76057c00780051111157e2b9859d1c350cf619e855e9c1f383c0b1499d8a622674125896e9ceb03fc0904e738cc217b2738cc5303ee2eda5c0cde90a6203f404080ff170126a64d489bc8b9b18ec2e6419d826a06722fcc6790bf139ae09a81aa8c1317c43044e69846a1c8a71ece3d00fd399e02181a1026a05326ccc07f069236642bf4e0b988208b4629419d833a06326f3ce53023d318e0348be380a62f662b7857a978f021c05c4bbb920a08d44ec4b89940608d44a04b8586a20dda585c063030527ce11d823311a515962b286828b83257411a8a1a82ef1a0c33785c102ed1f566ed80910239178e102815b009e1f542f1821913e6234a538c23711a5294e11a8848949314cc50ec1af036206b24f9c23311d51f560ad8205009e178c10c868f846a08ec4de4621846629c22f1c1571712037225ece150b5508161028b85097a1a3c59544bd8faa056c1028b850c42))) (q (ReplayFast.packedGroup 6 0x307c5da853f03ee269a57bc053058625fe6f9856a913f01942da8ebe8cc730ac645853109da139c23a8c8508ca2bca307cdf70c01061e4ce897e811b09844bf408b913e31aa003c00701160cb41988ca9191e070c62d8331065a32a40c38531186632140b981bd19423112045c60f000e022c04681bf1bae0602046c08d0c1e198c64281b9000e14cc04584cf0c1e061c2988ca9188e132411689fe8cc7023400385330116133c307818709da139c65484751c550236003860f18b5022e0e1860f030e018457b808b03723214623807f045a160434585a30b8e03c40078eb28117183c642860f095a001c0c380610a6201fc2c0868b0b46198c11689fd140603c4007808d01162bec4fd843d0a16119c608c6730c9d2bee6408c328cc7183c3314af7800e316a307c007030e14c427684e70a662bec267860f037e060423a8e2b1b3a308c2328e3f15e5183e57d8af70372061c0038533099e383c16b80610a6201fc2bf85810d121a2c30a860f1c16322c62184c918220d1474f8c869c172bec57b81b900c201fc2c0868b0b8e168c2bf86890c2a15ac0c380070a66133c70782d71c1608b47084e0b942e313a57bc00715f6061c030807f09ce13b423a8533099e0b5c298857f0b061a2433c856b0c0620441c7842b15ee382c715c4c91b39382e7178c3c95ef139c27684750a62314c6118c6b18ce14fc2328af695f7070c0e082d700c238ac03f857f0b021a24345856b0b46382c57d822d185638be0b9805895f7061c0308afa9c170184003807f0b021a2c2d1857f0d1215ac0be81871c162bea715ce2b05ae06f4030807f0b0619e42db85810d16168c2bf86890b9e15ac0c38c1f188605cc17a805508c2000c00284c501e2057c263824903a138ae00381bd188138460c380610a6203c44ff8003001e01540e381829c1f14c47058c6b13fa280c25889fe9be3319c1cc8bb69b3b14c457e8af909722bd2650c22d0f9d001e0d980069833125464e4c1184ee3a5a442c53113ed17161cc80ba800f06d400345879c1e01fa17dcc8b185614c427684e708ca11d457989fb15ee12c40d88af5188607540bf8884800f161c0038c2b05f6061c298842b036e0e3c6458c850a6213b427382d71022119423a85ff15ee171457947d98d16183a003c0070b0f0cb419881b71951001e17d853108560e3c0db806100fe160c33c860310221604345860f0b8e168c2bf86890c2a15ac6198ca90b0e2f041d08ca105c20d0c184800706063272003c18700c2001c74b87d890230b5c6ce42fb85f6321417d8187036e204257dceb101e120462988ca5195214fc501822d0fb306c462342f580fe15fc344856b00aa001444d400780c2001c17a8055188e05c40ce8c1085f7061c030853109da139c19682d7036e11d417d8c2b1022322a17dc32d00c201fc19682d7036e160c33c86030b021a2c307857f0d1218542b581870a62306417d8303060e0c24138834515f63ada17dc2d7065a061c0308ea51d6e39243ec82fa983314d421881870a623a2460c4d9d85860b2413882771b363924658481188ca01fc57b8af30afe171625885c484a706c46214187830e06fc6ce418784a6061c4088c8b1b3a06d46ebc533099e13b42738c3318b611d40b984c9101d367612981871909326603f8e11017520460c382530386321217ec053000e0b0a129c811030e018419682d704a6070464581bf18a613246cc425385ae0cb4408853104a610ac1c7818700c23674645807f19320bf26cec2d7065a070c0de8c431856314c09681731b3a0b0c13882771b36321a6cec5ff0c0e1a2431d86150b760d240b084c708c21312408c1b31021366e29883069023094c298842b071e061c0db8c8b05ae204417e833b00c201fa40bcd9b06910bf619d85310afe160c34486790c2a180c1a182c305920c2413882fd1c91204616b8187036e322c19d853104a610ac1c7806104ee16d4161480f901e204425c88169933160c33c86030afe1a2430a82d71d7e11946118a1789920d222e2c6890c2a0d222cece37142d061e2ce822d030e32646ce85c5191f0cc40e08ca88b8b14c4183827b191e01846198ea1036e316c0b9812d005a0b742e24d9d865a32662988187060e09ec181830900c201fc2bf86890c2a3a1c6478c9585ba0d0a0c3c187065a32741958186985f09844de41878b3a018403f85810d16168c2e38c2f192a061c64e4c95985e32a40e08c9d0b3a018403f85810d16171c2bf86890c2a08b4619812d03120bc465481b7190213142638da09903118444d817318b5161e0308586985f1674030807f0b0619e430185810d1608b4129853108560e3c16b82c30b8e168c0308011002603ac1228182830f08b403081868b3b094c030859d185e31140de832d1d4131161968c46985f14c4215838f060e09ec1388c45037206f40d8807f0afe160c34486790ad6180c7618c2f1bae30ca617c2c305960b4c2328c2e988b14c4183827b04e20c0c1848c47188a32041698d9c8b3b1674198825300c201fc2c186790c0632640dc8c49192a311a64cc59d04a632640d88df100c230cc03f8dd78afe1a242e7856b18b605cc6eb818f031a04d47408c109be3018403f85830cf216dc2bf86890ad637c461b8e4918be05cc0b0800500a137c6030807f0b0619e43018c949933018403f85830cf2) (q (ReplayFast.packedGroup 6 0xcf65f78c1f16e22ed4186810303ee1c5217dcb7d17fe0bd6081830d0e49015629a8431000a015212fc53112ee25bc178896a84a7035408b40bf836202fa0cece3d00d902fe0ce81b704be139c05f800509de094c5a38c871916125433183eb191231bc06d83ab09bd094e27381b709da11d40ce825f09e202fc10b822d04a630dc5e18cb11c9207dc4ba4253833a06dc12f80bf04a614c427384ef0d7d06760db825f09e2139c05f82171886307c5da81f709da139c6238475188a08944ba40bf817e06dc12f84e709da11d40ce853505ea321c6158c8519160bec2328495142a03a4719878685eb139c27684750a6208b417a8c37193a32c475784650a7e167465681d7085626ec12680c312e90bd629a853104a6109c21583a10869094e1168253092a287c29f84c084a714d465c83eb0862094a12fce5b0409094e2988e88833b001427684e7166e2d1c5a98b5f045a125423a825f169d058e116853508620fac44240bf836e380c6248c4f066e01fc6278337000a2cec2c186790c06311c13b8c45058a0b540688c4a80ab365c44240078cc21642002c005037e06742988163033a02fc002800717a62f7c5eb817300aa060419d846503763a3a0cec005037e0674002825306620602129c1c30009067600281bb033a018c0328c48833b001c2f180bf000a06740dd81c303f2060403f857f0d1215ac44f84950a9630da0cec0050376070c6eb40bf836a00160038531000a2f6c07e801f067e001c00285e3017e30ac0dc8c43092a070464540bf833a00146298007177a2f6c29880fd01222e6c725856b0d1216542bf8065010201fc05d8335071e10ac6444005800a02fc0dc81c10a62001c2dd853104a6058c00385311752380c5f3833b00fe160c33c86031b3609c413d8bdd05a60b0c1c7839908562f92129c00702ae380c5f3833b00fe15fc344856b1b3609ec73c40bf833a001c05f8c5b17be30cc0ab855e817f06740028531017e058e07e801f060d02fe02a800717ce2f5c5e98e47067605cc6cd827b17ba0b4c005c2f50ab2002c0b04055800e06f46cd801f04f6376c5ee8bd717be2f4c701802d05a605cc02a856b0d1215fc196807e800b02fc64e85ff000a02fc00385e3037232a424a8c46800b067405f8c8f02ae00145c18c5a800b17fc0ce80bf191e055c27884e7042e094c1958e63031e019429880fd010237a407f815700fe15fc2c186890cf215dc2b5859919420cf40028b8f00d22dbc02881a118090016032807f0b0619e42db857f0d12173c2bb818f000e178c0b981cd0cda12bc4ce889b02c60bc4002812903ee01b45d881a116c90cf65db8bcb1845094e19e8ca8817f17fc0ce80070bc602fc0dc81f91bae14c407e80911c0e094c6248ba100c600a41d6425380ca01fc2bf86890b4e15ac00385e30a6203f40488de901fe094c24a8c010b0f098408f425799022f320fccc5f1882125463540bf8bfe382c29884e702ae13bc35f85ff1c16055c29880fd0102381c2c3807f0b0619e42cc8b810bfe067470581570b0e14c407e808109e2139c10b8e0703f202fc731818f04ad161e27784e7075e13b423a806519622f0c6568e4907321aea12bc17309ce13b423a82570cda199c2328e370492161a05fcc5f1ce22edc6f88065017d07e670581571c0e220457d81f918be018c0968e491d6917fe0e0819d0bfe323c0ab8c5b1866157e2af8bc08bff07042ff8157033a06f44408c5f170730dc2af8bc2910309dc19980650a6203f4040815700fe15fc2c085830d121a2c33c856b0a9a16642db889f11022e065d98e4f0175220629880fd012202040ab812d002a00a45ca8b8302e607dc440489f8a6203f40488c411722392c60f46bf88561afc21348118666227a2ffc00717c207040ce800717ae001c5e98173037a2f54096833300ca178c298807f113615fc2c184610d1219e426285cf0c2a16dc26381cd03a2057c0bf824d05ae0d141788a0284a72e440148e9a833b001c2f18531036e06745ed8c8b01fa007c1298495067f0c1c643425384a606760d980070a62067419f85bb860e2f7c00f80fc867f06740db80070bc6323c0d88ca91832312419ec53101fa02040ab80070bc6019419b8495183e36745da41f98a6203f40408157189e32e46508063067a385a0f9c58500fd06760db80070a620cfc215838f033a0c0c1838309003e09c413d8ddb17ba2f9c5e98e47005a0b4c19d82cb0bfe180430386890d1618ec2fa854d0b760a6414b81b1000e178c21d8e0317aa04b47118e59002a05c40fc81f306aa39120cec531067e10ac1c78427036e139c277819d02ae1afe1e483aa8b6b07dc5c0419d9c0e001c5f38bd317c2375c2328277033a0b2c5e88607025205c431d85bb02c10cfe27381b709da11d40038531067e0c1c00f827104f6376c5ee8be717ca391c169833b0a7e0b1435f85b484af14c407e808102ae2f34753825718790cfe0db8e07000e178c29884f109ce382c0ab80fd042e02040d88afb067e018c03f85830cf2180c2cc881119420e647024e0b9c0e001c5f38bd317c2119444f4dd7800e3a6257dc4e709da11d46268c4515f536760fb8e0c99432f345e58c3c991f001c5ef4c81892a2ed25e5c1f701710cfe27384ed08ea32e46268c3b1796018c232812d03ee0cfc4d34c45989e119460f4afb989e) (ReplayFast.packedGroup 6 0x153400a45498a9200522a5c5191b990e1e27f8386880314c420044038a62100a1ffc53107fd117e27e845e871b13fc1c6438989fe0e221c2c4ff07090e2e27f838a8a5f13ec29740fb85de03ea002c00516bd137e0028b56898300145a943ad800a2d3a19fc00516950bee0028b3e85e7001459d425f800a2cda129c005166508c60028b20840b001459541f9800a2d1a0cacde700a1061e25581a882b712ac19141578c7617ba07dc1b500a901fe34485a080ab015403f82631bb608c40ab809101c20236175805c80ff097c0468055000a01fc5a98c5f17f2035413080db1956055c5e18ba101062fe46f480ff023e16ac33c859901760e3c1c984df195901fe04680fb037209b402a807f01aa036c02a81870a6203f4040832b02b607e40ca80ba83f32ff41c7839309be2ffa0adc0551bd203fc0c3806502b609846f5415b80aa02340dc80e7172a07040fc815b03e20bec0cac59b0cc2161419f418780ca023402a8157040a0ccc5e0407f82ae001459f8b29165e09840c38b25010600140ab8b2900ca14c46f480ff023e16ac2d686790cc216642c280bb00fe0e3c19a842b16b5061e0028b3b167e14cc72f8b2103560654111883a81f7015407d8c871bd22fcc07f80651bba0eb207dc05502ae023400280fb16a630dc62f8bf9178603540fb826104a62e8207dc055011a055c27884e7042e09b40c380e702b60bcc07d823105e201741668def067f01941d6420582ae2eb41028bb681f7061c073815b05e601940ab80050a622cdc59f8b29165e07dc130807f0afe160c34486790b4e166417d8b250122394407d42fb810602e2046c1b30119098e0028b42811b023412fcc8700ca2fcc195807f0afe1a242d38c6f000a2d1c06a8b9b04af042c090408d836201540ab84f109ce085c04681b705f609ac12b84ed09e204ec118805d02ae13b427782eb05d203841428091004508c601d823084af0234073815b02ae14d4299803d1b3e0c8c12b8c74846314d4298823084af061c12b82f104c6097a17dc08d01aa055c073815b09e213b4277869902760cfc01c805d05d20a14011808105f630dc5fc85b517850cfe29a811d1bd10bee0328257065601fc2c186790b3202e4131c1f7183e125461e425f84be25f2129c0831d0602e2112c1451b2102fe03f8ebb0afd0236073815b000a2d4c0db8b5f092a06c459d405580aa02345f08bdf066602fc0dc8e0317b62f3c5eb820580fe15fc34485a70c65058e01082bc811b023464380550372310c05f81c1191612546298005168e14d42988533099e132450d8af901d231bc129878a811b02fc1368055037200140468b5318be2fe4624854b04c208b401c89c3137a070465884b1097226fc2ac89ba820b04cc0a9408d80aa02fc13682050372098c0b1822d020a06e41368163011a14d429884e709de01741128435084a0eac06780c3067e31fa112c53107be0f3421241638a66133c6208c4f17de09842648225137d023617d8163045a319c5ff82610119041629a85310a6600ec01c8e31007e0414193872b0e660bc4392426383820152102c1b9000a2cfc0e0858081df030c1d540bf8366015602a8be1017e2f6c5eb826d179e0984131820517ce03bc5eb420597b62f4c195806500fe160c33c8603098201fc2c286610bda15fc34485cf04c222247048205037a2f52102c005165608140bf819504a226fc5b3815d0abe26ea260c531098e1314230842b0b222f7a131c0bf00aa2f6c5eb8bcf17c201945f28e8d00fe15fc34485a704c2048c5e7405580aa02fc64384c104c5165601e805c898314d429884c08b230e3c70f426397e6314c64483eb04da14d4298843104c6295a12fc25f0496266219fc22d067d023629889b5137a0fac24a8cb880ab02fc02a8061011a317c6588bf904c2048c2d686610b0a3a12046c0bf00aa14d4298859d09820232077c4ed09ce14cc26784750b21023605f826d00aa168c077808d0b2a30ea077c26d09e2139c0778bfe811b09b4046826d0b2a098427684e708ea329423282251375023627884e719720fac04645a3800a14c45af8b2f1b2e2d6c130853f14b916761368005167e308c0458c6b0b2a319c030853100fe160c33c860308560e3c710459589e2139c07745918992384a2c0c00516be2cec5978495045a30ba02ac1bd00a9157e01c855988fe017202ac0bf00aa31241168c5f0a6a14c41368bf904c2130429889b5138614d4656841b136639944db454b9892317c2998b7881df0fac07782f5030d023604680ef05eb033c10b405580aa307c11680bf184614d4298826d17d609844da83eb098230ea077c4f109ce0844134818680ab02fc02a85350a6209b417a80ef0983109c2158183879210d2077c06105f608b409683ad0b021a2c2d185c70306063c71c8e3501fe03bc07580871d450eb6195807e85f714d4218853118822fbc626826107d6295a17ac0bf04da14d429884f109ce14cc192811905f6109c21584350742085c17a42fb8a6a14c421883ad045a0bec1f589f6875b14d42188c4116e22fbc1868261146d01560308005166e2cec59f832b00fe161433085ed045a001429a8531165e01541308427085639fc21a81f707422ca219fc49513510cf61ef843485eb14d4299832502320cf4116825f067e07dc5f582f516dd0cfe5d682f516c9)))) (q (q (ReplayFast.packedGroup 6 0x14a2654cb831ba53296252853c913705bc44d489991320bca650c0fb098132762928c8f8ab219ea644c6051c4e0e8c71680090175321e27984e90755321624984910886117a31ec1090c793206281854098eb12ac03a832898df101c29e463d80d618f40524c6b805a014c14c855b0ad9319e21c845098c707641374c5383b6314a1dec57f07791a2e139868a98bf05bc0b88cc698a710e45a185130d35313e2ad8296989b121c0a94c4b881614f2624c17302e2350a30ec4a30c39311e2b8860505ae0bf2622c40b0239310e13982d1058531060948160987b006c0108d81071130ee18c8c3784f60bfa1fdc3fb01f90fae1f580f085070a0c27c4c3384762352617c40f086130ae08c868d012203f231ac5b50c69307e10c826a983319f4321845098230d7c15c44d989b207ba602c291180310ec2284bff882210c22efc28f08a1135626a85a308a6134426c85271b8607ba26ac5df0d0607bc26a852697fb125c6e8854097f3070c0c04bf385222c8215fc4b108760afc24b4bef887619042d0849697d712bc21e849697cb12ac03a81aa97c30a84155802296530f545944bdd87b614ba5edc14308ad2f660ae878687970f2c5d444db89b62f5e2db837697a316dc26d4bcf894214f25e6c41706492f2e1e683a8978714242934bc18a3a0eaa5dec40d077e26a25dbc24f1b112ed60a18bb38876114a5d8c2f1092d2eb629385670d0d17de013805317b217da5d4c5190a5d2e8628c83cf0a5d1e8e3d180b89737011403d4b9580c639ba5c8c19f00f52e3e2858542862f0c5c29e4b839cba19ea5c0c43b1b212df622b8b799b1e149a442c88509311afe26585630d050b2619682d70d7e0b225b8c027061a01aa316c0350c592dbe041808719a12d9e025845d02a501f622f84a7095201f25b2c12b03220612063c095018d2d7e1278dc89697105c03a811c8a8b15145a58233046a2d7c59d8235047208cc28d85190a2e140427588e911c21bdc45688e50822093c0f083e1085e0e1c20c88df1b6a0d3c4758693087a19ca5afcb3b11e12d2e59d8b4b047623345a5823b047e2d1c37a4b4b936e2d7c460454596962cec2a2823b136e2d2c59d854504762d7e1218b470e4115165b28b4b16762d7c2a2809d0a36146428084dd09ce232445588d51182093425a823d047e150c40d86f50d2602bc73688c7069e23341be84110a7a12ac25488c50526233a5b2cb4b167613742738b65118208f411f881b0dea129429e841111992d965a58b3b09ba139c121824104761c8441d84a50a7a10444db4b5f938608ec46c4b5b91b209044274b57919a2d4e1208844969f103421a4b4b967608d411c82330dee23945a3c3e1167d2d0e21c84529433167432049fb887239122a2c5170a8a08d41198b3b11d127c61f0861f882210ba2a2c51711a2090c11d87311376087c5a185170a3227c450c809d0a0202bc13589e3048e0d3c1bc861f1b0e27ec2a24b438a2e0ec44688a0704861cc459fc41108692cee10f8de504d527ee28c89f11432106420d89fb140e10142184b37881a0e12200c36308012cce2588542965f139c29e4b2b86ba0e122f6c21f0a5d0afe22885ed0cb50ad615a801b057d2ca6203835d070d2c9633e8dba964339b4321845109ae0dda57dc34f1cda0dda50fc4fd0a79286e2908212942b0aa41c649bd883215024d4c35b070d126e258849a933b156c30b49998cfa14a24bbc0b3071525d62238445004525be057838692d7076413646b181b2045a352c6a5046a1ac244fc1d9099d222603280631101221633f865a910310ec24e478f80ca0cdc7124787982211a2399c04500f11afe4bf80568d770984128469989fa054a348ce6f02ae0942346c41102391a2e01682d3058a25fc0294689807201e2340c09501e90c9e25583268cf30f7c2194677807e367a33ac45d05720af41728407070d19c61b1840508420ffa337c033062201b2046c03d0119199601580568cc7104c330c4ff0a79197e20a853c8cbb103c19146578482028a329c32f1c49194601382dd062219360298bd900d5191e13982c28c8b023c063463f824201ac2bc85a88c7b163c2bd463b9ca6048231cc31100d518c601081528aab0e8c2aa462f89f614f225ec393024212f405d462d86ea0292003c0070aa91876209853c84ff09cc162406980d218742bd427d84fe09f427c46258086069c190807a8c3b15bc028460b80620664305461386a20a341bb460d8a5a12422e5c5cb1ce60942305c05f1c31067602f819c8c070cbc1a445ff80be318a2fec32d1d6d17de02f878e8be7011c0a640eb80c203aa036c05f00d90616031818481db018407640f180c203c2034c05f00d10be603282f885ef019417b406b80be01aa0c4c063031117c634086748bdf1a0432845ed8d0219122f1c68d0c25154633c85508bc319e4316458f8cf2163a2a4c6890a91173e344865e8b8f1a2430645c38be617822ddc5f30b8516de31f86248b6b19bc32e45b38cde194a2d6c66f0c15168e33786468ab31a442ac41318d2204c22d0c6910cad1676348864c8b3717c433245998be218f22c8c5f10c6116162f8861c8b0717c42fe45818cc218e22bfc6610c5d157e33085ac8a9b1a2c2a6455b8d1617da26dc67709b5156633884da826316cc09840158ab600522aac555002915462a880148a9b) (q (ReplayFast.packedGroup 6 0xbbc14383229e5312c42a14ef786822a326e7c4af16091506258850f0a81369e2818dcf1e35362e1468da6800f07940f180070145172609585510b922c2a6a1c0c31a8522161a88d8a90bf221429344b790be3bda0e3c1c71e2d0dee25b837a9e4f076c28481fa9e4b14144ad4ac395e20d445614f23929623ec1dc891a95c33c947918ae09e4b2ae456183b714f93c8e1da83b915052b8654883b315c1269e28185090a0a269a790c825047a238278fc831047a23b278ec0a50b1a04825e7c4fd179d3c6e2588c809c17105405783d9071919ae705866a9e33106c6404f178d7e374a42ac241047621521f9c0e707e5221e12088869d330d6c74c4077808201da42dc23b10b53c56057838c9e27128c3174f11828e05143cf4e9987863a6277bcef711dd3c3e28f844b09f13c360a381450f4d3c2e20d8ae09e1309143874e13882a384a783c4f309d63c1a157c41300e20abc194479d828e1e72783c16908e93c160a187c49e07363c2924f018282201a770c3d9070d1fd60a387f4913f129444f4edf887608943ef4b7996f2300276dcee1105d2f5e1488c0517ae1922370c6e11db51e560a381450f293b6e76d8ede8dc308ec12186e08ddb090c376485f8476217a77fc04b0575169607585a50b1e028a77acef511c93bf625c850b0a8132760ed8c9c9df70a4c5904ef98286364242fc24110bd3bde11e88329deb08f441448619dea08ec12088609deb20d411e88f08feb05043fa4ef39046091437e4ef1828a1ea2777c2450de51c16122870488db11b40ae87be9ddb167433d4eeb887a2512774c4390a0a3642773c1db0a261562772c23b0e093b8e12088569dc308f44754ed39da623c2370c2410dc13b7e36d823d0ded3b762828526850712b4267428185020a0a56ec3b515b93b6e11f8eda8dcf090437346ed84821bb242dc24110b53b6e122881c9db3117c24282b69daf010c03c4ed5838a06a2769c4b911d13b4611d87029d9f090c4724b2596422c92766c6fb047e2372765c21904d13b260a286c69d8f0a4c6d24ec5876a1dd2761c351191d3b060e184ce9d7b147423a4d979b2e3aee1218e689d1b08e437c474d8e9a3a326dacebb1b6925de20982af12ed3aee11d823513593ae611a89d29d6f08d44df4eb584662332759c8cd046623924f4c23513d13ac611a89b69d5f08d44e049c3846a270a756c23b136b08d44da4eab919608cc4714ea7846a27f20f7c1db03dd0a9e1538be69d4b08ec5224e0581863812751c4170c5d150e287824d0a853a860ea84ce9d3f08e43804e9b8a3a0e92647c43d0a0a323a74cc5190749127e21e850b093d3a5e2db86488cff19fc34a4e9187722a32547c3b9151d3a3e143845e8e9b090c11d874c9d1b1c3411f88ee9d1319f4293449b8936140c70742b19d120ac2567c50b096a1502564c43b1c0d016e5a184cb02de11a2026c05b00991d265648ace8e131d243844ac9896a2b22744c24304761d3a54cc4b109722a62743c4b109722c02565c4b109722b2a4acc4b109722562742c3b312513a0e1b384f89d032c8433e4e7984861d12739c22101b939c600d81529b97372c1bf46458c8a038a72fce5f046a08ec4d84e5f918e08cc46f4b838466236224fce5f093d2b362578acc8a532e0c294449f887a12e424f4e218962226a54ec2911b4d0d2e1a58e20952f2a5c54e4e6589623762731c70b047e23b2158c70f047e23c20a5c2b10296117a33fc67f1ba5397e2f8865a971f12d45c74e5d8a063642718ce351c61396e473823f0e091cfe72d824304761cfa72dc6fd047e237a384c709047e23aa72cc8d504721c2a728c0910169393e50384b9141d392e7238e49848608d43964e47919a391611c87029c7f38f4393c23504861c9a71ec6fd0472231a71bc959097225921a5c243069538d611d8243046a1c823a4c23b04861d2245fc5030a1222fa719c8cf04721c12718ce171c5f08fc11986f49c57088463b4e2191a608e43844e178dee08e44604db591b608cc4614d978df208e44614c2b882230aa5afc50f16bd19d6025867488cf142c233439f8a0e0e7a036c03100d917fe01385fe85ef0cac17b4c75805e365a5f3c41718e92f7e10f8bdc97ab09346da4bd380c22f7c0318bd503722f4c0de8be709da139c70b4e1f807201725d0c21f17413866232800a9c2f119423a86a49c2702bc1c546ab847608d43554e11846a1aca707c65b1c1719fc2934e07828a114a1e0c3c1070938161e683a69c07007400b81529be304cc0b64def89ee0852163c273058d191632280e482cb04b40b24deb808e02d21cfc3b5069e0e7a286c5110a0e143458b4de7952e2a6c2578a9e952f12d42588a9680d3009c03443fb81360fea6f2c2e10691377637286ed05261b9a0cec3310339375e22580229137140c44d42f784ea0c2c17b4dd19ba2375c36d81450dd9375e0a081430e09374636086d5028e1b0a6e6c4111949372602280769833141421c8c190a4d323e64785269b83105c08e43af89c613741d7489b9b821502094c1291135370e1fe80f68c7f00bc31f4b95961617345ca4d9f89d613dc10b4d9d86de0ada6cbc10900d5350e29082168c7f042431f463d805e18f2663c4f3071532e628e83ae80db06640364cb18d0614aa0afc12902bd119e25a8466896f12dc2954cad896a09345c74cab8a0e) (ReplayFast.packedGroup 6 0x3dde04280ec9edf09cc1688375052d25be20a896e9dc310540578ee09ed3047c729ce5300a519ae33584ca9687190c32c8b431eaf3cec09e817d03512bee6dd8afb0cf93c2e0e2826880b710e434986950d2e190c2f7856300b5331e2548cc708bd3a4625a850517d610f424c83351d0e11a2727c44d0915311e1968c46864f01d4193414b8956052a717c23b1c5d2cae2038b2a9b63146c10e8db09beb0dd414d4af785ba39da1d1cc4705ae0e8c05d801100062bda6dcc03d1b71371e32184569b630f842974d4780920ada55fce91157d33260e981ae913b3ac444e4b5781820852578c4f509d2084a573cdf70ad90d861ae836101f929d6182805493573c2c57846b1935629d20eec1dd0d6212840ea8ae69117111c44540698cee33246a3806902e2356a573cf7303550d9629083648a1b143457344b792362e1449b41dd83ba12dc35884a109fa1f547ac4a038466206a4efcf57076a0ee451449b380ba037a4d3c421085d226611a89de91171284727486f85f6015444c82528c7308d44d941dd83ba215225bc415082212dc0ee8dc6896f10440ee8417082a102c430886f096d127e1238d8883bb1ac425081dd0822127a0eec6b103ba128420a849e8be700cc31c449f89fa2b0a0eec6b1094213f424f81dd0a7a17cc0ec8df504d917ce08c811d1cc217ca0eec6b103ba12840ec8f69035507764d38417081611dc445826b048e0772445c41708160864501888b1621280e20b840b1405127e35884a109fa127c561c53d0fab1f5408c4ab384f6008a501cdb110df21bc5ab4883939a0ee44f0486f9b7619f4736823710e621bc433861311052806182844504f6117a4d3cf5f1e45077650189a71612283444781dd1295269e4d38dd8893f1ac45008f2309423dc47af41dd95862acc5818af102fe077424f4f5f84823dba500c6b1140212847b8840b082e280e588852b0cfa39b45018553846e154a76cc1c304d9393e00c80211db1280625086b11ee211dc6d88e4f048e3d7a49fc93f046a28027bac08301753dc60ec81ae893f0bc424f46b18d623b062508ec103ae09ba7b6c1d903523da60dd826c9d833d7c1328ec09ebf075c1364e4f9b12269e7278235046e20a2445c9a70a4a19f47368a03046e222a44cc1bb1131061624a81849e2b0eac5704b8383b22e0c1364a0393d6280c4ec861313bd36c67af894a9707070c44f48f191e208ec5c14cef882a36c2451c4151e291ac67b684110d620ec421a46b19eda228c25084fd0d62117c2768f588d633db47b48e1f094213f4021814d003a10447ac82630d62137a50dc0c319de06fc50d4a2389fa312a4d5ca23049226aa7b6c8551ed3228c25084fd00ea3dc47b684111eb213b4298845f060a068c7b44f73837a133a079c40b01e5312e2988c4a81e70dac079830108053dc670f84a109fa3db47ac82630822007c21a86b19bb61ac27b4cf69099d3db64e08f6784763ad2741c2831b11262628f8eb109f125e64bc8988998b092c4b44cbd8052014a624ccc5197a312469f49b191be08d44d848a9923608d44f048a39c3e3d9c0228f6d00f60c646508417179d22762908e829117213c45488a310f6222c44e883903c23b0a7b6cf671eda0c645cd4eb183ce3ac27b6c4a11eda133a7b7c23510893db67b384a109fa011403d84171ed3070c02a853c998b3da46624f6788ba3d9a758c1e90045270675888e49313270412789889ecf12847b381d503513d9e0cf8f67130b12842674983930a12e44c14ed39da623aa727ce4f14113dae507823512993da60ba816f19813d9e25081bd099a06a27b2c4151b02008c05583868f931f24119823b0f551f263e487ac9207275c11a89029d5f106433f4d69962235a45624dc79ade08ec7914cef8a42371a034ccc900d233ba6b7ca6714860ee45154d6987722a4a69ecd6f1ad2098469e4cc59a9e312466248ef91de08ec11988d691df3abc4774bcd80ea2f324bcc24d049625e24e1c411022d23c64e188f09ec710443174f61882a0472193c417064d3d7e11a8a0c95cf14145734f258a4e374c79247c9846a1f227aec8fb121a0d044a44c8191de258c0e487c28cff19fc6404a41847629027adc24d1bb13d66208853c9eaf289c1db8a409eab236c7a9c43b0bbd3d3e0be8f4e9ea306640344f4f85de12727a6c43b092d2b661a8834f15b124ee123893a9e3f14245bc485d9e3e217235fc4b10d7e36ea53cc29314f13d2e20c84329e93090448b4f4787c217b253cc29114f1375e1478bda8893147427c84491bad2b8e1da8ae29df310ec77c45298a0614a2658ccb108a53d161438e0a8f531f1412087a89e87090449345f183b6143c2f84ef589460ca2453c8a7068532c62d18cb09d0f04b45ca4dcf8992199a64ec5091939363e2928d8f176537061eb88fa80e301c46e0485590aa3bd2587ce871b9e2c3a778c1471de11e760a2879c93530f0c4d44f41912e09044aa4f059de209047824ef19de220d279fc4171e25216e42d882e9e3f08ec78f485d90ba23b279ec23b12a93cee21d849890bb090442e4f39887a144c2578f3782ba11a2140c281060d18d631a84969dc700841b64dad9b5a3b8c4734f35852223ca76dc85b1db536b611e8dac9e67214412088dc9e633a5c22b4f2f85de2faa707c5051c1e2faa1b2c36509f13cb62588f169e57))) (q (q (ReplayFast.packedGroup 6 0x102418b401384ee33941398ce1001a09c4264832d0b1239bc05f85850b3617341848013097e119466b819319d230dc1fc867519aa2d9413cc1b919b1064e2648602802709dc13982790026003419683130c22168424e81931c1208cc5ca4fb9819e034c65d82d919cd26960678cdc930320ec11b823d118125e64d28a6b0492284a126c24d1302093c4dc424d849a092c4b946b192f21ac27dac43908d53af611a883e8c6b0d5c31a483b8476090411a883a975f30545d78c0f1d7a2e2a7d9cb491c322d422abc5571251041627e81049f63034c5a04f69872a02f278ac32d05aa0d22788c0631c193c0e16b8c729e0310d46624ebd872a005215ec04b05793a2602080b49c33011427e84ff1c3138ae02480b49c3309ec7dc47d385ba00b43e94be38ada15e433747d397c619ba3dec7bd046a1f4a6e2c4fb1c55364e17083491d2a014a662cd9309f633147e14d9389fa13ec7e183b515fe05144044cc5876a252a621cc9919122fd600882c28fcb093466243f58f5a1e543f24315862a0fd461b4bad88220cf255cc2471e4d29061a783b506f1287e20683d1142918d6178863507dd27f62558d9293d312a40d54403880a100a4d0c1030241071e25881c6933f129431749259e06300215fc329064a0a1c17782be916702bc5a5488d8a6227f243bc4a9143d21d61498c0090d70b5c607478589fa13ec249463185ae327a050c785028a1b6200ac3b10a7210d405083b1013a005406f8631018624a2318c87501420dd431888b70a1213f44a18b79128d18c627d80a1129507f63dc8943028620a2092c04b0c620aea050c87506ea0ec404e801501ca14e427d809f01422494110825d03fa04747d5886b024a2d2c03784fd111a30345a48c8d0346054c1368c5502660b640e18c2d10ee325a446c25d09fa13fc15e82b500420b340a988b2824b13f40a78b3117d2303c092855f188d21ae1d880df1c32031c27d80e5044213f4270886b04da075c0d981b71d7a122a435c13d09f6088429b826510d613f41b8cf111e0222320fec92506e20ec400a887503fa3eac04f8fb3028a3ec20fec09f076207f427d8fab0f0107f61d8809d01be076c27d80e504420974050809f016e13f41dc8509175a07f4123826d1166074c0a74925813a0ec400a80e50432037c06189248aaf155c3fd49258a720ec421a8fb486e30dc443a48b396623da45f44371876214e421a837090ef05cc3e1437186e20dd427e84fb133e268474489a290eb0ec404e801501be039443a8877116613fc11a896c916713fc0618a4090ef13fc48c80c3116521d61d884dd09f613fc2718875123224941d285090832149c33d8d87124e371412788c690eb21d427d84ff13d121d60ed83b1013a005406f80b70a12149c33d8db303fe07f412388768feb1fd427e84ff10ea1e623fac4fd09fe1fd243bc24109f603940f8822104da056455c8bed09fe25ac3cc815d10ed2fb627e84fb09152ae627084dd036e11d2520c2191481005600a837515720ec429c84dd09c62fb41748c71086a033c5df83ab1eea24a470a809f17e316ac0904bed8762027429c8e1f023a10d427d84ff1e46027c3c083b91f792ae61d8853909ba13ec27f84e317e22fd406782e9086a3c5200acfc51f863f1400a8ab91816033c5d780831eea165c2cf82270b222fb470f8b6b005e04240524bed859a0eea55cc595059a0ba455c80cf18e231cc315c32d0776310c6f9862a95730ec426e84ff09c60eac55c4015876213f426e84fb09fe138c5f88be9019e00f45d581530106049c09a8bed00c62fdc1d58ae105d22fd401a8f7b04e600527e2c3b11f5521d60a288749f8713f427f8abd0fe6051448d4e898a063dfc7444fc192fe3de22fac5f505351a6e34d84509f7f15e463a4fbd94fa027c3ab4fbb91861be407488f89f730c6415e4fb788723b9a7dac23b149d3ece27e87789f631ee404f86d29f5f0ad45a44fad887214141124fab8a7210d27b7c0351edd3cde2898f3690bf10f4257885e9dab05f476a4fa9838a3d5a32fc4ff0cbd0ab620982ad0709227644e8022964b0a345924fa788120ffa7d2c533035221ba6b6c32d066235b2305c2610c1503be1ad852101dd31be27f853118dd3c760418f1c9f4700e403d4fa1908e206c0a287929f3f140c5bc4f9d980a0ee47814499896212627cdc41507150f061ad83c09c3314e408b47c3867638623d3c80b0f86051c3d349538282050c4a945d58abe17527ccc087017539a673486f88cc310343304f9787fa30da7cac523092511be23784f89f2737a41024f918abe048a7c7c27706660b127c6c02700a53e2e11a884a841b083410382668b07160c2be4f898e361b4c0ae877a9f0f0b541a1460d85ca18327c2c27b06013e0e25281a88aab15547c041638186038a0aac04b02c605527c0c0bb03fd3c2e298840b0c5d3a4625a8bb68d2f1a5c5994b0b89622de41858f4c8d2f091c7854691865e1a422e5c5b30d2d0d9e1b383aa845712c421e8dd31b1219fc0e3867d0d0619642d9849904463a42097c22b025e172c585466d865e19b27abc43b0b4616d47ab8452893f12c424f826d038a3c5a57dc3b515f53dfe3218e6d08ae07b41be40158c1200522ecc1cd068a16142ec4ae78052021408080ed15ce014a7bec33918853dee196839518853de619982770585) (ReplayFast.packedGroup 6 0x255c28087bf00b6121c4a7484d84962d1c4af482f8a16016e25a805b159d1e8e1ea896e8497258431484191952091c469824b11d609b411b81d3105d184e1dc86128bdb145c2f64629847a25742188679081e23fc1a089128bfb10e479b43dd87920e9a11ec34b047a2ffa1cec2931d8e3a5c228423d8bfa08f426781d7073908f62568961047a3abc4af439d83aa3b6a11ec419073a14644b087bf08fa255c241894f07ba12b42fe8f4711d608f4750882e87bb10e46d88f47117623ac79b85cb17a90e7623e892f0f460f4c490834f07ba23fc1d8841912ae0e743148e6d09062a744a747a3891223fc3d18483129d1e8e49787a312261f5e20784348f4711f44ab82c1087214442ef86410b3a11ac3df815d1b6222ea33ac3b9164917f62528a71105d17ae2f58b1509722c622f5c4b1096a2c4a2f0cb17163a12bc58d45cf887a12e423445cd890a07722a7c0630a9d166e1df8215884210ca109c213037e08522c6c4390411160e06583aa8ae708d44264345865a0d12019c033052e160c035452d829e054c2528e6a89b30b9c15a44c3846a1f5a25fc965046a2882259c9d5046a24021d1c32d074512764798473852623d2237c4b11e75114e1dd85e117e10fe6124824f14610fde16f8e5302410fae090858d0c590c5e2528c6e85a7010403c42cb879a0eaa156c9ab162109fe32185dd09b2114a13ec4131e2505de29381c902ed09e6293856502f508261498450840f12ac0d7420384f60c1a100c4eb09ee084a0fbc35b05590736254845e832b0d044ed41938572011408e4191876a3b1a0c4cb7902cb0a1c5f3411f89ba2cba07ac237119903c62558bcc8027004c6714051805a0b7402b401382ca004c66b80f519760c5c675805101e102561fb80f680a3004c66b8063065a03d465d82d702ca05cc73d401382ca03d465d81c1037233ac66c83310992338c16b849d0026118425f849503263392009c0f5197605940e08ceb0372336467182d7023e33540e280130662018c66e80950a5a123c4c284908027070467581650372336403180f519760b3408f8cd500a20b3419880f519763aa409980f51976004c012802d00463384150815280a30594671818919c203d465d8165038233ac0dc8cd9037e337c166811f19aa09cc0c88df100a2334a0c8c0f5197611842fe8e271d15047e031802b02ea015c2b585730ac2175c5b2811f096638920c4c0f5197605d466a813316cd059666d8ce3065a03d465d82d702ca06c466c8d991c36389c3c641658366335c0b284cd1d2633aa0b2c1b319ae11846718465098a33aa08fc191039903d667189a5199e0fe404dc32d05aa0e5404d800d1885026e16a8099872a205a04bc32d059e09fa028c0510366336a028c06303e2004c0e2805102ea337466a85cd0266025c07a805301323384025809a81eb004c012802d19c2026e5598ce50666338a04bc261012d02661698ce2812f004c2b585710bd6157c73f811f01ea3342028c1f119b6004c1018cdf04c2337410382090402333c02881950f45025667382d91be2081c2e78cce8027338c196809b19ae338c04a8cdf036a070c66d801319d5025604a8ccf0136335c04081f71c1a0264674809719a2007c0328ce507fa0c1a04dc1b919b2018c0d98cdb037e337c71285a70c66334a04cc09919ae06fc66f8ce301020254667809b1bf2385404c827919ad026e04c8cd703e202546678419012e334404d801d02da32e4261409982ca336c671818919d611946718095199e02040d881b519b2337c0fb80991bf106260b281b719b5059604a8ccf19c60e640408f0719d6326403180f1837a336204bc0f119d6025c66b8095199e338c0e18cdf03ee0cb40b240f1812e335c6718189012e335c04a8ccf036a337c0fb80f08313004c66d40f18312338a04bc0f104fa007404b816481e306fc2308cdf08e203c20c4c33b02cb0254667806101023832078cce319d60cec0308081003e06e46f6858919b237dc304822d01e20f9c1838ce504ee0fac1658c1d19d102666ea8164812f07c40b6409599c6025467581b719b6070466b80970386337c66e80cf19763ee402c8cd30ae209847c8409782e619d204ac097012a3344030859b1bd9025e04a8cd1012e336c0da8cdf0362336411681b319ae04b4040801f1c8237dc0c480f1092a0f9c1838ce4812f3c1c66b801d012e02645b18b6119ba081c0b6847308dd3c1e0098ce29d2711946714b6f83ce3c1c78741958102000c5b780f503293a2e671832d04f3386c13c4e09866238b26ccccd900c637fa162c33b08ca0b12644c17300ad2e56196868a902f322416147c38b0a0d0a323c2cf0c8d19d64d28cba8c23368c7bd45cf872a310a2cdc33b19c514fe195827505f1130e23081b919b2018c0d98cdb038233ac19884c90b1237b42cd8df7097e130c24a853f19ca33a421583e707fa33445b7822d01e102fe26480be8b9b098471285a71cde055c0f882071cfe333c6688e0d023e020407a45a1865e366207ac0ff01e909f61968ce280a32d8c5b08e9300a233540128133005a008c13e8ce0893b173c30a833b1d15080e1018cdc8027119419d84c9062e32ec66e80db19ce3c5416a86191c4e004c16243f999ce036c66e431782e60b5c3e1419389920cb40c988170589064e5b18b6104e209cc180830719c2)) (q (ReplayFast.packedGroup 6 0x187651281911451184611a88fa82fb05f40e28be48bf7135c10445f5895618ba2f0cefb13310fce0a28c52823701d4193811b05de0fca2dfc5bf0b75170611a87ae8b7f08dc11a881e8b7720f412088c28b5f08d474645a18e46090c4614597895601d40d645658ac63ea4265455d846a016a2a3c01d1dc513ae11a88f4897f08d447e445b950229e454a44558526289a215c2250f95100e13982968713106430f437182de2cd21b5c4a90cbd0d9628284af0cd5081e03a8206866305d466142b98dda1c1441542ad882a0e3214ec4af092d0a162d98f36841700ec02e41fd86e207f2100c7770eea106c3c1417b8d1238e4207815a82ef269449b4159951e2b02006c00d0b29053625184ce809f0b3c107400d837200f4099854702ee013c0bd829d05d20b34099803d036637c40e081f1029a0cbc0ac83990019056619783651a720ab469684c900c61682027c17b053a05dc01e813302b2080450b8df1189a013a0a6c285022205344f48152801b310c0068816809f035405b84eb007a04f40278153090a082a142c09101fa008c5958980840300f4099854702f6035414e8177016e0ba401e81331be206e40df81c1040213ac6b981f101aa0a1415c809101fa0ff404d8d7c85730ae4198832d1ae10cc67068e2d010e38547b48d388573018c0308d30850b035405b8af103e20a141988023010202442018e0d08520ae21b2c0611c390ae603180611a5d0ab64fa8d32853b035c0bdc08d02f60ab450b803d0266054c0278487090a04f40ac820a82f705ec0998a17038206e46f8803d02a611340f8817705d20b3415c8cfd1aca35d40418375006a3c4405c83310b2e156c538829d04e20c2418042b9872a02f43088d6300c60cb462142ad8266285c6f8803d02ee02dc082820c82f704cc50b8df102ee02dc01e810502f6083629083ab190e13bc27b820c82f704cc50b803d02a606cc0bb813d02b2013c243848505721784156850d02f6159429242b9838206e467f8d671af60cb415c42ad855a0cec0dc84c91ac233ec15cc06301060ae2156c4c91ad505ee0bd880e84f3141c30e426187a210341c64255849e26fa107c273039508361b2889c84171784286820b041a12fc25c85c0841b09e425a84af1029082e13c87bc83970cec71440a981520e220bbc133142e06fc6f881b3011a0ba401e8105027a0564027855d02a6121c22d84850396033c107820b041a0304061836b004630f4215867904aa34f450a817702f31fcc3fd83b5101105de0e481790b7e361c0bb82ad12dd05de286817684ab299453087e314ce298c1158a688397285c6f8803d026615740a98485090e11340f881c1037e06e40d9808d05d20b3409e8159009e2c0c0708219029a063c22a8261039617d435241cb8396048c0bd85af0b76055c34386bb04aa08d46e98c808beb3e442fd44559a36347467a8d0f1a3235b401a806304e60dd471285f484c3098469486a5133a1152581c03d026615740a981c1089a06cc04682e9059a34046798d071a12342c682803504e60dd422a899d053529c61ba803505351a9667b8d251a4e348c01a82731be9157650b8df103e207040df81b903660b3406480d51a42340c2ae8d1f04c234522aec32d0d4a345c6948d1108aa018c2ae46a5824616bc2d385b102ae38942c2825500c61a941a484b51a25285e01e8a1686d714c427c836986d60da40114a178266151a2d6c3b50ff50cc61968331065635e2201c679080610aa22ac331142d0b8e21c86230b4616b42d9845505c605c42354a21843a146c5ee431f863e1cca42fc50510bd286e02181528e7b3b3411d873c8e1b08e411a870c942b2b7c58641cb84c2072a4fac09b1a6927be1c98f9880170b5c00549ab8872051422a49a5929a106c49444978616125a433c3b910cd20d6121824116d117ae0a18145106902fe19880be822b045462288688bc317ac2f045d59bb6007c6cd4323864a372419145d18872177a049c3cd018603842ea8093143501b603685d11c75266e3f289d8930b04f40e64773844203823afc77307721d7a4c0c01f003602d2275c52109d5175606180e102c600ec05a44eb8756080610081bf09d5072e0e585d5024525e61ad8b36842713d4109496f96062c2477e8b108e7b090c39e478b84861e2a126c24d12f1258672c8735846a090c39a4933925608d44f747298e52232411c86fe8e53090c11a87288c3b1424281899a8b9f13fc30e40b193ea08d449940a9815202c4011451d8a16173a165c51d05950fde01683f68a7f0c2c29f4647865a191a4afc1a11b6d25760c789808cbb128c32e495783b23e0a077c3c501dd253e1ef8faa928f0e447be492f82023dda286c5230a1924862528f70922712947b648ff8662373a475c0af1ec11436281850c91a7103c19e48bb83ce3c3a211c3fd08450ae60b681f11c19044e022827b06320ae204ac09102260252275c4eb1bdd21361748be68f7f0f6450a46959d0214aa314c4a50cbd17be28a82c108720574235405b80b6251a280c1c50cd511b60db826c878312940ec852d1ee1092e20a83c0847b128c637416982d204ea02dc05b109a092c4af8f470e11016e125895f0c52106411e895d0a02146c28c8517117625844978957159e12d434a85ef00b623fc160846c80b708f44ae86290832092c4af89610a2e) (ReplayFast.packedGroup 6 0x8ec07347a39c163e52156c83b01ce1e8c71783b10a1202bc1fd82ad050e2de44fa47a381ce1e8c1fd8e2e8f47039c71789f50a12149c33e86590c86217c49282870476382c3ee46c78f5a090c3d188ec8a3b1b1c28e874681cf039c05947bf8d4a299c28747ad8d8e1d2c79c87468f471eb479c88e88c3b104408e806f16961e8c1ea8c110559039e4e085090a4e19f473680e709a618743df89df0fc2104408b852303ba134c4ef883b018e142429184a9169623844298a2914aa0d0451a48539cda0d3c6d288531d1d23862ca8e7290a710dc46086728fc31424293867d1cda02745208dcb14522384143828d048228d45f388528f7f104429183df13aa027452086388c3b26c4269c411015e0f543df8117055a031c15989b281cf1424293867d0bce190c4e080e70fc227a451384d3169620ea269c9df1cda134c30e4a279382104428485270cfa190c2f380e70fc227a408b80c70a460f7c3b949e98a12149c33e86591cda190c04e89e9148210ec6008bb3052628d41b28ad88fc3270428485270cfa190c2f380e7148a1424293867d0c862ecc73687e111bd039e20887a3015e0f54594834d022e0ab40738287180229647a583f08fbf121452587df08f63ce4523461d948a29445168d8b1471134e7368643144e134c30e4a2794663d4c5134add850e02741564ad991c209044294ad587120a1c6008a80958b08fc76847439d9e1d0a460c1db11812af6120805a8e9f0a9c0ee451d82ba14743a74a95887a0574160846a816738d470b40ab816602ac4ba4a8f83662a0e0e084ce950308ec72d4a79918e178446247dd91f63d4c48647db84863b22125cc01050e10ec28487db04961f7411288e48fbb1f7c2f087dc8fb710ec3ed82251eaa23723edc7dd1ea61f6a3cac79507ea050c40e47e1828a07b43ef8a410fc129c63d68ed31e6d284650885e113b9272e4e5854312c929a64d688e8918307844604a679ea61cf2509ce7911cd07d61a7850903e9165e509823b0b2e23d242fcd8f087624941b2c13d050e0c9a0fac43d191e0b0423581f5073d05f642f817d06c903ce00f80f28fab14d43ea403b8a6a00e401d811c911f0cb47c3460f8c1e223a2cbc43b18022ecc7a98f9d050e04f419389068237148c08d43278b2e3d3c193470b8dee1c2c4ec870e90e72e0402d4867922a237445889d9122d183e433887289a73e742698bd680e701cc024832881d7183c0754a4f9ba61ddc3414697896219a434986970995290e491823513cd285e11b824111a90f461e88b3e94273a9448e4a0394063adc4764a03846630ca4fac23b12851ebe3d789b9046a239a4f4ca51148229124ecc4b11eb5256e02d88e91e52256a4eac773018e045a4e5ce3700b526660d1807a8deb266437a86da925b247c1da892c93770ed457246f5846e1bd2373c2430dcd25be1da89288dbb090c4b786dc8e8b2b641bb408f81ca023c071450f8a1e3b943a249ad846a08ec4dd49a595c62b124cecadd1579233e1208237119d1b0612182410d81100620086c104821b0a200c243048a1e421d3c4010d020e9a2a9c55316b5266e4cd8237046a20624cdc837048222aa4aec7a11057233c11b882a907720ec4ae8a031039266612289818472206a4bdc3d9165525e61498a3e92df090477747e58fca06a2461c7f3113b20c411b88d4908f2e1449e47c58f8a1d5a3fdca45077228b23d0c2350482211a135c7a104821eea06cc0d904d50ffe0dc87fa808f010c023811c87bb030c1ee436986d20ffa416c82d046e234240bc91500b60bc449e47f384823e2a261c4c30f8116b62d687f2901f36ec33e8e6d15f62e1456a48098552382a3fdc1b3035118e631c88e08fd3293c1da8a428ed73b143b547e59dae06aa3f1c3c503ed1f1612188fa8f5f08cc11d88ce8f27101429e472387aa2d3a347c68f046a09043c9468f8f5608dc3c8461f846a1f1217ac79d0f6d084617a82108c231a3c02d45bb8f8a08ec3f445af8352286c0d545a1846a2812294c235142507a60f48b568a1f08fc12188e689d702747cd442b85262de21fccdb31e4d0e3608d890287130efc4bc411b823639a411c85a10237046c3088bbb139e274c21d85030855046e1fd8db502360e345dd83f9049e12fc27583b1071113ae2848b5f083230bc27582350bc223ca1fcc3f9048e25ac2dd43f987f214a420c8bfe889f2a1420d8a82823301d420b81188237240c6cb838d023616fc2278235120a240428783b1015e064a287c24f0a1d113e227811a8327064c03a8f60889f0fec4e6411b9206046c2d78235120a2404457824f089e143e732805a889f0ec41c48f22823716fc4e789c713aa25a446189d90a1e090c0ed8dd30e4619f433d811b1396113c1d883b511062724210861e889f19642f08b21138a0a1c19382ef13a612c47a6411b8bce0d442ac8f7f089e0a1c149827f023627123bbc4b10ac9046e04e811a87f30ec444189d907130e24654411b882e046a124c24912f609241fc89ac8493266c12487e5132d10ae21588c2871b22bc11a896886bf0d5c7db417f82fe22020c9c415070e0e341af81928b8317043e543fb882a1e8c05783d5085e0fec08b477584861d5a39dc73b0486091440f473b8df20904371470585e235da376c64f1e6d1aee32c864e8d4b1a1c39d824311b51a1e11d823f0df1))))) (q (q (q (ReplayFast.packedGroup 6 0x59403483c90a120a742934069818e105c07380690a6221da034c0a7000e031c0b280e70a461f8c0be847b1ade088403440a78a12001c06380e7055a149c1d880a716950ab63f189b0853b280c1db88f083eb10ec5bc8365176505f628485270cf607d40be8a6082cb20ec07385230b9a02ca073c007018e039c00380c70e86142407385270cfa297c32181651801039e1e487d6818f001c06380e7053a0f24284886110ba0edc293429d81ce1b8406380e7000e0f242848411085e106414e85270cf6361c5ea8860853b148c5d681dd1b5e142479983591b59092e21e84b91e6d08fe11d8e631e520ac2073c2ad01ce1424293867b1b0e23c47948a0281cf039c2548509055a149c33e85e71cda001c06383c90a4603ac1bd829d0e7e08fc11d82330e7a1c04125848507721a1a14ec29d07110a261dc8daa81cf001c06382ad0a12149c33e83a70512039c11d85090a4e19ec6c3839f122e3ca448a439f8a12149c33d8d870cfa190c43a839f1e5225421d3c6431b5e2b52144c2ad018e001c14483a70e7e1cf428485270cfa190c43a8a80874f1424293867b1b0e19f432c8643079210445d6842f08322f542cb839f156e301453d439f8a12149c33e864310ea3cf2144c4a5055a031c0038daf07120a2414ecc3705390dee2028421074d0a1676e843d09720a1434142ad86f60ab400380c70792142439f873d073e284c1e286a507720a34292867d1cda2e1421583411b0510ae28485250d0616cc291822118f211dc5e7851d080a090c47143c588f6121428485270d0616cc363439f8e7e1424215437b818e0ab400385090a460dec5d681dd0a4e0f2433e8e6d0cb20e7c1e283b7147e293452e861314610f165258a2f147a184c52d43b78cf6361c7a5854083eb07d4525439f88420d8c74d839e83eb23b452d81f514d90e7e3388a031e5e29a21bdc0c7055a14241bd8a3914663e745d68a2486f7031c20882ad000e0f242848bad056a0d6452287fb145a0a34217842106061c1452c435996f20a3c22a42ad818e001c1c482871b5e3c7c50984a90546166c182829d8cc2096e12d8054818f21540638ac50e86031e7b380c681cf08cc11d88c6818f031c0038daf0a4635bc284829d0a4e052423d8daf0a4635bc33d82ad11ca039c53042ad8d0616cc6d787de853b142452f8527087619f4321829d041228da14ecedf11bd0a261e2850916560a1c11d8b791cb5092e6d58b85110a00d404285a483eb10f41a88ee6818f3d9c41d80c70e85039e21e8ee706a2295a063c5090a4a19f4736867b018e001c07388c1029207941a88b850ab210f4534847b1b6a0a340f5c8dd046a26ba0f2c9b511c505262548a22814f1a0c2d9867d1cda177427e809d014e02b41bf83791b560a1c1a684d703ca14c44ba81cd027a05240f5844903de29c447441e591c607bc4ba898481cf36bc4d840c79076001c28480c701ce284c39f85e10e79039e3d785090a4a19f4321824a818f063c0038daf0a121cf4292850f0cfa249432182870f7e25ec28489250512363c01b85250cfa196421d867b01ce090c11c88e305e2031c1ac81e50ab1039e28489250512363c01b85250cfa196421d86f70e8208d464e82f106b2031e44485c91101001e3d680c7000e039c0fa885f053a08fc39f83b50dfd0a760fa87e1076a0ee45d688f683eb1f740fa88fb10122b120fac3b71251031e0738e2f018e001c073852301d607d442e89d910c107d6073800710a6031c0fa87ad0a4603ac14e8b4b013a0ab41a7816506f50ab649889d912690a9e28485270cf6361c4e5817d12b50a7649189d9124d07d6429800701ce0a743d6870b090a0a9c28485270cfa39b4156847703e90ab611f86ff1b161be2153c23f0df90a76073800710a6031c3d6828b0a12149c33d8d870cfa39b42918867053a0a9c4ec8935120a362c49342a792622444491429d87be088423d89cb098a256c2578d728517148c075cbad03b9031e07380c70f5a0a2a063c0c710a6001c41d852304420a9c1f2806980d211745f3406980ea063c07f820717ce06cc03440c781ce2b1415689090a46214c1f280ff0a12039c293867b0c4e19f473687ad0466246c4948da51482027414e84610442038405b80c7073e34dc04b808501d50a76284891b0a4e19f473689291b4a07d414e89119b162402484c2ad10a6001c073823b08f6142448d85270cfa39b44948da50466235428485270d0616cc484829d9dd60a72484c9111e721ec214ec5270cfa196414e8944855b2424003850901ce149c34185b30f5a246423b823f055a1be2484c8e1000d07d628485270cf6189c34185b3120e242447981f512212466242800691c3148c2e6470b847e1c2a429c0e7000e214c42fc4d31c5d214e3d68eb501cd0ab637f8707152a1b0a145c23f0e05001e07382ad051608ec003892b076a2472003c5090a4e19f432c864308762de46c88889050e00dc09e8853076a08244848007064e3c82429c509087636445bc80370a4e19f432c8889000e1f8648c83b711ea2eb43eec96f12350a2e15680e705161eb472d85090a4e19f432c843b124a363c4448037000f1424293867d1cda19ec11f873f000e1bfa145c7dd0f5d001e1a7828b1482001c2ac47dd855a142407385270cfa08ec6c7813d124a0a1c32c843b046620ec1938a788f5b) (q (ReplayFast.packedGroup 6 0x110c27e84a90dda2804054867b1b661be437e8f5906a22bb422d8aea86ff11ec2cb43778dfa1bb405486d9095213f41428a010a12149433d8db30df23d64369867706ee0dfc23d8aa3068229f21bfc523092213141e282e50cd633340ba8d4a86ef0a1c292867d0cb239b42548377170a135c1bf8aab155e1afc76a849886ff0a1c292867d1cda2e141bf852303da189c23d83411509189e24884c505ca189c6a546fd81521b6425484fd050a1bb450085090a4a19ec6d986f91eb21b4c28485250cfa076c37e8287039a10dc22186730a12149434185b30dfe0d4456046ff95fa2be41258af4889f113c55646fd8a12149433e8e6d15822e1457746f989da01540e682470cee3c9c1318e550bd20bea37bc67d1cda27dc5c289e08bf7220c23d85fa8deb12a44ba806f19911bb636f86d88dcb08d422446df829202a236ec23510851b661428241050a1b6400382350aa6127c42446d98da63e2c14246d391c202a2366c24114a513ce14580a8850b142414280a9000e13cc1f7805b1eba11ec37b46cb908e248a1f7c4a900b613f47ac839f09da28041f781cd00aa149c33b82470cf613046c3881705e22ccc48b44f3850a13ca364c821046e23122a0c827046e232a279c00700b6154c24f889c87df24f424f8940850b001c489847705090cc648d890d11f60a3425b428580b63c943418553105a16cc125418b87622cfa07ac0f5105102a61f780a9031638c4489868683170fbc7188913050a062c36e428583160fbc71889130dd9062e71883ef0316244c37a418b9c920fbc23b80a91c620a142798e3101520fbc24285090a4a19f4121867b1b6639b423b888b02da128427e839f0a8207644908e1f03160cc41e486c902ba2ae44b546c98ece1d64146880e83171b2c364828d0315150612086e30d9a0a3437244f38a121494121867b1b661b643c4815d04823c9c378824712d50a1623b83b9048612143ac86c90eb60a143af43ef92c20fbc2798541048622c402d82430dfa13f4254839f116a0bc43698e0f11711b4e23d8341115d150638f86f30e2a1b7427e84a9073e1c6417885411c1e1c722a0c47b06821c4a279c4f307de090c45b44f38e360fbe279824301520fbc28485270d0616cc3b787610a8211ec1a0875287df13cc28485270cfa090c36986830b6639b427e83ef0d961da41208f390dca1d9c254844308f60e7c0e687510ec60a1c30e43ef89e6090c373834b09e6142429382430d0616cc79c82350e62110c23d84f30a1208d412082430da61b7c0e682870a4e19f42f38e6d09fa12a41cf83410eaa0d445c282f107623d2c1f746d389e6090c3b286d309e6142429382430d0616cc3be8f390ef611ec1a0875689e713cc381805b09e61b4c22d82390e021b4448644f380b613cc374845b0df208e438082450472148c64284a9103513ce37f805b0a121ba422d84f30df31bec383834108f61be2279c287047213cc380c47b11a113ce29380a9048a19f473684fd0e02208447984a907720e7c27947018a4e091433e823900b6179c73684fd103612a41cf834111f20d44442810706f91bfe054805b0f66241c22d891f08f60d0447a408f85d20b94072808f1c551bf612288188d9b1a1c1218241073e1b32375c243046a1c42374c6c304721eaa366cb850dd113ce4838b851215111e39d83b90d0d111641382450e0102a637582a90d9a07342798445088e02a237bc94908b6251236bc2430dad1bb6777881881530f6405446d38da61ee2375c6cd1c621c8c37586ed08ee076413682470dee1424293867b1b663c9c1218f888def090c38d46ed8dd61bb439182430ec91bb637587230eea1c8c375834104861dfa375c7231c8d1b9e11a86c48da7090c36946db8ce21b92366c6e70d9a260436d46e784821bd2368c34111f51b3639182430dd51b1e1a0890c8d7720d437a46a58a461242343c6e71de519c612282431041062e3688b850d9904ee0c5813a8c4f2c3c576461d87722e122fdca070b93116c50445a5808626622cbc9e313ca279c22d896c83c307845ec45418d9a1db479c87168a3b28444f244d397d61aec79c445b97863bb479c445588762d0c3764451943e12421dbc3b708b5113e5c28aa4889327841da89ec88573bf425c8b430d2510861d98770878b0f145658748878b2b4c5668ad0876f0edc563828d05222ad21dbc28f05222a9a1d3cd7f15210e7e298879286f70a3c148886c86cb007c15d423f86ca33020c4c23f03110d9616b8d5686630cc462f8cbf02e63512198cd51066235021acc0490575065e69f8ced032e3532158c1731cfa0742156c44f15250a9e5f78bb2853b00a40138012847f379c11f4289867e0b3c1d6423f95322a8210ac2911e622a720c4ca97153d05f6776852682cb190c32c8c011e563d32073c0af0c39031e6d784d2800f001c06388ad046a259a063c23b046622aa059ce1f035d029e3218e6d08a2135c1be4007800e1842034c5fb1efd001e41d80070166142403485270cf6361c11f400780d2031c00380a70fc602cc0738f6707920852073c5090a4e19f411d867b1b0e39b45a582a7013a11ec07389271e52248a073c0e71e522414144894081cf24f414489008167039c37088e10165039e06380690166148c3a78e2e816720ec053c0c700d238bc28481890f5d01a641d80b3000e) (ReplayFast.packedGroup 6 0x22e444f88d1095a2eda062cbad092503060ec8dfa815700744a1801d121e029c00e80ab12262cfc1ef8951068223f2055c01d1c65029e05385528153090411a884e814f05ac05380ab0152090475e80c504821e7c35d82411ba619f43218235028a115c14780c1107903161fd82410db61b041208dd30cfa190c0a2827f08ae090c04e8287051e098437140a9815605ac06280a90f72374c33e8643176a016a054c0a901550316054882881830f6407240ab814e374c33e816b003a02ac12081590482374c33e8643046a051422b8841052620fa055cdd30cfa190c06080ab018a1ec40b387b2818b374c33e82370c862f6c46382930d9102ae06080ab1ba619f40b18143175a041a060c0ab1ba619f4321882110461e440628bad02cd02ae6e9867d0c861004055824104860302055cdd30cfa073432180aa839b374c33e8e6d0c8620844118191018a008c412416b803a36f400e88ce814f1a3c2a9801d12ba140c05382411df2016a053c0a702d507160a2883082d73d7c4144167852607f422b40a7814e007405487a902c7374c33e840104d6056412087b30f62062c77d41598c861e5c3c8879900d30a4c03440c789ae3dfa053c0a702b20f5459f80c704823c22063c3d5167e031a0acc0a7003a3d042f5816302b22f6c7a182931e91058e41c887110f614241498b7c82b3168c341813b8a4e090445f41078c8609040838456818f2e9c37840a7815200746e9867d0c86029c06388cf04822f6c5d68107820e3cd448341079bae11ca063c0a71b7a374c33e8bad018d03761498456818f190c06380c510c60ee45f940c7904621940a2837b08ad0316149867508ae051440f40a7814e374c33e864305720904055cbdb048a1a1c14986fa814f374c33e8e6d0c8636a4055868707be03041218671014e064420289a7104903066e88ddd08ad029e6e9867d0bce090c338844505260d44053810707e2106433c40ab9ba619f4223868717e61cea054c3fb0d75024e0df8268803b00742218163095202a428f81e7035206dc0b58474809b2acc1b4401d812605640b1801d055202aa00ec09302c612a40ac80a9009a058c25480dd003a02a41ff8159018e0ec40608167018a0aac1508eb117c225d409d40c58a4203141b3416795be1fa44d285ad04760a8a063c09302c612a40ac80a9009a058c04980c1050e0524063852a81bb12140ac40c18126148c0e280c1015e1142060c09302c607a405481c5041a007406e83b10866106428685270cf6361c50180c111e1037625481670099030633f8acf1e3626ec1e2404d87fe073427484f5095201344ba80c101b9013603780ad0099083600e81c503d20f7c2198419140623c4710861082cf030c15582a11d620f7c27e8459041a059c09d41e98d4a0716145809282c7007441d41598126148c2e6849081bb085c0dd81b50351024e718801d803a11ec00e809310120dfa049c0a906fe00745d6815904ca12a4049824706ee07140a480dd03d20a1c159850d0a4a19f4341867b1cda158c6c3816283d312a410c845f036613a40f486f482c714341428b851b4a1d1456d8b3315ad037610c83cd0a42030c0b1821301b90ace56f89a5089216b411a82a380b608ac4964285878a132c521426586fe00745d680f482b3121400e40f381920bb206ec2e908bd024e60f80a880470864049401d81ba0ec4054852306ee0dfc0ee8b3f01e612a46428de1050a0acc15183ef033e3d9400e802281e703741d8837f0a46077459f80a901ca148c0ac8abf093e35a2072c219015e23ac7d180e481bb0dfc054852303ba099422784a9190a378407980dc80471bd401181690921037610c80af19de21a406e40f38952321415182b309fa14c4079835d0dea262424842658a460dfc0ee8377038a13f422784a9190a378414384991992019c62582651ed50c4e11a8a0e84cb36ec33e85e31cda0c4c35f8264893312a427e8f59073e1f5461d8ca0889f148c1bf81dd06ee071446185530d7e10de366805a87df12a4664437f8d76074c1bb40e1818603841e4820b01c5079e28f81b9037a11d20b4c1e702d106360c681bd16dd03861e480e086ef37ec054428587622b840b1c21902c5038606180e0818f0ddc11a86f68153031c05488b7046a25c2054c0a909fa104427983ef050a12a429e8a0109da01540e682470386322c33b8b3f04c6130412985e90c1a019419b82fb06fe39321f7c0c7015205244cd4285818e266a132c05b1dee08d44ee40c7800e0a1413280c7089e10dc23d83ee889f244c261431382b2113c1898b0705e22bba21bc437046a1ee221bc7cd06821f2a1f7c7bd0fa23a4430f40f59ebe03d21bbc67d1cda12da132c0a9031613cc05484110a1213f4292867b1b660a142548377000e280429e84ed00aa073412381c319160fbc33b8b3f1e4e098c260825304ca1834032833705f60dfe230812886ef1b7c142c68f018f1424054828506ee031c3768f5f09522804293867b1b661be41b540ab882a07340558cc6818f02a40638377850a142405484fd0db212a43768a0106ee0dfc293867b1b661be47ac82350bf50dfe36986ed06ee0ec4054828503b62cfc0ac847b086e08d41bf4437960e2bbc7618b0086ef1b64369828506ee07342218437046a165a21bc5090a4a19f414281db0db20ddc0e684370ce6))) (q (q (ReplayFast.packedGroup 6 0x81627e845f0a6613e20ddc39105a2251c1de860483270ff417f416d8b5237dc2d58e15010e3e64076838f025b0f9c212411b856620ca074c7a701d2254c786883281d3202c4a98894803f03a400d805d003e008408d81c302d9046e074801b00ba007c010812d02363282096c01b00ba064c12f800501d2081402a84c103760cdc1798fa5025a125465b818f0a9d081600d801f0042046a0c9c0e90036017400f8021037e05b602a811b95660a22074c01b00ba03a4259811b038206cc00284c905f5046e08d81c303f211b4124411b89da139c0028475031103a608d801b00ba14c400f802101d20e3423e816d04be064c11489910f8e26544cb89930972142c00284cd037a0bec6ed82f302de081411789fb054e0fb44c6422980360174010816d04be064c298801f060e2a6c12781f9037603f4179822904090c1e0c9815d0fd61fb425c824f1916070c0fc419392d21f2c0ae89d081d314c42418a8903ba1d740748192823714c4291811b060e07740c98fbb0236148c0ee8eba832713b40c98f92860f12cc0038bbb093e0abe75c805a853b04f400e428191ee08d44e4426585ae0a74029423d8ed61e020c9c4850942165433b845e82bf05bc0af418d8622058e167857d0b0a15ec2fc8e2704e6025c1a2829908c2131c727411784ca0fd4473814110ad03c609d851f01e202bc0c6844d03260ec4295867d0c86045c1438162822f10541c58361022d064e23f8192831b11340a7801d1075058e22b8c01027a016c00e8151847605143f340f1847a06344bb844d0276058c2e7828108fe03c402e8151194221ba140ce13187623aa0b1c4ff004222ec183805501e206ec0b1418d89fe113427784f702760a0425182af1b0213bc27f80f1031a058e0a78162862713f4189436586560c2c64a4345859e0d1219cce011be60e6419c8bf50b8904de2a38136802f005c1b24313894e363217ac51b0a5d06d60dd81b503550b8e2558075082e2b0a160c3d71b7d0ae629884090be9008e1e48b3f0e46008a159c879013e1bba10ac1450429071616082e31539051e0a381c50f49051e0a181470f810aae17a879d0286209a151c291120d0a2e1a783b317ad09e638688d704861cda11bc279106608dc46b4279848215ca135c34f0a22136a134c3a7161903a607489d684cb11343ca416592b2016a09dc0ad000d03162588b3302ca1a4a056c0e7018a04ec45980ac83a7050c347413b81ce0314056813b037606d45f2413b81ce0314056813b04ca148c226826b076209a413c81d304cd09e620b8b4b0956032c6ca811f075509ae03a818f01fe124c42682cd04f2137c13589fc84f30b945f3426b96aa17fc5bd413b83b225ac0dd8be4815b099421b80ad0cfa374c09d8890815b113432181fd176501c6056807084d31b943ee426584ca09a40624265818a1f5c61783b108322e0c132852b0cfa190c120826b1766294a135c44d1de23e845af826a84cb039c06287d7076222fc292867d0946105c02d8165095a075c26740c5803a04f4073828b07620a8c062826501ce36446d7827884cb1344293867d04fe2b746e340c58546031411a89db0546007409e80c5046a099426885270cfa01a44f042659cba0992151c28b0762007409e80e7117e149c33e864308ae0a1c451801d027a22fc293867d0c86115c14583b101ce2cfc486829312350a2e00e813d051614ac33e864308ae0a8c14380e7089a1e8a151c01d027a1134295867d054632c426882350c862ecc28e42a9804239c2151c01d027a14ac33e864305432ecc02d40c581ce1134062828b970611340a7801c81cf039c71840a184860282142c1e901c9039e14280e703d10a1607280e78d76374c34180e709560d2c3bb896101ce0a0e255816684d31134134426b846a20da134c8d31f2909966c8850913450916148861c8427091c1fc40e781ce090c0738169027a08e443985091155039e1098169027a039a109c6f30a1205a409e8872841b106c31a416b85260df20b4c01d1c6103863bc82431285008e01180e0801705cc0054163889605a2005c32d0015039e07385270cfa190c083cbb30695039e28486ea818f041c71940ab84721b0a053c2430dcd007600e80c7062602aa00ec20d02c6007407380a682c708340b580c70156226411a816313d5083606380ab03d3090c11a873882d7031c055801d0a51031e055801d018e16846e9867d0c8608d43e88ac91411039e1e880e6818f05ac06341e796aa31840ba8c14818f031c72541cd97662772034c64300d1031e055801d0e46041c063823504861c92063cdd30cfa190c12182350e4e1b147038293018d041e11a82430e5d02ae055894d020e02ac00e891712aa0fec49381638526062c34a410781560396387823911b102ae05580a701ca058c0e6805b020e24346e9867d0c863004143865908763d4c0ac8e0b1201041e6e9867d0c86041c48641cd814e02ac072816b82c60074062c5230189058e05381d9094a09b41238e8281cb374c33e80e500b605ac486864300b6300421d816282d7374c34184a502cf07641418f56820f21d448d40e581ca041c02d41638cb225840acc4b1092d041e24f896081cb12940ec895712421a24072866103720bec129825f02de1ba2072c1d91bf6007407286fb04722312072ce3d0cea0a4c08d8c1908fe) (ReplayFast.packedGroup 6 0x355c04380271ab20c5421940879aae015416a8d5a804f01546ad833304ee009c66080c901323432013c3330006020418f8ced1f1a15d42c280268103015421a8000804f020401383428103000c16980551ab60b8403b40558002035c6608c271aae020411f832d00fa35541c18087061201541a184610c3215bc7c68e9d19da34fc190840f08ba18bc247408780fa355400187331a8e33b413d8f8d1ab215d418687c281030f7c000407d8006012457b8e951929000e0018ced1a760444695806101fe355c1968dde80ef0c2418c82110685000e07f8003198234ec11f863b1f19000e69d80d71ab603fc6ab82d5065a068409083950006169a020c7dd1295009e1868cec8003021c6aa804105d20002001cdf31c020b0c00880ba800334ec0008d5d010e355403b8d5b00820b34660800300fa33b47c680270aea16140818d59065608c203ec2d306120c646ac806506560d0c30c856f00b23a7469f856900fa353a001ccc11a7600046ae80871aaa01dc02082cd01fe009c67681210abe15c474e8d3f0006038a013c0271f1a15b42b885790abe01ac5b889a10612067a001c0ff198200046ae80871aaa01dc6ad8041059a094c6128c270222189469581210b5616a42d8855f0ade37dc2c28053000603b41f381391aae311c447845d071e0c244af814f026e16942d7400180ee356c00080ff010234340648cc11a7602241c88d56811304842af8c471aad020600080ff00820b346ab80811a75000603b80871aaa010400082e901c5000619780871aaa010416680c9198200041a183090e6633b402f8f8d0ca615aa043c0771ab6010416680951aba0cbc69d80871a1a03246608af707ee15d407f858500923252043c32f0726022420f83e7012234ac04389ef097a167c07f858500920d0a048c09101ee03fc088822d19d902262c085990c3616c41a180890241025669d828700ee010404a80f31a19025603b8d5b012a012405c8619111e355a05cc0771ab6389c7bd8d56812b03fc09085a90af217cc676811102da34aa03bc0771aad022607f804880ef010417280cd1a1a34ec06b8cc107460e646ae832d00820f346aa802d15ee09cc345856b0ada15bc700810d19da02246958111012a108c03b815b05a502261d18397073601840438bc70a9a078c21f8e090f0d020619c88a480930c2418882d319d9010669d818704a602f40668d0d01120f3c06b8cc10092355401683b1013a309c1538af7050215ac2b68e010ab60674020807705a63a247288309010234ac05c80610a2a06b46ac831b0be906b62e382750a7e0bdc14c82970a9210ec1a88dab03c62f420cecd55021a33b205ec1870092355407f80d7198218ec57b4089830e01246aa825307ca035c6608089098e06b401680530aea16140ce86031ab902260248d55030e094c06b8cc1005a033468683e5071e0ec404e81ad00a615ac2b68e010ab602f405d80110112124c2268c6b05360c241bc85b70d0a361413441ad830e01241538d54830f356c12981871e4608ec12081ad1ade318c30741ad84a601240c3820b1aaa356c66082df005a2b841c780530ad637cc2488461058e355a0c3c187175210a20c3cd5d0a46356c0248d550376355a024c18704a601246ad8ae11aae0b5414081ad05ea19120c3c049019a343406b8cc11aae0e8c1cc84291ab901266ab838f0092035c66080cd030d01261c78d571ab60124660824906120cb416c888f0c32389c2b782fc8493355c16c82531a8e09ec6ac82491ef233b430287330abe39d469d425384a6356c14f82a5015e1f12152c2db05c2355466080498092017214fc2531ab60a7c6ab82ed035a355c14f8d55059a094c6ad836f0c550a7e16682531ab60dbc1528381053e0ba46608d57056633b477082d285673e342b885750abe161415983911aba34ec4d0888f1a560c340c98d588567311c2bf83ba84a70acc184825285670e0c6aa82a706de035c660802d15ee15b42ad84031aad0a9e16e80d71981094e6ab83831aaa0dbc1678273015e035c1698cc119da00b457b8311189e15b2124c2d91f823e32019c311006508c61868342845f229c035422d8622229c2f9419d833a355a03ece2500f908461958d5883f33094613853c835b0e540d0c0c91a19067e6958f971ab104360868650833b0e3c1d0818787463432000c6190c2a15bc329800100a506066ad816f85aa355a0a5c0d11a19040e07f81031a5602446e1411587fa21a2045c1150d0101f630a85a7024607246f24055865a0d0c30c8e270ade1e32027c075057d00c629a84a9009e00c422e81a1065100c602782291bd22f4c27884ed09ce13bc184818f040a19dc1298055046200c40de819d000901560dc825f0a62063c61d819f00aa0bec0b788ff03860012027c4ed029614c411484a9009e06b403e8187187619dc650404f8a6a12a422e8329045215a40c7804f04da022c0c081f909e2139c70f821108f612142438007098a1ac464541f99f260bcc0fc83ad04be08b41968e86830307040068004811715a422e8de917a608bc25682fb18b6315c045800d04e60b3c2c48c230c120b12027c45d0ad237a45e981c3030206fc1248c5b18ae308c232804e84930604117c45d1bd22f4c184822f1c3e0b3405f422f851202fa114c41709fa01d42548ac2808f104449080470781)) (q (ReplayFast.packedGroup 6 0x2334008c23b136d00063e8821f174201dc00089ed07c60f6c4e688a9119a01e4503807b12e206fc008407b84b200065d089ed00ee0f8c4e687d107b622a44668079183e000203cc479042a2812000c7d112e2087c503815d000206cc1334077843e1f446df85ed12e2281c0ae80010366024a035c4b51e2d018614e8bb280bf2a7474b85d080ab17f450c8c6680a7127c02d404f8972092c2e5854280733b04029848303aa03ac01c84a11ee61f9201cc48301d6103c25084fd009e0e7c29e811f09de13b42788031040a080c01c404f881e128427e853d0062013a029c4830b9a1b82027c45d1c863bd2024cf05101a225c0a089548073128c19140359716005460a4033882e12ac0274027913a009c4b28dd30cf6361c46a8035127a19fc5db8f19083222f44a483dd1261009e4b28dd30cfa39b40198027124600d40b2847b12020ee4365828d122a08a44b04035806613f44a48a17073e12a44184033929225440198931004e248c1da8cab0cfa39b401a8a9d120100d60198931004e248c1da8951195619f47368ec711a62452019c9511292280c05680238432008a013c7231291006e5bc805a80230574000400f8a0a05f423440098f6a050c4124003881e10440b440019a76000c0048d59066a01940008cf90216377a001c0091ab20cac0078d5f0006354c0048d5900ca38942d381b70c66353a007c00f009233b2007c0110302003c6aa80091ab201942c48ddf0b0a03fc03b8732801f00246ac80650022356c00d8cc1000233e4007802719da0c3c7df8dec804f0b3470f400f8022356c0018d5300123564032801b198209d40008cf906ea00d47168ded0f1e163c2fc8e410b4e0a5c184830f19da00e43448fa301fe063c2c3862d1a9e003c5c881851a99006e16f8dff1ced000e0088d5b001235640008cf9009233b40e18d5f00363304014800305c2014c6c98d550ad615d426480450ac216146a7807700f62e442d2818f1a9a34fc0958184803700446ad80091ab2000467c8d5700363554185805f004d006e174801a804f0c2c7b7401b8092006a008cd5d004e0044024823f0037387c67640119aba355c0008cf90022330401480530ad600246ac833300ca3892008c011004e3782008c0091ab2355c19980111aaa00cc00d80651bd900ce6aa80091ab2355c199800119f20c2c00183431982185c30d85790abe31d46768e7502f5006e0048d590fb2006a008cd5700123564000801119f1009e6ab80091ab2000467c82cd05ca0f7c0138011871e0e847bc80111a19009e6aa80091ab20bac6608af70ad6171c00dc12d05ed00260008cf91a7600240198cec8013006c00440119b463dd2004cd57065a002469d800119f2004469583fd0605004603081011bbd002669d800119f2095c6ab80091aaa16ac2b78af71982389c6ae80270c8d00260008cf900120044676400980120b94022831900f22e6c13d8c27056e0dac089400980120154676801b863a0c6c0fc4009800233e47c28d55001234ac02a8ced1ab601ac00d803905fe33041f382df15ce34ea035cf851aaa0154676807901fe34ec0008cf91ab60024695808507d500260048d5d07fa01ac07f80f880d7356c02a8ced001235741fe8c3b1aaa000467c8375006a01ac6868f1d1a7501ae00481151ab9017e2fc802f8c32223a004c05519da356c0178d3b00be00246aa83190601002609085ab0b1e169c0008cf90c5a0024329402f80aa33b407f82ef005e1a2418d8e39095607e202fc00119f209ec6aa8d5706ea0b441c8845280ab000467c8011821e0042024c00119f200ce0848010805f356c6ac800119f2330401482e100a615ac6f9802f1aaa251c6ab402f9ab63304170832f000233e401480530aea16141a18309186e0f9c6608d5b05c2000467c802900a615ac31b832f1aae0e4420f4011800233e400880831a1a0214695806701150046008800119f200bc0198d5b02de0124660864d1f1a17fc184856d031e089c052836f00aa11740aa405580ce01540d88196809300440198d5b009205bc0008cf9005e355c02f830900d602942c5859300fe164403e8d5d07220eea03ec27b000233e40c9807c80d7017c1848011007e012413d836f05d20ada02fcd57065a00cc6ad816f000233e4017822e809300cc6ad8011000233e40178d59061a0124660805f059a378202fc00119f200bc6ac830d00d615f42c2832b06850126170864c806700cc660800119f200bc0338d57047e099402485fe80670ec40088287000233e401f82e71a7603446868d570066356413d802f0c7e3c741848d9c80670cb4017805f061a09dc035863d0af615dc2c78e150aa2171c0518f7503be0be41cb839b0882136a008c00119f200bc6aa86510be633042bd858f00220b6c6ad8033011a028c0f68d3e802335542f9857b0b1e1944660800119f200bc0408d5b00220dcc01980a31aae17cc2bd85f91c4e15dc188805f04e6191c04b82990a92144409f81df13f500ce0008cf90106052a008c5f30af6163c017803300220292040c5f30af6163c1ba862d002200ca03ecc371a560f9c4978d3a80ab330469f8d4f18923d42024c56d044e195a013c3910732052c6ad400395ee3a541b240019aae01546ad80011aaa0b44001832d009201f41a18cc10c3203247138f7b1a19000602a80010102) (ReplayFast.packedGroup 6 0x16fc114803300fd018e6da85c10b7e12a403f80d70a6614ec4cf84ab0296035c04983b1078e0f4c14082af0876040456482350c92271c03189c48203035c04983b111e60e7447a40d781ae04046cb40d79206050c09d80230cfa190c4828a9f01ae2eca080c1550286240c09d80230cfa190c1578c01050e140c32c85bf03ea23cc0808b0b0966384c277862882ab050c48182af0876140c11285c08287365c0a185bf00fe08a46da8111029701e411a8f5c828701fc0a5890300b600e425985c1120a022c0a188da829701fc11a89d3007212cc6da81439206127c5dd40d7828a170203ec3b9115101de3d7807d00ed034606880d6827f068c00e41399c06007208fc0ad018d044625481d9099e070c4b5406b82220942007c4b5087207c4011800f00d63ba4341815f0b66395c233832d023d04562c380ef8abe0452032c5310625008e03280ef004604e2088c1570221008e06180230a560ec429385051ba6148c6b48b05178238141b184268273374c47840318062083a099c031039504b60188ea8817f00c405f412b80621552094c0310251047e0188e2c822b00c40f9411380623892088c0311cdd043e0188666821b37c41ff40e38916038c246410b84aa29ca081ca6b12f22932080c49d051e0a8a07ec3db012503e6753805a81e703cc2a040f7927a08d44ff40f59d5a3aaa079c2410db903b62e9805881cf090c11e40e387c6024a048c0750d19018e2db8ec6806300c40318dd301c50196048852a80c7018c076867d00ca039a076c0ed046a00c42918085007201f2076c6b5007201e2032c659111203ca031c0631c22016c031c0e300620194031849a806300c407640f38aba1aca076c6ab0d3e08cc34e40e78d5e08d435140e381ce1ae2018c03101c603ae1f0809280631af402f803081cf08d435440e38d4e08d435b40d791ba08cc46240d1846a08ec4d740cd831e03d205ec40d017a03bc1df81f70712166c61b825b10ed02f60778daf0179031618b80fc817b1d34073850e80bb017413140bb812638c201ec04b007a0bb205ccb97173214f2052c18d0cdd028e0998a1a8127087c049408d8412135c0b54009811a0024495408d828a023204cc1db0a2636cc77381ff069a02dc1d5409584be00ee01d805c81271514297409180f61c8c048872901220ed471f4091831601ea046c14110f9022e0e48f2c8113104443b40878a0e3e72042c02712c5020e11d87da810314c400f8a7480ff12fc4e7407d846a004203dc01100bf08d403c4055887a2ec2008c03112963acc008894900aa017c056808c80ab00c44a58eb30022252403d848500a901ee018894b00be3acc05689431c9600c400881dd1291017e07a8eb3002203044a440558102250a018ceb3002225243dc894d006223ec02a89450a162e8449484831286022c02f8bdf121a139c13e4055802211f44a44031802212244a4401180b603d401889430876253425880110b4616d42b28c010956056448640119d66004402a894b043636fc1d880311286188c03d890d068223ec16083cb11523b1c494407b81ea2534018808712850156018894301ea3acc29180830956293c4a640318062131c04280f4806303d425484fd0022131c7598945095e00c44a5821b1b7e121c1d8894d098a142c63f86971cda392c114865f18960cc2018c9450022131c759850500fd00463dc8031129600444a188b708b6251423d88fb0d8e03d40088089128500c600889430062243424386d0806300c44548011128622dc07a82b9126e1ee41a88479128a10f4257851303c201e2018c0f50022250c2548055121a00c4331405581ea00444a184a918de24dc1788011128622dc23c894509a61ee2008c8b71d6602b44a58091125200444a685150126243421d80f5031e1a842588341041a23ec49b848100f6251402a807c812703d42558413129a01e412780c4802324a445480110516243447d80f5057212043dc8945129a05dc4174011915210ec7598875073a19041d8859d0bda00443dc40919d6602b45d0894a811b11dc4a1408b91520a444948e850389017e21c85df0c82167402f85ef1152288445b40898452391a042c0791c8a08a4486894908f61b4203fc5270cf6361c4a48945129a2e3c25a807e8103251403c8e451dd2148c040828701062f9c22681fc8107016c21d894b129a0a7472e40819832252a03dc287051e370459540119e722512000c0011416004404088cc80f302140008a0b0022233403b8081140901de008807a800300444668001091211fc03b8a068023233400080110912283423f8485140e1f447d68a04802302144668079002101fe12385011d9501e6505825d03e21ab45048a0f096219fc3488d88800301e40008a0b119a090c39680f5045201fa040c0810fa100060008079119a090c0ee872c80ef01dc3e84079940a23340418001141a392c03c809d16962d4a03cca0f1ba619f403c827e810f00cc7254083810602160008a0c810728144e689db051e23345078dd30cfa190c03c84568103148c03b8a070482211423d89cd04861cb4114819480ff276c1a089cc80ef004403f8077141501fe506897102ba03d476e81d90cf6084c1364077941a17244b84001800201da03ecc670c8619a43208d87096a2b3c656866d099501ee46680ad002101e60a287d080ef)))) (q (q (ReplayFast.packedGroup 6 0x10b40148b59164e00ac30d855f005a00cc0178b22806700541c88b4c805f018c4504029805e00641708005005200ac30c861b0ade157c57b8e9d1f1a32f40198123170e032c5d5403389fa13fc6388c0b16ea023c0a782a900ea0af2014cbc918f6018c63284c70a6e032c5d28a8f00520ac461c402f84ba14e41d8842d04763aca016c4ff11523acc5938b4101962cb4591809f024100ae1978019098e13f427f8349068e0b3417082db06123eba012c3b500290066016806309fa13ec5f68461004a00bc00c8b3d187e30840198e22803300bc0128bed005a00ac00c8034806737f42b5805700b1006601980050a6e018c27e814f0b5e049c00c81ab0552380c23080590ad637f40b08036806b009429b806309fa00ac0a785af024e06ac27d802f17da11840168b3502c216f42498609059a028a017c02517da1184016806309fa13ec29b8085029e06ac01a804b1672124c0178b4d065a025c7138e1a805f0b3427e82a909fe2d241728e19057a2d345aa8b5106123e3c713802e809714dc03184fd029e16bc00c81ab0552380c27d8173092600de1668461006e30b457b856b1be6025c618403789fa13fc70c82bd186230d403a8ebf016a182401b8b8c806b009429b806309fa00b4042814f0b5e00640d582a91c062fb423084fb09fe2cf424982cd006a315462c8e19057a317403a8ebf016a18245c980378aea32f201ac46100c62e5462c402580c613f401a814f026a399c0c786990096009459e8b730fa63152012c037006a04d434c804b09fa053c0c78e67005a00940b98b6d0fa630b2012c0351cce04d434c804b004a13f40a7818f09f6019a01bc0351cce04d434c804b004a13f40a7818f17da00b427d803700a2019e58f8b490cde0c440b18b4c80a311840288c2d00163232028c46100a215ac2b68df30af2025c3378b76806f018c59e8b7318aa2f8c028403580c600ac604802d18422cf427d808517da118427e8493059a019a015c4fb005a02145f6846100c613f429b803700562cd462085bd092600d430482cd035e028e5a68f8f012e3eca015cbed09f600b4042803708c2018c27e85370056124c01a82cd035e30c4332856b1be63afc04b8c351c3230b2015cbed005a021401b802b08c231046fe856b0066322201bc461005a00da042c08501462cc40b98c02814705d41b8408580c62cf46048171184100d65f6846109fa13ec24982cd005a018c2618035167a302461080678cca15ac6fe8c40806b11842648035006f2cc4601800b181d00d627e84fb01d2012433f832f02522cd4015812c805b13f427d848b00ce13f427d802d029e00d4598847116ba132404284c3028e05044494035806600b40338035006d015e1668492806b11c400284fb09fa053c23082e5006a132460d8cb502ea00ac0748057194e0ed4164405789fe1fd43d94035898605d460a80350a7213ec27f833d142900de27e802d107609740a7806708e200dc23084fd09f6124c16680a3194e325c60d809712fe015a051c4fb099202142618175181e303404b86070bae09040e7402d831e019c230806309f614dc016847116ba132404280a301ae06e40d440a389922d345a480970c0e175c11d81ce805b019c27e84fb005a11c42498ca7059a13242618175181e035c0518c8d16ee0c4405f402d88e2063c033846109fa13ec24982cd014a03ac64b802d012e180430485790aea19bc02b8b7f0146306a075c06708c202fc099803110220c24138830119210296031853701ae06bc70c80a5183632bc015805712fe3afa052c4c9098605d44088c1280cf11840318b3d08e2316463482d700ce2dcc018881101d63152033c063014a302416b84fd09f614dc03381af107603a400e8309033617da052c06309fa13ec06b81050146053c62a802516e6063c05240eb9c32317206bc04b0209015e0ba805680ff018c62c8c8317ee182c5bb403781ae2d2401b8b3080c7018c03f84fd09f61334249406380fe13f427d8063091d038e16b800481af00b40158c0c8127267457f407f80fe13f427084dd03ae06cc0db847501c501fe29c833d09fa01dc03f403b89fa00ea03fc4fb11dd00d6605838f09fa13ec271849305960f34065803480c7138426e81b308e90156358813b0499013e2ba85850c05010e27e84fb091d00ee662855680670b343c24005800a035c0758db4800b018c06b84fb0022090c0028c4b0ead001600880d7000a36d410f847900fe170407e8243048205145d0851709f60ab42128c7d1a92380c154813706da36e40a98ccb008617fc67840059516365c01980050b7e00ec6318db48077087406b4033800a11842df84c50312035c03180331ec61234114814a8067087463f400588c2013c2628189006600ec002403380c6035c75180d700c63d8c019804f0126197c53b846103122eec5468a85087a015400888a90cb60d442f8409380c63c2c06b403388c2013c0c4806301ae265401980931ec6263a049cbf90101013e06b804f012610644f8898e8127035c03185bf1e16013c4c68bbb012612e4241807f0872142c5fe842b05e203ec79f898a809f2eec04984b901ae11842df85c1090601fc031810d02ba1154027809503b23d8c515409381ae11842df85c1090601fc031810d1e162654543815d012a18a453f835107e6016a019c4b31776) (q (ReplayFast.packedGroup 6 0x4c402402b927e014c5c44013927e2e2401084a90016004c014c0091eb2127c4464013801608a4554893f17120084576822b0682004c57540258f6e08d43e74021822203da00cc9f9046a24e200bc341000900561488004802711ec002400b801608d474f400b8e56090c4654009802a005c1d880130012018c29c84fd09c2137427d853709c6002c06a84cf086a122c1d58475007600345d74015802a005c1d880090a72033c21a8028802b004c03185370029005e00c80170f0900660098036802f004c0318537099e0b340098019196a002427e84fb05d2327c649848b08c200c200ac4cf0f09004e004800b00260354067800d09ba13940e182170049004e005800901b6004c00b8015013a002c0048539019e3c045d74017802e018c27e84fb0a6e305401780e88027002c009800901b60082009c0130016002426e84e30762033c06a894f075600ec5c540138012018c29b802b0166004a015c5950011004e0048e1f0012002c06a80cf01b6001400b853909f613fc08e802b002600b45f48b6b182a04242108014805b005c27e84fb01d1004e0318b8b17260664009402b800a137427d84ff09c621e408d8ba307660eac43f4017802e0274012800b0012033c26e84e50386070410b40258012002c06780db00c613ec76c8772802f002c00480cf0032002c0198ba3002e106427f84ad0a721374271867f086a0eac4d24019805a002a00bc00b0012006400b80db004a13fc00484fd09ba13ec27180cf01aa2f2c5d1803b012613543ee4025801213fc002802d00fa008606a8ba2802f005c0048539013a047470f800b0012036c00b809d01fe0064010802b17f632cc19780ef0241005e005800901b6002c0198017003213fc2568063004200940158c6117f632cc19788a90022027c3c181151bb100ae27f83751151009601984ff0012137427d84e3174600440678bcb01cd008627f8021115200ac0128b9c80670354004402b85d20022010c00905d2324a00bc01909fe002c004853909fa1374271800500fa00b4659802b192622a4008803f002e0aec7158021074a2e8c026809f040100b606d8008805713fc27e88a90522038200cc00b001214e406d842e8017002c00c802980120ba463882eb18ee31cc29c84ff0a6e22a41ba80b90192026c5dc401998e6001400c82cf18e10066004853909fa13fc29b803f056a0aec13d8e1f0649002e4a7878518e600247d582eb000a131c27e84ff065a0b3c63884d9061200ac1a340098032018c29b84cf038600d4004803309ca13ec0058d430059002e031803518a200cc5a2802900160b3400c84c704ba03b40e84035801200cc2728d4300c609b401a4009807a10a4004403d929e002a01bc0630a6e133a01ac4fd09f60152019c01900c614dc541402d844231b2005c00b169a001401682cf169100b602184fd09fe0ad40058033005a04940318019010a11c40a6403388c213f427f8063167a006429b80451c32133c15d8b5108e20cac1548b3502522cc2016c4ff09fa0ad4184800b024a2c7c0318b3d0032131c0368b308017001401682dd000a13f427f82b5001500b6002802d05ba002c002402d81c600640318537099e316427f84fd000a2fdc0168c9b04f638641ac8eff16ee2e7c43581c3021205d403f402d80320c24263832b1b4200ae089861480130024016402980c630a40b98c508013018c00c8009075e030c01484c7005600141e68dc5006609ba015c009075e137427183a501a63c0a004c00900520064263802b059a00b401a8bc9178a0b9401b8bbe806b00b400c802b059a131c01a82e501a631c463d8037809e2bda01ac02d003200ac1668029098e31dc019ccb3065e032c5d183491d2a32f2016c00900522c9c7d88b54805700a429c84fb09fe00b40158b54805b001429c84fb09fe18c4015c43107c9002e64682d71691002605b83af005200640318537099e13f4004814f0382002c01584fb016100ae27e8933016e12b40158dd90276008c03185370d063d5c574402b89ba139412382170275002e03180190a6e133c27e8009029e063c0e08029095a131c27d84ff00562d646328ca318720b5c1968173001600142ec803308c600b41ce87f6806713f427f85070a4a19f4321867f0ff21634406402b87320064263806318b22d34618832f02e6043a004c0290032018c29b84cf095a13f427d8009005602140dc81a9006603a4024889b073231640ba8b4c8067305c1cc8c0e805713f405b802b09f6123c33c80630a6e133c066879f005f06f40d4402d89fa1eec12186d5175a201a015c0630a6e133c25684fd08fe11c4002802b0f76090c4038bff0da900ae27d84ff00561fdc14588128057137427284ff0276085c1238dd90ff2021c40a40098032018c29b84cf09fa13ec27f800908fe11c400280850ffa20043f887ff10060a447cf400989f600a403184fd09fe00243fe88010f6a1fc428682430bc21b3c3f78241040e1e6a004c06309f613f424780290a6e02140dc81a900560b940048c17180e303c606832f1c36389c323400989fa0022015c06303cd00a600c85370a72137427d84ff09c60ec42168029016e0ea40bc802b151e0212015c3b109ba138c01480b7075213fc29c842d09f600640318ae1008213f40a782a905da00f415e852d00ea039a014c5390762) (ReplayFast.packedGroup 6 0x160c2a540038006008c1c3402587ce109a005c40b0015008e203800a804314c40054013800a00040098010803f12240008b83000d007600e847d000d00765c1847d000300044774007800208da002c00104f1000e1ae800a800300140018011046a0002002c007000a0a14002801311e1001e2a980058006001401c801d000e0d2a00ec735004d001e24f8e31000b000c01c801b000e00740098bad000a280c009861101160d040f5401d975a001c0108dd30cf6361c281801b000a007425d808b1e5a2ccc1a0893b10a1001e00d801f000e00760e38abc800f007c0018229003a006c003849f0975001e6e9867b1b0e001c78d8eda800f008c00381f10016107442d808b103a08d403540239ba619ec6c385031666216a00fc003007208a400f4021800600e400fc7f3004d00760328003803a000c063401d80061ebc001807b0026257200dc7c90036004434787ab002602aa00dc7c9046a1a3c053800d802601e2001c13b004619f4321801f000600840b440038276008c33e86430006003420a801d00360a8413f809d004a069c08e401b827a00ac308813b004619f4321801b00063d4c6008f450009007600e84ef0cbe000a012c0030276008c33e864300362ecc22b82a1050e0a3c13f823b000a0274130802b14c5007609d801f005205a400180af004a000c00f802902d20074011867d0c863e6c1438c0102a2016a014c01d004619f43218003027a115c1438e131c610096011867d0c86115c143800317660074150827f09d61c2200ec0230cfa190c001801f003a04f422b8287004a3e6c150809d04fd0096011867d0c86007c00e8021827a041a00dc02d015a008c33e8643003e007409e8bb30049000e09d801f089a008c33e86431cda00a4010801b006202340c880dd03da000c4644031803600b600f80d0803700a4011867d1cda190c016808d0526082406e84d103da006a016c01f003a007c011867d0c86008409e81cc8057007c00e402180520084011867b1b0e19f432c801f005600b42818031006e08cc51e8b33044611ba01bc233147500c6011867d052601a400d402d80561884015801f004619f4321844d180208cc081402b8aba008c33e8643003e0182014ce3f001a397c00988a88043008c33e8643005204f45d980210c2100a601080230cfa39b401480050056002c1228e5e8057003400f803102d100a600f8169175a00842268076804b15744ee40218182003200fc01f004a007c01480210276008c33e8643005500960128029804204ec0118683001a0a0c1a5401f8276008400f80230cfa190c014802d15920d2a016c021003e04ec011867d0c860034255844d0dae2ecc52780a080572ecc38440298042007c09d80230cfa190c261814517661e2a012c0210106007a010c00d1696003400f813b004619f403a809d04fe04f4524802c803f04ec0118683001a12ac02d801f02ce04ec02d800d0956009c527802300b6003433e864318020a1c150813d0cb210ec19380e4803f04ec011867d0c860a8409e865900b6003421d8c01050e0c9c718400d805220ec05680230cfa190c5d9813d18020a1c00f8659003a00840668241176a003432e4021907602b4011867d0c862ecc2268fa10472374403d801f107602b4011867d0c862ecc09e801d18020a1c20b80250cba2cfc2ea825901b2270a00fc83b015a008c33d8d870cfa196432181f104ba007c010802908762ecc09e801d1e0a140c2588da708de2ccc7a68419025e0bbc2ac834d07d23e9c0054029803e12ea010c01f109608d4013401f907602b4011867d0482190c0e982a0801b0bbc0bf87aa800701dc41d8523017a030c1e48521030614ec29a80030822380c1548deb01be00340158689036a367a009c411168e0fec5d6801f004200dc1db8013003a37ec09f81a5005100de00f8bad07f6008415a8b47006e124a00fcbad000a0fec208887704520524615806f1c3e00ec00f82b7051100ee10c805c806f00bc0238e1f067d00d61d98004804b128c0124031894a00c2019c3e1168e02ea004c009194900c60048c4a805f00246e6402d801227f2015c0091b7100a60048ac2804b002429e4019813a07ba009c13b0f5e006400980ad0f41006600c8025015a0382012c013015a14a40028019004a04e4291802b00fa00a2015ccef018a124a014c009000a00646dd867d1cda00940568f95094a312c55888a90c26002a012c52300ea01c41e084928033047c00c80210822009404e868d027e09b41238de31951009608f80191ba619f42ee8021002602b411a8973053a07ba010c009082212ac04889fd00ea04640398e6102a6287200cc013015a14a2009c009015a3e54008811f00b620ac6e680470a62007c70f807500160c1426082f1121d002e07a8b3b0015003e00482e28017003c00581e4801f08cc11d88ca801724fc5c48013015a002c00780f7127e004c05680c10041002e0148019127e004c05680230cfa190c0058025003a04f45d98af915e62aac078806915750096012893f002602b4011867d0cb2190c5c48503001607d407c4029804a006449f8013015a030449e4025927e004c010c0210159006600c80248043008c33e864305562ecc44382a0803300ac49f8013015a008c33e864315923a9a009c01901e624fc5c4800b0952008401582350052))) (q (q (ReplayFast.packedGroup 4 0x11844f980648007000c25c805a800708ec019800307e6006a001c05d0066113425a834d002600940118005009e0e141ab82870042319c001806b0012019a009c06300ba00cc21c84b9096a0d3c027801308ca0264320804918cd004e1a7804f00c6017421c81db0a16018404c846b0c8219542b381fb002600d44d5804680c305740234049809200d6011801f002a009200cc015087200d413540038c82192c1af85c30032000a019c4b5047601b40008235006501060308040805700ac020c04100bb017403d400b80160022020c063008100e611a80388003120c00040138026042a037c013135901b600987ae80d7004c5014069802620ea033c013022d0196009898280c7151400040618b72000202ec3e10001016628c800080af004c530405580261d1a029c013135d0146009897c809f004c31c404d802628da025c0130e9501260098a6e808f004c3f34045802629b2021c013130d01062978000807f004c42c403d8026299201dc0130e4100e60098966806f004c4dc4033802626fa018c3e3000100b62438000805708740004029802616ea013c0131c61009672f801396760002006c00100660042003c4810001001620a80bb0003001c0098005000e08d40068000804736bc00280271352008c5de80251d31009e1ad85190786) (ReplayFast.packedGroup 3 0x6c016800500d2009c114800b002e0142005c001045212a4016846103e205740868009812a0224008400584760032001c009004a0034001802b0009000e00680030062006c21c83f302ba0d3c00589ab0c8208ec02780590131002e1f9834f06a60d540ae81450a26076c21c829506e607bc13f85db0bca193c7c0812b0bfa3ed470a81310676386a001c00d00320054230844d091a002c00980030a26076c21c86930a86013c34d806300ba0d344de83a4801700a41f983510152002c0f44019801a076c00c40138c86319a005c0210015004602680170079002639180110e46017a002c23b0071000e25c80030056)) (q (ReplayFast.packedGroup 2 0x1c0224005803e000e0068005000601741218b3f0095000e000800d003a000c004802f048200fa004c001001a090c02a40058022000400e8056800700ac0094001800a0004001800d046a00da000c069004e001400d8461000200b42548229001600ac086804302ba0022005c02b0015004e02080808017) (ReplayFast.packedGroup 1 0x1a08ec0008069001e0034121823500750006000800d046a014a000c003002e0004006800700dd000e0008003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24416 : (runProg 6 (evenMask 217) (s24416,get4 s24416 0) p24416).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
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
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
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
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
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
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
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
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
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
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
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
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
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
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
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
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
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
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h3 h8 h15 h28 h30 h40 h48 h64 h76 h80 h84 h87 h90 h93 h99 h104 h116 h117 h127 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s24416 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5163 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1369,(R Z5564 u93 93),Z1369,Z1369⟩,⟨Z2344,(R Z6348 u80 80),Z2344,Z2344⟩,Z3644⟩,⟨⟨Z387,(R Z5284 u127 127),Z387,Z387⟩,⟨(R u65 Z1703 65),Z5670,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2700 116),Z6572,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3861⟩,⟨⟨Z653,(R Z5360 u90 90),Z653,Z653⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z5844 u48 48),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨Z3018,(R Z7191 u80 80),Z3018,Z3018⟩,(R Z4944 u90 90)⟩,⟨⟨Z1041,Z5437,Z1041,Z1041⟩,⟨Z2171,Z6100,Z2171,Z2171⟩,Z3384,(R Z5040 u48 48)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5197 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5585 u93 93) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2428,Z6406,Z2428,Z2428⟩,Z3708⟩,⟨⟨Z460,(R Z5308 u117 117),Z460,Z460⟩,⟨Z1741,(R Z5706 u127 127),Z1741,Z1741⟩,⟨(R u126 Z2809 126),(R Z6640 u99 99),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R Z4287 u48 48) u90 90)⟩,⟨⟨(R (R (R (R Z780 u8 8) u12 12) u15 15) u48 48),(R (R Z5378 u90 90) u117 117),(R (R (R (R Z780 u8 8) u12 12) u15 15) u48 48),(R (R (R (R Z780 u8 8) u12 12) u15 15) u48 48)⟩,⟨Z1969,Z5956,Z1969,Z1969⟩,⟨(R u121 Z3060 121),(R (R Z7250 u28 28) u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4966 u93 93)⟩,⟨⟨Z1108,(R Z5492 u48 48),Z1108,Z1108⟩,⟨Z2222,Z6148,Z2222,Z2222⟩,Z3441,(R Z5067 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5225 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5608,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u57 Z2525 57),Z6452,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3775⟩,⟨⟨(R u76 Z522 76),(R (R Z5327 u90 90) u93 93),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1773,(R Z5771 u48 48),Z1773,Z1773⟩,⟨(R Z2849 u23 23),(R Z6808 u28 28),(R Z2849 u23 23),(R Z2849 u23 23)⟩,(R Z4904 u84 84)⟩,⟨⟨Z875,(R (R Z5396 u90 90) u127 127),Z875,Z875⟩,⟨(R u40 Z2042 40),(R Z5990 u28 28),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7497,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4983⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),(R Z5519 u93 93),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2270,(R Z6208 u99 99),Z2270,Z2270⟩,Z3512,(R (R Z5085 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5246 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1614,(R Z5633 u48 48),Z1614,Z1614⟩,⟨Z2613,Z6518,Z2613,Z2613⟩,Z3823⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z5343 u90 90),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u40 Z1836 40),(R Z5800 u48 48),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u121 Z2951 121),Z6893,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4924⟩,⟨⟨(R (R Z940 u3 3) u23 23),(R (R (R Z5414 u90 90) u117 117) u127 127),(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨(R u121 Z2119 121),Z6030,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3333,Z7639,Z3333,Z3333⟩,Z5002⟩,⟨⟨(R u57 Z1248 57),(R (R Z5544 u48 48) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u76 Z2287 76),Z6272,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3570,(R Z5118 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5176 u48 48) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1376,(R (R (R Z5568 u48 48) u93 93) u117 117),Z1376,Z1376⟩,⟨(R u126 Z2382 126),Z6358,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3651⟩,⟨⟨(R u1 Z402 1),Z5290,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1718,Z5685,Z1718,Z1718⟩,⟨(R u116 Z2709 116),Z6592,(R u116 Z2709 116),(R u116 Z2709 116)⟩,Z3866⟩,⟨⟨Z663,(R Z5364 u90 90),Z663,Z663⟩,⟨Z1924,(R (R Z5848 u48 48) u117 117),Z1924,Z1924⟩,⟨(R u57 Z3022 57),(R Z7198 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4948 u90 90) u117 117)⟩,⟨⟨(R Z1049 u23 23),Z5441,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2186,(R Z6112 u80 80),Z2186,Z2186⟩,Z3390,(R Z5050 u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5201 u48 48) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u30 Z1455 30),Z5589,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z6414,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,Z3718⟩,⟨⟨(R u76 Z470 76),(R Z5312 u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1752,(R Z5725 u48 48),Z1752,Z1752⟩,⟨(R u126 Z2816 126),(R Z6652 u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4311 u90 90) u127 127)⟩,⟨⟨(R u1 Z814 1),(R (R Z5383 u48 48) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1976 u104 104),Z5964,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7264,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4970 u93 93)⟩,⟨⟨(R Z1124 u94 94),(R (R Z5505 u117 117) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2238,Z6172,Z2238,Z2238⟩,Z3470,(R (R Z5072 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5231 u93 93) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1554,(R Z5613 u117 117),Z1554,Z1554⟩,⟨(R u121 Z2547 121),Z6472,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3782⟩,⟨⟨(R u76 Z574 76),(R (R Z5331 u90 90) u93 93),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1790 u3 3),(R Z5779 u117 117),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R u40 Z2888 40),(R Z6844 u28 28),(R u40 Z2888 40),(R u40 Z2888 40)⟩,(R Z4909 u84 84)⟩,⟨⟨Z897,(R (R Z5400 u48 48) u90 90),Z897,Z897⟩,⟨(R (R u40 (R Z2055 u8 8) 40) u48 48),Z5998,(R (R u40 (R Z2055 u8 8) 40) u48 48),(R (R u40 (R Z2055 u8 8) 40) u48 48)⟩,⟨Z3317,(R Z7528 u28 28),Z3317,Z3317⟩,(R Z4987 u117 117)⟩,⟨⟨Z1200,(R Z5523 u93 93),Z1200,Z1200⟩,⟨(R u76 Z2275 76),Z6222,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3521,(R (R Z5102 u84 84) u93 93)⟩⟩,⟨⟨⟨(R Z268 u8 8),Z5256,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5637 u48 48) u127 127),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2635 u52 52),Z6530,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3827⟩,⟨⟨Z609,(R Z5347 u90 90),Z609,Z609⟩,⟨(R u116 Z1860 116),(R (R Z5813 u117 117) u127 127),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2955 121),Z6898,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4929⟩,⟨⟨Z958,(R Z5419 u93 93),Z958,Z958⟩,⟨(R u121 Z2126 121),(R Z6044 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3341,(R Z7693 u28 28),Z3341,Z3341⟩,(R Z5008 u117 117)⟩,⟨⟨(R u121 Z1277 121),(R Z5549 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2306,(R Z6294 u80 80),Z2306,Z2306⟩,Z3591,(R (R Z5126 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5187 u84 84) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1389,(R (R Z5573 u93 93) u117 117),Z1389,Z1389⟩,⟨(R u126 Z2390 126),(R Z6376 u99 99),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3671⟩,⟨⟨(R u65 Z418 65),(R (R Z5297 u48 48) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1726,(R Z5691 u48 48),Z1726,Z1726⟩,⟨(R u116 (R Z2717 u84 84) 116),Z6606,(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩,Z3881⟩,⟨⟨Z683,(R Z5368 u90 90),Z683,Z683⟩,⟨(R u40 Z1937 40),(R (R Z5852 u48 48) u127 127),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u57 Z3032 57),Z7229,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4952 u93 93)⟩,⟨⟨Z1077,Z5448,Z1077,Z1077⟩,⟨Z2194,Z6124,Z2194,Z2194⟩,Z3417,(R (R Z5057 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5205 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1473 u61 61),(R Z5597 u127 127),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R Z6422 u99 99),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,Z3732⟩,⟨⟨(R u76 Z481 76),(R Z5316 u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1757,(R Z5732 u48 48),Z1757,Z1757⟩,⟨Z2827,Z6672,Z2827,Z2827⟩,(R Z4403 u93 93)⟩,⟨⟨Z833,(R Z5387 u90 90),Z833,Z833⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5974,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7342,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4974 u93 93)⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),(R Z5511 u93 93),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2242,Z6180,Z2242,Z2242⟩,Z3475,(R (R Z5077 u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u12 12),Z5236,(R (R (R Z162 u3 3) u8 8) u12 12),(R (R (R Z162 u3 3) u8 8) u12 12)⟩,⟨(R (R Z1574 u15 15) u23 23),Z5619,(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6498,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3787⟩,⟨⟨(R u76 Z581 76),(R (R Z5335 u90 90) u93 93),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1820,(R (R Z5785 u117 117) u127 127),Z1820,Z1820⟩,⟨(R u57 Z2939 57),Z6885,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4913 u84 84)⟩,⟨⟨(R Z913 u84 84),(R Z5405 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u57 Z2089 57),Z6006,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3321,Z7584,Z3321,Z3321⟩,Z4991⟩,⟨⟨(R (R Z1207 u8 8) u23 23),(R Z5527 u93 93),(R (R Z1207 u8 8) u23 23),(R (R Z1207 u8 8) u23 23)⟩,⟨Z2279,Z6240,Z2279,Z2279⟩,Z3546,(R (R (R Z5108 u48 48) u84 84) u93 93)⟩⟩,⟨⟨⟨Z291,(R Z5267 u127 127),Z291,Z291⟩,⟨Z1659,(R (R Z5649 u117 117) u127 127),Z1659,Z1659⟩,⟨(R u116 Z2646 116),(R Z6538 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3833⟩,⟨⟨(R Z625 u15 15),(R (R Z5351 u90 90) u127 127),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1879,(R Z5821 u48 48),Z1879,Z1879⟩,⟨(R u121 Z2960 121),(R Z6998 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4936 u127 127)⟩,⟨⟨Z973,(R (R Z5424 u48 48) u93 93),Z973,Z973⟩,⟨Z2140,Z6056,Z2140,Z2140⟩,⟨Z3355,(R (R Z7753 u28 28) u99 99),Z3355,Z3355⟩,Z5019⟩,⟨⟨Z1341,(R Z5554 u93 93),Z1341,Z1341⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6310 u28 28) u80 80),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3613,(R Z5148 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5193 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z1426 76),(R (R Z5580 u93 93) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2401,Z6392,Z2401,Z2401⟩,Z3691⟩,⟨⟨(R u65 Z428 65),Z5304,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1735,Z5699,Z1735,Z1735⟩,⟨(R (R Z2741 u54 54) u61 61),Z6628,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3886⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5373 u90 90),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1957,(R Z5869 u117 117),Z1957,Z1957⟩,⟨(R u121 Z3047 121),Z7240,(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4958⟩,⟨⟨Z1088,(R Z5463 u127 127),Z1088,Z1088⟩,⟨Z2207,(R Z6132 u28 28),Z2207,Z2207⟩,Z3425,(R Z5063 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5221 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5602,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u57 Z2509 57),Z6438,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3754⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R Z5322 u90 90),(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨Z1761,(R Z5754 u48 48),Z1761,Z1761⟩,⟨Z2836,Z6708,Z2836,Z2836⟩,(R (R Z4419 u93 93) u127 127)⟩,⟨⟨(R u65 Z847 65),(R Z5391 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1995 7),Z5982,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3205 126),(R Z7382 u99 99),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R (R Z4978 u93 93) u127 127)⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),(R Z5515 u93 93),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2256,(R Z6194 u28 28),Z2256,Z2256⟩,Z3503,(R (R (R Z5081 u48 48) u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u12 12),Z5242,(R (R (R Z166 u3 3) u8 8) u12 12),(R (R (R Z166 u3 3) u8 8) u12 12)⟩,⟨(R u87 Z1584 87),Z5626,(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨(R u116 Z2589 116),(R Z6506 u99 99),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3803⟩,⟨⟨(R u76 Z588 76),(R (R (R Z5339 u90 90) u93 93) u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1827,Z5793,Z1827,Z1827⟩,⟨(R u57 Z2946 57),Z6889,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4920 u84 84) u127 127)⟩,⟨⟨Z917,(R Z5409 u90 90),Z917,Z917⟩,⟨(R u57 Z2102 57),Z6018,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3326,(R Z7591 u28 28),Z3326,Z3326⟩,Z4997⟩,⟨⟨Z1223,(R (R Z5531 u93 93) u127 127),Z1223,Z1223⟩,⟨(R u76 Z2283 76),(R Z6256 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3551,(R (R (R Z5114 u84 84) u93 93) u127 127)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5275,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u1 Z1675 1),Z5661,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2694 116),(R Z6556 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3854⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),(R Z5355 u90 90),(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨Z1894,(R Z5832 u117 117),Z1894,Z1894⟩,⟨(R u121 Z2964 121),(R Z7097 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4940 u90 90)⟩,⟨⟨(R Z993 u52 52),(R Z5429 u93 93),(R Z993 u52 52),(R Z993 u52 52)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6080,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3373,(R Z7822 u99 99),Z3373,Z3373⟩,(R Z5036 u48 48)⟩,⟨⟨Z1359,(R Z5560 u93 93),Z1359,Z1359⟩,⟨Z2332,(R Z6328 u80 80),Z2332,Z2332⟩,Z3635,(R (R Z5156 u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5164 u84 84) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1372,(R (R Z5565 u93 93) u127 127),Z1372,Z1372⟩,⟨Z2346,Z6350,Z2346,Z2346⟩,Z3645⟩,⟨⟨(R u1 Z389 1),(R Z5285 u48 48),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1704 65),(R Z5673 u48 48),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2703 116),(R Z6574 u99 99),(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3862⟩,⟨⟨Z654,(R Z5361 u90 90),Z654,Z654⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R Z5845 u48 48),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z3019 57),(R (R Z7192 u28 28) u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4945 u48 48) u90 90)⟩,⟨⟨(R Z1044 u23 23),Z5438,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2177,Z6104,Z2177,Z2177⟩,Z3385,(R (R Z5041 u48 48) u127 127)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5198 u90 90),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u30 Z1449 30),(R (R Z5586 u93 93) u127 127),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6408,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3712⟩,⟨⟨(R Z461 u12 12),(R (R Z5309 u117 117) u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1746,(R Z5710 u48 48),Z1746,Z1746⟩,⟨(R u126 Z2812 126),(R Z6642 u99 99),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4291 u90 90)⟩,⟨⟨(R (R (R (R Z783 u8 8) u12 12) u15 15) u48 48),(R Z5379 u90 90),(R (R (R (R Z783 u8 8) u12 12) u15 15) u48 48),(R (R (R (R Z783 u8 8) u12 12) u15 15) u48 48)⟩,⟨(R Z1971 u104 104),Z5958,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z3071,Z7257,Z3071,Z3071⟩,(R Z4967 u93 93)⟩,⟨⟨Z1114,(R (R Z5493 u48 48) u127 127),Z1114,Z1114⟩,⟨Z2234,Z6154,Z2234,Z2234⟩,Z3443,(R (R Z5069 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5227 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5610 u48 48),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u121 Z2535 121),Z6460,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3776⟩,⟨⟨(R u76 Z529 76),(R (R Z5328 u90 90) u93 93),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1787 u3 3),(R Z5772 u48 48),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R Z2850 u23 23),Z6814,(R Z2850 u23 23),(R Z2850 u23 23)⟩,(R (R Z4905 u84 84) u90 90)⟩,⟨⟨Z877,(R (R Z5397 u48 48) u90 90),Z877,Z877⟩,⟨(R (R u40 (R Z2052 u8 8) 40) u48 48),(R Z5992 u28 28),(R (R u40 (R Z2052 u8 8) 40) u48 48),(R (R u40 (R Z2052 u8 8) 40) u48 48)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7512 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R Z4984 u48 48)⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),(R (R Z5520 u93 93) u127 127),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2271,Z6212,Z2271,Z2271⟩,Z3515,(R (R Z5086 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5247,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u30 Z1620 30),(R (R Z5634 u48 48) u117 117),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2629,Z6520,Z2629,Z2629⟩,Z3824⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5344 u90 90),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R Z1842 u52 52),(R (R Z5801 u48 48) u127 127),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u121 Z2952 121),(R Z6894 u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4925⟩,⟨⟨(R (R Z942 u3 3) u23 23),(R Z5415 u90 90),(R (R Z942 u3 3) u23 23),(R (R Z942 u3 3) u23 23)⟩,⟨(R u121 Z2121 121),Z6032,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3335,Z7666,Z3335,Z3335⟩,Z5004⟩,⟨⟨(R u57 Z1250 57),(R Z5546 u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u76 Z2288 76),Z6280,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3572,(R (R Z5120 u48 48) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5181 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1381,(R (R Z5569 u48 48) u93 93),Z1381,Z1381⟩,⟨(R u126 Z2384 126),(R Z6362 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3656⟩,⟨⟨(R u1 Z404 1),(R Z5291 u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1720,(R Z5688 u48 48),Z1720,Z1720⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6600,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z3868⟩,⟨⟨(R u30 Z664 30),(R Z5365 u90 90),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u40 Z1925 40),(R (R (R Z5849 u48 48) u117 117) u127 127),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u57 Z3029 57),(R Z7201 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4949 u90 90)⟩,⟨⟨(R u87 Z1050 87),Z5443,(R u87 Z1050 87),(R u87 Z1050 87)⟩,⟨Z2187,Z6114,Z2187,Z2187⟩,Z3412,(R Z5051 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5202 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1458,(R Z5591 u48 48),Z1458,Z1458⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),Z6416,(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,Z3725⟩,⟨⟨Z473,(R (R Z5313 u90 90) u93 93),Z473,Z473⟩,⟨Z1754,(R Z5728 u117 117),Z1754,Z1754⟩,⟨(R u126 Z2818 126),Z6660,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4371 u93 93)⟩,⟨⟨(R u1 Z817 1),(R Z5384 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5968,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7322 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4971 u93 93)⟩,⟨⟨(R Z1126 u94 94),(R Z5508 u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2239 u99 99),(R Z6174 u80 80),(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3471,(R (R (R Z5074 u84 84) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5232 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1557,Z5614,Z1557,Z1557⟩,⟨(R u121 Z2548 121),Z6480,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3783⟩,⟨⟨(R u76 Z575 76),(R (R Z5332 u90 90) u93 93),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1791 u3 3),Z5780,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6845 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4910 u84 84)⟩,⟨⟨Z909,(R (R Z5401 u48 48) u90 90),Z909,Z909⟩,⟨(R (R u40 (R Z2056 u8 8) 40) u48 48),Z6000,(R (R u40 (R Z2056 u8 8) 40) u48 48),(R (R u40 (R Z2056 u8 8) 40) u48 48)⟩,⟨Z3318,Z7563,Z3318,Z3318⟩,Z4988⟩,⟨⟨(R (R Z1203 u8 8) u23 23),(R Z5524 u93 93),(R (R Z1203 u8 8) u23 23),(R (R Z1203 u8 8) u23 23)⟩,⟨Z2276,Z6224,Z2276,Z2276⟩,Z3522,(R (R Z5103 u84 84) u93 93)⟩⟩,⟨⟨⟨(R Z269 u8 8),(R Z5257 u127 127),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5642 u127 127),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R Z2637 u52 52),Z6532,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3828⟩,⟨⟨(R Z620 u15 15),(R (R Z5348 u90 90) u117 117),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u116 Z1864 116),(R Z5818 u48 48),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u121 Z2956 121),Z6900,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4930 u48 48)⟩,⟨⟨(R u87 Z961 87),(R Z5420 u93 93),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u121 Z2128 121),Z6046,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3351,(R Z7714 u99 99),Z3351,Z3351⟩,(R Z5014 u48 48)⟩,⟨⟨(R (R Z1282 u90 90) u93 93),(R (R Z5550 u93 93) u127 127),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2310,(R Z6300 u80 80),Z2310,Z2310⟩,Z3606,(R (R Z5134 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5188 u84 84) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1390,(R (R Z5576 u93 93) u127 127),Z1390,Z1390⟩,⟨(R u126 Z2391 126),Z6378,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3672⟩,⟨⟨(R u65 Z421 65),Z5300,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1729,(R (R Z5692 u48 48) u127 127),Z1729,Z1729⟩,⟨(R u116 (R Z2718 u84 84) 116),Z6614,(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩,Z3882⟩,⟨⟨Z685,(R (R Z5369 u90 90) u117 117),Z685,Z685⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5864 u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3033 57),Z7237,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4954⟩,⟨⟨(R u30 Z1078 30),Z5449,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2196,Z6126,Z2196,Z2196⟩,Z3420,(R (R Z5059 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5206 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5598,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R Z6424 u99 99),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,Z3735⟩,⟨⟨Z484,(R Z5317 u90 90),Z484,Z484⟩,⟨Z1758,(R Z5736 u48 48),Z1758,Z1758⟩,⟨Z2828,Z6690,Z2828,Z2828⟩,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R u65 Z840 65),(R Z5388 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1990 7),Z5976,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3197 126),(R Z7346 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z4975 u93 93) u117 117)⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),(R Z5512 u93 93),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2244,Z6184,Z2244,Z2244⟩,Z3477,(R (R Z5078 u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),Z5238,(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨(R (R Z1577 u15 15) u23 23),(R Z5621 u117 117),(R (R Z1577 u15 15) u23 23),(R (R Z1577 u15 15) u23 23)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6500,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3789⟩,⟨⟨(R u76 Z582 76),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1822,(R Z5787 u127 127),Z1822,Z1822⟩,⟨(R u57 Z2940 57),(R Z6886 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4914 u48 48) u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5406 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u57 Z2091 57),Z6008,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3322,(R Z7588 u28 28),Z3322,Z3322⟩,Z4992⟩,⟨⟨(R u87 Z1210 87),(R (R Z5528 u93 93) u117 117),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2280,Z6244,Z2280,Z2280⟩,Z3547,(R (R Z5110 u84 84) u93 93)⟩⟩,⟨⟨⟨Z292,(R Z5270 u48 48),Z292,Z292⟩,⟨(R u1 Z1663 1),(R Z5651 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2648 116),(R (R Z6542 u28 28) u99 99),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3835⟩,⟨⟨Z632,(R Z5352 u90 90),Z632,Z632⟩,⟨Z1885,(R Z5828 u117 117),Z1885,Z1885⟩,⟨(R u121 Z2961 121),(R Z7038 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4937 u90 90)⟩,⟨⟨Z976,(R Z5425 u93 93),Z976,Z976⟩,⟨Z2145,Z6058,Z2145,Z2145⟩,⟨Z3357,(R Z7765 u28 28),Z3357,Z3357⟩,(R Z5020 u127 127)⟩,⟨⟨Z1352,(R (R Z5555 u93 93) u117 117),Z1352,Z1352⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6316 u80 80),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3620,(R (R Z5150 u48 48) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5194 u90 90) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1427,(R (R Z5581 u93 93) u117 117),Z1427,Z1427⟩,⟨Z2413,Z6398,Z2413,Z2413⟩,Z3692⟩,⟨⟨(R u65 Z431 65),Z5305,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1736,(R Z5701 u127 127),Z1736,Z1736⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6630 u99 99),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4123 u84 84)⟩,⟨⟨(R Z703 u94 94),(R (R Z5375 u48 48) u90 90),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1959,(R (R Z5871 u117 117) u127 127),Z1959,Z1959⟩,⟨(R u121 Z3048 121),(R Z7241 u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4959 u48 48)⟩,⟨⟨(R u30 Z1093 30),(R Z5480 u127 127),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2209,Z6136,Z2209,Z2209⟩,Z3427,(R Z5064 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5222 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5604 u117 117),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u57 Z2512 57),Z6440,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3756⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R (R Z5323 u90 90) u117 117),(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨Z1762,(R Z5764 u117 117),Z1762,Z1762⟩,⟨Z2839,Z6713,Z2839,Z2839⟩,Z4603⟩,⟨⟨Z859,(R (R Z5393 u90 90) u117 117),Z859,Z859⟩,⟨(R u7 Z1996 7),Z5984,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3207 126),(R (R Z7413 u28 28) u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4979⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),(R Z5516 u93 93),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z6196 u28 28),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,Z3505,(R (R Z5082 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z5243 u117 117),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5629,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u116 Z2590 116),(R Z6508 u99 99),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3805⟩,⟨⟨(R u76 Z592 76),(R Z5340 u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u40 Z1829 40),(R Z5795 u127 127),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6890,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4921 u90 90)⟩,⟨⟨Z919,(R (R Z5411 u90 90) u127 127),Z919,Z919⟩,⟨(R u121 Z2112 121),Z6020,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3327,(R Z7593 u28 28),Z3327,Z3327⟩,(R Z4998 u117 117)⟩,⟨⟨(R u57 Z1239 57),(R (R Z5535 u48 48) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u76 Z2284 76),Z6260,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3563,(R Z5115 u84 84)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5276 u127 127),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u65 Z1692 65),(R Z5662 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2695 116),(R Z6558 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3858⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R (R Z5356 u48 48) u90 90),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1897,(R (R Z5834 u117 117) u127 127),Z1897,Z1897⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7124,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4941 u90 90)⟩,⟨⟨(R (R Z994 u28 28) u52 52),Z5431,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R Z2160 u58 58),Z6086,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3375,(R Z7829 u99 99),Z3375,Z3375⟩,(R Z5037 u48 48)⟩,⟨⟨(R Z1363 u28 28),(R Z5561 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2334,(R Z6334 u80 80),Z2334,Z2334⟩,Z3637,(R (R Z5158 u48 48) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5165 u48 48) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1373,(R (R Z5566 u48 48) u93 93),Z1373,Z1373⟩,⟨(R u126 Z2377 126),Z6352,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3647⟩,⟨⟨(R u1 Z392 1),Z5287,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1706 u99 99),(R Z5680 u48 48),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u116 Z2704 116),(R Z6576 u99 99),(R u116 Z2704 116),(R u116 Z2704 116)⟩,Z3863⟩,⟨⟨Z657,(R (R Z5362 u90 90) u127 127),Z657,Z657⟩,⟨(R (R Z1922 u69 69) u117 117),(R (R Z5846 u48 48) u127 127),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u57 Z3020 57),(R Z7194 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4946 u90 90)⟩,⟨⟨(R Z1046 u23 23),(R Z5439 u117 117),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2183,Z6108,Z2183,Z2183⟩,Z3386,(R Z5046 u127 127)⟩⟩,⟨⟨⟨Z35,(R Z5199 u90 90),Z35,Z35⟩,⟨(R u30 Z1450 30),Z5587,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z6410 u28 28),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3713⟩,⟨⟨(R Z462 u12 12),Z5310,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1749,Z5714,Z1749,Z1749⟩,⟨(R u126 Z2813 126),(R Z6644 u99 99),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4295 u90 90)⟩,⟨⟨(R (R (R Z784 u8 8) u12 12) u48 48),(R Z5380 u90 90),(R (R (R Z784 u8 8) u12 12) u48 48),(R (R (R Z784 u8 8) u12 12) u48 48)⟩,⟨(R Z1974 u104 104),Z5960,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7258 u99 99),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R Z4968 u93 93)⟩,⟨⟨Z1115,(R Z5498 u127 127),Z1115,Z1115⟩,⟨(R Z2236 u99 99),Z6158,(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3445,(R Z5070 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5228 u48 48) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5611,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u121 Z2541 121),Z6464,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3778⟩,⟨⟨Z535,(R (R Z5329 u90 90) u93 93),Z535,Z535⟩,⟨(R Z1788 u3 3),(R (R Z5773 u48 48) u127 127),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z6829 u28 28),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,(R (R Z4907 u84 84) u93 93)⟩,⟨⟨Z879,(R (R Z5398 u48 48) u90 90),Z879,Z879⟩,⟨(R u40 (R Z2053 u8 8) 40),Z5994,(R u40 (R Z2053 u8 8) 40),(R u40 (R Z2053 u8 8) 40)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7518,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,Z4985⟩,⟨⟨Z1182,(R Z5521 u93 93),Z1182,Z1182⟩,⟨(R u76 Z2272 76),Z6218,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3517,(R (R (R Z5087 u84 84) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5248,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1637,(R Z5635 u48 48),Z1637,Z1637⟩,⟨Z2632,Z6522,Z2632,Z2632⟩,Z3825⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z5345 u48 48) u90 90),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u116 Z1858 116),(R Z5807 u117 117),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u121 Z2953 121),Z6895,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4926⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R (R Z5416 u90 90) u127 127),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R u121 Z2123 121),Z6036,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3337,(R Z7672 u99 99),Z3337,Z3337⟩,(R Z5005 u48 48)⟩,⟨⟨(R u57 Z1251 57),(R (R Z5547 u93 93) u117 117),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2289,Z6284,Z2289,Z2289⟩,Z3574,(R Z5121 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5182 u84 84) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1384,(R (R Z5570 u48 48) u93 93),Z1384,Z1384⟩,⟨(R u126 Z2386 126),Z6370,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3661⟩,⟨⟨(R u1 Z405 1),(R Z5292 u48 48),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1723,(R (R Z5689 u48 48) u117 117),Z1723,Z1723⟩,⟨(R u116 (R Z2715 u84 84) 116),(R Z6602 u99 99),(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩,Z3875⟩,⟨⟨(R u30 Z666 30),(R (R Z5366 u48 48) u90 90),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u40 Z1928 40),(R Z5850 u48 48),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u57 Z3030 57),(R Z7217 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4950 u90 90)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5446,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2188,Z6118,Z2188,Z2188⟩,Z3413,(R (R Z5053 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5203 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1461,Z5592,Z1461,Z1461⟩,⟨(R (R Z2501 u104 104) u128 128),Z6418,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3727⟩,⟨⟨(R u76 Z477 76),(R Z5314 u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1755,Z5729,Z1755,Z1755⟩,⟨Z2825,Z6664,Z2825,Z2825⟩,(R (R Z4395 u48 48) u93 93)⟩,⟨⟨(R u1 Z823 1),(R Z5385 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z5970 u80 80),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u116 Z3117 116),(R Z7336 u99 99),(R u116 Z3117 116),(R u116 Z3117 116)⟩,(R (R Z4972 u48 48) u93 93)⟩,⟨⟨(R Z1127 u94 94),(R Z5509 u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2240 u99 99),(R Z6176 u80 80),(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3472,(R (R Z5075 u84 84) u90 90)⟩⟩,⟨⟨⟨Z87,(R Z5233 u93 93),Z87,Z87⟩,⟨Z1560,(R Z5616 u127 127),Z1560,Z1560⟩,⟨Z2560,Z6484,Z2560,Z2560⟩,Z3784⟩,⟨⟨(R u76 Z576 76),(R (R (R Z5333 u48 48) u90 90) u93 93),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1818,(R Z5782 u127 127),Z1818,Z1818⟩,⟨(R u116 Z2911 116),Z6880,(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R Z4911 u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5402 u48 48) u90 90) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2083,(R Z6002 u99 99),Z2083,Z2083⟩,⟨Z3319,(R Z7568 u28 28),Z3319,Z3319⟩,Z4989⟩,⟨⟨(R (R Z1205 u8 8) u23 23),(R (R Z5525 u48 48) u93 93),(R (R Z1205 u8 8) u23 23),(R (R Z1205 u8 8) u23 23)⟩,⟨(R u76 Z2277 76),Z6232,(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3524,(R (R Z5104 u84 84) u93 93)⟩⟩,⟨⟨⟨(R Z270 u8 8),Z5258,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5644,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R Z2638 u52 52),(R Z6534 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3829⟩,⟨⟨(R Z621 u15 15),(R Z5349 u90 90),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R (R Z1866 u99 99) u104 104),(R (R Z5819 u48 48) u117 117),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u121 Z2958 121),(R Z6961 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4931⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5421 u93 93),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2131,Z6050,Z2131,Z2131⟩,⟨Z3352,(R Z7717 u99 99),Z3352,Z3352⟩,Z5016⟩,⟨⟨(R u30 Z1305 30),(R (R Z5552 u48 48) u93 93),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2313,(R Z6302 u80 80),Z2313,Z2313⟩,Z3610,(R (R Z5137 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R (R Z5189 u84 84) u117 117) u127 127),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z1391,(R (R Z5577 u93 93) u117 117),Z1391,Z1391⟩,⟨(R u126 Z2393 126),Z6386,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3689⟩,⟨⟨(R u65 Z424 65),Z5301,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1732,Z5696,Z1732,Z1732⟩,⟨Z2735,Z6620,Z2735,Z2735⟩,Z3883⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5370 u90 90),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1955,Z5866,Z1955,Z1955⟩,⟨(R u57 Z3034 57),(R Z7238 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4955⟩,⟨⟨Z1079,(R Z5450 u117 117),Z1079,Z1079⟩,⟨Z2198,Z6128,Z2198,Z2198⟩,Z3422,(R Z5060 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5207 u90 90) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5599,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z6426,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,Z3738⟩,⟨⟨(R Z491 u90 90),(R Z5319 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1759,Z5741,Z1759,Z1759⟩,⟨Z2830,Z6698,Z2830,Z2830⟩,(R Z4411 u93 93)⟩,⟨⟨(R u65 Z843 65),(R (R Z5389 u90 90) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1992 7),Z5978,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3198 126),Z7349,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4976 u93 93)⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),(R Z5513 u93 93),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2245,Z6188,Z2245,Z2245⟩,Z3498,(R (R Z5079 u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),(R Z5240 u48 48),(R (R Z164 u3 3) u8 8),(R (R Z164 u3 3) u8 8)⟩,⟨(R (R Z1578 u15 15) u23 23),Z5622,(R (R Z1578 u15 15) u23 23),(R (R Z1578 u15 15) u23 23)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6502,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3792⟩,⟨⟨(R u76 Z586 76),(R (R Z5337 u90 90) u93 93),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u40 Z1823 40),Z5791,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u57 Z2941 57),Z6887,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4915 u84 84)⟩,⟨⟨(R Z915 u90 90),(R (R Z5407 u90 90) u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u57 Z2093 57),Z6014,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3323,(R Z7589 u28 28),Z3323,Z3323⟩,Z4994⟩,⟨⟨(R u87 Z1212 87),(R Z5529 u93 93),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R u76 Z2281 76),Z6248,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3548,(R (R (R Z5111 u84 84) u93 93) u117 117)⟩⟩,⟨⟨⟨Z293,Z5271,Z293,Z293⟩,⟨(R u1 Z1666 1),(R Z5652 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2665 u99 99),(R Z6548 u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3837⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R Z5353 u90 90),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨Z1888,Z5829,Z1888,Z1888⟩,⟨(R u121 Z2962 121),Z7042,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4938 u90 90) u93 93)⟩,⟨⟨Z982,(R Z5426 u93 93),Z982,Z982⟩,⟨Z2151,(R Z6062 u28 28),Z2151,Z2151⟩,⟨Z3359,(R Z7802 u99 99),Z3359,Z3359⟩,(R Z5022 u48 48)⟩,⟨⟨Z1355,(R Z5557 u93 93),Z1355,Z1355⟩,⟨Z2323,(R Z6318 u80 80),Z2323,Z2323⟩,Z3632,(R Z5151 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5195 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u76 Z1430 76),(R (R Z5582 u93 93) u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2415,Z6400,Z2415,Z2415⟩,Z3696⟩,⟨⟨Z440,(R Z5306 u127 127),Z440,Z440⟩,⟨Z1738,(R Z5702 u117 117),Z1738,Z1738⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6632 u99 99),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4259 u90 90) u93 93)⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5376 u90 90),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1960,(R Z5872 u127 127),Z1960,Z1960⟩,⟨(R u121 Z3058 121),Z7244,(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4961⟩,⟨⟨Z1103,(R Z5487 u127 127),Z1103,Z1103⟩,⟨Z2210,Z6138,Z2210,Z2210⟩,Z3428,(R Z5065 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5223 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5605,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u57 Z2518 57),Z6448,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3757⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),(R Z5324 u90 90),(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨Z1763,(R Z5768 u48 48),Z1763,Z1763⟩,⟨Z2842,(R Z6796 u28 28),Z2842,Z2842⟩,(R Z4667 u48 48)⟩,⟨⟨Z864,(R Z5394 u90 90),Z864,Z864⟩,⟨(R u7 Z1997 7),Z5986,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R Z7449 u28 28) u80 80),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,Z4980⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),(R (R Z5517 u93 93) u117 117),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R (R Z2267 u12 12) u48 48),Z6200,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,Z3506,(R (R Z5083 u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z5244,(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1606,(R Z5631 u127 127),Z1606,Z1606⟩,⟨(R u116 Z2602 116),Z6510,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3806⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z5341 u90 90),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u40 Z1831 40),(R Z5796 u48 48),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u121 Z2949 121),(R Z6891 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4922⟩,⟨⟨Z926,(R (R Z5412 u90 90) u117 117),Z926,Z926⟩,⟨(R u121 Z2115 121),Z6026,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3328,(R Z7594 u28 28),Z3328,Z3328⟩,Z5000⟩,⟨⟨(R u57 Z1242 57),(R (R Z5538 u93 93) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2285,Z6264,Z2285,Z2285⟩,Z3564,(R Z5116 u84 84)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5279,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u65 Z1694 65),(R Z5665 u48 48),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2697 116),(R Z6560 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3859⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R Z5357 u90 90),(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨(R (R Z1918 u103 103) u117 117),(R Z5836 u127 127),(R (R Z1918 u103 103) u117 117),(R (R Z1918 u103 103) u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7157 u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4942 u90 90)⟩,⟨⟨Z1023,Z5432,Z1023,Z1023⟩,⟨(R (R Z2161 u46 46) u58 58),Z6092,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3380,(R Z7831 u99 99),Z3380,Z3380⟩,(R (R Z5038 u48 48) u117 117)⟩,⟨⟨(R Z1364 u28 28),(R (R Z5562 u93 93) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2336,(R Z6336 u80 80),Z2336,Z2336⟩,Z3641,(R Z5159 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5172 u48 48) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1375,(R (R Z5567 u48 48) u93 93),Z1375,Z1375⟩,⟨(R u126 Z2380 126),Z6354,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3649⟩,⟨⟨(R u1 Z398 1),(R Z5288 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1712,(R Z5683 u117 117),Z1712,Z1712⟩,⟨(R u116 Z2706 116),Z6580,(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3864⟩,⟨⟨(R u30 Z658 30),(R Z5363 u90 90),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R Z5847 u48 48) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z3021 57),(R (R Z7195 u80 80) u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4947 u90 90)⟩,⟨⟨(R Z1047 u23 23),Z5440,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2185,(R Z6110 u80 80),Z2185,Z2185⟩,Z3388,(R Z5047 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5200 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u30 Z1452 30),Z5588,(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R Z6412 u28 28),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,Z3716⟩,⟨⟨(R u76 Z467 76),(R Z5311 u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1750,Z5715,Z1750,Z1750⟩,⟨(R u126 Z2815 126),(R Z6650 u99 99),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4307 u90 90)⟩,⟨⟨Z811,(R (R Z5381 u90 90) u127 127),Z811,Z811⟩,⟨Z1975,Z5962,Z1975,Z1975⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7261,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4969 u93 93)⟩,⟨⟨Z1121,(R Z5502 u127 127),Z1121,Z1121⟩,⟨(R Z2237 u99 99),Z6168,(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3469,(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5229 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1553,Z5612,Z1553,Z1553⟩,⟨(R u121 Z2542 121),(R Z6468 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3780⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R Z5330 u90 90) u93 93),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R Z1789 u3 3),Z5777,(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨Z2878,Z6835,Z2878,Z2878⟩,(R Z4908 u84 84)⟩,⟨⟨Z882,(R (R (R Z5399 u48 48) u90 90) u117 117),Z882,Z882⟩,⟨(R (R u40 (R Z2054 u8 8) 40) u48 48),Z5996,(R (R u40 (R Z2054 u8 8) 40) u48 48),(R (R u40 (R Z2054 u8 8) 40) u48 48)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7527 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,Z4986⟩,⟨⟨Z1195,(R Z5522 u93 93),Z1195,Z1195⟩,⟨Z2274,Z6220,Z2274,Z2274⟩,Z3519,(R Z5090 u84 84)⟩⟩,⟨⟨⟨Z247,(R Z5251 u48 48),Z247,Z247⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5636 u48 48),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R Z2634 u52 52),Z6524,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3826⟩,⟨⟨Z599,(R Z5346 u90 90),Z599,Z599⟩,⟨Z1859,(R Z5810 u127 127),Z1859,Z1859⟩,⟨(R u121 Z2954 121),Z6897,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4927⟩,⟨⟨(R u87 Z954 87),(R Z5418 u93 93),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u121 Z2125 121),Z6040,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3339,Z7684,Z3339,Z3339⟩,Z5007⟩,⟨⟨(R u121 Z1276 121),(R Z5548 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2295,Z6292,Z2295,Z2295⟩,Z3579,(R (R Z5123 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5184 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1387,(R (R (R Z5571 u48 48) u93 93) u127 127),Z1387,Z1387⟩,⟨(R u126 Z2388 126),(R Z6374 u99 99),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3663⟩,⟨⟨(R u65 Z415 65),(R Z5296 u48 48),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1724,(R Z5690 u48 48),Z1724,Z1724⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6604 u99 99),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3880⟩,⟨⟨(R u30 Z669 30),(R Z5367 u90 90),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1931,(R (R Z5851 u48 48) u127 127),Z1931,Z1931⟩,⟨(R u57 Z3031 57),Z7227,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4951 u90 90) u127 127)⟩,⟨⟨Z1076,(R Z5447 u48 48),Z1076,Z1076⟩,⟨Z2189,Z6120,Z2189,Z2189⟩,Z3415,(R Z5055 u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5204 u90 90) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1464,Z5595,Z1464,Z1464⟩,⟨(R (R Z2503 u80 80) u128 128),Z6420,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3729⟩,⟨⟨(R u76 Z479 76),(R Z5315 u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1756,(R Z5731 u127 127),Z1756,Z1756⟩,⟨Z2826,Z6670,Z2826,Z2826⟩,(R Z4399 u93 93)⟩,⟨⟨(R u1 Z828 1),(R (R Z5386 u90 90) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z5972 u80 80),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R Z3120 u128 128),Z7340,(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4973 u93 93)⟩,⟨⟨(R Z1128 u94 94),(R Z5510 u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2241 u99 99),Z6178,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3473,(R (R Z5076 u84 84) u90 90)⟩⟩,⟨⟨⟨Z141,(R (R Z5234 u93 93) u127 127),Z141,Z141⟩,⟨Z1566,(R Z5618 u48 48),Z1566,Z1566⟩,⟨Z2570,Z6492,Z2570,Z2570⟩,Z3786⟩,⟨⟨(R u76 Z580 76),(R (R Z5334 u90 90) u93 93),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u40 Z1819 40),(R Z5783 u117 117),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R (R Z2928 u104 104) u128 128),Z6884,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,(R Z4912 u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5404 u90 90) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u57 Z2086 57),(R Z6004 u99 99),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3320,(R Z7578 u28 28),Z3320,Z3320⟩,(R Z4990 u127 127)⟩,⟨⟨(R (R Z1206 u8 8) u23 23),(R Z5526 u93 93),(R (R Z1206 u8 8) u23 23),(R (R Z1206 u8 8) u23 23)⟩,⟨(R u76 Z2278 76),(R Z6236 u80 80),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3545,(R (R Z5107 u84 84) u93 93)⟩⟩,⟨⟨⟨Z290,(R Z5261 u48 48),Z290,Z290⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5647 u117 117),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u116 Z2643 116),(R Z6536 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3830⟩,⟨⟨(R Z623 u15 15),(R Z5350 u90 90),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1871,(R Z5820 u48 48),Z1871,Z1871⟩,⟨(R u121 Z2959 121),(R Z6997 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4935⟩,⟨⟨Z971,(R Z5423 u93 93),Z971,Z971⟩,⟨Z2136,Z6052,Z2136,Z2136⟩,⟨Z3353,(R Z7737 u28 28),Z3353,Z3353⟩,(R Z5017 u117 117)⟩,⟨⟨(R (R Z1312 u28 28) u58 58),(R Z5553 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6304 u80 80),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3611,(R Z5139 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5191 u84 84) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1393,(R Z5578 u93 93),Z1393,Z1393⟩,⟨(R u126 Z2394 126),Z6390,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3690⟩,⟨⟨(R u65 Z427 65),(R Z5302 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1734,(R Z5698 u117 117),Z1734,Z1734⟩,⟨(R (R Z2740 u54 54) u61 61),Z6626,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3884⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z5372 u90 90) u127 127),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1956,(R Z5868 u127 127),Z1956,Z1956⟩,⟨(R u121 Z3046 121),Z7239,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4956⟩,⟨⟨Z1082,(R Z5453 u127 127),Z1082,Z1082⟩,⟨Z2204,(R Z6130 u28 28),Z2204,Z2204⟩,Z3424,(R Z5062 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5208 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5601 u48 48),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2507,Z6428,Z2507,Z2507⟩,Z3750⟩,⟨⟨Z493,(R (R Z5320 u48 48) u90 90),Z493,Z493⟩,⟨Z1760,(R Z5742 u127 127),Z1760,Z1760⟩,⟨Z2833,Z6700,Z2833,Z2833⟩,(R Z4415 u93 93)⟩,⟨⟨(R u65 Z845 65),(R (R Z5390 u48 48) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1993 7),Z5980,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3204 126),(R Z7358 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4977 u93 93)⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),(R (R Z5514 u48 48) u93 93),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2250,Z6192,Z2250,Z2250⟩,Z3501,(R (R Z5080 u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u12 12),Z5241,(R (R Z165 u3 3) u12 12),(R (R Z165 u3 3) u12 12)⟩,⟨(R (R Z1579 u15 15) u23 23),(R Z5625 u48 48),(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6504,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3801⟩,⟨⟨(R u76 Z587 76),(R (R Z5338 u90 90) u93 93),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u40 Z1825 40),(R Z5792 u117 117),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u57 Z2945 57),Z6888,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4917 u84 84) u117 117)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5408 u90 90) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u57 Z2095 57),Z6016,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3324,(R (R Z7590 u28 28) u99 99),Z3324,Z3324⟩,(R Z4995 u48 48)⟩,⟨⟨(R u87 Z1217 87),(R Z5530 u93 93),(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨Z2282,Z6252,Z2282,Z2282⟩,Z3550,(R (R Z5112 u84 84) u93 93)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5272,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u1 Z1672 1),(R Z5656 u48 48),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2693 116),(R Z6554 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3840⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5354 u90 90),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1893,(R Z5831 u127 127),Z1893,Z1893⟩,⟨(R u121 Z2963 121),Z7044,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4939 u90 90)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R (R Z5427 u93 93) u117 117),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6074 u99 99),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3372,Z7804,Z3372,Z3372⟩,(R Z5029 u48 48)⟩,⟨⟨Z1358,(R (R Z5559 u48 48) u93 93),Z1358,Z1358⟩,⟨Z2325,(R (R Z6322 u80 80) u99 99),Z2325,Z2325⟩,Z3633,(R Z5155 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5196 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u76 Z1439 76),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2423 u15 15) u48 48),Z6404,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,Z3707⟩,⟨⟨Z459,(R Z5307 u117 117),Z459,Z459⟩,⟨Z1740,(R (R Z5704 u117 117) u127 127),Z1740,Z1740⟩,⟨(R Z2745 u61 61),(R Z6638 u99 99),(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R Z4263 u90 90)⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),(R Z5377 u90 90),(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,⟨Z1968,Z5954,Z1968,Z1968⟩,⟨(R u121 Z3059 121),(R Z7248 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4962 u117 117)⟩,⟨⟨Z1105,(R Z5488 u48 48),Z1105,Z1105⟩,⟨Z2213,(R Z6142 u99 99),Z2213,Z2213⟩,Z3430,(R (R Z5066 u48 48) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5224 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5607 u127 127),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u57 Z2522 57),Z6450,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3763⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R (R Z5326 u90 90) u127 127),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨Z1764,(R (R Z5770 u48 48) u117 117),Z1764,Z1764⟩,⟨(R Z2848 u23 23),Z6802,(R Z2848 u23 23),(R Z2848 u23 23)⟩,(R Z4707 u127 127)⟩,⟨⟨Z873,(R Z5395 u90 90),Z873,Z873⟩,⟨(R u40 Z2036 40),Z5988,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z3231,(R Z7491 u28 28),Z3231,Z3231⟩,Z4981⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),(R Z5518 u93 93),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2269,Z6202,Z2269,Z2269⟩,Z3508,(R (R (R Z5084 u84 84) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5245,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u30 Z1609 30),(R Z5632 u48 48),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2611,Z6512,Z2611,Z2611⟩,Z3818⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5342 u90 90),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1833,(R Z5799 u48 48),Z1833,Z1833⟩,⟨(R u121 Z2950 121),Z6892,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4923 u93 93)⟩,⟨⟨(R (R Z938 u3 3) u23 23),(R (R Z5413 u90 90) u117 117),(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,⟨(R u121 Z2117 121),Z6028,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3331,(R Z7596 u28 28),Z3331,Z3331⟩,(R Z5001 u127 127)⟩,⟨⟨(R u57 Z1244 57),(R (R Z5541 u93 93) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u76 Z2286 76),(R Z6268 u99 99),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3568,(R Z5117 u84 84)⟩⟩,⟨⟨⟨(R (R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15) u23 23),Z5283,(R (R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15) u23 23),(R (R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15) u23 23)⟩,⟨(R u65 Z1695 65),(R Z5668 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2698 116),(R Z6568 u28 28),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3860⟩,⟨⟨Z652,(R (R Z5359 u90 90) u117 117),Z652,Z652⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5841 u48 48),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7169,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4943 u90 90)⟩,⟨⟨Z1032,Z5435,Z1032,Z1032⟩,⟨(R (R Z2162 u46 46) u58 58),Z6098,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3382,(R Z5039 u48 48)⟩,⟨⟨(R Z1365 u28 28),(R Z5563 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2342,(R Z6340 u80 80),Z2342,Z2342⟩,Z3642,(R (R Z5161 u84 84) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24416 ok24416)
