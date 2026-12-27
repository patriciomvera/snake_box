import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s40244 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391845) (lf 155653) (lf 155653)) (node (lf 10805829785) (lf 7379562415175108132908) (lf 10805829785) (lf 10805829785)) (node (lf 56629748359235) (lf 1130484879457419272) (lf 56629748359235) (lf 56629748359235)) (node (lf 134155788370116) (lf 76974940848136) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 900799099506311300) (lf 83572212711448) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 162730942431240) (lf 864791192469504054) (lf 162730942431240) (lf 162730942431240)) (node (lf 1695943) (lf 1130493676355878932) (lf 1695943) (lf 1695943)) (node (lf 2007267) (lf 108861046964236) (lf 2007267) (lf 2007267))) (node (node (lf 10403094675) (lf 1008922873824018516) (lf 10403094675) (lf 10403094675)) (node (lf 12953460881) (lf 9150539929242110165056) (lf 12953460881) (lf 12953460881)) (node (lf 14967054535) (lf 138001058627616) (lf 14967054535) (lf 14967054535)) (node (lf 3227907) (lf 130852622024736) (lf 3227907) (lf 3227907))) (node (node (lf 101715094446217) (lf 8043600154838469885976) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015575691422) (lf 8412724216084984234060) (lf 105015575691422) (lf 105015575691422)) (node (lf 1126021967331868826) (lf 1130507971886301232) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3375413) (lf 122059079008326) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1204363) (lf 3482023) (lf 1204363) (lf 1204363)) (node (lf 2886000675) (lf 900814490588217388) (lf 2886000675) (lf 2886000675)) (node (lf 48933166948361) (lf 138001058430984) (lf 48933166948361) (lf 48933166948361)) (node (lf 1108016365720846534) (lf 828750301493461000) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 9887797121270329483274) (lf 864791193073483830) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 24741897609229) (lf 918834387998048310) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101173905) (lf 1103466581167652886) (lf 15101173905) (lf 15101173905)) (node (lf 2007253) (lf 828753600833699860) (lf 2007253) (lf 2007253))) (node (node (lf 14295441557) (lf 1117012562409111563) (lf 14295441557) (lf 14295441557)) (node (lf 101717107957927) (lf 1035933475868033088) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287332425) (lf 1130500274499485732) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178765) (lf 104464745218086) (lf 3178765) (lf 3178765))) (node (node (lf 10404368998033136959498) (lf 7822320290746845429784) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1153027620231119024) (lf 981901274113589332) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 105785658228184424664121374) (lf 134703731900490) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3309887))) (node (node (node (lf 4630814725) (lf 3416479) (lf 4630814725) (lf 4630814725)) (node (lf 6778363941) (lf 9150539918246993887276) (lf 6778363941) (lf 6778363941)) (node (lf 58829979639883) (lf 1130484879725854732) (lf 58829979639883) (lf 58829979639883)) (node (lf 13355938164705535279146) (lf 7305676339897124077576) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1695883) (lf 954868683179196480) (lf 1695883) (lf 1695883)) (node (lf 1433647) (lf 9150593966940080570422) (lf 1433647) (lf 1433647)) (node (lf 14295916739) (lf 1103500666028621846) (lf 14295916739) (lf 14295916739)) (node (lf 25233924214) (lf 7010456384819777716246) (lf 25233924214) (lf 25233924214))) (node (node (lf 10671562903) (lf 125352782102539) (lf 10671562903) (lf 10671562903)) (node (lf 106115288719513) (lf 9150539933640156676168) (lf 106115288719513) (lf 106115288719513)) (node (lf 16711950553) (lf 1130496976098770982) (lf 16711950553) (lf 16711950553)) (node (lf 3211543) (lf 107763951239216) (lf 3211543) (lf 3211543))) (node (node (lf 2214846487) (lf 8486457120597125791768) (lf 2214846487) (lf 2214846487)) (node (lf 15235342531) (lf 8412724223781565628506) (lf 15235342531) (lf 15235342531)) (node (lf 12986944728738600517664) (lf 1130534361105285182) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3162443))) (node (node (node (lf 1122439) (lf 819738704125280280) (lf 1122439) (lf 1122439)) (node (lf 30239724199971) (lf 1026915281496997932) (lf 30239724199971) (lf 30239724199971)) (node (lf 12249124504285601153092) (lf 1130507969470382092) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13503584176538449985582) (lf 7969885227341442498568) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10805715085) (lf 1026930675532202056) (lf 10805715085) (lf 10805715085)) (node (lf 12819226795) (lf 8486403099391829803072) (lf 12819226795) (lf 12819226795)) (node (lf 12544200349672429731860) (lf 1130507970409906202) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 69826975227967) (lf 8191210137324945391642) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 48930482233353) (lf 136348771008632) (lf 48930482233353) (lf 48930482233353)) (node (lf 4362592303) (lf 9150620998433449492552) (lf 4362592303) (lf 4362592303)) (node (lf 1794139) (lf 1103478677137915946) (lf 1794139) (lf 1794139)) (node (lf 3293473) (lf 999917876880851032) (lf 3293473) (lf 3293473))) (node (node (lf 12819095703) (lf 9150611964845915668504) (lf 12819095703) (lf 12819095703)) (node (lf 117111747322053) (lf 9150621011627589025888) (lf 117111747322053) (lf 117111747322053)) (node (lf 6913024035) (lf 16845979722) (lf 6913024035) (lf 6913024035)) (lf 3359067)))) (node (node (node (node (lf 286739) (lf 3539301) (lf 286739) (lf 286739)) (node (lf 123705863954585) (lf 8265006130714777223212) (lf 123705863954585) (lf 123705863954585)) (node (lf 12027736546106405347334) (lf 1130488177992351752) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1892455) (lf 6124985639985762959368) (lf 1892455) (lf 1892455))) (node (node (lf 106507) (lf 83571944439832) (lf 106507) (lf 106507)) (node (lf 3154468899) (lf 8265042165009354391606) (lf 3154468899) (lf 3154468899)) (node (lf 14966972619) (lf 1130496974890811412) (lf 14966972619) (lf 14966972619)) (node (lf 2023651) (lf 828744804740546580) (lf 2023651) (lf 2023651))) (node (node (lf 14161240211) (lf 1117009263874179083) (lf 14161240211) (lf 14161240211)) (node (lf 100067571941522) (lf 8486484164185122619456) (lf 100067571941522) (lf 100067571941522)) (node (lf 14564253847) (lf 1130512368859136032) (lf 14564253847) (lf 14564253847)) (node (lf 3318163) (lf 7231916400593078714404) (lf 3318163) (lf 3318163))) (node (node (lf 119307817394313) (lf 9150404799263056248856) (lf 119307817394313) (lf 119307817394313)) (node (lf 175926223028256) (lf 1026932872340865100) (lf 175926223028256) (lf 175926223028256)) (node (lf 6241869909) (lf 1130512369932877872) (lf 6241869909) (lf 6241869909)) (node (lf 3506485) (lf 122060286967896) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (node (lf 12013838499) (lf 8043699245025388494892) (lf 12013838499) (lf 12013838499)) (node (lf 110514274869385) (lf 1130511267736879112) (lf 110514274869385) (lf 110514274869385)) (node (lf 1108016365720617126) (lf 87970057289736) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 112711552835717) (lf 954863185621057590) (lf 112711552835717) (lf 112711552835717)) (node (lf 59926672416805) (lf 8486457137089800208438) (lf 59926672416805) (lf 59926672416805)) (node (lf 1646737) (lf 1130493676490096662) (lf 1646737) (lf 1646737)) (node (lf 8121147447) (lf 96766955749396) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 119856096591962) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 7822338331533634011208) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972287513) (lf 1130507971080994852) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293453) (lf 118758396592166) (lf 3293453) (lf 3293453))) (node (node (lf 981871590588432522) (lf 8486403077401597247512) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1597507) (lf 8486511196778003169364) (lf 1597507) (lf 1597507)) (node (lf 123710025195679) (lf 134705074077790) (lf 123710025195679) (lf 123710025195679)) (lf 3440961))) (node (node (node (lf 13221568645) (lf 3539325) (lf 13221568645) (lf 13221568645)) (node (lf 125905692565667) (lf 8486484153190006341676) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291233317385788735498) (lf 1103469879031496716) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742797) (lf 7453277314084833198088) (lf 7315742797) (lf 7315742797))) (node (node (lf 1433759) (lf 105560230330379) (lf 1433759) (lf 1433759)) (node (lf 7449485359) (lf 1026920779055136822) (lf 7449485359) (lf 7449485359)) (node (lf 1728659) (lf 16845553686) (lf 1728659) (lf 1728659)) (node (lf 141303956054201) (lf 87970996813846) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12282224791) (lf 1117019159478976523) (lf 12282224791) (lf 12282224791)) (node (lf 105565532897432) (lf 981894677043822664) (lf 105565532897432) (lf 105565532897432)) (node (lf 16711884953) (lf 138001058676774) (lf 16711884953) (lf 16711884953)) (node (lf 3326231) (lf 972881985465417790) (lf 3326231) (lf 3326231))) (node (node (lf 4228112411) (lf 8265123213309972791320) (lf 4228112411) (lf 4228112411)) (node (lf 46734412161093) (lf 1026940568922259546) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025179297) (lf 16443277380) (lf 123710025179297) (lf 123710025179297)) (lf 3375437))) (node (node (node (lf 1122313) (lf 918817895927611416) (lf 1122313) (lf 1122313)) (node (lf 819750800901554310) (lf 1116987273641803820) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13758980237) (lf 1130514566540247052) (lf 13758980237) (lf 13758980237)) (node (lf 131407076245678) (lf 118756383326216) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 11879456905) (lf 1117002667811340360) (lf 11879456905) (lf 11879456905)) (node (lf 16040583343) (lf 7822338327135587500096) (lf 16040583343) (lf 16040583343)) (node (lf 119311307530437) (lf 1103500666297057306) (lf 119311307530437) (lf 119311307530437)) (node (lf 1720444884563640382) (lf 828753601639006240) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 88520954929301) (lf 7822194189957278826520) (lf 88520954929301) (lf 88520954929301)) (node (lf 4228309039) (lf 1117002667207360584) (lf 4228309039) (lf 4228309039)) (node (lf 51133398212635) (lf 1130507971483648042) (lf 51133398212635) (lf 51133398212635)) (node (lf 3408169) (lf 1071978769453793374) (lf 3408169) (lf 3408169))) (node (node (lf 1318945) (lf 1116976278525526040) (lf 1318945) (lf 1318945)) (node (lf 125907571875973) (lf 9150621013826612281444) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504007363) (lf 1130534362850115672) (lf 15504007363) (lf 15504007363)) (lf 3490139)))) (node (node (node (node (lf 1138821) (lf 3391851) (lf 1138821) (lf 1138821)) (node (lf 12953329809) (lf 9150449846254446313516) (lf 12953329809) (lf 12953329809)) (node (lf 15503794375) (lf 1130493675550572552) (lf 15503794375) (lf 15503794375)) (node (lf 13208400242012121219110) (lf 7969660047360073564168) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1155211) (lf 954857688062918700) (lf 1155211) (lf 1155211)) (node (lf 783720904639398026) (lf 9150485880549023481910) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040845519) (lf 1103486372243030036) (lf 16040845519) (lf 16040845519)) (node (lf 2056403) (lf 828750302298767380) (lf 2056403) (lf 2056403))) (node (node (lf 1677893637) (lf 1008926172358901850) (lf 1677893637) (lf 1677893637)) (node (lf 20669825044) (lf 8412724209487914467392) (lf 20669825044) (lf 20669825044)) (node (lf 14966907031) (lf 1130525562998865952) (lf 14966907031) (lf 14966907031)) (node (lf 3449251) (lf 107763145932836) (lf 3449251) (lf 3449251))) (node (node (lf 7969714099905612644488) (lf 8043645190834743672856) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 141300197744825) (lf 9150621000632472748108) (lf 141300197744825) (lf 141300197744825)) (node (lf 6241820749) (lf 1130525564072607792) (lf 6241820749) (lf 6241820749)) (lf 3424567))) (node (node (node (lf 872488965) (lf 3449251) (lf 872488965) (lf 872488965)) (node (lf 15235080355) (lf 918828889097732140) (lf 15235080355) (lf 15235080355)) (node (lf 14564270277) (lf 1130514566271811592) (lf 14564270277) (lf 14564270277)) (node (lf 59930565173323) (lf 90169080578056) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 81605370723245044590002182) (lf 100064618692662) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292645) (lf 8412697182392592056374) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107603027) (lf 1130500273559961622) (lf 6107603027) (lf 6107603027)) (node (lf 16712130791) (lf 12349243412) (lf 16712130791) (lf 16712130791))) (node (node (lf 10256632915856673923090) (lf 1117015861950873696) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 105015642742935) (lf 918844282260521032) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769369) (lf 1103492970386636836) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260687) (lf 972878685991010346) (lf 3260687) (lf 3260687))) (node (node (lf 10805747853) (lf 7822338305145354944536) (lf 10805747853) (lf 10805747853)) (node (lf 5033746499) (lf 1026937270387376212) (lf 5033746499) (lf 5033746499)) (node (lf 14967070879) (lf 1130511271360757822) (lf 14967070879) (lf 14967070879)) (lf 3178821))) (node (node (node (lf 11074183301) (lf 3441023) (lf 11074183301) (lf 11074183301)) (node (lf 1026915284114751620) (lf 8412724198492798189612) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8043708269824413548682) (lf 1130494775330652172) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315497005) (lf 972878683709308936) (lf 7315497005) (lf 7315497005))) (node (node (lf 1187857) (lf 1116998270033264704) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 1116992771199942710) (lf 4228243495) (lf 4228243495)) (node (lf 48933972369429) (lf 1130493676758532122) (lf 48933972369429) (lf 48933972369429)) (node (lf 1121531563521802424) (lf 8191210135125922136086) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 13745439023113) (lf 126453166358630) (lf 13745439023113) (lf 13745439023113)) (node (lf 1116998273120780440) (lf 8486511190180933402696) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 136903762026697) (lf 1130512369261789222) (lf 136903762026697) (lf 136903762026697)) (node (lf 3195163) (lf 999906881764573252) (lf 3195163) (lf 3195163))) (node (node (lf 6375858207) (lf 9150566928849641881624) (lf 6375858207) (lf 6375858207)) (node (lf 97926090784102505085681668) (lf 9150621008329054142554) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17248821465) (lf 1130525565549002822) (lf 17248821465) (lf 17248821465)) (lf 3342675))) (node (node (node (lf 4899086345) (lf 981868287690473483) (lf 4899086345) (lf 4899086345)) (node (lf 8486322024707295297670) (lf 7527136373262611120182) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 16845471756) (lf 1695823) (lf 1695823)) (node (lf 2105521) (lf 7010501415318493364236) (lf 2105521) (lf 2105521))) (node (node (lf 1450129) (lf 954875280248963148) (lf 1450129) (lf 1450129)) (node (lf 3288702993) (lf 8486421113790339317824) (lf 3288702993) (lf 3288702993)) (node (lf 1098997070630109380) (lf 1103472079396962336) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 17249018081) (lf 972878685319921696) (lf 17249018081) (lf 17249018081))) (node (node (lf 101715631349911) (lf 8486276976612030644248) (lf 101715631349911) (lf 101715631349911)) (node (lf 69823216672815) (lf 954875278302806092) (lf 69823216672815) (lf 69823216672815)) (node (lf 12765570287955625001034) (lf 1103500667370799146) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3244331) (lf 118760007204926) (lf 3244331) (lf 3244331))) (node (node (lf 53330676293657) (lf 7379517379178834346028) (lf 53330676293657) (lf 53330676293657)) (node (lf 125908377182341) (lf 1117018060370149476) (lf 125908377182341) (lf 125908377182341)) (node (lf 59930162520133) (lf 16443621486) (lf 59930162520133) (lf 59930162520133)) (lf 3277151)))) (node (node (node (node (lf 1138823) (lf 3244399) (lf 1138823) (lf 1138823)) (node (lf 8265006124671624741008) (lf 8043681230626878980140) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1646665) (lf 1130496974085505032) (lf 1646665) (lf 1646665)) (node (lf 127008828350631) (lf 7305586267904576503816) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1155085) (lf 94567328989228) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 8265060179407863906358) (lf 1417261) (lf 1417261)) (node (lf 1695945) (lf 1130525562193559572) (lf 1695945) (lf 1695945)) (node (lf 1728691) (lf 6125057704176870785044) (lf 1728691) (lf 1728691))) (node (node (lf 10268876947) (lf 1035947767908483083) (lf 10268876947) (lf 10268876947)) (node (lf 65425170161687) (lf 1026926275271098432) (lf 65425170161687) (lf 65425170161687)) (node (lf 1108004269683425430) (lf 1130494776941264932) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3178761) (lf 96768163708966) (lf 3178761) (lf 3178761))) (node (node (lf 7969822190145161560200) (lf 864774698452910104) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 141300197695665) (lf 1117004866230616140) (lf 141300197695665) (lf 141300197695665)) (node (lf 69825498701903) (lf 134702926594110) (lf 69825498701903) (lf 69825498701903)) (lf 3440955))) (node (node (node (lf 1409392645) (lf 3187075) (lf 1409392645) (lf 1409392645)) (node (lf 1351717) (lf 8265096202707324796972) (lf 1351717) (lf 1351717)) (node (lf 972888033719779464) (lf 16442785800) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 61030076604459) (lf 7305658325498614562824) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433745) (lf 100064618856502) (lf 1433745) (lf 1433745)) (node (lf 96768634470564) (lf 981884782781349942) (lf 96768634470564) (lf 96768634470564)) (node (lf 6107586579) (lf 1103489670912180246) (lf 6107586579) (lf 6107586579)) (node (lf 16577781943) (lf 111060607123476) (lf 16577781943) (lf 16577781943))) (node (node (lf 87421443301523) (lf 1035953267681312868) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653869361651925142) (lf 8265096218100487585864) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564368585) (lf 16443015204) (lf 14564368585) (lf 14564368585)) (node (lf 3195157) (lf 972878686393663536) (lf 3195157) (lf 3195157))) (node (node (lf 10335977612) (lf 9150503878454858579992) (lf 10335977612) (lf 10335977612)) (node (lf 14161584323) (lf 1035944470984310868) (lf 14161584323) (lf 14161584323)) (node (lf 53332690051105) (lf 1130522266477199422) (lf 53332690051105) (lf 53332690051105)) (lf 3260743))) (node (node (node (lf 73735) (lf 112159246352395) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 1008900882987483180) (lf 1368103) (lf 1368103)) (node (lf 981897982089117834) (lf 1130500272888872972) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 69826438324303) (lf 7453367386077380771848) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 2214731785) (lf 981894678989979720) (lf 2214731785) (lf 2214731785)) (node (lf 11879702695) (lf 7822320312737077985344) (lf 11879702695) (lf 11879702695)) (node (lf 51133264076869) (lf 1103478676064174106) (lf 51133264076869) (lf 51133264076869)) (node (lf 25502253148) (lf 122055857782806) (lf 25502253148) (lf 25502253148))) (node (node (lf 48929945346057) (lf 9060728938) (lf 48929945346057) (lf 48929945346057)) (node (lf 21072691226) (lf 1026930673317609544) (lf 21072691226) (lf 21072691226)) (node (lf 123709622395033) (lf 1130525563401519142) (lf 123709622395033) (lf 123709622395033)) (node (lf 3178785) (lf 13289062470) (lf 3178785) (lf 3178785))) (node (node (lf 14966595743) (lf 1008889886529028120) (lf 14966595743) (lf 14966595743)) (node (lf 125907571876035) (lf 1117012562812010586) (lf 125907571876035) (lf 125907571876035)) (node (lf 6913040483) (lf 1103500669518282826) (lf 6913040483) (lf 6913040483)) (lf 3473749))) (node (node (node (lf 110511187370117) (lf 1035911486239457304) (lf 110511187370117) (lf 110511187370117)) (node (lf 3288637449) (lf 8412580088802280210486) (lf 3288637449) (lf 3288637449)) (node (lf 6375989319) (lf 1130488178797658132) (lf 6375989319) (lf 6375989319)) (node (lf 811091) (lf 7231916387398939181068) (lf 811091) (lf 811091))) (node (node (lf 5570207763) (lf 1035940073810214988) (lf 5570207763) (lf 5570207763)) (node (lf 12953460911) (lf 8265096213702441074752) (lf 12953460911) (lf 12953460911)) (node (lf 1098997070629994644) (lf 1130496975696117792) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 17248821441) (lf 108862389141536) (lf 17248821441) (lf 17248821441))) (node (node (lf 119309428007063) (lf 7084369463003828371480) (lf 119309428007063) (lf 119309428007063)) (node (lf 105565935550638) (lf 8412697194487219961932) (lf 105565935550638) (lf 105565935550638)) (node (lf 12765570287405265141786) (lf 16845717546) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3457325) (lf 130855037943876) (lf 3457325) (lf 3457325))) (node (node (lf 10625756967207516225560) (lf 8412535047308448284716) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 8412670170696942895236) (lf 136347898544234) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1603336999258325028) (lf 7231754255613330292744) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3440993))))) (node (node (node (node (node (lf 548869) (lf 3424613) (lf 548869) (lf 548869)) (node (lf 12953329823) (lf 7527136367765052981292) (lf 12953329823) (lf 12953329823)) (node (lf 56630151028807) (lf 1103464381204840456) (lf 56630151028807) (lf 56630151028807)) (node (lf 134155788370084) (lf 5534689829625983565832) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 900803497552822404) (lf 1116976278524854279) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1400875) (lf 7527172402059630149686) (lf 1400875) (lf 1400875)) (node (lf 1827023) (lf 1103473178103300116) (lf 1827023) (lf 1827023)) (node (lf 2007251) (lf 118756651761676) (lf 2007251) (lf 2007251))) (node (node (lf 12013707411) (lf 1035944471588290644) (lf 12013707411) (lf 12013707411)) (node (lf 864788446912544912) (lf 954868682575216704) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16577716441) (lf 1103486373048336416) (lf 16577716441) (lf 16577716441)) (node (lf 3252619) (lf 828753601907441700) (lf 3252619) (lf 3252619))) (node (node (lf 119307280490633) (lf 8264961083723387158552) (lf 119307280490633) (lf 119307280490633)) (node (lf 1581121) (lf 1008918473831350348) (lf 1581121) (lf 1581121)) (node (lf 1126021967331803290) (lf 1103489672657010736) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3391797) (lf 130855172161606) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335435) (lf 3359091) (lf 1335435) (lf 1335435)) (node (lf 6644097059) (lf 9150485875051465343020) (lf 6644097059) (lf 6644097059)) (node (lf 1477229061188648968) (lf 1103486371437723656) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 1108016365720846502) (lf 7305631303900850290696) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 11611021453) (lf 864791193341919286) (lf 11611021453) (lf 11611021453)) (node (lf 59926403964965) (lf 8043735279319965663286) (lf 59926403964965) (lf 59926403964965)) (node (lf 1679505) (lf 1130488178931875862) (lf 1679505) (lf 1679505)) (node (lf 2023543) (lf 7010510426915794632724) (lf 2023543) (lf 2023543))) (node (node (lf 117108257235077) (lf 1117012563684425818) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107957911) (lf 1116998268758081600) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769429) (lf 134702523777060) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195149) (lf 107763280150566) (lf 3195149) (lf 3195149))) (node (node (lf 10671579283) (lf 8043681219631762702360) (lf 10671579283) (lf 10671579283)) (node (lf 1153027620231119008) (lf 9150566961834990714964) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 12913288357382577569822) (lf 138002266783818) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3350935))) (node (node (node (lf 9463472261) (lf 3441021) (lf 9463472261) (lf 9463472261)) (node (lf 827429) (lf 954857687458938924) (lf 827429) (lf 827429)) (node (lf 99739700883462732043010058) (lf 1103464381473275916) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13355929156955920744490) (lf 7453250292487068925960) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1302663) (lf 954868683447631936) (lf 1302663) (lf 1302663)) (node (lf 3288719403) (lf 1008906380545622070) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 1130522263792844822) (lf 14295916691) (lf 14295916691)) (node (lf 206716307161176) (lf 8191048005539336503318) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12282175639) (lf 126450951569419) (lf 12282175639) (lf 12282175639)) (node (lf 136902151184567) (lf 954873080621727816) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101272217) (lf 1103478676869480486) (lf 15101272217) (lf 15101272217)) (node (lf 3227927) (lf 108863462883376) (lf 3227927) (lf 3227927))) (node (node (lf 4228128799) (lf 954846691000483864) (lf 4228128799) (lf 4228128799)) (node (lf 15235375299) (lf 1008926170412744794) (lf 15235375299) (lf 15235375299)) (node (lf 1585320401457315872) (lf 1130514570298343492) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3195211))) (node (node (node (lf 1237127) (lf 819738704393715736) (lf 1237127) (lf 1237127)) (node (lf 88859811120685952352403462) (lf 1035922479409578028) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344827939107644646129676) (lf 1103489670241091596) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13503584176538181550126) (lf 8191246156226359771144) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 11879456909) (lf 1035937874518523976) (lf 11879456909) (lf 11879456909)) (node (lf 16040452267) (lf 900825485704495168) (lf 16040452267) (lf 16040452267)) (node (lf 12544182333624451366932) (lf 1130511268944838682) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 69826975096895) (lf 118757591285786) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 10330573015638421454868) (lf 6715389545532692463640) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 8523358271) (lf 1035937873914544200) (lf 8523358271) (lf 8523358271)) (node (lf 52233044189259) (lf 1130500274902138922) (lf 52233044189259) (lf 52233044189259)) (node (lf 3227943) (lf 14497022040) (lf 3227943) (lf 3227943))) (node (node (lf 14966579351) (lf 1026904286380720152) (lf 14966579351) (lf 14966579351)) (node (lf 125907840344261) (lf 1035951068054077536) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504023779) (lf 1130534361910591562) (lf 15504023779) (lf 15504023779)) (lf 3391835)))) (node (node (node (node (lf 548883) (lf 3424615) (lf 548883) (lf 548883)) (node (lf 10805780625) (lf 8412580083304722071596) (lf 10805780625) (lf 10805780625)) (node (lf 12027736546106338197510) (lf 1103469878763061256) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61029808136231) (lf 6493920521460625080328) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 221195) (lf 83572212875288) (lf 221195) (lf 221195)) (node (lf 58827026554915) (lf 8412616117599299239990) (lf 58827026554915) (lf 58827026554915)) (node (lf 16040714443) (lf 1130500273425743892) (lf 16040714443) (lf 16040714443)) (node (lf 2023635) (lf 7231799298206673846292) (lf 2023635) (lf 2023635))) (node (node (lf 7748434236364146507923) (lf 116557293273172) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2523172) (lf 981890278997311552) (lf 2523172) (lf 2523172)) (node (lf 16577667223) (lf 1130514567882424352) (lf 16577667223) (lf 16577667223)) (node (lf 3326211) (lf 96768029491236) (lf 3326211) (lf 3326211))) (node (node (lf 119309428072601) (lf 819738703521300504) (lf 119309428072601) (lf 119309428072601)) (node (lf 175926222913568) (lf 9150611993433217990732) (lf 175926222913568) (lf 175926222913568)) (node (lf 6241869901) (lf 1130514568956166192) (lf 6241869901) (lf 6241869901)) (node (lf 3522869) (lf 130856380121176) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597603) (lf 3375481) (lf 1597603) (lf 1597603)) (node (lf 15235063971) (lf 8265060173910305767468) (lf 15235063971) (lf 15235063971)) (node (lf 14564270279) (lf 1103490769484300296) (lf 14564270279) (lf 14564270279)) (node (lf 9076870067985174806694) (lf 828752500516749320) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 13758734477) (lf 981884783385329718) (lf 13758734477) (lf 13758734477)) (node (lf 11068532859376786292772) (lf 954863183674900534) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1843345) (lf 1103473178237517846) (lf 1843345) (lf 1843345)) (node (lf 8523800679) (lf 855785094202769428) (lf 8523800679) (lf 8523800679))) (node (node (lf 30238247673875) (lf 1035951068658057312) (lf 30238247673875) (lf 30238247673875)) (node (lf 135802102669479) (lf 8043699260418551283784) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426865689) (lf 1103489671851704356) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162383) (lf 122056931524646) (lf 3162383) (lf 3162383))) (node (node (lf 10805797013) (lf 900803495471939608) (lf 10805797013) (lf 10805797013)) (node (lf 4765294659) (lf 1008922871877861460) (lf 4765294659) (lf 4765294659)) (node (lf 15101321423) (lf 138003608961118) (lf 15101321423) (lf 15101321423)) (lf 3506497))) (node (node (node (lf 10000375941) (lf 3359103) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565637) (lf 981879283881033772) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410416455883) (lf 1130491476795719692) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315742765) (lf 96766150443016) (lf 7315742765) (lf 7315742765))) (node (node (lf 1695903) (lf 105562445267008) (lf 1695903) (lf 1695903)) (node (lf 3154468903) (lf 1035927976967716918) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 1130534358420930582) (lf 14698569923) (lf 14698569923)) (node (lf 1153058410315284696) (lf 855785094336987158) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 6715326495144419672198) (lf 1117019160754192486) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 136352328261814) (lf 9150566955237920948296) (lf 136352328261814) (lf 136352328261814)) (node (lf 123709622493385) (lf 1130507971215212582) (lf 123709622493385) (lf 123709622493385)) (node (lf 3408153) (lf 999903583229689918) (lf 3408153) (lf 3408153))) (node (node (lf 6375596059) (lf 8412697165899917639704) (lf 6375596059) (lf 6375596059)) (node (lf 55530505183301) (lf 9150612001129799385178) (lf 55530505183301) (lf 55530505183301)) (node (lf 17248821471) (lf 1130514570432561222) (lf 17248821471) (lf 17248821471)) (lf 3457357))) (node (node (node (lf 4899020805) (lf 954846692946640920) (lf 4899020805) (lf 4899020805)) (node (lf 1035923583015338118) (lf 94566456573996) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713566560397) (lf 1103500665357533196) (lf 112713566560397) (lf 112713566560397)) (node (lf 2105583) (lf 122054918258696) (lf 2105583) (lf 2105583))) (node (node (lf 1187977) (lf 1117002668079775816) (lf 1187977) (lf 1187977)) (node (lf 8781505959783715651750) (lf 8043699256020504772672) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311307530389) (lf 1130525562596212762) (lf 119311307530389) (lf 119311307530389)) (node (lf 1720444884563509310) (lf 91270202834976) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 84122774184073) (lf 8043555118842196099096) (lf 84122774184073) (lf 84122774184073)) (node (lf 8523341879) (lf 8043735291414593568844) (lf 8523341879) (lf 8523341879)) (node (lf 52232909905995) (lf 1130511270018580522) (lf 52232909905995) (lf 52232909905995)) (node (lf 3457321) (lf 15973417070) (lf 3457321) (lf 3457321))) (node (node (lf 53330676293663) (lf 83571340296216) (lf 53330676293663) (lf 53330676293663)) (node (lf 125908377247941) (lf 1035953267077333092) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007331) (lf 16443490398) (lf 15504007331) (lf 15504007331)) (lf 3539291)))) (node (node (node (node (lf 1204357) (lf 3441003) (lf 1204357) (lf 1204357)) (node (lf 15100813457) (lf 864785694911365164) (lf 15100813457) (lf 15100813457)) (node (lf 15503777987) (lf 1103473177297993736) (lf 15503777987) (lf 15503777987)) (node (lf 13208400238163494748198) (lf 81372987424776) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1269899) (lf 1026915282369413164) (lf 1269899) (lf 1269899)) (node (lf 95669055742090) (lf 900819989488533558) (lf 95669055742090) (lf 95669055742090)) (node (lf 15101190349) (lf 1130507970007253012) (lf 15101190349) (lf 15101190349)) (node (lf 2056371) (lf 7231844334202947633172) (lf 2056371) (lf 2056371))) (node (node (lf 5704458261) (lf 1008926169741606923) (lf 5704458261) (lf 5704458261)) (node (lf 1499191) (lf 8486511185782886891584) (lf 1499191) (lf 1499191)) (node (lf 1108007568621060294) (lf 16442982432) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3514795) (lf 118758262374436) (lf 3514795) (lf 3514795))) (node (node (lf 7969822190145161576596) (lf 8265006119719660945432) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106115691323553) (lf 1035940072937799756) (lf 106115691323553) (lf 106115691323553)) (node (lf 1826911) (lf 16443113520) (lf 1826911) (lf 1826911)) (lf 3522871))) (node (node (node (lf 1409359877) (lf 3473785) (lf 1409359877) (lf 1409359877)) (node (lf 12013887651) (lf 9150503889449974857772) (lf 12013887651) (lf 12013887651)) (node (lf 13490495625) (lf 1103500665089097736) (lf 13490495625) (lf 13490495625)) (node (lf 59930565173291) (lf 6494001586253917896712) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 1187979) (lf 100062672109579) (lf 1187979) (lf 1187979)) (node (lf 97318390292621) (lf 8486484158687564480566) (lf 97318390292621) (lf 97318390292621)) (node (lf 5704933443) (lf 134702523662358) (lf 5704933443) (lf 5704933443)) (node (lf 2040055) (lf 7305766418486741418004) (lf 2040055) (lf 2040055))) (node (node (lf 10256632912558071889926) (lf 1117015860944044043) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 135802505322647) (lf 9150503904843137646664) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426767385) (lf 1130514568150859812) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293455) (lf 999900283755282474) (lf 3293455) (lf 3293455))) (node (node (lf 87971266199692) (lf 8043699234030272217112) (lf 87971266199692) (lf 87971266199692)) (node (lf 5570617411) (lf 9150611997831264501844) (lf 5570617411) (lf 5570617411)) (node (lf 1008928926708908190) (lf 1130512370872401982) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3162439))) (node (node (node (lf 13221666949) (lf 3506559) (lf 13221666949) (lf 13221666949)) (node (lf 125355399856260) (lf 8486511174787770613804) (lf 125355399856260) (lf 125355399856260)) (node (lf 927853687049044106) (lf 1103475376589717516) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1957999) (lf 12349145096) (lf 1957999) (lf 1957999))) (node (node (lf 1140957193) (lf 105562176995392) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 100064014712886) (lf 7449468967) (lf 7449468967)) (node (lf 51132995625029) (lf 1103473178505953306) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153058410180837560) (lf 107762206408726) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 48929945346069) (lf 136348502524010) (lf 48929945346069) (lf 48929945346069)) (node (lf 136352328261784) (lf 1008916274808094792) (lf 136352328261784) (lf 136352328261784)) (node (lf 119311307448473) (lf 1130514568285077542) (lf 119311307448473) (lf 119311307448473)) (node (lf 3244315) (lf 13154844740) (lf 3244315) (lf 3244315))) (node (node (lf 10805829787) (lf 981868290106933272) (lf 10805829787) (lf 10805829787)) (node (lf 97926681079912863791333380) (lf 1035947769519194202) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101272225) (lf 16443293766) (lf 15101272225) (lf 15101272225)) (lf 3375445))) (node (node (node (lf 4899151881) (lf 1008889888475185176) (lf 4899151881) (lf 4899151881)) (node (lf 3288653861) (lf 7822284278442500816950) (lf 3288653861) (lf 3288653861)) (node (lf 5302214727) (lf 1130534357749841932) (lf 5302214727) (lf 5302214727)) (node (lf 17181819056) (lf 7231862344203410636812) (lf 17181819056) (lf 17181819056))) (node (node (lf 1204243) (lf 981896878281670732) (lf 1204243) (lf 1204243)) (node (lf 11215908654132681342992) (lf 918839884214009920) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1098997070630109332) (lf 1130493677161185312) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 17249018049) (lf 12349341728) (lf 17249018049) (lf 17249018049))) (node (node (lf 119307817394327) (lf 774702705905336344) (lf 119307817394327) (lf 119307817394327)) (node (lf 96114251527134608588390430) (lf 9150539935839179931724) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 12765570287955625000986) (lf 1130522265135022122) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3260715) (lf 122058542137406) (lf 3260715) (lf 3260715))) (node (node (lf 53330676293649) (lf 7527091331768779194412) (lf 53330676293649) (lf 53330676293649)) (node (lf 8412670172896167502018) (lf 1117019159479009382) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 59930162520101) (lf 16846274670) (lf 59930162520101) (lf 59930162520101)) (lf 3318163)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (node (lf 1335331) (lf 8265042159511796252716) (lf 1335331) (lf 1335331)) (node (lf 48933166964805) (lf 1103478674856214536) (lf 48933166964805) (lf 48933166964805)) (node (lf 135805726941383) (lf 7969669054559328321544) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 9887652990688889487364) (lf 1116987273641295883) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941055131685) (lf 8412634131997808754742) (lf 26941055131685) (lf 26941055131685)) (node (lf 1843407) (lf 16442884116) (lf 1843407) (lf 1843407)) (node (lf 9224480056518695862450) (lf 6493992585651732906004) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 117108257235091) (lf 1035947770391609434) (lf 117108257235091) (lf 117108257235091)) (node (lf 1396180759832092710) (lf 9150611986836148224064) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 1108007568620961942) (lf 1103475378200330276) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3211529) (lf 972878685722574886) (lf 3211529) (lf 3211529))) (node (node (lf 1269787) (lf 9150449835259330035736) (lf 1269787) (lf 1269787)) (node (lf 141300197695649) (lf 8265123246295321624660) (lf 141300197695649) (lf 141300197695649)) (node (lf 69825498701855) (lf 138001461477438) (lf 69825498701855) (lf 69825498701855)) (lf 3473723))) (node (node (node (lf 2483134469) (lf 3219847) (lf 2483134469) (lf 2483134469)) (node (lf 303139) (lf 8412670155297269645356) (lf 303139) (lf 303139)) (node (lf 1663051) (lf 16845438984) (lf 1663051) (lf 1663051)) (node (lf 58830516477995) (lf 7453232278088559411208) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1695889) (lf 100064014286859) (lf 1695889) (lf 1695889)) (node (lf 96768634470540) (lf 8412724203990356328502) (lf 96768634470540) (lf 96768634470540)) (node (lf 12470404363979179180050) (lf 1130511268676403222) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 2023607) (lf 118757188632596) (lf 2023607) (lf 2023607))) (node (node (lf 100615582834835) (lf 1035953265466703883) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076626847213796245654) (lf 8412670170690432434248) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711885013) (lf 16845668388) (lf 16711885013) (lf 16711885013)) (node (lf 3227925) (lf 999900284157935664) (lf 3227925) (lf 3227925))) (node (node (lf 10738630796) (lf 8043735262827291246616) (lf 10738630796) (lf 10738630796)) (node (lf 15235326147) (lf 1117009263874359380) (lf 15235326147) (lf 15235326147)) (node (lf 53332690018337) (lf 1130525565012131902) (lf 53332690018337) (lf 53332690018337)) (lf 3293511))) (node (node (node (lf 188423) (lf 116557292929035) (lf 188423) (lf 188423)) (node (lf 3691307043) (lf 8486529189186280128556) (lf 3691307043) (lf 3691307043)) (node (lf 1679437) (lf 134702523580428) (lf 1679437) (lf 1679437)) (node (lf 69826438291535) (lf 8191237149027105013768) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3288473609) (lf 1008916276754251848) (lf 3288473609) (lf 3288473609)) (node (lf 12819243183) (lf 8043681241621995257920) (lf 12819243183) (lf 12819243183)) (node (lf 51133264076821) (lf 1130500273828397082) (lf 51133264076821) (lf 51133264076821)) (node (lf 2105595) (lf 130851950936086) (lf 2105595) (lf 2105595))) (node (node (lf 18143619751945) (lf 8456585227) (lf 18143619751945) (lf 18143619751945)) (node (lf 21072527386) (lf 9150611991234194735176) (lf 21072527386) (lf 21072527386)) (node (lf 136904298930329) (lf 16443031590) (lf 136904298930329) (lf 136904298930329)) (node (lf 3211553) (lf 972888582535184458) (lf 3211553) (lf 3211553))) (node (node (lf 10671579287) (lf 9150593950447406153752) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289283) (lf 1026943867457142880) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181475939) (lf 1130522267282505802) (lf 7181475939) (lf 7181475939)) (lf 3490133))) (node (node (node (lf 110511187435657) (lf 1035911484024225803) (lf 110511187435657) (lf 110511187435657)) (node (lf 162730942447652) (lf 8486367065097252634678) (lf 162730942447652) (lf 162730942447652)) (node (lf 7449731143) (lf 1103469879568367636) (lf 7449731143) (lf 7449731143)) (node (lf 203417570787410) (lf 96766418878476) (lf 203417570787410) (lf 203417570787410))) (node (node (lf 1812127763) (lf 1117004865827602443) (lf 1812127763) (lf 1812127763)) (node (lf 106114751766673) (lf 8412670166292385923136) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967054547) (lf 1103478676466827296) (lf 14967054547) (lf 14967054547)) (node (lf 3187075) (lf 111061412429856) (lf 3187075) (lf 3187075))) (node (node (lf 88520954912905) (lf 7379517368183718068248) (lf 88520954912905) (lf 88520954912905)) (node (lf 105565935550622) (lf 981896876067078220) (lf 105565935550622) (lf 105565935550622)) (node (lf 122610245066907) (lf 1130534359763107882) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211569) (lf 111063962566726) (lf 3211569) (lf 3211569))) (node (node (lf 10625756967207516225552) (lf 8486322023603420708908) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8412670172895966150788) (lf 1103458883646619656) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13134568224772871192612) (lf 7305541231908302716936) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3490145))))) (node (node (node (node (node (lf 548871) (lf 3457381) (lf 548871) (lf 548871)) (node (lf 15100813471) (lf 7822284272944942678060) (lf 15100813471) (lf 15100813471)) (node (lf 12027628456416746422278) (lf 1130485978969063432) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1099004218327990436) (lf 5903624711100845686792) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 900803498022609030) (lf 1116976279532273688) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 58827026571307) (lf 7822320307239519846454) (lf 58827026571307) (lf 58827026571307)) (node (lf 1958095) (lf 1130494775867523092) (lf 1958095) (lf 1958095)) (node (lf 2007219) (lf 130851279847436) (lf 2007219) (lf 2007219))) (node (node (lf 10403111059) (lf 1035944469373550603) (lf 10403111059) (lf 10403111059)) (node (lf 12282388643) (lf 8265123235300205346880) (lf 12282388643) (lf 12282388643)) (node (lf 14967054487) (lf 1130507970812559392) (lf 14967054487) (lf 14967054487)) (node (lf 3260675) (lf 91270471270436) (lf 3260675) (lf 3260675))) (node (node (lf 119309428007061) (lf 8412535036313332006936) (lf 119309428007061) (lf 119309428007061)) (node (lf 35738356162593) (lf 9150593979034708475980) (lf 35738356162593) (lf 35738356162593)) (node (lf 1126020317460381850) (lf 1130511270421233712) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3424565) (lf 118760812511306) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597579) (lf 3391859) (lf 1597579) (lf 1597579)) (node (lf 11208532131) (lf 900814491930394668) (lf 11208532131) (lf 11208532131)) (node (lf 13490512069) (lf 1130507969201946632) (lf 13490512069) (lf 13490512069)) (node (lf 1071983720075411622) (lf 7453205256490795139080) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 11610988677) (lf 900819990092513334) (lf 11610988677) (lf 11610988677)) (node (lf 59926403964941) (lf 8265096208204882935862) (lf 59926403964941) (lf 59926403964941)) (node (lf 1843401) (lf 1130491477466808342) (lf 1843401) (lf 1843401)) (node (lf 8523817079) (lf 91269397528596) (lf 8523817079) (lf 8523817079))) (node (node (lf 14295408773) (lf 119855223881735) (lf 14295408773) (lf 14295408773)) (node (lf 105015777091751) (lf 105561572851776) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287332377) (lf 138001058660388) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244301) (lf 108862791794726) (lf 3244301) (lf 3244301))) (node (node (lf 14698143899) (lf 8265042148516679974936) (lf 14698143899) (lf 14698143899)) (node (lf 1153027620231053472) (lf 981901275455766612) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15101321435) (lf 134704671424600) (lf 15101321435) (lf 15101321435)) (lf 3375425))) (node (node (node (lf 10000343173) (lf 3473789) (lf 10000343173) (lf 10000343173)) (node (lf 6778363941) (lf 8265123224305089069100) (lf 6778363941) (lf 6778363941)) (node (lf 99740291179273090748661770) (lf 1130485979237498892) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13355938164155175485482) (lf 828759097586614280) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1433735) (lf 981890277923356679) (lf 1433735) (lf 1433735)) (node (lf 3288719399) (lf 1026920777712959542) (lf 3288719399) (lf 3288719399)) (node (lf 1794259) (lf 1130525562327777302) (lf 1794259) (lf 1794259)) (node (lf 25233924184) (lf 828750302432985110) (lf 25233924184) (lf 25233924184))) (node (node (lf 10671546515) (lf 126453166194790) (lf 10671546515) (lf 10671546515)) (node (lf 136901614297241) (lf 8412697192288196706376) (lf 136901614297241) (lf 136901614297241)) (node (lf 16711885001) (lf 1130500274633703462) (lf 16711885001) (lf 16711885001)) (node (lf 3277079) (lf 118759067680816) (lf 3277079) (lf 3277079))) (node (node (lf 6375612447) (lf 9150539907251877609496) (lf 6375612447) (lf 6375612447)) (node (lf 8338874188302428700867) (lf 9150593986731289870426) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401323098144) (lf 1103500669115629636) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3260747))) (node (node (node (lf 1368199) (lf 864774700399067160) (lf 1368199) (lf 1368199)) (node (lf 127005875298467) (lf 9150620983040286703660) (lf 127005875298467) (lf 127005875298467)) (node (lf 12249124504285601103884) (lf 1130511268005314572) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16040911055) (lf 108860778528776) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187981) (lf 1035937872303685643) (lf 1187981) (lf 1187981)) (node (lf 12819226791) (lf 9150485886046581620800) (lf 12819226791) (lf 12819226791)) (node (lf 12544200348022960848916) (lf 1130512368456482842) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 69826438225983) (lf 7969732118148251156512) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10330573011789929414664) (lf 7084324427007554584600) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823350956087) (lf 1117002666804592712) (lf 69823350956087) (lf 69823350956087)) (node (lf 52233044189211) (lf 134702523826218) (lf 52233044189211) (lf 52233044189211)) (node (lf 3260711) (lf 1071975470918910040) (lf 3260711) (lf 3260711))) (node (node (lf 14966841503) (lf 9150620972045170425880) (lf 14966841503) (lf 14966841503)) (node (lf 125908377215173) (lf 1117015860944126048) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369789635) (lf 16443441240) (lf 15369789635) (lf 15369789635)) (lf 3440987)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539303) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953329817) (lf 8486367059599694495788) (lf 12953329817) (lf 12953329817)) (node (lf 127007083520195) (lf 1130491476527284232) (lf 127007083520195) (lf 127007083520195)) (node (lf 65427854647335) (lf 828743704423596040) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 352267) (lf 900814488306286599) (lf 352267) (lf 352267)) (node (lf 7181033515) (lf 8486403093894271664182) (lf 7181033515) (lf 7181033515)) (node (lf 14966972615) (lf 134702523645972) (lf 14966972615) (lf 14966972615)) (node (lf 2023603) (lf 7969669061156398088212) (lf 2023603) (lf 2023603))) (node (node (lf 1220629) (lf 116556688949259) (lf 1220629) (lf 1220629)) (node (lf 2523156) (lf 9150566950839874437184) (lf 2523156) (lf 2523156)) (node (lf 14967005383) (lf 1103500666699710496) (lf 14967005383) (lf 14967005383)) (node (lf 3350935) (lf 855785095276511268) (lf 3350935) (lf 3350935))) (node (node (lf 119309428007049) (lf 7379562404179991855128) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115691389105) (lf 1026932873683042380) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510321749) (lf 1103500667773452336) (lf 6510321749) (lf 6510321749)) (node (lf 3359031) (lf 130856782774366) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 8412634126500250615852) (lf 11476983971) (lf 11476983971)) (node (lf 13490512009) (lf 1130512367248523272) (lf 13490512009) (lf 13490512009)) (node (lf 61030211084363) (lf 7453223270889304653832) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 7527046280383705464964) (lf 1008906381149601846) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11068532857727317475340) (lf 9150539923744552026166) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1008919579920498832) (lf 1130494776001740822) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 8523800631) (lf 891813891221798932) (lf 8523800631) (lf 8523800631))) (node (node (lf 84022336846697872777953286) (lf 1035951066443415563) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642841239) (lf 8412634141893413404744) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769417) (lf 1130511269615927332) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211535) (lf 130853024677926) (lf 3211535) (lf 3211535))) (node (node (lf 10805797005) (lf 9150485864056349065240) (lf 10805797005) (lf 10805797005)) (node (lf 5033730115) (lf 9150593983432754987092) (lf 5033730115) (lf 5033730115)) (node (lf 15101321375) (lf 2007224) (lf 15101321375) (lf 15101321375)) (lf 3522881))) (node (node (node (lf 11074117765) (lf 3383707) (lf 11074117765) (lf 11074117765)) (node (lf 94569074278532) (lf 9150566939844758159404) (lf 94569074278532) (lf 94569074278532)) (node (lf 120410282221763) (lf 1103472078054785036) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315693645) (lf 855785093397463048) (lf 7315693645) (lf 7315693645))) (node (node (lf 1695919) (lf 1116998269764829248) (lf 1695919) (lf 1695919)) (node (lf 4228243499) (lf 9150620988537844842550) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 1103469879971020826) (lf 14698569875) (lf 14698569875)) (node (lf 1153058410315284664) (lf 972878684648833046) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1253401) (lf 126452897923174) (lf 1253401) (lf 1253401)) (node (lf 1116998273120780440) (lf 981894678385999944) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 136904298930389) (lf 1103489671985922086) (lf 136904298930389) (lf 136904298930389)) (node (lf 3424537) (lf 12752191550) (lf 3424537) (lf 3424537))) (node (node (lf 4228112407) (lf 8486484142194890063896) (lf 4228112407) (lf 4228112407)) (node (lf 55531042054213) (lf 1026940570264436826) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101321377) (lf 1103500669249847366) (lf 15101321377) (lf 15101321377)) (lf 3490125))) (node (node (node (lf 1677860873) (lf 981868287690473479) (lf 1677860873) (lf 1677860873)) (node (lf 1035927981061849222) (lf 1116987274044571692) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13758931085) (lf 1130525561656688652) (lf 13758931085) (lf 13758931085)) (node (lf 17248936113) (lf 130851011411976) (lf 17248936113) (lf 17248936113))) (node (node (lf 11879587985) (lf 109960223506504) (lf 11879587985) (lf 11879587985)) (node (lf 1450033) (lf 8265060184905422045248) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 16845586458) (lf 117112149942421) (lf 117112149942421)) (node (lf 1720444884026638398) (lf 96767761055776) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 101715094462613) (lf 8264916047727113371672) (lf 101715094462613) (lf 101715094462613)) (node (lf 8523341871) (lf 8265096220299510841420) (lf 8523341871) (lf 8523341871)) (node (lf 52232909840411) (lf 1130512369530224682) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522857) (lf 107764890763326) (lf 3522857) (lf 3522857))) (node (node (lf 35736342700049) (lf 1116976278928293912) (lf 35736342700049) (lf 35736342700049)) (node (lf 117111747289221) (lf 1117018059967381604) (lf 117111747289221) (lf 117111747289221)) (node (lf 1035953273856082082) (lf 16846143582) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3211615)))) (node (node (node (node (lf 1335429) (lf 3457387) (lf 1335429) (lf 1335429)) (node (lf 15101075617) (lf 7527172396562072010796) (lf 15101075617) (lf 15101075617)) (node (lf 15503843527) (lf 1130494775062216712) (lf 15503843527) (lf 15503843527)) (node (lf 131407143526599) (lf 5903633718300100444168) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1400971) (lf 1035922481624170540) (lf 1400971) (lf 1400971)) (node (lf 94569476931722) (lf 7822338321638029361206) (lf 94569476931722) (lf 94569476931722)) (node (lf 1695949) (lf 1130514567077117972) (lf 1695949) (lf 1695949)) (node (lf 1859795) (lf 7969714097152671875092) (lf 1859795) (lf 1859795))) (node (node (lf 5704425477) (lf 1008926172627337306) (lf 5704425477) (lf 5704425477)) (node (lf 34638307581975) (lf 1008911876761583680) (lf 34638307581975) (lf 34638307581975)) (node (lf 999917878626533526) (lf 16845635616) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3547567) (lf 130852890460196) (lf 3547567) (lf 3547567))) (node (node (lf 7969822186296669536392) (lf 8412580072309605793816) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 141300197744801) (lf 1117004865827848268) (lf 141300197744801) (lf 141300197744801)) (node (lf 53332690034767) (lf 16845766704) (lf 53332690034767) (lf 53332690034767)) (lf 3359035))) (node (node (node (lf 2483101701) (lf 3506553) (lf 2483101701) (lf 2483101701)) (node (lf 15235113123) (lf 918828890439909420) (lf 15235113123) (lf 15235113123)) (node (lf 119310502109321) (lf 1130522262853320712) (lf 119310502109321) (lf 119310502109321)) (node (lf 59930564976683) (lf 828753600028393480) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1187975) (lf 100064887128118) (lf 1187975) (lf 1187975)) (node (lf 95119232770189) (lf 981884781439172662) (lf 95119232770189) (lf 95119232770189)) (node (lf 5704933395) (lf 138001058545686) (lf 5704933395) (lf 5704933395)) (node (lf 16712130743) (lf 107762072190996) (lf 16712130743) (lf 16712130743))) (node (node (lf 10256632915856673923078) (lf 123154363039840) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 7010591510958326464662) (lf 918844283602698312) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691792317210304249880) (lf 1103500666968145956) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3326223) (lf 12349423658) (lf 3326223) (lf 3326223))) (node (node (lf 10738679956) (lf 8412634115505134338072) (lf 10738679956) (lf 10738679956)) (node (lf 13356277955) (lf 1026937271729553492) (lf 13356277955) (lf 13356277955)) (node (lf 1843297) (lf 1130514569895690302) (lf 1843297) (lf 1843297)) (lf 3211591))) (node (node (node (lf 13221798021) (lf 3539327) (lf 13221798021) (lf 13221798021)) (node (lf 1026915284114751620) (lf 1008900881645305900) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981897982156300426) (lf 1130496974353940492) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 69826438324327) (lf 104462731952136) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 2214731789) (lf 918844284206678088) (lf 2214731789) (lf 2214731789)) (node (lf 7449600047) (lf 1116992771602710582) (lf 7449600047) (lf 7449600047)) (node (lf 51132995624981) (lf 1130494776270176282) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056411) (lf 108861718052886) (lf 2056411) (lf 2056411))) (node (node (lf 18143619768329) (lf 136347495776267) (lf 18143619768329) (lf 18143619768329)) (node (lf 4228210715) (lf 9150593976835685220424) (lf 4228210715) (lf 4228210715)) (node (lf 136903762026649) (lf 1103500667102363686) (lf 136903762026649) (lf 136903762026649)) (node (lf 3277083) (lf 972886383511928902) (lf 3277083) (lf 3277083))) (node (node (lf 10805829783) (lf 8412724187497681911832) (lf 10805829783) (lf 10805829783)) (node (lf 112713432342723) (lf 1117012562409242714) (lf 112713432342723) (lf 112713432342723)) (node (lf 1153045214564909216) (lf 16845946950) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3391829))) (node (node (node (lf 79791760533807327459983364) (lf 1008889885857349643) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 2617548809) (lf 8043645207327418089526) (lf 2617548809) (lf 2617548809)) (node (lf 6375989323) (lf 1130485979774369812) (lf 6375989323) (lf 6375989323)) (node (lf 974947) (lf 7453232280287582666764) (lf 974947) (lf 974947))) (node (node (lf 1543675923) (lf 1008918475777507404) (lf 1543675923) (lf 1543675923)) (node (lf 106114751783085) (lf 9150503900445091135552) (lf 106114751783085) (lf 106114751783085)) (node (lf 9002984002601856041108) (lf 1103473178908606496) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2105569) (lf 8781505950983259668512) (lf 2105569) (lf 2105569))) (node (node (lf 101715094462601) (lf 9150359763266782461976) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115691372719) (lf 954875279644983372) (lf 106115691372719) (lf 106115691372719)) (node (lf 12765570287955624935450) (lf 1130525563669954602) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3326251) (lf 118760409858116) (lf 3326251) (lf 3326251))) (node (node (lf 10625612834976808763408) (lf 7822239236948668891180) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 7822338331541218279556) (lf 126452293779558) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1603340847750594628) (lf 6124949611188743929864) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3342687)))) (node (node (node (node (lf 1335431) (lf 3309935) (lf 1335431) (lf 1335431)) (node (lf 2617548835) (lf 8412616112101741101100) (lf 2617548835) (lf 2617548835)) (node (lf 40136939708425) (lf 1130500272620437512) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805726941351) (lf 82472499068936) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 9887797105876965343236) (lf 1116987274916986924) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 26941055131661) (lf 918834386655871030) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679561) (lf 16845537300) (lf 1679561) (lf 1679561)) (node (lf 2040053) (lf 90169885884436) (lf 2040053) (lf 2040053))) (node (node (lf 14295408787) (lf 119856096428122) (lf 14295408787) (lf 14295408787)) (node (lf 1396180759832092694) (lf 1026926276613275712) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 1108007568218308758) (lf 1130496975964553252) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3227913) (lf 999900283486847014) (lf 3227913) (lf 3227913))) (node (node (lf 6107160603) (lf 864774699795087384) (lf 6107160603) (lf 6107160603)) (node (lf 141300197630113) (lf 8412697198885266473044) (lf 141300197630113) (lf 141300197630113)) (node (lf 69825364451407) (lf 134703329247300) (lf 69825364451407) (lf 69825364451407)) (lf 3522875))) (node (node (node (lf 2483200005) (lf 3375485) (lf 2483200005) (lf 2483200005)) (node (lf 6778298403) (lf 8486457131592242069548) (lf 6778298403) (lf 6778298403)) (node (lf 58829174317131) (lf 1103512759717183496) (lf 58829174317131) (lf 58829174317131)) (node (lf 13355938164705535475786) (lf 91268592222216) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1302667) (lf 900825487650652224) (lf 1302667) (lf 1302667)) (node (lf 95119165653132) (lf 8486511180285328752694) (lf 95119165653132) (lf 95119165653132)) (node (lf 1745107) (lf 1130512368188047382) (lf 1745107) (lf 1745107)) (node (lf 2039929) (lf 122055723565076) (lf 2039929) (lf 2039929))) (node (node (lf 10268893331) (lf 1117018059967332363) (lf 10268893331) (lf 10268893331)) (node (lf 9076653869361651826838) (lf 8486457146985404858440) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564368537) (lf 1103512761596231716) (lf 14564368537) (lf 14564368537)) (node (lf 3277077) (lf 12349472816) (lf 3277077) (lf 3277077))) (node (node (lf 1302559) (lf 8265096191712208519192) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 116556689129556) (lf 13624729795) (lf 13624729795)) (node (lf 53332555800609) (lf 16443228222) (lf 53332555800609) (lf 53332555800609)) (lf 3342663))) (node (node (node (lf 319495) (lf 126452897726475) (lf 319495) (lf 319495)) (node (lf 3691372583) (lf 1026915280154820652) (lf 3691372583) (lf 3691372583)) (node (lf 59928551710789) (lf 138001058463756) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826438291503) (lf 107761266884616) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3288604689) (lf 1026930672914726919) (lf 3288604689) (lf 3288604689)) (node (lf 16040468655) (lf 8265042170506912530496) (lf 16040468655) (lf 16040468655)) (node (lf 48933972254741) (lf 134702523695130) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105589) (lf 972878684917268506) (lf 2105589) (lf 2105589))) (node (node (lf 48930482233365) (lf 136348502573176) (lf 48930482233365) (lf 48930482233365)) (node (lf 1564735) (lf 1026930674659786824) (lf 1564735) (lf 1564735)) (node (lf 136903761928345) (lf 16845684774) (lf 136903761928345) (lf 136903761928345)) (node (lf 3244321) (lf 999910180299456586) (lf 3244321) (lf 3244321))) (node (node (lf 12819095707) (lf 1008889887871205400) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311491) (lf 9150612004428334268512) (lf 125907840311491) (lf 125907840311491)) (node (lf 7181492323) (lf 1130525565817438282) (lf 7181492323) (lf 7181492323)) (lf 3539285))) (node (node (node (lf 684626317392527492) (lf 83571944275992) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 162730271342600) (lf 864791191127326774) (lf 162730271342600) (lf 162730271342600)) (node (lf 7449862223) (lf 1130491477332590612) (lf 7449862223) (lf 7449862223)) (node (lf 2023669) (lf 12349177868) (lf 2023669) (lf 2023669))) (node (node (lf 5570224147) (lf 1117004867103031372) (lf 5570224147) (lf 5570224147)) (node (lf 12953460909) (lf 8486457142587358347328) (lf 12953460909) (lf 12953460909)) (node (lf 14564352199) (lf 1130500274231050272) (lf 14564352199) (lf 14564352199)) (node (lf 3195139) (lf 118757993938976) (lf 3195139) (lf 3195139))) (node (node (lf 101715631349909) (lf 7527091320773662916632) (lf 101715631349909) (lf 101715631349909)) (node (lf 105565935485086) (lf 9150566957436944203852) (lf 105565935485086) (lf 105565935485086)) (node (lf 122610245001371) (lf 138001058758704) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260721) (lf 8191327255104513048646) (lf 3260721) (lf 3260721))) (node (node (lf 87046201075363972919787536) (lf 819749697295401004) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8412670172896167501956) (lf 1130480481410842632) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1603340847750348836) (lf 7453115184498247565320) (lf 1603340847750348836) (lf 1603340847750348836)) (lf 3514795))))) (node (node (node (node (node (lf 155659) (lf 3506533) (lf 155659) (lf 155659)) (node (lf 106113677910169) (lf 8043645201829859950636) (lf 106113677910169) (lf 106113677910169)) (node (lf 98531217785703672605851654) (lf 1103466580228128776) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 134155788124324) (lf 6051198663690790535176) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 1138699) (lf 1116976279800709144) (lf 1138699) (lf 1138699)) (node (lf 7181017131) (lf 8043681236124437119030) (lf 7181017131) (lf 7181017131)) (node (lf 13893198023) (lf 1103475377126588436) (lf 13893198023) (lf 13893198023)) (node (lf 2056439) (lf 5903633724897170210836) (lf 2056439) (lf 2056439))) (node (node (lf 12013723795) (lf 1117009264881107028) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 8412697187890150195264) (lf 12282388627) (lf 12282388627)) (node (lf 16577667271) (lf 1130511269347491872) (lf 16577667271) (lf 16577667271)) (node (lf 3285391) (lf 828759099465662500) (lf 3285391) (lf 3285391))) (node (node (lf 101715631349897) (lf 819738702179123224) (lf 101715631349897) (lf 101715631349897)) (node (lf 175926223028272) (lf 1008918475173527628) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510321755) (lf 1103490772168654896) (lf 6510321755) (lf 6510321755)) (node (lf 3473717) (lf 130855440597066) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335443) (lf 3424627) (lf 1335443) (lf 1335443)) (node (lf 11476967587) (lf 7822338316140471222316) (lf 11476967587) (lf 11476967587)) (node (lf 119310502125765) (lf 1103489669972656136) (lf 119310502125765) (lf 119310502125765)) (node (lf 1108012517094375590) (lf 7969714090555602108424) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 13758472325) (lf 918834388602028086) (lf 13758472325) (lf 13758472325)) (node (lf 26941055082509) (lf 8412670160794827784246) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101141137) (lf 1103472078725873686) (lf 15101141137) (lf 15101141137)) (node (lf 8121147495) (lf 93468420816916) (lf 8121147495) (lf 8121147495))) (node (node (lf 954846693886673028) (lf 119855828156506) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015777091735) (lf 1116998269160849472) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426865737) (lf 1103486373316771876) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260685) (lf 111061815083046) (lf 3260685) (lf 3260685))) (node (node (lf 14698111123) (lf 8412616101106624823320) (lf 14698111123) (lf 14698111123)) (node (lf 1153027619828400288) (lf 8412724220483030745172) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 123710025195727) (lf 138003206307928) (lf 123710025195727) (lf 123710025195727)) (lf 3408193))) (node (node (node (lf 11074084997) (lf 3506557) (lf 11074084997) (lf 11074084997)) (node (lf 6778298373) (lf 8412697176895033917484) (lf 6778298373) (lf 6778298373)) (node (lf 99740291233317385855918090) (lf 1130488178260787212) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315742821) (lf 7231916385199915925512) (lf 7315742821) (lf 7315742821))) (node (node (lf 1695879) (lf 1026926277217255488) (lf 1695879) (lf 1695879)) (node (lf 4228259887) (lf 9150611981338590085174) (lf 4228259887) (lf 4228259887)) (node (lf 1728707) (lf 16442900502) (lf 1728707) (lf 1728707)) (node (lf 136905775325369) (lf 7969714098252183502870) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12282159251) (lf 1117019160485757030) (lf 12282159251) (lf 12282159251)) (node (lf 136902151184537) (lf 8486484168583169130568) (lf 136902151184537) (lf 136902151184537)) (node (lf 14564270233) (lf 134702523793446) (lf 14564270233) (lf 14564270233)) (node (lf 3293463) (lf 122057602613296) (lf 3293463) (lf 3293463))) (node (node (lf 2080595991) (lf 954846692342661144) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 1008926171754922074) (lf 1613893) (lf 1613893)) (node (lf 15101321433) (lf 1130525565414785092) (lf 15101321433) (lf 15101321433)) (lf 3293515))) (node (node (node (lf 1630343) (lf 900803497418096664) (lf 1630343) (lf 1630343)) (node (lf 127005875364007) (lf 1035922480751755308) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758980293) (lf 1130512367516958732) (lf 13758980293) (lf 13758980293)) (node (lf 16040911023) (lf 111059801817096) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805715081) (lf 109960223342664) (lf 10805715081) (lf 10805715081)) (node (lf 16040452263) (lf 900825487046672448) (lf 16040452263) (lf 16040452263)) (node (lf 12544200349672429617172) (lf 1130514567479771162) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1720444884563640414) (lf 90170691190816) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10330573015638421438472) (lf 7379472332187444281368) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 69823350956063) (lf 109959619362888) (lf 69823350956063) (lf 69823350956063)) (node (lf 51133398278171) (lf 138001058709546) (lf 51133398278171) (lf 51133398278171)) (node (lf 3309863) (lf 14899675230) (lf 3309863) (lf 3309863))) (node (node (lf 8191210140627843104918) (lf 1035911485635477528) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111478853765) (lf 1117015861346893920) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369789603) (lf 1103512765085892696) (lf 15369789603) (lf 15369789603)) (lf 3473755)))) (node (node (node (node (lf 1106053) (lf 3359083) (lf 1106053) (lf 1106053)) (node (lf 15100813465) (lf 864785693569187884) (lf 15100813465) (lf 15100813465)) (node (lf 13893181639) (lf 1103472077786349576) (lf 13893181639) (lf 13893181639)) (node (lf 13208400242012121219142) (lf 7305577260705321746440) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 614411) (lf 900814492534374444) (lf 614411) (lf 614411)) (node (lf 90068884478223274941366282) (lf 900819988146356278) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714439) (lf 138001058529300) (lf 16040714439) (lf 16040714439)) (node (lf 2056419) (lf 82473304375316) (lf 2056419) (lf 2056419))) (node (node (lf 5704425491) (lf 1008926169741606919) (lf 5704425491) (lf 5704425491)) (node (lf 20669825044) (lf 981890280339488832) (lf 20669825044) (lf 20669825044)) (node (lf 14161600663) (lf 1130522264463933472) (lf 14161600663) (lf 14161600663)) (node (lf 3416479) (lf 12349374500) (lf 3416479) (lf 3416479))) (node (node (lf 6789122479188201341064) (lf 7822284261949826400280) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115691389089) (lf 1035940071595622476) (lf 106115691389089) (lf 106115691389089)) (node (lf 6510321741) (lf 1130522265537675312) (lf 6510321741) (lf 6510321741)) (lf 3408183))) (node (node (node (lf 1089541) (lf 3424633) (lf 1089541) (lf 1089541)) (node (lf 12013854883) (lf 8486421102795223040044) (lf 12013854883) (lf 12013854883)) (node (lf 119310502125705) (lf 1103492968507588616) (lf 119310502125705) (lf 119310502125705)) (node (lf 61030211084331) (lf 7969732104954111623176) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 647185) (lf 100062672109575) (lf 647185) (lf 647185)) (node (lf 11068532859376786243596) (lf 954863185017077814) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1728595) (lf 1130496975025029142) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 972878684514615316) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256524826167014998022) (lf 123154362876000) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 100617327796375) (lf 8486421118188385828936) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287234073) (lf 1130512369127571492) (lf 53332287234073) (lf 53332287234073)) (node (lf 3244303) (lf 7010555475006696325162) (lf 3244303) (lf 3244303))) (node (node (lf 10403094669) (lf 900803496814116888) (lf 10403094669) (lf 10403094669)) (node (lf 5570601027) (lf 1008922873220038740) (lf 5570601027) (lf 5570601027)) (node (lf 14967070927) (lf 2056376) (lf 14967070927) (lf 14967070927)) (lf 3547567))) (node (node (node (lf 13221601413) (lf 3408255) (lf 13221601413) (lf 13221601413)) (node (lf 125355869642914) (lf 981879285223211052) (lf 125355869642914) (lf 125355869642914)) (node (lf 120410416439491) (lf 1130493675819008012) (lf 120410416439491) (lf 120410416439491)) (node (lf 7315693613) (lf 891813890416492552) (lf 7315693613) (lf 7315693613))) (node (node (lf 7600842271574581133446) (lf 1116998268757737483) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449468971) (lf 1035927978309894198) (lf 7449468971) (lf 7449468971)) (node (lf 1744981) (lf 1130491477735243802) (lf 1744981) (lf 1744981)) (node (lf 9445854497302812229816) (lf 12349259798) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 18143619768341) (lf 126452293746699) (lf 18143619768341) (lf 18143619768341)) (node (lf 136351858475160) (lf 8412724213885960978504) (lf 136351858475160) (lf 136351858475160)) (node (lf 123709622493337) (lf 1130511269750145062) (lf 123709622493337) (lf 123709622493337)) (node (lf 3490073) (lf 972885284000301124) (lf 3490073) (lf 3490073))) (node (node (lf 6375596055) (lf 981868288764755992) (lf 6375596055) (lf 6375596055)) (node (lf 55531042086981) (lf 1035947768177016922) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345490593) (lf 1130522267014070342) (lf 141302345490593) (lf 141302345490593)) (lf 3277139))) (node (node (node (lf 40133852274697) (lf 981868290710913048) (lf 40133852274697) (lf 40133852274697)) (node (lf 1035927981531652230) (lf 7379562420672666271798) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 112713499443340) (lf 16442818572) (lf 112713499443340) (lf 112713499443340)) (node (lf 1958065) (lf 81373255860236) (lf 1958065) (lf 1958065))) (node (node (lf 1319057) (lf 109959619084299) (lf 1319057) (lf 1319057)) (node (lf 4362477613) (lf 8412634137495366893632) (lf 4362477613) (lf 4362477613)) (node (lf 119311307415701) (lf 1130534358689366042) (lf 119311307415701) (lf 119311307415701)) (node (lf 2105593) (lf 855785095008075808) (lf 2105593) (lf 2105593))) (node (node (lf 88520954929289) (lf 8412490000317058220056) (lf 88520954929289) (lf 88520954929289)) (node (lf 8523341855) (lf 8412670172889455689804) (lf 8523341855) (lf 8523341855)) (node (lf 50033349713947) (lf 1130514568553513002) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195179) (lf 108864402407486) (lf 3195179) (lf 3195179))) (node (node (lf 53328528744465) (lf 7084369473998944649260) (lf 53328528744465) (lf 53328528744465)) (node (lf 125907840311429) (lf 125352782151780) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876069) (lf 1130534363252768862) (lf 1876069) (lf 1876069)) (lf 3244383)))) (node (node (node (node (lf 1597573) (lf 3539307) (lf 1597573) (lf 1597573)) (node (lf 123708011454617) (lf 7822320301741961707564) (lf 123708011454617) (lf 123708011454617)) (node (lf 8486430125394151096454) (lf 1103475376321282056) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143526567) (lf 828744803935240200) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1663115) (lf 94565113888779) (lf 1663115) (lf 1663115)) (node (lf 95668988559498) (lf 8043699250522946633782) (lf 95668988559498) (lf 95668988559498)) (node (lf 15101190345) (lf 1103500665894404116) (lf 15101190345) (lf 15101190345)) (node (lf 1859763) (lf 87970862596116) (lf 1859763) (lf 1859763))) (node (node (lf 10182981044251920580612) (lf 1035947770123173978) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 65425170161703) (lf 9150593972437638709312) (lf 65425170161703) (lf 65425170161703)) (node (lf 1108007568621060246) (lf 1130534359092019232) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3383707) (lf 828759099599880230) (lf 3383707) (lf 3383707))) (node (node (lf 7969822190145161576584) (lf 8486367048604578218008) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 106115288670369) (lf 112158642618444) (lf 106115288670369) (lf 106115288670369)) (node (lf 69825498701915) (lf 1130534360165761072) (lf 69825498701915) (lf 69825498701915)) (lf 3391803))) (node (node (node (lf 4630585349) (lf 3539321) (lf 4630585349) (lf 4630585349)) (node (lf 8338730055520019054755) (lf 8043735273822407524396) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564270217) (lf 1130525561388253192) (lf 14564270217) (lf 14564270217)) (node (lf 61030076801099) (lf 7231871349203642138632) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1302673) (lf 1116992772206690358) (lf 1302673) (lf 1302673)) (node (lf 97318390243469) (lf 9150566945342316298294) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107586627) (lf 1130507970141470742) (lf 6107586627) (lf 6107586627)) (node (lf 2023655) (lf 108861583835156) (lf 2023655) (lf 2023655))) (node (node (lf 10256632915856606773254) (lf 123153758814219) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651925158) (lf 8043735289215570313288) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272277) (lf 1130525563267301412) (lf 15101272277) (lf 15101272277)) (node (lf 3178773) (lf 118758665027626) (lf 3178773) (lf 3178773))) (node (node (lf 10738679948) (lf 918817893981454360) (lf 10738679948) (lf 10738679948)) (node (lf 13624713411) (lf 9150621005030519259220) (lf 13624713411) (lf 13624713411)) (node (lf 53332690051161) (lf 1103500668712976446) (lf 53332690051161) (lf 53332690051161)) (lf 3227975))) (node (node (node (lf 1105927) (lf 83571943604235) (lf 1105927) (lf 1105927)) (node (lf 125355869642884) (lf 9150593961442522431532) (lf 125355869642884) (lf 125355869642884)) (node (lf 981896882577490058) (lf 1103478675124649996) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 61030076833871) (lf 7305793433487435923464) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 3288473613) (lf 954873081225707592) (lf 3288473613) (lf 3288473613)) (node (lf 11879702699) (lf 7527172407557188288576) (lf 11879702699) (lf 11879702699)) (node (lf 46734814781461) (lf 1130496975293464602) (lf 46734814781461) (lf 46734814781461)) (node (lf 893021) (lf 118757322850326) (lf 893021) (lf 893021))) (node (node (lf 48930482233367) (lf 136348770959466) (lf 48930482233367) (lf 48930482233367)) (node (lf 21072691242) (lf 1008916276150272072) (lf 21072691242) (lf 21072691242)) (node (lf 136904298930377) (lf 1130522264866586662) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326235) (lf 999907981276201030) (lf 3326235) (lf 3326235))) (node (node (lf 12819112095) (lf 8486511163792654336024) (lf 12819112095) (lf 12819112095)) (node (lf 117111478853827) (lf 119855224012890) (lf 117111478853827) (lf 117111478853827)) (node (lf 1859683) (lf 1130534361642156102) (lf 1859683) (lf 1859683)) (lf 3424597))) (node (node (node (lf 110510650499205) (lf 1026904286984699928) (lf 110510650499205) (lf 110510650499205)) (node (lf 3288653833) (lf 8265006136212335362102) (lf 3288653833) (lf 3288653833)) (node (lf 7449731147) (lf 1103466581033435156) (lf 7449731147) (lf 7449731147)) (node (lf 974931) (lf 91268860657676) (lf 974931) (lf 974931))) (node (node (lf 1812111379) (lf 1008918476045942860) (lf 1812111379) (lf 1812111379)) (node (lf 11879702701) (lf 8043735284817523802176) (lf 11879702701) (lf 11879702701)) (node (lf 1098995421161226388) (lf 1130494776672829472) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2105537) (lf 107762877497376) (lf 2105537) (lf 2105537))) (node (node (lf 119307280507017) (lf 774702707247513624) (lf 119307280507017) (lf 119307280507017)) (node (lf 106115691372703) (lf 8265123241897275113548) (lf 106115691372703) (lf 106115691372703)) (node (lf 12765561280206010400794) (lf 16443064362) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3375405) (lf 122058944790596) (lf 3375405) (lf 3375405))) (node (node (lf 10625756950164884619280) (lf 8043600165833586163756) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8412634141899923931268) (lf 1117019159881777254) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1603340847750594596) (lf 6493884492663606050824) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3408225)))) (node (node (node (node (lf 1597575) (lf 3342703) (lf 1597575) (lf 1597575)) (node (lf 2885984291) (lf 8486403088396713525292) (lf 2885984291) (lf 2885984291)) (node (lf 48933166964745) (lf 134702523547656) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407143297191) (lf 7305604282303086018568) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000834017446539126980612) (lf 94567329153068) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926672416811) (lf 9150503894947532996662) (lf 59926672416811) (lf 59926672416811)) (node (lf 1843405) (lf 1130534358286712852) (lf 1843405) (lf 1843405)) (node (lf 2007269) (lf 6494001592850987663380) (lf 2007269) (lf 2007269))) (node (node (lf 10268876933) (lf 1117012562409111559) (lf 10268876933) (lf 10268876933)) (node (lf 1396180759362191382) (lf 9150620994035402981440) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1777753) (lf 1103478676735262756) (lf 1777753) (lf 1777753)) (node (lf 3260681) (lf 12349390886) (lf 3260681) (lf 3260681))) (node (node (lf 6107127827) (lf 7527172385566955733016) (lf 6107127827) (lf 6107127827)) (node (lf 869299194036617376) (lf 8486484175180238897236) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 12913153249393756454942) (lf 138001998348358) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3277119))) (node (node (node (lf 4630683653) (lf 3391869) (lf 4630683653) (lf 4630683653)) (node (lf 368677) (lf 954857686116761644) (lf 368677) (lf 368677)) (node (lf 58829979623499) (lf 1130534357481406472) (lf 58829979623499) (lf 58829979623499)) (node (lf 13355938164705535475754) (lf 6494019600652427411464) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1433739) (lf 918839886160166976) (lf 1433739) (lf 1433739)) (node (lf 96768634421388) (lf 1008906379203444790) (lf 96768634421388) (lf 96768634421388)) (node (lf 14698586323) (lf 1130514567211335702) (lf 14698586323) (lf 14698586323)) (node (lf 206716307161176) (lf 130851816718356) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 100615985504407) (lf 1117018061242564708) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653868811560468630) (lf 954873079279550536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272265) (lf 1130534359360454692) (lf 15101272265) (lf 15101272265)) (node (lf 3162391) (lf 104465416306736) (lf 3162391) (lf 3162391))) (node (node (lf 2214846491) (lf 8412670144302153367576) (lf 2214846491) (lf 2214846491)) (node (lf 14161600707) (lf 1117009264277127252) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401457348696) (lf 16845881406) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3457353))) (node (node (node (lf 581639) (lf 774702707851493400) (lf 581639) (lf 581639)) (node (lf 6912663591) (lf 9150611975841031946284) (lf 6912663591) (lf 6912663591)) (node (lf 42336231399437) (lf 1103486371706159116) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503516619794991923246) (lf 7453376393276635529224) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9731940489) (lf 1026930675263766600) (lf 9731940489) (lf 9731940489)) (node (lf 11745452199) (lf 8412616123096857378880) (lf 11745452199) (lf 11745452199)) (node (lf 12544200349672429731908) (lf 138001058578458) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 17181917428) (lf 12349292570) (lf 17181917428) (lf 17181917428))) (node (node (lf 48929945329673) (lf 136347898544139) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362592311) (lf 1035937872572366920) (lf 4362592311) (lf 4362592311)) (node (lf 9150593986187708924056) (lf 1130534359494672422) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3277089) (lf 13557497930) (lf 3277089) (lf 3277089))) (node (node (lf 14966579355) (lf 1026904285038542872) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182403) (lf 1026943868799320160) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913024067) (lf 16443326538) (lf 6913024067) (lf 6913024067)) (lf 3277145))) (node (node (node (lf 7379382255801213173892) (lf 83569997447179) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 162730942447624) (lf 9150449851752004452406) (lf 162730942447624) (lf 162730942447624)) (node (lf 1695947) (lf 1103472078591655956) (lf 1695947) (lf 1695947)) (node (lf 2056437) (lf 107761535320076) (lf 2056437) (lf 2056437))) (node (node (lf 10134659219) (lf 981901273039798283) (lf 10134659219) (lf 10134659219)) (node (lf 11879686289) (lf 954868681233039424) (lf 11879686289) (lf 11879686289)) (node (lf 14564352151) (lf 134702523744288) (lf 14564352151) (lf 14564352151)) (node (lf 3219847) (lf 122056528871456) (lf 3219847) (lf 3219847))) (node (node (lf 119307817394325) (lf 7822239225953552613400) (lf 119307817394325) (lf 119307817394325)) (node (lf 864796144030826654) (lf 981896877409255500) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1126021967331868874) (lf 1103486374122078256) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3309873) (lf 118760544075846) (lf 3309873) (lf 3309873))) (node (node (lf 10625756967207516176400) (lf 819749698637578284) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 1630279) (lf 1103463281693196296) (lf 1630279) (lf 1630279)) (node (lf 125909316706469) (lf 8190984947447971807240) (lf 125909316706469) (lf 125909316706469)) (lf 3375461))))))
set_option maxRecDepth 524288 in
private def p40244 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x55407d87311fbe04b2878c2e520ca111c112809100ca033c13590ef8d1e1a1c876c4810c4143ae058872f0e061d0c09b50e981621ccc3bfc2f30e131c243bf50e7a1ce33ac0e78ca2a1cf071c0e58cc4a1c3022c0468cd68dff0894026824c888f111c37f50df90721cfa37fc2e507020c94873804321c9111e22382e50122436c0328df30d1e1a1c05b81bd03ca07840ee81d70dfe023416790df04d209ac19290e3008601f404081b5023200b42068620a1bf01946908ca919a233cc69b80dd08fa42ac0a6814f02aa3204608804b00f942ae02d90aaa1bb32d46d5805b08fa02c285bc2e500ca426e19282688dff0b940328269064a359a223c2e50122436c15c8df30daa0054013802b213e439c05b80cb037a07940eb80ad08b206d422d844703c2437a223c027213e086c00a82e521b60ae4032808d059e438402d90dd0dfe336c6c88d8b01f611f42b68639088e42dc0d0475590361d5237fc27905361bfc6d1909b18611bfe167808d0daa11dc31c8a4b051e1dbc37f872d01620374667856d1a2143766908cd119e634dc69980fb01ba4372873c2e500ca1b6c1be8381064a41941d3820d00fa439669290e39afa09e461050e185ca436c15c90e107020c941988cb4a1c3009c84f802b0daa032c0f281e108b232c46548ca3197e331414d86390ada292a86fd0df195d419636d80b701c24192696cd2d1822107469750df99f2358c66b8d751ade0374164808b01f6437623e856d0009436e1168296a1b3182420550d7870607d286ac38d21a70c941bc50d187060c4c1bc50cf838e04b2866c2e50675432e13b8d96a193018403e50c783ba06da862c83b0ea1430e2b681a0a18305340fa50bf85760afc04a82e1217542f615f90bb844e0a5a3e2c72f0e061edc202470790761cb2002c1a10ea21d5437f87070e5a1f140588005088542e60eb82db07260df285bc75510361f1285ac6fb0eb207da859c0fb00b6429a833c6db20cd41fe1be80cf070611c40fa80b120fe1d62858c6930d0e018c032833b20e942be05b8302a15b075c1c7837ca15703ec854c0b1214f1cbc852c70321471d0c09750a184ee357a84fc1dd2099427607f814aa137060403e50998e8a206c3b250978e7e20e438c50958eb61ce641d8738a12710b42895091909a208a12bc09504ad423e23484549fab025c7ea508d8e121d9a845cfe30a3942260c39087808601f2408c8411021420636a908084af0b84149424f849e005412b5085864e0e3c1bc50838126420608281a8a0ff20e4395507d8b6641ee2da81faa0f31b5423c847520ef375c7f18de2a0eb030c0628380a0e7150c28b5071830206d2837c0b701720e02836c06505ca41ae112826881070184041506980ca0b94112826aa0cf02e40749065874e0df2831c68f0cfe011c0248604a0c31a94374905f9f361afa82ec067076a411a82dc01720b300ac126505780923ee282ac0df0101414e35586e920a3212c38b883d907a1b62827c0e700f9413636a904b812606a2824cfbb0a313e763528f9ca08f1a443438417091a145a1bdc6910d0e14621bcc37b01920de2822c2e90cd2410e065837ca0831aec1a08143060a0ce23c9c6a107c213c238ac7150f2540268048794a07f1a8429d86ce845f08bc118869aa07b138481dc7db0d861c4e3898834a073050c19d470f8db21c3c41f50378d4e1afa81ac6a50dd540ce2c385be9ffb3ff43ca5031905a40be42087828e2320bc38887a9070d40b6182802ca0571ad434e86f306861b3a387c70f20531fdc2df50278d3a1bbc36550258d3a0d1437786cea04708ac01650218e2e1e9280fc6ad0dd540760f88388a0371c5c3d28388a0330e2418e90178f4a1e36426878ca02b16fc3ea88410fed404e1059011824206d2807c6a1097a14f409084f2a01b1e141c487110f51402e4259009909a1e02803c30d1faf1b647eb8784a00b104c1e250038de63fea800c25f0635209e413867a8faf20c43eb474f8e261d3a7ffc7d30fc321343f04ffd909a20aa7fdc69d0d953fe6388879106393fde41887849feb0e947f9c30105f2033a7f8c68f0d021b7a7f7c5bf1fdb20bc41887f89fd71a7c3004fe98d5a0d9418d4fe7802600a41fa4fe580c203a403e4fe3812e121c1de84589fc30184073817b00fd3f7e40d87449fbb07642d94fdb8182031c0164fd98db2200c7ebc831108508ae114822b0d35145635b851500ce121c20b4fd5891211627e9c6b30d953f460c5855e9f9f018407781891f9b10dc03f4fcb8922033a7e4c6890d2a145a7e3c0e700c23f160c3807c9f87039c0308189086a01fa369c69d0da53f0603080e90101146e28d868b0a29172e2e586de9f7f30c42b68c369f7b145c28a86b71f753ebe04b83b71f5d3eee2408067084a0ed420b4fb980c203ac21980809f6f07642e68fb5890616ca7d9c061090210b420b4fb180c203ac219807e9f5f119c23f84509f5b1b641c3883f10821e9a7d5c6910d061b7a7d4c58b087e19242b886d90fc23e9e426883c9f4b1b042fb8fa3905a200642088008b3b162c32882ab0db21de441088448af316742bc84770dcd3e862c5843f0aed3e7e24b84a7019d3e7636086e91f3720ac7ccc84d10953e5e34a868b0c4e188417382689f2b14b43624f938d521b0a261c4c1098600b27c8c35f06ad3e3e11682df04e1) (ReplayFast.packedGroup 6 0x145a458c95906d622c28eecad123b70c343c587af106e471a8ecc6db02f606041d151d7930e0dac4f550f5816e030c87a51d58cde33ba8e9c6db0cde0e928e8c66f1995473e208851ca07b12c4295858920791c4e38987daa39b0b648354fed9fda17028e5c27919a146f606480b703a646f418151c9871a0de24a9c9530cfe1a3c1ac8795109a1e0418582390486180c56251c78d4a1b024a9c953047245028e2d0b9213e06b40138013217e09328e1d0a50ee1470604986d50352009c0098101049a46f615b81baa0e721043f14953a3821ab48e183590f2a1e643ce884d10621ebc3c0879110aa0c2c18e831b048609d409491bd12a62fb43759073069e366c610906f20c601f28ded01f0cfe1a3c30185930daa1a1c3488bc90b2e46f45ed51c38d5a1b0441688410f2e46228e0c3590f2a21343c0867f0d1e0c2c8dfc2390486180c5f7507397f21b545ea86870d22164c2cb907317c946f62a08516a377164c28b51b9851e04b487c8770a36f0bb48dac6530ce5406e80d8794a36720c441751b18e6602c28d7cce1210232da8d6c53b06a546ae85c90bea35345b40dd51a7996a46968408cde8fab21043ea51a38a8617528d0c14f0619467e14b8d68a33b0e0c8ca519b94d60d8c5075199871a337a8cbca6b06d627f28cad19506be0dac592519595a60d8c53e5021870e40843ca51939b6a11dc6e0518f8126463a8c8c1dd0701463e14a8293004e0324826518d85060e5c0d6913118b20a84690508183b642028c5c031006631840d78c92a3130dac1ac518782aa054463e81ad18814616426884b2069460e66b863919cd42168428daea0cf02dc073906682df039c0b7807ca30305bc8aa4fbf9f7e30228bfc6d51f6d45de24280cea2d70b0c1628d40a1bb12442d9508980b635d486e81cf026d42168429089064a3572844d08505da45348b5917705d242b48bc913504ae438436a907506f20e041c181e522fe32b46a090891ab2016c16190e9228711e423a9142a2ff09a400a822522aa30ec8bec2791a7545ee30f851ca2f307841938380a2ef0bb48a682e903ba427c1c0802700260c948aa8c15049a346613c8d18a2eb040484f516b85da42148a682e9215a45cc0ee81b503020bb48a6916b04f230ea8b5cd5d05d245cc061832504d2089469d5085a2660ba4856916b210a06048b981dd036942168b5913305d242b4842515580c245528b9c38106820df28b7c06303c245ba8b8cd0b038232fa8b7c3270295413e0c3904ea26b44d465181bf1949455e0de8cf9037e070466b9081195d1c1e14780b10e0e1dba899c2ed226544c68ab913118a945b606f807ca0ab11ec23b847100c2319c88a8c69085a010c82a516b84ee30ea8b4c6d51ade3f8c6b651678daa1154633845b006202728b2c2210c16098a8b1c8290ec5458607d90eaa2bf32bc6448c1922bb0544096515b81b6035c5fe515984e609dc6085157854e0a7468e508580c242148aac0eb00f942160098043213e06da37dc06303c20c9c842837920de0e041c182e10df6037406b91391896010c8a9c17500f91bee84090e10df5453e3ae871d90521c7237dd08100c61bec8a7814a8df705340ba91530df61d640fa82771819454e02e82c90e5602c423b847b04ee454636a8c311fc630b28a7c0ff0369422606880dd01b633dc60a8061211145362238d5ca2970c4c875514980b604ba8a3c15503e9451636a847708f6450e6a98fe31aa143ae02d90eaa113036c06b8c15211231428a0c30b20120d6289fc84d0f2944f607785d3043144ee065838098cf1b5404b8fe308aa11a4633513981ba036c6065137861640c681886c0a26b07040e38ccea2671b6c33951318536313a7f0c0451fc144be3c1830aa25b1a4c34381d7215a0cec1c0512b9aa6182c6e5512990761c8a893c6d519aa339c3058fe319c93e9e33d86d91f4e208a892d0510dd51c5e38b884b0dd542462fb867b21221ffa88cc42d2231448e41d876ea24308541d3511f837e4476058809d22371cac41c8720a233018c88b807f02de05ac0da5117808601140dc508f88fe423a88ac47708f6372a386c7bd01621c3439a47038e06444e39780b0a22320a43db510f8ece1fcc3dd510d80ba017c6a8510b84360a5a884cd89220f182c882508f81221b5484751058762102a881c027052d44061708296a1ff06b467e50fd8daa11dc23d90f39b163f8c6c4509b8c720ec42b68448a103024c8404c5d9fc63742223c447217e095c84d8c5d1acd439636a847d1f6e35d286ec0f301f6427c66b4c5d9be6111c84d82e500ca1b6c04690fd18ba0e9c1bc837d06260cc405b81bd03ca077465a8d0121ba43cc0a6814f00fa01146474c5da1fa37cc223909b217e0b940eb837d07020c4c1988c5d196a019487281c701f6016c06b829d059e023487f80ef019e11c487550ff812e226431c8da2a1cb019466f904d0026009c106821100fa093487250fd888e426c6be50f5808a01f2878c47f019d426e1728325215a431c1c0444785ca019422382252136111c1728df30db6419487881bd03ca07840ee81d7074e0de418990f4a1f743dc05850f990521d0a87ac09121b643846be90f5009a019403e814d21bb0b2465a8d0119be016c07d80dd025a437487bc74310521cba87ad0e1196a43ce610805b0592036c6808cdf21ba)) (q (ReplayFast.packedGroup 6 0x3243fc68f0cfe180a3cac8c906b60d64166828f03861dbc41d875b03e91e16676908103f20c4c652838b01ea23241ad835924120b348dc476b83f21dcc67680690f420d141a09081164a2fe43b58785061a0c2c086827903220e2c28f87ad0d8a1ebc41b47858ed607e467680690ee61e841a08b25068a2fe462090810f161e043c287af109a20c441b87950f520d6c1c5828305da0bbc362919b0a3e0aec0d781908ed707e467680690ee61e841a08b2518824204349868710fe0cfc12c83850ed619fc34791be988345041ac8279204121fe1ae832503ba45048b9827904ea0b6c6a247a1a1021a4c343818f22ea0ce23b9c05919da420404981f906261b54349868718820e0c3b980c9019606f40ee81df067e436c43f806d23c62f5c4ad91f102aa46bc6628caf059a0dcc3d087f30e661d84058859503f547c602c80931a0a344467c82cd06e61e843f987330e5202c423a847922ce342a8f1d08103ba077c06580c90d0e1a448f18d051a221b948bd8d16a3c742040ee81df01960324343869102aa46bc66286e5199645ee8bd866890ff33b43b981df03ba07e462091fb06860e0c84089eb13d221fc8f191f9235d478e4f591e301ea476a8f1c1f90626480a43fc9eb1a0a47c4688477383f231048fd83430706016467683130daa41340798101230e27ac43f89cf13d2478c9018c7d24121dcc0965209839e073481a8359240f213c902c8410f2d1dce019873f0e8a20e440d87370ee6045c2c491c7105a210441f87830f2e1b64185835906b60a8c11d836d051d480e02c80d9038207d40969201a1f21d728f1cc4123f633b48c3887f13d6420436d8ca501b2478c65883a504f20d748a051e399da4204652809303f20e0c3498687071a470419f91af19520b640e1836d047608fc86d81f5195e478c3af5187a09a04040dd80992102461a8fdcced210207e43498687067245d40dd809923f6461e8c38c7523ff056c65251fb8d261a1c676908103f20ce433f835d0db627ac1ac8795109a20ac8e386cd13d1310667691fb188226648fe838704f2474a8fec7a710821e5c1ac51fba10234540aa8cc8a3eb10b428c51bb8d0e1a448dd51eb99a247a607182b70605478e40d8773051d477685c8cdaa3af46cc3d451d393d62664831c363228131064f583631331254e11682df052d22c666a827719b522be20e8ce283f3478c45881e9036a1b6c4a9919506ba22c40f483a50746478c62091f50376026407181f9115e475c8319187180122be569834723b907e68e981df209a03cc36a8953116247d462088af233a070c0a7812d0e7e20e43ac81f90b6a3ed28e9c95323c622c48fa8c412102465436d835d03d20e8c343869123a632640a791e9130e47ac8fbc18d0a2d474e36a8ab515a607a48ca835d0d0e1a443728597157e145c8e98543193e053c8eb51f598822b4c84081e9232a0d748fa91f703be47e666286e523a6332a8fbc6db232a0d740f491c1074947d684086db232a0d741d28ca9047e0bf44fe51f3a1023322620d081188233228f7c2d904d1465e36090a58db220b4420883e9a1f07d463cd0a50eb9310618a86db232a0d740f483a505da31048cb823f0ed70c2c3c3827b90421dac13d4c4185fa4652459c8210ed522c64a988b1232a0d7436d88b306d631041d28ccf2102329418a8cf7239a33cc11f82fd14d531068f18953116246546878c792102074c82681ad18ea009c6208315191e32141cb826905be322c8f78c889a1f254c45891951a1e42040e9904d035a009c009820d042201f48eb91f3072e30840a891a6a3e733240a8831517fa307460a826905be30648f7c2bb053a465a687c95306d6478c8ca867f0d22337c10691ef177a343c27951ef92a64654106811323ad343e29d834e82e71a1c348851d02e6144a459c953232a343c10688b30daa2ad456991e312a622c48ca91ef18f2074c8268027042a323c55f83970b2e322c64c82770b6632140668268a3df254c8eb88b3116246540a891a7072e33b436a8ab515a642040e9904d1962009c13b8215195a2afc1348597019a16cc66248b3a3de254c569836f06da1b5455a88b3232a302484081d3209a06b460280f317fa085455f8597184230dc1cb85b3183a11c406b90eaa3df478c4a9919501ce0834831c8b10cfe1a448eb807d008e012483184f7158a2aac12181131901343e8f18953116246541ae86db07460e946678c7d210232948f48c0d01d2343c03e91ed808606ea687cc7d0cfe1a441a3818d15a213cc6878aab09ba149c6838433151d47a607a8953232a1b6c1ae83a315a60dbc1b688b3115e478c0348151130e04b41a381910e8a2b4428f881b0d4a1b0c3b9882d10821e0c3cb830b06b608ec11f828ea3c7254c458919506ba33b40499081035e040482681ab0192032c0ef91e323ae43d48f491ed02aa01cc68891ef15a647c637291d31a2d47be45886870d220dac18a8b6719ee1474208826ea3db1b6c8ca835d074a2ff48f58315182a473486d8c1118320af41509196a3d730dc8ca835d15a61b948e98c3ea3d3479466186870d22331460280730a3a47a41b586e5151e332c2088668a3d310ac5b351e790361cc28f2d1e5194a058460251e582b2055c6064cc39986343c0aa8c34a3c7465436d835d07461a1c34881850a2d478634391df8d22) (q (ReplayFast.packedGroup 6 0x2c439588390e42026c14c82a1243633ca142c76520f247cc0ee81bd00b20a14000918b025a0b3487d476583a601a406c913901a61d9467e428583a601a414290d703ba0a1490581bd00b24824058520b859a0b0c6c0428583be077484081bd0196032402c86870d220a143b2920901620b34167917b1b81482683c91f3037a0164904872e98fb312c0d78c7c8ecb066c11d81d301b2312c847920b1a150a1685b819b0476074c0de80590132034c90c8299050a0a84058872b10721d643b2921b844a0dbc126521981a641e48f981bd00b2026c392920990521d0c09a4c99a16e41e48f981d303be07740de80b7019201646dd8d111aea03640aa808d059a4864058872b0e5e20e441487210eb21d0c904812d07060e1400080f51b22326418181af0532026c6365219a16e077c6ba808d23e6074c6888155019602f436a92171bba3f8c22c8dd1076e11ec6e38def006e10748478c6d0cde1e0c14e8d90a42f032c064847308ee37446f7920f8c3e19a283cd07903be37b283cd0790caf195c6ae5143806200cc62881af1909436636a9142a0f3032c06490d91a7711f423c90791a7619a286cc1dd1b7e42dc86c8d78a3ff0b546bd50d9a1b21edc414872f033608ec0e981bd00b201a404682cd0162036489c8cfd23fe482e31c920aa3f742dc8358d1ca1b347ec8ff42718196032406180bd0daa36d47f184591b6600ac1d490d904e147fe18980cb0192030c05e86d504d200ac22c8de0a3f742dc0cd823b23f618e46bc506b8192030c83551fb86260324061805904de18248828df31a77187c6ea4ca9883a101a63ac60904d5311605582bc8caf066c11d81d303be077484081bd0192016432b8ca5196e331406c82d123f634ec8ff8c7501623114395803110721c8413a8ca9204232bc143809a9a77420432b82771961195e0e980691a76195c86bc0d9227233f232bcd3b21ae066c11d81d303be06f406580c900b209dc13a8cfd1a42195c40d920ea42b11f483c520b8cde345a69dc0c903a609d490590d7033608ec0ef81bd0196016469d86571036074c9078d14a4271b541b18ab8a423342c7f18d08a41f1d140de805902aa04d269dcd3b204235e2906ccf9204233ca905c0d91a2948260de9146a3a3195c40d875f03e9435e0ee90d7062a36fa86bc1dd2102435c13b91bca1af42040ef8cc523f6077465b82d103a6329406c819b047606f406580c9017a016436a91ff01621cac41c872118ea3114018809d0136116c14c8455231e32fc657863923a131d684081df198a47ec0ee8cb705a2074c65280d9037a016406491ff01621cac41c8759035e31d40ad827521ad47fe0468089195e43bc62251fb8daa11d423c8cbf1fc632f28decd81062a32c286bc1d3210206f46548ca521ae46f23b2c1bd016e032415e8cf321ae0c0a32bc2cb0442023439887650162098c30486570cd241e46f751f985b646428f8d0f90ea534866908d632177025485d51e3a3a633ba810c2272041474e1aa8d7aa37f11646c551b9849e094c8c6c227057544be16b8d40a23703fc8b747bd8f461ef2877c09105660a4a876d11b0161438e02682b5044e093286dcd6306aa360285bc09512a5408604a82b10529330e0a891fe991f0c941d24c8185fa0aea620c225216d25668f28cc2919303ec44bc1552405212e0be83528f07016406987828f4305446474783813601d438ec71d0e491dce07d812c84f703b413d476b80ca47322bcc1dd06db0b6c1be427b83a6413400d80272102024c349868721721dcc19f423b8ed609ec0fc8ced04760db42bc87a10fc61e0a3d0d08101261a4c34381d3209a06b400d91ab067e254c15d80ed0ee70b64067826b0d871994877427b8ed633b4049827b03a641340d68027105d09ee11d8ced21021dac1b6809303f201a434986870ee61e0c3d086a510960cfc12c8953057a0ae40d782ed0322147c361827b1065212e0ee917305c20b6c15c476b86da08ec3b587e3a38e1e5e4168785908244ba3b8c2d9060602dc071876fa09a04040dd476b8ed608ec6928ced210208ec3b58ca90f0606ac640815106da07e43b78345041a1dc23b7cced231e34744b9918d23a51dae67681f906de09342bcd0810d261a1c0138225213e0cfa25bc2ef07150dbe04986d50026014402681a903a606ea1b6cced0ed6074c8268027035a256411d9081012607e41b68a6b0d261a3c343914106ba0cfc4a982bb01da0b64067826b0cca43b21b6c1d3209a004c01381ab035a420434986870532463c1269131195232046908151217203b44f58339067e0d0416c8302847733b4049823904761dac0e9904d035a009c417823f14d508ee4648579047e33b4049823903a606b48268027105e1b5403481f921021e1446491c710562134425882d10821f8c3cb86a5006a0164525889704761dbc1ac835b141e0dbc1b6828f068212dc0368972919308e46769081012607e4034878303a641340d680270f0a08fc4178a6b14d21dbc1a18a0e905f0afc15e879585ae0a5a3c2c6930d0e0ce485c90e28f071dac0fc877319da01a43d0834506821dc6591876f86c631022bcc1f919da01a43b987a10ed6471c41788310f5220b442087970f0608fc11d82790682053402c830d0f0a03643ca84b986c60e1a25bc7710ede20a441d87010e5a02c42bc84b70972) (ReplayFast.packedGroup 6 0x2326000828522fa36bc8358329064a079a000cd5d000209dc3378d9480d71b5423a84791b6a3f8c6d940018002078403586578cae0b4c16a8d4a8caf357c1688dc080d700040f080c9017a01ac6af8dc10cae35ec14b822704ea34fa32bc28506aa33ba035c00103c2195c142806b1ab236ec67588c91a430d546ba4c5d98ba3772654cca91b8d232606480bd052e089c13a8d3680d7435c00081d503c206f402c86d50db611f48ea83a500d647ac04580b10e5e20a43db88c91a4233dc6a58d531a8a1b948f94d21819209dc13a8d20a3e70e142b68b0ea3d70a14458406ba3aa0a1403588b0a3ab11f486b8285037a032c05e80590daa475411d8cd523d6438466b9183016218e47f184590e5e449c67283a9076e20a467187b7195147ae1428cd1a04209d466851d588fa435c0de8059011602c439788290f6e01ac464873110361fc439588390e4200040f080c9017a47ac37291d50ada35bc14990ef053241e463451eb8116032405e8d69052643bc14c907918c147560de85a2a3a31b942b685a2a37f1b546b48d6f0dca15b45e948c98196032405e80590daa10ec22c802b07520edc14b8d6b1a82467c8b4406b88fa435c0de8059011602c439788290f6e1cb441d87c30ea21cac41c8721000207540f080cb017a1b544648fe308aa116422d83a9076e423c8df91d100d6459a8e8c08b1a9e314401b809c80d7022c02c860b080e01ac20e911f18c946fe02c8cf71a12341c8cfc60b19512326045847d037a0d546da856d0c7223228c5c3551a09435e00081d503c20a1406480d901b6034c6678d0519fa312c8778cc986aa33e2000c00119912326224800b0341195e00081e31991165636a847708f64842000c0010cae165446481290d261a1c1ae833f21ad436614c8292a1af0a14676827504ee435c67e83552419435e13a8277062a07646f680c906aa348486b839718f22a042cb820514ed435e6b390211a4942ce31c8d689a5b07640f28d048b2b1654464c001025203246df912d1a29209642088250cf5165632b800102521a4c343835d067e16546f681d91a2922ee67581d9199d16568ce831524260b441c1859506c622ec2c98129050a06f402c86d50d0e1a4428e8fe319ce11d421f8aa1119202c4875872f001220a43b182631a5a18247dd846e91931b547f182850192036c0698cdb188e43bc8c191d48b2b0d7409482850b26079c90981bd0d0e1a4404580fb06c60804102898b1586165487585170a3a01bc2158a928caf0004094828501921b5434986870d22335467b912d03b20cfc6a58d591192195c845c35f242523260008cf703b2356486c80c9025244b46a586930d0e0cfc1428cd5011606f406580bd00b21b544648d41052e0a4c015829908b2354c2b68c7905fa351406d82c721d131e636a8a7506d62c3a464c00119ee0324094912d1a960a141aa8cd48caf15b48458d52800331e432b8d5d03ca036414281bd019602f402c86d5119242cc86b875d0ebe20a440d87010e861cc4000827704ba096c66d8d91011603ec058800d08ea0ea48df400182aa06f402c8001025d435e0aa80d9037a07d2859c8c9062607948e48dab216609d469250b3850a337c045815501b206f406580bd00b240846b381f521660b2c3af80b1103611d423c872722ce368a464c1e502aa036414281bd0196032402c8277119208ec13a8cdb19a240848e88cd698f331e432b815521ae0a14676517b85fa0e9286bc0fb240531e632b8c791a96435c628828519aa032405e83551a820a5c87782271a32351286bc28519aa022c32b815501b206f406480bd03ea1d7c1aa881b1a821c9c149829920f131e6142815501b206f402c831519c203ec68746578706195c63c90d69a77032405e821b0442467a63cc28506260de418a8ce101f6055406c81bd00b234ec63c81f69a7707a414281b706260de418a8ce101f604a40f38155037a032c05b80590b6a04bc39f88390e3234ec20c918b1b7214046d9841d22f5462e20c85b5019602dc210917b895a11b46d84d3b83d20a140db831306f20c54670812903ce164c0aa80d900b201d401a82771a7646f286bc3830cae0c4c1bc835f1a9541e6018809a9987182433447539af6408469f4657870607a414281b70cae34b404581e9050a06dc02c8155037a34b43b9827504ee1d0c414875301f6032466181a10ada34ec6908d910506079486d4d3b819243bc8f48d371a3a07941aa8d289a5b0a14064827704ea34ea661c155037a0164661881b0e8a04d2661c1e902aa036438f8d2d198534ee8f58cda9a5b07a414281b7211e00d40648d3304ee34b2661c285036e06d4064805900d201d413b8275198634cc696d1e91b15330e02580cb017a1b547f1845508b211ac69680ab20b1195e0f48285036e055406c8129037a016466a808b01f61dcc3a28743103620a439887530342195c8478d528caf022c0de86930d0e15b46ac81e5067e352c8ce8361088202c2142c2850cad326604d8c50850b077c84080cb019242dc64c8c7d1a760a1263ec6d50d0e1a44046808f0ecb422c6b74285a16e074c0ef81dd210206f402c82851ad233e406c8c7d0eca02c263ed0b701960324343869105aa45ec6bd4765a3e6074c85b8cf902aa4822142d1f303a6077484081bd00b21d941428cc302aa341463e82cd0062)))) (q (q (ReplayFast.packedGroup 6 0x1dcc14290b721c206f402c80b11b8243540f08df3050a000485b90e1037a0164058872d10761f0c3b986d5244a48ac7f19221001603ec9068cbea44334041428001216e43840de805901621cbc4148743244148ae3b28d9ea44b000485b8d669b831cb441d87c30ea243840de80cb016e1b540d0800b21a20d546d98dc11fc648346da50d18e62206c3f8872d10761f0c6b48d6d22d233e46ba8d7b08861b9422d85a10b6a16ec6b9842b09591cd639a80b08ee71d9400090b70ee6075c0ec8d2d06aa31923b9c7650002032c06486d50ee6079491190d1244a48747f1920f24530d548c95227999611dc65f521d83ca1d9400090b72439489685b8d6d241e486a911d223059a0b3c6d9920f1b81488e85b8d691ada483c65450d1850a000485b90e1037a0164058877323fe1cbc414874303ca164c0de819f06aa434468251ff8e5e20a43a1872b10721d640f28001216e35a48ff8cf8a43b35b41aa8db2a43745a423b8d7aa13732a491147738eca09c41428001216e43840de805918ca41dc84d81e7243637cc16780b10e561cbc41c88290eb21d0c90e8cc50ee6344290ec001216e1d9463282852136486c6f982cf04e241dc87081bd0daa15b49128fe31a16487465f52258eca0a1400090b721c206f46848cbd243b0554855521b84e2000414281e721aa1d9406580c9241e367a84dc0010eca42dc63281e106aa34b283bc6d50cde48546e89217241141ae36a90769a5b1b546d98dbb1fc615b46da4c65a2d215b46ba4765850a000485b90e1037a01646ea906b0eca33bc66b921b059e02c23b2cc650ec932ee07d8cae98cb426c90e4765a13631948358dd5050a000485b90e1037a016465d8765016248948b04765a13631941388285000242dc87081bd0e5a20ec3a881a101f61d9465b4cbba13631948358dd5050a000485b90e1037a01640cf8cbb016234b4912c1e5244735a41678dc09a5b000485b81bd019602f402c86d51be60b3c67c8caf1aea15b46838d6f0e8a116440d83a9076e1ee4202841d1ad532ee63281bd0e5e20a43a18cbb0b26079469690d19a0e45f265dc72f10521d0c39588390eb2426c1388001050a06f402c81e721aa340465d877382aa07d486887729977426c83580010196032406180bd0daa33142b68cbf08b231d41db8cbaa13731948358dd5050a000485b90e1037a016409481e122fa35a46e082cf01621cb441d87c32446426c6da5223850a000485b90e120d606f402c8c651baa37046b482cf0162032c06480c3017a1b5422c8c75076e36c2910cd071969487e37285a2a43b07648b0521ba0d6375400082850196032406180bd0daa484c22c8c75076e338a90cc45b08a947ee0a8812e9a0f01640aa812e98cb0a1400090b721c241ac0de80591baa32a4058873110361fc439788290e861cac41c875918ca484c90c8d7b1ade47ec67c91ff1a0d48666ea8c6506aa484e00090b7050a484611d918319dd483631c8448a3ff0a1400090b719ae06f402c81e3195e05543b9835f03e947ee0de81d91a0f47446ba4ca9859a47fa632d06b1baa0a1400090b721c206f406580c9018602f402c86d50876115422c8467211e116c6328d7b1ad60b5463a80b098cb00ac8358285000242dc87081bd0192030c02c82cd016232a463a8ce318ca00c48e5911f03aa341a8e5c59322c30ffc872c6870d22147263ac72f10521edc1d4802b00b2107463a840699530a1400090b721c241ac0de8059059a02c439788290f6e032406190e503b231d465450e5850a06da861c31304d141ae6ea847b1be5375633782709a2b11646b748bba1aa36aa3b2d0d5196909c61388d948dff0ffc343869103aa076428e4271850a000485b90e1037a032c06480bd00b21b5413886690c12187c3b282c70dfe076445d80b10e5e20a43db8dd5220a378420583a908b122ee6ea84791bd91bfe37f8d148ecb1bfc68a81d71b7d09c637f8285000242dc87081bd00b2111c69b8271000242dc37f8285218622ec3b28cc9199d22ee23b90e48ecb076437f8001216e430c14287650dca348445d4765850a000485b90e1088e34dc0de805901621cc440d879f0eca0dcc189906b04f247ea835c28500020d5483591caa1870a1400090b723c51d9600090b7088e34dc37f828500b2430c8f18059050a000437f8447216e34dc86190e1037a032c05e86d522c21d9431c90e501621cbc41487b706aa339c7f1845919ca22be1d483b7115e1012654c0cb017a016436a8ddd1fc611646e883a9076e32a2872c6d50b2a11f4906431986323e9a3b2d0e1037a1b54343869119f2335c87281d503b202c46ba873110361fc48e88764a2c343840de8ced233a0c4c1aa8cf921ca07548b08caea41b11ec0ec8c5ca4133f8c6ee50c3a16e43840de82719a5a34146708dbb03aa01ac65b80b101f61cb441d8751218606f403580b10e5e20a43db914b04e11bfe36d86ff0ce547ce0aa8772a22b44546eb84731bc545f66dd81e3196d31c604c81b691931cac05846ff919247cc14e8299000245f437f8c70a407423c6da51f38002475685b8d789193000485b8d79000242dc8ea82bb211e032c06486690c3e07a414290e1037a016416188c903ca36fc8f5838519ca339c23990e8a3d70d546df51d5800242dc14290851b7e33b486bc3551af134de90582c71ad1) (q (ReplayFast.packedGroup 6 0x353e02c84048ea735ec04a89531abe09d43a942858392022c02c8491211242dc173920f1ada41dc6a787b710521cbc14280b0a1130004248866f00d647fa83bcd2d04e235b2696c3ff08e634b26eac2c705a235126e3c8bb195d01ae171806a9a9f1b5400084910b6601646a783b108161014304841f0cd20b8c6e0c5c71ae5353e1ff8d2d84e235ba45dc0fb062a43aa381c703117531b6696808b039231b2696c0d320ed31b66f782cf0daa3f8c6e8847b012e0164058872b10721c846a78d91211e11fc6968c6c9a9f1b547f18d4f1bde374423d82cf00b202c439788290f6e37046f78dd108f601646ac860b0811353e36a8fe31ba210747d78dc6803300646f64d1585ae43ba45dcd591176111a381c70300020b6c901837c8e0709dc6c840a18c16102a00cc01900023454050870306aa353c0698dd505ca09442234d4f8142006468a870306aa37cc1678097242a072c04580590daa02c439588390e4242242238d811a9e3752696c29d1a59422668a87031b8300046b5c2d904a1353e14e847f1a5b486490e47038142345438183551a5a034c6ea82db219534b600c8d1501421c0c1aa8df3012e1b540668459076e0ea41608fe3242a072c045805901621cbc41487b71a5a0b6c6b58d4f0c164532696c0191be601646968d4b233e36c26b5cd5118eb09dc6c44251812e1b5412847039a2a0004144c47f0511094623f80f1223e1162050c6d51a2a3f8c00086870d22028412890b71ad20b941c083310a39094605082510e060b8416b8d4b04ee3602381c2511a2a1b5404b922484a3028468a8019242a072c04580591af635046b482d318ea43c4381825098eb02846b482db23fd09463a1800107020c4c8448caf22f2359a050cd15012e006490a81cb0116016436a8c75019a0b0422a845908b600ac00b83a9076e028485b82d918ca35ac6b18037083a036c6e080b101321cac15d88390e421ec404f83d3226217bc12840a19a2a025c36a8c75019a116401582c124260b5c14a80a12197423c6c240a18532006468a92150396432c372908f01160164058872b10721c8404b86d508aa116c050916718a2182c33150cba196357a909d21301a6370263acd15012e006490a81cb0116016436a90f12452019485b8c65195202c47d7847f1ad631d422c50f1812e000406880d31b820a5c00e90f0a4531b5468a80972426489614b802b244311fc22c521d8062027a909c019242a022c0e5835d0cae0164058872b10721c8436a8d15012e370423f803124320272331c0b10e661fcc40e86628b47036406d85a31a15067e04b848b0daa067a901c38d1b55353e02c84790e06353a6c2c0db01a631626a7c0590f6e101c20e8d4f04ee36128ffcd630fdf09dc6a047739b161d9613b8d5285131b5414445a3a172362a144c097033f116400f819e80d7025414b801d00d5067e36a80970fde1152035c09505260a5c06782270ec900660cf828900d6006406282e90ee636ea00cccc5000200646dd838106fa0c4c1c188971a2242b46d5401986aa1dcc6ba801d00320a5a035c19d011601642d191ff05820b7417482e31baa35a40358d8101a600c414e90ed013547fe24280010daa345404b845508b2128c88fc01f019d34562b68de098cf0a6c84245a38ada1b541aa85a3003a006400f80c5018e0a5c68a428980c60a243b98dbb05d245e46d5477380020d546ba809505c60a4c14b8227090a1dca144c06300021b542b685a3051234b48518fe31bc10a2603185a30ada067c0ce808b0002016436a83ff08f2319c24290a31baa36d40698031012e115422c845b075202743928723105220ec380872d001a0a2405850a3890a1a3c34382e9070219a4198862698cf018c00086d5090a09c46b78d69012e115417487ef8946033a2d1c56d00020d542d18c65012a0b8c1498297044e1bfc6e584810ee7033c337876581ca0afa37fc09505c60a5c01586d5091611622d1c3550ada0674045800100b21b541ff84790b4603bc24282711ade370404b845501a600c4067845b013a0b0487645a388f20ffc2b6808b00b21b5424282711ade33e46e0809708aa0364018845b223e0a16163877284e312143478687012a254c171806f8c4e19a2000c28504e2036c069800119b6311c847866f242500063b281d723d60324065800104e2036c37f918b216e35ec3b281d71ad207646ba86e503aa32bc07d8d6d18ce02bc0de80590daa1a1c34885170b4610ac3f78b4d105201bc851518ba41e19bc6c44c678dfe032c13880d318ce37843b2856d03b237b237fc6ff0ec941de8478c6c9bab36ec630856d240537066ba8c550ada32ee8478d6e8ee719bc6b1476584e2036c06c800119fa1d9486a8d008ecb09c406c8001216e462c67c427180020a1406580c90daa1d941388ce51fc6483c90942718eca09c41428001216e43840de80cb019201643b98dc103aa075c0ec922320ee02c4396883b0ea206849108cba9b831dcc3b28285000242dc87081bd0196032402c86d51b8207940f192231baa48747f191ff24421d4441d872d245202c2910c1a101f60d5465b51ff8192032c000876503ca488c14290b721c206f402c921b23fe02c26eac0c9019600046e0920f2439370600090b71b82375406480cb0eca488c6f982cf04e243546b34dc19baa0004138876520ee) (ReplayFast.packedGroup 6 0x353e36a819b1a9e44523b1c00103360ffc23d911504a20b5c8f141fd88e21b5433792151bde11ec23b92091b1101be0e4808b00b21d8c241866f0cae02c439788290f6e1d0c03790891aae1d8c24181c90116016400080030cde195c058872f10521edc3a1806f21121cac41c87590daa16cc2da80690d261a1c45d8fb70b8e373c288833f194a256484581fc9b9f34246e78dc182c207da037c6d5000216cc02c911f0b8e37040374c4f85fa0a4a3b1c00300021b543b1866f189e35646af86e501e2249c49480cf06aa44ba627c1c9011601643b1866f0cae02c4398881b0fe24864627835500ce000463081c90006487a90cc00300021b5434786870c563624627860b122e2f4c1aa910b8dca31866a88d748ec7121432b87630902312a3b1c1c901160164058873110361fc4001868f0d0e0ffc3158c610392022c02c80b10e5e20a43b180cd0182000c36a8c4f0c162f4c1aa836b0dca35d48858262a1971ed485ac83b0f85428e04a82d7019d36e604b84549b131b546e88dd70dca249c1aa8d6d1aa30b5c04a82931a5f0bfc0674c619ab2487c6af4c4f86aa1d4a625cd5106aa35b481082751a5d1bee6a08d1518a101be1ff840508120ea41d892312256378a00ccc611a2a35a2001c0010032313c00180d101b2036c069923d2432312c16d837d01220e34241922a8007006400086db000601bc6dc82e506fa0e04192917f074d01be00180190002432c0cd917f01e242d4912400380061b5400c8001219616cc0cd90a30ca601bc91f92291f6e171c37d8511226a45346c4827721f9367e3ac81fc9b13022c02c80b10e5e20a43a18277243232c407d8d068df71a1c3488d511a12362428c81bf0df6367a91fc06f00320004865819b22fe0b6c078837d071a42c4877c0cf216b02440db406fa146194c0018c4f0daa36cc0378fe32325428e00c90cb189e37cc3378db9111737cc174866900020e041be86d50b6601a434786870db63edc2e384ab074e40ac313917922e6019c4ac80cf11163e744434db98032313c86586d5000216cc00185b500d236cc91f923d0a223edc8f281bf196e03ec68382c9a16a1cfa037c65700060064627808b00b236cc2888501196e36e407d81c702b242a2001c0190daa000486585b3189e022c02c90ef00de428c6f9844708f6360491f923d0592107c0df816101621cac397883910521c643db807500061012851c3ff0daa006400085b3189e1a1c34885c70a32428c6df406fa1de432c00c808b00b21b540378df308f6422491487b710521cbc05881bf24323edc13b8cf6a47b1b5491b406fa1960ffc037923d08e6006436a8c4f033648cc1748d4f1b6948ce1ff923280df1a3c34382c100dd48f61ff80190daa000486585b3189e1a3c343923d083e48fc174806ea47f171c6dc523da1de0ffc865808b00b248f4058872f10521edc20283a9076248c43b9523d989e006436a81bf24660ba491bcfb71a0948ce347868700dd43be1ff86d50032000486585b3189e022c02c86870d2243bc6b582d922fe19bc6f99115246a0b3c91d80b1246e48cc6da523b833606fc89a8d0524730cc41c0523787620b64032800100b21cbc41487b708161824135802301e2489291ad0b70daa16cc34386911ad248ce2e3838106621462916c2db04a143be1ff90cb1b8e37cc23d808b000248b402c801921121edc414872f033a02c2844c47b07fe1b5400085b300b242241d483b1246244ac8778408a4631b54917c09708b148b616082cf05a6195c1be8d41071a0254078922ba162033a844c47b0daa00042d98059080a102c20f860b211148a616482d31a89313e00c8c4f01b2036c069921906aa484a912c06505b2033a625c6d51f6e312a90cc6d51f6e33f2909c6d51f6e33e468a8c4aa41f35ec68a8c729b8f1a3c3438dc6a4070b9c0cf4c4f86aa313a8cfc2e7241d459e7db83a4a23f01646eb90f10a0203ec09781591bd143c66eb8511199522ee0e4808b117543be20f85c71bb5432e24180189b8f0b740374dc1883e37a2627c019189e363e36a819b1a9f423c7db81b6989f006400082851a9e313c23d911508ee486c033809512a6451413b8d8b05ae3262627cd4f05aa072400c808b00b202c439788290f6e1d0c62790b71ade31d46b9cd6d0a2232bc07d8501025e05646b94c75a16e0ec4241800100b21b542d98405083e3702627cd4f05aa072400c8dc7189e432c00c81c905aa022c02c80b10e5e20a43a18c751aaf01646a88511195a03ec280812f02b2355a63ac2d500b202c439788290e860d7463a85110a0209dc02c91bd1b1e32c40ac8134a1970b540e4877301160164058872f10521edc00086d5076202846a29079019a16cc202841f2113171c6ab5079812a0a5c1138d1881430ec402c80b10e5e20a43db80a0989f025416b90211a2a0a4c14c8c4e9933123407880ce989f022c02c80b10e5620e43908c4f006a09d464c4c4f8e5620e4390808b20f2313a6e3c2d50116072402c80b10e5e20a43db8d6f1a8242246b685111b8d422602c91069a9f0064142835d0daa1a4c3438d7b1bc602544a98d5f1a9e44542208511067e332c7db919d01f60c5444b8d169a9f35ec04a89531abe0d7432b81c901160164058872f10521edc6a78dd70a2222ec6654d4f80021b541d88d4f083e37a424185c70b65))) (q (ReplayFast.packedGroup 6 0x42046b78caf039a0f4e36a8093000206a408080f32102000c11d8059011e11dc31c8d41191232bc0a88315025a1d1440d8731016203640698cf9035a31521e8c0030002339463980671aa10c5e33786570f86000c00080590daa2f3c21d809708aa116422d802b00520ea41db904d19c633bc66a9127006e107423d840b0f661ed43dd883910761fcc3d886fd0ece0f4c1e88795000608ec32385db00b2438466b822122ca003413a8317096a42425e7c7c30daa00045e785b307fe19bc343869119a24204623c5c70a312f3e343866f0d1e0ffc31586570f86000c00080590daa01ac5e7843b012e116401483a9076e41346718cef19d6449c20e847b0dca101c4a787b710521cbc05880d3211e311a5e7c6870cde0ffc3e18691179e1a1c34783ff0c56000c0008cef19aa33ac63980f10dca182c04a82d7129a033a39fc6d50e7d31ce00192108f87000c11d8001019a31cc85b8d891af21f0a6c4c0cd018e19bc85b82510daa030400081a9004e09ac347868707fe18826b9ccaf112e33e2128c003047600046778251230531ce0018483019a030411d80010daa31cc3e18d730352009c14b8d798ea618e412884811b9535ce2408ce498e703340008251000601ac3378657019a030411d80010daa1a4c3438cd1210206a419f802701e6040414b8d6b01b2034c6258c730c72342c0d68c6898971a1c34783ff0c5635d46308c4a99a3000c11d8cef19aa33448c14d6b88e2000c11d80591ad60234058872f10521d0c6b986391aa632fc6848c949ae701646658c9f1a12357a6b5c471019a030402c80690df63504657808f062a02c487b915e9aaf07346658cbf1a9f18e46574d09862a457263cd08122c131ce68b81ad18e531866bd860b1a81312e6bd8d41195e1b9418a8ace979f420428e47ef85a2350239fc0930352006c08080cf01c603b40dd41738006000436a8ce11ad2024c0b946fb8006000436a8ce71ade05ce88181a880d707340e88cc5210233aa001c06b01b6000c6ca40d185d21214856922a8007000c03580d90e7d000e0018dbe80df352c6f986d50d1e1a1c3158db30c162f3a001c35500de0004001806b01a61fbc06c86d5241e484c00c80d100ca42dc16c8cf91aea3424372848102e601b44e940d180d6034c37d80d924261fbc90780010006034436a8c4b18da36240338c610dca24a406782d71af131b636a868f0d0e0ffc305862b122e442c5e94c4b80061fbc36a868f0d0e12043158c4b0c162f4c3728dec8fdf19bc037c06b01b63652035c06f18da01ac3f78df3088e0a1462ec27722891fbe6ab806a833f362c23a8d9080d701ac1aa8c6d033e485436a91931b763f8c6a7419f80d631b423880010fde467c173819f06aa36cc2398db492a7422c63c406b98da01bc00186d50d261a1c36d806b242a0a1463a847b08ee486c04a895318ba3edc6a783a50b2a3f8c288833f1b6a34b61c28c7898bb1b5462e4c759af602544a990a0850b43f46cb406b98da01bc000806b1ad231d48b4843b08ea0a146ba4c7588f234b46c78d7480d711c40354c6d80de35ac6368c7518da355e00082e90702355c1928dae9aaf373c6ae4c6d98da47ac8ea4c6d9ad631b46b98d9f011601643f7865701621cc440d87f10e5e20a43a180031b9e357c6ab8de89ae735ac6b98d6b18da000c3f78d9f0116016432b80b10e62206c3f8872f10521edc6b58dcf1abe35046eb90891bd3487c6ac4dd7819a41e26e7c2771ad51fbe6b58d730fdd31b613b8d4a8fdf12146b5806f18da1fba6cfc1c9037e48f43b14d7384ee0d546a54d6b80de365265ec6d521e531d613b914c98db0004035491d8dca182c5e94703a45237ca0fed16b05963512037c00300021b54176806f00ca0b640fe84710e06462c6f980f1019e24a432c891c8e070b641ff82510cde44520fec06f05b200040fe81c9247642e48bf876283fb01bc16c90b700ca066c000870303fa42e41c08313066231b407890ee98db022c02c87530f860b3c058872f10521d0c2408cbc83fb1c0c03782d9216e019417680030116000402c8c6d2316488c058872f10521d0c0fe8c7506aa34220fecdf301e209440fe80ce9a131b546bd8d690dca03c449480ce98db1d4c1aa84811b651f0e24284811bad1d4e2408d6c8e0701bc16c808b00020ffc3a9835d07020c4c19887c30cde37cc63680fb23961c0c91a82cf21d51f0e3a9806f00020b641c083310f86472c241870298db1d4c037800105b20e0419890b70006022c02c8caf04a20b3c65f80b11b9e42d439647c387fe1a1c3488d9e8ea701bc16c90b70006022c00080590cde426c058872d10761f0c6848c6d0116016403790b70cde426c3a94d099ad237cc1288dcf1b6907f60fe8db498eb42dc690835500b235ca636c72d10761f0c03790b7000231b46b5835518e931b6001808b1bde35d46368dcf1bb932f665e91f31a11373e1d8920c9b3f124428e4c758e5e20a43db90b718ea35ba3a9c0b106aa1cc440d87f10006487c3a947638392072c6dd473f80020b6c1be838d21723402037c00100de0b6c1be838d1b5d07f636a809521662472037cdbf0006000436a86930d0e0724037847103fa16cc33785b50ec6353c7f185110a020cfc913908b0e7e451418a8ab90cb22ad239fc0690daa447c6f48fb70e7e479468b88391b3d) (q (ReplayFast.packedGroup 6 0x42e41e981a9025e1cfc079848b1ae60b3c6f943d3800207f405083170b2a0a3218bc0a100020f4c91687ba851b07f404b80010daa05cc0cf81a900521164066847109161c0c18b41fd8142000c11d80010daa07f485b82e506fa0e041c1831306620a342d183d3012606a43dd80f3217219bc6b986391be50a3605081fd00020b941c08331064a0df485b86db0cae1bec049828d088e0e9c10880d0851b1b5437d8093000206a407980a107020c4c1be8383000608ec85c828d1ae51bee001823b051a335a32bc0a103fa00041728381064a0df403280590daa1b6c32b8093035245d4079812f074e084406784710e8a02c4046808f0df51d16050800105ca0e04192831300b21cbc41487430e8a1e840964745814200041728381064a000c8d3412f8daa024c00081a901e6009c05082e507020cc4189837d070642dc032805921721cfc8c38d73017611c4046907f016204bc6524657814207f4000859585ca0e04192800319bd07f605086930d0e07f41e990810f7611562bc91f9071a0cea1e9c0db01b2028400191dd199d07f605080010daa1a4c34383d305820df41c08383062611540499081035244b419d802701e60e3414b81fd1ae51156050800105820df40018cd5058a466466d43d38142000436a819f012606a4013910107a605cc001823b08aa37cc62e84b488ab0f4c23886d5033e024c00081a9003602848ba82e911610f4e001823b02e602840cf831705c20ba425a8df323fe18e43b243178daa024c00081a901e6009c84080a100b20df41c0912d052e0e0c18991871ae60234058872b0e5e20e441487590e8607d40968ca4833f11540b9c0a100060004349868705b60df41c0838d234a0cea050c00300021b540508ce1012606a40148317000602848d78ce10daa024c00081a90202324c0a880f30036009c0b987bb0476023c6718d4b216e35a41e886391be60b9c0cf83d3039e070491b8dba87a7016409780b0833f11c4239919f1b6504be02c872f10521d0c861812c814305cc00180010daa02847f183d3216e0f44901812f038601ac24485b30f8642042e68cce825f1b547f18097000600043438691025e067c672412f8daa3f8c04b80010d0e1a4432b812f000601642ca465780060164840859599b6438467780db08f602c439788290f6e11fc457923087a705cc05086d51fc6025c00086870d2211540cfd081025f06a4014845909121472050c003047604bc0cf90b718e642046ab812f033e42dc63986d5012600040d4810101e605cc3dd9081000608ec25a8ca90142016403486db07a641ac6e58cbf192a35bc0a8808d0cae02c490a86591bba3edc1d285950a020e140c8899c8caf016485343d3825e067c85b8c730daa024c00081a9020203cc0b987bb2102000c11d84b51952016403486db011e1dcc1e980b1222a11d423b8441193e37bc0a88fb70a020e9468b8191070a26421e9c003047642dc3b980590e5e20a43a183d30c721eca1e9c72f10521d0c02c8c78833f05cc00186d508aa42040cf817301420f4c3b28cbc87a704bc32b817308aa0f4c1418745050a11dc63a4745a31e0a6404786d5012600040d4810101e61eec840805901621cac397883910521c843a1874504ee450c04d8c51056a34623a2c0591962322c6848d4487a70f4c6f940a1825e05cc001823b014242dc63990810f76355c6548c730daa024c00081a9020203cc84083ff222a000c11d80590e8a023c058872f10521d0c3b98c470c7231e68fd8c9e988f01643d9d1fb19111dce6a78cca8e8b01646b78cbf192a02340a890a8896b362c6b186391b2d02861ff812f02e6000c32b80a1210212d403584830f8512d60b9812f0cae028436a8093000206a408080f3004e1a1c84087bb07fe1a4425a8745188e16ca3a2c12f02e6195c63c80a0896b033414b8d6a81430ffc88a80030daa33bc6738cd5096a023c0018cdb01b60282097c00300021b542428773025e0194173919f19ca024c0d480cf02021eca097c17300061b5422a9081025e067e0e681c300d63edc652412f82e6121422a8093210200043dd86d50352006c0808cd105c603cc6ea8059033e338c6a08cad190a354c0468151025e1d1440d87311a6e02c2671c27719c5354618a81369a6f1a4c343833f02e6000c11d86d50db611048b3895299c705cc6ca419f9aba05cc22a8093210200043dd86d5035203cc6ea827702e6362c8de8cb1033e023c8754cd1800222c25e7c56b0ac63e9a3b9c48500021b543d880930352006c080877305ce22c606787b381de03940dd4773890a0ffc3d890810f8605cc3dd923305c61ecc3b947c38006000436a86870d2207340e1806b194a16cc2e485188f77036406d90ff1b091ece1d88473011e375436a8093000206a408080f321020164058872d0e5e20ec41486fd0e8647fc3d98cad23f632123d9c6d5012600040d4810101e60164110800d006609dc64547b1800633b225ac1c300d63edc6674455800622c21e8d20b1a6e358a128c48f0a3905ce001823b00021b54337825119c237cc04981a9005205cc31c8317a44236d20b9c25102e60b5c6b442518cde00043e18317216e0b6439f8250862f1f0c00180010daa0c5c1e880971fc61164672802903510f4618b866f0cae1f0c001823b00020f4439f82d71be6115431c8de088ab) (ReplayFast.packedGroup 6 0xa5c11382bf03ce038400e917683cf435c1718095052e089c00181e71aa6362c3b2c2731a65079e00190d7012a0b8c14b8227003a005434786870f6202dc065866903ce078c09887650f7504c6304821b003a00546ea81c900021a3c3438c1d1a8a32c48de805d01f6098c3138767085a1fcc03f8747029a04c20f3c0b70db60e9400e80150d1e1a1c0f387b30f76189c216814100fd1ece6c8856d0292254a3d8c09505c60a4c14b8227057e00743d987b10f7700048ac8c148f67000460e87b181be45da3d0c00306aa0aec3498687067e000436a8c191ac635046ba8caf0ada0c5403789f707a644c23b2c6270ec710b4040475386aa35ba00cc06100311d160218fc68df70d546a045958ada01bc2ca89528dc734b40378595867e12d60ba916c88b3061c8b643d3808e3f1a037c6930d0e1b6c19b83a112a500662a1853f00fd000e0018cec80173f3c28b40038032002c00180b70dc50066005801903b21bec005801903b2000c05b80c303fa10b42ca81b680331a4c3438019067e19bc00183ff0016032405e868f00de0a5c015819d0c463eca0cec0010daa30546028c3f1f7e30dc18a845880df0d546bd8d41195e0c5425a40198006002c05b81d5223200041aa86fb1831000e045800b019644346e39115000636d46a58df31b6634ec1d8860b033a32dc07d806f0c7235a400c90211a5200ec3a9406f8196371c0008c2500de15b46dd8d9b03b206d40c090f4833b032c6e38df3025207548be856d00de18e437d8d6880071a1c00580cb1b8e1a3c31580c9017a1a4c0018d531bc644ac3b181d506aa1bec6b740038016032c6e386870d26000c19f819d03b21bec1e987451ab91bee68a81b6833b4394001c6870016032c6e380c9017a1a4c36d81d503c61bec1aa8173052e067419b83a30006254a3b1c33f197e0c54567835506c635bc6278a7a8e8b0c541aa8cae87a70d541e941fd80020d5460c417382e635d2005c00b012a0b5c14b801d0ea2002c04a82d7052e007400081fd181203a4067866f19de335467086930d1e1a1c3158ce50c161d1419f8ca3062a2b3c372848319d51d160fe80011812002c04a82d7052e067466f41fd8016025416b8297003a1d44005828303fa00648108d290076352c02e866f232637cc6da808b012a0b5c14b821b1b660ec43058745196e03ec3a9c00d0dfa20ec3da91048e8b1a1c0008c250016025416b8297004e007468a86930e8907f6005809505ae0a5c00e81fd0ea303c424080ce833b03a40ce41fd8016025416b8297003a1cfc343869103fa1472370c6e11f4d07f6005809505ae0a5c00e873f03f91d16074819d066e052c0b581b88e7f03c439ec483019d07f6337800b012a0b5c14b86fb01d207f237dc6870d1e18ac00086d5182a30fc6168fbf123a30da0fec027003a1a4c3438691033a0cdc0a581770a25067600e801522a50286876809e8017002c0508ced0392071c3b18db51ad237cc65b85110c72067403740a183fa33840e6806b0142328a0fec1c9038e1d8c65b80a18a2207f2005c00119da02840058355184a03a4371c001184a019c21691170101195e0c3911700f9002e343800b00021a4432b8c2500c203a46cd911700fa063428c465781420d5467640a18cde33b4349868700160cfc05080010daa30646b48d6f1a8232bc6bd806101d20c5423b83d307fe12d445d8fb7085a33e406a8c550b2b010c04044b58daa35d463284598dca2ae21e9cd7b0daa1a3c3438d6d0c5631845598acf159615bc2b486e10c6e18b47d343178dc62f3a005c00b19da067c031816f033e03a4031828da22e0a320cfc00106aa3092005c00b00023064031816fa22e05ba097cd6f1af611dc6a0805d0e5e1cc4414881b0f6e1fc4097819f1ae904be6b78d7b08ee04bc66b41739af61a3c3438d6d0c5631848df400b9ade19bc6bd84771a8201740008c1901d2335c03180a121c233e40b9800b0162035462a8043051b06d411dc16b00f9002e6bd84771a82017439788290f6e002c0cfc5111ada0ec4630840a80171cb441d87511af611dc0008c1901d235046b48d750ada0684636800b21a105ce6bd868f0d0e1d4c241848118c235d431591be825f47446b440a181420b341658d4a81431fbc6b440038ada36aa000c001014204bc00182e506fa0e041c18313066205cc0cf90b9226a0a34244873e833f05cc00180a100020f4a0b9c0a1000600041728381064a0df485b86db0f6205cc1d381ad217e067c84291c52261067e00180a102e6111c00087b101260b94032837d0db60e0419283a70422033c2488331025e32c40e78d9082e71ec4050800300020b941c0833106260df41c190b721721cfc2ca828d092237ca001c0a100021b540018097033e42040d4802908b20334244837d070244b41c183130519000e05080010daa067c04981a9004e440436a819f012600040d48013004e42040b980a1000608ec18b8df3096a16540d690bf210a093489845a390361cf22cac12f000608ec8ab863922e10c5e0508001210205cc1ae865305d20df41c0912d07060c4c146849111150a3636a8093000206a40799081025e0a3444b81cf1a210a3665281c5198907f62488dc6825f028400081fd062e0a3409783d3a406111a097c0a103fa0c5c146800105ca0e04198831306fa0e0c85b80970daa))))) (q (q (q (ReplayFast.packedGroup 6 0xcfc000806f0ad23092037c6d50126074c0d480130036009c07681ad033607e4840867f0d1e1a1c32c86fb010201f410685a10cde3edc7dc842d0c0211bc31186cb04a601bc4178d331bc631a489582a113f516862d08cb48df70004610465981da3f1432bc0011862306431c866f187d00ee001803b1b6a0004612872f01d2018403e86571a2a06ec0c08d9a8caf066c84086930d0e0cfc0fc8d690c7219bc6f944598cae254a01dc00321021a4c343833f00761cbc0748061033607e4040807d08b234540dd91d90302254c24e865888b3000c84086930d0e0cfc33786db08b20e8c01d80e900c21cbc040819b03f2420424e86fa8e5f01148f646fb80de368a22cc03b01d211640c0818d23da0184371d0810d0e1a44370d1f501011b2e6258d6c80df254c3b9843f00de0c546a086391abd19666d18657887e32d403785a1862a3522037c06f14e11656365834a8adf090c7d2445981d2018403e9087008a06ea142c05b00ba32b201dc19b03f2420404980010daa30546188c0d180a0174168808f03860c543378c3f08ee18e460c918f2042345416b8297053230445fe802701aa00ec050904d087e077c55c86e5186d000e67684591b36116400182850002309407380650cad15a603e81871b3510be217862088b30d541428003216e01946b380011832039c32b431983aa033a175c02b07f50a16001806502e603ac88b8763000606dc0b9911701d60194343869122da020421b81b502d614620f3c13b02150676208851882e7000461d416fa0e2421a098c0b10e62206c3f8859e8007000c676412f80923ec2001c0031b7d03de171866880330184023808080071b5400c8fb7000501be1b18aa080070064000800318621d4c07b8da2800705cc00c813100060004142819d025e01bc61b8dab01ef039c0308095030e0f4c175807c80df11dc6ea81c90daa1a4c343856d0dca01bc4a98927067e07540b8816f011600040f380e1043206c42da8c010b4203dc3fa81a10f461d5a0f3c6d5124a1d9c8ad80b90162086439885b510361fc42d0412f9a42000c00c81730d261a1c2b6835500de254c6a0812f03aa0cfa0cecd9103ce15b40ce806e850b000461f8d971abe37bc2b6806f07a61cba0b9c0190006000436d83a102e630c46a98d8b07a61d920b9c6db00060e8400c813100021b540b983190ad230546ac80610ada1b94492828508b115a618c819d00ba11643a290e322b1116623b819d012a37540e4808b0ece031405c8459030e0f4c15f8295002a01f222cc0011f7e30dc8ad80b10e62206c3f8921e863306740008c3f07a61ec20cec09500023074073818707a60674175c015008620bc14a419d8002432460e41738db6000c1d08173025e1bea0b9c203003104be098801923c611dc3498687025e05cc19f874503390a16021845882e7006423b812f01c20244098800305d6018c0678355090205ca097c05d000600640f381311baa072404587a106aa315406b812f0161079e1aa8d62803304c40018dd50392022c34986870db60e9400c80bd0192079c6a98d8b1bc6342c02e838501ba1b8c6ee81e3067e32fc8ca831515020d5432c8d6f21b243a20f3c019019202f436d8003074a04c40f3859303c60a141498767056a0c6467b8cfd04e633ca18cc2990d261a1c19f89530ad215bc6ea81c901161b841c280dd232a11043d886370c5a1ecc65683190b291ece02e90e88f63357c397c2731a7d1b863498687067e254c2b78d451b2e46f42ca919d1f520d8c0558aa08b2b254c2b4856f0dc24652142c6930d0e0cfc36d83a51baa436c664895301ba4654220877323a618e445d8d4083cf1b6c00183a5026200042ca8c1d1a8a33f41428d971b2201740f34019800604c46ea81c90116000436a80191862354c6c58de31a1601741c280dd0dc637740db8099090616cc83d875f10361cc482a80b08dc7000461880611a160724045921501621cac41c8759222e06dc0fd81f501be16ec0a68fcd1bb50066001813100021b543d88595036e1b8c60680610086037c68084830b661d8c0008c0d01be010c00c80610d0e1a4425a85188dc318dc31686e115011b8e6ea81c901161b541c280dd0dc6357c8a284830b6641ec3af881b0e6202c402d910d0a2232b2371c0dd070a072404586d500ba1b8c23b80b10e5620e43ac848320f91b8e02e80dd070a072404586d5090616cc83d875d0ebe20a440d87430e6202c423990f101f635422cac6db00060e9409886d5036e1ecc2ca83850dc6357c8a28d590ada23140f345958086018436d83a50d261a1c2ca8d108dc7037c02186db074a1b8c0e4808b01ba01746ea847701621cbc41487b70db60e940f380610ec611dc02e91071ba11b8e02180610d261a1c6f7856d0dc51ece00086d5187e30347df8c37070a1b9458747b18db60e946ea80010daa30746a28cfd050a365c030805d03ce36443d8804301be120c2d980190ec61a1c3488519000230740218061096a35f23d8c05d0392022c62c80d501621cbc41487b7117632c428891088ecf025485e829283cf37540e4808b0daa1a4c343856d0dca01bc4a98b0f067e05d44e981f103da168405891e70fe104c63b3800321ae02541718293052e089c15f81e701c200543438691019607540ec86690262002c3dd47678006435c04a82e30526) (q (ReplayFast.packedGroup 6 0x1e4641887908e9b20c43a647db9062200a3bcc8410ef11c0641487008e7720a439d47c1907223223d7c8390f811eb63d787ac8f3b1ebc3ce478b8f5e1e2a3b6c7af0ed91f463fe87fa8f9f1ff43f447cd8ffa1f6a3e5c7fd0f991f1641088148f8720843e547bf90421efa3dbc821100919ee426867a8f47213440744bb8f4612ea3d9c7a3103d1ec63d187f48f431fcc40e470b90361c2a3cfc81b0fbd1d7e40d875e8dfb20ec37e46d990921b623cac8470db11de641f86d88ee7211436c477190861b6233dc8230cf512ee3e884ba8e171f3c25d400d8e160032382c70500191c06380800c8dfb1bf4006476785c20a5a3b2c0fb00b6433a3b1c0df008643223abd07722291d4e03291ee8e871acc81f4451812e1142056c0910159180e34f860284d301941344453812e114a22bc09708ad09b6032826c84d70194135426f80ca09ba14bc095052d0a4604a8290852702541494295812a0a52279c6a109e5160636a85808b071b542c145858daa16122bfc6d50afd105e03384168297018c0a5407f80c201fa042c0610109181e34f86068c0b1a7c30244f98d4213e227ac6a109e913c635084f089ef1a8427b408180c20202366c69d0d991b4634e86d08d9f1a74367400988760022035c1c900d51cce00091508e6305b488d472f8d62409a396c0471f811cae0248fc28e4701947c746e3800230fa370c001186d1b2e0008c348cc300046184659800230b232bc001185118ee0008c1c8c6b000460c4601800230522cac001182115a60008c0c896b000460244598002300222ac00117f910be0008c0887a30004612431785d245da146c299049905a60ea806302d2427213dc787047720843bc41a98a8a3f4a0b7c04300c612d2037c0fb00b6470a005c5b3098a1612004c0030d261a1c004908108a9002600580090006472416d838103c21bec02181e520ea41bc040843723c1002e037800b01d2000c3438693067642c485c828c8163011c7f2407d808a08ea037c6fb0017000c16d838d06fa02dc06190b902e605bc004c003217206da001c06f1b46000c0378d9a8007000c3439081001201f405886d50126074c0d480130d223edc005407d80de366c001800900de1bec13d872f00c2066c349868721020ce40fc86db0742024c22c90b7062e413406480b703be09a403e8225057202b40dd81830c750c5e397806121021a3c3438027020209a41368441032602e4173842f010109ee001872f00c201bc840827b016e020403e8317035e15a218bcfb908dd09ee001872f00c201bc84080930daa06a408081bb0882064c06f8437010101be00480030126000436a806f03a606a400d8013209e30c461280b1811e06ac0d6908100021b5460e8c0522b62ff460082c700b6073401c827b01361c8c41d872d016211d47db8c3684f7000414c829d231e3062037c0090006066c000806f216e0f4418b91af184a36d46828d8100b6070413d808f01ba324c07a814f0b2a077c31a90a88b2b000c0cd91af1a0a00246c080dd1b6a023c0008c250e5e070402d90b707a2019404981bb01be02047dc842d083218046d88db301620eb43e243178012000c00083171862362c685827b01ba0e148408cbf192a03d40008c310882053402d8d0b22e2343a18bc00900de42dc36d83a500060c5c13d8441031a165231dc6872102477a31ac475242d18060328471019e0b9c21691148b2b000c00486db074a42dc18b806500061cbc0dd80df0dc50c5e8408001183a44e46028c0d039a0e1418b8c0101ea053c0009081180a016c68743178002306460e86d5035e04045fe82bb209a0a748cd8a0703be284c31a863b062e30da037c003210200040378c250e5e09ec220818d0d22000461280610d0e06ec06f86e080df000c84086930d0e0cfc36d8009074a000433f869100de30c46a98d8b1a1632fc397827b062a0e142208c95031a13cc6ed8a7309ba3ee46e1406f8006002484086930d0e0cfc36d83a500de09ec220818d0cfe16522d0c75903e911063978061235109ee080818121ea4132037c953033607e4220808f1baa42041428001183a44e46028c0d039a0e14058872b10721d648608348807703d40a7812c801300ec032800301261b5400481d30352009c13d91ee801300ec00180091b360004612872f00ca03a403e82d9210206341b991bb1b75002601d90b700ca000c840819b0d261a1c36d800907460ce43b881f9239a47bc15e806f002a06bc071916d010215a621b8192801300ec03280032102066c3438691001207e48f78015004e413405b81df00de47dc03e406f807642dc32b400980760b6400480e900061cbc032807d031a4204343869106e6145a004c31300760b6485b8065000642040008c31181a301460c808f0386016c166866f187e11dc31c8373186e1b940378771164a0a643308819103a207c41487f30f461d0c399877501620a3c0f68009025901be31c8477059a00048408c0500b630340e1808f068201bc4f580b1029e035460081af17f90dce04981df0e7d01be398881b0f3e1cb441d86fd059a00048408c0500b630340e1808f0626024c36a838306e61b9461b81df193206a48e08c2d01e6040460883b11802087c01e800c8077000c04986d50076074c0d480270f2a1b5400180930076074c0d48013003603b484086930d0e) (ReplayFast.packedGroup 6 0x94a65accb50c7d3f4e7e386c09903024404a8c809f971aa47e54fcf9ff221427e6cfc706393f2e18e86bf1f8f1c5441b4fc58b2e15ca7e1c09701263f0626285848e3b00c403a871d0fe93efe10681b69f731aa4186882106393ec63c287a69f4f0244049820f036d3e6e086830c9f1f1aa41af90189dc302440498ed102d206e2768c091012606da761c7e910a13b0617e83a69a97352c26f4df38d66152437986ce9bdf0b7c116826a9bdb0b646ee4de9809e02b26f1c64b0caa414a6f0c64b050e20f489f8356846708cc11a869a9bbb0894135444988e60ec420590cb0891376e07683970605375e23b83b10c16102a204c60b08113756667922e9ba3023c23a87c09b9f0b440e891129b97056409a4dc38d561ba26ddc0ed1b6b075c067484d81ce21326d9c04700fd36c68c2882a9b573e8c3604d9f80c6367a6d1c5db0bf5367e033851a9b2f01440934d9585b60c0a6c8c4b11f51363e3e88794912f00fc44b4d8985ca09a26c2c05b215136062f486b90d3535762438d5c9afb070487d81349af7163467085be9af314dc29f83f49ae73fdc3d44d6d86d63e4c7cd86ea9ad702ac0dd4d6785b60e026afcc01074d353e7cc86e699ef17642fb49498ab61752496c6b511cb1bbc366487b90f623944a486ef1a9d246627889058d2a3faa43dcd5f123223944a48905125a359c28f858711ca252467b8549022621ea482c8e51292357c48c851f0ab6153443d89051ad316240898cf69acf14ec4824d63897e13c26afc6d511ca25246abc69d1aad35761de84169ab31f6c40943fd81560afa1f9c3f3002e0ff26abc6ef0dbd039607280ac9aa7013c2358d51876e0fd26a7c8e50ffa25226a5c7cd0f2935260f485d4929f1f0c23149438b2e161c2e0493b897e13ca472c8e5105a471c4a748e591ca24ec40889431947191c6514d458faa20042fa867909bd350625e853709e532f625f84f691cb348465e88e49a7f192c41e87a30c8134ee0a18d338d76147268bc6bb067132f64a786a5197a34cc4968d17129e1a9435f8523120a34de1f284f89a6712944724d2d86ca0c72472c94f0d4a239469686be9a5f1dcc3e2864287731a543018feb00aa0ee41fa4d2d9a2e147c29389051a5312f42794d21905a48146654d1987d6181268bc10d1a23332c687c7991fee0c32684c6f50dbd341e35d81430671341610a83a28f931e8c3e44d0187ca3faa67ec5e7005933e62cb857499ef022c0478c8909621f943eb84e099e71a9435f4ced85c20df2675c82d0d7d338e37b86de99c31fdc3fc87d52366138433b86be99bf049427b4cdb8bce17940164cd18a46138408681bb03d21712667c4c50b01332e045808d06b5332617b8d2e991316246444cc5a3ae0e2265fc5370ba9084e1098205019d32f628f86be996f04842794cb58f8a1dca658c35d071132b60c281b4995320f489f835a994b15448134ca3811e02346454c9fa14a1afa64cc7e5192b46cc35f4c93890612ac0674c8b8bb6190a644c4b10aed3216170919098fb023c23b87c098f3004c1264005837e03ec2b6800498eb01441294c7398ea071c6394c7598ea3b040e78ee098eb07340e481d11d8531ce0e581c91da11cf60ec80ef0e7931b601c805b01aa026c01d90df0e41319634f825298c316bc62ec4c50afd31660b6814a84ab1a6c115802d0bca0952628c4c50b4a15fa30dc4370109185630a861b0d35313e2f6869a98971d8c0d94c478de21b7a61fc3c1077e1a6a61dc39d0dbd30de2408416986b12f42784c3185b603b41c98302985b12c42b84c2984f60aaa612c6f70745308603a871d013930760f1814a8cdb19b436f4c1981d2222a60ac17522de004c864488b808a222a608c5870ee10b7616e83028633018c18c4c0d8606302606684ac980b19c436f4c0185b6079439f4bfd83ca29c23c9c539097a1e4a5e7c3ab08090c5e0f08063062d2ace0fb809d22521d6a540c7c308c10cce2c886d8865b0ccc196869a94e30ba47e5473b8e761c92037c06f051d27ee18589eba0120d5a4a9c4350105249e0f481b2924b0c2c81787a7070d24768a48fdf0e09232624084ac87230e441a948c5876a0fd245dc02b07ed22c62dd81f724024522457c2e90ce5225e26e8116911706048644823a29247c40d0473790461cda2d1c5a30e09213602390c890930784423c0ff029521163d686d8908700e404d484187c63faa41fcfd90bf520ee1f18ff11fd520e6072846d015920c61da83f8905f1c9487c914890531b643d68388904f0eec1dc869a9047437c8a448218f1a1e0240fc0e702f60114864481d8fa216fa40dc0ef09591d960aa876490331aec19f433d8d760cda19ac3350d1a0cf240ad10f080d04de07d8136901f072c8554005811e0012050c0890141145628a85169017164c63e40d183ae0342402c05f22c91e0e04487829007019c82347fd8d3a3f4a01dc1c100751d4603387508ff7070468347f5811248723f9c0011f7d1fc6028824c8fdf02e4832407580b201d204fc089013d0a3e046828e8343022c0d0440780be101a04dc089013511160478444880b017c202440b80be102a204c05f0811098e02e8262826f016c09b413380b604ca09ac05b026904b602d812c8887023c221409d81120272224c08f089106a634e81a880fb018c03e47e99062209a3efc8311015))) (q (ReplayFast.packedGroup 6 0x106406380b5083a107c7ba8f89095a116c23390cb1f093b5603280670c4a106442991f11daa1074791866f04ee3d0276ac06500ce1894792866f127309dc7a1463780ce3df435b91b085a318b48fd863710a60b4429685210a5e241c090888485a3019c6e980631daa019479291e710a6015c7bf81851af63be406c815510f2221442b90370d4e20ac7cc8889206a1b9c32d82d08c6f18b48fd841923ce214c032806300ae107420f863712723dd46e48f23030a35ec77b80d902aa197c44288570c16100c1688f9d111135ee67191ee9273107c31691fb0832479c42980c3016a47c46f289391dfa05f467182189273107c429841923f618b48f88de500ca3ca4031841d0c6e479c0aa865f0c163e2c481c66b0dbd197e4a388791af6048448146379dae47c4769462d8832214c06380b500ca18a420e841f1d4a3af475a84ad08ce116c75c84730762432c9048ebf05a6182c32f89470c5a18dc6bd86c5120620b41f588010bea24e2904c0651d4a480e33782771d5148068178310a1970ec423980c7018618242d985612196102a314c0671d6d189631486890c4947be06180b523dd47fe7a9841d1eb147ee8f380651e3e36b413b8c051e7947e60338f58a3ef0224018809d0e4a1c8487c87c104ba04b28f9c69f0dbd35f635286e685a30c541688d7c8e1b1c3420551f1830a13bc2af51ef83160862865d0cb088547b61b19034a3d7030c00d904a86c312c426f87d3227e07d41b08356a3cf031c06180610daa16cc37051e584860c2a8f1d0db0d89478606180b5029a0864795473b813a1cec08b51df8dde43f2880c64f22013cae03180611e5547762c39124a3b31ad41a19104a3ab044c27351d38b1a137a801c6b32005472e8e58d9ea3a3019c0318518a39b42d418551cb8d6646c28e0d1cb238647028e5c87310ce470c290886aa363031c061806700c646c42d9485390a647263599026a38b1acc8e1c06700c612f428c51c1a38214a429288daa383240429788d6a37f1bcc0d451bd915a097c49551b1898a14628cece5102ae385a795ce911e563834031806121ff053c70b4f2b80c63a440308e209d233a440aa815b1d113a4674881511d89214e79588529f1b006c00781269e57031c06185b30a061a7447286c91db31b5436f48538a76214c0a680610036003c0938e6b1db2054475e4ed980c63b6242fcf2b1f02182c7c648538a92217c43e90ff10c221cc444851f10ca0d9480f88530a761f448ce886a90fb0314061806500c60cd435a910506f9217e444800f003a1b24363885f047221f4430834310ca094c1b1919b10f21aac37591a78f0a213a43ec69d00ca0184007801d04a6466c43c825f0c021b7a42fc88910e61b1c364851f234e46c44328343072e2184356887d10be1b9a43ec06700ca194c31488790caa21f242fc84f10a640bc3e8830d061616fc086823f0b1e217c6b58868a3630bb4444806700ca19bc31488790d560d8c8d886eaa3770d9480f91b1870e46be3d68854a34f469c432834310c21ab4030836b203e213c428902f0f220c2c18d8275235309cc72551a790e60d8c0338065234e0e1c3d28f990dd61bb435586530c5221e28d3c2ef10be19cc15f865301561bb4434881d90a6163c40e51a591b6219c0f888bca33f05540ad8e8ea33b16342df4f0784ee09d4783519b80ce01948ccc5e30c4d465684b8134a033071c0e49018a327010c06f807e92a701244a95191891e105a8c5ceed04ee3baa8c3c2e52471461605d80b90cd11f1e23583b708a115ee2bd904a8f4308bc134465f888a197c3d087c6826f071c09b50a98596098a630c44b18c1208e0e380fb029e208a3d9c0df01010bc602f860b011e18e411082f10eeb0a3c3ba87b30cbd0bc617890a90cbd460e66286c4a2ff14fc6cf8f9ea2fb06dc0dd8101209545c63d18780a2db066c1ac5169905a20042fa5167897a459635d869aa2c31be436f515f808a020a33cc3cd22b2138c33c85fb22bb42d418651598fba455e3c5830ea2a70f348a8c5db0be945360a186bb21da451283ac67720e94516262857f1aba14728a1c1b7036a012c05651318bc63faa3e5c7cb100d35463018feb00aa3542897c7730f861192895c6bb0a25449e2c385970ae1447e05582baa2370f641f4802ca233193c12082ef055d44562a7893aa21f097c78f510b8bc644262088626a20f1ac4882c6f30d99440e2c6836b1bc1440612085fca1ff1bcc87ec6b30d9943ee04b80930b0543de6c785c09f7f422c7df4217842e0e9a7dfd0d71f7e41f2879c7cd09bd43c63e885c49f7f02440498fbea1df16342e250ed8a8e145a86dc82d21b340bc18650d78d42338a868c30d0f1620dc35f50cf8122004404a802304a60af2861c091012a0aea860c54b09e142f62fb90b58f6e1e1a844c09101264222859c6a90d8142c625e90ab8d6e0672854c7a12361429e7fb830aa1430dac7ce509d847e426e7eb830aa123176c2fb508b817e02f404b83810005422610a81b6a0f71bcc83d507d81220084008809320f9421e292907f8962138283ec127037141ee34e86de8c830a1c32050798122024c83bc10d0371419604b809320c941d62709071861a41ae3c587dca0cb12fc2c25055841a0d3a829c091012a0af2827cc650579411e3b987b70be940fe2f1869aa0430af47fcc0110046) (q (ReplayFast.packedGroup 6 0x21cc429852d1109395e08681b29c830b1471fc0dd1b0938e634c833e9c1f01847078e5284c300e404480f503821c3406a87250e4243e438087c104c204b2711c1c1105e1c3270fc0c7016a11b468484ac9c1f019c8ff84192422019478f82771e7a01846fdc6fb1809375e0e08d7b81ea452249cc1cf2291240e13b8f249203007c00784671f5e24ec1fa485d8b9a367a3fdc5d31af51f1e1b1921a85a30b443e380671ba6019c0308659180a019c49c47c780ce019479245cf81ea1fea168c06700c219640038c2b05a239842e8806100ce018c70c80071c9e173c71181c101ea053c8a487410832031c05a84ad08b644a4030806700c6386471180f500ca38e408680c500ae00746b587371bf611b42348e571cbe00fc1d687390522390239cc08d04421bf239bc0390e1b035404e45cf80ce01841688e61185619646bd806700c20b442e98e6085a30b44267806700c2137472b85270a421c342e7810d0375173e28f806100ce30ac32c86df215a019c0308e630b9e472c498470d8832007c007846d07e90b46030806700c638640a9851f021a1c341688dfb0e6e387c0d6885c8e6f0434386806100ce018c70c815301ea071c8a487410e7243141688dfb0a3e04340638117034200fc72b87c71cbe15b4731873710bb0644694886a8e6f01840338c2b0cb2031c06186df0b9e16ca168c06100ce018c70c80f523d6387c0e3873705a11c3628f806700c624ec28d85930b4a214c314c9010a5a241a168c039022d07be34a84f6800f019c03082d1243e001c314870d1d26375c0f78e0f00c2019c32c81851f1a338c8d641ef80c2397471f84791bae019403180610756384c70e81851af6073c7148e3d1206019c03280610c4a39b402b82d30c1624ac43c885d081644440f791129d4f12f427b4e938c52483a386c62900c21c347294e8f80ce0194745c6b70c4d35e61628d788e1b18a4386921e8ba3174436f4e3f8b26019c03190e49baf018400d800f0d423d445ff4d79859638fa386c0611d7a384a314c70d243e18a42e8921c8c5310643868007243e0b4403391ff00ce3adc0008593030a18a429d8f8c8c530614906806700c618a263ec6b70a391ed641986c48e1b1ed4386841d000e487c03185d318fa3a2c0aa8e9298fb487c3da870d029a479a3dac70d029a10740008007243e018c3da8eb518fa05547694c7da41a35ec77b47b580ce47fa386c00700ce47fc90f8007083a1c340c28eb48e1b001c20e806700ca3c8c13b8f410cde189490c8f788c53157c275851d19c61aec1a64007a43e001c20c801f001e031c05a8d790959001e003921f0036003c81a82d10e1a18a21ccc3990dbd028616980a08e1b1c3422d847900ca018c7528e8f08ce11b40e78eb91cde1ed46eb8c7c8f6b034c04780651d4a031402b801d0f6a444489491130fea0b2c14c82911d4d47e61438f908e271c4c36250cb80ce018c34a86890a3918a60038629243d3ac62cb88888c53432c3144007a3f2483c16884790832007c007922707ea11b403280631d623b3c78f8e7d039e034c00382771e79001e0328f1f00c63b3c00f800f07ea119c7af80570cde3dac7c682d31bae05340035227a43e13bc758521f85a242b62c98d9e9a9f031c062801f246242b400145cb883a107c7ba42d185a2353c2e5921f0832107420f92210dea000436f522384ea3ca285ad0b50bf948869088dc4a43f172c16886f5243b00040338dd30dbd486e6d891c6a433182c43c45cb85a2353c6cf920b242e0dec20c92110b95485e03380611cca106c72e437b80ce018c1bd521580c2480c31d5213a0620c32908c01f001e1a8434f83f89a9f0b440308d4f0b8e39aa633cc670c69483600d800f0d42049a901c0c700ca018400f91efa46241fe00486609d7f162483f4ebd830a479a6a7c2d11d7a353c29b841d00ce171c75f8f569a9f0b4475e85c71a9d479e29b8f8ca19713bc75f503589de3d460c281269a9f10642e885371a9e3d4475fc1851f19353e000801f001e47cc1fc460d90a624c4306860b0d7e20ac6a7893485a30b44429893123b624d275ec62905a2106406380b500ca1c3420e841f1d763ad47528ebd0b8e12b422d84671d72432c495860b18fb480c75f465f8d6615043788ffa8447088c33d42d18b6a0b4432f870c800f1ee48888fdf2226001c8a4470d80c2384a32fc70d0b6a479c42982d100ce018432f8c2b1c9e39840c28ce306a51c362da885305a2031c061806700ca018c030851f0a5a148481a8907128e146c8e185b30d7624ec45b865f04be38e232fc2d110a631f432f851f0a5a148481a8907128e470c35d88b70622097c3c388b304f9197e168920d23de1c34305865ea3df106442980612416157c73691e70d42240a386c06500c238f232fc2d308f6194c908885305a247bc20c806700ca018c03080571c3a39a431281c123e2197c42e8e5d03de0eac386521185a2483e0308e52a41b0b440308e53030a0b44905c0611cd148262ed86470bed47ee3628884a3df01842e187f923661d340b391ef23f639440bf8e20a3f706140be8e26a3df3e544424c7d85a231f28d4c5e30c0531f663e867123ce018461c86de9dab1a54344851898fb01940308637a35238f2316cc7d0e310b4631691fb10a60b4476a8efd0c6e40d62968521120e3df635b91c29dfb) (ReplayFast.packedGroup 6 0x1fec764400780ae0b44003810d03d202bc0dd8419083a018c03084b506c23b4a164c06100c63872111c063242232e2057c06300c2387402bc223000202bc1bd8e0f0832015c3fd85d30d421a742af4057815e001c111815110ae0b4420e805706f603d4086841900ca0b24753855f10a63bdc79181cf08f2036413b8d851e820b4c3378f788593001c111815105a2107402b837b0b6a171c77b80d90591088e02b80af06f6001c70784e9029e088c2e984428447043420c822308033a9c2af422388021a7411144e980ae02bc1bd8007083213a42e1855f10a615ac2c990ca8b870434753456b80c214ec4358feb10ee0f3472e44e9815e0dec2748541110913a61bd851f015e015c36288330f7e20b48178007021a35044358423079a21dc2e390cb0ce21812201c5890962137a02bc41924220dec70780070b9e015c0a88223080301846a78568844701843fd8e2880af0dec02b853b1c1e0dec02b86c70b9e0f1c057851f00ce018c435854110e6214c2c685930a3a12bc26f87d50fee171202bc0af10ae173c20c83c706f6147c00380f51c1e0b4400f800f110a13a41fc83f50abe178435f883310561efc44485c3233621e42008403084600cc02b81cf039a486a02bc06102e616d4908806500ae45243a087490f621bf43fd84670b8e3bac77f8efb044615ac2cf45c3815e221400f800f083213a41fc85e106f6147c35f882d205e1a24338860289d302bc2e7837b0a3e001c07a806700c613a42e5887323f620b441a92050fa2170c2e28593039e24e42c3851d0e821aec8628861111206848c445cf815e0dec707841900c2173c2da87010abe05cc86b83528e03173c2da8007029e10641e380af06f6147c707806700c6007c00786c710a6164c2dc853b219614741fc886b0c0612bc26f87dd0f1619c611c830a8b9f001c0a780af06f621cc2a08007029e02bc439841903820f1c1bd851f01ea0b4400f800f110a172c1fc886b22921d243d885e10b9e1afc23c859f0c1b20b4205c5890962102a2f0c6a30d4e466c43c45cf815e0dec003814f110a215c0e083c70a3e03d416886bf106620ac3df8f9911121bac373847b05aa361406c84228b970a2c0034445a0be1b9a146c6f706a50a2e0868d40815f001c707837b051602bc22285cb0832062c0a6828d08b6173a2e8cd8f0b89173e0308e29007203d471145cb8ba2106403083611c01111620c837b015e119c14640af85160dec707818b029a001c07a82d10832031c05a8061088a178422181c1015e12b422d84690b9637e441787368b97106406380b5095a11a422d81c101ea018401f85cb22521c3470042618d0619f428e40af829a062c2e7844301ea16d42e38701075600fc33881c100c2116c2348261015e11e45598dfe84c3019403080570c1a38cc1308df68c1b070407a806500c203745598df50c1a37fa380c1c100ca018471b8e471cb60b1406e84791b0919c6063801f08a51786168837b0516173c2228e0f0316053400380f5018a01940308057003a17847128e3b1cb239240e083ab007e03742e591290dfa1ce410e8e431c5a0a4414c82b5013637f2335c1c11c7d18a612686048bc30b44707837b0516173c222818b029a001c07a85e08c1b073c72045e180c2110c0e0860d0bc20374725460d80ca018472582c51c7917862398d848ba3031406191730005173e0638061003e023c2e792310cc1173e2e7808f00c217442348e668ba3106406380b500c212b442c854f0ba2216c1e48c268b9f02240308e008b971d048a444458516018461c92031809110e0308e2885170a2c1bd8e0f03160194775828b05a210741bd8e0f0316110c77b800108324844602444385160dec707818b04ee3bb2146c0c7016a007c00784ad0a9e0fd2145c2d1083a001c000814d06f61064145827708860a341b084450ce2372436f444588320d847a0428d8832031c05a84ad08b6015c13b841d088a172c73c828d04ea3c222e5c1c101b203d43378e7f1ef211ec8fb44458832031c05a84ad08b609dc01980012422173c3a091290e1a301473d444381b2053400f800f0b6a171c2a782c9093e0fd2164c1c101ea0b2449c8f7686c3484470f428b85a21074003814d06f610642a181c101b200cc28f80f5018e02d40328057095a116c2e585e108ce183473b8f270e1a1cec23983b10e4a1c8439387010f5e1f043af8445088607dc145858706c11836044808f1ce917860328f228b97031c05a84ad00ca11b4791428d81b200cc007801d0b9e1d04894828d0135102e3ea84de86f7172c003837b02a20b4420e8033083e03d4086806300c2015c314819110ae42b43068d410b4a21ac444886f0962162426f87d30fc215c42b984730762071c8a487410e921bf43de840b0d56178433d462990ba172a306c2d1083e3e222e5d0ad05a2172c1bd88530832107c20e92210002019436f8f291dfa19ac4a3860b1f15172e16885cb215a0dec20f80651e523bf4306892a8b97106406380b5095a116c168837b083e1074910800702a2000407a810d00ca015c36288350fa2172c79489011c3e3e1474184730762034c13085c3039e47da1bdc007241604341bd885d00ce018c28d8d290b26214c31485210a4e24c21bdc153021a1064033806300c2064428d859306f6397c2d292172422387c8f58e569cbf)))) (q (q (ReplayFast.packedGroup 6 0x2f62953c6b90bd61a6a952cbcb0b0e2f72951c07302cd4a7e94f85870b1e2dfa950cabb0b0e2ac294fcb870b162f1a94ed29d15da162c582529d8b0e163c575529b9702162c5e052998c96291a94bc51f18693fb67f686bea51f1dc4187cff70fb60c3c94785faa52b0f1c93e52939f461afa91cc05307ed29c65389238a52308fc52c4b938d4a1a9c5c95237a46e335a2e5c6b70b9549863239260a51f0f1c08684f68b7b0d9494785bd0b6e0e248d7901ea51f0d947c991ad105616e47cc901ea51b2f7c2c78b8ca517015402884f6a5132e942c58b74a50f19243238b6ea50b11fc6dc5283946e161c51c52738c8e49ca388c7110d814a063338212a4ff3fbc679492586ca249293ec6471b564542923c2ed248d43ce3278778900f43cc403527b8b1216445bc52799fb2454293bc20d03752f0e2c4858d178549d62c4859116fd49ce2ed82430bed49c602a83f8a4df195435586e6a4db12c46a5526b904a33aa934c3cf1a893e961208fa496ef16242c8858d16ed499e2c4858d178d49960899074a4c7148c55d52618c96282a92fc68d0d2e1882273d07109cd497631e88130f8a3fdc3f4877309aa0c3292dc5d90d4e3e9292cc6af0cf533f6303860307de33f292bc6b9067549562eb82390c051ff62a487fca4a7357428952518d2e3faa81fc6bb207d493e2ed86ad06161e1c3c087b70cf6134c66b524d848a492e3cb8f92a4931aec0a18516a48f07a41c5524587864872921c4630f9617ea920c557204d48fe35386c0a47b148c64f5157a2ae1b6291dc7730f8a48e2314c6470c510f0e0158017078548e62ee86550c792e26078830294632e24327864d14612e2652e8651171118a6325864914590f0e1e183b70c5148de8ab8808a46b0bb415c52338a4641d2916c6490c8e2bba83ad07521a148ae1398386a45319243238b80a44f19243238b8aa4430f0c2f6521f848633da90ec47f08a5486632682c8a42f0ef42438452a42b1a943558be8a41f001c46d520b8bb6191c901cfd90bed47fe2f186b70d352406480851aa3f7047401651f7a3ee2d3c29989d4a3ef14b429889a6a3d712549174cdf87da337a64ac7990d4a32528f3c1ab0ba939261af8e48a397001c47651c5800e23a28e0c007117946b61b28e4891cf001c47351878196052a8b9c02700520a5c066922ea10f03240659086a2d307741be516781d602028acc19b06b5454e0148017024d45362918cd10d89452e089830c988f1a74623503d822640f2645c647191545260a18872a25b0d4c69151278d5a0d9437450e58402033a870c10d033606e286dc3c3245d334641688350faa1f4466850bb8d6e144a057c5dd0d4e02ba856c527169919162ee86ab0c8942a61b191c71ffa0d5a84bd22f07860edc7f54235846a089c3015087852e00ac9174c998d4a148c64c8ebc9c8f391c428505f899200b281ac6950d12144a7c6d00b0dd13e261f191309ea31e5c3624f41905a1b02538c6a514e2204a784c82d0d893bf62f18efb8d621882776c78106153b4e0a5851c9d8348044164ebd8962449a75cc4c90d353ad628e8513027a157a749c4c9028e34ca73fc1470992042a73cc597243539d602a82529ccf2f942cb8bd49cc7005c1294e618cfa1b7a72fc01d018a0a5a72ec2fb057d396e06482189cb30d6c804830a9c87332415f46459c8619126d8cdb10d7d19162ee86550c89395e062802c9c97436c7c94e49998a3e4a723d1b3238d390e3f488129c83074c0674e3f84720c4271dc779105a471a71bc5210a462d6a719c5210a462d92716c3cd19ad389685d82be9c47456427348d7800e235a70fc6a5193d383e85286c49bff0d2c6d24dfd9bea338a6fcc1e91cad0bc616182f09adb1ab46b648b1838a22c26fbc4c52299373e02e8dce9b8303646e0473b8c8e1cea380c0910e0136ee28f91c08e73017439c4da38b12421a67cc64722a533be35091669293083c4a4440988f61022673c2db1b75202e2c38cf8900b04a440540d181de03423c1c2cf100900c601887828afb077c2be4ce58dee3b0266bc6471b4533560f091868feb0d9480f403b80b600ea3f7c0d30fe9038e07187ee98b3022c36a808f19ce3f8c672808d19ae42dc66a86ff19de1a3c3438c589beb007406282970036030c82690e100c6018425a842f01f6019c32c801f0daa031c917866108e648540328601058a071c001912d2272452c1c0457b83be15ea6f9c53b23891ece02187b29b1f0d1c6f94d4f8a7230d265cc49105c6033a62cc60b0c5621ea559c245055929c68d986c0927308941344901a25605a2439c5470a35217616c826e90b7009c009825290b3089413648578d2e189a417c69906751fee84b80748fef12443e9c1e50b651ec611090a88f5f3d7c7b586391e691cee1e78da28e4f1ae42f186208e1b2edc1e78b908af704242bd470180c2037c53845e182ee10dc8c945cf897e16022e5c69b104e171e2f5802c888b1a9422245c3864e32122bec4890afa16ca2b5c10522dd13a60768d090431110e07f832318b10dee35b862086c30b6413542d18c9a17d2164c6a70bb245a436042238bb202be36088251059015e439806700c6148c442851b0b26214a003c06305a2015c00382c9083e3b5a003c06300c2015c25a8e0f05a2001c0578c030ff63852057c419083a088c0318061096a) (q (ReplayFast.packedGroup 6 0x148c49a4f478d761324183869a870b3d1c7b983851dfd4fae7298f3d04ee3c7a9f3c4c3005a0474279503796d640dc58b52fda7d64f9c97e48198fee16cc0f18818a7e304fc0c853ef8d7640e29f6cd3b0abd1c4e3898aac96272c4c5728b010a422c5a589cb130a4e148c56e53eb96d22efc2908be6a7cf149c2918b56a7c72c9c573852716054f261b19060a06f4f8c9e44b21a7ce33cc41687d50806428453a460d964e2c845818b0f0c1a40da78bc36306ad391678b8f071c894fa60298126a7cf428453953e5829234ca9f1cb0d0b2e2c5a9f0cab7153e2ab4548933315814f7e05d80cb04314f7627993db831606ea105c0810416020a872c20b21c94f660ec81b4a7af06dc0bf81b8a7ab0cfc19b8353027e05c40b693d3a09606ca1e2c4c707894f46185836313d5469e8d39126a79f018c7a68f1f1d9e0c5445093cd86c622e29e5c25f1fd14f2657a8b0d16024ccc57253c786c6370a9e2c5231ea14f0e12f8be0a783018c061837d06694efe05181b69c8f13342c04d7d9c8e35f2856d0ad17494ef605182baa7770d9483053b981460bec15d528993a614a45a65275a4ea4a229dbc6a524fa136471d53b5944a14cc9d9d00f12ed4ec69d885270a56259a9d8ca170a6625a29d7d3af0a4e14ac4d553af967e14cc4e153ad95ee149c56d53358962162499a53ab8d6e188a85ad0b506154ea628c8c1d0a254e9e12287e2911f001c44753a385064e8a9d2c9d10b1626e29d1c43b0c854e861228a64a73f0d4c19d539d8bb618f254bc5890b222a5a9cdc58b193d4e6616d837ea72f0f1c1645391879e4e429cac3490d994cd699a883ca7274e4c2c4858b16e54e4e5d1859116f94e461e68b32a2030f2c88044a18ab60d22249c4a10926033a9c7c5970b814e3637b83a4a7134e24960500587b640128c3d337230d4e2e37b8ff3074d4e2628f84f3021a401a2fbd1cd0bed4e1e35b869b0b8f17a42e34fa58bb6191c7d24db18d4a36c29c2c7b50bed4e0e8e68cd6a703091484d4fa38c8e3e8a9bfc51f1a514df629c8d28a49f493c84d47e98d5a1fa29bdc64f0c8e29a29bcc59713a11ed63db87b4a4d71aa493550918c9e191c51f4fa38d7e3e8c848506ba0d613929bbc6ef26d1499e9338bae814f029c0dd5375821a4dba9b9c58d0b0e2e929b8c19b03694dbe29d8d288b3b08fc177859ca04b1524812536d8dde1ac49b5c3450d994da6359853b1ff51b462a286d0a6cf16340899156a6cb16349415363a34e1fd29b0c1210aaa13ca9afc65514194d762ed863ea6b7090c9a95359868a1b3a9abc58d0b0e2e729aac24526a74734848535181ce06ea9a7d01d269b35cc186534b82da05c40da53498226401a9a3c0e7010915762ae9026946318a45184fd99fb21cea4a7c5170a3212342d947e7929e1f9a9a2c1b5036e4d0e02581268f430b9c3d044e78226139a9a0cfeb00aa093299fc52f16814cf606584aca67707c44b553398dde06a299bc4891b7129c6263869a8ac7158c53853358fc215ca87bc1f121ed4cce1e48521202a100a3ebc7e50fae100a998c04f03714cbe08990711b454cb688d8feaa0b3015482c83f4995b062c656532b844a189a994c779109e1b9a993c779109e1bb2992c4c50d354c8e2448452a64308fc7a8531f8b2616fa98ec5e316ed4c6e0898da2a2131adc884531986f64c5e1738268a5974b2c70f4b7788220dea5b5cb7716d54c56258843f0a420f2426f84610fb31f0c3ec503b8d5240ea989d3130ca219244fe5313953a192c4f9503ba076100a988c3c908053fbe7f786bea61f4c3c3288649147d4c3e5b8864b144d3e860a18818973712c47d04b6b9736163c2c38b6a97372db42c58b9a8817102c965503f8d3e40fa64cc43f19314b2e96586490c9628a27e2c4b11f894c3698686490c9628aa986cb830ca22952985cb6d0c922eaa984c597140d4bfe97f92eaa60f148c293852b13494c162f3824ca6073f8c2895301802e029c1f791eaa5ff14942948b54a5fb2ebc2968b42a5f72ebc29889c68e272b042908a9089c71c4c27152f98d520c6a7dec1691f794bde2c6858917892c4e5898af8a5eb08fc51c52f385de0e1a887cbc509622eb2589c52d15b129de53b910f16254bc6552852715114bbe2c6858916094bb63d9818ea5d7276c4d685211389219e0038866a5d3161c5d14acf8d4a1aa43538acea5cf026489750138242404c6f481b8a5cb030c2d990caa5c7075c0da52e1816602f410c8ed0a5bf024c04881b8a30f3f8c6dc91870a3903860da81b901c208628f5d1eb08dd0a4616b8290a12b162c51541f7878a00b208bc117212a07da96ec78b0b1e1b6296dc3eb25b30edc22952d7a5ae19243258a34a5af29ac3288b96a5ab14c429692d3a01e26ba968c5310a5a403c4d552cfa59e19243258a32a59f29a43288b94a59b08441d25277824249da965ca4b0ca22dea964c4af25914abe25e92ae9c7f043471f4563a38e38ec4158f990ac649ba964cf9b09ed4b1e11c9136a58b066c2bb52c3847e0c2a960c6a9193d4afe2f18604a57b16342c38ba0a5770edc22b4ad38d4a1aa456952b98d4e327a760cec10d894ade1ae8710a56b147c0868d28a51f091494752b38b1e161c5bc52b18a761cba957c53b09e14ab616c8672a5574aac2c5858717094aae5e2858f16f94aa655b8b0d06ca) (ReplayFast.packedGroup 6 0x1a1c348842f030a4d2c1aa894f0a2e07941e8419f84261ecc871804d0dee0e0c34f86df0daa195c37d863508b200fc0cf824d053202ac17e92850c76000c33082c318820e3c1d68601036a44e484f82f301e61ce43bd419f9fb606d4217838f033d3f6e01580270daa412c84f80cb11ab48c40014213842623543d9869f1fb60484a084fdb8426350446a42138426181c9998249014602ac02688d504263fac34a85e509ee04747ed5333809a4fe2978ca4d16422f52954d2f10a5a40b281bd03716d64aa41b28ac10b2e4f82856d3331445223e44792f323814036806830a97eb19544714b93a4ea42b43bc882d0d8219dc5c986a71f522fd2a10ca4b0caa2922a0fd1b11b3d5076172826aa8370ba433446e7a0a21b9a45ec8bd111d50662468416a0a341449af82871645505619f834aa827046408553fd834606d40ea810aa5b74b6c53648d5a82a013446a93f9842609349b9c5e71fd5440e8818a409a5b1ab46964ad586be2b522ced2fd0b394c265899373261208fc3735309847e4b969848a089d6b1a2434a8eb525c916769338f3f25ae383c2ce4fb186c60e2253dcfb125e519068e38e45105a164c902857f0b0210ec0cd8641231229ea320d1c7105a2044850931314fa19044f748d584261a7c46a8d09241f1a3c7f548d5a826179c344869527f2029405582130122235428f920f281a4ff48d8802ca41f179c05280a30156506246ad4130bce4fe405280ab0122506ca06802d2396239c46b8007238a235490786490b1a387a7edcfdb0959506e055941327f2179c05280a3042650668988091282f30dc344869525ca0bc475a52e59fb64b9401654158426181aa09c2131fd5503626681a727fa501e9918584a7fb15fc2c08453034e3f6a9fcc213279317947f548218616208469653c1834a16029b9c7e3206d40b65428a890a462a4278ed3ed2255196678e8672846b1a947e68cf28427013c3d980910d3e08d48d4902d0dea20e40518249056e1b7c06886731bea1b0c1ef8667005a033c109811d280d03466a9804f01221a7c05580a3056a0adc36f83f51fce19cc6fa8661000618d484f863b076a023c18b8bfd01a24d1421791390586196425a86e1029a11cc407510396022eec590c28727a10cbe3528cf310563e64374835d067e2c82184c6b70b961464313832f061140b641c910307d608d48d480a3049240b49b953b58d7234ec34d5373895a033424086250e4e09a2816c0a320594bd61b1940ca20720e411a86b70bc6013c05580a307ea0ed4310902d8cca12b2590c4450b262c823eec34b0fba3d32783d02d18b93c0e97e926726e619dc7818bbf09622f62781c6c5193e20b432587d5177a100c5eb4a7f847e39623eec7dd06c62e8453f8b1722062c8a3eec7dd1c8a164c3728b2198ba2c82722c7c727f91f763ee8b1296434f245904b9f9c8a38ac7838f028b3b4b6c5cc8b270b3a2f62582c4bf0afd138e362921b09c62c144168b9f205e165c97a51d386c62c4a3eec6a5238e20b4817836321520c2c14d871089bf137c3ee878b25852e861b18b00973f2e8432a8b9e960b1b1441687d5205e3e7422291d325ea100c1b18b04a5eb4bd418551d38b2e474c1b18af6a6e7499c9b98bf9276a2efa9b9c6c5278220b2933d37324cd4f063ea84df0ef2192c5de4de3817202dc1be48bd91ae472c00388bd11c6236c473858d06c6378a9dac64b1a954d7e8e3933f905a40bc96152db850e2fe295cc2990d8a20d43e8929127f616fa11ac235107140b627d850304553da635d8eb89ecb286c2918a16903b20742224d3b860a34ea7b0c065018a4f027aece93205a33ba41cc04f10710c8e191869a9eb7288c52b8521148120763e3881c9eaf142c27f869a9e974ed453646e79e7e1b9c40e87c714d21954532481da6be283a373c44514661b9c40e8a569e7f29645368a6725ae4fec95c4f3b94da29ac0578a669e73295c2cb8a4c9c8b4fe47224235846a354c799c47f25b53c7624284ac9a770c1c01642f1890612b211ac235056e092405180ab0d3e0bc469d8f1c9e633cfc72a82771e413c7680783530f6612b4066826b27d53b76173826a85e31a7c11a82b71a760ad412480a301560ee41784d3b8dea34243398c73a08a000a178c04f07ea0ed47f382f10abe12b40658483267d1bb637689a10a622ce2376c52b0a4626921b3cf371ee20d5477142f1809e0fd41da8fe7095a03340658471090a120c135837d0afe34ec001904b06960c2441386ed18e62c4c97e82f11ed61b947a642f19e3a3d747998f691e763d5c7a5836705e131ce76e8f311eb63ce47aa8f1b1ec23d940e582f08ddb0d2c2858c731ed63d7c7ac8f351e7a0bc478f46e78dce1bb43558363163d50062f38602846b1ecc34f9401046a5046684940f86a61bea11ac69f046a21fc602540983e2163c2e253d9a7b2038211ac0ab01460ae411a9408a81b0dac53f540b8a5e27b299fd12b0296146a97fd2ff25d64cfc5d6540998120a5aa03c1a3036950068079400a80b1924576540383c20df2a00c04f01564ffe1fa85e50c054ff6222921b06d629ee53e865514f541469fe8b23162e2c7c57a926f0b1e192482853fda38e20b4902835aa7f716342c78b74a62b192498a53f984f209cc71a53f7846a0a5a9fac34b1ec54fce0d18119040206ca7b9c90b12ba))) (q (ReplayFast.packedGroup 6 0x2e1a26ac0970eb1095612a90af23510956035825523963034068869f0d8a13544168835106e40bc3ea90730fa21eb4271846f0c1a0fbc36a8a130fba15f4783824c89c70ee42ce8f3f0afe164c84f44d59d2a01ac12a80d10d8a20b441a902f240a1f4496184d4865f3a541e1932309c50956035869f04aa44c48d485e320ba0fbc5e28229049a00740118225117a4eac329906106ba000c1e386b70b96189c287832e917b46a482e913107de0934011801d04522f1434f8e950dcf1b54887457d88de0f7430186950b0a3f0c0d38cfc89c70ee4922857e84ab138c36a806b117a3034068869f1bee164c40e8e450fba157c280850309f6120c7e185b127ae066c2be81a70dce11bc1ee83ef1a76095475a46e78f8e1b9a6fbc4e318ba138c723806b117a43ec1e18df719fa08e4781c79719e537de23f910c89c737dc6068e9501a2125423783c700d63c0c3ee855f09c616cc0ef93d68fbb3d1474182a7053a3c4c7138f3689c701ac0688e951bee11bc1e38f031f764c043ee8f1d1d261aec25786950d32180c126822527aa0d74661907709c51f761bc87dc9e0733cc41687d5103a4b2c95c8a069bef01ac5b580e29427290c52c858d263e3172493c6d5211d13565218a5914263cec18684d5022604344bb8df70b2615f449385c09bef333c6fb819b13fe1bfe1af83588c1b0344306846f078e3c0c8c2460d80d6034421d83c323d60f1c3068f0303361bfa965c6c510563e6441687d5103a4ae45249421278d4ae6201859714714a461b18358a13f1b14416902f213d2826502858d1411483e0db884b03711836306830d021a06cc0f484b7230b290c2018a4ea2f74a4418551798b1a163c5745165816602fc181515b816a0314181510d88a617946a84c0d981a456c0358c0d01a244340788303017e11bc7dd83ef07ba22f41448e1b215e3ad63018cfd0d2a179c75a81a70b093ad62d98eb4a2c70cdc7d08352a2b744c48d485e307de093411291358cde4eaa887c4c50b95443660684670c0e42be11c8f50a15b1a7c6024c0d80d6303284fd2b90615423e69d90849c8f069c7235085898a45923b7c6df0ede06da2c1c00b0b050a2606682888ec30a1c1ab4703a5fa1d84381505da26241648d4420b8092082a79cd1850ce5038e2ce930906c6038a763d1cb238247140038f9d06ca229270dc0c9215d36566f18d94981b03c460642dda30a0b7237fca431912293a144c0bb060501ae068869f0dee01ac10a8d09036e06ec70d917522f501ae37b838301a21a7c36f86d505120a6417e8645217e0aec125824900060e9485b82970dfe45cc105843b1fc6421c23f910d05821b8c825863b07a21ccc2d9847b18b2456c03590e885131bdc34f86df0daa386c10682110406021422a82890c763a340018e9588fe0f0c9174e8d84ae421414e863485130be485c82890005386e34f86df0d1e1d6c70d86049c4f089c14a4e1b836e06ec7ed87f084531a5c11493409c2306cc0c881db2095354e0ed81050295302605c8c08998707748254c79978a412c633c0b726792f160138c7890071a94679882b1f3246d4374477b80aa3faa3adcdf5036e06ec0498fdb020245d402980030eb30edc0164703a61a38ea0cfc5932435038e0cf930d1c3e2f940718a56833f1d6c381819f0eb1038e8878b8517c22f1414380e28ec3148c9878e3a84272efc1098be68eb7486c2cb92ca8eb337845ea427184e23a5470881551d191d5e12f8ba88c8b0bf415f427184a2386c0ad8ec684a3053c0a88e2684272fe45b48b99262a2f62071c43f0c89034610986f70f661a7c06886df0d1e1b543ac91a90c0a346402792850006094410a80e30b2a0e3431d877b057244cc7dd827084a3084c37b869f01a21b7c36a868f0eb2346494280030f6609441c786fa84a3084c37b869f0dbe000c3478605009e346412880e399ca038c056425184261bdc34f86df0f66198404780030d1e18141ef8d190b2a46a41c1838d0c7644e43bd829901460ae43848c09050637bc7ed91790c02094489a828510060b143ab90e88eb3084c37b869f01a21b7c3d98761042a1d6c63387b304261bdc34f86df042a15a42da90e30c6a02341c1838d188218ec300916b227201741108d41035e0484398834f226a0c4c1ba913303f61d743ac91630f82098c2388cc298cf013437b8ce5074e0934112908f20fd1d8610986f70d3e034436f86d50f661bec3ad838d071e18ec2b491390ec210bc0da82510e621b2c89984b512b21fdc07d88b10dc11d860268691035e3f6c27b824d07d6028c32c42518daa1a1c34881b509de1cc4899913128361fdc128475b8dee1a7c36f908f0005067e96787030b2e44943558de117e5034610980d1033d1c2637b82fd05721d9c1d24703946629345208f39215911669868e1e833f46a437b83830f66024434f86df0d1e37d437d85950c0a354c001838d071e18ec2b49139033e06d42178731037e12d407d84590b6a07ec3ad8761218a1c240d087f30ef60a6405182b905e62ff46f787028ef7095c63344598d0e1a448f8905d0a31067e6a98003213e3f6c7f380ab052a319a068c2130f661a7c0cf8d0901a2483a0cfc2130f66067c068c6f701a220e20cfd0e304261bdc3d9869f2262067c0d786df0d221a1c37d863508b2157c6cb802901fe200c28c44598daa) (q (ReplayFast.packedGroup 6 0xf0c24f806b0786038c28f80d10d3e223c035856307861bd407193e3248a314496b851f24ea1de43d38b930b2617540f4820f07160bbc9d845638786127c1e180e30a3e01ac068869f111e158a155c287055524062c98d490711223e68487030d2213c22b1c69f0786158c422c6d51a11158e2b183c301c6147c0688feb0772181c34485e50bce2f141268051186e144c7db85ad27a5158e1e1888f0ac51f762d28cce8ac741641e186f501c6147c03580d10ac61f7442283530c06179c14a884b9e1e39f41508f34908b3f9c10790571c22014c9ff47dd8a3e4ec41078363033f067c2ea4563a75a158c3ee857d1c7518467fb92c28afb16242c58ae88787038c28f83c30afa4bf41f5861109f22f9c5b48121281515f61e180e30a3e137c03580d101c60f0c2be8b130dcf474c2878f5a8afb147c2be84df87d630d21e1c0e307864bf47a584df0c234b545f1917b0d4e40c21e1c06b01c6147c06883c30c22358c589857d0c823d6a308c06b108a1b9c3208610908b0f0c03580e30a3e03442be906512760f7c1f881211e662c142c988450a3e1a242f38dbb27cd211628f893b02420d4c36a869f0c0608a41268225210a1f1c53b852d0a6226322becb13238e20b441b92050f5a15f21e1c06b01c6147c4228c350785211603580e301a20f0c1f883df0a3e212c04988450d2a1a242f384f327ce04846dd484b8a3e06dc0dc901309da4f7c20b8fdd1201211663c86028e071a443ad84f30416212c37d43c396262dac38188450c21038e1e191a9226201542f1869f01c60344126801d004608945094a819d22388487f8e0c8b9712f42e54a139a121a1c361875b2502188a1e1c0e3093e038c1e192d700d6491453d8c51142529ee5938a6d25b60bbc11f8c292585284e9908a3514ce293c353939a88b3116430843c380d6038c92283c30c22314422c4a0d850e4b0c40ed1710c7d11663208b23163e2bd458682870caa10fc2c58d3e878701ac922845901a20f0c67988370f5a20b4902881d0b262c142be8563941a281c5078a030c92158a22cc0e308b2223e9228c508c830d8c28744558c763a3422a44598c8201ac0688a1308b2223a509c3c30d4a1afc41b87ad105a48142be8a0514020f24501464180d619043088459a7264b3c3ac84588c83038c03580d1248a31441e186a50d7e20dc3d6882d0faa4814320857da3b63ec42be9290917b048488a488f948228cc1e48a228c8328142018a068a1f08fc53d445996022bd411f86510b22426a211c29b070d0f0e99f8cf2854b150c2d285d481c70a948e580e301a2108c287846f012e0f0c8f584bf09ee337c08e84588a1f4b5c320850f14d9190696b888f0c8212fc27b8feb0c0e0494982488f946a29642c78e0e88470a9407191cb078e0fac21192d7111e143e5f38b99047e143a447c3eb25ae0fc41ef869f0c821b5483284bf1e6616140d3802d0bce180c11c822b0d461efe3cb86be8c834a7c84e44df97ce137c5cc450f8b1e426a211ca6d144a1b1441987bf084601cc9d942a581c601ac34f82a5226246a41e383eb07e208e45e28229049a0074011850f0daa12fc2e5450f9e064b3c37392f125561d649678a6914661dcc21f8a80854b038c03580d1054a0fac23780970786128c8f584bf09ee337c08e812101020d4c22c801d00ca456c1268b9e88b34dcc01642a581c601ac15284590c221b9c42284bf09ee04349a6860c88b3038c0358cf310563e6422c850f248a2c142c991ec8a1f223c15280e300d6116425f84f7024a047483286d519e620dc3d6850f117a0f0c90b9323005a19042f38f5c917b12fc58285850b26066c828488f854a038c0358459097e13dc092811d20ca33cc41b87ad0a1e20742c98b05078600b42f390af0c09116622c8927253a223a22cc45925ca2072152c0e300d60a9430886e7108a12fc1b1860d0f4e4814799916d0b09211696792ab0eb3211430642a581c60f1c0358759117a2c142c987c719e620cc3df935f054922f645e892708b1259614d8356924f33cc41b87ad0c19116640e836320c250842cb909508b122f667988330f7e4a74152888f9c3e1f76328864b15e51d6679980e28dcf284458b8af509bf08fc185865125b90cbe1418356854b28042118073201e259212ac6b71d71038e12a80e317f229b45df8be70c96163484e40e381c6095403591c501a21a7c152913123520f1c1f78239178a08a412691030046137c373832e89bf295c508836322821634711857d20190a960718255238a01ac0688611054a181c237823908761d62152c23f07ba0fbc1e3869f22060cbc3ac888f08761f74152858d0bfe093426f8023095e15fc2c982ef2376249c84d864b15a11d66881875906c629ea308ca1114ca29a41b186ab0bba1954374884f10a2215481787df0f5a0c2c9158610854b440c44787dd0b1a0a94185488f96462c5c325830b0b1a3f5a152c78b205e1b643d382a506ba4bca3eecb2117c90a969e88363054a39c23accb23163e192c35585dd0caa4972197d10325ee137c25892f11619038e12a92cf0b3a1dc47fb80e30ce2181a071c3b9065e01ac12a905d01a2416430185e507ea014c071857f0906206c0dd40e38b3a038a306c36325e516762ce8bad0b1e2dca2cec58d0b222e122bec19b1bf1143e8e08363111d138e9fd8baf0b22) (ReplayFast.packedGroup 6 0x148c7f64ea3920e006c00791c50a8e22140938113116e257406280c300ce01941c0830d06d61e047518eb31f32182c6e149358cfa37f2498c151029e38a2497c06500c624ae34b86890675244681792c90cf5236e2a28d9e818f031c49880072672236a456c35f0635031e456892b0d4e031c7a048f58dee0bf4339463d8dee0bf48da40c7915a24ac35386c110563e64408800711b6127447a89351256031c062806700ca018c49786690bba195493786490c7a3cb42c9843f237a34cc2628910915b019c03286250ca624d47ce835d1e6642844564f3380ce019403186b900d61a5c19f4f1d87ca44c2783c233052d187e30f8edc9baf053c6eb4ec7815611ba75ec64727393ae6323935c9d6b191c8a8470183ca1c024a4c6f11291210e06a88428d9f1ad437883450d9d3abe7f180029d2b06fc80c400588ea0012407c08b101d3a4617d82f5019d3a362c587709ce3011403f4e5d9b4a1b7a367c55b0d9d396e0779176998b33143604e57a69a3ec2728c547032939167578e5102a23b32708c597203d37ee0518e5c9bf301240414df78122025c2374d638126025c2c24d49828e0cea69fcd3b1ed131e634c8d1698530d8c806437b882a19941bd4c0d8bca0f7c7f5457d8afa2bac2c88af697274ffc3034ad58b1249b2389cae10caa2b8a381c0bf1cad187685c800289cb187434d440b842a06ea184c4b109c9082e2c985d481c720b4205930e81a307941be406b8d72189a00fd2a90e250066071806b01a2007c10583eb1726128c38180190df60fac3818249049611bc04b869f1fd6301434a85e5057613dc72f91fa8417007c105913107be038c068869f15aa038c10591a90492007c89883f107be178c03580d114e20c2459384ef1d1e4f9a593c1bb27be206a184d00f003d082e00f80e300d6034434f820b0e06092c5c983091a1231e404186fa8613034403580e3003e082c5c987030492092c53883091ec22c9a5facced03ae431a5c9c353024206ec0c584f8861301ac18480e301a2082c381824900d6007c538824b164f130c27b811d279200b2105c01f01c6034434f83df04162b5668486d50eb646ac53dc4570005082e00f806b01a2082c56a801b01863d841a9920f0242412c25f8a7a95ab01ac071801f14e203441ef8a1307e2130c016811d037206ec0828a7b15aa033440d4ad5a2d209ac19a4a7ba7ba0d4a105c06b01c6007c5388a1306960de413693cf041529c696f812125c1082e07180d107be284c1f8802d023a06ec10586fb14e21a7c07183df07e20344509802d023a06e40dd81d300d6403c2744a138bce0924301430994f6472a085d0b70212188a00fc0e301a2042c8d485e30492007c15d8109216e4eaa084c667052d007e0859131003e0f748d480e300d6034434f872d061204241a98ad4861330143ad91ab000504268d4872d012e2b548d4824904960d2c90786b9233600b469d93f302123324361903e803f038c08591a90492092c2f1913100d61a7c1dc8a1301060d4c37d8d090abe3f9c1fa83b5003e00941844a13821644c407191a904960fd41da83b9049201ac068869f18f2284c15d872d181a2b5637d90ac8217038c03580d10d3e042c1a98b930496084c04186fb1a12092485682bb052e223e05c8e5a8993074c8254213837606dc0808d968217084c24f80d101c613248e2821317260924125888f0576025414b80cd0216038c068888f057613248e282131726092404a8283049608e41ee802d023206e40cd8e58911f1a7c6b1821301a201ac0718b931bda1cb4125869f07ba34fa109c69f01a2038c63c8213057e0aec1138a1284271324071806b01a21a7c17b8b270c0e092c1248ded18f23fac34b85e5238a223c9f782131f86503401642138b3a2b541094b2789924714071869f1fce2fd412582490e5a37b426a8c2895ab0d2c1bc90371e9917fe56a8b26899317fc07180d117ea092c1248d490576025472f8297019a1324085c46f1fd61a5434b85e521b600b40d3810a899317fc5fa80e3049203446a482bb052e02e400c8e5f1bde025424f824b00d60f7461b802d099230349f54d498d3e35246b1cfeb0d1e30126a4c0d100d6038c2ff8bf50d3e127c12583dd1bda1cb469fc2f71bf60d2c907888f1a7e024c0338d3a9a7f223c34c8c0c98f31bd41078d09037606dc3b786d50232330c53bc0cb0faf36e400145ff81a21a7c2ff86f5041e150c2ea85ad0edd17fe068806b01c62e4c124824b047217fc7f586970d12179463c82bb05ee37b4447903906f23d3453b83630fad223e1a5888f241d31e604a8e5f052e00b405c940d282d17fe06880e31726092434f85ff1aa2284c15d872d1bda30a683f8c04981b0d2c35d81430a3247c49ed4bf581c603445c9d4010ac529ee0038ec717ea239a085c119027a042a53bd2fd1ea129c615d8a1398120a5a447d1691f411f5e5898f028e070af415f860505ee179c14b46e78d7629c20f3c11903cd172e78992231cd1158e15e82bf05ee0a5a1e1c7d71d79038e1e191310ac646a402a80e300d6034434f8bc5049a08a400e80230a3e1c0c2e54563878644c48d485e301c601ac02a823920b20934112849f16264bf43738b1325fa4eac352865308b30d8c7c6830a87870f0c24f856300d611645cc8a6d0ca229ea22cc69f0786211403584590ac7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36b2394c51f0cfa1a0c28c842d0e511cb634f804704a6089c12787b30e5a0aea3bfc67d0d061462394c10d0f6606ea088c2431475026e4d8815d1a2626c404d852b0a62057c0ae810d022238c44eb869f0d42090c5d341119362026c295853102be0574086869f0d3a1a8460f8353138e2e9c88a8bae8137057c0ae8153021a311c08981111926026c4e081ba81370e0c350869d0d3e2ecc1218e31183e303c1c783971846026c0d690e3180e0d5460b409b98360b1c34f86a10d3a2ecc1218c0f049e0a645fd80d701361dfc3944e31909a34e2649c69d06a632cc67f9037183d311e08689d78d3a4a044e3c215081627063b18c0a936326c434e851f20f21a844e284dd13824bac34f89e1048645c44f285d9239a17e24e0c69d0d3e278412188850dba27041029244938319fc36e869d09362704623834f1fe608542ea83a506ea324a4e0c69f0d423674691805504a600ac1fd849d07f126c693c89d70a3e1a8412189c7078e496c4e09171134214b41e58e31093e26c292dc6a124b6191c4e149c78d42271c352927d1385275e29384dd24f2275c4d786a524fa26aa4ebd279094a134428f822322e2275a940c3531b5949e628f810d0d3e1a844df84dd09a2136c2938523134e27544f191c7105a41cc93c85930b4a486c4e5857303360d8c0da8215132949e633e868324da144a2fbc64f0bed12ee10a85d4801b0ebc25d800c84471a9c111526f88d60fea936c4251b9135ee0e68d7aa4bb176482342098dba0824922c5ad0ba948d63239278a4571b7410481e50ba933163548cc49d6346748c2867d0d063ac406752238d3a1a8434f8f5b048a483e5d98e3717b9472e29391caa3a72d3c71b8b3aa3a31a7c3508011004a024405980c11f860fe48f584aca39714b45d348318d3e1a8441851bd83be06d28d7c69d0d422ab41b58bbea33b19f434181d903aa145a8bfc5ab22fd464612289e093af148c29589d6a30b19f434191d0a2f710b43d951718cfa1a0420886210d06144c248851903c6199c2549170a2ef044c4f24e5b8cce396a8b8c063021a4b7c067515b8d720cfa8a8c51d0a2e14e48c8435b850e0d6a88ac2430fc53e867d0885d0ce5443e78f8ecf062a3d32886c35f1f220e1c857c28324693c2e35086de8bef09142fb4e319c62149c7854d459a8a33aa45dc015117540068578d289f8f10443104f19848617da785c4f1137934fe69f802c9c63149c25e89bc9c330dac35490011f8e471a31bce190c6e38c270cce1904ee09d47854e199e0a09e478c4c47988e0d4a364c0591c310e4636483909c33016c02f8e18a20709cc71e50ff844a31d287dc4bd21b71aec0a18518a18f1a8476c411781ea070408b50c591aa0edc001503b8a4640ea85ccd410a6e42be02984f0a15b0dac1ab50a1812a0b8c72d4f8785c60a5a7bdc6f10a9a3fea793cf271ef6182c7c3509f802e020284ac243047e27e2847c93f048a227283bc2771ced1df601a80748ebf1d7c3be479fa33a05840aa8ecc865709bc135832b045d14d638f879f0a69101e1d88473080d417623f92d8a0a3004c01483f68c3703ac30d5039808e3fac129503781ce075410c503183c63ed216fc22d05be09a280cc939008e02e4864501381c207540da500b808a049a7f6c0f11fbb10b40404fd7876e4c8a2dfc47d0b7d3f3e02d805d063d3e86173826e9f1b050c0cb45f7a26e19d42fb46d18d661b42761c5e90826189a4b6cec30dd525a636a8d568fdb1fb44b6852312d13dce5208a570a4a25d23f6c5310a5628e22cfc59f034243143f64f69898613c21cfc341041a0e7a7aec2fd27193d467ea930290431ab44104f4b8c163d627a0c6ad1f9e407a78dd22717da3ba63268b949d631cf424085129d470eb402087049843108422f8c209b8316ec0e28dc0926b0e5436f48d99e360c547a441f5838607d243bc60510ed1fee06c803b00661fea453c58d2465140e35980c70a06229c2988523126a23644608865a01e219246cc0c70a06229c29885230a3e1aec6cf859311b23a8c454900f10c13a8e1b2921a91b33dcc8078888914f140c28f8935018e018c03088a711b207a42dd81f1110a06444ae810d0d7622dc3fa8947a0160c3246cc935114e257446c85930d7622dc450c7f5235e3ec2281c9351142229c4a38853018a030c46c85030d7622dc4ae837f06ca0d2c7a449479142164c35988d98d761adc6cf91c5128e14e475148a78d662332450c9350036003c35e88a10b26229c46c886523821aec6cf8539069a049c8f048d9926a229c450859300ce018c43991c0914f22840638007114e3ba4758859300ce018c7a0887311b13ac6758886e9dd31aec35180c70d7e20dc3d686bd126a030c05a806500c205340f8821907160d3471082771dd1229e35180c70d7e20b490288a10b261a2c2c0819b114e07c437f8593000e1aec79dc06700c622944398860914f031c0038f3b0b1a163c7a586bb114e22a43c988a49e9722840638f3b0b1a001c2c991ad1b3e23b429c890a9e83019c031887311d93cee35180c70d7e25368788834914324d435d894d114235b4469494d8d761adc351894d06be4f324a6c6bf10561e346d888b9129a097c97c44e19e763c6a07ec0fd01ea138279fd21910ed3cee305844483eb03640fa914f00e923662cb88d89e6700641fb4eb38b1a) (ReplayFast.packedGroup 6 0x22c34f86a1036e0acc0558d6507f6114410f8d9d1b423a8c2b681a0a0f319f4342833904d209d46a3473f8e7e0bf434e9280a0ef075489e473f8e7e1a1434193fc8e7f0bdc00d80210cfa1a0c3a8873f027a14720e6c1cd04ea36dc1928d549bff1a746ff504f8d3a0d4c64650378066323209cc2ff002630e417e841b05ee04e27fec03319053fd62a380808273004c040801b004219f4341842d093210dc06781390a31027e04f8bfa9fa7062c0be8e5b986600cc5ff472d8d3a0d2c60f441ba1923aaa09fc41b1b921a04396867d0cde188417e8ea508321a7c34e86a105fe48441f9849508da127c6d683531062390c04a90a3027e106433e86850d3a1a84341833f18024fb43bf4e438d3e1a8415e8e7b24e120c66f78ded05791cb620d841905ee37244188e43002a015414b82bc88371a7417e829908360164210841d1bca374c75283131b5a0d4c0bc81850316331c64d8d1301ea00ec6368fdf18de0acc15b8d771a723aa4046821f1d46377a20dc4190d0219f434282ff05fa30e4752866f0e5a1ecc0428e5b0c420af46e98def083637944eb817706753aae34e8353183d3aa623492169d4b1a741a58dac9cf700ac00b904e9bab1a740a68dd506a632ca6eac69d0d4205340aa835319fe36942e9855e813f1d0489480cb017a019c17b829908b611bc04f87ef077a0354605873d03a6375272dc41905fe0bdc14c872d0f6602040428045057a004400b8e5a9cbf020404280450f6606240dd4e5b8f661a0433e8c6f193619bc3a88c370282188c66382df00660c4c6f28c6d0312344a721c04f106138c67878f1f04ea394a250cffb09421b326bdce7b20ee38024bcc36312f135368c58e289a3308a41274cd5988e18da649c5b30b06033a623c18d0c35308e7548e1304ee3a9260dc26b067d28563268a14980f1ad49b549d781d2063404249c781d202124e0c4251fd526c6323864f113124562c69074920b3e4c7fe8f9091ef0f9448290c091e70fac6fb48e591ca23dc2c388f291cb162c2c7891490af152c279480d8d7a1f2e25280188eab0f946a745838daa030405e80970126160a394c091012605f40db461f82a23aaa0d0c7550341170e34688568b5f02fc06086688a6b1ac447241ef87d607bc68c45218c8e4d6a247d15d1d69121e15e82bf1cbe428a1ead2931d690c6636b8f188447112c2d3857e83eb1a7c111413381620e9a08ac48f06310446112861e806704440198dac8223147c8c24033822207fc08a851f021a19f43418033233a146420781f48137103c28c4033822a026c0c383d503fe053434e8c39198e364c01980f501b604ca0fac0ed25be121a088c09b022a07fc28f918503ea467433e86830a2e14642468521022104ce03a871921be35ec0998dbd06260e3c1a54521998e19f428f86830d421a7428b8519091a467434286dd01de474475884870ce62ff41738dbd067e356c18a801e890f19f4342869d19ce0e5c912941487ab07fc0fa81150136147c340867d0dba1a0c20c8007233a146428b848d0222061c61c84211b9203bc8e88fbb1cb619cc9128622863f087418541118a3e04340ca80e70f661cb40408d23002201246ce84dd1c8604420ffc115013605c46d641f5822a083c04d41998d5244da08ac31f09ba147c04d810d0e5206440cc814d0d3a045429a834b03fe06ec0da852107aa121c6b580a50d3e07d46958c27056e094c6c1822504ee35320fac3830d3e1a841fd83f30056106412981f5071a170c15c44878d3e093c69c43d58a3e06440da81db020a06ec770869d03320d2c031867d0dba1a0c1ea83a5090e1f2c2898ff30b5e412a243c67d0d063a4482585af0afe121c28943d584721a741a5851f0cfa1a0c1c683d50a261f2c64282b88f971a7c309852324da488a309c243047e29421eac38d06ba08e40ed81051dc2018c09486810d0a1a7435085930b860ae41c08cd5017208dc309804f1bd200b41ea8f4125f9184e6a68275184d148608286dd0baa14842d28cc28a6b026c086851f0e5213460a18190883f193423287cb0bf907fe18f809b0e521a74086851f03320d2c1c181150322053434f86dd0d4207fc1d284d10a42007c55d8419083d148636e869d06960e940a08ee100c617542d58ff289a31a7c34e85210a462b1c20fc1bb048607d4111c2b7049d07d66078cf103ea349a0ffc10d0d3a1a7c1ae81ff0a462b1c0da8243033645020ffc10d0a3e066434e834b03220e0c08a814d0dba088c2ea85111a2630e46e980d9083e01d48a781fe8447134428f869f0d3a1a8400f8abb1582088c8b88abc863f147c04d810d0e52064418f81430d421a7c55382430d3a2ab455791c7105a20049048aaa863f147c04d810d0e52064418f853502521a0c33e851f0a26164c34e86a106262efc8d78f408a6b147c04d810d0e520644189869d03320d2c09486a90d8220b4415902f0f1a0c741ae830b1eba044611f869f0d42044218fc5350a3e026c08687290322018c09481990d3e1b7434e86a107fe26c40a0814306963b844e08bad174e2a94354831f082a3f4c18e835d1fe90c7e5d487570bb2184c18f87151019270668985bb1bd526c628f809b021a1ca428881908a6b147c04d810d0e52064436e85d50b6a1444394809b029a344c61c8dd30066036420f853500e91ca604d872902ea)) (q (ReplayFast.packedGroup 6 0x451a04fc7ed1ee501a669d8d168077052401ac6bb0a2d00c617e8031006a00ec7558c0b1fa600c460f803b807600d434e82fd00d20d4c0c3817d18f600cc6864069806a33fc0348da50312186a034d037007700d407986a105fe222c805817b19fd00d601880f30d420bfc17e803506261cb401d8045201605ac04081830cfa1a0c8fa403b85fa1a7401a83130696323414c803b18b600c4396809f196601a40ff8dfe813f210c39290f91bad00ee17e869d006a0c4c1a58c8d00621cb417f8043006637fc7fa841a806b028401a80310d0219f417b866f00761424310883104de17841948c1e8077028401a81e900620bdc17e803b013e04e47f68c38827319f4342869d002a09a419c8353031a30e204fc06509020684215803105fe0bdc17e8139002a09a41928e5f085600bc0de803105fe0bf47558c03031e05342a181350096014c04f88c882733fb43968325183d00ee33780a1006a019401886810cfa1a1434182ff05ee0bf43108ded106237bc135826f0122005410d841b00760ce4600851c807706340c28c0318561b246078c1717fe00f404680f500761d0437e83ab0762309c1758c2e814302846d6412da06e3692050c0a1006230e2050cc191936306434e82fd006a0d2c1928329053200cc66080a11b6e016c07a803b05660adc3d987411ae234d4891808d043e0b34147803d0dfa0ea4337849d243a379c31c8dd8806b00c417e8035182604b46aa8d4718323ff2096c17d1a8d00d601a812d05fa00c475581430e5904b601a82ff05fa01f4034813902ea323401a82fd05fe01f4034813902ea04b209cc69d06a6413c096c0331b4901a60f48177088100d607986a105fa0a6401a812d00d204e40be8cb318da04fc0c1900a82fb1a740c68352827f413c0c68c8c827311ec0c68c5a80d301a43bf412d80d200c417e8eab180630ac0a681c1026a1d243de866f027e102461e4069806a00c433e86850d3a0bf414c806906a60d2c19f812d18062fec6368bff0e520614033868318024922096c67d0d020bfc3378481085a188c0408017082d02866358cc118da325a034c0310cfa1a1417f82fd05320cec3968c5b196631b464680451fb900d601a803122f630e201ac03118721ecc21b877e806301a406c8dad05fa1a741a58035064e0c941898353029a00c4050813f0efa1c6486f8275195600ec3b28c83035e334a034cdad05fa1a741a58035064a04b4050827519e900d60968d131b5a1a7417e8353006a05e466380d901420bf434e8dad06960d4c189814d038204fc8ca877c806b00c41598d77006201a434e82fd1b5a0d4c09680a1069605f409c8191035e062c06c80348317340c1aa8ccc806b1a7417e8dad06a602841a5817d027236f401880690d3a0bf46d68353025a06440d7803506aa33a201ac03100d21a7417e8dad06a604b40c881af006a0d5465040358386028417e869d1b5a0d2c1898353029a00d46e58fdf0e3e04fc03a413982da0ca409c417d825a0bf434e8dad06960d4c034810d09a104b66d6869d05fa0d4c0be834b00620acc050812d190e06b463b835519220c9409cc275190504b66d6869d05fa0d4c0b8818b06960c4c0a680310566028401a8059006635c4660808d043e03d40e6812d0e821bf41d4869f0d42029405583fb1b8a0eac1d68dcd242e3762018c69d05fa00c40a69280806304fc17e8299027200c423d4139827e028411c82bd05fe0bdc17e829902720ac401a869d036e00c462480d900ea1c6486f916918be070c62d834b030a05b41898c6b1b96310a158c09502fe3ac209cc13f014208e415e8299027206ec04a82ff05ee062c75841398062316a050c40d02720ac473d869f0d4202847218055093a0fea050c13f081a31bc17e80f3014204e4316829901a6114438e462d8d3a1a840a683531b2e413c0af81511b4a41dc6594451881a1144637447b8d3a0d4c62d445188b6103409c82b11cf61a7417e8299243a114422f8031029a0d4c6ce445188a21a741a98da08273103417e8299189a04fc09c4451829a00c2175c04f0d3e1a84175440d856e34e2050c2f705fa028406c80d319e247a46244139827200c2175c3b724dd04e634e814d225902866898139027e19bc340867d05ee0bf414c80a10c461884032848103420bac24e840d085611446958dc523d205840188c6288a306f402c803708a20acc15b8d1b1a7a34d41678ea902c234c4316807488a301a434e8451044a1dac6328051243a4fc41a9904f1b4a368462d815b006e3082228c2991a6a31340b0803085d70a6469c91e9044a1dac6328149005e014417580750e3644a4637884319350bae0b08dd4814302846f68d38814304e409f866f05ee0bf469c91e9056239ec17580a1003a003c63242eb986e37247528df11ab635dc6e98313075611ec3c1860b1029028633781391a720ac417e82f723d239ec02c8299093a126422981a1037a37246f88c6f1bbe356c01b845f08ee028209cc69f02720bac73a8d3885d71a7c350801505d5068634f82ff1992428c0489020827312742368e43056234e2079c69d05fa1cfc079811906a503ce079873f01fe04e434f885b1a46009c17b82fd06fa41e2079c0cb0e7e03fc659810119ba071c34f885b1a4604e402c80f30052004c00d8021004e1a0c17b907903ca339c6d4858119ba) (q (ReplayFast.packedGroup 6 0x185e02390c90172377482b82250e4e185c81c4727a02e406402390c901721c9c6ee5017808e432405c8ddd20ae089430c90388e4f089439382529e033c0477c860b1dd53f260268252851f0884165828e8c3f187c7264cb9812a32e2758ceb11f913ff6293852314353fd67b58f4b1e3d14965df852517cd30960f081d5184a386a755ceab1426446a7eec1df0912413401492309fb302ac8f54a3394662e2c3288a5e9467193c3268a329fa74dec52f864b17d93dce0cd8f728dd71aac2cb86ea985730ac1c44fc78a76137a7e2c35f20361bfa7dec52f254518b625e862d0a7a375408d83b509e13ece1b18ec48e0f03743834f73a3fa0e22796c34b03253c56186878b106e42ca77ec5ab0ba93bc600388a5114223b2764c5ad0075380e0ab8e0286fb0ba41be4ec58712475c8e34eab9d563faa761c6471e313ac6a0c8ed49d57336c12586069d531af41a54069817e34ec034456d811615b423a813080d31aec86680689d4b11dc875420b83d2082a751d0711d7d10261ae84089d2f14dc6f38d409d1347b490392909d0f090c57d4e7b8ffa4e5272fce9712623b22722c69705c9390e5d386471755388657e865515fd325664a929098c7318c6794e178a06470a706c68d0a31251e4a391ec9bff08e483141a188623eec76a4191832206826fec5032361379e3ee85a523cd377e34686850d261a647834d058d2e1a3434986990466042a091c36b203d046e08d81230059321e3268c8698ef03bc63b419d83e2341203ac6b7033900de01b80748557192c1554dd984f2440a6afc0271abd12ee37c84ba8e3b1adc38e4455a17e1152104c5430411375e17e82b89bab14f487d4dcd8d6e3b0a6e5c5391a6d371625e90b883b7076c8414dc18d1e1a1c7e34db78c9e4a3a6dac647276d206624888189b4719347ec4d9d8c9a490a6afc0132819355632393529567193c55940578a3e015a128c15304a1351636a90849a7b16d49b24d318b124c52695c5891f89345e18292a6877f0ed41df84f69a1f10944644d0d80a2408a458c18122bd11ae02783b708d60fda417c15711611b96345882e8cc70744372866295ab049408e85c68ae3163c1e785231a8911763ca8ad50f9e11742b84d059f62475c6094d03871243c43d54cf587d630347f586950bce13dc66f91fa8aab15549ac4ce984d637b4a004ce78d7a0062669c2271f0d333617e91b90c8933063588efd233246a41738938855f08ec1574cab8dee431a650c6f91abe1b22648c54f196d32360869370990f16449344c8388221adc25e851298f7149c9884c77890a1392636c19b0fb931ae3508d0898c7475c7d84c5f87d644c231cc6f70c710b2616483c7247e20b4488882a867b0cf40a54c5b830e0212624c6470c9e283a383c08d0e0d30f67de85d481db03b410c4a198a3203fc9d44441888227c434e810d0d66197c50d8c4312ce0c343c487cd187a28043798ffb0a76285c6d18ed9143130f61af8c3c98871bbc3fe4c3d8cbe4d3c50d44418d6a40948ec8a01144a110435a810d12ce1bbc3018ffb143a147c12183110f121f4461e8a171886150450d4c4383e243ba61ed1d914021ad40868f7b143630be0f88e5688831a3c6ab42e586720cec1728440877714ec815416d897a34a4278805307ee00a41dd83b7076a144c28c81e302da45bc0a58443000633ba615d0170635309e35491968ed31da413e4c218486426a60bd21b0b6e16e48c14c0f86c6387c6798db1106e16e46074c138a6233ca607c7ad1f61302e32393549807163491e4bff8b1a4d225fdc13b067d26767f9938c92f30d2c421c7fd069120c624882e903ca06dc41881bb108625e4049938b1fe61a840808381064a0d048058d970c6d262e1e790b492f306dc41881bb22ea338a0fbc12509de07da421c2e903ca20c40dd83811bfa0194342920d06824fba418c2e901a12056248941a8f071a5c183830526591dfe296859924fd1df61f186068eeb1a9c89b471989121c623b5c35f06d62b9a22ec45d0e1d01d62108dc1229e01d2025c1b7009606d23a1c6ef0e851d96326864917dd06762a3819c8e932df43288a4c8b5316a49e0429580560a5239fc04701051cb6326864716f51ca67968f1504ea39b2392c3cf05a11c7e1f684f68e3b17a420986208e373d3479a83551dbd1c661db922e88d311fc2348db88ddb077c825415f9c8a1bb4744815f1c2d1bb60ac81531c191b2637c8d048c730bf41d0417d8f3e05f2316c53d1a5117fe14390ac8bc30f1c11c8cd68a170f6c27b4507a5ee4ba45d644ff8d2e1a2419b44fd8a06507a272c2e91b69134667183028903338c8f4418980c210d49f3418383060dac0c440a183820282220c22f04d50c8e02490c881d703ac220417982f2052c27f850b064511ee2c0922e88a3185c272407581b2058403a422d845a0a5a08ac2e702291106216909f1f65098e1319099026d106e03080e9019d0b3604682cd22250b3e1678774881b119c82e44099a1e0d62175d2ff05671bb498385330a5a26f2158c64f0c9a28d2134c4bd22a107fe2958531174d07361b18b1a83432b241af8b1c83230d8c1b58a788317141c27e869a8313060c1af899c830725e44c5417d9de238840ac8ec482f74bd42ff416b9f262b2209fca6d14b2148c521413982b2057c0b08e8681e716c49e040a181b2) (ReplayFast.packedGroup 6 0x34fa003c0071bea355a030c10d2425015e34c8e0c801f1be48904007801e4714003800f11da445400c88de803b044c868401b8b2612ea007c00f094a0c52007c159003a08340f484a5018e1064007801b10d6222402b85930b2e02d479d886f098a065a02bc6a51d65006e007801d03d21294063815900ca018c29880571216304c4168835205e1f4400d8db11ada17041ae88a90b1e0cd44788397073615741fe92c31121006e02b801d121602d400d88a880af1294063800f003a07a4033806300c2030c3528eb30b26165c05a80571155030e063858d0a6207a445c80b50b82044c67040b582b2019c03280630b260e2c35d8d33071e38e2030c4a5018e16340078531003a07a44a68f9280370dac00d4057898a140c28e401b894a031c00785310b2e3e4c415878d0b260314061831307021aa400e8061063a006c30f81ab2196333c1b4401b803a0c4c82a8158801f056400e820d00ae0e5c1cd8907110a006c00781270aba044c0af405782b20074032806300c2015c45b833507260e542ae8b9e80af257406280c306260dac1c08f4c803b1294063801b001e00740be8127069e3cac442886b10c2015c05a888886d3019c0328e191d16245a12ec25d06d20c6a0cbc06700c6147435b8e1910f102d67c9882d20e6019c03181b5033634ac43784c51c3235b443c859318f900762528197094a006c007812709fa05640dd800f1bea02d4032801d0dee12748f986df015a094c0188cd509c1057e032806102be1e7c70482731c151e7e13a82791d3d15766fa800f003a319436f44e180ca018c342867d0675057e03280611d32381c13b8e9a82b30074007815900ca018405a80c50606093431b4159818a057c2ae8df5018600c427484e10f3e05648f481ba82b3057c0ac801b1b2e37cc1a9479f80ca01847738e2904ea3baa270c86509c207c4063855d006237d4684455d9bea0194030800f003a18dc2ae8c651a111576270815f10ca030c05a806500c2031c10c81f11a9913862ae815902be219c27083528abb197c2ae46d183361bfa2b8d1a1063915760af835302b1138645f885288470d7c2118f9086ff19248cb415f82be05f6252819682bf05640af8345238a05f4003824311be08e4432806500c601846ec860323521a5c34488e3067e1a9c95b417d82b2057c1a291c5000e05f43ba88e282fb001c35c919b11be239c18c920a82bf001c0be815f188623a20c7c64d0ae105f60ac834b0aba1294281415f9d5205660c786d102b2057c0be888510d60dfc2a58793186a3df43aa8869078e3cfc43c437f82b2057c0be886b031e0c5629c8e1682fb05f40c7819780ce018c2a38dfd10e505f60c7855902f9057e0ac818f0da2018c030815f021a065c7288503018e221402b83150b260dfc352888886ff16347f743158b1a019c031838b0a3a432c43084af098a1aa49258f9310de08e4416903b0ef220941e385f110ed065e086853f00ce018c48c88851b3e3b542c988891d1e21e4463806700ca13847aa417d80c6018418a415f8da2063c0ac815f00c601846cf817d110a065c1078dfc82fb367c2c9806700c63b542678061114e031c0be8315841e065a0bec06700ca006c007812711123ab47508e8f10f2182c6be415f8a3e151c29f8885122a031a0acc18f00c6018400d800f029a0564267812702be14fc8f04159831e1b44432806300c20564483895d0a72057c3cf810d1cad05660c7886500c6018443e81590a7205f20acc14d031e031406180b500ca018c10c854b114a0c4c1bf815911b23b320acc0c501862294189837f00c207a443280651f1e056472683151c69229606180b5029a018c030818f0432152c0af810d03d221947b08e57117121f60a6806500c6018400d800f024e242c0af8a810d4a147c0f486bf235a20dc45487ad19620cd21c5c06700ca018c3728d32831f21f40c7810d0da2471403180610036003c1c588d7024e065c28f88cc8717219443e86d1238a001c469850311b646946dd88c10716229246dc06300c214f40cb48d380c6018446988670a9e065a469c06300c214dc0be48c180ca018c19a892f06ba001c033806507121ea48d9806b0d7e1a9c471487d9ec207a436891c5000e2194452838b0a3e21f21c5cf93106e1eb4925838b04720bb446048cda0ea16342a180c690fb367c2c98ef0831f018c030818f1502219a368c87d0da123060328061173d1b4636880c501860dfc00388c11149231e29184a5018d23060328063221d219643288d2917f164c46d4865a04a470499c88cd018e470424e88bf0b1e1a9443288c10a461afc7f7882d0b26367c86584311fd6321c46348658d4a47044328fef0b2614e46cf48658a622192812c4a52381408e10893bea043014c998441f8796107a3d0c6970d1a1a4c34c86270f42497a48cc06100c606522a8c3e50aa22462711cfa104be38f269bc6d71c45155635a85548aa7154c69b501b8bce08943014e41a05e0c2c92a88249a7f024c7204447888e2352393c6f90ba9133602384cd22cd1b9e35d85191daa1a4434c86168987130c27b46178dce34fa266d057044a185c2668727044a011c030885904d604ec12980bf19b640e2266c43720ae08942168ed52071132e36a869b099a132a80cc075098e417a80bc20f0369132e265802c8e4f011c12985e32071)))) (q (q (ReplayFast.packedGroup 6 0x3c2a105c12b16d22d6c548836b06f212bc37a820b09860d3429b8f48895f191c5b2420b82562d045728a9104160b0e2c882a5893e2cca105c83d200e4d2489f810d135a288437f41979052082c8924159878e04be29b8c3481cb12c40ac404b842a003c3648ce51ace077424f81b700960392095c1970dee04ac09782a50a3e0b0c25785ab0a62267438b8cb70d223c2a38bd2d10c8e0dac29886a5123232ac4d145aba22a2d3a257ca890a622532161ca1516ad0a9615282c319562a243528a8711d212ae2cb8fee854b2d745498b5716ce1aa432385db0d7e20b441284af2712161c6558b4c825f04ac09782a5095644548e944ab825604bc15282c3a22a35b42c9836b19e620ac7cc882d240a2d3c708880f16890a965ae92fd046b090c925412f8256065c5498a8b150a40b45448cf30b1a20b4097835d21e627c47ae81e9041a40b467988350fa21a945448a851d66250c2c98a87199e13144ae8c5c825f2a4c8168cf3105a48145448db10b26165c4078a868257065c37b812b09860a94097836b046a147c1a788a8825f1bdc26189af042a1bdc6a08537186a047425d812f183a256478542a5832e04ac37b8a9315162a3c3528647054a0d7411a851f26fe04346f3849f200e2a1c2c58a82854b08547ae8fa513e108d66d88593039f14dc25d412b832e3efc15282c306d604ac3b5851f003504ae10a86f70256147c25d85ab0b5a12ac448879f10a619ca095c71706d616d46b68cf320c208d441691b308fa073c24f920511e22684594812b0c9a0d64746859e91e333cc416920506d61aa400e8f03249a0d5c11c89670506375a38bcb3b0e2e147c25d85930b4a127c5a28b2d1b222d6238bc7170ed735b42c9854309751c5e354801d134d0b0e5ae8b43093e2cd4121864d13150a9654991151515065e3b588f1032e0a9438b82c315ba403c4c68531182635b44158597122a2b6a161c2c3201e147c694810d14de26944a385bb1cad29be7dc81571cad0b0e7c98c6305863f2c416814f21b1267680789a68e2f23c43b58197054a1aa437a84bd1a8214dc61a810d187a0c342c987170f010a9657382a516ae267450ac53125a526767c98e49105a07a40f89205135e0d640909370854b35040cfc10d1e29065e478876b054a067c88a8196901f45b4667419796762b7c5a78197033a0b0a0cfc3790ed623c415286a90dea26740cf8ad9003a2634107880f0a3e17542d2849f0b2615f456b864d2249203e37a8d6d0b26468a0cfc6f50b6a067c407814d041e0b0c28f85d50b263d048dd88a1128e4d8c06e8247022d203e1a6855d9b32366c684419f8dea15740a6820f0586147c0cf42c39f2635b49dd8c631f9620b441b847d240a1eb4856929109720b0c407455d8aba36d49d7455d8d523e4c4169205093e4a44270819b0fba157464f499d8dea1aa459d8adf003a269c1078a150a3e17542c98947133a3a22510c19b202d28563548c9521a226760cd810d202d25762af8d530a3614542098d5c854b1aa45ae8b4315ce0a9497e8b571f2639242c6882d03d2327c90290f30c9a0d645128b35033624be05581b6854b1bd4152864716cd0a96354801d135e083c49782a5169924be2c48c26803b14ac00e48f195262a2c53788f1125e2a240ce894da01e25ea497ca9311e229bc37a84bd1a8214dc08684f1187a164c4a348f18d4a29bc4a6895d041e24bc352895d0dea0a94478495d950a241c00e897a91e323c471d494da05a2a24607892f8c8e2a3a48ac36b1f3244fc80f8593122a0d6248cc59723b9245e4508fc50b2624560cd85ce901f0374407490b8df208541d242178df2085a483ca850a5625ea454c215211222a425d401b8036486a478ca850b122a1a3b5c8f10ed629ba478c35f06c62a4a476c30b0f0e1f141c5c38b11e917ee2ed864f0f321e6c3ed823b0f8a17ec559845f0c850b262ec86a7059123a65448587150d019e03381b891cf330c1d248e38af6450246fc23911ad236e185830d0472043446b48d9878e4b2493548d79ad6491c1fe48d39aa6404a2bdc2451445153e0ee92e289873244090854f041e17542bd81b4800f001c26148cd800e32e2463c0071a7d1b9e00386e68997001c2654617800e185a460c007203118b6003862c917f001c686411b800e046a45cc0071d5501a60038068916f001c56a48ab800e31da454c0071941229e0038cf483ef001c0fb4783800e1e0a2e3c0070b8d229600393869123001c4ce44e5800e1392444c007276922160038cda90fb001c6494879800e3da243bc007214121ce0038e9090df001c87244d5800e1352435c00727cd124e003849290d3001c69d4867800e33f2432c007223521860038cc88e7b001c39e4853800e2ff2403c00718010dce00383728f3f001c7f940cf800e033a2f8c0071f3d00b6003802c8b83001c7cb455d8b12164459545038a1e287227ec64f14291386326864716610e561c3828305da447a1c5c6531d790b466a58677193d063e2c883cf031e19d433b880705a10da66438cea818714ac06143158486176492c8eec85ef0d741ac41979c6e2d3a0bec0ab1d8e06e421d92c482bf193c3238a2082b320942f88402818f148c70740c5879e164491a40c3990e3c2205acb4127222d6a033c4c9037501961ed84f080c7001c05583fd05ee0bfc6b581b9092a) (q (ReplayFast.packedGroup 6 0x20ac3c69205205e327c77585668adf1af41a8856f1dce2bec71b8aef0c9233aa71bc4bd132a1e4c66f8adf010601cc7294ceb8d7a0d442b78e3719d62c422b7c6a90bb6191c2b74f03a586282a778cc6b0d221bec27b90c122bd14560798c510b4a211c28a4eed8226478a71bcc6b0a6e369a5b8cb710b1e2eaa501c64b0c92280a52dca5b1c6e2982775c6471f2620ac35484d3193d3b9e35486bf105a40bc8a589949a9748146a548d98d521afc41b87ad105a481481788d9061a04346a087058e0a1c2e8fc896e8e0b33241af901d14a1159e0208ca30bb61aa4186823d24d63f3c1d780f90e0a1c2c2b386fe9da7457c20e8e5287ab191c1ea42d187920b421eacfa30bb60f54766c239078e3aaa6afc58f184d186634486188a1b1adc286418f8a46063a682c6851a092ca60148d5e8a17179459440458982142a021c0130daa010c02280669d7b16348a641f789d607da668c58d19a13ace323924e89431bc42504189809206222cfc1cb0b3d33a616c8ce89d533aa47ad4da3a462355a479c5911b45229e47988a69d5b2b142fb89fc9d5731149d18ec691b31b14416902f1002176c46c8eb49d533d947fe852d14713a867bc8f83083a39b274fcf771f0210747354e559ede395420e8f6c9b77314490b8dba9d374acc94d4e9996d6383a312cf870c493a4641383fb80a60fea269c5db24fa134c33d48a58daa3f0c4524e8f976a16345ef471980063f8c38c851c9d172a9c2c68aba9caf29442c68a3a9787325472b82871785395e1438e569d134d5c5d34e57a57a2eaa099c84d026505f61e3817c9ca337f44c19265154929be05b8a6e9c9b34ec98b931c9c732ef458191f9148538de32a93ba9b7716946dd4d4b9a962c0a6fecdfd0a4614c44bf41658252059271ac3170a35385e2088a130bc64c6469d4e0d87ca181a705d41b00052f6e9148bda8f431a143d04e098a2e109c28e4b6fa4f62dbc2c58b9c994332845534e079622163457d4b8f8c962e3a6fec9830a562a9248ac9150f012a1e3b58a87170137e65da852b13c52b5e5dc852317c52aa655e8523155107fe0ff8ad69beb1adc2088539097a28649be4ce38d3e338a6f9caa10b222aba6eccdd9153216445524de7957e16345554dd98b1e163454a4dbb81e613147238ed29b3f050403a4ac39586148c5574d91817202dc05d8211070222426b9cd5d1c3d352e6a58a048cc711f43314d5d9aba27e432389fc9abb192c3278ac49a9717fc57f4c499892498458c4d3f8c962fba69ec6670c49170699585c09763424451d864b176134ee35b910a9a572a3c32589f08fb319443248a6288c71f642314b2f96a2163c5974d0da77a1962095c6bd025533f62c58b4499eb0a2c7254ceb8b1e4b02670d01b0499067653c8abb159206744c24cdb8d7e20b48178671235133563c0878d1fd12a8e551858b1529229626288a499930a1c4824cb98d52007265bce4b159132c62998527137d32862c48ab0840f1bdc1d083a3040e1e7a0bfc17f030a0e8a64acd3d250616245224c7d9bde31f256ecadd2331324e026805103753246173833e990f21948984c838746201c2ea4bfb8d122fea63ec26b05b20ae263bcb5f0c96287a636c4bd0a6e3b22631c455000530f61358edd255930761f48c13910a051c0d0409b8a8e026a600c6b90cce099c3114bfda61a148c987437d83ba0df25cfc86919dd200e37b835d071a200a19cc697067108a634b822896af1cfc6fc860686731a2419c4b2987ba3faa433c60707ba219a114c2290c0522ae47a88ab0c710ce619d8b290671046e2f3811a96630b641954b2b894612540674b29a0365072261c6f509852b9e324843f24752b76266843895af275429189be95ab0f5c43540ad802602b2548c4bd0a392a1e2c88ba694df080c0d2914281e713140794a2184060e8a50ac4c50b624f9227ac4bd09e927ee29c8c8289eb14e427a499d8d421b5425f869a88ab41fc22a498b87ae22224aed0010059238e24c88e292b312e4588494d8eca2e324a3c7630579238e25480ce89c3238c2708b5892871a5445b84f2922f0ae47e482ba8a1b1a542868620888f111c46a90d50df523c60188e1a91d3457c37d46198d2a186428e48e389c2192459644ab8d4a161c25546e79b8a14dc1fb8c348b4f051c3734559861635cc25c444f8682156445442238b4e15fc111844f243901ae132806a901f04740164007823a001a3b5c58f0b1a2dba38bc377019d1b4626388a4832f0bb40cb457b814a0fda0cbc35d1215045e0a781168097065c37b812b16b62a445b4836b0d5a012c5aa857b16ca191c48c90c7169515ee5ad8b410b1a1b44511857b0c9e426a368c2fd16d20dac368911f07fa0a0c11c89fa8da32d6c257cb3305871934610404b832e1bdc0958b5b009612bc16185ab89860d3a257cb6915220dac2578c6d11c512be36a82151eba342434185a907020ba447a42c382562d045a582c30416127c05a42c382562da45ad8197042a2a441b5810d036a066c4718f5d1986321442d8dd684171624258906b0619065e095819716aa2da45728a9116b6082c5a082c31696245c0f8900f13590b0e2cb824326c5082e2c684af06d61ab448c883d224a2d2c89f85930da2333a0cbc12b0dea2da4572837915222d6c1b586ad095e082c28f819705862d04261834d1b36) (ReplayFast.packedGroup 6 0x47e452841178d52045c2b3455d800e003424f900f00de136c35486c1105a48142ae85bd1c71136e006806f0d521b0441b87ad105a40bc46d43d58bb649f4766920880df0034037825d8d7a07b2037c06f189200343548007201e127c3609197105a20ac70384d31a9501be35e806f03da0032037c00d000e1aa4807849f04ba1b0441683d516222c1c57d84b100dd0f5640886bd07aa1274589425da19e1aa40798c6110c24b1c1fe400d8bea136c0068007091e1bd435486c110563e6441688012366150c10784a50baa164c2d287f50ed609745c68cf916691dae5d292871d1a2dd226dc4db0beb1af400c84a50019136e006848f000e48b410785430dea17542d2857d184d133e3248aee815f485c85d400d89b600343548007201e02bc360882d240a133c2ae825d23f228aa2aed1f91471133e35486c1105a481429184cf23f2289a26dc235015d133e3248d5e8307136c5d340af801a001c80786a90d8202bc4168523280a1572006c007201e17d40068f93105a40bc35e84cf03320c3411c876b1d3250040c180188ed73e4c4169205261e0d7c37f8e49069a3f2c2d1c4b11045133e51885a3099d1c2e35e84d989b200622fac00d1f2620dc3d6882d240a1dac0cc45a384ba1aa460185671701133e9438c270ace133a006c007201e003450186a90d7e02bc416855d8ef2300c2c88aec8a2b001c35e84d98a8e4fd2057caf915d219242c79196801b1aa4003900f001a1af426c929d193e19245748aeb096202ba26ccb291f860dfe45c8018801b123c354800d1c0e0dfc577400d8d521afc41688012412176c32385f500822044651882b0f1a327c94e85611c9608f49358fcf09a603e4006448fa01e001a08bc647022e49f21a6c6a906990ebe74493570b122f021a6c9050c662092140d06511c909763248591184d096e2c88a2a83072ca430186070d2a358c432411789b2465a057c6a919b602bc578406f81563af2030c4bf280e173a003c00700de01844c385330a5614c45478aab157e1e4c0978df5153a1d541e38acb24322b12030c06f000e045c03089c3275e148c25289d8822f001c298852b0a6601bc0308b3f094a2eaa037c00700de045c0c1897f0a4e25ec2528dfc830701bc08b80070a3e060c26f897d0c92147c26f897d097a34a43aa84f1021a25ec1ef90070a5a162c4c185151301060e0378117000e147c4c284bd1a52054c2784117800e14cc03781171bfa12944834117800e147c0378533022e1d546948a93021a476a08bc0070a3e01bc2998531022e34a4086812f078e123c8ed8ac882a704341e3848e822f2aec54486471bea353c9cb8abc80df045c030825b0d52001c03786c1105620dc7cc87ad02a609740c192f284bb4ec44bb91270ca6195498e897082a7001c12d811700de1aa4360882d240a20040a9825d0c96309c26c8eb50e1509764b78db512ed054e0038061022e054c4df4117822e001c295806104b61aa4502933f0d81054e35486c1105a40bc186819910561e347e7815284b701bc11ac6a90d8220dc3d6882d240a40bc46c4153807a1b0441688110bb6328c93e823d104a03e41d785a3112d045e00386a90d8220ac3c6835f063a055c662406f8d7a0d34003806f022e263c291899306f2060c2ae41178d7a0d3435481170d4234241bc81831b35045e4c9852d131a1d546a79295132901be35480070a56018458192130d820dac0a98fcc80c3001c354851f00c234a2003c11700de29f44c38007050227f2003c11700de261c362882d205e22d435e91e51dda2b140038aaa80df045c35486bf105a40bc11a806f258625ca037c117046a266414c86a90d7e20ac3c6882d240a0d7c37f88ad120a097418e8e9504b601ba11ac2350d521afc415878d105a40bc431c35f14b517161bc8d9a846b1aa435f882d205e045c11a84b7a586283a11ac11711961aa435f882d205e1af411a8b19000e452c57f419da05e479208bc117033a12dc9908962896f045c0ce88630d7a0d446648985136a001c5398e0f0c9207b44be419d833a045c25b42818d8a20dc3d6883311660a0225bc8a30b8a1b1441b87ad106622cc4f7828185de12dc11f828102b63b024f7ceed13e917162e286c5105a40bc18586bd047215ba451d32113dd17162e286c5105a20cc41b8801205e22cc3d69095241227e417784b70622056c14045c5999229e20cec19d11461b1441a87d1022e1af41a889b525c2001c5398e5103e21712539cdd903db127400c419d822e06746648eed154d067635e8351022e07b4664819c9147045c45186bd199229e40038eed14e533262ed864704864e1252dc6a906161c4413992f893ab02148c9915f26a126d634f8daf1a11254e092811d11091c1635e856f9c1a006208bc1170d7a0d442b78239033115be2b78018800f006470688b907ca284c12580068adf3d8c218860683db31ac77881ed1b4d0bfe05c82ff1bbe0ae208bc11719d615bc35486bf106e1eb44169205205e2364382849f0d5218a464f8b6f1b76332435b8a5a91b30c2c3b5c2392219133e3b58ba6822f133c675856f0d521afc41b87ad10561e34416902f06160c34086803d1a82236446d81172582192491489b5171a0d9480e41ed92a61bea08bd28d1a5a16f48d6811703da2752675c56f0acf1aa435f882d1002482475a88110c8e))) (q (ReplayFast.packedGroup 6 0x499217bc01f238e20b481792c30bfa28ec5188a2d05ee135c52842f7a38e20b4902902f236608545188893145a3a341868a47021a12fc53781b50446066c17b8890920f184c185459f88fa167a406cac912fa2982345c3cf07962d0a2feca2d0b2228c471d4579848617f467b8ad7238e20b49d3920109ba28f22b3c6bd274e3aa2168c3a520aa0e8213ac319150d079e00f8a30822f159c34540f79a72356c13a8c3881c7164429382d0803f46a4673801f20a622e4a00860301ee045c34f86bd0d121a5c34a8c7d01c604ec0f3833f0af226d2071c6891331007e67387550c0e203467383e9078e180ca0086970d12241c5b5801f01c5241e34f8b290b06241a172c14705c9038e36280e31d3126d63b382b89333051c1a98998803f007c5fe919692a7033482140f7a35203da27fc341041a0e9a07bcce70eaa03da1f8c69512a613da07bc0f719ce045c1f884ff071a0e4c76884a90c0e500419c8de910ca03fc0dd43f1937e26d467381170d761bdc30184a90c0e50041f88c3d0d2e37a41cb833f0376051c9f449bf99ce242c34f86f70c0612a430383a51db210c46878fb7206926d608b834102860ce24ccc6950d1e391227fcce70dee181ca008c3d086618da1f8c6f70c06500461e84fe865f19542ee832e831f0fc41ef818e932b004c09280668d33095401686990826147245ec4bd0a7a1aec0a1894e86730ce430142178682085a0c9c143032521fe10683411f1915be1a786fa822f1af42b781168e0b401c95a8e0e89af163c71d4117800e03dc08b91a910fe376498988ac822f001c08b80f7a35203dc6eb41178e0a46a44ca887f16d61aa436088ad242620b49878bfd0faa22f41e384d7022d265600389938daa338a4c3c649115903de47a848501ed21fe34f887f1a11260e5418649151d260607482be92ff077c067497d847e0662392c5230e4925c635d869b0a320c9c00148bd917a4c3c2018a290c92292a4b1ce1913e524c61778f2e899729543238a50846f221411b84ca846308c444280bf04d5241e44284ca920b008c01285ec91cb1d8c05882ba91bf274421f89b891b72e2c5e5843f17d923661158c4e9197163c2c68a26915b383c45691968b97090490142739e523c4c2e5827318323d12078c0f1095922f698786510c96100c5bd43c99eb23b4c7a940b5879202d245dc1cd17e1218e4318bec916b22ec41385ec912f0f9c65e42b18562225a456c6a70d522aa22cfc0fb0b3d22ae0f88d029147489c7744897971a1944530462596ca2ccc21f8b4a8b4742dc31245438b46150c7094863850e297a1b4cc2706d1208e8e991cb241d13f627e8b2d0ca228721e4c82317660f241e68b8a90470f2c1e68b728ed70a1c44e47258a562772385c84904ba1f4c28e45258a4a27b237fce531de60554767468d8d1a1a648e746d1987e146230fc61f1d951a2e5d383c91701159e1e583cd16d9105ea0c84170ace145a0dfc1bf038210bc84084b48beb140490b8b048b833f8c9d480291ea116f68c3802908ad168e8cf8e5e84ab0954368802c8acf032c423455d83b243722a1c9311c39136626c8ce48a2b375c7c388f489b71d4c6c483a489b33204455448f883a3c921a6c6950d161702197c28719690976066913a841f1b548f9418f910a2e7a0bec12f081a3142030c4bf00c20edc2c241539b02171c444401f8d4e1a9456b400d87fa311416b8f06800f001c24f8152800f054c00f800d000e2a740be858b0b222ad445e8aaa82fb007c00681530d7a05f43e58ac482fb007c0068a9d0c9a007c569919682a7003400f8abf000e1af48078de702fa2a740a98019001a007c003900f15563ab4919810d15a64b1c031417d801a007c55f8007201e2aac35e818f158a00640a9c007201e003400f8abf1556148c28a40af8b4a314426280ae803f007c406817d003e003400381531592471c4169205201e32843ee819122d9054e00f849f000e003400f817d02a6150c107825d152e2a8a12ec5a50dea17520a9cd4102a604ba0bec00d003e097424f817d1c76465c3b986750f6e2abc550872515910976006801f093e05f40f7c28b200d007e197800d000e1af40f7900f093a007a0f7c25d001a0cbc1a681ef0d7a29ca0f7c6c5105a40bc00381210ce207ba1a6c25d0dae0034003900f1e323a2a12ec34d04ba0cba1a6c48f001a0d341b484b78c8e30821a6c48f065e0034362882d106e40bc3bc87ad0c8e357453c8aa720ea043446f830a865f003400384d9001a123c1a684b70c920034197434d800e1c2c0068007069a13668078dd8896f2a542918a9886d3498c553434d801a05f42478e0f065f38ec561417d8c8e192454d4117822e2092006c00d02fa1aa4360882d205e20ac3c68863096d08d65b885910b1a2e0a072c7d501c905f611a800d0d52001c35e900f15fe05f424f87cb094a2bcc58c8ae30a4e0da20bec00d000e403c57f88cb0d522c5429186bf105a48140be8af30156334459284b1161603cc6308861223e0dac197417d8d52003435e8007201e2bfc58a852306d2136458c41178bae1812037cebf080604340be400d801a0974003800d093e403c03784db0d521b04415878d105a481481781170c8e192c5d88a51061a148c1af86ff1c920d342d1831c822f003403784db093e1aa4360882d240a309c2ae8c03022e) (q (ReplayFast.packedGroup 6 0x1af43338665081a04841a986650cce17bc268856704863c3a268c4eb02421344970854b0dcd134608e81250d4222dc434802d1112099446a940324ad10360638ff9049e038c2b38ccd11aa028c38b400d8d42003436a84bf1956419466f8007081a22242269004881b00348328cab000e12fc66f85c7116e069c398400d801a1a542eb809f081a250c45b84f7078e147c3da82430bf1103624f8a70801b17bc25e89bf001a401420680951ff231144d8440d99be1a844448184801b1a8425e85ef137e1a6c24e8cdf0946020424a8097081a3f8c917818509ee00a4071800d1802170c1908e5309a23c3c13c8f3c937f127466f84a3010205ca4dac6650c5526c64d88f1893332ab42c68ac08f93191c91a920b0ee60f1c11c87c51d550f8e1f1801888cb19341e7873b047223d46eb86450ca60a0c04c8eb90f9211924cac58b15cd1c9e11c909a89bf0a1c4ba42b3897a13c41e384df17ba34a40868243246e2f92138c4110d6e2862128c51f02ba007488a81ff05661f8c11c877d018d05762d28726827309c409c899504a2057470a49958272380c70241d38376074c0dc497d8ec62604042497380b2017c7274931a32225d23b5d165012a23444b0889d0ed60d8c498476b8ed6255a465c097012a1ebc4ab48afa19213348338336914733b41b682ba912f37b415d406987d20f6403488648913131c1e2851d091216ca1f8c3e507e23faa172c69f0d2a1a3c2f282e491274024188486b942600b4125886685cb1aec43482e5005901a60a385ab00d209aa3ddc597202a3afa0e9c1d301d916ae35d85aa8eeb2d042c88b328ea745fc0674731860e39fa392c3e52181154e37b883a823734042a98c0d02351c1632a864b2651185e7f5860300aa185a372cfdb268919d65ae859716890f761ee83ef10d1198e5dd858d17c916ae1838d488af305240ec8c791a65084629c83e7042115be092902109ed0f9e09283e709ed15ae5f3858d177d153e1bb8a2089f32f842c78b9089b7049444b43ed80ca21ac1f6812509f1132e580858d162d047e106811e84b7232c12d8a3880eb050c03a88c104ca1b92240ca590b1a290a072d2ef01c911fe143848106b511ee0528994888f1d9c85b8336883f0324065866887c3164457c421195aa21e20f0d1b907f906160028006825740bc90284e481cb2bdc2c38af8803b1c9497d4005800a04ac00e820d04221bdc7858cab08f63eac66f80e507c201fc37d838f000611fc86240e589ee06c40b4846f1f6e3f8c54840a788da1d6c8b0401d800a04ac35e8793201e007476886f71b223c2c03f856e803b0494053400582560014055801d2356007410680050d7a0d3c31c40e38ace22fa00ec12b000a02ac0db82fd1eba321488f4005803a001404fc6f71fe100762b5820d003a027c09586bd0dee038c1c780e4813f1af4605809e81c71bdc35e82d105f2038a072c49d0abe369c72e40e3840604ac7df8b2a803b2b4c2fb8973003a28fa002c56b0dee3eac0f084cb06ba07949e080050ca63e742d592670d520392002c1e102561bdc7d584cb0a9e032c35e845b0ad6038c002811f0bde093c7df8d91093a107c04084db1b1200ac22386df030a0e346d64185874e06143dd44db8dee11ec31144cb8dee078406586bd01c60b44337847b0bde093c31187530056235436f82431a7111ee3438e6083c304ac37b8fbf03c2359c457838083c312544484005869e0e8c1d3825704ba359c2a781e503ba07848a990f508f64d1437d80270dbe136c67f8d651b5233746598c1f1b42351c16580d90009038e2b580e30bde15e432784cb0a464242071cacf0d7e20b44008243241217dc0714579959e36ac2bc411f823e029a2b5c49f0255159e0158e6289cb0c346468358883f1af42b392fc85631cc42b581b482571bdc35e85ef0256031c2fe885b1ff20bf465582d10562097466188f509ca3394808834e825704ac88a88928257198c06382390bde08546498ccd094a026409587e30f0a20b48598aa11be6107a331c5ef0bfb093c06345cb8c9e172a2fdce770c163a0209fcf6f0c163c82072c6c1105a1af48cb90f3148604fc0728a4e8b5717dc4ff456da32e19d482344c18bde228a032c4c100c9004636a8fe30c3a000c24687d30db6140416d80d1071a320c0088fed02e507de08e81f68397072c2b644d785aa198a240c2450bf506261eb818883eb07d4240444f8b56003a1b4c1bb0202330a158c21101460e9c93b834e83cf0da470740e38eea298a063c01f0562038c06381e7089e3b0c5cb444f8eca3c620f3cb8d251a1d9438240c781c60ac444982b101c6138c00f8b8d17be2ed43b280c681c7038c0f386bd0486085437c82fd1bae191425285fd19ca3d743d984ff190a0b842ca8381195a48ac68440e38df20ac400f8b8d0eca038c0f7858b1d2e2f32071c2b1003e2e343b28bb50b22135c61380e31592113c5ae489389c630843268b8716ea090c9e242b183ce191415887631bae0bf485b86368f7730cc6c682791a690ac60f386f705fa08341588f5c8bfb085417e864519ca3d743b1834f064a18da17bc7bb0c750ac61ae91b51f390ab621f866083cf0ab40f38f18855b007c17b82b114c208fc156928d21350ab600f82f7042a298411f82b117de4b0c14387871cb208ec0cd8c710559135e5da89e31bf2) (ReplayFast.packedGroup 6 0x163452b461d8232381c2278e8e87c345e41f08aec8be30ff4669911e8b5b1a7437785731aae1b5493380e506c608145b545739db232522acca530b1a28f229fca550b1a28fa1eec6b50d3a1b5489885e307ba4c9227cc6b11ff51156001845518821bea1b9c1bf0ad1046634f80ab02320dcc36f868f0eb63faa1b9c6db034d08061b9857e834f355c0f641198a16069c08c886a834f1a7c04b90c30c3a301208cc4f90a1607b41008395015604640dc81a711463f647d780031aad13e61ca80ab03da355c4b491ab0a16000c917849f27bd126e843904c87d702ac322439585c60bf488f42e3a7ee0b8c47a438b90523eb436c81e905da1e2c6b58e3f07f905760ae8bf686b31b643ce909b04723eb48578356840b0814086830d0f0240bc89f87a7072a0d5a102c0ab1ad606e40f48f7282bb057458f83630716081418593d122821e2c8178ff703361e9c1ac8be107d6127c5c8420582ba2c7c1b1849b06ae1e7490287a706b22f8410293a10f962fa2102c15d163e0d8c24d83570f3a48143d38359040a2f8224dc23907160bb4141829b057229921c5c15d163e0d8c1c387ad02ba2c7c1b183870ab21e9c11c902f240a0c341ab810d05060e2c36c82a314ca311424d438b850608e41c58c4514ca0a1c5f9438b972213e42c8872c86b3057458f8363097240744f2900f176e163436c835927a20aa4532838b093720c45c8435982ba2c7c25c82ed05060a7c532838b057219c45c8815d163e0d8c3c0878b205e3fdc89f87a706ae0d6425c819b07d613e441886d887d7126c74683ea89370a7c1028a64889f0d8c055838b0f4e40bc902830d21c20d621c5cfb1097207a4176892f07fa066c6ff4205840a057458f836317ed081637a820502ba41141c542ad8f660ab21f5c7dd17a10e2e6de8dbf1a110816339849b02ba2c7c5fb836305da12e43d3902f240a252c430820509c905963eb86de82bb2fdc0b2894b02ba2edc0fec3f1003105760b2869f02ba11245e8415d82ba2b341b586ad096207f45f081f51c22165c427896d240a42b43198bf283fb1f2c0b2cbe917e607f41c5843b048605949c183c71d8e1c321c5cbe917e605941f5881307150fae7fb91e483fb2fcc5f4815d02ca1bdc17e844f17c232ac5e8864702ba2b345fb81f58d5a0dac48c416582ca07f4532416582ca29945f9815d159a37841b58bf682cb2f842c3858d0f6a2f420aec6f702ba08341a083a705da0bf4532845117e5057637b83eb061a1e243e6870f176e27940ae8be10b1a4c6c5e890071db21a7c42b415d87d60c343c4874f03ea2f4410a83eb13ca1aec2d2815d0a3e14fc5b0914500e605920fac3eb061a1e043f0870f176e27944a585891d4612c428f8529097616b45b085930be215cc1ba819b03e91c3e1f5870f0e622f84803858719562f42398c73117d214845f9473191ee0062387cbf30c92191c5c881ed17d10fae5fb810d22ee2edc694851f097a13dc3988be1103a2f442c385970e1e20c45c883eb10af2fa43238bf2906319245f9481da2ee1ed66558bb68e6304348bb872d9a822eda0fecbf303fa1846308879883fb0a1c1ad835703360d740fe42af842a19146498ccc83eb1b244858215036a30640fa81fd92161b2410a81b5183204340db809905da1be417e8a65047e07f41888be90f0e193c15741fda3e610bc68a81fc83eb0f444858215036e0bf417c8ce30cca07d469391608dcb216c64986df0dca094a33cc1131a6e19e20c8c17b030a064238ec0e718b51c0638088308dcf214c04888308d73093c3328d388d37324c12646658486171a2fcd37913d9171e11f8a5e8b8734fc53045a3802e459c0b9456d8d0e1b6c7fd81730d9a06345ab452592ca1c42276c9eb061913ae1b2934e882f12f429d86b3255e13cc1ef8417143113a62808cc089ab192c50644d18472031a23dc64b050e207418642ef85de114611f827b855609ec96144498dee3b62124c24b049200b2223c3490d6a0d4a206c01d0a490cae7a189031cc90b3e173832b08a20c843d04101837606dc080900a8313090c11f8a0a824308fc51d400d830a1ae4807800c810701540278562801b00342f78189059e020c06386f705fa01548dc8f0b0ec605ca041c18902421af41a9840d0d42342442286910df611ec42b8082881b04849bf82cf078e003420686d5001a062416783c702424dfc2068561030a1b1441688011d6a1af41a986a10bde12f49be8d291a2e17d450a86090b463d6448b844909d23d7c23581ba881b1b1441688011d6a20d43e883190ada19343968af3170626dc5cb81f1271d0b3e0908ea6831317bc0068a311e310486090811d024a00340c286a10bde1af426884ed081a0d4c0c485f91a2e094c26a81850c123c3c1678d05088d0b3e7b58f5f08ee3cd43d7821f0bee0b3a0c4c1210d7a17bc0c2800d09a213b420683530d4204946d78d170cda094c0c48f0f1e7a09e4729418982420494864808301660622206c11d024a1a842e386670cca1032268cc35024200340c285ef0d7a13ac2e185c706a61a6c01280bf0182134234dc1210bde13ac0c285c30d7a00342e38353024a04842fc811d0d42345c38e802c8bf3370447445c7823a049435080c71ff2093c071856704a6089c45b8dc104ca18ac9dc86e71191170e3508185024a0474275800d0bde))))) (q (q (q (ReplayFast.packedGroup 6 0x814985835884eb072c57c8363175d072e14981a11472072c55282950de60ce43ab8275174e090c17e82911f423c1213ac1a114722a9419c875703960a543798275137a06a459c8073142609b471e83e18e7e25f213acaa506721d5c0d08a39052a072c13a83471e3e0f66391885d05710cf689891a9198201544624339852a072c37981a9034228e40e58bab0a422e9c89882e5a352330402a83b502320fd214ac0e5052a2e9c1218e4321350a561728239052a072c198c6ef06471ac473d42e583961bbc55291a90eae3e844bc8f1e852b2be45d48aa506161e043c693cb175d0a465d481cb05220e941d3835d06862a94357875706361e143c7429185220a4e8ec81ca85232a9442c875704ea26f44268291167201cc71e42918352072a13acaa50eae21640e583471e3d08de317823186c63e720e5cbad01ca2ebc71d81a114722eac721864902322db20d0c1a1174e193c072909c834306841188af9053209d43588237039615b213ac23115f206848ec8aa525861e1c459823f0dee1d5c7d0933904fa3c7c59c8073068e26f211bd1d90d3e1cbc2f191a9198234640c541a1975e03945d681a11c7508c61778baa8397409c8d491310bc60fa42138ce10c4d06863258baa828b08fc4b7407793aa040488b8077118d01a60d08149028601a407f93eb028a16ac3c1833d05b6238a0d0c069028a1aec3c1833a828b01a478f831301fe024c04a80870122025c73e8e531e6a3d7c76f80d305964fac0a2866f1d9e3dac0e380fb1d4905160a180ff00d234ec0a28f1f012a3cd41658e53012239f406980931dbe025c7af805d26724fac337829511961ebc284851111023d8c7b385310395051604b8095128a4fac33787ae80d3041407f8419044a01a430484111c9a0c4c4b981450126025404880971cfa394c79a8f5f1eb23b7c069840708e61ee48888fdf026e3b3c1988f4d03920b320a2c69f00d2178c08282251c9a03fc37d8f47190d01a608288591bba02fc11280691fd6041442c8ddd017e08948348ded0d2e0b94683804d00a2032405c8edd094a19cc37b82190375041607f86070c0646a41f48145020a38c419c8147046104160a286032352181c07f81050c6e0ca40d04105820a4ce43be801f23520574301868f0d2a03fc34f8b31046e02fc06089570cd219543944237a352180c0a28c1d0c0d051624c829301fe180c2f391a904da18dc718869705fa3efc14882f909521df430383e9094a1a2400f93390d3e09d406781a12062051411b429381fe180c2f391a904da38c499c834a84eb09d404a8091017a02fc1c082bd1f7e1daa13ac6030c0e0fa41918884820b03fc3be860723520fa41ec801f2672180c2f3896117322214082826d1c6218dc24c8453052609d4191c34f0d121a5409e90ec85270be41a5427584da2fe40ae8669084a2584793843f17b216c447141058c0e46a430183e90efa007c99c8961182503fe14986070c0610a41f484351daa460413a8885027a03fc0828c4a84eb0a4c30384350c0610a476a877d003e4ce404a802101220af413a889d02ea212a149c293008e0c8c44284331fd50ebe003839586960bea191c04701664324216854720ae3fac34a8ed521b63b8217dc17b1e990bd601080270b4d0a567a58f6a852710cc1498547027a3fac2168ed48527011c8aa42758c0e180c1f483230166221212dc5cd05e105de0bb861a846b335418640e39ff2038a109d01b262d069664e8c9b0dbd060e30885fe81cb03944b4823503da096c0c181a50426302c33142138bee06920c1c213034a381c269836323b6305c0c1892684b706942b585f71d1d0396933821301ca19040d24235834a084c1f082ef0469084e10981a50532096c37b8ed9049e34e40d282990486184c2c6812084b7264c109c1a5047e499c10987e30a0d084e0d2829904b6093c5b5907b0426389c5e1930122ce18d212dc1a5047e0a6412d850720f62f0c68e829504ae0a4c06688d484b7069411f87e324cd084e379883a834b132c0d2850704b609d4268839506320eba0d2c4e304b609d426885830a7e1a0c36e855906820694100c5f111e9069605582fb05ea0e5c4978213034a080422584868ab302ac2a783a118c221ca1d0d0bf074114fe224825a89c7138c12d827509a20e542658507000a0eba271c25b04ea13441ca84cb09c63a3c002856a89c71344265825b09c600144cc86ad06d614fc0cd91890f3a215431e86e88a7f132c4cc858304ea1344055825b125e06e40868ccf0e7a0bd488f83fd050608e444990ac89c7096c13a84d1072a132c2698e8b0d4a138c0ff86bf105a481436a836b1b62164c85691890506066c88f892f0b021a0c61d44e38996096c13a84d1072a134c106819f1ad5134664a86d509961c3412d831919c6395a265c4cb04b61bcc34e8572899709d412d907b0156132c001849d092a168c91844cb85fa42fa13ac25b16d61b546ab859d099620b481784d10615096e2d6825b099609d441644cb8b3a471c271448183720a0c8ac4275a05e16741858239003e09d212dc5ad0a7e096c24084ca8a7f096c18c861c89a72ecc2c68bdc8903113c2b5435f86be081212dc5ad0e1a096c504848106c61a943878f9d238e3b1441585b90a7e28e432a85590e5a134c72b472d9f120062387c5ad0e1a1f1c504470d9482) (q (ReplayFast.packedGroup 6 0x9ce1e68678838f329437786871e15021e5c58bcb17da26545f840399ec6024c04a80391dae0c9c1b34039812a3cdc0498ee31ec60c4c01c8ebb010e0c941aa8f70810f024c77181370e8244a489181c701f6025c7c280911d06025479b80b3010e008c79482cb04e61fc444582991cd20a3c06987ef087a43aa01cc31301263b8c09b8747211a1d0407d80971f0a024474180951e6e3d8c01c8367064a3ca439c87b107620eb43048f7f1f763dd226ac5d90b95111e2ab86f108673fec22386d287c30c34086867100c509062ec91e5048642f2068c9ab0a0e1a7437780d10d1e1b7a068c0d10ca6090428389af0caa26a447a85350d623bec31183c31aad0f4676388c887871b548698eae8483141c4b382410786060a120c9670a0e09044d783d123b225ec85387990bfd0f464d7896704822c844c643c38a5214fa068c4d507c20f0c4d78433131a0d8c0c186470a0e1a744b489a30ab2269468486e307a2411417480d10d86138c8b48db90fe515662c38597264d10ce283869d09aa15644d288450786060c12188ed093e10ca2acc3c30306090c32385070dde16d484d80e50b0e431c4d144d58786060c2ed84d512cd0f0e28385290786259c29fc64b21390f0e28384070dde14fc39791310a3e0f1c4d789a50a0e083c08c89a308664da41e189a08a7f26bc28386ef1352083c08c89a3132a267a23bca13080e11da294c407134a03942c78fc7133d141e4d685070032060c4d785258c8e38ea283c019135a140e18c818289c719bc2f844db8a5e14a40d0415182a21fea17ac01305e9126e36a849a89a7075c2bc425b8a5e5022077c0ef04b50dbe2c48c2c80d717ac03543098b120c22140c28101c9077633f86db1fb61a6c15b876f03ba1b541b78253023229da268c6b70d310f2620c83c8898f131c36844cba52e0baa25ccadd257d108e1a3855b11510f564e392cd01090e8e1bc86d50b4629ea191c40703050b4600c8182853f191c1ea429183060a4400c86ef053e25ec2038a8905a204647e38a851a564d9a168c6ef080e2a24541858f05a2044c9b48a8485a30c443c589830db10a7e5ab8407047208fc8d4860313e23e842f381191c620e8c1a442918306310c00c41838996060c545829123b22b7a148c2d116ba0d8c2878a1d040a13841ac418396ba0dac1488adf03061e041858239053e1e3c90283570506375c269429f83061e04185823905222b7c5ae836b0d5a0c6c12c823f143a0bf432287b30c6d060e5ae836b227e0d5c141829115be0c4c0c188e11b22132c377824f05fa447c32f865885232d741b586ad09960b4446e83230dd21fd4148847d134e108c36c84d10f0240bc3c6913f0f4e0c7418d8f91252212e47d881c704420b1414f862f0e0d134626583230522269c186914b021a4dbc59d442386d61ab43d6878b0e2a15c47d8432396ba213c42a902f240a1eb41858f91097208e4211832285232d743fa859312922d3c33a85490521060e5ae8a8b215a0a0c6eb81831439132e5ae8b5b0fc608e42658adf09a2134e11f8a1c89a30bf41fe80c689972d745ad86a50d8220dc3d6882d240a1f8c11c8363215212e4292832385060bb426542d196ba0b4456f836306462d6c35287e321521c4411c828305da0a6c265c2b914390c8e5ae82d115be0d8c2818b5d05a22b7c1b18205165a25a467e42d185a20c8c6ab86d5168a161c2c58b4f165a117e05582ae86470b441918b5a85a32d7450e82d1143a117c545818396b2060c5ae445f943a0d0c127823f1a4a355a191cb5d0d4a1b043f191db105a08e4086920504ea031a168d35f16b509b637782d1064609b2172c65508b109b6168826d06961bbc421426d942609b478f800723be4f0c56042d185ca0b4422f447782320e8a168c4d9068e0bf437b82d088bf23d424286f708be11dc86291f288ef284c1728119074612a4640845f08623eec47a88531c69117e26c8feb069e1a3c83d43a391ea121437b881b07461d9c7ae42e589b244c42f1845f069e33044e092b105c9117e47a8667190213641a3845f11ea44c450982fd02120aec2368e1718cd117e471801885a30b4447a848528350b5667286390df624d2037c7d520e601ba108c0e50ee1072608683410995035e25e8210807f09142ed864b050e0c2c72c93830f0e1e0401f823b0f8a44fc55982ab0c7e190c1ab80d708be0b5423b81c92239132e10681938a8e064a221c51f23910e8e17e8d0c82a7054c22186c91da20e8c36d900f0996078c85844cb92861a842d98d4f097a4df413884db1315110e0a986c90406083435085b31f86353c25e937d04e21b5426d89431315054e2218215040616cc7e1815288873b440a9c6a11a9e12f49be900f215609c48628053023a05242218152890f27b44c48915061912062fd8e8488e73be477b841d1c51114e332909a88974ddc00c4435897e0ee2219c9a3135610fc4cf442d91be27a2214c77b0c05109e3258e3a87830f0482d8c36884b246c47c858b2135101e252865f00310f0661b8fbb07821812179c75f05e50fd635d916287d31a7c8ff4339848608fc53041458486051214ac6651e1d0196032895c84ab104435b851d04c21a34348869504a90a4e8c9810085231cbc26286b32672494c62e406f896201ba13ac0ab090231120d0c27503962be40d08a3901ca) (ReplayFast.packedGroup 6 0x10409784f709e21f4c8ba850918b21cfc87384b50e661bec370842f064a11d407d8c630c0241fc15a81b11af218ec89c90ea808312f401a928b01720fdc46a86d51fc6403c39f86fb064a11b46314035a01e414c02080351a9e0f5c25e83e726fa047402780a50d761a8401680531bde08bc1a989470df5014e25e803507ce353c1eb937d023a00b402785390f261aec350805b1c1244ac01d840f242e014c11988610571016e02780a500a21aec9cf80350f26353c7eb84bd07ce0f5c9be811d005a013c29c80a500a21aec350814900a608cc35d916306da0ae2029c10b0006378c03e404f8d42013c35d803500a212f402080b919de241406b82331bad013e01a85390f261aec25e86d520a613cc27892bb000604746fd837706ea1d4c4a7807d0215010601a85390f26014425e86a1215610444fd814700821a3c36a84f3266e25c4001816d20ce01f2020c035097a1a8468b80d70172433a01ac4bd006a13dc0298041009e099428a404f8082014c05c8035097a3734027871f08da3332027c3f7009e1912029c035097a13dc02080510172029425e86a100a60afc8c9804f00b61b6c6c083fd07ed016ea0786de80a702e43508053232611ac02d86df0df641fc192800280b7010405c804f00a212f435086db1b0202ac1fb4053897a010435d86a1057a0b5c78382bd0d1e42dc89a40498af613da020c0350172014435d84bd0d420124022804119de063c2f64041806a0102024c035097a13dc01a80b900a2010435d86a1116a33ba020c4bd02e613dc02484e2806b049482986bb097a1a8401a804100a608bc40740538082014401a8cef00a602e405284bd0d4224ac070805b0bda185447a835280b7014c35d8051067e00d4677892b00821a842f5805b1d61038602986bb00a20cfc01a8cef125612f4350851900b70e4436f404180a200d467780530d761a8401585e9098e1b7c020892b0d7601440704041806a014467785e9005631f201ac05309c600d40978313097a165432b84b509e2010402d80e300560ea42b181af18b210bc09b80fb0e821bf410e821f0c0242dc31a40e38daa12f407181d71faa000c24187d283af1bec36a86bb097a14741348fe3000644cc192907f0c75038e25a86fb0daa1aec189860901c614747f18003064a45d4300907f085e087431d82c504c5038e36a868f0d7614047ea8003064a1fdc3154035a0a602e402886bb097a13bc28c8035076a1234a0c83f701c61b5400888d505720b843e981e50925038e45b8cee80a7414c05c80510d7612f4350814701c613bc02984e30216209c1fb802d031f08cc622410b8daa05b41db8f5081c7051c05c80a5097a13c409285090a0a138c071810b02da3c2c763828d07923d7c27081831e3218920b6c6fb22de000a085c4e3025e11a40a486bb097a1a8415e82bf05ae076c78381b70df60e5c07640e3824a051c05c80510d7612f435086d5133a22942bf85cf244206bc11982bc81c331f41c8833e81731d54052801881531bec8338080814b14ec35d902680a30144052925080a302940548d4f00a102a605292ae80a302a40528307060a1a5c34986bb097a1a8480784f713aa038c0708051018e05b2028c0e1015212f405284f7024a0c1c35086930d76038c8078051060a1a5c0c7856305fe042c0ae8c7d01723fd20c7c305031d03860548051201e0c1418384bd014a13dc35086930d76038c086812f099627542788509242e17d48f180e1031f1c241a940e18dfe10b47af40a9814a0c1c18280e11bee02a401683bd1d8d05f6955900681c302940288307060a1a5c25e8df7015200b41e2892f089a141a05cc0910d7612f4350802d078a21e427b832d091606bc19a850501c102960288307060a1a4c05280b9012200b40c7817d060a159c384417d8d26355c0528305060e02e4048802d0d26063c2b383d7076a37548c986970d761a840b6c353021631f4718410b8216146c31040b980a212f405c85371d9205f48be40b9860e05b434981d72392063c05e9065190222f405c41d7860a158c052825282db014427781ba81730c1c349818f017a0d4c4518320814b0c140414051860a02e40b6853b0a7a14e46e28083014a158c0288400815312f4054871f00a2158a0b6c4bd200102e605c86931e1502e63498c6b017221a4861839d14e102e637b80b881c312f46678db903ee144a05cc305004a18b40b683070d2e1a4c350839b01c206c405c80c9029207640eb8ddf066a134444b40e1860a0094316816d097a0efc07084d3035a02e610c80ed017212e21cdc305004a18b425e853e82db0c1c182839b14e205b4016453f8ac606c40d683bf01c105b61cd8305004a18b40b6936f06a505b6182802501ae0c1c34986bb0a7e0f6c0c784ef02d914fe1cd8305004a18b49578352865b1aec19686e70a3914a60f8900c8a3719b415c40e1a7b24f940704507860e1bb49f2904a89c7464c4c0807e8973377c15d4425967a2d4463b8bfe8073157c175803885030a0400f8239232e1a9c2124321812a024c38d42f58d761a7c20884b91a76178c98e82f500d601a44328321065202f46a290dd0a3510f664783a6879b1d8c40f8100815b354c423814b015a06ca021c6010086459a1d8c4f101c90eb67f080e70e3e01fa1b3c85307490b2e2d188d4851f2f6c914864d1705))) (q (ReplayFast.packedGroup 6 0x314490e802b0e11042e32483cf0fce2e6a053c089133608540da819b13d2278401f89b908fe25d201fc06101c602244cd89e911060fac4ba80a713c200fc08540a78112266c07182150df21a7c8f9868f014e1812085c0891336038c1f5897513d224c418884df0f0e1e0411d913f0556065c1ab40e38112266c0718125021a042c055840a821708e48e6810a824b08e418887870f6e127c085c40713c227a411c8cd7078e26e439d812f1389038e203824e8153018401f408b8c9a426a044c9e901c6278404589d10216276c2c380a90112176c3e4410b8216127c4dc410b93d2038c4f086470152022c4e8858b087e1dcc3e18011138a0f3c23040e38152038c08c89b881c7022c4e8840713b6161c4f488870c9210fc3ca87cf03fa27142fc836e815327a417789748117022c4f6408f821a09d2045c3630a1e25d404582051371022e045864913d1022e1b1850f12ea02342c8808b0d422712046c36306b1022e2c7884513b501be0379028811326e44f089e9011203144e2408993c227a432389db1372163c36c878b0bb600444988311107e04341e383cb09ea26b2043c3cf093a26e203fc60d15c9018604380610112348403f91c712b50226121808780c234848e389411a42018404391a90115021e0438d2100c2101c91f887b0bc6022449b8f9511de2ddc2a391090cce0bd449c4087811a101c69080610d7a48fc43d8f1d010e1034362408d99ce0182044c0610d4a0222045c6c10d4e21ea044c6c100c1021e0308d21238d01fe9048d5919450186047807f010e1ddc3d1840700c1021e047808b113601fc04388cf0112101c88c893c8117023c665879b0f8a022c47d811900c1022e047807f199644fc00889090b2220f432680a880ff021c04788cf01c6226c499808b011a332c6888e59240a043411c87a711ae01fa07dcb2906fd01fe47d858f00fe32a206bc11309d5023e07d8d57011e022404686d518b2042c62a80d718d1042e62c8fdb0daa02ac0858767052e000c0668db882173164840808f011a32bc6b788051fba35d207dc08f011202346ab8c59231e32ec62a40e38116023453f40d7a2e6126a043c08701ae03862a0900281af255406b893d1946038440b40d7880e021a054c4071279021e04380a901ae257c04380a901ae2484045808f01c6202a06bc0d701f6023c04580e31016400c29d890c81f7023c0458c8901c71fac070c79d1995035e6c7900310e214ec47f81131a2102a604389331226400c28f853b1b1e072c6b48874810f021c379869d1db1021e36a895519961e6c3e28ca319c624f203fc64912a9018649e8ca312a9016e29d900280a307f4072404f981e16dc8f640498d42157c1758da4808b0dd438b4029876a48e2008c035000212f480780290022350427b81b90156011435b804f11a64f6428e8087076a0122027c03526ee00640148011036a080c01a80450d6e06e405180ab201e12f427b8d410002012482883bf02960bc45484045a01e4ddc000834f002212f401a8029008a403c279856f09ee01fc37d90d6808b12f400884f7005206e40558061078e35049bb8001000e057495580871e36016a008c0110002011486b8378808b004486b8035201e4ddc0008351003206447a64011a6ee00a48078035000212f4008853709de01141a8800702f61712022c6d50d1e1a1c81180450e16000c2de892f1fb2080c0b48488808b1b547f183d08023422c36a868714321704001906f109239c428b801110a644cc31d402980520474807800100a20d243a1800706920de417d4029808a013c014805199561bdc17e805080ff1cac03f80df0375013e01a84bd09ee4dbc0278f33097a13dc00a8082809f011417e84bd19be02ac08c81e0808b000401a8045201e3504043804f015635ac0e9888f1c4a447a043d36f006a0062027d00f097a13dc6a0803507ee012494581d3057d01169b78007201e0d446a084bd09ee0f1c6a9804507be3c6c0278b2680b74974043404f813206b48c98a811372276c2c7912e806b013c01a90d680ab463415f40518992239a027c03518d6071c0278d4f07ca403c29c8001097a13cc0868007163627845638bdd09d62fc2027c1c70a721e4c25e804f00a213cc08684c102f9014629c893b021a013c6a7900f00020d443c9811d01e6052c03081ab06f205ec7778ecb1e92055c243404f8002001a020cac717ba2f2c0fa8bf0806b403c29c80010f261b546a792bb00060de412e84bd09e609c4a0d88f4800312f40288035201e00043c985391a9e0f5c02086d508ae000c02d86bb2092015435d804e80b7015435d90ab009f051c0858327115d000680786a1097a1aec02880b9006a000402780538e7e05ca027c56711b1000600080418d421aec01a84bd045602e494582528003403c01a80b90d7612f43478001008226d402990ff09ed010601a900f097a02e439f86fb008243fc19290c509ed010601a900f097a000402880b9008200a439f802b0daa1a3c35d862b1b8e3e1c63a82bb1a8213dc235881902da2a42020c4bd25161a3c350804f00a6235491880410a6e25c405440538daa1a3c35d80bb1b661bec4da832506521c62027c68f0d7612f409784f7008243fc4da40418daa1aec46a92310fa63a4c548873f02d9000600086d5201e00d418984bd07fe104c20a8fe311aa) (q (ReplayFast.packedGroup 6 0x5960d189930dee320434f88f5090a11dc254849d008a05920d1c477190222e425484d911ea127424282e31bae087418b82e90702506c0d185e3138233043d0834d28260d3a10ec48513261bdc34f8164834f0b140dc40fb8daa069c07d421b988e3532108c6ef0ffa1bbc1a490fc840708745808b03040608e43f142038436068458182030b2e2bdc36a821d1602084457d81a7003d080e10e8b011606080c7108d7c843b087457d82118486084210ec6ef1606086c0d0821d0b2e083c57b421d84062bf457f8b031c421aac10d80e50e0a4ca4502864902322ba2108caff24121f6c32382110437197c10e8b008407080c580821b043b101c57d8aff000e0074416880124e5080e10d872f0ab6263c358924115b22bfc2038afb094201cc121920910121db413e82590405086e57f80e50436281410e909b0c92191c574811915f5087611c91a91d0d086e325909b047209148d48afa84072bfc39786b50d3a230c1018d5515f5080e2f191a9233210a4029841310d2062a0d7cb890ce5059e05b8e1b0cb1046e791848f1c790316852801c815f1e4c2fe40578a5a068200ec01d093e046c0b391c700ae0074362851f015e003493a81af166a2d9c0628b42835f149c5ba8bbd0d1648d20b3c01d080e1b148e381830a4e14cc5da89e31a8204bc6ea849f0051046e252801c80af1b0435391c7003a101c5f584a50d821a9c36291c716c6149c2fb8bb90002299a00ec6bd00ae059c02b801d0d821a9c36291c7035e2f8c298811a835f1b1428f80570d7a0bd400c411b93ce2d8c4a8811a80af007400086c50a3e1b0435391c7035e14b4101805714ce17dc5f54203830617dc51241af97be17dc52c4057897a27ec20890ab035e052447180c120ca16ca00ec6c50a3e1b0435386a3238e1af497e801d15ae050c17a8411215601ac8a480570d061a44262850d21ba157405e88c100f24fc421c849d1d210186030891c83ef018426b413180c204c20f0c0610cd5076e0308dce83af01846c241d580c21cd20e9c0610f81071e03091128373018487441b18002157a0d7c2671a790426381826a801318241ff83130e660f0c46a80090c020c9c31d84b5058a06bc21782632266086c11081090c6906be1be91328093464c37d86df1aae01220c8c85907b105f626283e882d3281c99d8a4482b33d0c4e38e6482af090c139410b82162f640ab93391699042e0ac8bcd0216293c35e8929080e07f45e380e5174a148c707864b17ad056608585f7149d042e0ac8bcd023205645e6801f047205a493a8b7f02162f5a0b4c157006a2d320abc17d02ae2f64362882d100205a45e68243035d05a60ab8167883200620abc4190322059c0dc8157200606c489883c70a7615045d280e502d1064629a815682cf059c5d281b903620d24189819082cf2c3c0ab81b90362274c03986b102fa317c7bd8b7f178e096c0f887f90e9a4dd40b341b982b22f320d8c5490e5e055a0cbc25f033a090c3b44157832e2f34121819702ae2f320d7d20917ad065e62189d300e62f4c0be84190dde2d5c734853b174a06441898e228323101c5e389d315724764587818f83e2044c0c7874b1f79063e08990d882fb05f42218bd90a4e403c5d2417d93a614cc2978bd90cbe2f1a0b4c9d32512139a0acc24302af35545eb414b82960a841538d608297346c14e8d1e826f365c35088be824b075443b40e388f211f476d8f8b0a123e0a053ce3d1cca182c7364089890625fa043c4071e3500fe05389b9007e276c4f480e313c2176c4f6808713a210b42fc858f0c9220f46978fa90fc219dc40583551231021e04380891956266a071c087110e07f2053c087110e029c0fe89e0814f021c044899b0dee00fc4ed89e90c8e176c6558fab13a2161c3b88db7061e25d411c83ea810f00fc05389e912ea192c044899b010e10ec0728de106ba000c67189312135029e044899b010e029c08c89930859029e4f0808913360bf405388090f16038c14186710571038e4f080a70ffe44fc044899b010e10ec071842d22b23f02071c2fd01560ff423780551ce9029e044899b05fa021c21d803f01ca27144f48465137202ac1fe85e108dd021e053828301c627144f4812513c2322c12188130fb6335c716808713590496044899b05fa1bdc01f89db13d2221c107811913a226e469889ad1172009c7c38672814f02244cd80e3014e08e46eb40a781c600fc07280a713d204644dc810b8c92426a053c9e913c2191c05340e392ea08fc4f489750c96029e01f809981ca426a01fc4070216056408580a7021a2784044899b007e26e44f48887013212fc11185a901c6066c23f897510e6102448540e38fba026608589e913c2176c044899b042a00fc4dc93a5085a038c0db80991b3a004449840e38216029c4f080891336085407189e9033606bc09287e50fb6335c3228930824b00fc21693a513a202244cd86f90aea164c65f410b814e04344f080891336085401f89b913d227141e7810b013206dc0cd812513a20c247ff8b9a824b00fc0539153243a3142085c0a7007e454c1fd89e1137227141e7810d01c6042c5949343048639ca085c9b90b2227a432489d1085a118c18440a793d22784044899b042a00fc4dc840b036a02640cd80a7002227142c8812513a210b408541258112266c10a803f01c6) (ReplayFast.packedGroup 6 0xc5412f836501da2084492823501aa30aa076c3650d5617646e191a7109e214442a8247047a40bc41287910fbe1eb4307830d01f234b41c483b3029e070403040d581f2197432d814f03c10306060800d200614ec06a40e39e1627542ca40d5801a002400680b30306093c12184d5142e11040068f0f1d3a0d1c08980d0818302cc50080bf09aa060a05fc009001902ce00680090306026636b824080b700240c1404b80b60036025800d01320c8c2f78185003a20b43bc849f09c102660258503080e0036168804b030a00748d9800d01321dc40af8185003a20b481783e08133012c2fb85ef013203940258001030900360258185003a20b42f784e10ef2039400682c9165d01fe7d981e900fd02b62cb90328133060c0259115144901fe1b184e480970264511807f004a012a03fc01900fe2d2c0c180ad16aa161c2578099144601fc5b480ad16aa2d2c47580ab089e2b9437b82fd09fe015406881b1265e0fb45a040ad830601fc5a5849f010e2ccc2c58c208133006403f8b4b0306193c122909b0b0e162c1528b5480ff02645118019030609143278b69061640bc3d3909b015a0394655807e815b0264511801903060914327909b061640bc3d38781227e2da403f8099144623ac10a80ad097e16a41118b6511220d743b040ad893e1dd204cc09916661b5400c80ad0586060a056cb330eea163c6358b54813300640258b650306191c4758c61000203cc0558861057e127c11c8098814f061407281e6813b21bc0da40578a4e015a041c4cf163101c64b7864b13bd01b67d3907c80d715f43bc405f8bb217745f6404d849e0a52017c2b7018d00b61b481b6802f32c46a091f6801300b4377801723b2301c35a8ffb26722d5c0178009019206bc035841e801300bc004801723b200b411484070d3e017c2c183dd1a8a179c059402f802e476437786b51ff64ce40168229080e059c041805f05121b5421a903f005d005e37781a90d6602fc004802d002e1bbc34f900323be13a4026805f0196079420f88d5073219ca02fc009080e3ed2026c6ef041d00be3778407095a03c479c400998864ce400480c10dde00bc1c690fc805f1bbc87e802f092a00b400b88d51aad00be0168009002e4764801802f186e14ec19e402f801203048ec802d05f2376c80186c70602101c29d83b90a3a319c056400984221bbc01686b51ff6151400b80c10512301c496822916ae459407f8009186e3a4c0818885080e03c4433804d0a76365c22d82dd035e0b0434a8d33064e04a4017851f1c3603b402f80d1084a217c04e80a701c601c402c806d03a502760e281d1027e3bd2038c06d0e423c040ad809d1cdd017e10886ef005a1ad47fd8545002e03041448c07125a08a45ab916501fe002461b8e930206221420380f110ce013429d8d9707de116c16e81af05821a5469983270252147c70d80ed05da395423981c300be0164039807101aa217c0718ea1023612040e9860b0e421cdc75b40d593ce0d8c4cb405f88e6029c0ac8ea11d3e380402f80d503ed040e060802d05121bbc1088c070d6a3fec2a28b57002e4594496822901fe47bc34f8f571b2a0cfa004c69f0bc6189c004818a81ff1a7c1948ce920360c9430c88d50c2d03063778c430182400c21940c18dde06a40168c43002e08a4377861b0ce61214203869f23be1b1c07f91d90106116c251806b0b5e0f0408186071fd62f1434a868f2836107c3348137110a0b3c10c82c1009a3cc41958d7b1846086c02f80d50e6e070c39081d308f2030474f83851319040e2d784850d3e119c1f78c731d26506c20f8669110a05e4648406b805a08a434f91312352178c41c846707de093422a818b00d5020e0168083226246a429d905881ff14ec07f833d010503fe62191df0dde19cc10986c7005a08a430d869f01fe44c42f186271072119c631818a81ff1bbc339802d002e12146ab8da31c15020e3778673090a101c6048668802f005c82d8c0d0a162e4a016c6ef02ca020c34486cd005a0d1410840c19dfe308c0ad8e6a805b020c344802102ca1bbc3668349080e4b8401640bf8dde39ea041cc4326ee04647f586ef20ae0594214869f03521acc8e483b91aa23f9c46290fd0692008428e93e502da05e2034c40726ee03940d080690c063fac11c83c704da0c2c35a892d068a1e2481387cd0a3e47542018969139101a637786890d9a101c136834502ca4b84203826d004200b601685e30bca1bbc0d48c371d2500b62f28a13049200b40418606804b05940124021942605940348021017a032406581e303ca16c484b8003017e0ebc34f861707ea178c13540bf8dde1acc8e490fd09f625e41f48c1a804301a420380210bc60dec2d986d502f900860348a1302ca02cc0b28021004b001c1bc83948043000450980210c0e020c2b1810508da2e4a010c0691426059411c824b016602fc01080250122087408488a307ea001a05fc40702ca01a450980b3017e03ec2d940bf819a254c6ee83f5075d02ce37786b323921b3461e850512f20cfc1b688150ce501a62038069016602f405f80c110f901a60b28069188603fc1a58783003103fe0348c430032151c45c80ff027a040c0ca406982ca087c1a98019117201a407f8103020e001c1bc817b0c3e00fa10fc6931aad08760ae896112ae23440d1c6ab05c9)))) (q (q (ReplayFast.packedGroup 6 0x1f43508023004e008c33e868300b101f601186a1001a00dc14980570302325a036c023021a06ec3d9810d037636b4011805b031a1d8a02dc0230cfa1a0c849405982ea43b201bc0230d3a1a840c6855e806336b401186dd188e1752011cc39002a364c01180888057005436e8672801719fc0498097017a002a011c0150dba19cc173822d0046194c2c9801500620ae469c869f0d3a19946be8338804719f434180590a2630e4011800d00b200dc0158de4806f00dc0118c390d3e1a841da927100b501660118dad0d3e1a74350806d00b20fcc236849f23e206ea02dc2791a7101660118c391b92003420e80150dba00dc3398dd304ee09e46ad81111a7100de00a8d92804736b461c80371bd6005436e8673086210ac254841904c202440118d831b0e35fc1d58479080a444402c80d900b633ec09281ad1ac20d5466c405983a2016400a82cd00fa358419482de8047016406d8dd308f237246de8bcf03a20b1c01140378cfa1a0c289867d0d06145c01b8dea81230c9c7708316806f30e401b80150dba19cc2548dad18721a846898d9302e241f408a808984ee356a01bd26d006e3792040c4a5001901f600a81d103b6071c1638d428063005434f8225006101de00a814b18ae313414d8c5280db1a7435085d31fa1016e00a80db01a6315a01cc6a100d900c648b824e805710846e440278ec60402011c7bd03a9005602d80230d0a00ac33e8027066e0e5c01881490286005434086dd0d3a1a848848627082a142428885d500721e7a013c0310056016c00a86810cfa0e3403b8c1f01d2009c31340778046016c1c9838d0062051c0a1802b002a1a0433e80770a12189a03bccff0d3a1a846d2812d02c24d0c01f8251005900c6015802300b6005433e868506760e348ad402b80460964189805b07060bb434e8dad071a0e5c1a083291b7a344c66381c3005600fc09a801d21f220cc3ae88b3014209fa015c6dd02aa053c61c8c190349008e6d6803100b60c047df82f90d0200541bd80cf005606f434f824f0dba1a743508683071a0e5c1a7814d0412367c072800d0046015c69c8cc71bca344c6de90950672184c0bf89d706e21dfc0d28c3901ea03640eb40238062008a02dc05b006223c434e834b0d3e093c6918189212a4e6419c83651b31016e33e86850d3a016c16d82d922c5016e0188b8880931a7c35081ff0bee1fb2011c69f0d3a1ae200ac69f0062005404a80911ff234e46bb8c6f054216bc44c889f112a19546f840158046005433e86850d3a012402d807708361e7c16d833f075d01de06684830ea2098202dc02301d201f40bb80490046005433e86850d3a1a0c07585130906201c3cf9163069604b2025c66518fd012606580c9004600c43508e1b005601240258fe50ec601da025c0cb040e079407582608093008c07480310056386c06480150cfa1a1434e86831832376c1c6833f069e063428b8089036900ae34e814102920d3c612402780fa142409640238062005434f824f01ed00560188023009237b416c86a104de09ac00a80270056012c2a381270a8e00c416c869f1b5a34e41948ddb0a860512025c69f0d4200341fc8dc9187230dc20e8dd280470b6433e868306c203a400a802301023f9413783030286410404d8044809337b416c80310d3e19f4350868304de09ac1898015004e00ac02483291bb6145c28c94190832012c09381391cb605146788ca702a231fa025c2d900920d045c440498d0a1a8409681271f1a30c4683404386c620a2006c00d0cbe012c0248043001a016c05983bb15c102ce02592b10019016e02d804b0092010c00680090dde060c2aa91e501a240bc0f887a71f624ac45b1405b8096010c00692b116a1012e02581a1001a012402d80bf030603949b680d102262d4c32390068097016c05f8183009200340258b4326da2d9c068864717fd012e02d80bf01660394024800d00962cdc2cb80d50306080c006936d0e5e2cfc068851f0c8e43da025c05b017e060c05980e50092003407680f115b64db43978b4901a2147c323804a81e30354006406f8b2e01ba076c05b01ca0124006936d0e5e034428f81130f7503561a19106816725a4006405b801a012402d834501a20d0c0218b6316a22cf45708113185d016e024892d0019012600680b31b1e003402d800d0166035483d80490d860b2a06ac0b3001a1bcc04290030a76090c2f7869d01da1bec06a859481db02cc83d800c810b021483783d481ab0e3c37240c18b2e0352059c00d06620122025c1f10ba101260218b63151a2d4405f818300922b84025801106ca1ab4021800d143e193c48c8b47097e4d84122852901a1012e0218a8d017e060c5b18b3d0086090c7598b5e8093012c0218b3d001a1bcc5a8869d1db22d1c6c7932f01a1010e07680c10166182400680430012060c02480f10e26308422784e081e303040218049001a00240c180ed0d5602cc12184b708b22b8a024c00d0dde0bf41a183a109fe003c0244043818218240c880f104be010c6ab800c81e302cc54784b7052103b6006805b16ce02cc32387730f6e487a06ac4b112d9030600680090166060c06084d5144a22340068c210486093c27e844101aa27c400686ef093e286c1b1800d180e03b406892010f4e4072076c00d180e034408988ab26fe285a06ac2430d56) (q (ReplayFast.packedGroup 6 0x34121824f0a5e01cc77293471c5d00ce32f802680630e0c01385ef005600c4378803323e6046422383a28067009c01886f1004617bc015810b13ee00cc51b914b0a8200e2019c0270de215442a684f9082d00c601185ef0056042c013803313ee2914018937509d500ce2f7810b0066004401e4033805600cc01340238216014c4b589cf0046091459040238046009a029c2990216014c22789b280a725ac22d89cf002226cc08589bb0b221924046403d81ca0d940298059137600f43c787a7109e34b47f4838707121fd416285990b76078407e80f520e100f61b2902f0ef20c2c186803d021a043c0f4805b070e0aa44b58d6b136619244e7405b83e607ac3d487a50f561e447cc87d11a5a3fa489387f5105e16fc16981d6807b0c34087830b007a08e443683650d5a228461583890b360c7c3d487911a5a018425987e90be6177c4e591a9139901661b2802709d6407408987a7205e00248f28b9c80a70d9448781a11392452c0898781205e08d47cc87a7224e1fd41c3838905a6071423e80dd026100c64fb8a3712d6035c522402b804e002401380310d9e00ac52389cb1792042c2278b790c9200445ce8b6f269100c6015805300b200c401386ef148e00446038b9d031e272a018c031004d0166004802680a7009c52280691781011e99c80268057009c00482ef1791009e0858053008e001c02380270bee016c013864b008e109c0158407003203940fe8f1d114e0a02015c02700b60a1c023805321522c1a013c02b004e011c00e882d240a40bc029830b061a08e40868063003e01fc583402b804e016c023801d105a204440086a5053e00ac0a6805b008e007441688011d6a0f1c2ed9205205e20ac352891100fe0162015c05b0c8e00ac02386a5003a20b44088801004e0a7c02980c500d615f4261929c80d701b4023402b808e00744169205205e014c03f8990804f014c503805b008e00744158f991f6608c48f686530caa292401585bb181e009c98e80188057011c52284070056291a02dc05b008e007441b87ad00a62c2c3068a4a80b7004402d8047003a20b4902902f00a60c2c1868239021a018c03b807f00d501de029804700da2c1c3268aea80db00744169205205e01fa02dc047003a20b408c801f04721e1202cc053008e264410180c315d5014e0238053222a042a015c01d105a20042f78243241200aa029c053008e042c3f18239018e1df400c4053808e042c029821500b2471c4168f5d06ba04aa02cca47008e4d7c0854053808e042c029935f148d014e08580471792471c8ed87e3105a043411c920504ea2de474d804b8c921de2024d1c7105a48148ed8c8d06b5011e0248bcb04862f540248bcb0096011c5be88f300222e8a025ca4d00922f2c122804b008e022c5be404b808e012c00893928097011c9c98b7d0b1e4aac0248bcb12462934122804b001a042c2a5830b0f0240bc7cc878d227e1e9c0298ab7013218340ae8b0d0df2085425d8efd02a6129c02240538d5a0dac09191890dd2167c18e404b80922f2c5268245008e2df432683cb216901260238b7d009219245ea40498092011c203816525562c341ac836302150126023840725561d24024815d0e4e46a2024ca4d008e101c955874902160cbc5ea40479246042c0238bcb080e006408c83f10e5a2f5452680e502ba192c1974047808e2adc0258b0d00920d7c526404b8216011c55b86f71f562f5432385db009629342ff87990fb612740068245061e38b45d1404b85fa0802023c00b008e1bdc36f8049149a02ac32282fd217e12741cf80528093011c5ea891f0bb61bdc12280a904f646dc23d404782162c341b18047040a2932023c10b0c822c3201cc3650f0240bc7cc87a712021fd201bc009160d00ce0048ab080634ce4006402b94964e9c5e440278dae149494c40238012272a00ac765171a48245cb400b8056008c6d6800b0d3e093c0238c65044e23940138683002a01540b7867d21da008c6d6800b0d3e093c0238c65044e23940c0801500aa05bc06f8ff907a61334013867d0d0a214c19f80908017009c0118437001600cc6f2400b80461a8401883cd002a00dc15f800b0d3e1a74025403780621d8c01140319b5a008c36e807c804f008c3d980231b5a00c40c08027037500c603680279b5a1c74011400b8046009c00584371bc9002e6d680230e3a002a013c0271b5a008c005818713aa147c02d40279b5a008c00583d3030e039c32980150b26076446682b9004e11142e68048804f00546d6802300160f4c07381d9119a0ae40c386a1004e00c43a28076806325dc2958a42804f009c011800b0062207c64b40319b5a008c01b800a804f36b4011800b07a6039c0ec88cd0b26061c0188027006f172421b80368063194c0198444804f005415c86a10066363469a8d71053625dc0898a428017009c018849100b200e40054059806201640868089012236b4011807b02ea124433e868510a60cfc17391bd019d0246011807b1b5a05d40c680150dba1a747968fbf06cd022602c80331b5a008c036818d1bc901666d680230dba0164036807d83020692036c0230d420a4a02cc059006212446d68023002a19f434286dd0d3a1c041d2802702ea060403d8f2d036a4b7c19f81df05ce033a02cc4370045009e01186a1004d00c66d6803100da) (ReplayFast.packedGroup 6 0x1de424e87e30029015e0038003800601a202ac05501ca015c003801d105a01643bc405780aa039437b80390046015c00e80c5105a20d45d8902f0fa20c2c48383390a4602b202bc02f014e3574406819906d639e4309405580aa0014057800680ab00bc00e882d205e241c02a85fd0f2632ac00680230a5a4b0c2558a6080ab0074416902f120e20ac7cc80550f260034296805700b3312400e882d240a40bc01792c314c2297411b8f1680af00bc02b8b1d03121f8a02bc02f181e2fbc1778a6080ab00bc5188779009f163c946804f15dd011e11c87970039011601c8022808315fc0114037a52247b40cd85930aca00ce2e78022805f0674416801d030900b62528004804f031418c8b6e8007003c36d86d50046000c17e83fd0572009c10684ff074a0e9c12e8c850fa636e40da81810fe5009e00182fd057e1d8c00182fd057242dc17b40038006083401786db000608340a686d5001e0e0c27f83a504ba41b401687d301560ad46dc80270ad20dcc31d86010dc2198489c916b00ba37442d040278006083436a86db074a003c27f825d0fa60e9c8378c930d0e1a448b38c1521d9000e36d8003026602c436a86db07a60e943b1802c80071bec36a8165004e000c234803300061b5402a82bb22e631d40334033872e00be15b81dd036d009e36a829907060e3c016838d18820ac41b980a301560ad431d828522d644cc89c86e70dc24a140dc84750cc1003e0b2802705fa00cc017890b001e42242538497008a0d3a019c5572005009e070802f13aa0abc01980a32112085437c829907060d3c17e890b087a0ac40228471004e15a40df863b0c020a1406e81a680671bec013402f842a1be421184c3094a059422f8037016a00141a082170a9e00bc019403782ca1294261845f07e600dc15787b30cad00c601880471636018403140318062010402d803e8063011c58d8031254a3f4c22940418082015c011804716360d040a18059201e08345d988231d46043497681ba80b3011c58d893f0a8e01041a0805900ea01e443f405997e248540ae8047163601041a080570046403c1068bb3032612c4086830d0f02017c33d404197e22b1c1b586ad17ba011c58d8031201e008c0208bb301823844427920506ae18cc5f64047808e0e0c45d8bf100b201da023c3831176015c011804700e2162c2c48b8b176608146a0810d10c613b2023c3831176011c1c188bb00ef143c52f405b80ae008c5ee932f00b5015e0188b1b00ee01ec5c58bf11176015c03880110b222eca03dc03116362fc445d820514be00c43208b1a80ef3f4c0188b1b0daa2fc401b805880e320f436c882900d744fc3c581e909c901a637b801a80c30e0c0308ac708be0a6437c82150b6a009c7ae82fd00722fc41ae928511b61ab40958d8b1a161e3c06e831d0636070416282f303f5018658d86f900d200e403040699636018e52f802717da218c2e3824f08a2347417682571215018622f88db042a117c0138ce5055e0d0494287630cc1016e0088bb280af2c6c02d8bdd14be2e2c51981cd00ae07bc5d983331f5a1e744b2909a80af2f745c5858b0b22008c5d9853700ad016e5198b8b0b1e171c84d405986c60044072844f1e360d6202bcbdd17e224ec08680570f020c3202bd13f0fba16940cd84bb25222c6a024c4b10b1a1172023c205010d00f6185830d0472023a005c00b108900e60058ed8806f002c684403380161dba015c00b1a2d009e00591608037002c36f401799ce0016003800d0036009c00b800500562b244f18cb9176900ae0028cb10d4a00ac4b78071193e039410a804913bd00ae3528005196200c4011903d154e392c086802b0956072a015c005154e00ac4169205042a06d40cd91888063002c2244017804e001400680310a66005c0cf8984806300c40028033051632da019c031003633d400289f9042a01245624031800a32ac013801b23ee00c456492a11ae500c6002801b004e32ac01191f7005620b48d98031182212ac2e14031a05e0c2c9028bdf14a242b48c48d6d054615943bc402b99e605aa013d00f0016009c08f801b000a003412786f70dbe3b648b3859500461bec0909095067212c42c48527238e49ac70f86cb105a32b4839819b0aee18c40fc40278bfa006e00d8005001a009c5648bdf1f2a20b48178031005608347cd8d6a806300345ef852d0d52031c11c87be804f006c00286bd006200cc1a791f700221af400683f30abe3d3c01381168067003400d900f00ae002c006801b19e620b43ea8031000a1bdc0138ed91702072c63d8022806302ac015811f199900ae00586bd069e275416a401b8056117c10a8031021a06ec017800f12160d7400d851f100500c68ed802b800a002c5f78215108a34247ae8023005a097424f8db9055a2e32013c00b0dee12ac76c8023804e00240138c430062008c583802300622644023800d00e600ac53a80270692065c29a8b088063009c6c78047004e355c4ea81728057009c8ec8023004e00dc01185211615008e01180270a92472401340238046190408540238216008c0138031006600e4008803d005601640d09339001a136c0ab402b80562ac202cc02303e2042c1218c2880a714bc00640398062291c01180270072147c2a2853b001a055c51b403980660e0c0b48a450062008c0138a472672))) (q (ReplayFast.packedGroup 6 0x1c1bf400980060034004805d003d0026006801300220c4c00480708027003402e805480230034008805d00f60122008c01100e2004c1b1805d0095004e997803f096201ac03c91a90bc644c4600800f04720f1c32480192282082c02c84990336043404e401180ba0142006c00d000a191c007400d801a0f8c04f8fea801b00440068119002a009a008c119002a00ba006c3e30e5a003c30380790472068a000c011001a093c807937700020d3c009800d26ee000c026401380024ddc1a8800d00c60de40218f0c801b112c9bb84bd0f2600d429c800d0e4a0f946e58e0d0762043411c805b22ad00369bb803500ee4ddc0028539097a353c27983c7021a48dc0074001817202940378001021a00346a783c7001e001403b9236801b004c807806f00020d4c01f8077049e457c00640138026353c0378001004622c400b40238026353c80789d50df601a200bc077049e1654034401380de0474016800100ce001425e83c7004a06ac014801700560f5c991800f0046176c009402b802e01bc0008067023a00b401280ef0051005e037811d005a0094277900f007e12f43c98075002e014c3658068805306ac0f4800109de403c01f8005021a1aec25e8517006604a400785db00521e4c03a805318221d340b14029878e0014009c03d00250096000806f09de047425e8025007644ac0158029242e010401884a9228500ae000900f00e500960008067078e018403784ef023a00ac01c802500d100ae35d8001097a02dc065837703be078c8a190c50a321e4c1ed80650056506201cc06f023a00b401881b70072000480780bb1bd201ce3c98072805b00040978c6d039e08540168839006206da030c00500c242d2039c6f700ee093c071406fa6de12f427b83c7000a003c121938280bb1924007404fa13608e4023c105003100360068e2a808b090c0024043802201da01ec5870b160122006c073001900e62b085b28063158482540238b0a008a016c5a50045009636a80228013002401240178f260eb200ac64b001d004e03b883e801f00b40088013001e019c0f6805a801f004c0078023002a011c00b803901f6113c038400b8016008a009c013005b00b400a8047002e0d8c00a850f008d004e0228017002a011c1b18205009e16441ac400f808a00c40098589002a011c00b800f0eb200b2007c0170ac201742c48015008e4cd40cd8363002a011c1c58829200e013c0f4810d001e06cc26e92e68027005c018803d008a1624009806700e201bc24e8e328027010c5098017006200f402284b1002a011c01c802500420d8c9978019007e22e409d801300d6095403c406b8d561bac720884e8087005c018803d008a0054023805b00321cb4420807906c6175c35580c0806300c4021840700cd010e0228589006200b42039381000900c60228589002a011c00b8363006220f436c806b008500c600b8015008e0d8c102807a800b0014018404d800a013203dc005010d00fe002803e80f300140ae4077800a199203ac005056501c60028f1a80db001405a4067800a3f4a031c00502f50186002908e80bf00145d0405d800a399a02dc005259d016600288fc80af00144b04055800a2dca028c005153d013e0028b948097001457a4049800a2e12023c005164501160028bba807b00145f24039800a255a01bc005148100be0028a10805b00145344027800a29b200fc005173100760028bbe802f00145fc4015800600145348015006209147e986f7002e2f9401c80230b0e426a00bc00514d20054018824506161e1c3db849f172a44040404015880e00145f28957002a005c37b801903fa2eec01c883b00464b3c9979007039200fa00bc00512ae014200ac00517ca2b440028bf90dee006401c883b00464b3c0fa400f800a2f945fc80231cce0122003ce470045001600a8005000e1d5400b4007800a001c2f18015002e2ddc1098d3a800f003c00a8007000a154c00b400f802a003c0728007000a059437b801d003e009c016864b115900b60728acf232e4b5c3288e191539009e0138a6b1c3227f2013c0e5130e258c51a401f803e28f45318a2f14ce3264022401f81ca22b43ec8b8e803b2b3c9869196802b001400386f7003a20b481786bd003220ec00a4007800a1af400c8007003a20b4817849d002b19c400f400f880e00160028015001e17f424f8004802b00b400a801d105a48148178005008e00f40178015005a00744169205205e009c4a6807f0105009e0178023003a20ac7cc882d240a46cc3bc8e8d004e2bbc01b8b8c808f00bc00e88370f5a20ac7cc882d205e1bd402580471f6247b430681e90b26297424f8cbf0c522dbc3bc404b97de29841778b1c808f00bc781402d8016001200ac02d000b01540178015000a0074416902f240a011c5ef830b047200f4063807f1621011e00a8005008e0054002801d10563e64416802f00ae031c027804a80af005400280550d7a02ac62286450ac642dc5fa830507e9005624e8057002a031c003801d10563e64027882d005e012e02c8b1900962bba02cc01d105a00bc3bc806d1299013e01786d7009d015e00a8055005e2f7c8e3882d105620dc9028f990f5a01640638057162200dc0724059805e02ac1fe864505da256202bc02f17be1a941479196802b015411c8057003a20b4400803501ca) (q (ReplayFast.packedGroup 3 0x2001c001000641ea002d3390001000e00091bf00021a1c882834723b205cc00086f301090006000800d093e00142038003049e01dc252806d07e63c42002c00500120394003909b0472011c03b4009800e002c00280e500124d2401f808d00ae426c1ac823906ba018c0228a130032180c8d4878318fa2fec45c40098012002a002c00b000a003c0048036801f001400e800b00be143a005c203001a001600285890015001600680070db21e2c2038004801b001c07286d90f160034002d1e50009003600380e5009d002600e8363000e113c1ac805501ca162c0054007801a016c0068009001e01c432480590042) (ReplayFast.packedGroup 1 0x60004004800513aa05cc00d40038012000c00340018002001a001c00312f100061a2800080131bbc0004007a3be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40244 : (runProg 6 (evenMask 217) (s40244,get4 s40244 0) p40244).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h29 h30 h52 h64 h78 h84 h90 h93 h94 h104 h107 h110 h116 h117 h118 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s40244 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3776,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u78 Z785 78),Z5235,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1768,Z5960,Z1768,Z1768⟩,⟨(R (R Z2607 u116 116) u118 118),(R (R Z6729 u52 52) u116 116),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4036 u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z5442 u127 127),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6116,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z2951 121),(R (R Z7020 u52 52) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4562,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u120 Z1228 120),Z5615,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u107 Z2220 107),(R Z6312 u28 28),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3321,(R (R Z7488 u52 52) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z586,Z4805,Z586,Z586⟩,⟨(R (R Z1605 u93 93) u127 127),Z5732,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2344 u110 110),Z6500,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3563,(R (R Z7830 u52 52) u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z823 1),(R Z5254 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1833,(R Z5992 u28 28),Z1833,Z1833⟩,⟨(R Z2660 u116 116),(R Z6783 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R Z271 u14 14),Z4318,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1082,(R Z5463 u127 127),Z1082,Z1082⟩,⟨(R u104 Z2071 104),Z6170,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7097 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u78 Z479 78),Z4643,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1369,(R Z5646 u127 127),Z1369,Z1369⟩,⟨Z2253,Z6360,Z2253,Z2253⟩,⟨Z3372,(R (R Z7603 u52 52) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R Z621 u14 14),Z4839,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1654 u94 94),(R Z5764 u117 117),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2425,(R Z6546 u28 28),Z2425,Z2425⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z877 20),Z5275,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1885,Z6032,Z1885,Z1885⟩,⟨(R Z2743 u61 61),Z6822,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 Z326 71),Z4430,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1129,Z5492,Z1129,Z1129⟩,⟨(R u121 Z2117 121),Z6218,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7179,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4691 u127 127),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1426,Z5670,Z1426,Z1426⟩,⟨(R u107 Z2274 107),Z6404,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3424,(R (R Z7710 u52 52) u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z710 7),Z4863,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),Z5817,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2477 u64 64),Z6600,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3990,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z928,(R Z5302 u127 127),Z928,Z928⟩,⟨(R Z1945 u40 40),Z6068,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2849 u56 56),Z6865,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z362 71),Z4492,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1169 71),Z5593,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2159 u58 58),Z6260,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3229,Z7367,Z3229,Z3229⟩⟩,⟨⟨Z564,(R Z4732 u127 127),Z564,Z564⟩,⟨(R u29 Z1555 29),Z5700,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2295,Z6450,Z2295,Z2295⟩,⟨Z3473,(R Z7763 u28 28),Z3473,Z3473⟩⟩,⟨⟨(R u71 Z748 71),Z4892,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1749,Z5845,Z1749,Z1749⟩,⟨(R u57 Z2522 57),(R (R Z6668 u52 52) u116 116),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3783,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z791,Z5240,Z791,Z791⟩,⟨(R Z1790 u43 43),Z5968,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2613,Z6735,Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4046 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u29 Z1034 29),Z5447,(R u29 Z1034 29),(R u29 Z1034 29)⟩,⟨(R u71 Z2018 71),Z6124,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2955 121),(R Z7043 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4583,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5627,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u107 Z2224 107),Z6324,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3326,Z7514,Z3326,Z3326⟩⟩,⟨⟨Z590,Z4811,Z590,Z590⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5739 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2354 62),Z6508,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3569,(R (R Z7849 u52 52) u116 116),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z845 65),Z5260,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1848,Z6000,Z1848,Z1848⟩,⟨(R Z2664 u116 116),(R (R Z6791 u52 52) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z292,Z4330,Z292,Z292⟩,⟨Z1089,Z5468,Z1089,Z1089⟩,⟨(R u120 (R u104 Z2075 104) 120),Z6180,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u57 Z3022 57),(R (R Z7126 u52 52) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z493,(R Z4648 u127 127),Z493,Z493⟩,⟨Z1375,Z5653,Z1375,Z1375⟩,⟨Z2257,Z6368,Z2257,Z2257⟩,⟨Z3378,(R (R Z7628 u52 52) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R Z651 u93 93),Z4844,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1659,Z5769,Z1659,Z1659⟩,⟨Z2431,(R Z6558 u28 28),Z2431,Z2431⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z897,Z5287,Z897,Z897⟩,⟨Z1897,Z6042,Z1897,Z1897⟩,⟨(R u62 Z2780 62),Z6833,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4455 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),(R Z5498 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z6228 u52 52) u116 116),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3116,(R (R Z7200 u52 52) u116 116),Z3116,Z3116⟩⟩,⟨⟨(R u107 Z538 107),Z4703,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5683 u117 117),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u107 Z2278 107),(R Z6412 u28 28),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3430,(R Z7737 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z719 7),Z4876,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1723,(R Z5824 u117 117),Z1723,Z1723⟩,⟨Z2487,(R (R Z6622 u52 52) u116 116),Z2487,Z2487⟩,Z3671⟩⟩,⟨⟨⟨Z141,Z4006,Z141,Z141⟩,⟨(R Z964 u84 84),(R Z5308 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z1954 104),Z6080,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z6879 u52 52) u116 116),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z366 71),Z4506,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1175 71),Z5598,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2164,Z6278,Z2164,Z2164⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7413 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z573,Z4774,Z573,Z573⟩,⟨(R u29 Z1564 29),(R Z5707 u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2304,Z6460,Z2304,Z2304⟩,⟨Z3509,(R Z7767 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z758,(R Z4899 u117 117),Z758,Z758⟩,⟨Z1754,Z5855,Z1754,Z1754⟩,⟨(R u121 Z2547 121),Z6700,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3803,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u78 Z798 78),Z5245,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u107 Z1799 107),Z5976,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2635 u52 52),Z6744,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4214,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1072 u117 117),Z5452,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2023 71),Z6134,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2959 121),(R Z7072 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u26 Z454 26),Z4622,(R u26 Z454 26),(R u26 Z454 26)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5632,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2233 107),Z6340,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3333,(R (R Z7544 u52 52) u116 116),Z3333,Z3333⟩⟩,⟨⟨Z594,Z4830,Z594,Z594⟩,⟨Z1639,Z5745,Z1639,Z1639⟩,⟨(R u62 Z2365 62),Z6524,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z853 65),(R Z5264 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z1855 104),Z6008,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2725,(R (R Z6804 u52 52) u116 116),Z2725,Z2725⟩⟩,⟨⟨(R u7 Z317 7),(R Z4354 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1103,Z5482,Z1103,Z1103⟩,⟨(R u57 Z2089 57),Z6192,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3046 121),(R (R (R Z7135 u28 28) u52 52) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z516 u43 43),Z4666,(R Z516 u43 43),(R Z516 u43 43)⟩,⟨Z1384,(R Z5659 u117 117),Z1384,Z1384⟩,⟨Z2261,Z6378,Z2261,Z2261⟩,⟨Z3386,(R Z7648 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u78 Z689 78),Z4849,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u1 Z1672 1),(R Z5775 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2440 107),Z6572,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3883,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z913 u84 84),Z5292,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1919,Z6052,Z1919,Z1919⟩,⟨(R u62 Z2792 62),(R Z6844 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z334,Z4464,Z334,Z334⟩,⟨(R u7 Z1146 7),(R Z5504 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2140,Z6240,Z2140,Z2140⟩,⟨(R Z3121 u116 116),Z7262,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z548,(R Z4708 u127 127),Z548,Z548⟩,⟨(R Z1445 u84 84),Z5688,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2282,Z6424,Z2282,Z2282⟩,⟨Z3443,(R Z7745 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z725 7),Z4881,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1734,Z5830,Z1734,Z1734⟩,⟨(R u104 Z2497 104),Z6644,(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3706⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4019,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z969,Z5432,Z969,Z969⟩,⟨Z1977,(R (R Z6096 u52 52) u116 116),Z1977,Z1977⟩,⟨(R u120 (R u104 Z2924 104) 120),Z6950,(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4514,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u20 Z1194 20),Z5603,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R Z2183 u110 110),Z6294,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u126 Z3302 126),(R Z7449 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z578,Z4779,Z578,Z578⟩,⟨Z1571,(R Z5713 u117 117),Z1571,Z1571⟩,⟨(R Z2316 u61 61),Z6478,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3521,(R (R Z7792 u52 52) u116 116),Z3521,Z3521⟩⟩,⟨⟨Z777,Z5210,Z777,Z777⟩,⟨Z1758,(R Z5862 u127 127),Z1758,Z1758⟩,⟨Z2566,(R (R Z6710 u52 52) u116 116),Z2566,Z2566⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3821,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z809,Z5250,Z809,Z809⟩,⟨Z1818,Z5984,Z1818,Z1818⟩,⟨Z2655,Z6757,Z2655,Z2655⟩⟩,⟨⟨Z247,(R Z4240 u117 117),Z247,Z247⟩,⟨Z1076,Z5457,Z1076,Z1076⟩,⟨(R u120 (R u104 Z2062 104) 120),Z6160,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u121 Z2963 121),Z7082,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u78 Z467 78),Z4631,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1360,(R Z5639 u117 117),Z1360,Z1360⟩,⟨(R u107 Z2239 107),Z6352,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3351,(R (R Z7586 u52 52) u116 116),Z3351,Z3351⟩⟩,⟨⟨Z598,(R Z4834 u117 117),Z598,Z598⟩,⟨Z1650,(R Z5752 u127 127),Z1650,Z1650⟩,⟨Z2409,(R Z6534 u28 28),Z2409,Z2409⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z864,Z5270,Z864,Z864⟩,⟨(R Z1868 u116 116),(R (R Z6022 u52 52) u116 116),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2735,Z6811,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z321 71),(R Z4366 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5487 u127 127),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u57 Z2102 57),Z6202,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3059 121),(R (R Z7161 u52 52) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z520,Z4674,Z520,Z520⟩,⟨Z1390,Z5665,Z1390,Z1390⟩,⟨(R u107 Z2270 107),(R (R Z6394 u52 52) u116 116),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3413,(R Z7693 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),Z4857,(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨(R u65 Z1694 65),(R Z5782 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2458,Z6588,Z2458,Z2458⟩,Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3931,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z917,(R Z5297 u127 127),Z917,Z917⟩,⟨(R Z1923 u117 117),Z6060,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2839,Z6857,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z339 7),Z4482,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1161 71),Z5588,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2147,Z6250,Z2147,Z2147⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R Z7290 u52 52) u116 116),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z555,(R (R Z4718 u117 117) u127 127),Z555,Z555⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R Z5694 u117 117),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨Z2286,Z6440,Z2286,Z2286⟩,⟨Z3469,(R (R (R Z7752 u28 28) u52 52) u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z740 71),(R Z4885 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1741,(R Z5837 u127 127),Z1741,Z1741⟩,⟨(R u57 Z2509 57),Z6658,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3712⟩⟩,⟨⟨⟨Z182,Z4030,Z182,Z182⟩,⟨(R u20 Z982 20),Z5437,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1995 7),Z6108,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2945 57),Z6984,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4536,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u120 Z1217 120),Z5610,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2188 u110 110),Z6304,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u126 Z3306 126),(R (R Z7472 u52 52) u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z582,Z4800,Z582,Z582⟩,⟨(R (R Z1601 u93 93) u127 127),Z5726,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2321 u61 61),(R (R Z6488 u52 52) u116 116),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3531,(R (R Z7817 u52 52) u116 116),Z3531,Z3531⟩⟩,⟨⟨(R Z781 u14 14),Z5216,(R Z781 u14 14),(R Z781 u14 14)⟩,⟨Z1762,(R (R Z5871 u117 117) u127 127),Z1762,Z1762⟩,⟨(R (R Z2584 u52 52) u58 58),Z6723,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3778,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u78 Z787 78),Z5236,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1771,Z5962,Z1771,Z1771⟩,⟨(R (R Z2608 u116 116) u118 118),Z6731,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R Z191 u84 84),Z4041,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1023,Z5443,Z1023,Z1023⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6118,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z2952 121),(R (R Z7032 u52 52) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4570,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1229 u84 84),(R Z5616 u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 Z2221 107),Z6314,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3322,(R Z7491 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z587,Z4806,Z587,Z587⟩,⟨Z1606,(R Z5734 u117 117),Z1606,Z1606⟩,⟨(R Z2345 u110 110),Z6502,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3564,(R (R Z7832 u52 52) u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3833,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z827 1),Z5256,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1844 u40 40) u52 52),Z5994,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R Z2661 u116 116),Z6786,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u78 Z287 78),Z4320,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1083,Z5465,Z1083,Z1083⟩,⟨(R u120 (R u104 Z2072 104) 120),Z6172,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨Z3018,Z7098,Z3018,Z3018⟩⟩,⟨⟨Z481,Z4644,Z481,Z481⟩,⟨Z1370,(R Z5648 u117 117),Z1370,Z1370⟩,⟨Z2254,(R Z6362 u28 28),Z2254,Z2254⟩,⟨Z3373,(R (R Z7610 u52 52) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z626 78),Z4841,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R Z1655 u94 94),Z5766,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2427 u43 43),(R Z6548 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3876,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u26 (R u20 Z879 20) 26),(R Z5276 u127 127),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1893,Z6034,Z1893,Z1893⟩,⟨(R Z2744 u61 61),Z6823,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z327 71),Z4432,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),(R Z5493 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),Z6220,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7185,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4695 u117 117),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1427,(R Z5671 u127 127),Z1427,Z1427⟩,⟨(R u107 Z2275 107),Z6406,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3425,(R (R Z7716 u52 52) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z713 7),(R Z4864 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1704 65),(R Z5819 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2479 u40 40) u64 64),Z6608,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3992,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z943,(R Z5303 u117 117),Z943,Z943⟩,⟨Z1949,Z6070,Z1949,Z1949⟩,⟨(R Z2850 u56 56),Z6866,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z363 71),Z4494,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),(R Z5594 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2160 u58 58),Z6264,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3230,(R (R Z7393 u52 52) u116 116),Z3230,Z3230⟩⟩,⟨⟨(R Z569 u28 28),Z4769,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u29 Z1557 29),(R Z5701 u127 127),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2297,Z6452,Z2297,Z2297⟩,⟨Z3501,(R (R (R Z7764 u28 28) u52 52) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z749 71),(R Z4893 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1750,(R Z5846 u127 127),Z1750,Z1750⟩,⟨(R u121 Z2535 121),Z6672,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3787,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u78 Z795 78),Z5241,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R Z1791 u43 43),Z5970,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2632,Z6737,Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4048 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1036,Z5448,Z1036,Z1036⟩,⟨(R u71 Z2019 71),Z6128,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2956 121),Z7045,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z436,(R Z4586 u127 127),Z436,Z436⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R Z5628 u117 117),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2225 107),Z6328,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3327,(R (R Z7520 u52 52) u116 116),Z3327,Z3327⟩⟩,⟨⟨Z591,(R Z4812 u127 127),Z591,Z591⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5741,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2356 62),Z6512,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3570,(R (R Z7851 u52 52) u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3858,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z847 65),Z5261,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 Z1849 104),Z6002,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2665,(R Z6796 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u78 Z293 78),Z4338,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1098 u30 30),(R Z5469 u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6182,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u57 Z3029 57),(R Z7128 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z496,Z4654,Z496,Z496⟩,⟨Z1376,Z5655,Z1376,Z1376⟩,⟨Z2258,Z6370,Z2258,Z2258⟩,⟨Z3382,(R (R Z7630 u52 52) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z679 78),(R Z4845 u117 117),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u1 Z1663 1),(R Z5770 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2432 107),(R Z6560 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z909,(R Z5288 u117 117),Z909,Z909⟩,⟨Z1899,Z6044,Z1899,Z1899⟩,⟨(R u62 Z2781 62),(R (R Z6837 u52 52) u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4456 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),(R Z5499 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),Z6232,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3118 u116 116),(R Z7248 u28 28),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z540,Z4704,Z540,Z540⟩,⟨(R (R Z1442 u84 84) u90 90),Z5685,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2279,Z6416,Z2279,Z2279⟩,⟨Z3433,(R Z7738 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z720 7),Z4877,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1724,Z5826,Z1724,Z1724⟩,⟨(R u104 Z2488 104),Z6632,(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3675⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4010,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R Z966 u84 84),(R (R Z5309 u117 117) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1957,Z6086,Z1957,Z1957⟩,⟨(R u120 (R u104 Z2912 104) 120),(R (R Z6881 u52 52) u116 116),(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4508,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1177,Z5600,Z1177,Z1177⟩,⟨Z2166,Z6284,Z2166,Z2166⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7421 u52 52) u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z574,Z4776,Z574,Z574⟩,⟨(R u29 Z1566 29),Z5709,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2306,Z6464,Z2306,Z2306⟩,⟨Z3512,(R (R (R Z7768 u28 28) u52 52) u116 116),Z3512,Z3512⟩⟩,⟨⟨Z768,(R (R Z4900 u117 117) u127 127),Z768,Z768⟩,⟨Z1755,(R Z5856 u127 127),Z1755,Z1755⟩,⟨(R u121 Z2548 121),(R (R Z6702 u52 52) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3805,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u78 Z799 78),(R Z5246 u127 127),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u107 Z1805 107),Z5978,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2637 u52 52),(R (R Z6746 u52 52) u116 116),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4232,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5453 u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u104 Z2058 104),Z6136,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u121 Z2960 121),Z7074,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u26 Z456 26),Z4623,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1341,Z5633,Z1341,Z1341⟩,⟨(R u107 Z2236 107),(R (R Z6342 u52 52) u116 116),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3337,(R (R Z7562 u52 52) u116 116),Z3337,Z3337⟩⟩,⟨⟨Z595,Z4831,Z595,Z595⟩,⟨Z1640,(R Z5746 u127 127),Z1640,Z1640⟩,⟨Z2401,(R (R Z6526 u52 52) u116 116),Z2401,Z2401⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3862,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z854 65),Z5266,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z1857 104),Z6014,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2726,Z6807,Z2726,Z2726⟩⟩,⟨⟨(R u71 Z318 71),(R Z4355 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1105,Z5483,Z1105,Z1105⟩,⟨(R u57 Z2091 57),(R Z6194 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7138,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z517 u43 43),Z4667,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1386,Z5661,Z1386,Z1386⟩,⟨Z2262,Z6380,Z2262,Z2262⟩,⟨Z3388,(R Z7649 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4851,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u1 Z1674 1),Z5777,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2451 u127 127),Z6576,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3885,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5293,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1920 u117 117),Z6054,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2825,(R (R (R Z6846 u28 28) u52 52) u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z335 7),(R Z4466 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),(R (R Z5505 u117 117) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2141,Z6242,Z2141,Z2141⟩,⟨(R Z3123 u116 116),(R (R Z7270 u52 52) u116 116),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z550,(R Z4714 u117 117),Z550,Z550⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5689 u117 117),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2283,Z6428,Z2283,Z2283⟩,⟨Z3445,(R (R (R Z7746 u28 28) u52 52) u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z733 71),(R Z4882 u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1735,(R Z5831 u127 127),Z1735,Z1735⟩,⟨(R u104 Z2498 104),(R (R Z6646 u52 52) u116 116),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3707⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4022,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u20 Z971 20),Z5433,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1990 7),Z6100,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6951,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨Z387,Z4524,Z387,Z387⟩,⟨(R Z1206 u56 56),(R Z5604 u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2185 u110 110),Z6296,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u126 Z3303 126),(R (R (R Z7451 u28 28) u52 52) u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z579,(R Z4780 u117 117),Z579,Z579⟩,⟨Z1578,Z5715,Z1578,Z1578⟩,⟨(R Z2318 u61 61),Z6480,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3522,(R (R Z7794 u52 52) u116 116),Z3522,Z3522⟩⟩,⟨⟨Z778,Z5211,Z778,Z778⟩,⟨Z1759,(R Z5864 u117 117),Z1759,Z1759⟩,⟨Z2567,(R (R Z6712 u52 52) u116 116),Z2567,Z2567⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z811,Z5251,Z811,Z811⟩,⟨Z1820,Z5986,Z1820,Z1820⟩,⟨Z2656,Z6760,Z2656,Z2656⟩⟩,⟨⟨(R Z268 u14 14),Z4247,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1077,Z5458,Z1077,Z1077⟩,⟨(R u120 (R u104 Z2064 104) 120),(R (R Z6162 u52 52) u116 116),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u121 Z2964 121),Z7084,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z470,Z4632,Z470,Z470⟩,⟨(R (R Z1363 u25 25) u28 28),Z5641,(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨(R u107 Z2240 107),Z6354,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3352,(R Z7593 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z599,Z4836,Z599,Z599⟩,⟨Z1651,Z5761,Z1651,Z1651⟩,⟨Z2411,(R Z6536 u28 28),Z2411,Z2411⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u26 (R u20 Z866 20) 26),Z5271,(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨Z1871,(R (R Z6024 u52 52) u116 116),Z1871,Z1871⟩,⟨Z2738,Z6812,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z322 71),(R Z4367 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5488,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2105 u43 43),Z6204,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z7168 u52 52) u116 116),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z522,Z4675,Z522,Z522⟩,⟨Z1391,Z5666,Z1391,Z1391⟩,⟨(R u107 Z2271 107),(R (R Z6396 u52 52) u116 116),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3415,(R Z7694 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),Z4860,(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨(R u65 Z1695 65),(R Z5784 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2461,Z6592,Z2461,Z2461⟩,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3935,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z919 20),Z5298,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1924,(R Z6062 u28 28),Z1924,Z1924⟩,⟨Z2842,Z6860,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z340 7),Z4486,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1163 71),Z5590,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2149,Z6252,Z2149,Z2149⟩,⟨(R u126 Z3195 126),(R (R Z7292 u52 52) u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z557,(R (R Z4719 u117 117) u127 127),Z557,Z557⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),Z5696,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨Z2287,(R (R Z6442 u52 52) u116 116),Z2287,Z2287⟩,⟨Z3470,(R Z7755 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z742 71),Z4887,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1743,(R Z5839 u117 117),Z1743,Z1743⟩,⟨(R u57 Z2512 57),Z6660,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3713⟩⟩,⟨⟨⟨Z185,Z4031,Z185,Z185⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z5438,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u7 Z1996 7),Z6110,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R Z6990 u52 52) u116 116),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z398 1),Z4547,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1222,Z5611,Z1222,Z1222⟩,⟨(R u107 Z2216 107),Z6306,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3318,(R (R Z7477 u52 52) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z583,Z4801,Z583,Z583⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5728 u117 117),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2334,Z6492,Z2334,Z2334⟩,⟨Z3546,(R (R Z7821 u52 52) u116 116),Z3546,Z3546⟩⟩,⟨⟨(R Z782 u14 14),Z5217,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1763,Z5954,Z1763,Z1763⟩,⟨(R Z2585 u58 58),Z6724,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3780,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u78 Z788 78),Z5237,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R Z1787 u43 43),Z5964,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2611 u118 118),Z6733,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R Z192 u84 84),Z4042,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1027,Z5444,Z1027,Z1027⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6120,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z2953 121),(R (R Z7036 u52 52) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4571,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),Z5625,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2222 107),Z6316,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3323,(R (R Z7499 u52 52) u116 116),Z3323,Z3323⟩⟩,⟨⟨Z588,Z4807,Z588,Z588⟩,⟨Z1614,Z5736,Z1614,Z1614⟩,⟨(R Z2346 u110 110),Z6504,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3566,(R (R Z7838 u52 52) u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3835,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z840 65),(R Z5257 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 Z1845 104),Z5996,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2662 u116 116),Z6787,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u78 Z290 78),Z4322,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1086,Z5466,Z1086,Z1086⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6176,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u57 Z3019 57),(R (R Z7105 u52 52) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u78 Z484 78),(R Z4645 u127 127),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1372,(R (R Z5649 u117 117) u127 127),Z1372,Z1372⟩,⟨Z2255,(R Z6364 u28 28),Z2255,Z2255⟩,⟨Z3375,(R (R Z7616 u52 52) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z629 78),Z4842,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1656 u94 94),(R Z5767 u127 127),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u107 Z2428 107),(R Z6554 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3877,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u26 Z882 26),Z5285,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1894,Z6036,Z1894,Z1894⟩,⟨(R Z2745 u61 61),(R Z6829 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z328 71),Z4437,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),(R Z5495 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6224,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7192 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u107 Z532 107),(R Z4696 u117 117),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1430,Z5681,Z1430,Z1430⟩,⟨(R u107 Z2276 107),Z6408,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3427,(R (R Z7728 u52 52) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z714 7),Z4866,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1706,Z5821,Z1706,Z1706⟩,⟨(R (R Z2480 u40 40) u64 64),Z6614,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3998,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z958,Z5305,Z958,Z958⟩,⟨(R Z1950 u40 40),Z6072,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u120 Z2857 120),(R (R Z6867 u52 52) u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4495,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1172 71),Z5596,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2161 u58 58),Z6268,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3231,Z7407,Z3231,Z3231⟩⟩,⟨⟨(R Z570 u28 28),Z4771,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1560,(R Z5703 u117 117),Z1560,Z1560⟩,⟨Z2299,(R Z6454 u28 28),Z2299,Z2299⟩,⟨Z3503,(R Z7765 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z751 71),Z4896,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1752,(R Z5848 u117 117),Z1752,Z1752⟩,⟨(R u121 Z2541 121),(R (R Z6694 u52 52) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3792,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u78 Z796 78),Z5242,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1794,Z5972,Z1794,Z1794⟩,⟨Z2633,(R Z6738 u28 28),Z2633,Z2633⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4205,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u29 Z1038 29),Z5449,(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R u71 Z2021 71),(R Z6130 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2957 121),Z7049,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z440,(R Z4587 u127 127),Z440,Z440⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z5630,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2226 107),Z6334,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3328,(R Z7522 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z592,Z4826,Z592,Z592⟩,⟨Z1637,(R Z5742 u127 127),Z1637,Z1637⟩,⟨(R u62 Z2360 62),Z6518,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3572,(R (R Z7852 u52 52) u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3859,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z849 65),Z5262,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 Z1851 104),Z6004,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2722,Z6800,Z2722,Z2722⟩⟩,⟨⟨Z296,Z4342,Z296,Z296⟩,⟨(R Z1101 u30 30),Z5471,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u104 Z2078 104),Z6184,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u57 Z3031 57),(R Z7130 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z514,Z4655,Z514,Z514⟩,⟨Z1379,Z5657,Z1379,Z1379⟩,⟨Z2259,Z6372,Z2259,Z2259⟩,⟨Z3384,(R (R Z7632 u52 52) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z680 78),Z4847,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u1 Z1666 1),Z5772,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u107 Z2434 107),(R (R (R Z6562 u28 28) u52 52) u116 116),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5290,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1902,Z6046,Z1902,Z1902⟩,⟨(R u62 Z2789 62),(R Z6839 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4462,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),Z5501,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),Z6234,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3119 u116 116),(R Z7253 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z546,(R Z4706 u127 127),Z546,Z546⟩,⟨(R Z1443 u90 90),(R Z5686 u127 127),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2280,Z6418,Z2280,Z2280⟩,⟨Z3434,(R (R (R Z7739 u28 28) u52 52) u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u7 Z722 7),Z4878,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1726,(R Z5827 u127 127),Z1726,Z1726⟩,⟨(R u104 Z2489 104),Z6638,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3677⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4017,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R Z967 u84 84),(R Z5312 u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z1963 104),Z6092,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u120 Z2913 120),(R (R Z6883 u52 52) u116 116),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4510 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1182,Z5601,Z1182,Z1182⟩,⟨Z2171,(R (R Z6288 u52 52) u116 116),Z2171,Z2171⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7442 u52 52) u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z575,Z4777,Z575,Z575⟩,⟨(R u29 Z1568 29),Z5710,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2310,Z6468,Z2310,Z2310⟩,⟨Z3515,(R (R Z7774 u52 52) u116 116),Z3515,Z3515⟩⟩,⟨⟨Z775,(R Z4903 u127 127),Z775,Z775⟩,⟨Z1756,(R Z5858 u117 117),Z1756,Z1756⟩,⟨(R Z2556 u117 117),(R (R Z6704 u52 52) u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3806,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u78 Z800 78),Z5247,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u107 Z1808 107),Z5980,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2651,Z6749,Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4236,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5454,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z6148,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u121 Z2961 121),Z7078,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u26 Z460 26),Z4624,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1358,(R Z5634 u117 117),Z1358,Z1358⟩,⟨(R u107 Z2237 107),(R (R Z6344 u52 52) u116 116),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3339,(R (R Z7566 u52 52) u116 116),Z3339,Z3339⟩⟩,⟨⟨Z596,Z4832,Z596,Z596⟩,⟨Z1642,(R Z5748 u117 117),Z1642,Z1642⟩,⟨Z2403,(R (R Z6528 u52 52) u116 116),Z2403,Z2403⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3863,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z856 65),(R Z5267 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1859,Z6016,Z1859,Z1859⟩,⟨Z2729,(R Z6808 u28 28),Z2729,Z2729⟩⟩,⟨⟨(R u71 Z319 71),(R Z4356 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1108,(R Z5484 u117 117),Z1108,Z1108⟩,⟨(R u57 Z2093 57),(R Z6196 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3048 121),(R (R Z7150 u52 52) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4670 u127 127),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1388,(R Z5662 u127 127),Z1388,Z1388⟩,⟨(R Z2264 u43 43),Z6386,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3390,(R (R (R Z7650 u28 28) u52 52) u116 116),Z3390,Z3390⟩⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),Z4853,(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨(R u65 Z1689 65),(R Z5778 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2454,Z6580,Z2454,Z2454⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3886,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z915 u90 90),(R Z5294 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1921 u117 117),Z6056,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2836,(R (R Z6854 u52 52) u116 116),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z336 7),Z4470,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),(R Z5508 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2143,Z6244,Z2143,Z2143⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7276 u52 52) u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z551,(R Z4715 u117 117),Z551,Z551⟩,⟨(R u29 Z1461 29),Z5691,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2284,Z6434,Z2284,Z2284⟩,⟨Z3446,(R Z7750 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z736 71),Z4883,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1739,(R Z5833 u117 117),Z1739,Z1739⟩,⟨(R Z2503 u110 110),(R (R Z6648 u52 52) u116 116),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3708⟩⟩,⟨⟨⟨Z163,Z4023,Z163,Z163⟩,⟨(R u20 Z973 20),Z5435,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1992 7),Z6104,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2939 57),Z6965,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4526,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1210,Z5606,Z1210,Z1210⟩,⟨Z2186,Z6298,Z2186,Z2186⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7460,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z580,Z4782,Z580,Z580⟩,⟨Z1584,(R Z5716 u127 127),Z1584,Z1584⟩,⟨(R Z2319 u61 61),Z6484,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3525,(R (R Z7813 u52 52) u116 116),Z3525,Z3525⟩⟩,⟨⟨(R Z779 u14 14),Z5212,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1760,(R (R Z5865 u117 117) u127 127),Z1760,Z1760⟩,⟨(R (R Z2581 u52 52) u58 58),Z6718,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3824,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z814 1),Z5252,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1822,Z5988,Z1822,Z1822⟩,⟨Z2657,(R (R Z6762 u52 52) u116 116),Z2657,Z2657⟩⟩,⟨⟨(R Z269 u14 14),Z4248,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1079,(R Z5460 u117 117),Z1079,Z1079⟩,⟨(R u120 (R u104 Z2068 104) 120),(R (R Z6164 u52 52) u116 116),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7093 u52 52) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4636 u117 117),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R (R Z1364 u25 25) u28 28),(R Z5642 u127 127),(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨(R u107 Z2241 107),Z6356,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3353,(R Z7594 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u29 Z615 29),(R Z4837 u127 127),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨Z1652,Z5762,Z1652,Z1652⟩,⟨Z2415,(R Z6538 u28 28),Z2415,Z2415⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3873,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u26 Z873 26),Z5272,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1874,Z6026,Z1874,Z1874⟩,⟨(R Z2740 u61 61),(R (R Z6816 u52 52) u116 116),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z324 71),Z4422,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5489,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6208,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3071,(R (R Z7170 u52 52) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u107 Z523 107),Z4687,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1392,Z5667,Z1392,Z1392⟩,⟨(R u107 Z2272 107),Z6398,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3417,(R (R (R Z7695 u28 28) u52 52) u116 116),Z3417,Z3417⟩⟩,⟨⟨Z705,Z4861,Z705,Z705⟩,⟨(R u65 Z1698 65),(R (R Z5785 u117 117) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2467,(R (R Z6594 u52 52) u116 116),Z2467,Z2467⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3955,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z922 20),(R Z5299 u117 117),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1930,(R Z6064 u28 28),Z1930,Z1930⟩,⟨Z2843,(R (R Z6861 u52 52) u116 116),Z2843,Z2843⟩⟩,⟨⟨(R u7 Z342 7),Z4489,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1165 71),Z5591,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2151,(R Z6254 u28 28),Z2151,Z2151⟩,⟨(R u126 Z3200 126),(R Z7358 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z559,(R Z4730 u127 127),Z559,Z559⟩,⟨Z1553,(R Z5697 u127 127),Z1553,Z1553⟩,⟨Z2288,(R (R Z6444 u52 52) u116 116),Z2288,Z2288⟩,⟨Z3471,(R Z7756 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z745 71),(R Z4888 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1744,Z5841,Z1744,Z1744⟩,⟨(R u57 Z2518 57),Z6664,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3715⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4034 u117 117),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R Z5439 u117 117),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R u7 Z1997 7),Z6112,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2949 121),(R (R (R Z6999 u28 28) u52 52) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4548,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u120 Z1223 120),Z5612,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u107 Z2217 107),Z6308,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3319,(R (R Z7484 u52 52) u116 116),Z3319,Z3319⟩⟩,⟨⟨Z584,Z4802,Z584,Z584⟩,⟨(R (R Z1603 u93 93) u127 127),Z5730,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2336,(R Z6496 u28 28),Z2336,Z2336⟩,⟨Z3548,Z7827,Z3548,Z3548⟩⟩,⟨⟨Z783,(R Z5218 u117 117),Z783,Z783⟩,⟨Z1764,Z5956,Z1764,Z1764⟩,⟨(R (R Z2586 u52 52) u58 58),Z6725,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3782,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z790,Z5239,Z790,Z790⟩,⟨Z1788,Z5966,Z1788,Z1788⟩,⟨(R (R Z2612 u116 116) u118 118),Z6734,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨Z194,Z4044,Z194,Z194⟩,⟨(R u29 Z1032 29),Z5446,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u71 Z2016 71),Z6122,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2954 121),Z7038,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4582,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),Z5626,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2223 107),Z6320,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3324,(R Z7512 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z589,(R Z4809 u117 117),Z589,Z589⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5737 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2351 62),Z6506,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3568,(R (R Z7842 u52 52) u116 116),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3837,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z843 65),Z5258,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1846,Z5998,Z1846,Z1846⟩,⟨(R Z2663 u116 116),Z6789,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u78 Z291 78),Z4326,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1088,Z5467,Z1088,Z1088⟩,⟨(R u104 Z2074 104),Z6178,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u57 Z3020 57),(R (R Z7116 u52 52) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4646 u127 127),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1373,(R Z5652 u127 127),Z1373,Z1373⟩,⟨Z2256,Z6366,Z2256,Z2256⟩,⟨Z3376,(R (R Z7621 u52 52) u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z632 78),Z4843,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1658 u94 94),Z5768,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2429,(R Z6556 u28 28),Z2429,Z2429⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3878,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u26 Z884 26),Z5286,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1895,Z6040,Z1895,Z1895⟩,⟨(R u62 Z2777 62),Z6831,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4446,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),Z5497,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z6226 u52 52) u116 116),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3107,Z7198,Z3107,Z3107⟩⟩,⟨⟨(R u107 Z535 107),Z4702,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1439,Z5682,Z1439,Z1439⟩,⟨(R u107 Z2277 107),(R Z6410 u28 28),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3428,(R (R Z7730 u52 52) u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z716 7),(R Z4867 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,(R Z5822 u127 127),Z1712,Z1712⟩,⟨(R u104 Z2485 104),Z6620,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4002,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z961,(R Z5306 u127 127),Z961,Z961⟩,⟨(R u104 Z1951 104),Z6076,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u120 Z2858 120),(R (R Z6872 u52 52) u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4498 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1174 71),(R Z5597 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2162 u58 58),Z6272,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7409 u52 52) u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z572 u28 28),Z4772,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1563,(R (R Z5704 u117 117) u127 127),Z1563,Z1563⟩,⟨Z2302,(R Z6456 u28 28),Z2302,Z2302⟩,⟨Z3505,(R (R (R Z7766 u28 28) u52 52) u116 116),Z3505,Z3505⟩⟩,⟨⟨Z754,(R Z4897 u127 127),Z754,Z754⟩,⟨Z1753,(R Z5852 u127 127),Z1753,Z1753⟩,⟨(R u121 Z2542 121),Z6698,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3801,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u78 Z797 78),(R Z5243 u117 117),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u107 Z1796 107),Z5974,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2634 u52 52),Z6741,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4206,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1046,(R Z5450 u117 117),Z1046,Z1046⟩,⟨(R u71 Z2022 71),(R Z6132 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2958 121),(R (R Z7051 u52 52) u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u26 Z450 26),Z4621,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R Z5631 u127 127),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R u107 Z2230 107),Z6336,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3331,(R (R (R Z7529 u28 28) u52 52) u116 116),Z3331,Z3331⟩⟩,⟨⟨Z593,Z4828,Z593,Z593⟩,⟨Z1638,(R Z5743 u117 117),Z1638,Z1638⟩,⟨(R u62 Z2362 62),Z6520,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3574⟩⟩,⟨⟨⟨Z35,Z3860,Z35,Z35⟩,⟨(R u65 Z851 65),Z5263,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1853,Z6006,Z1853,Z1853⟩,⟨Z2723,Z6802,Z2723,Z2723⟩⟩,⟨⟨(R u7 Z306 7),(R Z4353 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1102 u30 30),(R Z5472 u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2083,Z6188,Z2083,Z2083⟩,⟨(R u57 Z3033 57),(R Z7133 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4658 u117 117),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1381,Z5658,Z1381,Z1381⟩,⟨Z2260,Z6376,Z2260,Z2260⟩,⟨Z3385,Z7634,Z3385,Z3385⟩⟩,⟨⟨(R u78 Z683 78),(R Z4848 u127 127),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u1 Z1668 1),(R Z5773 u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u107 Z2438 107),(R (R (R Z6564 u28 28) u52 52) u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5291 u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1908,Z6048,Z1908,Z1908⟩,⟨(R u62 Z2790 62),(R Z6841 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z333 71),Z4463,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1145 7),(R Z5502 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2136,Z6236,Z2136,Z2136⟩,⟨Z3120,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3120,Z3120⟩⟩,⟨⟨Z547,(R Z4707 u127 127),Z547,Z547⟩,⟨(R (R Z1444 u84 84) u90 90),Z5687,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2281,Z6420,Z2281,Z2281⟩,⟨Z3437,(R Z7744 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z723 7),(R Z4879 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1729,(R Z5828 u117 117),Z1729,Z1729⟩,⟨Z2490,Z6640,Z2490,Z2490⟩,Z3703⟩⟩,⟨⟨⟨Z159,Z4018,Z159,Z159⟩,⟨(R Z968 u84 84),Z5431,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z6094 u52 52) u116 116),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u120 (R u104 Z2914 104) 120),(R (R Z6899 u52 52) u116 116),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4511 u127 127),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u20 Z1193 20),Z5602,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2177,Z6292,Z2177,Z2177⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7444 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z577,Z4778,Z577,Z577⟩,⟨(R u29 Z1569 29),Z5711,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2313,Z6472,Z2313,Z2313⟩,⟨Z3519,(R (R Z7780 u52 52) u116 116),Z3519,Z3519⟩⟩,⟨⟨Z776,Z5209,Z776,Z776⟩,⟨Z1757,(R (R Z5859 u117 117) u127 127),Z1757,Z1757⟩,⟨Z2560,Z6708,Z2560,Z2560⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3809,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z803,Z5248,Z803,Z803⟩,⟨Z1814,Z5982,Z1814,Z1814⟩,⟨Z2652,(R Z6754 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4239 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5456,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u104 Z2061 104),Z6154,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u121 Z2962 121),(R (R Z7080 u52 52) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z462 u14 14),Z4630,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1359,Z5636,Z1359,Z1359⟩,⟨(R u107 Z2238 107),Z6348,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3341,(R Z7578 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z597,Z4833,Z597,Z597⟩,⟨Z1649,(R (R Z5749 u117 117) u127 127),Z1649,Z1649⟩,⟨Z2404,Z6532,Z2404,Z2404⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3864,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z859,Z5269,Z859,Z859⟩,⟨(R u104 Z1862 104),Z6020,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2731,Z6810,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z320 71),Z4362,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1114,Z5486,Z1114,Z1114⟩,⟨(R u57 Z2100 57),Z6200,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z7156 u52 52) u116 116),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4671 u127 127),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1389,Z5664,Z1389,Z1389⟩,⟨(R u107 Z2269 107),Z6392,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3412,(R (R Z7683 u52 52) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),(R Z4855 u117 117),(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R u65 Z1692 65),Z5781,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2455,Z6586,Z2455,Z2455⟩,Z3645⟩⟩,⟨⟨⟨Z88,Z3895,Z88,Z88⟩,⟨(R (R Z916 u84 84) u90 90),Z5296,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1922 u117 117),Z6058,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2837,Z6856,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z337 7),Z4474,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),Z5587,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2145,Z6248,Z2145,Z2145⟩,⟨(R u62 Z3191 62),(R (R Z7288 u52 52) u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z553,(R Z4716 u117 117),Z553,Z553⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R Z5692 u127 127),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨Z2285,Z6436,Z2285,Z2285⟩,⟨Z3449,(R Z7751 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z739 71),Z4884,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1740,(R (R Z5834 u117 117) u127 127),Z1740,Z1740⟩,⟨Z2507,Z6652,Z2507,Z2507⟩,Z3710⟩⟩,⟨⟨⟨Z180,Z4026,Z180,Z180⟩,⟨(R u20 Z976 20),Z5436,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u7 Z1993 7),Z6106,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2940 57),(R (R Z6969 u52 52) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4528,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u120 Z1212 120),Z5609,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2187 u110 110),Z6300,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R (R Z7466 u52 52) u116 116),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z581,(R Z4783 u127 127),Z581,Z581⟩,⟨Z1585,Z5725,Z1585,Z1585⟩,⟨(R Z2320 u61 61),(R (R Z6486 u52 52) u116 116),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3527,(R (R Z7815 u52 52) u116 116),Z3527,Z3527⟩⟩,⟨⟨(R Z780 u14 14),Z5214,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1761,(R Z5868 u127 127),Z1761,Z1761⟩,⟨(R (R Z2582 u52 52) u58 58),Z6720,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3825,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z817 1),Z5253,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1827,(R Z5990 u28 28),Z1827,Z1827⟩,⟨Z2658,Z6772,Z2658,Z2658⟩⟩,⟨⟨Z270,(R Z4252 u127 127),Z270,Z270⟩,⟨Z1080,Z5462,Z1080,Z1080⟩,⟨(R u120 (R u104 Z2070 104) 120),Z6168,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7096,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u78 Z477 78),Z4641,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R (R Z1365 u25 25) u28 28),Z5645,(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨Z2242,Z6358,Z2242,Z2242⟩,⟨Z3355,(R (R (R Z7595 u28 28) u52 52) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u29 Z618 29),Z4838,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R Z1653 u94 94),Z5763,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2423 u43 43),(R Z6544 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3874,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 (R u20 Z875 20) 26),(R Z5273 u117 117),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1879,Z6028,Z1879,Z1879⟩,⟨(R Z2741 u61 61),Z6818,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z325 71),Z4426,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5490 u117 117),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 Z2115 121),Z6212,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z7172 u52 52) u116 116),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z525,Z4688,Z525,Z525⟩,⟨Z1393,(R Z5668 u117 117),Z1393,Z1393⟩,⟨(R u107 Z2273 107),Z6400,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3422,(R (R Z7703 u52 52) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z707 7),Z4862,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),(R Z5788 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2475 u40 40) u64 64),(R (R Z6596 u52 52) u116 116),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3656⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3982,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z926 20),Z5301,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1931,Z6066,Z1931,Z1931⟩,⟨(R Z2848 u56 56),Z6863,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z361 71),Z4490,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),Z5592,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2157 u58 58),(R Z6256 u28 28),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u118 118) 126),(R (R (R Z7360 u28 28) u52 52) u116 116),(R u126 (R (R (R Z3210 u94 94) u110 110) u118 118) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u118 118) 126)⟩⟩,⟨⟨Z561,(R Z4731 u127 127),Z561,Z561⟩,⟨(R u29 Z1554 29),(R Z5698 u117 117),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2294,Z6448,Z2294,Z2294⟩,⟨Z3472,(R (R (R Z7757 u28 28) u52 52) u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z746 71),(R Z4890 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1746,(R Z5842 u127 127),Z1746,Z1746⟩,⟨(R u57 Z2521 57),(R (R Z6666 u52 52) u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3729⟩⟩,⟨⟨⟨Z189,(R Z4035 u117 117),Z189,Z189⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),Z5441,(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6114,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2950 121),(R (R Z7014 u52 52) u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4559,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u120 Z1224 120),(R Z5613 u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u107 Z2219 107),(R Z6310 u28 28),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3320,(R (R Z7486 u52 52) u116 116),Z3320,Z3320⟩⟩,⟨⟨Z585,Z4803,Z585,Z585⟩,⟨(R Z1604 u127 127),(R Z5731 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2342 u110 110),Z6498,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3550,(R (R Z7828 u52 52) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R Z784 u14 14),(R Z5221 u127 127),(R Z784 u14 14),(R Z784 u14 14)⟩,⟨Z1765,Z5958,Z1765,Z1765⟩,⟨Z2596,Z6728,Z2596,Z2596⟩,Z3775⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40244 ok40244)
