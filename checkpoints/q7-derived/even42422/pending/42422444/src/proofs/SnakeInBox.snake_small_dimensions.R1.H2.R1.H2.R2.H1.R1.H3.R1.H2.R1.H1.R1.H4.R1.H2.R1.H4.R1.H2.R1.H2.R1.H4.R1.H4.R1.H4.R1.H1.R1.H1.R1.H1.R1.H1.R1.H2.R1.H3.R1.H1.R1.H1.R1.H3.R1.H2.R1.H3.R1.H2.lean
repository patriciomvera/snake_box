import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s25861 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 85766739132444) (lf 286739) (lf 286739)) (node (lf 10847144907794593103878) (lf 112156629106760) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912791199888) (lf 6493974572352735019030) (lf 114912791199888) (lf 114912791199888)) (lf 3326223)) (node (node (lf 112710479126669) (lf 1035913683316555804) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719401) (lf 9150612001129799385178) (lf 3288719401) (lf 3288719401)) (node (lf 6241755165) (lf 828752502127362080) (lf 6241755165) (lf 6241755165)) (lf 3375437)) (node (node (lf 5838659603) (lf 864785690750517292) (lf 5838659603) (lf 5838659603)) (node (lf 106115691323553) (lf 972865486348091400) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608643239) (lf 7969786164642314584102) (lf 128108608643239) (lf 128108608643239)) (lf 3473789)) (node (node (lf 14966595743) (lf 112155958018100) (lf 14966595743) (lf 14966595743)) (node (lf 99739700883462732043010058) (lf 7453178237092054122508) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023543) (lf 1071978769453793374) (lf 2023543) (lf 2023543)) (lf 105562176553024))) (node (node (node (lf 1597603) (lf 864776894657495068) (lf 1597603) (lf 1597603)) (node (lf 11745452195) (lf 125351037239368) (lf 11745452195) (lf 11745452195)) (node (lf 14497235140) (lf 1044925283570057238) (lf 14497235140) (lf 14497235140)) (lf 3522845)) (node (node (lf 1302667) (lf 112155286732840) (lf 1302667) (lf 1302667)) (node (lf 3557187603) (lf 101166881873968) (lf 3557187603) (lf 3557187603)) (node (lf 122610177917086) (lf 127555698163744) (lf 122610177917086) (lf 122610177917086)) (lf 3490139)) (node (node (lf 1261056276323008520) (lf 918828887084433452) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 13624713411) (lf 127554489204744) (lf 13624713411) (lf 13624713411)) (node (lf 15638249700) (lf 828759099868315690) (lf 15638249700) (lf 15638249700)) (lf 864776894657298443)) (node (node (lf 6509830161) (lf 1117012562409111604) (lf 6509830161) (lf 6509830161)) (node (lf 51132458688525) (lf 891813890684928012) (lf 51132458688525) (lf 51132458688525)) (node (lf 136905775456473) (lf 8781587036667273412678) (lf 136905775456473) (lf 136905775456473)) (lf 9328918600))) (node (node (node (lf 11074183301) (lf 9150449837458353291292) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577765) (lf 8412697194487219961932) (lf 130304007577765) (lf 130304007577765)) (node (lf 5973401673) (lf 1071957876451164182) (lf 5973401673) (lf 5973401673)) (lf 3440941)) (node (node (lf 3288473609) (lf 112155286896680) (lf 3288473609) (lf 3288473609)) (node (lf 16644571321) (lf 675621309442588680) (lf 16644571321) (lf 16644571321)) (node (lf 7181475939) (lf 1071984265401319456) (lf 7181475939) (lf 7181475939)) (lf 3359079)) (node (node (lf 51129505521685) (lf 1035922479141011500) (lf 51129505521685) (lf 51129505521685)) (node (lf 15369609413) (lf 15570763784) (lf 15369609413) (lf 15369609413)) (node (lf 7449927727) (lf 7674737344151785357360) (lf 7449927727) (lf 7449927727)) (lf 9060401192)) (node (node (lf 3422904355) (lf 105560230395968) (lf 3422904355) (lf 3422904355)) (node (lf 1062963875027697860) (lf 1044917586854330388) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7449862207) (lf 1044957173836922968) (lf 7449862207) (lf 7449862207)) (lf 9060483158))) (node (node (node (lf 1138699) (lf 981870486714236956) (lf 1138699) (lf 1138699)) (node (lf 4228243499) (lf 1117012562409111638) (lf 4228243499) (lf 4228243499)) (node (lf 12765570287955624935450) (lf 1044957169407737878) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3440961)) (node (node (lf 10403094675) (lf 126450683002920) (lf 10403094675) (lf 10403094675)) (node (lf 4362592303) (lf 882787994900283400) (lf 4362592303) (lf 4362592303)) (node (lf 130307766132933) (lf 7305793448880598712356) (lf 130307766132933) (lf 130307766132933)) (lf 3359091)) (node (node (lf 846764701413228684) (lf 1116987273641803820) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 126457663250566) (lf 972891874627551240) (lf 126457663250566) (lf 126457663250566)) (node (lf 958563) (lf 999906881764573252) (lf 958563) (lf 958563)) (lf 105557411659787)) (node (node (lf 88255274378863047984037892) (lf 8412697187890150195264) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16040730831) (lf 127555698065428) (lf 16040730831) (lf 16040730831)) (lf 3514795) (lf 1117012562409111559)))) (node (node (node (node (lf 1138821) (lf 85768349745180) (lf 1138821) (lf 1138821)) (node (lf 26940786663461) (lf 1117004865827602504) (lf 26940786663461) (lf 26940786663461)) (node (lf 1728595) (lf 7969714098252183502870) (lf 1728595) (lf 1728595)) (lf 3277079)) (node (node (lf 112711552835717) (lf 864785690750451752) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362477613) (lf 1035953265466703968) (lf 4362477613) (lf 4362477613)) (node (lf 53332690001999) (lf 828753601639006240) (lf 53332690001999) (lf 53332690001999)) (lf 3178833)) (node (node (lf 86871553228934) (lf 981879282806980652) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115557105825) (lf 765702099425329160) (lf 106115557105825) (lf 106115557105825)) (node (lf 135805324288199) (lf 891813892429758502) (lf 135805324288199) (lf 135805324288199)) (lf 3383707)) (node (node (lf 12819095703) (lf 112157300195380) (lf 12819095703) (lf 12819095703)) (node (lf 120410282221763) (lf 7969732107153134878732) (lf 120410282221763) (lf 120410282221763)) (node (lf 974951) (lf 1044943978355015748) (lf 974951) (lf 974951)) (lf 105558888153099))) (node (node (node (lf 1409359877) (lf 981870486713958428) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131661) (lf 125351439925320) (lf 26941055131661) (lf 26941055131661)) (node (lf 14497120404) (lf 7674593214670058078230) (lf 14497120404) (lf 14497120404)) (lf 3211559)) (node (node (lf 1433735) (lf 125351036878888) (lf 1433735) (lf 1433735)) (node (lf 11363716796102272647188) (lf 1071978764957499486) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332690018385) (lf 7674737335355692335136) (lf 53332690018385) (lf 53332690018385)) (lf 3375457)) (node (node (lf 10671595675) (lf 1026915279751938092) (lf 10671595675) (lf 10671595675)) (node (lf 14161600707) (lf 882802288551657480) (lf 14161600707) (lf 14161600707)) (node (lf 1630363545429098570) (lf 8191291210914331230250) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 981870486713761803)) (node (node (lf 864779649745649808) (lf 136347495694388) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12249052440094493458500) (lf 7674728317161321299980) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 141303956185273) (lf 1044957172628963398) (lf 141303956185273) (lf 141303956185273)) (lf 7114129419))) (node (node (node (lf 73735) (lf 85768350007324) (lf 73735) (lf 73735)) (node (lf 6936768500368374268044) (lf 1026932871938179148) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8120967257) (lf 7674728322658879438870) (lf 8120967257) (lf 8120967257)) (lf 3211569)) (node (node (lf 5436219409) (lf 125351037042728) (lf 5436219409) (lf 5436219409)) (node (lf 12752224426) (lf 891794094777597960) (lf 12752224426) (lf 12752224426)) (node (lf 15504023779) (lf 1044926384021225508) (lf 15504023779) (lf 15504023779)) (lf 3391851)) (node (node (lf 10478164982626875818004) (lf 8412697176895033917484) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1026932878448541828) (lf 891820483057057800) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040902862) (lf 7969930285327948841008) (lf 16040902862) (lf 16040902862)) (lf 7113867275)) (node (node (lf 11476983971) (lf 918839883542921280) (lf 11476983971) (lf 11476983971)) (node (lf 1062963875027648652) (lf 8191075026037589147668) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 210014103650366) (lf 126453166162006))) (node (node (node (lf 614411) (lf 85769021210652) (lf 614411) (lf 614411)) (node (lf 11879702699) (lf 136347495694422) (lf 11879702699) (lf 11879702699)) (node (lf 122610245066907) (lf 828759098794573850) (lf 122610245066907) (lf 122610245066907)) (lf 3547567)) (node (node (lf 14161240211) (lf 1035947767908483112) (lf 14161240211) (lf 14161240211)) (node (lf 12953575599) (lf 972859988789870600) (lf 12953575599) (lf 12953575599)) (node (lf 1062977070778040516) (lf 7969885242734605287460) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3408249)) (node (node (lf 2214846491) (lf 105559559241780) (lf 2214846491) (lf 2214846491)) (node (lf 40136939708425) (lf 127557845057544) (lf 40136939708425) (lf 40136939708425)) (node (lf 974899) (lf 972886383511928902) (lf 974899) (lf 974899)) (lf 112155286732811)) (node (node (lf 125355869642914) (lf 1026926274868412480) (lf 125355869642914) (lf 125355869642914)) (node (lf 14966972615) (lf 7969885233938512265236) (lf 14966972615) (lf 14966972615)) (lf 3227913) (lf 126450683084811)))) (node (node (node (node (lf 1204359) (lf 774704901304713244) (lf 1204359) (lf 1204359)) (node (lf 1333091880732508196) (lf 126450683002952) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1728707) (lf 6125057705276382412822) (lf 1728707) (lf 1728707)) (lf 3195163)) (node (node (lf 7527046280383705464964) (lf 981879282806915112) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91880723694654925561987088) (lf 1117019159478976608) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6376087639) (lf 7674638256163890004000) (lf 6376087639) (lf 6376087639)) (lf 3359063)) (node (node (lf 2214780937) (lf 864785691287486508) (lf 2214780937) (lf 2214780937)) (node (lf 141300197630113) (lf 936838887815544840) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407143297191) (lf 999900283486847014) (lf 131407143297191) (lf 131407143297191)) (lf 3506559)) (node (node (lf 1318945) (lf 125351037157428) (lf 1318945) (lf 1318945)) (node (lf 981896882577490058) (lf 7453250294686092181516) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2040055) (lf 1044949475913236548) (lf 2040055) (lf 2040055)) (lf 105560230330379))) (node (node (node (lf 2483134469) (lf 1116978477548339228) (lf 2483134469) (lf 2483134469)) (node (lf 1351106279510458380) (lf 136347495776328) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 47834326425623) (lf 7674638250666331865110) (lf 47834326425623) (lf 47834326425623)) (lf 3424553)) (node (node (lf 1695919) (lf 918839882200645672) (lf 1695919) (lf 1695919)) (node (lf 12416508055) (lf 747674506507681800) (lf 12416508055) (lf 12416508055)) (node (lf 53332287299617) (lf 1044946174962384928) (lf 53332287299617) (lf 53332287299617)) (lf 3490145)) (node (node (lf 14698143899) (lf 8043699245025388494892) (lf 14698143899) (lf 14698143899)) (node (lf 1613893) (lf 127555160375304) (lf 1613893) (lf 1613893)) (node (lf 15906676941) (lf 972878686393663536) (lf 15906676941) (lf 15906676941)) (lf 94560953106443)) (node (node (lf 105563922088080) (lf 1117019159478976564) (lf 105563922088080) (lf 105563922088080)) (node (lf 114912724082885) (lf 8781559983183671934988) (lf 114912724082885) (lf 114912724082885)) (node (lf 1153058410315186360) (lf 1044953874362466378) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 981896874993221639))) (node (node (node (lf 1237127) (lf 1116978477548503068) (lf 1237127) (lf 1237127)) (node (lf 8707709974640019669132) (lf 9150611993433217990732) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1794139) (lf 8191246163922941165590) (lf 1794139) (lf 1794139)) (lf 3424565)) (node (node (lf 11879587985) (lf 981896874993221672) (lf 11879587985) (lf 11879587985)) (node (lf 12752076954) (lf 693636807732150280) (lf 12752076954) (lf 12752076954)) (node (lf 15504007331) (lf 7305703376888051138596) (lf 15504007331) (lf 15504007331)) (lf 3285391)) (node (node (lf 88521223397517) (lf 1026915279752134700) (lf 88521223397517) (lf 88521223397517)) (node (lf 56630687899719) (lf 1071964470836232200) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407076245678) (lf 1044953872617635888) (lf 131407076245678) (lf 131407076245678)) (lf 94561490010123)) (node (node (lf 1351717) (lf 9150503900445091135552) (lf 1351717) (lf 1351717)) (node (lf 6376005711) (lf 7674593213570546450452) (lf 6376005711) (lf 6376005711)) (lf 3162371) (lf 136347495612427))) (node (node (node (lf 1663115) (lf 981870487788011548) (lf 1663115) (lf 1663115)) (node (lf 11745452199) (lf 126450951569494) (lf 11745452199) (lf 11745452199)) (node (lf 122060489244826) (lf 1044943975536443418) (lf 122060489244826) (lf 122060489244826)) (lf 3211591)) (node (node (lf 3557007381) (lf 126450683084840) (lf 3557007381) (lf 3557007381)) (node (lf 175926223028272) (lf 101165404733448) (lf 175926223028272) (lf 175926223028272)) (node (lf 1062977070777794724) (lf 8191291207615796346916) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3506553)) (node (node (lf 4228112411) (lf 112155286896692) (lf 4228112411) (lf 4228112411)) (node (lf 48933703852101) (lf 7674512144379207122956) (lf 48933703852101) (lf 48933703852101)) (node (lf 13651122103079349665842) (lf 936859785516154954) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 119852807651339)) (node (node (lf 125355869642884) (lf 8486529200181396406336) (lf 125355869642884) (lf 125355869642884)) (node (lf 5436465225) (lf 7969930269934786052116) (lf 5436465225) (lf 5436465225)) (lf 3244301) (lf 136347495694347)))) (node (node (node (node (lf 1335435) (lf 774704904257503260) (lf 1335435) (lf 1335435)) (node (lf 10994466657705893576714) (lf 1026940568519524424) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14564352197) (lf 7231862349700968775702) (lf 14564352197) (lf 14564352197)) (lf 3391773)) (node (node (lf 1187975) (lf 94565113888808) (lf 1187975) (lf 1187975)) (node (lf 97318457409680) (lf 82471224000520) (lf 97318457409680) (lf 97318457409680)) (node (lf 122610177917086) (lf 891813892027105312) (lf 122610177917086) (lf 122610177917086)) (lf 3359067)) (node (node (lf 5972959253) (lf 864785692898099244) (lf 5972959253) (lf 5972959253)) (node (lf 4765294659) (lf 101166210138120) (lf 4765294659) (lf 4765294659)) (node (lf 9076843046387410583718) (lf 7674737338654227218470) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 9060401163)) (node (node (lf 6509830173) (lf 119853210615860) (lf 6509830173) (lf 6509830173)) (node (lf 51132727140427) (lf 7969786150348663422988) (lf 51132727140427) (lf 51132727140427)) (node (lf 206716307161204) (lf 1044946177512521798) (lf 206716307161204) (lf 206716307161204)) (lf 9060401224))) (node (node (node (lf 4630814725) (lf 864776896805077020) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577771) (lf 1035940071327055948) (lf 130304007577771) (lf 130304007577771)) (node (lf 53332287348809) (lf 936849887629803542) (lf 53332287348809) (lf 53332287348809)) (lf 3260715)) (node (node (lf 2214731789) (lf 1026926274868150312) (lf 2214731789) (lf 2214731789)) (node (lf 135252682408086) (lf 855760899175186440) (lf 135252682408086) (lf 135252682408086)) (node (lf 12986944728738332016672) (lf 8191327234213792120864) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3391845)) (node (node (lf 18143888236565) (lf 9150503889449974857772) (lf 18143888236565) (lf 18143888236565)) (node (lf 11953940561512599404548) (lf 111063023042568) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1957999) (lf 7305793455477668479024) (lf 1957999) (lf 1957999)) (lf 9328721960)) (node (node (lf 2885984291) (lf 981890277923422272) (lf 2885984291) (lf 2885984291)) (node (lf 112713566560397) (lf 7010438369321756573716) (lf 112713566560397) (lf 112713566560397)) (node (lf 2105581) (lf 8781623070961850581072) (lf 2105581) (lf 2105581)) (lf 112156629106699))) (node (node (node (lf 4899020805) (lf 8412634117704157593628) (lf 4899020805) (lf 4899020805)) (node (lf 3288719399) (lf 119853210615894) (lf 3288719399) (lf 3288719399)) (node (lf 52232909905995) (lf 1044949472826228758) (lf 52232909905995) (lf 52232909905995)) (lf 3309887)) (node (node (lf 1543675923) (lf 1117004865827602472) (lf 1543675923) (lf 1543675923)) (node (lf 12953559213) (lf 765694402843820040) (lf 12953559213) (lf 12953559213)) (node (lf 13134604253569890156580) (lf 882806693040783396) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3457393)) (node (node (lf 88521223348365) (lf 8486529189186280128556) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217821735768159698950) (lf 127556636950536) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 24696963120) (lf 891820490707484740) (lf 24696963120) (lf 24696963120)) (lf 918828887084204039)) (node (node (lf 55528357437477) (lf 1035933474257289280) (lf 55528357437477) (lf 55528357437477)) (node (lf 6375989319) (lf 882806691967041556) (lf 6375989319) (lf 6375989319)) (lf 3318163) (lf 119856096346202))) (node (node (node (lf 80999653353768227677749252) (lf 85769021292572) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452263) (lf 1035947767908532314) (lf 16040452263) (lf 16040452263)) (node (lf 6241869901) (lf 8191327230915257237530) (lf 6241869901) (lf 6241869901)) (lf 3162443)) (node (node (lf 10537312403) (lf 1117018059967332392) (lf 10537312403) (lf 10537312403)) (node (lf 175926222913568) (lf 792721498568917000) (lf 175926222913568) (lf 175926222913568)) (node (lf 13208400242012121219110) (lf 1044957170347261988) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3375485)) (node (node (lf 6375858207) (lf 125351037042740) (lf 6375858207) (lf 6375858207)) (node (lf 12101460473106039095364) (lf 7305586270103599759372) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16510632146) (lf 127557308973136) (lf 16510632146) (lf 16510632146)) (lf 125351036878859)) (node (node (lf 10846892702916925472774) (lf 9150620994035402981440) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 6510223433) (lf 1044957169273520148) (lf 6510223433) (lf 6510223433)) (lf 3211535) (lf 136347495776267))))) (node (node (node (node (node (lf 548883) (lf 918820090991149084) (lf 548883) (lf 548883)) (node (lf 11745419427) (lf 1026932871938015304) (lf 11745419427) (lf 11745419427)) (node (lf 114912791199888) (lf 828750302432985110) (lf 114912791199888) (lf 114912791199888)) (lf 3178773)) (node (node (lf 112711552868493) (lf 9150620974244193681436) (lf 112711552868493) (lf 112711552868493)) (node (lf 4362477615) (lf 1035947768177016922) (lf 4362477615) (lf 4362477615)) (node (lf 1826911) (lf 7969732118148251156512) (lf 1826911) (lf 1826911)) (lf 3391821)) (node (node (lf 5838725143) (lf 94562832252972) (lf 5838725143) (lf 5838725143)) (node (lf 141300197744817) (lf 999887084514967560) (lf 141300197744817) (lf 141300197744817)) (node (lf 135805726957799) (lf 1044931881713664038) (lf 135805726957799) (lf 135805726957799)) (lf 3506557)) (node (node (lf 10671579287) (lf 981896874993221684) (lf 10671579287) (lf 10671579287)) (node (lf 99740291179273090748661770) (lf 6272613637970259607564) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 991351) (lf 130857454469230) (lf 991351) (lf 991351)) (lf 105562444988480))) (node (node (node (lf 7158066364012550996100) (lf 85766739230748) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 783720904639398026) (lf 126450683084872) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14497235092) (lf 6494001593950499291158) (lf 14497235092) (lf 14497235092)) (lf 3178789)) (node (node (lf 1433739) (lf 5771788328) (lf 1433739) (lf 1433739)) (node (lf 1387137825643986964) (lf 1071953476190060592) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332690051161) (lf 1071957877122252832) (lf 53332690051161) (lf 53332690051161)) (lf 3539291)) (node (node (lf 1269787) (lf 94563771940908) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 792726996127137800) (lf 14161584323) (lf 14161584323)) (node (lf 16644907238) (lf 7969786166841337839658) (lf 16644907238) (lf 16644907238)) (lf 918820090991050763)) (node (node (lf 6510092321) (lf 125351037239348) (lf 6510092321) (lf 6510092321)) (node (lf 51132727140421) (lf 972878683977744396) (lf 51132727140421) (lf 51132727140421)) (node (lf 136905775456441) (lf 8191327255104513048646) (lf 136905775456441) (lf 136905775456441)) (lf 125353386082376))) (node (node (node (lf 13221666949) (lf 918820090991411228) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577741) (lf 8486484170782192386124) (lf 130304007577741) (lf 130304007577741)) (node (lf 8120901719) (lf 7305766419586253045782) (lf 8120901719) (lf 8120901719)) (lf 3457325)) (node (node (lf 5435957257) (lf 5771952168) (lf 5435957257) (lf 5435957257)) (node (lf 12819341483) (lf 720657306387382280) (lf 12819341483) (lf 12819341483)) (node (lf 7181492323) (lf 828753601907441700) (lf 7181492323) (lf 7181492323)) (lf 3424615)) (node (node (lf 51129505521677) (lf 94565114232876) (lf 51129505521677) (lf 51129505521677)) (node (lf 13758931077) (lf 130854232637448) (lf 13758931077) (lf 13758931077)) (node (lf 909391) (lf 7969885249331675054128) (lf 909391) (lf 909391)) (lf 6442778631)) (node (node (lf 11208532131) (lf 1116998268757803072) (lf 11208532131) (lf 11208532131)) (node (lf 936861435992506508) (lf 828750302298767380) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 210014640652382) (lf 8781650096957661364312) (lf 210014640652382) (lf 210014640652382)) (lf 6443155467))) (node (node (node (lf 106507) (lf 85768350122012) (lf 106507) (lf 106507)) (node (lf 4228243495) (lf 125351037239382) (lf 4228243495) (lf 4228243495)) (node (lf 12765561280206010400794) (lf 7674566195271317061658) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3473729)) (node (node (lf 14161191059) (lf 7114244136) (lf 14161191059) (lf 14161191059)) (node (lf 4362592287) (lf 891795194289242120) (lf 4362592287) (lf 4362592287)) (node (lf 130307766132901) (lf 7674728330355460833316) (lf 130307766132901) (lf 130307766132901)) (lf 3391859)) (node (node (lf 846763051944411276) (lf 105557948629044) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1035941177349128326) (lf 999913472794427400) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 958547) (lf 127556503666756) (lf 958547) (lf 958547)) (lf 9060286516)) (node (node (lf 125905692565667) (lf 8486484164185122619456) (lf 125905692565667) (lf 125905692565667)) (node (lf 13893198023) (lf 7969849205141493235732) (lf 13893198023) (lf 13893198023)) (lf 3383707) (lf 1117012563415990362)))) (node (node (node (node (lf 1204357) (lf 1026906483658653724) (lf 1204357) (lf 1204357)) (node (lf 22542605918217) (lf 119852807929928) (lf 22542605918217) (lf 22542605918217)) (node (lf 6107619411) (lf 8191075027137100775446) (lf 6107619411) (lf 6107619411)) (lf 3424537)) (node (node (lf 112711552966797) (lf 94562832187432) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362477609) (lf 125351439925344) (lf 4362477609) (lf 4362477609)) (node (lf 6510338135) (lf 7674593220167616217120) (lf 6510338135) (lf 6510338135)) (lf 3211601)) (node (node (lf 2214780949) (lf 94564442865708) (lf 2214780949) (lf 2214780949)) (node (lf 106115288670369) (lf 792723697592205320) (lf 106115288670369) (lf 106115288670369)) (node (lf 135805324288167) (lf 909828290939273254) (lf 135805324288167) (lf 135805324288167)) (lf 3408255)) (node (node (lf 14966579351) (lf 1117004865827602484) (lf 14966579351) (lf 14966579351)) (node (lf 8043708269824413548682) (lf 1044925282898968588) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974935) (lf 8781541999571487998020) (lf 974935) (lf 974935)) (lf 981890277923356679))) (node (node (node (lf 2483101701) (lf 85768349843484) (lf 2483101701) (lf 2483101701)) (node (lf 24741897609229) (lf 1117018059967332424) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232775721031) (lf 6494019608349008805910) (lf 52232775721031) (lf 52232775721031)) (lf 3227943)) (node (node (lf 1695879) (lf 7113965608) (lf 1695879) (lf 1695879)) (node (lf 1387172460461588500) (lf 675616911396012040) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 53332690018337) (lf 7969885240535582031904) (lf 53332690018337) (lf 53332690018337)) (lf 3408225)) (node (node (lf 10537361555) (lf 1035922479140896812) (lf 10537361555) (lf 10537361555)) (node (lf 15235342531) (lf 891809487940616200) (lf 15235342531) (lf 15235342531)) (node (lf 1630363545429098538) (lf 882806693846089776) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 85770967449628)) (node (node (lf 88521290514576) (lf 125351439925300) (lf 88521290514576) (lf 88521290514576)) (node (lf 12249052440094493458444) (lf 8781532961585907662860) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 141303956054201) (lf 8781650087062056714310) (lf 141303956054201) (lf 141303956054201)) (lf 136348502523976))) (node (node (node (lf 188423) (lf 1026906483658915868) (lf 188423) (lf 188423)) (node (lf 8707709976289488486564) (lf 112157300359244) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8120901705) (lf 1044942875756363798) (lf 8120901705) (lf 8120901705)) (lf 3244337)) (node (node (lf 10805715085) (lf 7114129448) (lf 10805715085) (lf 10805715085)) (node (lf 12752224410) (lf 936830091722391560) (lf 12752224410) (lf 12752224410)) (node (lf 15369789635) (lf 7969759141945038684196) (lf 15369789635) (lf 15369789635)) (lf 3441003)) (node (node (lf 10478164982626875817996) (lf 8486484153190006341676) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 47833655337027) (lf 936856480001851400) (lf 47833655337027) (lf 47833655337027)) (node (lf 16040902830) (lf 8191291214212866113584) (lf 16040902830) (lf 16040902830)) (lf 136347495235591)) (node (node (lf 15235080355) (lf 8412634137495366893632) (lf 15235080355) (lf 15235080355)) (node (lf 1695823) (lf 1044923084412551188) (lf 1695823) (lf 1695823)) (lf 1720439936224313406) (lf 7114244107))) (node (node (node (lf 1155211) (lf 981870487116922908) (lf 1155211) (lf 1155211)) (node (lf 11879702695) (lf 1035953265466703958) (lf 11879702695) (lf 11879702695)) (node (lf 122610245001371) (lf 882806692369694746) (lf 122610245001371) (lf 122610245001371)) (lf 3227973)) (node (node (lf 1220629) (lf 119853881704488) (lf 1220629) (lf 1220629)) (node (lf 1564847) (lf 999881586956746760) (lf 1564847) (lf 1564847)) (node (lf 1062977070778040484) (lf 1044943976207532068) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3424633)) (node (node (lf 4228128799) (lf 1026926274868150324) (lf 4228128799) (lf 4228128799)) (node (lf 48933703852103) (lf 1071975465952673800) (lf 48933703852103) (lf 48933703852103)) (node (lf 811091) (lf 999907981276201030) (lf 811091) (lf 811091)) (lf 112159514787892)) (node (node (lf 1026915284114751620) (lf 1035933474257371200) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040714439) (lf 8191246162823429537812) (lf 16040714439) (lf 16040714439)) (lf 3326217) (lf 9060565088)))) (node (node (node (node (lf 1335431) (lf 7084324429206577840156) (lf 1335431) (lf 1335431)) (node (lf 1333091880732508168) (lf 7114244168) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1728659) (lf 6272631657866327261206) (lf 1728659) (lf 1728659)) (lf 3277083)) (node (node (lf 7527046286980775231620) (lf 94564442800168) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 106114751766673) (lf 136347495776352) (lf 106114751766673) (lf 106114751766673)) (node (lf 6376087583) (lf 7969786161343779700768) (lf 6376087583) (lf 6376087583)) (lf 3424599)) (node (node (lf 5972959255) (lf 7527136367765052981292) (lf 5972959255) (lf 5972959255)) (node (lf 9445602264933595545776) (lf 972867685371379720) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 135805189808295) (lf 127555698212902) (lf 135805189808295) (lf 135805189808295)) (lf 3539327)) (node (node (lf 35736342749213) (lf 126450683002932) (lf 35736342749213) (lf 35736342749213)) (node (lf 981897982089117834) (lf 7969759128750899150860) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023655) (lf 1044953873959813188) (lf 2023655) (lf 2023655)) (lf 1116998269764829248))) (node (node (node (lf 4630618117) (lf 864776895194464284) (lf 4630618117) (lf 4630618117)) (node (lf 1351104630041640972) (lf 981896874993303628) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 52232641372183) (lf 7969786155846221561878) (lf 52232641372183) (lf 52232641372183)) (lf 3457321)) (node (node (lf 7600842271574581133446) (lf 105558888153128) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16577405095) (lf 765688905285599240) (lf 16577405095) (lf 16577405095)) (node (lf 12986944728738600517712) (lf 7969930276531855818784) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3514795)) (node (node (lf 14698111123) (lf 918828888426643500) (lf 14698111123) (lf 14698111123)) (node (lf 55530505183301) (lf 1071953475719790600) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906676909) (lf 999900284157935664) (lf 15906676909) (lf 15906676909)) (lf 3489988619)) (node (node (lf 105563922071696) (lf 136347495776308) (lf 105563922071696) (lf 105563922071696)) (node (lf 130306155323595) (lf 1044949472155140108) (lf 130306155323595) (lf 130306155323595)) (node (lf 1153058410315055288) (lf 8781650089261079969866) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 981896874993221643))) (node (node (node (lf 1368199) (lf 918820091662532636) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488437388) (lf 1035940071595622476) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52233044189259) (lf 1044943975268007958) (lf 52233044189259) (lf 52233044189259)) (lf 3473717)) (node (node (lf 14027071633) (lf 112156629106728) (lf 14027071633) (lf 14027071633)) (node (lf 1581245) (lf 720658405899026440) (lf 1581245) (lf 1581245)) (node (lf 1876069) (lf 7969786163542802956324) (lf 1876069) (lf 1876069)) (lf 3375473)) (node (node (lf 86322065875085) (lf 1035922479141093420) (lf 86322065875085) (lf 86322065875085)) (node (lf 98530627489893313900199942) (lf 936857579513495560) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407076245678) (lf 8781650074967428808752) (lf 131407076245678) (lf 131407076245678)) (lf 864785690750451723)) (node (node (lf 29139809902627) (lf 981890277923536960) (lf 29139809902627) (lf 29139809902627)) (node (lf 7449747535) (lf 828759098391920660) (lf 7449747535) (lf 7449747535)) (lf 3195139) (lf 119853210615815))) (node (node (node (lf 1155085) (lf 9150566931048665137180) (lf 1155085) (lf 1155085)) (node (lf 12819226795) (lf 1117019159478976598) (lf 12819226795) (lf 12819226795)) (node (lf 122060489179290) (lf 8781559990880253329434) (lf 122060489179290) (lf 122060489179290)) (lf 3227975)) (node (node (lf 3556941829) (lf 7114326056) (lf 3556941829) (lf 3556941829)) (node (lf 175926223028256) (lf 127553683800072) (lf 175926223028256) (lf 175926223028256)) (node (lf 1892455) (lf 1044949473765752868) (lf 1892455) (lf 1892455)) (lf 3539321)) (node (node (lf 6375596059) (lf 5771952180) (lf 6375596059) (lf 6375596059)) (node (lf 44535120437257) (lf 6051207673089068548108) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023651) (lf 972888582535184458) (lf 2023651) (lf 2023651)) (lf 6442876935)) (node (node (lf 1368103) (lf 1026926275271098432) (lf 1368103) (lf 1368103)) (node (lf 53331750395977) (lf 8191291198819703324692) (lf 53331750395977) (lf 53331750395977)) (lf 3293453) (lf 125351439925259)))) (node (node (node (node (lf 1597579) (lf 8412490002516081475612) (lf 1597579) (lf 1597579)) (node (lf 10994736874783047434250) (lf 1035947767908483144) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14564352149) (lf 7305649325995941199894) (lf 14564352149) (lf 14564352149)) (lf 3440925)) (node (node (lf 1302673) (lf 1116987273641295912) (lf 1302673) (lf 1302673)) (node (lf 864788446912544912) (lf 792710508083281932) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14967062686) (lf 936849888300892192) (lf 14967062686) (lf 14967062686)) (lf 3391835)) (node (node (lf 5972860937) (lf 8412580083304722071596) (lf 5972860937) (lf 5972860937)) (node (lf 5033730115) (lf 891803990382395400) (lf 5033730115) (lf 5033730115)) (node (lf 9076870067985174806694) (lf 7969885243834116915238) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 85764591550471)) (node (node (lf 35736342732817) (lf 1026940568519524404) (lf 35736342732817) (lf 35736342732817)) (node (lf 44535388921869) (lf 1044931879968833548) (lf 44535388921869) (lf 44535388921869)) (node (lf 1693419988264583256) (lf 7969930297422576746566) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 5771952139))) (node (node (node (lf 10000375941) (lf 8412580074508629049372) (lf 10000375941) (lf 10000375941)) (node (lf 95119232770189) (lf 112157300277324) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526963769431) (lf 972878684648833046) (lf 66526963769431) (lf 66526963769431)) (lf 3309867)) (node (node (lf 3288473613) (lf 1035933474257109032) (lf 3288473613) (lf 3288473613)) (node (lf 135252279607446) (lf 909804095508938760) (lf 135252279607446) (lf 135252279607446)) (node (lf 12986944727638820388896) (lf 1044953871543894048) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3424613)) (node (node (lf 18143888236557) (lf 981879282807259180) (lf 18143888236557) (lf 18143888236557)) (node (lf 13758931139) (lf 114361557975048) (lf 13758931139) (lf 13758931139)) (node (lf 7449960551) (lf 7674728336952530599984) (lf 7449960551) (lf 7449960551)) (lf 112155286634503)) (node (node (lf 2886000675) (lf 105559559307328) (lf 2886000675) (lf 2886000675)) (node (lf 130306155323589) (lf 7674521155976508391444) (lf 130306155323589) (lf 130306155323589)) (node (lf 2105533) (lf 1044957173300052048) (lf 2105533) (lf 2105533)) (lf 112159514951756))) (node (node (node (lf 4899086345) (lf 8486421093999130017820) (lf 4899086345) (lf 4899086345)) (node (lf 4228259887) (lf 1026940568519524438) (lf 4228259887) (lf 4228259887)) (node (lf 52232909840411) (lf 8191327228716233981974) (lf 52232909840411) (lf 52232909840411)) (lf 3350935)) (node (node (lf 1812111379) (lf 119852807929896) (lf 1812111379) (lf 1812111379)) (node (lf 12953559197) (lf 792716001010696200) (lf 12953559197) (lf 12953559197)) (node (lf 1603345245796859940) (lf 891813892295540772) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3482023)) (node (node (lf 103914654638229) (lf 1026915280154820652) (lf 103914654638229) (lf 103914654638229)) (node (lf 113263053914246) (lf 1071965570347876360) (lf 113263053914246) (lf 113263053914246)) (node (lf 202317522141232) (lf 909834889216999492) (lf 202317522141232) (lf 202317522141232)) (lf 918828891043889196)) (node (node (lf 55528894308389) (lf 105560230510656) (lf 55528894308389) (lf 55528894308389)) (node (lf 14027448523) (lf 891813891221798932) (lf 14027448523) (lf 14027448523)) (lf 3350935) (lf 1035947770123173978))) (node (node (node (lf 81000833945388945089052676) (lf 1116978477548699676) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040583343) (lf 119853881753690) (lf 16040583343) (lf 16040583343)) (node (lf 6241869853) (lf 1044953871141240858) (lf 6241869853) (lf 6241869853)) (lf 3195211)) (node (node (lf 10537312389) (lf 126450951569448) (lf 10537312389) (lf 10537312389)) (node (lf 106115691421873) (lf 101165807435784) (lf 106115691421873) (lf 106115691421873)) (node (lf 13208400242012120989734) (lf 828755801064947750) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3391869)) (node (node (lf 10805829787) (lf 126450682888244) (lf 10805829787) (lf 10805829787)) (node (lf 12101460473106039078920) (lf 7453160222693544607756) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 991349) (lf 1071971072872398928) (lf 991349) (lf 991349)) (lf 7113965575)) (node (node (lf 88859811084653856798556166) (lf 1116998268758081600) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436416017) (lf 1071984264596013076) (lf 5436416017) (lf 5436416017)) (lf 3244303) (lf 774704900767809564))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 85767678656540) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 1035940071326974024) (lf 15503515811) (lf 15503515811)) (node (lf 14027440272) (lf 7305631311597431685142) (lf 14027440272) (lf 14027440272)) (lf 3326229)) (node (node (lf 95118293049477) (lf 1116978477548781596) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416605737) (lf 9150621008329054142554) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332690034775) (lf 8191093047033168429088) (lf 53332690034775) (lf 53332690034775)) (lf 3457357)) (node (node (lf 10256777031044682629126) (lf 918828887084269612) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 141300197744801) (lf 127554086502408) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407277777095) (lf 855785095410728998) (lf 131407277777095) (lf 131407277777095)) (lf 3539325)) (node (node (lf 12819095707) (lf 112156629106740) (lf 12819095707) (lf 12819095707)) (node (lf 113813212455107) (lf 7453205258689818394636) (lf 113813212455107) (lf 113813212455107)) (node (lf 8121147495) (lf 7674737355146901635140) (lf 8121147495) (lf 8121147495)) (lf 918839882200645643))) (node (node (node (lf 1089541) (lf 918820090991247388) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 7114326088) (lf 1417261) (lf 1417261)) (node (lf 118761350267028) (lf 828753600967917590) (lf 118761350267028) (lf 118761350267028)) (lf 3227941)) (node (node (lf 1695883) (lf 119852807651368) (lf 1695883) (lf 1695883)) (node (lf 1387172460461703204) (lf 130854232694894) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 53332690051153) (lf 7674728328156437577760) (lf 53332690051153) (lf 53332690051153)) (lf 3277151)) (node (node (lf 10404098780955983101962) (lf 981879282807144492) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 15235326147) (lf 101166881308680) (lf 15235326147) (lf 15235326147)) (node (lf 16644907236) (lf 1044931881982099498) (lf 16644907236) (lf 16644907236)) (lf 85770967367708)) (node (node (lf 106113677910173) (lf 126450683084852) (lf 106113677910173) (lf 106113677910173)) (node (lf 44535388872717) (lf 127555697999884) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905775325369) (lf 1044953874094030918) (lf 136905775325369) (lf 136905775325369)) (lf 125353654517832))) (node (node (node (lf 13221798021) (lf 85767678918684) (lf 13221798021) (lf 13221798021)) (node (lf 103915460010125) (lf 981896876067078220) (lf 103915460010125) (lf 103915460010125)) (node (lf 66526963769417) (lf 7969849206241004863510) (lf 66526963769417) (lf 66526963769417)) (lf 3522861)) (node (node (lf 3288604689) (lf 119852807815208) (lf 3288604689) (lf 3288604689)) (node (lf 12684976283) (lf 101165002031112) (lf 12684976283) (lf 12684976283)) (node (lf 7181459523) (lf 7305658340891777351716) (lf 7181459523) (lf 7181459523)) (lf 3457383)) (node (node (lf 51129237020685) (lf 1116987273641639980) (lf 51129237020685) (lf 51129237020685)) (node (lf 125907840311429) (lf 972881979022753800) (lf 125907840311429) (lf 125907840311429)) (node (lf 909359) (lf 8191246178216592326704) (lf 909359) (lf 909359)) (lf 9060483112)) (node (node (lf 11476967587) (lf 918839882871832640) (lf 11476967587) (lf 11476967587)) (node (lf 1062963875027697804) (lf 7305631310497920057364) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 210014640652350) (lf 1071984269159415896) (lf 210014640652350) (lf 210014640652350)) (lf 126452897726550))) (node (node (node (lf 221195) (lf 1026906483659030556) (lf 221195) (lf 221195)) (node (lf 7449468967) (lf 126450683084886) (lf 7449468967) (lf 7449468967)) (node (lf 12765570287405265141786) (lf 1044923084815204378) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3506497)) (node (node (lf 10403111059) (lf 119853210615848) (lf 10403111059) (lf 10403111059)) (node (lf 1432179870104141854) (lf 909809593067159560) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 128108474179749) (lf 8191237164420267802660) (lf 128108474179749) (lf 128108474179749)) (lf 3252619)) (node (node (lf 846764701413179532) (lf 105558888153140) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 44535120453701) (lf 127557308121096) (lf 44535120453701) (lf 44535120453701)) (node (lf 974947) (lf 1071964475802632260) (lf 974947) (lf 974947)) (lf 4832264203)) (node (node (lf 125905692565637) (lf 981890278997311552) (lf 125905692565637) (lf 125905692565637)) (node (lf 14966972619) (lf 7674728321559367811092) (lf 14966972619) (lf 14966972619)) (lf 3178761) (lf 1117012562409111563)))) (node (node (node (node (lf 1335429) (lf 1035913683047612444) (lf 1335429) (lf 1335429)) (node (lf 26940786663433) (lf 6443155528) (lf 26940786663433) (lf 26940786663433)) (node (lf 6107586579) (lf 1044923084546768918) (lf 6107586579) (lf 6107586579)) (lf 3490073)) (node (node (lf 6346382602072256233604) (lf 918828887084204072) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288670225) (lf 1117018059967332448) (lf 3288670225) (lf 3288670225)) (node (lf 53332690001951) (lf 1044926383752790048) (lf 53332690001951) (lf 53332690001951)) (lf 3244369)) (node (node (lf 1543675913) (lf 1026915279751774252) (lf 1543675913) (lf 1543675913)) (node (lf 141300197695665) (lf 101166075904008) (lf 141300197695665) (lf 141300197695665)) (node (lf 128108608413863) (lf 936849888703545382) (lf 128108608413863) (lf 128108608413863)) (lf 3441023)) (node (node (lf 14966841503) (lf 119852807929908) (lf 14966841503) (lf 14966841503)) (node (lf 927853687049044106) (lf 828753600296828940) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7986798679) (lf 1044946177378304068) (lf 7986798679) (lf 7986798679)) (lf 981890277923356683))) (node (node (node (lf 4630585349) (lf 1026906483658752028) (lf 4630585349) (lf 4630585349)) (node (lf 26941055082509) (lf 126450951569480) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232775720983) (lf 828759098526138390) (lf 52232775720983) (lf 52232775720983)) (lf 3309863)) (node (node (lf 1433759) (lf 136347495333928) (lf 1433759) (lf 1433759)) (node (lf 12819308711) (lf 720652908340805640) (lf 12819308711) (lf 12819308711)) (node (lf 53332689952801) (lf 1044943975939096608) (lf 53332689952801) (lf 53332689952801)) (lf 3440993)) (node (node (lf 120407060603027) (lf 94565114118188) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161633475) (lf 936845484885409800) (lf 14161633475) (lf 14161633475)) (node (lf 1630363545428901930) (lf 891813893100847152) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 85769020735499)) (node (node (lf 105563922088092) (lf 1117018059967332404) (lf 105563922088092) (lf 105563922088092)) (node (lf 12249052438445024641036) (lf 7969885229540465754124) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 136904835801273) (lf 1071984267951456326) (lf 136904835801273) (lf 136904835801273)) (lf 136348770959432))) (node (node (node (lf 319495) (lf 1035913683047874588) (lf 319495) (lf 319495)) (node (lf 8707655931444491223180) (lf 1117004865827766348) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12691900407449987498056) (lf 7674737329858134196246) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3375413)) (node (node (lf 11879456909) (lf 136347495497768) (lf 11879456909) (lf 11879456909)) (node (lf 104466222497946) (lf 972858889278226440) (lf 104466222497946) (lf 104466222497946)) (node (lf 15369789603) (lf 1044928583044513828) (lf 15369789603) (lf 15369789603)) (lf 3457387)) (node (node (lf 10478164980977407000588) (lf 981879283881033772) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 56629748359235) (lf 972885277557686280) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407076245678) (lf 1044949474571059248) (lf 131407076245678) (lf 131407076245678)) (lf 136348502523944)) (node (node (lf 15235113123) (lf 8486421113790339317824) (lf 15235113123) (lf 15235113123)) (node (lf 5436465227) (lf 7674584206371291693076) (lf 5436465227) (lf 5436465227)) (lf 17249018049) (lf 136347495612423))) (node (node (node (lf 1269899) (lf 8412697168098940895260) (lf 1269899) (lf 1269899)) (node (lf 12819243183) (lf 125351439925334) (lf 12819243183) (lf 12819243183)) (node (lf 120410684874907) (lf 936849887898239002) (lf 120410684874907) (lf 120410684874907)) (lf 3342661)) (node (node (lf 3556941843) (lf 1117012562409111592) (lf 3556941843) (lf 3556941843)) (node (lf 1564831) (lf 127553415331848) (lf 1564831) (lf 1564831)) (node (lf 1044961022799544484) (lf 8781541981979301953572) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3449251)) (node (node (lf 6375612447) (lf 105560230330420) (lf 6375612447) (lf 6375612447)) (node (lf 44535120453641) (lf 127558247759880) (lf 44535120453641) (lf 44535120453641)) (node (lf 811059) (lf 127556637884486) (lf 811059) (lf 811059)) (lf 9060401204)) (node (node (lf 125355399856260) (lf 105560230592576) (lf 125355399856260) (lf 125355399856260)) (node (lf 16040845519) (lf 1044943975133790228) (lf 16040845519) (lf 16040845519)) (lf 3178765) (lf 7114326027)))) (node (node (node (node (lf 1597575) (lf 774704902646890524) (lf 1597575) (lf 1597575)) (node (lf 1333091880732491784) (lf 136347495612488) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14698569923) (lf 6493992586751244533782) (lf 14698569923) (lf 14698569923)) (lf 3293467)) (node (node (lf 81605370723245044590002182) (lf 1026915279751708712) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 864788446912544912) (lf 1117018059967381604) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 105784551419033653416149022) (lf 1044931881311010848) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3490135)) (node (node (lf 5972877321) (lf 864785692227010604) (lf 5972877321) (lf 5972877321)) (node (lf 9445602264933595545760) (lf 999889283538255880) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9076870068535266394310) (lf 1071957877524906022) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 85770966892555)) (node (node (lf 6509830175) (lf 7114244148) (lf 6509830175) (lf 6509830175)) (node (lf 1679437) (lf 1044928581433901068) (lf 1679437) (lf 1679437)) (node (lf 2039929) (lf 1044957172494745668) (lf 2039929) (lf 2039929)) (lf 1116998268757737483))) (node (node (node (lf 2483200005) (lf 864776896133988380) (lf 2483200005) (lf 2483200005)) (node (lf 1351106279510409228) (lf 112156629188684) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 103367511432038939215151126) (lf 8191147084731138834454) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3522857)) (node (node (lf 1187857) (lf 981890277923356712) (lf 1187857) (lf 1187857)) (node (lf 104465954029718) (lf 792710503452475400) (lf 104465954029718) (lf 104465954029718)) (node (lf 12986944728738600517664) (lf 8191291205416773091360) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3539297)) (node (node (lf 8043492070650799079562) (lf 8412634126500250615852) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11953832472922519257092) (lf 107764488110088) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15906480301) (lf 127555698294832) (lf 15906480301) (lf 15906480301)) (lf 105557411561483)) (node (node (lf 1335331) (lf 918839882200711232) (lf 1335331) (lf 1335331)) (node (lf 114912724082829) (lf 5903633724897170210836) (lf 114912724082829) (lf 114912724082829)) (node (lf 1121531562716496056) (lf 8191327260602071187536) (lf 1121531562716496056) (lf 1121531562716496056)) (lf 981896878281670732))) (node (node (node (lf 1630343) (lf 8043699236229295472668) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 9150621000632472748108) (lf 1433647) (lf 1433647)) (node (lf 52233044189211) (lf 7969930271034297679894) (lf 52233044189211) (lf 52233044189211)) (lf 3522869)) (node (node (lf 14027202705) (lf 1026932871938015272) (lf 14027202705) (lf 14027202705)) (node (lf 1548461) (lf 738672804676943880) (lf 1548461) (lf 1548461)) (node (lf 1603345245797105732) (lf 8191147092427720228900) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3408241)) (node (node (lf 103914386186389) (lf 94565114314796) (lf 103914386186389) (lf 103914386186389)) (node (lf 98531217785703672605851654) (lf 972886377069330440) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449747505) (lf 1071984266475061296) (lf 7449747505) (lf 7449747505)) (lf 94567060275244)) (node (node (lf 55528894275619) (lf 105559559422016) (lf 55528894275619) (lf 55528894275619)) (node (lf 5302214727) (lf 7674638249566820237332) (lf 5302214727) (lf 5302214727)) (lf 3227907) (lf 119855827910746))) (node (node (node (lf 42334217707533) (lf 1026906483659112476) (lf 42334217707533) (lf 42334217707533)) (node (lf 16040452267) (lf 136347495776342) (lf 16040452267) (lf 16040452267)) (node (lf 120410617757850) (lf 7969930273233320935450) (lf 120410617757850) (lf 120410617757850)) (lf 3342663)) (node (node (lf 29139004465157) (lf 1035953265466703912) (lf 29139004465157) (lf 29139004465157)) (node (lf 1441187619047604256) (lf 738678302235164680) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 61029808136231) (lf 8191327236412815376420) (lf 61029808136231) (lf 61029808136231)) (lf 3187075)) (node (node (lf 4228112407) (lf 119852807815220) (lf 4228112407) (lf 4228112407)) (node (lf 48933166948361) (lf 6272568601973985820684) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023635) (lf 972891881070067792) (lf 2023635) (lf 2023635)) (lf 6442876939)) (node (node (lf 56627600613411) (lf 9150611986836148224064) (lf 56627600613411) (lf 56627600613411)) (node (lf 5436448841) (lf 1044949472692011028) (lf 5436448841) (lf 5436448841)) (lf 3326221) (lf 126450951569419)))) (node (node (node (node (lf 1335443) (lf 774704904928591900) (lf 1335443) (lf 1335443)) (node (lf 11745468587) (lf 119853881704520) (lf 11745468587) (lf 11745468587)) (node (lf 14161584277) (lf 7674584207470803320854) (lf 14161584277) (lf 14161584277)) (lf 3473693)) (node (node (lf 1433745) (lf 105557411659816) (lf 1433745) (lf 1433745)) (node (lf 105564995960976) (lf 936825696159399948) (lf 105564995960976) (lf 105564995960976)) (node (lf 122610177917086) (lf 972878685319921696) (lf 122610177917086) (lf 122610177917086)) (lf 3440987)) (node (node (lf 5972959241) (lf 8486367059599694495788) (lf 5972959241) (lf 5972959241)) (node (lf 5033746499) (lf 936839987327189000) (lf 5033746499) (lf 5033746499)) (node (lf 136904835916005) (lf 7969930279830390702118) (lf 136904835916005) (lf 136904835916005)) (lf 85764591550475)) (node (node (lf 53330676293661) (lf 1035947767908483124) (lf 53330676293661) (lf 53330676293661)) (node (lf 51132458688581) (lf 8781442889593360089100) (lf 51132458688581) (lf 51132458688581)) (node (lf 206716307144792) (lf 8191291226307494019142) (lf 206716307144792) (lf 206716307144792)) (lf 9328836680))) (node (node (node (lf 11074117765) (lf 8486367050803601473564) (lf 11074117765) (lf 11074117765)) (node (lf 103915460059277) (lf 1117004865827684428) (lf 103915460059277) (lf 103915460059277)) (node (lf 6510288983) (lf 999900282413105174) (lf 6510288983) (lf 6510288983)) (lf 3375405)) (node (node (lf 5435957261) (lf 105560230330408) (lf 5435957261) (lf 5435957261)) (node (lf 135252682260630) (lf 936825693675814920) (lf 135252682260630) (lf 135252682260630)) (node (lf 1859683) (lf 8781623044573571514400) (lf 1859683) (lf 1859683)) (lf 3457381)) (node (node (lf 51129237069837) (lf 94564443144236) (lf 51129237069837) (lf 51129237069837)) (node (lf 125907840311491) (lf 118759604551688) (lf 125907840311491) (lf 125907840311491)) (node (lf 909419) (lf 7969876242132420296752) (lf 909419) (lf 909419)) (lf 112159246352424)) (node (node (lf 3422871587) (lf 1026926274868215872) (lf 3422871587) (lf 3422871587)) (node (lf 114912724033677) (lf 7969669061156398088212) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941693) (lf 8781650092559614853200) (lf 1941693) (lf 1941693)) (lf 112157300195339))) (node (node (node (lf 4899282953) (lf 918820093004709916) (lf 4899282953) (lf 4899282953)) (node (lf 7449485359) (lf 1035947767908483158) (lf 7449485359) (lf 7449485359)) (node (lf 12765570287955625001034) (lf 1044953870872805398) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3375425)) (node (node (lf 1812127763) (lf 6443155496) (lf 1812127763) (lf 1812127763)) (node (lf 12684992669) (lf 101165136265224) (lf 12684992669) (lf 12684992669)) (node (lf 128108474425541) (lf 972878685588357156) (lf 128108474425541) (lf 128108474425541)) (lf 3506545)) (node (node (lf 103914654638221) (lf 9150611975841031946284) (lf 103914654638221) (lf 103914654638221)) (node (lf 1035941177349128326) (lf 972888576092618760) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 24696717360) (lf 936856486981271620) (lf 24696717360) (lf 24696717360)) (lf 94567060471852)) (node (node (lf 55528894341157) (lf 1116998268757917760) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027448519) (lf 936849887495585812) (lf 14027448519) (lf 14027448519)) (lf 3449251) (lf 119855827992666))) (node (node (node (lf 81000834017446539126980612) (lf 1026906484061798428) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 1117012562409160794) (lf 1450033) (lf 1450033)) (node (lf 6510321741) (lf 8781650062872800903194) (lf 6510321741) (lf 6510321741)) (lf 3244363)) (node (node (lf 85771907383428) (lf 1117019159478976552) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115691389105) (lf 891800691847462920) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407277777123) (lf 828759099599880230) (lf 131407277777123) (lf 131407277777123)) (lf 3416479)) (node (node (lf 10805829783) (lf 7114129460) (lf 10805829783) (lf 10805829783)) (node (lf 1663051) (lf 7674521151578461880332) (lf 1663051) (lf 1663051)) (node (lf 958565) (lf 999917876880851032) (lf 958565) (lf 958565)) (lf 7113965579)) (node (node (lf 10847144904496058220550) (lf 112155958018120) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 101553310987325458780586000) (lf 7305604289999667413014) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3260687) (lf 85765396955164))))) (node (node (node (node (node (lf 1106053) (lf 981870486713860124) (lf 1106053) (lf 1106053)) (node (lf 1035923583015338118) (lf 112157300195400) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027423888) (lf 7674566193072293806102) (lf 14027423888) (lf 14027423888)) (lf 3227927)) (node (node (lf 112710479093893) (lf 94561490010152) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288703017) (lf 1117012562409242714) (lf 3288703017) (lf 3288703017)) (node (lf 6510338139) (lf 1044925284241145888) (lf 6510338139) (lf 6510338139)) (lf 3490125)) (node (node (lf 10671546515) (lf 94563771777068) (lf 10671546515) (lf 10671546515)) (node (lf 106115557171377) (lf 1071944679626637320) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407277777063) (lf 882806693175001126) (lf 131407277777063) (lf 131407277777063)) (lf 3359103)) (node (node (lf 14966579355) (lf 1026932871938015284) (lf 14966579355) (lf 14966579355)) (node (lf 120410416455883) (lf 1044923083875680268) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121147479) (lf 7969885260326791331908) (lf 8121147479) (lf 8121147479)) (lf 105562176667712))) (node (node (node (lf 872488965) (lf 85767678754844) (lf 872488965) (lf 872488965)) (node (lf 26941055131685) (lf 136347495694408) (lf 26941055131685) (lf 26941055131685)) (node (lf 14094467220) (lf 7305658333195195957270) (lf 14094467220) (lf 14094467220)) (lf 3162407)) (node (node (lf 1302663) (lf 6442876968) (lf 1302663) (lf 1302663)) (node (lf 1387172460461703188) (lf 1071971068376105040) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332690051105) (lf 1044942876427452448) (lf 53332690051105) (lf 53332690051105)) (lf 3318163)) (node (node (lf 85232590831888008332066826) (lf 94564443029548) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624729795) (lf 855780690384781320) (lf 13624729795) (lf 13624729795)) (node (lf 61030076604459) (lf 8781559999676346351658) (lf 61030076604459) (lf 61030076604459)) (lf 85767678558219)) (node (node (lf 106113677893777) (lf 7114326068) (lf 106113677893777) (lf 106113677893777)) (node (lf 51132458639373) (lf 7453340366678639755276) (lf 51132458639373) (lf 51132458639373)) (node (lf 141303956185305) (lf 8781623065464292442182) (lf 141303956185305) (lf 141303956185305)) (lf 126450682888203))) (node (node (node (lf 1105927) (lf 981870486714122268) (lf 1105927) (lf 1105927)) (node (lf 130303739076749) (lf 9150566957436944203852) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510288969) (lf 7305793441184017317910) (lf 6510288969) (lf 6510288969)) (lf 3178801)) (node (node (lf 5436088337) (lf 6443040808) (lf 5436088337) (lf 5436088337)) (node (lf 12819194011) (lf 855765297221763080) (lf 12819194011) (lf 12819194011)) (node (lf 7181459491) (lf 7969741127546529169444) (lf 7181459491) (lf 7181459491)) (lf 3359083)) (node (node (lf 10477894764999764770828) (lf 981879283209945132) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15369543813) (lf 1071961172301299720) (lf 15369543813) (lf 15369543813)) (node (lf 7449960551) (lf 1044943977012838448) (lf 7449960551) (lf 7449960551)) (lf 9328918568)) (node (node (lf 15235063971) (lf 8043699256020504772672) (lf 15235063971) (lf 15235063971)) (node (lf 1062962225558880396) (lf 7969714097152671875092) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 210014640521278) (lf 126450683002891))) (node (node (node (lf 352267) (lf 1035913683047989276) (lf 352267) (lf 352267)) (node (lf 7449600047) (lf 7114326102) (lf 7449600047) (lf 7449600047)) (node (lf 122610245066955) (lf 828753601236353050) (lf 122610245066955) (lf 122610245066955)) (lf 3522881)) (node (node (lf 14161207443) (lf 1026940568519524392) (lf 14161207443) (lf 14161207443)) (node (lf 1581247) (lf 936831191234035720) (lf 1581247) (lf 1581247)) (node (lf 130307497435301) (lf 7674737337554715590692) (lf 130307497435301) (lf 130307497435301)) (lf 3375481)) (node (node (lf 1302559) (lf 981890277923356724) (lf 1302559) (lf 1302559)) (node (lf 48933166964805) (lf 999917870841004040) (lf 48933166964805) (lf 48933166964805)) (node (lf 974931) (lf 936857586492899398) (lf 974931) (lf 974931)) (lf 9328721972)) (node (node (lf 94569074278532) (lf 9150566950839874437184) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040714443) (lf 7674737328758622568468) (lf 16040714443) (lf 16040714443)) (lf 3211529) (lf 125351037239303)))) (node (node (node (node (lf 1597573) (lf 1116978477548240924) (lf 1597573) (lf 1597573)) (node (lf 26940786647049) (lf 125351037157448) (lf 26940786647049) (lf 26940786647049)) (node (lf 1794259) (lf 8781370837496880168982) (lf 1794259) (lf 1794259)) (lf 3162395)) (node (node (lf 7526974222789667537028) (lf 94563771711528) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4362477585) (lf 126450951569504) (lf 4362477585) (lf 4362477585)) (node (lf 6510338127) (lf 1044928582776078368) (lf 6510338127) (lf 6510338127)) (lf 3342673)) (node (node (lf 5972877333) (lf 1116987273641361452) (lf 5972877333) (lf 5972877333)) (node (lf 141300197695649) (lf 891802890870751240) (lf 141300197695649) (lf 141300197695649)) (node (lf 127008828350631) (lf 972878685722574886) (lf 127008828350631) (lf 127008828350631)) (lf 3473791)) (node (node (lf 8191210140627843104918) (lf 6443155508) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 981897982156300426) (lf 828755799320117260) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16712130791) (lf 7969930296323065118788) (lf 16712130791) (lf 16712130791)) (lf 105559559241739))) (node (node (node (lf 1409392645) (lf 85769020932124) (lf 1409392645) (lf 1409392645)) (node (lf 1351106279510458404) (lf 1117019159478976584) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 48934106488855) (lf 7305703369191469744150) (lf 48934106488855) (lf 48934106488855)) (lf 3408169)) (node (node (lf 1695903) (lf 105557948629032) (lf 1695903) (lf 1695903)) (node (lf 12819308695) (lf 738667307118723080) (lf 12819308695) (lf 12819308695)) (node (lf 53332555735073) (lf 7674755349754201849888) (lf 53332555735073) (lf 53332555735073)) (lf 3473761)) (node (node (lf 14698127515) (lf 1116987273641525292) (lf 14698127515) (lf 14698127515)) (node (lf 15235375299) (lf 972874282441244680) (lf 15235375299) (lf 15235375299)) (node (lf 1630361895557480490) (lf 936849889374634032) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1116978477548142603)) (node (node (lf 864779649745649808) (lf 126450951569460) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12249052440094493409292) (lf 8191264172823892541452) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1153058410315186392) (lf 1044949476315889738) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 112159246434380))) (node (node (node (lf 581639) (lf 85769021095964) (lf 581639) (lf 581639)) (node (lf 8707709976289488486540) (lf 1026932872340865100) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 2031833) (lf 7969885235038023893014) (lf 2031833) (lf 2031833)) (lf 3391797)) (node (node (lf 14026940557) (lf 112155958018088) (lf 14026940557) (lf 14026940557)) (node (lf 12617859226) (lf 127553281097736) (lf 12617859226) (lf 12617859226)) (node (lf 15504007363) (lf 828759099465662500) (lf 15504007363) (lf 15504007363)) (lf 3539307)) (node (node (lf 88521223397525) (lf 9150566939844758159404) (lf 88521223397525) (lf 88521223397525)) (node (lf 56630151028807) (lf 127556502716424) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040706222) (lf 8191327243009885143088) (lf 16040706222) (lf 16040706222)) (lf 136348770959400)) (node (node (lf 1017906985415508131) (lf 918839884214009920) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 5436465223) (lf 828753600833699860) (lf 5436465223) (lf 5436465223)) (lf 17249009856) (lf 136348502523990))) (node (node (node (lf 1400971) (lf 8486484144393913319452) (lf 1400971) (lf 1400971)) (node (lf 16040468655) (lf 1117018059967332438) (lf 16040468655) (lf 16040468655)) (node (lf 122060489244874) (lf 1044942876024799258) (lf 122060489244874) (lf 122060489244874)) (lf 3162439)) (node (node (lf 29139004465171) (lf 125351037239336) (lf 29139004465171) (lf 29139004465171)) (node (lf 1581121) (lf 1071939182068416520) (lf 1581121) (lf 1581121)) (node (lf 1062975421309026468) (lf 7969930278730879074340) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3473785)) (node (node (lf 2080595991) (lf 1116998268757737524) (lf 2080595991) (lf 2080595991)) (node (lf 48933166964745) (lf 130857453862920) (lf 48933166964745) (lf 48933166964745)) (node (lf 679987) (lf 1071965575314260038) (lf 679987) (lf 679987)) (lf 119855827861556)) (node (node (lf 1026915284114751620) (lf 1116998268757999680) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1712209) (lf 7674755343157132083220) (lf 1712209) (lf 1712209)) (lf 3195149) (lf 136348502524000)))) (node (node (node (node (lf 1204363) (lf 8043555121041219354652) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 119853210615880) (lf 1400875) (lf 1400875)) (node (lf 14698569875) (lf 828752501456273430) (lf 14698569875) (lf 14698569875)) (lf 3375389)) (node (node (lf 1187979) (lf 1035922479140667432) (lf 1187979) (lf 1187979)) (node (lf 105564995961004) (lf 1117019159479009382) (lf 105564995961004) (lf 105564995961004)) (node (lf 14967062734) (lf 882806692772347936) (lf 14967062734) (lf 14967062734)) (lf 3178841)) (node (node (lf 2214764553) (lf 8043645201829859950636) (lf 2214764553) (lf 2214764553)) (node (lf 1597507) (lf 127554354970632) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394278) (lf 7674728331454972461094) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 112159246352395)) (node (node (lf 4362346525) (lf 136347495612468) (lf 4362346525) (lf 4362346525)) (node (lf 44535388921925) (lf 828759097855049740) (lf 44535388921925) (lf 44535388921925)) (node (lf 1693419988264583256) (lf 1071984267817238596) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 5771952135))) (node (node (node (lf 4630683653) (lf 8043645193033766928412) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292621) (lf 1026932871938097228) (lf 97318390292621) (lf 97318390292621)) (node (lf 1777753) (lf 891813891356016662) (lf 1777753) (lf 1777753)) (lf 3195179)) (node (node (lf 1140957193) (lf 105559559241768) (lf 1140957193) (lf 1140957193)) (node (lf 135252682408102) (lf 101164465094664) (lf 135252682408102) (lf 135252682408102)) (node (lf 12986944728738600452128) (lf 1044949473497317408) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3375461)) (node (node (lf 1286173) (lf 8486421102795223040044) (lf 1286173) (lf 1286173)) (node (lf 97926681079912863791333380) (lf 108863999754248) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307430383788) (lf 1071957878195994672) (lf 130307430383788) (lf 130307430383788)) (lf 9060286504)) (node (node (lf 2617548835) (lf 105558888218688) (lf 2617548835) (lf 2617548835)) (node (lf 130305886871749) (lf 828744804740546580) (lf 130305886871749) (lf 130305886871749)) (node (lf 25502318684) (lf 1044953874765119568) (lf 25502318684) (lf 25502318684)) (lf 112159246516300))) (node (node (node (lf 2751537157) (lf 918820092333621276) (lf 2751537157) (lf 2751537157)) (node (lf 3288719403) (lf 1117004865827848268) (lf 3288719403) (lf 3288719403)) (node (lf 51133398212635) (lf 8191291199919214952470) (lf 51133398212635) (lf 51133398212635)) (lf 3277119)) (node (node (lf 936845490254913676) (lf 112157300195368) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1548445) (lf 747680004065902600) (lf 1548445) (lf 1548445)) (node (lf 1603345245797105700) (lf 1044931881579446308) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3441009)) (node (node (lf 103914386186381) (lf 1116987273641721900) (lf 103914386186381) (lf 103914386186381)) (node (lf 98531217821735768226848774) (lf 999907975236206600) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 24696963152) (lf 972881985465417790) (lf 24696963152) (lf 24696963152)) (lf 94567328710700)) (node (node (lf 29140078370853) (lf 1026926274868330560) (lf 29140078370853) (lf 29140078370853)) (node (lf 6375989323) (lf 1044931880505704468) (lf 6375989323) (lf 6375989323)) (lf 3293443) (lf 119853210615819))) (node (node (node (lf 42334217805837) (lf 1035913683048071196) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226791) (lf 1026940568519573594) (lf 12819226791) (lf 12819226791)) (node (lf 6510321755) (lf 1044949473094664218) (lf 6510321755) (lf 6510321755)) (lf 3457353)) (node (node (lf 10182836931262867980292) (lf 125351439925288) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1441187619047604256) (lf 747685501624123400) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13208400242012121219142) (lf 1044953871812329508) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3219847)) (node (node (lf 6375596055) (lf 6443040820) (lf 6375596055) (lf 6375596055)) (node (lf 48933703852041) (lf 6493929530858903093260) (lf 48933703852041) (lf 48933703852041)) (node (lf 1859795) (lf 999913478834339920) (lf 1859795) (lf 1859795)) (lf 9328918580)) (node (node (lf 56628003282983) (lf 1035933474525855808) (lf 56628003282983) (lf 56628003282983)) (node (lf 6510223437) (lf 8191327227616722354196) (lf 6510223437) (lf 6510223437)) (lf 3162383) (lf 136347495776263)))) (node (node (node (node (lf 1597587) (lf 9150359765465805717532) (lf 1597587) (lf 1597587)) (node (lf 11611234467) (lf 1117012562409111624) (lf 11611234467) (lf 11611234467)) (node (lf 14564237461) (lf 7969732112650693017622) (lf 14564237461) (lf 14564237461)) (lf 3490077)) (node (node (lf 1695889) (lf 4832264232) (lf 1695889) (lf 1695889)) (node (lf 105564995944592) (lf 999887086058979360) (lf 105564995944592) (lf 105564995944592)) (node (lf 14966964382) (lf 999900283084193824) (lf 14966964382) (lf 14966964382)) (lf 3473755)) (node (node (lf 1261056275651919880) (lf 9150449846254446313516) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 13356277955) (lf 972868784883023880) (lf 13356277955) (lf 13356277955)) (node (lf 136355080093924) (lf 8191327237512327004198) (lf 136355080093924) (lf 136355080093924)) (lf 774704900767711243)) (node (node (lf 4362346513) (lf 119853881704500) (lf 4362346513) (lf 4362346513)) (node (lf 42336231399437) (lf 882806691430170636) (lf 42336231399437) (lf 42336231399437)) (node (lf 141303956299961) (lf 1044949476047454278) (lf 141303956299961) (lf 141303956299961)) (lf 9060483144))) (node (node (node (lf 13221601413) (lf 864776897476165660) (lf 13221601413) (lf 13221601413)) (node (lf 130303739125901) (lf 981896875395989580) (lf 130303739125901) (lf 130303739125901)) (node (lf 66526426882121) (lf 127555698081814) (lf 66526426882121) (lf 66526426882121)) (lf 3391789)) (node (node (lf 2214731785) (lf 1116998268757737512) (lf 2214731785) (lf 2214731785)) (node (lf 16711688377) (lf 127552744161288) (lf 16711688377) (lf 16711688377)) (node (lf 6913040483) (lf 1044957170078826528) (lf 6913040483) (lf 6913040483)) (lf 3539301)) (node (node (lf 18143888187405) (lf 1026915279752052780) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369543875) (lf 122058139484168) (lf 15369543875) (lf 15369543875)) (node (lf 909415) (lf 8191237171017337569328) (lf 909415) (lf 909415)) (lf 112155286634507)) (node (node (lf 6644097059) (lf 1035933474257174592) (lf 6644097059) (lf 6644097059)) (node (lf 130305886822541) (lf 8191029990041315360788) (lf 130305886822541) (lf 130305886822541)) (node (lf 17181802684) (lf 1071984268622544976) (lf 17181802684) (lf 17181802684)) (lf 119855827861590))) (node (node (node (lf 79791760605864921497911300) (lf 9150503880653881835548) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3154468903) (lf 119853881704534) (lf 3154468903) (lf 3154468903)) (node (lf 12765570287955625000986) (lf 8781623039076013375510) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3408193)) (node (node (lf 10134659219) (lf 125351037157416) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 855766396733407240) (lf 1564735) (lf 1564735)) (node (lf 125909316706469) (lf 127555698196516) (lf 125909316706469) (lf 125909316706469)) (lf 3539313)) (node (node (lf 846764701413228692) (lf 9150620983040286703660) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 126457193447558) (lf 127556905418760) (lf 126457193447558) (lf 126457193447558)) (node (lf 974965) (lf 972885284000301124) (lf 974965) (lf 974965)) (lf 94565113888779)) (node (node (lf 88253503491431971867082756) (lf 981890278326222912) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14966989007) (lf 999900282278887444) (lf 14966989007) (lf 14966989007)) (lf 3482023) (lf 119853881704459))) (node (node (node (lf 95118293082253) (lf 9150611967044938924060) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941189365801) (lf 1026940568922259546) (lf 26941189365801) (lf 26941189365801)) (node (lf 6510321693) (lf 6493992592248802672672) (lf 6510321693) (lf 6510321693)) (lf 3342667)) (node (node (lf 1237015) (lf 136347495776296) (lf 1237015) (lf 1237015)) (node (lf 106115691389089) (lf 936836688792256520) (lf 106115691389089) (lf 106115691389089)) (node (lf 128108608643271) (lf 7305703377987562766374) (lf 128108608643271) (lf 128108608643271)) (lf 3441021)) (node (node (lf 12819112095) (lf 136347495497780) (lf 12819112095) (lf 12819112095)) (node (lf 58829979623499) (lf 6272586616372495335436) (lf 58829979623499) (lf 58829979623499)) (node (lf 958517) (lf 1071975470918910040) (lf 958517) (lf 958517)) (lf 136347495333899)) (node (node (lf 10847144907794660253702) (lf 981896874993221704) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14027440332) (lf 6051252714582900473878) (lf 14027440332) (lf 14027440332)) (lf 3293455) (lf 864776894657396764))))))
set_option maxRecDepth 524288 in
private def p25861 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15f426b46bb8dda1b0a349c6ed0d2518c637686308c171bb430546b38dda1aea341c6fd0df519e637e86828c7f1bf431f46198dfa1862312c6e50c4917de37a85f68ba31bd42e846698dea19e2333c6690ccd195633486548c8b19a432246358cd218d2310c6690c411ac635986b08d431acc35046878d661a1a30fc6b30c3d1b1e36d86cc8d8b1b6c36246858db61a1233bc6db0ced1af636d86bc8ae31c242b846c18e121b1a347c7090d81196e32d868e8cdb196c33646a58da21a922dbc7050b6d1bfe38185b68df71bec2db46e18e0216da2ebc6ff0b6d15c63708570800b175c00245d18ba20012716c06f1c5937e602a8df89dc7034c6fe438b80e20e2a049c06b012502460358090871b01c41c6439180e20e42103c053040d088e0378222811f01ac047408d80d60232084c051021137460368dd0826b01b409a435f80aa0d7a1b0c05506c12fae1938bea9dc30ef420146438db6190a76fc30f0b7e14c40f546498a6a092a31bc6490c6d3b7604e85509db714d41e04ed9830206aa1b1c05506c53b5e2d6844e9dab060424f4ed38362027c24f46a781a6100a32cc6a70cb13b46245893a8cff196c33f460f8dea183a767c063017608b401880789d9b0944066829c9d9703840114ec983b637a22fec17d0165154e13a8552812b17f404a4ec7881637ba762c3df0165175600285d50be1398e731807c9d87122c52e45db809201a42ed83549d831b7c75fc6690cce0be275eca7b0def122c52f41ff83fe025233dc6f70cf50e3e038838e872701c41c94ebb80a609ac0594eb986e60ff275bc09f01620a6275ac2790a9d1b2636486fd1d671c2c2e14eb1804e01f2757c09f05390d561e68049063a0d52756c04906ab0db41aa45fb8bf60252755c3e70a9d3aa613a854e8bf717ec2f4805e8c03180404a45d58dca1752753c09b1d4b02b414c45f78bee0252371c6fd0dc615c272cc04101f9195e05780ad0a9d07fe72c81fe8bf31b4432b45d3800a02542fc85d28c771a9c31d4ea381be3a7a750c0b108093a7e028818b02113a5e0b880651d2d3a6602880df1d3119ae372866a9d3b07141274e9b80a23a660be81088ceb196c33a4e9785ca049432c86a70c29398e73180949d2b00f411d8e93838a079a308c0950c220492736c0411cd93a462f485f09d1f11dc205848508bd3a2e0568e8a8433019c10c4e7d8af639f2746c28505f13a2e04d829c9d13034414e4e878d1e196c2fa435b80aa0f7418f835a8be718ec35385f29d0b1664741c5b70dd21bf437d4e81868213ba319c6db0c6539fe1378e72880f101c25a4e7d8b06166273dc70b0d371bf434d4e798a3a13aa73bc28b05e11bae37686ea8bff17fc04a4695886a171c34a86b30e2139d62c5848b0b8d394e0658e529ce70f842a747078e121c1c71f4e7187da153a737c27b0a9d39b60e181e69cd714f447d462b8dca18aa2f4c6e50bd1181e02580950c0e04122f7c6f70bdd39a62f185c69ccf374c35b4e658dee18da72cce590c55398e2fb86f50bd9176e33a80950bb61802730c5fb012919ce37286729cbf01e414885ef0c931bdc3244e5d80e2396e1ed80b28c0f181c72cc6e50bf5394e03581591ca5184e36886129caf076c53146278dea189a337c6f50cdd18b604a86118c2217e637b85f88bb317643164e558e1607c637e86c883d307a400681f08c8f0a4404a86470dea17da729c03b0119394602982770386081a36cc5590bbf177c36c4e4f8b0617146eacdd50b2d393602a831f06bd392e2e285e38e0e178c37cc6f90b6d39261f783c09baf160c6eb4e47888a0fe471241cb839615e2151c0eb03a20a8a722c47f033212d2721c081079139062c285969c7f160c2e34e3d8dd2193e37e864e8bbb1bac2ee866105e138ee20784229b4f16dc25b8da70df538e62c885cd057e16ca71bce03004538d60e2803d03d538ce0d182f29c0b02c424f4da78dfa1aaa328c2a70b6e38143284da18a7e0d446d0460d88720d446d345e18bc21832718c05d08822ba234cc7090d311a4638486909c5f1bb43284e2d84e2088a715c53106820f02714c5c30aae389e38387090da538962cb8e238966101e37586ed0d590ffe1ff809f080d38860e282ce9c3f0b2c167806f038a09cc1114e1d80e20f8c19383929c37037c07e4e1981fa00740f64e1785aa0b3a70ac2d90b7d384e04f80af035538461b58b589c1f01541ad46098da21822706c4ff0a1215e2705c0a50156008a704c57d09b6381e2db86bb1c0b1bb437f4e03838e15e25f5c05507c60d6a5dfcbf7177e10bc5f54e01830212626ffc58f0b6906ce24384b6835b06cc04d81ac9bfb0f7c20241af815a06ba6fdc3df080a026c24e449b80e20c846fd435d80aa0c7c1ae4497893602bc24b4dfb87620f6c1c54df987ba0d6a6fbc5b705e21bec37e865e9beb14d46f9c2dd0b7d37c616d85be9bdf11e41bf845d1bdb16dc34c87090df137ae1bf852c9bd315ec2cc84d71bcf1ba435cc6fd0d7137961178de38b6e190c36d87009bc314d42df4ddf8aea060c0c282b89bbb11e41bf84629bb711dc22f4dd98af6160c28d85391baf16642e28dd58dce374e38487068b3715ec2c384430b35374607481349b9f104420980229b9b0a242ae4dcb88ee1214205845c875311f41d44dc9851208ba2cbc57b0b2d371e1fa83f91499) (q (ReplayFast.packedGroup 6 0x2cc2831c2df0579418600380130a62417e29a81ee9f230b747c8505d825e057a82dc79f03461e0282cc111022e2eea82bc0a901320a7282ac20d0416333a829c53309e14146003801303d9413e6bb904d81560264202504b8aee073a824c2d50595411e0c181089cbf0ff472f868c8cfb0f341cb8381066a19ac33e504587d60d8a646c20d1919410e057809f03613b7604f8edca083023481fc2d70b7d40f602581770bfd40ee19785788403097c100410582ea041281cc347008213ba81bc3e7065e0e3281ac6e10d8e14a2819c6c70d3d40c6360864ca05f042415e4f9385a63e4a816c5910a4216ba815c56d055140a626084d49c7b40a435e84d70aca15b42cc8e3d055140a632986ef0552409e2b485989f4705fc7d146c9890e409c2b585670d9214a2813c4871f2a4092342c6d50ab90ebe3708685075d3dee29e84c11ef614a2812c477090e1172811c53d1f6a1bf626086b70d8214a21d4c47d0dfa0ea2810c53b098614a280fc2dd0a6a022c127501d807e024a80dc31304fa15626b2cd6516860da46b750199632341c1b48d08a02f1acc36b50158b1e404e2e685b0a0231a4421a500f83b2136a806c3f50aad40262419009201701c40368472a013124424587d8a00f0c742e950059f4a12d2801c6e90b3140066e985c49fff0a9c32a86f30b2d3f8e035806f049e09242998fe29ffb1af43294ffb80d601b40b14e858af63a127fcc4c109ad3fde1bf845c9feb03ac0b14ff380e201b478a4ff180d601b40b04fef801200640f344fd89fa15e27f6c6e11fd7177c2ab46d98db21b827f4c6e10d7a13527f3c6c70a553f9612780a3012e0a727f1c009003207b27f0cf470a553f7e37085df0ab53f7620283c49fb7177c3704fd98af63ce2138c2710392081a7ebc03f01213f560e685789fa716ec7e8c579039a0b3a7e7c06704ae17fa7e6c1c3040d3f2e02681b70ba13f2613181791cc112c605d80c5155912ae25584b116c5077e10581b703bd3f1e2c485c49f8b03440bf80b29f8703447e0c18101653efe1f583609f7b09a414c47078e0e1b9a7ddc4c11bd13ee626d8fb79bce16627dac4c109b13ece1448df69f633cec2954faf8ab23eb62ef86ee9cf739ec22f4fab844e08627d4c027073601ea7d3c45b07013e9635886fe9f4701bc13980b29f4301140114f9f899e3e762c985788c6f095c148863704313dfe1f18f7e9f3714ac7ccc2df1f2f085c1644f958d421c4434f86c70a7a14a414fc5650b85090e12180cd01210a5e14f809d052d3e4e17382c89f23022c0b24f8f9ba6170a7c6c4bf09ad3e2e34786b69f131ac43884f878b9a16fa7c2c53d0b893e0e16f8e748feb15dc27447e98d361aac0d184b48f8f103c21047a78fd21e9c3e383f90b16122c714853d0fe93e061f685509eff0c9c1b14f7d8a6616fa7bdc4d50d661b2a7bcc57f0dc13d867b083ac9eef0ec41ff4f758dc2177c2ae4f73890e3dc623b84b49edf1ba473e4465892211927b6c40f084d3dae73e86eb0af6175a7b4c40f0682109a7b3cf610a593d9637086c70a5d14b629e852c9ec70b7c1654f618d821a027afc6ab09653d7609784709eb713340114f59890e11827abc0fb084d3d5626684cb00453cd623f8f349ea7103c2374f51825e3d3e20784709e9b01a4033852c9e970a241184f4985aa16fa7a3c6c70dc13d1616f82f29e870b4c2df4f41838a088a79fc06900c63cda79ec06900ce3cba79dc6eb0d953ce674185969e6f0fdc1d54f3580ca018c0ce814a9e673a3c34e8f318dd6165a797c4c10a5d3cb6342861c9e5701ac06580b29e53002c0f34f278b7a0f025a3c03f011d2cce02081ec964f2d1c593826716653b160c080d31d893c962ff865905c92d1e12e825b168d15361f0854c9e4714d41e34f21813e02742a74f1f817a00cc1d2807c9e3b02c4201430182fa0c040d84f1b8312042278cc0d505313c5e1ef849e894311442504f15881e11d2789ce5304863c3a788c32b065215e2308c06704c21842787c311061216fa786c3dd06c53c2e31581f89e13035414e4f0787a217da782c01d01f93c0e18385be9e030b5c16745fd80a217f277fc0d508053bf6180826d1d113bee0b881249df30c641a94ef78212007c7074ef587d20d8a779c3e906c13bc618f8eef87d2383a776c3a500f53bae2d685249dd31a8422e4ee7863e383a772c02106913ae621981049d6338840f34ead826e03f213dc27b0aa1398e70181ee9cbf17a402f4e198cce16da126c17f0351092612685bd0491091601e80cb048a05740464e1189ca07a2384c5b70cce0bca192c325064615e2123c03d048e0efc048470582e617da381c6ff0e031ac425946f584b2082405d8031045a1bd237ec6870dfd1bee06f81088c7318e42fc82e48deb018c72f46ed80c6398a0ffc04d03fd176e1ea85da8dcb030c75c46db80823862368c3cf1d591b360318eb08d870ddc708405f8092017a26cc57d09b10496032812483f301340fc407d80c601f2093c065024d01e60318078870701a41c14353809e0d4a1acc04f06b10d5e027835683fb01340fe4201809a08020fdc04d03f504160258104870301a41c0407b80c601ea1d4c3f707510aa62bf82a8854f15fc15342ab8afe0aaa152c57f0549086e033821a8b3315ec2cc459d8af6167226dc57d09b513562be84d489af) (ReplayFast.packedGroup 6 0x2fbc1a78bd500d2096410680c12132000430341eba09a16b41ca81eb17aa2f3684e834fa0ae0c361868f0283d702dc013805317a2011c0038013041a09641a786ed179a089427281eaa12302ac04c9090991b02ac04c8c8ca1130d04843836d175a2b3c77584a8a10f2eb4254908700aa3b5c5f65087883e12a281ec53f09ed346e053801119d30b5c09a4c4f8caa0aaa5d6d04d0952015420f8ac517b60db45ee4ac995922cdc1ba8d5895930dbc1b38b348957161c2cb44a984ca014c0288013095641345648bad09520f648448d33165e2d845748b1f019209641b28433169a1c6484b903d162617640db820903f112a602a805116a62d5457184a9214d2eb602a80512152346c5d68377189a350421690a0975b01548518d1b00a2004c6cd8d43189e0dcc6c3909719d22eb484350a980a6014400983d90f820da41b7836d1b1e347462a8d49212e05dc21980c1041a33bc38c81b721314286106874097d33eb473e4ac980aa2b248508be906ee2f9a850c36f06da2fc2564c05521422b2284ac30720ad1cf62198740895702ac04c84ab080a015439e909506de0db46ba50959ad20ddc6b350898f822da41b58b64895712ac1324da59b120dd46d2507b86d20dbc6c944aba12612aa3e0c36f212912ae82684ab20f634cc0288b0116c22ba425684330f8141ee028836d06de41ea255d04d00aa12ac69990891b3512ae241805500a22bf45aa84ab15c6429e21687c0a12b0db46db5093814e026418581b098bb044462e508384fa083467f507ba12632ca68cc011000e056c07e473d80aa2cdc59e836b167512665ac8367169d0d3e12c81b7045a1bb403e834f0be218ac0fd4265a12a099405580a709320db424f907a893302ac0538d19093e2d9a1acc2dd0eb9099684a82650156029c02a8d191b46126421042658e7a099402a801306b20fbc20f8d1b1a32420a5d6c0a7013201540d581b1026e056417786f517590d6639e8265015602642028358a14b15a41534d198e7a168485287ee86b3015402980131a322d4c20f8358a14b10fc3e0508396aa0d66851909706b233a268dc05500a6346c8418d1899d333a41bb8ce6a147367c1bb8da484cb099402a8ac90e7a4292132c0ab013209941b6909104ca1cf4826836906da428c5f250a580ba1d12851d0a320a62f32851c05317a20d66105874484cb1684699844f1599000e27a82651cc219cc1ac80030c0d4286566836b159532362028aca8e7b168464685a107f21cf40558099080a113c5b05065a0ca2c8284fc5250a461324277509d8152026429285330531426612c80470bfe17640fc4ba9814e02640298ca51a2e42340d5830b02b20bbc09b8d3b0dea2ea239ec73d212b1684227473d87f242541b7873d0b3a1bc435890990971426e25f84d4a13302ac04c8051080a424e0888c548e7b42541b7836921261cf41fc85a1015602640298013080a34746c7909719de082c3a6509789ca2cca84ac5a1191a0fe4055809900aa425a849d0932129425e2028d9aa12b168464680550b42113c6d250938b420da41b79093089e364a849c36f0e7a0fe40558099083e10146db473d87f202ac04c873d212310145fa508f8c9e0aaa39ec3f90156026402a873d080a2f9a39ec3f906d20dbc8268be50e7a1684292508d814e02640d8473d80a62f442d0834109ca2f34105874d0e7a167423e8e22a0f341346b3905b86d23572829c4e520a1301627085be978b01540288c05021a2f1271cc5830b85323622284390f9d318629a808b0791302e3748b038c9e0a923c0c6b90ec7077426d4755814e02640d890728e2f018c0348717156e0ee459c4737a1162cda2d0ce390e6e16842d6805300a20aea39bc0a7211a02640d88e3900a631845818c0b022204343c087631796107c39b87550556193c32f8c8d05f1302e63080a7211a02640d8905b0156029c028849f18152c0e053908d013206c40559053093e2c0a829cc61211a416a630c0a718c202ac24f90788f470144576475583a2076c0eb87a320a61d5282ec2d720b9311e1b98c46a0e70144839508d80a238e480985ad00a60b9c15a508b86da0dcc6ac50138b220afc809507980aa36a41b68b6c9c7338e405380990362422c699905b20f232e2845cd3318c241e402a8b6706da368a844c05500a20db46279087822232aa842c28b05f130462178c1099ff01540298b1b198b33141078cfea1070154029836b06ee2c6a24cc40f09314206104820b165d41fe7fe82a4a0fb0c6419a4d339a661f0422387989a6710f4220879e98c341e46308d3320f62bae02a805116ce2bac2178b569a6734cc3e0907d057e1e1c0538099034606c4581507d8e8201743cc4d3398c241e4699507b80a201540558099080a36d462b8d9d06de10bc3cc4d339aee16446be80551ad6014461e842f015216cc2e687871e121d041458d32a0f302ac053849ea0ef2cf40898adc98c302ac053849f18c141ce5db9073158a014483ac10b15b941ce0288afb176f41cc0888117176d41ce5e1810d1805413e0868c3898c3029c04c904f18c241b615f81b098c3413c2d68c61209a2d8a630d06d18c141c60888c9ea0df029c04c81b105b606aa836c111197d31860288c6097bf2cfc61e810d17bd3e3e7c786a8a0d714fc2e15061a0c216fa834c2f120cf199c38950658412))) (q (ReplayFast.packedGroup 6 0x2a46038c5906920c34602415781560264202836d02ae01440548c07077e0c342df415781560264202836d00a2029c04c8053015230a46038c5916fa414c84681ab0b5a2f3460e82ef026e1bd461840018002045c000801300a2055c555813f032204e407580ab013205943d7840515cd055e0098051153210dc1228003000241340548ae70f460fe42d68bcd0fde2b6c0ae81570e5605040b4ce830b3905763d1805100a62b5c00a80070692139456a82090e89055e0098051048a413457387a30b5a2f3456d83f901161d7414387448273004c00180ab013204e41988369080a181a09cd06f00a2004c0018001015602640fd8ad315c204e457384010c4a0e541d88aab15ca00bc09f83d5063a2dc42f6860f0cd20e042288d1b15a2036c0b481248273004c028805315ae09140018001079e1e8c1fc80c720a62b5401a81b7212a2b6c12c81ff1556055c0ae8ad105ba04e439541ff87f2000409f822d06b21eba0fdd06f00a203ac1b6904d03f505760ff809900a2011c00381570122023456883b902ba036c5728ad3063a05a42e941ff80a2019c0328ad9058a2b420fdd059180d02a6028860706d20db46244013800204340098717048a000c22785ad209a1c62009c00102161c5c12281fb0002004c0548001021a09140fd8717002641348298b1100a62c742d680a701320054003830d20de42340d585bf179a0bbc09b84e1165a1bd41a483bf157902a6055809900a6043457b8aff0c4a02a45568af9005e12c4200839506822eb20fdc013000204348268b6483c337542e140138002042c00183cf06da1c5c12281e100263b5c582401381320054003908d20de0c3400983490b7e13842998091157d004e17f830b00a6001c00985bf077e0edc298853515622afc55a8ab915763b7c2d6851f019209640ba8069155e13cc10481fe83c3000c38b800101b20914017834d002a001c00981e1211a41bc186830b0b7e07ec1a483950a6a3b7c77580bd06da014c5908b3116f22c5a0fdc0bd06da014c27084e716422d7c5988b1707362de20f0c36d002a001c58285ad061e0d2427081e103f50c3e1f78e2b061d0d3638b8003048a0db45dd87b706820d348378b050b5a0c3a1a6c5bf0b560c34187c36d0a4a2c12186c30f211907ee0038015069201cc58284e5179a2bd41298af9045a1d741f9875a83c3134c031836d00a641bc57b8b0509ca0c3457a8af9036e0964104822d03c2188c3138fcb069a07ea5ddc0ab002a0edc1c64bada0a22de457a430d861a0b025bcc1b704b2082477d840295c73e9425d47b787ea0fe43db4add843218ec7e740a9815216b4784909d06191d36106874c8e2f00040868001021e1c5a3aac6b10cc91c5e000810b1602091407580a7013206c417f805300a2108c2eac57505790916000800300a2091456e836d209a413a122c001021a09140018b3506ca413459d4245800203ac3aa80530002043458c904d16762de458681b71682091400a80070baa0d242708ae28bab000408683950e2e036407590730006029c04c8047035604dc57183bf076e2adc59c80bd00f60c742ea4b79800203ac3aa8007002a00040868b4109ca0d24009905f15c7014c00080eb20e601448378ae30b7d09160298001021a03ac83980a7013201440178037006a2adc59a8b0d048a091c2df81b115c70c1415a462581560264770405b860a3d0a001c0030002014402a805b03bf043461b405b97de00040018bbb21260154028904d1896414c5d6810d00b631346178c1b19fe310c0ef8b7915c634640a880db17f9077e028805500a6043461380290132011c031822d191a04dc0788ed903be314431283d11f9132360db8259191a3bee78585f09a33014402a8053184e09648268c4d008e2b8c0a88d1917fa184c032817107e2025268cc05100aa04dc0a88efb17f933fe17f908c994b0efc1a44c8d845a01e2625c10d00aa01446294bef80060004826810d17dd311e14482f897df01540288c4718992f160ae85be977700040018bbb01d62f125ddc001022e000a3d7c3f90e55055e04c800702ae1eba5d6d08300aa33fc5d4c20b19a12dc609f80b900f52b8e053809903551ebe16a808c8e7b13a4254c577084d000e02a8001166e01540288ae3014e02646998b55089e042c8368afc800302ac04c84050006000402a84a9166e2cd41b28b3a8953000400184a900aa2d6438ccb4f06ca2d92303c05115c20d94573434f8b3a09967d685568007000c1a7837300020992001c34f06e6000c02a84a9209a367a254ced70951100e116807c869f000c00084a900aa356402a8ed71b1107ae26484e88007000c1b68369000212a4028826503d60d3c0888ed718950d3e0538099209a2ea46528ce31a3206c4187906084cb015483c41eba09a2f92001c00106d20db4055809900a2000c2018c488007017439e8264800312a40558099210e000420f800303d60db42008bf483d7107c567400389522eb42d68001083e099484383d9086e02ac04c805300a2011c0f5836d08062eec5e8817708661c643e7859d00b61bbc0018fea83d712a4000841f210e09940288ac108661ebc055809908060fd456540018952107c844908704ca01440008433209a2eea000d08904ca421c1ec8bad0952014c0288c8d212241345dd8bd102ee07ac5b883b9077e) (q (ReplayFast.packedGroup 6 0x11e44cc50e780ba0482872c1c90591434e2bb857521a5438e04390e186860f2286fc0711e8e008c19083c902a6109a139c2cf059609cc11150dda1ba20ac23d8998a1bb11dc23f882895cb15ec57250db8b0607747e549c9938e272423c89de938f11dc23e89c6a1b3077444847338ade1cca86bc477100d43560758fca907320dc23b88389f931084213843701d6165c7e486e8a1a7081428d4f8d85ae3e347e250d185ae109c0a982cea19f0b7c16650a58af6175c7178421084e10dc07590a51e71101e2038596875b12041d647339c5e1acc154873309b1433619090cb80860d22572cf390bae15a457250c98ae61604740859703a230c22f9c5f300f9431e0eb88eea18b420c7da50c383b2229a1d6c6ff00ee187c34383ad029a1cce1988732a18326a423f8830a17f42fc42f847d10f542fe240847f149942ee8108a9090b342ec23e847f10b142f62408808a17729242408874a173164c1864825904a2614240882a904b11f423f8824a16f103c85ac0450082109a71fce3f1ec7048c7b150b38a8e408472a8fc6a163124485650af8b2215e25f7cbef044517762ee85989c47388c2ce4fb79f6e40a2856d0211caa42a2444c1dd03b6222281ed03d0b2d381e703902897df13345f750a38caa428a855c48719e142a62a385890b85429e2488a62a14715a415250a1842e094284ec0b10042088a84cc1230599425e065808ca06340c41525095842e3e4a849cf9305ce164415f906ca123122c2e1508986a210fc2cb86ef0d8a13da843c1911e893f2632781f11f920a9a603c4c30a8e301a7adc4f109d60d147ad50839ffa0aaa83dc5831e7141e60d18ae2a0e7164c15d506f85be39a2836c1c9056d41ae7cc85c4a0c315fc568475d85ae1d7281dc32d2075313e62785b6a0bf0b4c7c3429581aa0a5282cc2d305ce0b2a82bc19d0e11414e2e082f0a0a3105c09984709e7315fc79c504f891640121f1c32707c60e32826ce0709ad40d62609034a08f0cb40748e0b072541161d883db084210442078392a07b1ba434d8dcaa0670f6c20250038b1e146a7f5ca7b0876297a7e7c5a7089d3f2e61885969f9315b42974fc580e2373c210842306423e9607c80229f1b01c4190841f004604ac0b14f899bae2a0a7b7c58b092239a27b2cf8909653d861c983db07913d7e0cc883a9eb3112c5104ecb80e2108421183211d953d5e2458a5a9e8f0d0c7ab4f4385b23e1a79dc6cb0d6640a2781c4271df7038407e4eed8af615f44d64eeb888a10fc53347ab80021eaa770d09f09e120b62c3882c8eab1d5417c4edf8d363d7a76cc0eb054d393e31388b4802b00547274ec78ade0a9268dcd1b13513a0e36086d29cbf04a40b04e4f81560e4a3b2c32f07251b8e26185850dc6400a2b1c7650ac2158c297903308c51d9637c8f650d321d92303c5850c0e4082716cc5115ef2bdc3864dd78a7e393a6eac2b91b57060c07281349b4b034c2024c0b9816167268dc6c91341346628e84c9189107ae28e81ea99ff07c4662c6d50aad32962d68afa991b0fe42ab4c438922310a628c58920d53136260862698973e342ac820909f131262c7851498870d446d54c379c5e0aaa618d08f0dd130a634c86a89837003c0f64c09815a06c2383c7070b2d301e1a884f697fb14f40f04bef838a13ba5e6ce0f0a352eee29e8e4e975b01141e44ba99cea26525bec52d0a7a2de6363870f0b892dc61a28b2183ca13ba57bc6eb1cf92b9671782a695c314fc7e34ad983a20aaa568c6831edd2afe442888110d2122c29f81e0957b14b479d8e40957309a414e4ab189162652556cf3b0a592aae4be89af132a0fe46d04a99838a07b2516c56f054d20b621d8f389023030c72f461182e218423f7c589207919f618d867c8bb701347e444038186176a180c0d1060100c601884028f8341ec6d246c98a7a1b223dbc0bd1dd909b61368fc488cb102c23247af88ee3d623d1c57b1bad06ce23b81b2848b0f34122415d830e05723bcc02f16e11da607290468d9b02dc36647658ad6118a3aec12f059d1d6e04e809f044600841c6474587ee12ca399c0eb084d1cae03487cb1b961f7a38ccf470a591bd62bf85b68c4f076c26b46238c46189c37a876500d2018c29985350ef21df43b483331ec23cf237ac6f50ee91c5e2418f508deb1d941fc847d0ed214c43bc877d1e7a07c436a86c38a7a155a313c751050e1cca312c58b0b85188e3be853d0c461d44034806300ce08c431e86c10a59188e29987790efa3cf40f886d50ab1183e0ec8f8c8c0f3cec2cb454b8aba3eb42ce454987ce154a100c1bb0401139e2488ec6896314fc29e8a2c87e7164c264851486b30d645b286c316d10d663e090a2869b136c187d0170ab107e60db826303f10c362bc832505ff134401141e18b060782122c31b072e0e020ffc505208907260e48e2c83f733141068ba882bb0f94235849c827304e40ae881103b6206a0aec1d703b220b209cc7fb101607743fe40138a9202c42a54003807e0232000c0510006004c000813906de0db48268c5482af045c604413980a22ba41b5904d15cd02a608c8ad28003014400982450006029c04c8053002a001c09c800102ae2b5c569904d061a42340d580a905de0c2c09b87a315b6414c56a85bf0dea13846528aaa82af01440558099002a001c1b681570802) (ReplayFast.packedGroup 6 0x122c434414d80ea103c7a88471069a05341e54781891639120a6c40f08421e042988437084e03ac091857f0bae1bfc35d861f0d622afc0a6807307920fbc259848b12860fbc207842701d615fc2eb8e2f1eea08b41554abf8a62109c4428f0303d6213c81c888110d212f43f5c3510fdd1e06298847f110a07ac427888110d20fe4343c5890a7e122c71443cb8246103c2bf837d12aa2a4c1d685310682289478181eb216e2a3c0098f7f14ce14fc1a88ced03ae23ca1a6c0751ea2103c1a68c0b07960cc4343847f20c11a1e40e887d0f02213a1e5c42708420f2c21b80eb0b2a436a306c1dd08c7160c581434d80ea3d442078471024641442bf837d069a0eb42318331070a05a41d48445140d118e03a8f5120a2103c2388123069a0df42bf83ad214a0e1623f847d10b90d360388389069a103c1a08421086e109c0758385079711fc8524385868214c42ca8abf09923f4a1a6c40f0682108421b842701d614c43f58583069a008c01d9039079213241f78a8f0b3214fc132434d868214c42668fd280eb0df41c28075069a0e3c1c883db0042003c0f783cb2216118c4a68a7f148a297c0ee83f7091633c2231c57f20f6102c5368943215628ea1e5c57f1dd229ea1a6c3cb07720d0c1db849b06620e1403a837d069a118c306894d14fe287452f81dd07f2122c21c8e091b7636d488485a7207d183623b857f20f6175c2b5840b0d6629b44a181dd09b1118e4b08a95150e077423b8e08869b0c841c983e70662005470e807114f625545498a8b03ba382423d887905ae3e347c3801d13da0a241a6853f151e434c85c43cb870a01d42bf83cb08c6109c21084370c1a2a1c4a68a7f03ba297c50e848b0b160fe4714853f1506163c343910910e21bde0cc90048d0f3d1c07c8f9f002a01c41c9802307b6380c678460d886e121c2bf837d08ee1bfc83d86b1081612cc1fc8a1288c70df420883930162027c2318a87129a29fc52f81dd0916424c14d89e5051207a466a4463881215fc23b907a87970e14549846314f63874533849107960e4c19790ae879702c404f83db0795118e1c28a9314f63874208839314ce02c404f83db09220f2e849895513da0a6c1448d3f1a9635141b28a2480eb01d41a083ab86420e4203ace1d06fa310c231838f072202c41e583db07ce0084885857f00ea2a1c68c86f680eb088c2bf86f91ba61a646e580751a3229c42438c5080eb1bfc34386f90d3225843fb8a5707ee121c81287af075634a42b3840d00ea01dc3088e6888c7310c30685310afe118c54381eb0def2a0c37c85890a7e374c37b85c288c71834231842701d615fc37c86990bae38bc1be8a2d2049118e29880151c3a01c41be84090aea15dc20884ef09d20e4c058809f07b60f9c5f783c9007a02346e7904105ae070c71082c90a36048c0a982df08c610a435085a70e222b8454b460d8a62387423b9109150e0b5c81f81eb1506004c29f90c903d62a0c2bb84e914be169c3068a1c988715fc1be8a7b1526310c774ca4b08f2299c20586ff09223ba2621c53103d62a3c53d8e1d002614fc62150c98842438c7c4c5a709d1310e0f58a8f14ce310c5124e43888a28a23c0c4450f0216721c2ce43070a3e22855c1dd07ee42aa83dc6ff0d4240927f5c94d14fe077452f858716053e267c483311fd611dc830d10120f53fae4a690d114fd3e267c48427084203ac21b8feb08ee2b927f5c94d14fe077471e4f89a0c211dc8848feb21ed0e167218385219214c41a082d31f12109c21080eb086e3f4c871c341084e14c400a84cd065e09cc1c980e1015e0f6c86f81349f1314c41a082d3002a3874038837d081215d42bb841109de0e4c70f80b1015e0f6c1f381231ba22fbc1e490e302a60b246e7842905be070c21b851b0b3a1ba47c4869b08ee118a1c2ce43070a43261c8910b065a0c848524fd39fa613ba1c2c53106820e141c9832d065e109c21084ef01d610dc7e9c1d118610e161a0853107b60f241c2809f002a01c48878427084203ac01d84372192410404680f902a63f4c011510f868214c41ed83c9013e16542bb910f09dd390e7218c0a960739f46f486e90ada2c0a605c9551516077471e80eb21a20cc460550d183ba3ee43b1856920fd302e214843714ce302c2c3856d1bd1390e72190d1071e0e44058802104463e4a868c53121a20e4c010800f065e079c74050d18a620d040588bef1f25390e53d8e430722292c196832108f24292721c95513da0a2472183ef208a10dc2a54e43868214c453d8595079243441c9832d065e4294277847b221e390c43c50d1868214c42ca80b1013e2fbc8878e810aee429423d90d110f1443e01e85cf208144360758437186330c42ce510b88fa11dc522510988fe11dc43850f78b0610441c980af082615d423b8a5f0b2e1b9c87b8f839ba63e0a3c0c7810dd12f2641f887910d206b424581a31792321485b80fca20f11fc2bf86ff0c3e4416078847f220706640a443ad949621e41d68954a20310ec2228a12a1b721f440e90db11093d5e2438f56a1ff11f423b8a40a1fb07740ed8892a1f7122c85650f9a1f211e423b8a4ca1f329f423e8a46a1ef0b5c16490f5839240ba879c59309a215e2878ca8108ee2a32877c1dd03b6226a876c491090e29a2875d0eb14fa11ec43d50eb88ee11fc43950e9930a)))) (q (q (ReplayFast.packedGroup 6 0x16dc32a856f1bb6048c16b8da70322057c07582a7059615a48374abd85ae14c471583c707de12cc21b8421085215dc0a98e1f1d011f7613287dd157a160c2bf8c730a7a307471c870b0e1a1a0c375847d0b2e31f621d8a32983b122c2bf8a3308fa3072639c57f2216307622481688fbb005413285950a621d8c71583c70b9e0fbc55e87dd0b0633b23eec0870a621f741104abd85ae121c2c185990dd21b9c327869b1ba6171c16f856f073a376a2b7c4090ade307222ac48b13a50e7609182ca84cb335422a853d073a0d0451f8a1707ea099455e4bab8aea10642d7439d8a7a0e7455eca7d0c4a424c4ef4625928e0a2452c858b069a0b7c1d0d0690b890e764a3853d0afe339c4ef839d0dc21b1c82c8f93025204ac10b81c90a561f54261859314f10e7600a89470a7a189467389c9147e14f482c8f93025204ac10b81c90faa15d42c98421084e004c53c843702a62af41d0839d17551f56173902e8c4b1f543ec85311c560f1c1f78073010e115c74081d10aae1b5431f8235050e239222bc577099a132c7d2842688ab11541a08cd519e215fc16b853d0c4a14f41a0845688ab3354678801508aa15fc16b853d18e6189637086f90d8e374c34c8c7d146a12443124c7d8a7a0dfc6f583a90a52085c16f856b059a048c6ee4c738a7a115e23c90f9146a124422b90931391115e51a858b0b861c4c3338933051201d417844558afe38ac29883c7019e2fbc1f787630a7a11540a98d2908ae162c534445588aa3fb25f7c3e10809115e8768e28844301ac82c8f9302a62fbc21382211b9d115622b8db308aa31ca22bc45308ae31f2694c429084e169c3fa4cf185ae14f42bf8ad11cfa1e8c7cc8cf097930dfc23c87190dc21be410b86c71ba62f241644cf18a7a1ba437381f11ba614b42298e3899db166437785df0d85339e1448ce19f5e39f266ac0150afe255453d8cd5152633841a08a4b144a11e41fa86e10bbe37346734ce18afe3384673d09313d93386533858b0922255416b8ce1149611e4672c0751cd1338614485311c560f1c0f583ef00e62a3c29f855b0daa1b4c31f8dd304623e645704cd58afe33541a08ce099ab33942bf8cd519c133962ca857f0b9e1d8c670ca4b08f22b4256cc0eb15b133562c185311c560f1c2cc83ef0dde177c5ce8a8f09923a0474a8f92973b14fc2ab49e3840a252e28c851702bb0fac707401585ae00541f2815d093a24960c682ca84cb099473e47638a6240fa03ac2df0699005603a837d1ea238743b18015124a05341c783e71a321b2449d90fb1295249600a87631ea201d44f1894f0a7a39f437785df0aae0fe449249e386fa1b2200ac763002a01d20a6c2d70a620d045ce85bf09d2169c822842108520f240a9814c853711dc14d43ad844e156214dc6f90d321b8436384870f5e4094091856b0ace14bc7348217219d00567a8857f06fa005414d834d05be0bac75589e30dc21be436383ac93c711dc70e8d1906fa42cc52e89e3091614f414482971aa50a6e00a82d70afe0df42e785bf0a620e3c1c880b100420cb419782231f3e15e4164858105be0a6c8598e69090e3b0a3b1cf5100ea00543b14c7f881612447ca845c988712442e14c1d9db2109a60cce0303cd00567c98015071e42741c84b9d8aee438a00ac3410a62005482c8f9302562fbc04e80b104420e4c196840521bd1d8e7a882d706fa1d8c4a38c19072224cc196832f08f242bc5ce4c198a620d042df85cf03d624f485889528ec715fc3b186e10d8e3d4437c8dd305ae2e741be834d17930b7c1d44b9d8afe1b84363837d0b9e16fc2988391065a0c848528f9f21751d8e7a882d706fa0a6c3b182891ea238745ce834d8b220b5c1a64b9d86fa0b7c17582f11d56197c32e8d1903e2374c8108a65160714f42c585c4903b0b5c320866105e20be416f81910592059410b807304611d8e4ef89c913aa14c41a0849103d642b44f543cb986e19021d6cdd3075314f429485650b890a6e00a837d0b9e16fc29890f9071e0e444e485830162027c1f38021001e0cb4190853d0512024414d8fc5084e3f245ce843701d608ac7e542a98afe175c3708e2f0c860aa411980731fe90e16341865f05f10d3616582c9025204ac87a414d8aee0cb470f83910a6213ba03ac0751ea2103c23881230afe0df41a6814d075a0e1419883cb220e0ea442e43cb86620edc883881d110a21f442783f90ec61ae436a8dcd20be20fa1c2c3ad00ea3d442078471024615fc213842101d60e1403a840f075a11c4091910707952afe7c982e720d90f2e03a840f084e03ac1d6814d069a11c48288f51103a221443e8f0303ba213c85b886917920fe424582d319e20ecc7c343ad829a0d3403a8f51081e11c4091857f06fa25545498a8b10f20eb40ee83cb06621d8c35f865507c703c415543cb881e28941c38f5110f211c40989051084e3c0c85b803b14ce2fac08483e307660f2c6788ce506e62c521e5c3cb157e0dcc1b28b0e957f30742198ce687c70f2420280d501a60f8c82f89ec87c70a240cb8c7e879733842198c18829b0d3403a8f51081e11c42bf837d07960534198834106420f8c1c683ff07ce0ea452b8a071a320fe451d8da114a5053603a8f51081e11c41a683cb024615fc213842101d605341c2c3850dfe187c3589103070a10dc42e83f70966) (q (ReplayFast.packedGroup 6 0x14f423b8e40855307741544455890e3b42119c48708a907362c881cd1ec203ac16b909d092e00547e8841b05960b7c16781c91c3e42c47ab865108ee27844a48a1907f241ea0e6c2d704e60b3c0e68233215d0f2e5bc90ba8467005484e849705ae0b2c16f8f6104e6008420d857d0aea10742b787dd01d60b3c10b8e1f205a16e46a5807304660f2c67a87130cce38ca3eec01301ee08845d4853d1b8515be7b080eb05ae0b2c16f8273059e07340e482170042387c84e8497216242e404f80af0362058403982330ade14f43ee90ba8adf24b44a683f90add42ee260852a8fbb1b2c3638e2f0e1e1f741534cf5922a222448889170872124467a50b99d522f32858c29701ee08845b38d4f19ea347c105889d0512221a328c57f1cd215a432850ab898242925d4c99f175211dc2f143cb9cea2b844a0423383ba0f2c11950a58a7a14aa7e8cfd104e54276207812f05ae31cc7ae50998ab6199c25782f4a0ff077483f8ff89d833b042ae507b8512373483cd04105e141be1f783c29fcf1b842608fe6a0db04bc78a46238b0e188a830c3f7139d41062ef86629e67161c799502f80ba2d82812c28b122139261be8e48916b0a2414388b4a00b15647efc6d51fbe1b4a7fdc2870ab1152e143854a9feb14f46704ff186fa0cc41e04fdf83e2374c2514fdd85121b627e9c2891fbd3f2634c845e9f8b068c8024fb1891631427d2c28b11213e6e0e48f8d855a0b22040c08108e93e262c48a109e070a242ac4ed99db2246414588929db30a2414388b69d871b5436981f11ba6170c2e485651f353ace29e8e418d063aca6dec3e5071934a65ce8fad1c81346e0d182f898ff160c2438a828123057c0b180cb012131f62648f9c97673ec42cc4aab8a62003c04383451a9508be143822e8fbb15a42e2476380d601c404b80a51fb9188e261853b211118162e78762875f01b400c8272806f042415a4015806e0d0416b860507fe188c1a3833f002a125c63f82210c06168407b8db50832107c7fd8e1d075e16946bb4605806e1814311c40f1ea204bc23a83e50fb9181600a80370682346a301c3f707f225c22e8c9a10876263222bc0f9084d0536261853b0a5500de16b8c7d006d02061f2849e806f3b0c040801518fe00dc07bc447087a25ca01bc0151d86020463f8221092e0ffc01b842101ee34a46dd83f9029903de1ff8c7f0a3a16b40098457002626241fb89af0a7e35ea01bcec301020b5c1ff801518fe125c26985750aee10442098391155613a427685b90c46387c09481091a5205341fc80011b5e364462c8037083616ba01bc04b063604dc7fd8bf5006e036407b86030c0a174433681b50672373c1cf803d176534a64c4899f132a0fdc2428dba95570ffc63f851d00260d7c5558457829a0fe429e8dbd0443122c243898c829b3ac44b88973044225d2040c5310ec605346948e2b078e03ec76c8081084210142d380ab08ae13a263fc999131e26144d390e906fe31fa761c0151d86346e68d8f871e0615ec87481689f0f1124221898e9ec30b5c6a982cb02fe057a68dc9b31342262c1bf8d1a9e073ac4774c57b02d13b0e7618ed91dbf113c2104ed98a620b5c2bb84111d02387c0a98d4a9d87113c2144eb188fa11dc4c14eab887a2982710c097014206c47f84e1d85ae008c704c12b04e537ae221844b141936ce4a78e8f1289368626681ce8e8b11f43a244578a62132c22b806b1a9519462bf86509aa7057c0b180cb036108861fb837f0441352e7b083c69a7f033c202495592aa27b4678c28905e133b6134822299cf1be434c8ddc802b0b5c00a8c7d881e3d440978c7388ea0f94492849e945b0fdc23e87028fbb0d04380c3210719005624b801485370dfc14d43af899a15e2132c37f0d9108862428edf1b95005600a834104ca15fc11083af07fe1c043ee847d0dc21be42ef8dd3145a30762458abd8b162a0e29e85c2945b14f46468a0a8fbb0d0452389ff0a7a0fe4519848b087236f46da8013083213242c785788e0315fc243847705ae1b8437c86c71ba61a646734687888e41e21d7c015068209942bf910b075e291450e83f714be1bfc24584390e010ebe198857f05ae121c2db86f90dfe195434c86b10d0e0fdc1d78da700e606440b08165024603ac516845e8d0f0d0450383f9096610e451d4221802a0d041328c7304421f7434347e38a7a38e23eec4490afe11f40b4468798fa27fc29e83f9069d128e26185471f363f1a110c4770afe0b5c14d837f02d210ec22289fc802b2af43ee82650afe0054110853d0946122c2c585c30e161c3c34185df08fa1a1c2ad83f913fd1a1e23e8931050e2342251c57f044214f4519893b08fa0fdc37085df0ab60a1c46d4221950e442c52286f90dfe0fdc52f8dd30d62122c62884b3150610dc28e858f03d616e42d74015802a0b5c2988763078e01ac04384a30442168460e42218b9e1f8c11044a38afe00542988e2b07de1a1c29e848b1fda00547158531078e02045f7808700d61d8c25184a714c234a43df8e5308ae3e2465e4c1d88ae34a474081531d611a1e54381eb14be1a1c5414abd84ca005424384770afe0b5c37086f90dfe1b1c6e986990d622af460e8ce78a7a170c2e4856519ab159c16f852b1bb6085c84c45b58a3a16d260ec56f07f20fdc503456f88ee15fc37c8699090e) (ReplayFast.packedGroup 6 0x5a449884c102d2133c84e8e091f26416410b81c902521f542c08593055224f44a389530922151c56e85c28553133c3128f930392382482c81290faa15d410b81dd098214f429582a90d95133e3128169099e24c603a8a93002a302a40ec47919cd133e40e862502d213042c18ec9112620742c1862503ba3eea17fc4cf05fd20760b48075213a29f4312895703ba27bc2be8a69081643b42c58def149a14f41448a830b850e7620586ff1ede1a8416f839d08bd1cce2c986911ba6102c24884350b8e03fc831429b89220a6a312c6251f0e1cca312c169134e1ccc0b4890b131e161c312476f8676109a399c16900ea26a2383caf70fc50a6e37486e70d36374c71f845e82d30a6c2248168875f160c3834169875e0a6c2be847702d1174612d80c90c8d0ebe14d83af0b064274399894d09821742399c3af03ba118c14d45d19d9222421d7c29b05ae0ebc2be8075213a1dbc2e8899f044226340b48eb10e663d1c40e86e71ba642a44ce8f9f21e6387240ec59b13191cce2c184090aea3cc43868e7505be0b240e482bd0b2e03fc80886e68c9b0a246e684af05f10aa63598e2f05560a94075856d16f2109a14dc29b08ee114403a857d05ae19342eb86f90d32121c52f82170552048c6d98ddb03ba10242b58732855315f4341870b05ae0b2c16f8f6f0b8e25142b482a88c9b15f4498899685370a6c03a8e09213a2a1c53084c1091641640948f93042e07243ea8593150a151c56e90a88537005403a829b025e2a1c4f384971342253c0ee881d025e298424589a105ae03ac07d814f05563aac329864d034632e43638dd3190a106c25181ef21e62a1214dc07505ae0b2c167909d05be085c5438a6109160a6a672c43b1e65207603a8a87129e279c4768285103a1acc7fc4bc9808a398a56ece550a55272633485ec938f3cec85d434d869a16724aac25715b918964e386248e2715f40b446258b2e0d366f38ff880eb424c03a80150c4a27a484e834d14ed172e80086d2869b189403a8015151614f44a8828914c60d34248858b05be41a42e54625a1261892352c05d0429189603a8625213a29ec533858b09220d3416f85c70e26199c4aa4495812a1a9424a49c783ba430a499d0e5056d1fa6145830f1ff1189684986248d27162c20584911cf6171a312d09d0afa01d416b87e9069a0b7c4e48bc921d2189423c8933146a07742c5840b0922171c385870d0e26193c3498667138d18963f4909d00ea0d3416f857d139201d429e8624979315f437c8dd319ca3dbc5e48a34939327246e14b03894629e23f4c075213a13041a682df1c9e1fa470f8b031cd224f42c584910b8e1c2c35c86271125271e17982ab138e042c21a4e6983ba0a2429e8a830b921714229856920620ea2581c90b16060a248344e0985ae007470447e99232277c4ea896903ba162c24887e89c9f15f46e18e1f1ede24f42be8fb296072c0c4c74e1f9332251c67281dd051214f45414dc393be3dbc4ea4a8389821c2c38786b90c7e07c42ef8fb5046a14a4541855a99cb2c0c52c4cd5892228d25d4c8d308f2239203ad09300e9250e0ed90d8853714f414d47e98a7a170c14fce671ff10a6e85d8e550b91073614f852a80eb427400a81cd00ea43fc5d48f5712860a6c2bf826513550a6e16b868305361c2c3f48a6c928728dc4c3858b12852ea652d8f570b16266c4a1c57f19c924c623b86f90d321a0c3858e751ec63a3a03ac1cd213a250c498807494bf121c23b82c9059e0b7c0918e690acf159c6ed4931890e11dc2be82d719aa1a0c385893107ee068c6d349318fd228ea03ad09d039a250c03a847d22163ac45198931098214f40ee858b09160a242e1870b0e1e1ae431f81f10bbe3ed411a85290ab632345d440758afa01d422a893b0ca2253203ac57d0d061c2c6e1853d14be122c03a4dc38d061c2c7e983f700ea122c519494385ae250a4e3c1190555250e4e3857d0466250c2be8cd513b6418434186ab096610e44e04ae387ee2b8a66ac4770afa1a0c37c870b0d321b0424384c10a7a172466a85c2975300cc33e4abd851615622b7c68305eb197c62341cd85ea005484e81cd024615bc5d48477002a3d5c6e18a6d132214f42bf8683069a1c2c55e4dc388ee162c74786a10e221bfc2e1857f0a7a26aa5d4c0151eae0b5c4a48a7f14b6266c144853d0b1615fc2e1834d0e161c4c76182df21321a0a2b7c96b0afe15ba5bcc33109b101d63f48a5f0a7a01d255ec2df0b912a0e039833106fa41ba4a1c5e315790bd60e68123213a0bd45418455128611dc49d894d034610f42c584c10a7a170c38587110d7207c4358852909720fe481484d7007219f24a1c45517522de44a181a30a7a01d438886b103660fe4491407580ea17225d4c455127625340d1843d0b1614f47c784b4950724545bc891685eb15f40e68123213a2a0c6e1847705122ea470f8a5f0a7a068c1a682df0b92419c17a4e1f8512068c17c865d1f060d325d4c28908ee122c2528a5f0a7a156c36f86671751370e144868319eb197c68d4ba98512346a541c233150611dc4f28abd09821c2c35c8e4f12cd2a0e119857d0d061be43858699157a2de46ed89db0ace2a0a55ec9d3157a27925bcce8f0d421c443f4c0751ce91f7621e84771d1e12143f446518a7a162c720456f9eae27cc4eb89e10b16))) (q (q (ReplayFast.packedGroup 6 0x20f233ac4c91cf118e66a9817d02bd1856570828b20d118260d18199106918061908dbc891f150c24785c28bf712147b841ef808a07ba2e8c5850a8e170a197c57708e211d41978dbc8b4314f44168ff889eb0b7c36a901a89130fd41998557202e1352203cf8505be40421c0c17907a23c921a9c3d102f2174218ec3f517390a8623d8682838315ec2408ad082df14f42c1857b098639f43d18af719c23f2437486ef02f20a2c140828d03e21b142ef8f4d204214ac27b8b9d07ae013c18e8601020a19fc3718ad108b20e641c04105838218e410c40f381920f4432340dd89821af4363903109ad02ae67f8528814f011457440998afa3f9a02ac4f51ad9014610e8014808f05ec03680d31cb500de02485fa80230f5418e8352800f044460f40018002113c3cf87990b41000600880010156029c24f800700a2316c5b3810d17ed0046847879f006e10f40008010806f000405580a7093e00dc008c0110f9d00de3cf805500a2122c5758c5b021a2efa008c5a1000f38ec3df400180021e7c01b87bf0b42001c3e7805300a2418c22483ae800f00dc3df80ab014e127c00380ab014e127c57585a10f3e02640298051002210f468f8c5b022232e40d8830b0e9a353a008c05500a230f46be842f1ad5001e00880071d5a004400380fd0f3e10ec0288c5b15d604443cf843b00a6347c0288c5b014e026465c81b1029e0bbc63c816f01ba011c0938615075e196413182e4808f10ec2c58477080d00de05580a7093e103c00880071eba03f2000c5910002423c3d540018f8a000483780ab014e127c2d080370f3e02640d881a30582327a01bc79f0f26011c2d040018f8a000401b879f008f122c3c34001806e1efc01b80010f3e06743cf84830916011a000c575006e120c3cf876d0b02165c37486190e2a1f140009060808f15d47ae872480031e7c2c085970de6199c17c828b000212243a040018f3e165c379866705f20a3c14584a505e6096c0bc800100aa014c0288047012a18042ff86090cea17640798fff1f960a840fc848b1a5204141ab8c2681e7011c0bc85f70bca025430480f302f20154028805f211a2b4c57e80d91d7141862c08f388e2b3cd438a476d806e1e7c245876c9d2f30f48388b3e806f029c3e2859500a600441d782df006d34ce09787db85ae0b2a3e2cd3320ea02ac053849f20de1e7c83085950fb6113c3e247db8b260ebc0f0826705de160474b853f0fb53a5e2cd86f10d62391437386910816339421a81011d2d1f1602a80531a3e368c83585930f89423e224879ea0eb02ac053849f0aea41842ca8011000e3d7407e844f08451c567ae8714a0df1e643cf506b89ea07823dfc79f0916121c3df479980021e62830c79f00021eac2d0879989161e6282ac53f1b01042e086810b160940c685d81d1042e092a808c27d0625312e25f870b0e1a1c3c35c86bb0bbe312a800c533095213ba7e4c28719c11e7e000879e9f87022c7914b718a6a2dc2740c5311d0100c605d80309e7f11f479f4f338a663cca776c57f1dd93eee2be86829f6b11e42eb4f8f83a2085c1244f8384de3f0a7bac06b00e20f1a7b7c7c116d13d8e036806f1e013ac675890e89eb3132c19f84e89e77110c225879c8a33164c28c4be397c6008a799c4cd03c613aa798c0e302c5302604e8c089e53008c09582ca976f2edc57d90751589348e1a083c899970cfc2088426978f01b403782ce973316ec0b24ae980e22ba25c4cb891a462e641158cd297132e24113822d17252e265c4822919951ede01987b6977b00747944ae98642008a0abc157178e2b340888bbc82af3c6c0ab8ae89e37042c0868b009da30cb41c54ec985763c6c15b4ec7881e3b7a761d0ed14c2122c53e4eab967a34c41068d0e9cf709dc1034e0b87120f026a0cb2d1a760da46a04d579aae35f42e08d7e825b105c0968e0b1cd336f423a4e0b88de11c41c6812d1c152f8e07c812b1ec12d165a28be29cab15d44a54dc39b862c3482a8cc29bd711246f5421183ae0842727c2bb1c53039c2bc4dc39c52370a200c3df0801390e576843316b133166628d529c7f120c2374e29841e082458c4e1f968234d470ec20d1a2530fe6508b41022230fa704cdcf004603e42114c4581160f125a2cb451889379e14588a6968b04345a24ddb8916121c46d4dc399fa41545924db38b220ada673c0e30af133160c0815e990b0a2c63fc3f51ee9305e03f81609817423c36a4037858200da5fec3f907ee27fa5bcc28b0db12bde57b8e3895bb14f471443b3876616fa4cec21713392a0e6988d750aaa35fa52fce0f13df104419d8420933b0df42974957898214a24a9cb0d182e0444640493d8b26145a498c53d1f5e1672416c6b919891cce32a8ec68c4b048c267cfc90df10aa633d868a82d3162c248840b1cf6170a03ad06b2175005600a807502d20aa45468f59002a05a403a82a9151a160c84e8a7705ae298c2cb86e90dce374c54581f109462a242c184910b8e0b7c16481c90e650aa60b48075002a0aa454a8e43099e11dc84e8a7e899f00540b482a914da005403a816905522a542c38f3913550aa60b4909d002a133c23b82a914b610ec7ab8bfc899f4274154857b02d20054341870b073a31fc52d439d8af620b2154c16900ea00544d6857f05ae427454090f1090e0e7453741698c4a) (ReplayFast.packedGroup 6 0x14fc7f6456b8af6395a21ac53f0b950dee23f85d6862b155417c41278136127a080c97d132a269c21e849707f204044d9844f0b36391c37486ef0dce1bc423e86b90cee1a4435889890972103c3e38bf7066226ac1bd84d5022215ac21a410192fa269c1fc8101024e127c1ef897d1156017459d85ad16c9049e4be89a707f2026c0c0818d1bfa049c65b85ad1935049e4d381a3033225b441785cd057e0b6c18a410192fa269c1fc843d092e11443bd877d205e127c04d81670302062c0c386571bfa32cc62a8c751b7206840cc8101024e150c2a2862ca05f25f44d383f9087a0f7c81788aaa22f08140e751159f7626aa2e3d0670b8d3ebe7d78598a227132474051118a7e1e8a887c4811d09442e220897ca2130a2c76050b98bbe42e42ae51078a6a3d2285cc28b1155366e85c8d9aa207147480950ff8a7a14fc54b4de38986151c27c4c1380ee12046f18234861f0a1c187409185ae04bc048482d8a7a20b481445cb8b96155a5b9cc1316e62dd281ac479206943f606881b08def11fc37b508383b6420c31350fb88fe205213bc2b9057609dc0e550f9991230940888b189d7f0a2c75f50f789c2148287ac19d1d8130ae0ed8c2a866b00cc19a85f58bea01ea615c57f0dc216dc35e8655185543a60ee90e58d72193c615cd0309ad12ae21d84aa8e0711dc21c8702982701cc5b98c13045a30aa871cf111c1d06be04e81ae87170f6c1c54fa787ae3e9a803c041007a058a2a9c069200d09ee2a9827b059143860708134a1bf03840bd8134811f032c01d808ea1b73c441af4d2f87ea3b0226cc1db09b20aaa307cb251a5e0dcc695430f8a7e0c3c30750d99eaa13b2869c3f70aad40ae35c864f2056135a6fbc57f1bed434647584c111cd433e82c8f9305ce039413882bc9ffb0d0c21344d99ffa136283cc4810bad3f0683c855899d307246704b9b99d20b225cac01f001e03f25c5c07107ca3f02115c22b17362e2c1138b94862716e42de8312a19330e45ee810d1675431e2ba82b889f70d4427d50c3a18642c429150c38b2641c285ccb4d06e62d52858c59120e31da415c503586fe3e54230405380a641c23dfc7bf206942a629d8556854715b425e83411d020a8c21350998a6613ba14dc40b0535424e198837d1f85423e2278bf6a11b063424f50778a6a005283ac0cf0119311629a8c449a4b15cc15b4ccd87a205e42fb422b999a34941158cd6999b08b41148ccc9e0f031c783507183863e82837c4f306ad41ae0168373208941a61b690448397072c10341ff863e07fa392c50b0e49144e28785130af1419682481c905a1418e05783609df30d9477c4327864e07fa830c0af0136101282bc329084d00de06180368bfb03442fe4383879a0c6c1c14fa1864a3e82822c0c300bd363e16b816489fb140c27e4b4da08a2d341b68d8ea08b0d941b48b60a06b327457d811518052ed608a811b023a2ed25bbc2d520692dce5b9822b044e2dda5b9cb730452305281ace17030a0b223ffd035034606643ff5035916e065c4044f89840e0af27bac89d111222e23aac58b1f1112d60d1875509692b8e23e8ae28f7714c43dd41498dfe187c0a44ae581e22b923ddc3411ee91ed681a87bb08ee1ed281ac47908fa1f6231bc0c90c6d1c0e2428702a06316ec710501b80d601bc2dc85bb04a1405e2be9034a02311fc82b500787aa401a55ac19d07092ace037806d1c2d2abe5599011155e089c55a5011845208ac5854fff814a028424f4b0980de01b45844b2380de01b416a82cc96130b4c1664ab395662c241168b229fef0294051854e9eb714c47ad4fe78a7a3f227e5c53109d112a61a084a91d013e0e24086829ee316442e74ee581060b5429a825104a6087c06a90e100453aee1e483c506620df47bd4839907211fc23d89de9d730b5475c821f05913ae6011813305953ab6097879300b60b2a590c533068e2c8273cc4cd03c63a0272dc5331e920d040458c611f86411472d8d4b1f9e3d6272dc34118c23f0c1ed808b05aa3d440978ed502c1395e23f86829c9f3aec28b41bd836e06f41524e39836e082c0fe4d53914e268c0ec890a92a343f486389509a3f395c46e4d038ada0a9267fc12f20b10a46064829099c3164c15e429f853e3e125d9c4c30a762eca06ec27d01b9337e15b82bb0312393c0844cc9843e385a63cc00d1dc9316e0ed8462987b132461dc531068213a2613c53309d5307e1fa855c97ef0d042104bed87da3e0a492c18712492efe5df9065162d2efe5df820d0416335a5dfccc9041e340a599c2d705912bae0e18b3295a7121c71c4ad18b0e121471246958b161a52560c0430841178e2058ff68b8b0fb473744f18a6213c22afc0b700bd0ea62af86c70a520ea42b085e28abf1c3c370855f0b8926b61ee836090ef337c69a82091a25159e2438dd30d32159c2e147cf91f222b40ee889a8f8b075c0ec89ac8f7f41dc08e811118751eae3d5811d022230ca3d5c7bf15b5001e3d5811d000d1efe0898b2e8f572c4c0898ad48037006c1a4479f804e01e23ccce0316651e4e16d81608f0f044c560476d97f210cc5f6474d88a204d23a0c04301f907be27281ee85670acc392c5010af11c561a4801f01f91b8e13185f68cdb002c33646378372089c31b466d803e0d22323c06704ae089c32345f58cda17d233fc8770346)) (q (ReplayFast.packedGroup 6 0x81c135824aa26713241a391209e430d041ff4bef9e422fba521c47b0902290a266c4cd040e3492898c1970cfd44be20c85788feb0d1c7aa40d786821fd45fb40938126035a82ed05d1a6544b686381caa14f429c53b5101a20228923eac1c90fa944ae24588dea253250c4524ce985ce005467447d5a0b204c43ea5127807e0592892c2e719d341647c98dab19d1448e2078578a243373c7ce511f8076094a88ec2eb05da02ca765cac11d95061e24f818708e9446e61c81111675446615b9115a0e24192560cac1084538962c18477090e3892885c37d1ea5421e1ee90e2831b0634059505da10e41726eac2e71baa416286ac1d121a9171e2e382f2a1cf1da415e50df840a146286cc43b11bd434e10b8e8693ff20cc24089b4908f11fc4bb484393fe210c42350c3940e120442750bd944a11f450350bb8a7a434a41fc83f090e124450650b985ba022c0b050918a7a0372721c24f1c06390a844cdab05793fa62be8fe8a0af1adc36090baa0ab065c21850479b9e108a4ffc47b090227fa421c4791085320e641848108fe280278ec9b507ee26ea641c84908fa210a5ffc09d1e392bd604f80af0351001e0038af5190604545ff4af5800e2bd2820c5551685407680e889ea07311dc4ff502f888627f280ec1dd11152b4623b8ad0a02b25dc23e89709437288c23b8a1a869b118c1a681009d9b00fc1a44e3b85ba38ea6cdcecd049518e63b486388f3f15dc6cd400180021e7a6a2c0011a893be60008ef88d5f00043574fad800243625c5c00117150bfe00082fe9cbb000472e4fa180023e82053c001014d3ae60008eb89eab00047aa4ee580023b925f6c00117d9269e00089a697c700045f14ae980022ba2704c0011c113d6e0008f5a9d970004765430d80020c327d1c0011f4509b6000826c9e5700047954ec580023b12059c0010165008e00080229b9f00046e74f91833a42127aec19705f13cc61bf90168cfb19f42ab476d8eda2f02023c00101163e446308fc3008e058a791c5351e8538ee29a808b04a103762ef80dd0ab1363614588c898df36546c6845b18dd38a61a39039084d372e049901d0076109a3bec77d1c7513ae29184ea9b730a244454c2385163f023aecc4720823c0a196cdcb1b710c8e10f808b0eba0c8c1968f228ebb000416b89a700460b1c798441780021d747ae821f082d30060bd814f03512ae60688ab8927b081449e4b2d8b2e3eb48064b1d9c520422588cb1d162208245964b899f6e040257ccaf9180204546494b738416308a557caaf171204545b950138a763c0a79bc2df1a653ca60d184b89a071ae43278d030c4d30ce16e808b0a6a094a60bc43318652c7e1078b1e834f069c60b4dd1881e374278dc0e503061f52784cccf0b5a334a39ec53106821cf26fecdfd0aad1e7e673841d0f3d354e26681c309d525464a88d529c0f21ac2488862933308847038998974b2e9409f8ca09da311ac5cd4b8180c601a45c0446788ce0f9476843a98a7a0ea2743c2d50591149e293838280fb0f341cd83fd1d0e01f26a2cdcf084d10b6217842d1a893be62bc8417882e10540114e979afe15546984e5591360a2445f4e479a6a15546c14bb3879a0252295cf0901621012113c5990dd207c47d782270a5516162c28bb29c8700f40f64e3f88fa42f2093c09f024d38de598855516c938d67218b6c997b045465e4b9b97360b421f3c3e707191c1603287049c0f12444c74dfd872e14a202acd8300aa344a6f1c06704ae3982202c0d50809372e6f5843d144d36e66f58a15088e29a26cdd0e30a35361e5fb85771d0136162be8e0698eb111c8734c5787ee157200dc00900352ee62649098958f2b1c08a8bb8979b005c07e41c7838e07b25a9c53d1fd92d3629f90d293db2f2c0858c0c90f3098c1308cfa8c5b18b44f6819710f12d262c48de29563162c84845e388f2178a096c01d025926262bb898887070e5c1c149b3879e3be24d7c23b1c69157e013855e811f056404749ab829e437a4d3c2d71e51267e2c39088932b163c5e6412d801604b24c4c4151ca925f60878f1a92db11f479b446d88da411a455c31f20ad20fe505848b142d0d6e5f5835b078920be2bd857f13411e7e0208e368efb03f402187c6860708a43cf42fb85f60c0c2df427584ea3d023bdc77b169a0dbc1b5836716951dee3bd877d06ea0dc45a9477d9b0a0ddc5a4477b9b36361a39bc7371acd1abe07d80f905fd18b60cc81a3107d150614185410ab104064d38ab1134e25f4080896d03460fe431684b921721aba381cdf500291a5614584b48c5b442c4ca443185160e12080c9a7132a10f44ca858b134e122c0808431136618b434a847f1ea220ba34ac4311dd226ca218c9950b16269c2458101086226241fb82bf07fe35da218c2bf132a10c44cf89a70d2a40544be851d07f226ac2be87028d2b26544d3858b091604044d7801320a910c64ca858b134e122c0809013057e10c43bd869505be430c7a7477b857e03fc4ca858b134e122c080897d07f23d4c1c3877b1aed10c64ca858b134e122c080840908de11c41c383890ed2383c4be83f90ef6315c2188d9c8ef710140698e968d230df42078e3e8c5b26542c389a70876267c23b862d1312165c56886e907de1a6c6e5837d1c564452316c9a7133e11dc1fb89a7132a10ec568899e8b37) (ReplayFast.packedGroup 6 0x44ca149c31305fa1324183829321322d1c29982d904a201bc2648b211b890c1e27682fd8626165417e853305b20a4c7708523168e0d1c61382510ae601bc8678f5485fb0bf416982e71f26072466342fd8b2a148c18983070616416417e8769001a007407e810a8efb36ac15a4313862613243be853305b2092c12990991fc600fc6e2c21f22411df618984ed8b260b9c7c9905903923c6c6704313862616541ff857b0b3a148c37486830f6a13b42918013067e113c1af8dc506b212c2276c4ed0aee3eb421343138b2a0c4c29982d9205e094a189c77d0b2a0c4a3bec5950a460ffc7c6904b05a60b9c82c8ced0efa4222825c57309da113c72683588efb04cc227877ca05f40bc2b984eb8a46309a189c2d305ce24cc189857309d540be7c9821f0a66433c1698bc705ce09ac72a9057007e3b82221c44b0886211280dc44b205d0bee29982db05f5400623e8f6a85f737cc80d8b2d067e0d1c03f821f04960bec164407f9c12008c20f807e99bb2c848974b2da1324514800486f8a7a289242ec3f91c49210e1fa860312ed152e1fa854a907b337459e820f1a6112a6254843f1085188e252855686f312041bc90c30b2f412c4264379965a0fd429e837911020d44434453b8b2e1bac7ec88430a76217441e8623095114ee2bd84811f6a2cb4437853b10e13e366418ee8840709c41018d9a9cab42248244ced84e23e32276c52309d90bf667682fd05911e0621e878090e721cc72a50579eaa3be258dc1fb163608245954873851621ca7c7d0571ff11a76260869d0d3e1acc3638ff91f1e14ba5d4d0e1175121ce143891e90bf43d4439847910bd43d6240847b148d1fee3fd847f11253da614590f4811b3da40464c21990e30840888b16a1c311dc23e88d09d4b44fc8ac4d41910a11fc54947c19a823a943e0506990fe11fc546500b9ada402c6b1456386fe158a015c02b20d1331e66382ca9c93068c8704607a1523924303515d897e13e2793c3ef1e4d3fc62ab83ef1fe143860cb88189c4f0b3c0c290e0959f02b411181848c6f18dc2ac49ed9c4e3c0a0c2c2c9030a0b3a085c9ed02162b3a82dc3c9206740cc1e34f8b95f6416c64b44f7897e13dc7c584d6a117410c76a4e37801e00840388ef9071d371e6e38e36a1032a442458a72a0b70da464c504d88fe28fa7b7c57d209910d62c4843481030204238479386221e4a25cc3f909713c4646288c1118e09944654bc180ee08d25afc45b16bd27b64f6811702222f0224cc4991edd3a961b9836d1a71364e6c98ea506ea0dc45b24ea5969e0ddc6c848d387f20fd446944cd89921332741c48b118d364e6c98db706e62da271bca0907ee289a085c10b15d9331e3b482b494d3331c58c432d94d20cb2680cf230a4929a66f58a689593343c08a8c2493ff2b244ff4cc79a120db46864c5d997631745b44b1f963e4204589820d19a52c7e6808b1f198d14264d685091bf135e66968d2b06d22c926a5c09d015a06aa6a2cea5035514262848f108dfb1bf47fc47c196520d9459544998f8212625b7ce3716dd32962968e8322a528ce6bc8b4106e6358a2e5c53d0b951cde39b8a3320b62cea534c447088229a2580c4331add290e5a08d7906da35b24ffc9ff1abd28ce8458365166927fe59e83691ad1216e317821490a72c146528b0088af1eec1a08456895328cc23d8852811b0234254483d9486216a067c9ff019e120441a8c071079273623e8479090221aa067c9c5136a301c4e6408d8f760d042988ccb1a9600f46a28e79011a027c06783931c553fc635c81f120523fc44ab4e69881e39a4190847490af11ec23c88569013202423d88e4934f0bfc7ce450b9866407c6308c45038a01bc0228321134d073e79981e3043e142c0e74fe580de01ac7f2515b89520d0473c81e51a893e8e2608fb71f463fe23dacff30f69456653b847b10e9455e2918f32a2ab14cc2e78df2908f211c41151538a7a40328a8c531213e13c2734c40f1cd23d3a8a7c8d71f6a23aa8a6c3f90a9524660cc8918a2970a1c48a514998662ae471d51479cb60052257c4af2109451607d80f91ea942c62548e8101f603e43dd8f5495d331845748c44911322247ba81d912010d4e1a98556a09740841cc90a8a0170da45a04fcb835e3caa7d1c1d106622672415c19710553d7e6e7821f209521567d18854907720ec0cb8f5f13d13f0e1948420882f15fc7c14303a016105a0d3c2d9034d02de05b830295a310ec5684f5b9e0e3d6a49ec4d1127904b600f812c9e0f132c7e54b8180ca2e023b7c4110edd3b9615f90b09d73025c7724553809e154a130c16d1e0d0416130810496472c8c75c458d8b1a301a4cece3b133a3f0a41dc83b034621d2415c1a310551e7e2ba879ea2872fac1e0513d801e02240218d4a9b2f365c6d6836916dd217689e885ca28339f484886eea27f11dc23f886c880f14f436a870b080e156289ec47b0902291289dc2171c2d429e17f912281af14c406b4fa388ee215a7abcf57214d38fe098847488af15dc22b8f54900738fc469847f100501fe16e812b134e058c70b815f00fe0c148218fa2940b288c23e8a04a2731f8c348852ca26f25c423c8974a25f0cfc70444df89be44ba7e5c33d1f9509ae138826aa26b039c15c4fad81f203ec7d644cd8ae615dc13b80df021202b40c484cc84d7))))) (q (q (q (ReplayFast.packedGroup 6 0x1afc359866716e626d47da89b896e742146dc82f8967315d482184110aee252c8718eb50a292c6e56d8b0f083206b40f5853300292c3e20885750aee14744a584130b5e10a42dc8af180a619d256dc0a1012e06c256bc1e503c6008a56ac59105812b0e0fd8d4293d725440d1867f90aa3dd44b581d712350de633f8379033227aa424cb9f109125f65e389a683b31abc213407183b24072035c06b00e20f12449cb39167e116c57847878226045458244999b263c3424c443b887640f2372c89318a10aa62bf8c4e848b0f341548244885f14147df442d9d02080a1e6c3cd072e1b92104cd4f03f710b461a842b185d055e56d815703f6082458d842f15ad07ee587842f15a9055e0fd820f041a3042054c157176a1e1c4be80a88f0f2ed43c38ac295b72e842178c1516e62b6a120c241052d2d1656f888f051222ca56fc28b22952b1e0588eae821f2d14563811b021e2b7a764c1651d92058a7a6d0fd015a3a22567d0431b4904d6567813504e52e8658d8cd0973f06640cb89ba956f2e8455b8369173d2f66455835e958b2f6c562836917b13cee7738d68819f033c278c34109e127362ba89cc9e4f14742d84f1b85160a2444a4cc1996e33042aa8c948ba3087c2e84f0b84a22ae41294e7b84e239ec1644715890e1c52775cf33004607947ad4ee58a6607941a38ee0964315dc5908dce9d9305ec87e4eada26a15e23e0d1430f81399e7bf89ad1c9a0f026fec4c31fc130662078c18882b0e2420a4de98682454260cd0b71831375e29f8d289bab0cc47934d299fb63fea3fac7f50615331e26e830a90c7065c4314c7fa0e20b2a614c57f1151105620a8e0b1e2e11ba42bc59310ad309e2408c7e9837124481a45fb9d1e30a42fd42fb85ce0bec2c98dd483b3076c0ec8902815720b484980aa928744a44a181d91211304e7648e511f9a0ae40568108977740cc1ff4bad8b2244b415a490583b62412455cb9511552e7637d8638968f0b9c772905896672e543b74391a0760e42569c53d14610cb6227832d1b81294e3b48080949726dc60e89c0939b15dc66f499f9e8e2f8a49bc9ef1c120d0c07d842892631944518435b97d60d6c1e348939cce426a2edc9cd0bb52226207808090d3224c21d888e8bb7176c2a5904c90af41cc06f8ec890ab134c444424f8a7a0402037c06f00d6093a412c21f166520661028ec89013029470747d58a7a3fc23bec2e7056d021e0438bac8cfb00e40e88463007207442c1867c8eb3008460d473f88fe3daa113ce7d0dd21ae4306810109823fe42c1853d044d1cee404847f21ad1c5e38b847708f6206238bc94708fe205a38ac48b10c11a4617e81d108c519f66f484c1020119de37486ef03e2177c6fe463b8a7e267a300c42315821c5421045db939a2152023c2dd008d174626891168a9711dc42b444385ae3ab21bcc2ef22610c8e037832286a70a1c609403985fa39f437486b90072110c11282ef0406152c2e8835303b63fe426d902b066203ac3be8f6d06f1174673e86ef0bbe1ba40f885830a7639f437886b10ba20fdc2ed877d0e8a389475e45dba0da3d4424186010e8a10dc3e345d198b623ca2a5ce7d0dce374c2a58a49149e14f43f18ad309063d44520454b9cfa1bc435886e71ba6152c3f184831ea23d5a2a5ca8b07ee112471287450e2e29fa17ec2fd0b06080c42c8e8486a739f43738dd30dde177c2c188d70e7e1cec7c28ff50e0e14f41a9453b898214ec7db44fb924a127a01cc4fb1cfa1ba437786b903e2177c08090291ff200e42a089850e0e14f42438c8d0cfa255a2a0ce7d0dd21ae481481f109821bbc2ef853b8a7a37f227dc2030a75110e221801505fb0bf42544443840639f4374863f0a82152c27d84428a971504454898712f2112c2a545979f26416409987d48a8324a449a8e7d0dde177c8a9895a8a77261c80089a289f7075c7c98217045d12a64018f6a888723bc80088d485fb3dac62d88248527132484c8b211b8a0bf2101c0cf0526080c21b85950582164c2648c7d19be3cec10291331b9e160c21480fb0885080e25480cf0b26165414982c10992337c88a82df0b3a1bcc33386eb0af62eec1018e77229d12a606785930992448a1f8cff3081e1f1c879913284d7103c7ce4203939e3ed44f240cf8b2a033c10185331ec63d245968347067e455c03f4203802a033a0dfd0e7059506d6101826a80fb02f403e40cf837e0a4c2c185990dde1b1421b84fb07e23a1425480cf1fe6103c3e38ac1067e13b401181b50b321b9c6e986ef0bbe1ba40f88f850fc614f489c8ff505be0b841718f031e9a155c10c828f16460f4431d87590bfd13ee2c185990dde177c37481f10af613ec7c18e8522a6165a27dcf6b2186120421f886887e328ec21f8a0686f3292c503885d148906fe1bc85830526167437481f10dce374c37785df0d8a3ba429d81bf019e0fc42e8869120410fc63738dd30dd207c489c8bbb1262085c16f82891d0e24da0dfc9cf0f7a294c51d90c3173a0d446eb8c510a7e15041fd83f10fde13ec7d785db037e0a2c78543798b06167437481f10dde177c33b8ee909020de41d18d290aae14f4440477d9dd64402276c1331cd1110e80d910f08850c4e0fd8b1b161d0c2e2bb9145084d0c1e2bb827685f73e4c82c82710ef90a4e6f5829305f6005414942fda22e) (q (ReplayFast.packedGroup 6 0x33f4130855500be34546898d0b03fe0f346834261963201243be8d0d07a202d434481778e0a220c87c405f8efa34342aa8d15064e344a025c77d1a1a34441e887cf016a027c031805f184a012c0bb85f70d120ff41d2884480bf1df46868d1107a202d404f809d012e098464485fd163233f4024805f0e0a220e3b48c6690ab34540ff8d1280bf009c3e7877d1a1a02d42f2868900be0ff42aa8e1d074a34540ff8d06907f2c64013804919fa018c3be8d0d07a21f3c05a839b00fa0ff4114868919f61c146668c67058e3412130c0630efa343468883d1107e09840248b18907f1f3c3be8d0d016a1a241fe839b17d6342a3e7c7cf013e20fc422cee71a0d20fe3be8d0d103b0dcc58c47cf8efa29a23e2c27519f51e7687c81171d462f3a3cdc09b16321bdc644479798ce1da4612477d9632034c3aacc890dfb026c37bc1170d5343e437d8bce8d4b107c5e740ab8982022c75d83ef0155189628e86248d3b2e2c7628c448c4714f431187e28d1f004c6c146718b5a350a31bc1e9052e335a312c5310b2207ac26483450af23be46a989888bf7045c10a45b583ae0a1436a86d70dbe193c31886670556085408b8e8c8ab7163c2d745538a7a3f821e5c5b505aa0f2c6f085530b9d0f2e2ad83ca8bab065c3ae45cb8b9e37d21e5c553152227e452a8a73034610f4571429f9f0a1c3c2ef83cb053e18dc2e545b5a1fe257c00a8883152211fc47e8d290ab715fc4d8422f83ae08ba2a9ca73152210f484089b10afe2a5c82c8123183a1bdc38588830d3633fc7478a8483a70b9c13881d2895710f42fd443991de237c24584391016154c2558e448aa723bc21e88de887323bc46f843909571aa46e98552887323bc46f84390aa623e446f88ef0e1a1bac255443991de237c245843911aa10f43a2443991de237c24588c9087237d42e688b907f2154c38886b11e51154e60e88f68a53162c29e8c4289ef36045808c4089d334746a4820d16c109e628382791f99055e0ab8b1e89af23644c581d7127112ee2458f6515610e7e18d839f1f4e272403d418d87be0632252c19908fe12ea22fc00d1e09114e228849683a7074c3be43ab8f9e0eac3e290ef121d0eae47c87c512b90d4e2bd83528703163c2da43538b6e428c74242f98b1e3c9a10cce3320ce39d20fbc53f145d0046008897283a70b4c0fa414d83a200e2008c14d002200520a6c84503a6284429f857f118600444918d2908fe2832008c1d31422230c0a689b70022173450a816f142500460088a0f0a66053470a89b6829b074c508853f03a628440a682df0c2a230a0a6ca1303a628443aa857f029a1c3c37085c3090607dc36a81f120420df42298f53141507de0e98a11075642a20a6c1d314221b1c2ef814d1e06085c743892283eb33b40df401183a61d5450884bf1426151c46181db09ae3e3c37e84f70d6e1afc10b80110d1e199c31a86550ce213e473281f703ea3e4c10c89b7050a09261558215022e0be20e9c353141e25cc4618c2b08be26dc4b98353141e074c46181db0b9a0e041248539220e284c4fe86fd0732168222fc45f05be230c12485391845117e1a98a0f0702092429c8e871426085c85581f10daa2af446143819186248c4b98353141e092429c90e90daa3fea1a9c3530a3a28545f482490a720d4c461851d142a10bc283859309921e6c3cb85590aae0a2c140828d1bb20e0457b435389920d4c49185331e6613a43ce913286a7230c4b9857f049214e414381d71f92285488189b7187a27f41a9884505ae117c7d98f991bc9117e23e8a0c84db156c1cc85288493230c1248a13136e25cc2bf853d04da283c8818a151cfa2bdc37486ef0bbe155c34183ab894a2832136c1db212a3e3a124ca1305163fd450a858f0a7a0a2c4b982ef0ab21b5435c8c4d141e346428e90e3158e35520e9ca15118639f437785df03a614f450941d38f361e5c3d18af70aae15640bc83d10192096c1458f24821f3c6c44741038afa15fc4bc40d9835a2ce40818413081e03642148e9b0b5a410c5678e010e6e20fc5ef40d995b603645638297157209b474340d982062c6c56d841101b2373c1a4810f038a407c0f4410fa2920052081c4112086383a06ccb1b167210640228343004a0cc40c8840f0812189416e82490756058c10b82c702461da42ea850701b204044468991130e306c4cd40d9821e092410b857f08be1a7408181d301b2239c42a88f683a728a460d8a1881b3017459380d8820729b440e8a5a81b301742208e31165e2c4c5668b5d16aa0364081828d03a6154a34eca03146e2354527805d0a7a11045b5445f8492085c22f888d139e281c46b86a51475117e22f869d111b40a435b86c121551a7650e89e511d60a2c697445f8afe11e434e86830dfe1b54350845f1856232c2e0900c8d3b0dfc34e8ddc90ab0dfc6524625832224a431288550cfe223242ac855111f22e4143891a90ab15f442a84db0d66223c14388b51f6a22c2447c9131f6a245a446cb0b19a20dbc66946a5851601742208b2e8c4b1a9462382f305f24214447889105be3c6c44684910fb615f423c86248d4b197c33086b90c621a942be84db12861a0c23c8935120a223249ac1dd201e2282352cf1b1a5e24d44c388d503ae1a92494cb73125226f45018a1912f2311c23c857f1c312dce2be807109b6) (ReplayFast.packedGroup 6 0x15d42098c1281b7132c27740d184e20b42066d11d05a102ae29e85350155030e29e829e817b30ec1a087bb061502e605c80bb192902de169821d05d20b3205ac53120b20b9c0998131016a2c8c19e8414816b003c5b88eeb0992148a051c58715a210ec1f7837d1c55023e29e834e80fb00ec070815301f901e637d810901ce109202dc29703d2017c03e8079011e183402d8289050e2272047c05f00fa01e404781e9052e0b04667828b08c62402047c463110d01e633f807905160a2403e805f10d20a241458713002a1fea03ec10f00f30a5c16085251a69017e14b81e910e60eac02dc2c1199d012629f8e6a806f02741378e4e80671c0c1ff402d830e125a015c451093500a60168c89005600a4686803320c206aa019c02d191200a46868acf07fe344c00a8e5b1a0100c607e80e3084100a60198d09005a32240158029035605f461281811a2210cc0bd8c6700ca05fc68281671c2606b46a583cf009e00c41f78b1914d2030c0868bcf1e2633f42aa825b1a2a39842a8867320dd00a60198d09079e013c01883ef005a3224015813702b205445e78c6701b62c64534810d005230940be81b1009200dc4e68426809300b4644817d02e6344474f80e714a6125a01bc2ef1632030c032804900b63c3c6828cfd0c22096c67d80371c3e370c27289ae809300fc0158247077e330c7eb8243047e33f46e1864719f500ce01883ef005a322402f8033179e2fac7298edb011d00ce58c805f1a0e00b4644810d184a05f43b48c6706e62fac77b80111a160fa4688845b09160912018c033184a00c468380b5163100ce019802d19123a645e78b190236343c22783011b6500ce0168c89163201240188d0707de00cc534805f9a260c7c1af804b939a3832019c04b026e2e3458c802719fa00cc6618dc31d9e3a448224033809604dc5c680311a0e2c640138cfd017a01140198d0b064201f419385e70bde02dc02f807880fb011427281e906922a6480f4033805a322403e8c2502fa012c09b8b8d005600c46838b1919fa02f41cd8fa9006617c42aa8e1f0ce6345427281ff0a423424279835480fb00c403e8d0680bf33ec1128e92809700c46838b190096028c02f8c24814700b4644802b02fa06aa025cb191a1e2b2408d8bcf01be1d02024cd0f1592046c74c8bce8067009c82285e70bde02f403d8137035500c640e8b8d005a3224018803301463bf45848e88806700b46448b1900923bf40198f4d005a32241848311044a3c7c2f68d050096033443c82390b7d033668280bd00c617dc0ba81710f2d00ce0168c891dfa34140258b19009202f4031802b006604dc3db85ed0cd20a64753825504d209bc2fb8ccd19f634540ba81711a22149c6128c671a1603947684033805a32240158d4480632c645c68cfd006219ac58c8cfd171a00cc018c3a50be21b340188555044a08a466187c51a2900ce67e8b19074a00cc2f4832720fa34242aa842f1a29012e1e983d11a2a2fb4688402d9632064408b90f9179e037c016810910ae418a016c191023a343c0258d11022e2f3c87c80df017e34240668c6701a205dc20f8f4f1a0e4064016831901fa2e5401d8b8d02760e7c19a83a51a160e541c58d0c82ef06243ed40d183221bda066c1910ed243e205ac05f159101f658c805f821a1a92015c02b013e017c76a8c8880bf0644025cc890f3a2c62015c09f009600ac6848d13085e0d843cf8e0c80571df46868d1107ee026c04e809f0efa34342568c891e562e340688cfd005608941168229198633ec13a823a8057026c04e809f0efa34342568c891e562e3458c80270092034467e83d10f9e02d436685f10ce617a4193855f00560a04376848d13660d5c68384f309ca1482025c77d1a1a34441e887cf00962e340668c8901a22c6467e802700be342c1cd883f00fa09fc408405f9632009c0688cfd00be1df468683d10f9e02d40bb83fd10221a2c6e185ef0d9a089411487c482ef1df4686809f072a0e9412e40cd9632064437e405f9a2a017c67e80d10f35017e3be85551a19012e0258d091a221df468680cd19fa017c0bb823b8aaa34520bbcd111a16032c644816d019a33f458c877d1a1a08ec67d825702ee100a11dcd0b019a2c643be8d0d013a08f4015823b1e8100ae58c8dc30056330a11ec77d1a1a1794337817706a9017e0668cfd0efa34341e887cf016a017c2f285eb0cde196c11e83fd0aaa0c5c1ca83e71a29017e0658c8902da033467e804f0efa34341e887cf016a027c02f83fd0aaa0e546898d1504f633ec6f182610ce608f213dd03707ce15242818e3684c3027c18c825d8e02341a11ec77d1a1a033467e85551a2a2c64368817789e63b7202fc0cb009e1df468683d1016a1a34344867302ee033467e8b190efa343404f825d04ae345467d805f071a1d6c18b823d0da213cc13d405f819a33f412b8cfb04ba345458c877d1a1a020c1dc82751a0e370c835404b9a22012c58c82611a16017c67e80d10ea909863be8d0d07a2026c130868d0d1617a4335867b0bde0c6c67e80cd01a22e34644839b0ef21aa218dc25d04ae0c6a193ce1d0abd0c6e58c8d131a2a1f3c3be8d0d03fe341c016839720d60c6c1c18337041e3e3a130c7cf0efa343405a83fd07360e5c5c68d07019a33f412e885480971df46868d1100962e3406680cb1632))) (q (q (ReplayFast.packedGroup 6 0xc0c233812905ba1c0c83b804118c22ba4043804304f501061c783b107b6011c2528c3300821d9423690ae871f41dc034806300ce0f145c88b81043a0b1c7398ba7176237ec277412988ce0e3c181839105ba04a4821816482530c0c03180691702019c5c882c7174e04a4233849c87230e44271449d80c601a40338b911d5212745d884ef8b822eba271c3031702119c095812900d2018c5c089ab170a04245bd811115750e46233838f86060b741c7839102c10e3e821838e88cf0c0c09782dd065f05847a7818111110c0e181808b065e1f5c27a84910f850cbe03484ef0f661b243de430389c602140458f1506060cbc23390ae89c704bc27144f580ca1ee43f690350fad138e045806509c61ee43f687d70a7a11e40b487c289c7022c27184ef80d2018c4b684cd0d021a643954391825e16441c844e380d21ef4364812f0f65132e26584e3168e1f9403280690f5e121c3fc80691f29138e5a387f089972d1c26544d188fe11f439144cb899633fc39744cd80d2018c0338f6712d9132e3bf87f108fe15fc03480670e321fe225dc4d30b2a016a02ccbd3185a0434592400980122f3202bc05900ae054a256c08b17763182252c0d507fe14d45dd449b9c86092a246ce9d04a503166648022817f02fc0628b3083db42d40f644519c3e28cc0a9443b8046388407e4425806e20ac0cc8820877731743c383ba8807082c6714401904a00521fecce71cb104e64a8819902710f9e5f58df907850f3e04e8ea0879b15fc51643bb95da047460643a5888e0fe4252439f809a1b8a1cec4e30a410e6e0cc8c74872f14f4538433583b60cd21acc3591c9a364a1c5c3bb07fd0e0e6058ffa86af392c34184f486ab0d546c5836f16a10d561b3837516b50d3e1438bc0867b22ac70743378afa30a219ac1d7127d0c9e62d8100863f0a9c080420f841e336a18ec7ff19810c6e0a9828720490c5e5838cbd181d0c46724891910250c266158152860f11fc1ce43019ff2040212bc53d151d05d612b81b91f5505460ba815115e9039e1a0808d01ce361a174c28b18ad00c6018842885a338bc375902705490b368428152853f0a2c7fa429980862e5407e90cb09ba339a149c5350fa90a36260855284ff14f42b3427b8b723c2c5cc417582f605d2134c573060d09560698400848f134486f42458f76456a121cab31b8908665598292839f13440e74153802204b45a388af02a60b7c10c88c682a704b45a388af02a634cc3ed88c5024600443ee88c682a7054c2bf889e82a7231c0a988af100206740088e830b1611fc2db8da71c82199c18a4153968e04b64668153118204b440082fd090207441a9889e825b227c12a81d102a6230446588cd048e1ce41a9846308f205044628245025a0cfc7fa8ad7048509560a988c11196233410185410281091e4668e7d0dd2054c44f88c1082e200467f8f1082a7054c46682551cb6200412388c684ab222c44f88cd0c1a05044638f6b08ee0d04462915103a20912123c47f073a00420a9c141119a39f437486ef0bbe227c306888b0a6a1f54465414383ae30da0a0c0110b16050451585990dce374c5108c1d145105060a08b4713790506510810305de050c37f81410d42054c0ce884b1a661f6c50c81231d1e00420a9c1030d06197c84288c8828728843d2847708fe11f450c884b140604bc207906d05ae1c0c7b88f4707120b3c7ea8be282830b7c4bc8d8d1bed00de080853d0282268c26080370286261201bc03704d2054c79189a882a705044d18269006e0b642ca82550a6a45020a0c03705de1dcc3ba81412206229c4d48f93042e14f47fa87a315ee39f4146828102f21ba437782e503e2177c2fc852d1766155a0a0c2690a6600dc0a08f43135105064d28037212a161201bc037134604040a08246806f054c4d2810112d2229c1458ff5135214742c784c90a7a05044c2877710860ffc6a68dbf1d162b1c01b854e84df3e542f141cd821a31620a0c1010a7a09a44b4826f1fea15647e089a90daa1b4c16f81f11ba60b541648217214a07340a0899884df379c4b4415382a626a473e86e71ba61ba40f8826905aa128c080415389e625a4134877704f6268c4bb826f0e1e177c18e89851cb639e41a0898f164210841a8815284df25dc2c4826905aa0404251826f0d9509ee29f858912d209a4453828b1896156436a82d5020207c42514275897e14fc385870d0e1e1ae435d85df21361fbc1b2855684df1aec603898e84d309a44d4826f168e25a2137c24f12161d7400a882a84d304044858fe7114d09564d4898f0b0e2614080853d04a9098685b81ec848f261429e824684bb405c7f683971fd1095626085990cee2e22123c4c1028712244bb41418eee130426189a30c4a269209fc14103ba0a2411a857f02860aac09f81450add050e32a864f0b6e197c0a18c46828307742bf86410c8a190c71786630556311c0a085b6837f3e6c0df42458f8e44347b642439b7222ba11ecf071dd508ee5638efe84733a0416084cc845b2f742d68bf084532c942d68b3083ff01740d8c1db05160854681862e8357076c14290e910b5061e29e855882ef41ec45f417582a23f2a0b9ccad194e0da458241718a7a12ea0b3c0f110f5054e5ec81ad105632b42d68c988277093c25d411b8a3a156a087c2d50945039e020803081cb) (ReplayFast.packedGroup 6 0x78c0b187450ed62c848998ede82c700dc2ca8221089e0fc2051c4c9085a164c0518e5b07fa0912051cf87006e132421685931cfa1ba42bd8c1901461a0c23b88a5229a25d2051c90701463064484413d89222d12079c659007902ee2988d22808301041cf40958082125203dc0410ba501b602080f280a7010404a403d808217fa002c041000900be2c984c919bd00962c98abf0a1a00bc2928297042200f4012806c807b1494017850108590096269850d040a164c55f8bbd1fde39b402981e713fe2b14012803d086e2adc05d807b0e6d02ee05d8b35166e0c6477483a7028a17d419c407b822e2b3c7c5406d9fde01ea017c52504f2164c55f8873052e04f42c98abf0a1a34b40f9852500da0b7c0b1802f12de0bc483d866106da18c4109416385be143469682050b262afc3a7817706ca44cc695406d8a4a31f4283859309923ab469b850d040a149455081c920ca24cc0368ddf0b7a0b5c03d8b9b010e333c84f9057184e0d1426b413d852e21cc09e829710e6016c0b184e50c1e14246bc4163852e370c44d413d9a6a141c69b853d12c101ee5de80531af100be4398297005e075c102850d199e07bc6bc402f90e60a5c03d802f09e6148c69a402f80520f2c2c99073005e0ada03dc02910e6016c14b88bf03ae333c69a84e50a4613cc2c982b705d601ec12f8201037618a4732821b0a7a34dc739831480f7333c5508de51a423a5474982c3058e2e5c8038c69027a2102017caa105be0bc47d9865f0cc618fc32785df037a00bc0eb81fd0c52399403d82311a4201cc16382c318d204f440781631d32058203dc25f030e086a017c2f10cbe193c33185df0c7e372411a82ab0402051401786290bde307c2ae83fb00f50846108827992fe24bc2c98abf02a60a5c18d81d7199e0e3c28e89c315a63f0469b82df04f20ada108c593157e0f142c98abf02a60c6c2c98abf1cfa3fd437786f30c66199c10882df1cee2702108c593056e07cc108892c878b258c48182891fea04021c9c1db02a50e462be9054871f0a5c18d8d3487130d0c6e7434f9dce02bc08443238f562be218ac5050e6d0bd60eb834e833306640cb89de84f719c46a3422994fa2ad44f3414b98b623aa094c8b51f4a245a05fc229165d02e61fc81a31d8102d61018aab08ae10b2032c19d00c9029e5368ce51515021e29e888480ef0cc4763406993da14a2033cf370741019672b82f480c7262c4188077121d018618b8113023a2bba028c0bf01722e1a020c0510dd20194020806305de018409487f31cfa1ba431f864f00ce021c3af81011cf21f2c5908c7d05461ea431d87a680cf019c3d380410252018c2c1853f1f5e0a2c3a44067808204a43f982030f7a018c1778e7d0dd218fc375857b00c2164c26480870ebe07940f18ef91f6a1f7a031c04100c616642c1804080c7029c374806300cb07c479e80410202316c3a4406382521ba40a580670ebe1fb434d867900821654030806500d2018c4b687af0f7a02d43ef40678dd218fc031806704620a1c3a4414b8fe604a6020806900ce2ab473e40a780d2019c09486e903e2029a0a3cb2118f904a602085990b0e1e22028ce7d00830104265806900ce014431e86c1014f14b43c840518996010439a80510ea6018c03382870461010602880a70ea2029c020805100ca018c0cb80f1028e187c33290850e61029e020806300ce0a247a586430cc63d72020c04109961c84028871f00d2018c0338f4b0c7a1b0413d40518252014403280690fae029c30b869908ca1f0a053c1290296132c3c7806500c601443eb847b014d0c0e2998f4882970104034806702961a7c363827b8a5a1cb20a5c05100821ca4032806908ca1c9a094c04102961cb4020805102521ca20a5c47f00a20194034814b1e6a185c31086990f5e1bd43b8414b80a2132c03280690ec21e343d786a30c424412094c0690d9103162be85b680a30104062812900a21fb4020806900ce14b429e86cf03e2188436a87b902962af438e414b80ca018c24080a680a313440a584cd00a21c8a0a5c72d0f7a3cd47968f3e80a301a40338f350c3a188436380508253031426587910f0a132c266878e818b0104265806900ce03143c787210f2211fc29686c71ef21d82062c40f0296031416a813318e503160a591070a6a132c030806900ce09ec09480c5164611ac16385c51ee2349c181853f0f4d09ee1c4833b1c7e10520a5c04120a211bc13d832302961cb43f6819d08fe3cd430b86210c3e374c35a86650b860c5425b4323a0a211bc1c48061064509ee828846f0712018413d83238b0216243d383038252429a13dc46f20a2052c3f6848b0f95052e1c4806900ce2df416f8b230253022429a90b706863ae482d40a7832e052a020c0410efe1fc405387e508ee15fc6f680651d1e1f42053c04100d2019c3fc80a70cbe07c429640a7808234cc16f84cb0f2a38cc3f840418996010204ec59103e901060208014810f018c0338f4b0f21014629785610b6d01062338303025201041c79077013602bc1c9832109590106181846702520b741c7907700ca018c033804116fe42e40b1913d064642bc8218764808304a4381830300c6019c02082c7203e2e3c87e82af0b562e0c5ba811317250106412812b0606119c094838f20ee010404e80511c76029c25640418256)) (q (ReplayFast.packedGroup 6 0x26ec23e847f08ee26d441989b9011604bc197404182a614fc2c4805f0b2a1854145855905be0b8c36a86d70da61b7c327860b0c621aec6e9866718a242142538591025a0464153856d0fde13e41ec81f304160af407f819f023e01042158697089904662538119022e084a08cc05f0b2201c482f81f304160adc08c884900e2017c16b81bd0b7d04b62fd82aa80eb14fc03a812d0512054c7fd81d70dae0e0c3ae86310bf504b6038805f20be01d429f822502a60c6c7fd81d70daa1b4c1c1863f1ba608bc11a8ae1042e051416f82c905ae20ca081c70f0bbe3fec0a9407580e2017c82f89630a7e054c7fd86d30eba374c62884a7006d01c603a80bd00e2258c2dc85350e06040448188230a7a175203ac071017a258c03a828b02a501d60388971017a258c03a853302020504081853d03de3f0489b848105be34cc411407580e21d9c2de85b900be040429b853d200a06ac4bd407180e2050405e807513821e0c2de85b91efa017c29e831b200a06ac4df40758b7a01c40a080750a6216e47be81f680eb01c40a0857f0dc216dc34186c70cce1c2c0a98e7705be01d409641ab83760be2096c05f0b2216f42dc8f7d0eae24b449984a3037624aa03ac57f0b7a1b843218f97045d01c609680bd0b7a01c448881dd138214f483f8ff90ad21acc03a4071825a06ac496853d00e106ae14481dd025a134c05e805f21d2054c0f482970c6e197c0d59085023a3c22038c15300e21fa20fbc015190504b629a812d217a0c22096c12d02a507be260825c825b14d405e81db189a1ae436a853d0b422af478e40c38b1214f40618c4b1f8d02f65a3805e8103180c01b405f825a050410c808100be211c72d901480bf04b40a080810a66086402f80bd1cb63b9410187b51bd607440f18c31164203ac76f81ef1e9102f609681410432020464187bb03ed020609681410432017c73e86e90c9e086c00a8c83017a023407580810555086e10c812d028200dc80a847706823b1c4ba42199ed6017a0fbce791642423a096c05f1cfa1ba47dd81f700be39f437785df0dd2086429a87d50259086673e86e71ba61bbc2ef8227125a188c493412d825a04020fbc05f1cfa1ba42bd8683217a017c73e8c830dde177c375822703ee0b740088587042314f403a41f7924e42ec490412d98b604b205ed0fb124d017e4bf857f00be282451880bd143e139c00840bd83ee214402f812f081e39a476f408183ae04b202fc1f710a2017c05e8141015628c202fc0bd0102017a033c58b0a7a019a05ec08103ee214472d80bd0a460b0410842158a4602f20fbcad303ee050410a892f05aa0044518858b00ea1acc626812c80eb1b2c386807483ef07dc04089c302a60a2c10a892f05aa28c429e900504320f2a0fbc215125e02043d681e3164231f41608523002607dc6c142158102270c09f814102a6085423d85b5143e3c0c2078c7d03ed085604089c30afe2b4c7ee4081944e28c4040885108fe25fc2bf86830e1630740084081842a05045188015015600545188a271412099450f80811ea1085651880151cb633fc5138a0904ca287a040c2d9124a0044241821b025e0854040421b92fe21442bf8a2708fe24c210ac2d5146214f424180110b16170c38785df02a6156414589c305ce0b2c23484968403234c0a9416782ce00da0e6cbf5039a2d920e4cdb11b82116c63d41bf8e2a381a06dc21514d6086c06d83cb040607440e489d9132615fc51c8e7d05a21ba4330864f055603ac7c18fb510ce417452e40db8392276410d8a39042a29ac10080db03c62384008828b183e1b7c3338e7705be06fa06dc201042a29ac29987c904720d1c118823b10ce036c2d48df281b70b7429980db1e6616fc2d58e088477086c51c8481002207244ec89930afe32144704239842a29ac00881c913b2264c2bf821b147208043e48b2d10ce23842408c848463080416a88e10022080410a8a6b0a66072402e81b50022072410d8a391b8608ec1fa8b3a8437264c10d86550de6193c32f821514d608043e48e7916422fdc12281c913b2396c43382d5220e08c411e80e1032e3d141654231886e169c2ce83ca8437080410a8a6b048a03ac3e48e7916422fdc0e482ab03a213c488385a70471085647081c913b2264c0ff801084032504470899303ae00440e489d9050a017410a86350dbe0e5c2ac41c9968e072453241fd884e07be665807e839307bc53583cb0392160c73e86ef0bbe1f240fe8a39068239e472d8b2110ce108423f84371fb107f685d8a70839325040e4899283df0f2c4c98e7d0dd21ae447081db1ff229c20e4c225002a0722067c0cf198e10b20e4c8670afe39f43748e5714c906fe16a8591013a39ec15b41bd8b5216ac5b441bb899214742c981bd0a32145c1f58e6f037633820dec4c9215e164c15690651f3603a42de8af103d503262d68b6a807b03241e8803c81e703cc17240db867e036a0ddc517030f195c58e40a38b26165a048c2d7025e401c04840258992164c2bc8025156605dc5904025804a164c05184c9085a07448918353005f00542ed40258992164c61d81630b2a0b042ca8025005d058e0b18abe82ef078c2e8416385ce0b4c0df40a3899210b42c98e7d0de21ac401b8f870146180c0b18c1904423ac42594163806e028c7c384c9085a39f437886b10b2a) (ReplayFast.packedGroup 6 0x372416b8f9881d3011c09440c580f603a4032404780f6031402380f51122183445240f580f6031403280f711d5011e03d80c50b06019400080f501ee04040ed8e3d1f263ee4075821d06620ccc0238a4481ef39f437486b91ff202ac0a640f59cfa1ba435c84d312863fe47f5830081d3074405a40c5818a025403d8e7d0dde177c0328e5b01d228fc5228bfd0d8503a603d8e7d0dde177c074808114f503a603d8e7d0dde177c23e83f721763af46f58e22818b019400a8a7700f6160c2cc86ef0dce177c6e9807b0b06019453f90bb1fea3e143618a4104fa0b7c1f7850a80f72a1c03d8a4714fa0fdc36186d31ba630745304095802a019203dc07b1502451c032407b812a1b54032807b0116005203dc0c500f616e475d8a86818b0fbc3618a86817b0b5c0d28e5e812b26840a088ec80f71c0c032407587ea0002032c06510d621c405e88370a7a201c1458d1b0cc6177c646800080cb02f407b806500ea15fc03d89e71072245c04a82df13ca15fc05e853d1c96162c4e94095817a3a1c07489e5042e0a344f0407b81ee019405e807b128e031453b80951d0e29ec10b90ab0d9e066475f88e4812b01ec03a82df14f61f4c2bf853d01ea1a0c38483a91bee392c385819b03260a0c2c585c907ae025207ac53d14b2162c1d0828b0e75031607b806500f6251c3ec8a7d00ea15fc07482df14f614f40628a7901df05dc0a340c58b12185439d8e4a80f701d42bf80f700ca02f423f819d018a040c80882df05c60b848248e870246085c07487e1150e14f43418fe1029208a43858565098a131c07a80ef051e123c03d40e99d0e087c8248dab0a662acc16a85911caa0ae4676867518fa07ac0748fa08207067423f8385017a04a2062c47f018a25246158890818b067423f857f02060314384862105be0514824410388fe15fc341865f1f22239a03ac0bd12ce00dc0ce90dd020214f403a86830cbe42144524075806e02f424b8221153e2aa40d78af50a9d019605e8065006e259c0ce8c470cca1ac403a4065817a15fc032812d1072176c23f813f14ee14c41a081eb14f2040c2da873a80cb279c0328a7c825b15fc34186ab0cbe02f40cc8c4700ea277a07bce7d0dd602f42ca857b0b9e03dc0a9819f025a175c41c8717027e3a920cfc0bd0b2a39f437485cf0af61a0c88385da82a720a4436860d0d22441c40b40f7817a16542e7830301ee251c40b8307127503de73e86f30cce1bbc2ef80bd01ee20dc435864d1ed503de39f84d31cfa1bbc2ef89df0206054a05ecb47017a39f437486e703e2374c07b819f05a633a45818a7a826b07145de8134833f03dc4358b47105e02f473e86eb20f228fc29a82d90dde3e4c53d82170b0a42440a9ca79004a29da0a0c1db1a0504b64848227133503de5a380bd1cfa1ba44178e57168e02f473e86e71ba6218460e8870817b03dc87582e7150e3a1c10b882f0a7a3f842b280bc81ef253c4d080f710be23b40eb91250796148c187853f15020e0c07fc0eb0e7903de476894f105e375c89283ca817b43ac7618e408103454c0004075874a0002038cddb11c9017e055801480230dc4000c00100be01c481f80bd108e020407b81530022258c245869480bf00440408001017a258c02f85910b76162c24581a300ea16ac63f82df0b8d01d60008081002202f44b181a301ee122c2dd815305160104649908b1a9d01065638f4d09f632e2000c0410002017c0968b47137d000605e8153025a0204000814100ea340c3858a4a8003017c2c88071220619d428e84c903d61e0c7ac8f9d000203fa096c19f0282010409680810afe06ac7dd8e571436427442641ab8cbe02040d182cc833f04b40408153051633d402080810afe395c341884d228e2812096c0810afe017c0a9812d0a3a132461e828b04d6346c32f868308fa40e2096c07502a602040a081198516340c615865f0daa12bc2ae407580e2017c0e8867500e9020602f80370f420104511859100e202040a081eb0cea13241a081d1140209ac50b8479055203ac85780ff89be2c3a040c153006e02f44dd81db1a061b544378abc80eb0e4c0a04041823204b42a384f30082004c0404041808201d42c480ff025a0b6402f85cd0d060afc203412d808204042bf8119140e166c1fb8a248233017c07f8f2300e903fe07f8075023204b442789c1144a054c30a8f9105be197c8248619028b048c882412d80ea04642bf80410d061c2c37c86c1021d046608c807481ff13cc03a85890082017c00984b102a6051415f80ff025a054c27984b1008215fc5bc412d80be13cc02080750b12004c2588145057e01c416e89c1025a0ffc78e8dbf0b5216fa0a2c15300be0b74552868f0a42396c1ff8d7b16f23c742e6835681030ffc2bf8081154d04b603a8e5b0156050203ac075025a0a24177804109e6004c25881531a520a5c551412d80ea0bbc020853f0636240c2bf86d8820714fc781407580ea240c01b80110a7e040c7d8407580ea054c02f80110b9a01042798071025a249c7d887110d621e046f88814825b15fc2588d28823f14fc2c485d71c963eec7f68e410d761b540bc915d0ab2098c036407592c62444020857f1bae054a020c04100ea01c402f89031e86010403a89030233054c07fc9630a7e0a2c16a90050201010603a807100be417c020891105aa)))) (q (q (ReplayFast.packedGroup 6 0x2263a3808311de00dc73e86e90c9e396c10181d103c6079415580eb02a501b63a18e7d0dce374c37785df05de160c4798015044a1f8c7c28ff50d8605e412d806c810715ec0448e7d0dd6020c20781bc810739f4374864f0d7206c4075808308420cc481481ab09a9020e2ca81af010605c417e81b1058203e407d810505ba0224269841f12fa147c00083331ac506f67da8040836306c46f58e7d0dd21ae40448427066240a426a81010aca076c79c847d11e506ee5218000836337ac1a641af810619f20b8c0891cfa1ba435c81d102e2136a0d5c56d063d03567b68040811339f406a810505aa1bac04441a583b215e206ac0831cfa1ba4080814111ad02262c1821081073dac0d2846303a2020c06a81050a6a0b5412980890c92087c73e86e90d7206ac5598dcf0842165422741ab85aa14d412980890c9230cc19884d5213612f4121888108fe2a3a06ac083034a118c0e88c5b020a2acc73e86f30cce1ba435c827d01aa06ac198834309aa426c25e81af048623ea0d7c2d51f26385c743818505be37441788f9d13ed06ae29a8f490b2a06ac11b81ae83570f1c1e483db0809035629a8f491c76087c03f8c6101aa12b203fc33b00fd020e73e86e903e2130408281a508c6074435c90290662267429a8f4905aa2acc2ca808303560f1c04481af043e373c76f41af9f26173a0d5c53506fa0ed48508f2e8107041416a853507820f241be808901063cbc0d582171c4e385c0c28dd1084d06ae29a8e0b16460e1c88e41a59cfa1ba408081050dde177c1494105897639f43738dd30dd207c4177857b044e069426085830a7a1c1c8558f8512ae120c0bc810506fa15c42048459033d069611383271131067e2378040833b3d3c020417186660002094c69314e9019e537858b1dda2a54094806720d22a342458eb282533bb4094406782e2019c4fa4171802a05c429a808b088505c65468a5108fa29bc21e8a5107ee2a540b88a6e833714f417883a11bee197c331856503e2177c136406791f20bbc02d819b05be019a0cdc19b1ced019e47c828b00ce21fc16a82c9042e2a5429e90050796164c0ce865f1eb906760f890a5097a448a033ca6f00ce2a520cdca950cba374c7c2858b14dd066616f90d3227101fe1a1807e832714cc16a81e3043e36847c981b482a72c8429981fd207d03be55980ee829b35846ad845b18d5051e3bd8000828b0c9486540c9800227541fc80c913ae25940a289c51166050436a855d04fa2b7c0a3847f08ee20d4020901f1866071413041478192275c6158964819303244e2814592ca15fc4ed800107ea275423e8b52819305144ed853d0a620d040f580131cce0004459814500ba365c6b28355019105164ee8145028e275a0a2c1450b2a009410a89c51cfa051401280db0dd615ec8888fb502970b7c0a4cd330081051e2ca89db13ba39f437486b91ff205244b24145828a051a0a4c1db1165051e41a89d7028e00042258ae512c9051e24089c512ca183448a853505aa45044ed4145906a37ac2ce86ef0dd2177c0a28481138a14c41a089db004a181c06d41458af61a0a043c70b0d562ac43c08086825b07a414b8007064625444f58b4508ee10f482741299d862a5453790f10ca1046637d81090826109a07ac3dd067903a61ad83dd1a7d03162278cdd1dbd02e685a8e62812b16442d8407b8e6e0002023c27518a101060238b47008101c61af8e4d1f85010602089df000201041fc89d30466162c56e89e4808301044528071157a1b4c6e9803715622632038c041049d01960a0828b0d09010603d80e90172025402081db018a0002020c00100ca068c04a804101ea10dc25c90e50d55019600080b914ee07fc47240418172010453b88e503b601940a082ab0362197c08b908480cb194c35e80b914ee313453d404185de019407480950346125c2bf804103a2076c03888db087a3f1465c91491751040e0ed811881ef111c000404180ca0bbc07482dd1c4202540d1857f01ea03dc46d843d1f8a01045d4808b0a6a123449b40f78232025207ac1191bb503a605c8947092e11544a4894303d22244000805d1629031603288eb21a214f4055848911a102e6269809580f60254062800100ca396c05c8a3f0fb2011c2c888e50516307c36f86671cee0b7c824840102562c843fa85788173019472d800117fa02e423e857f0d0d02e6468828b01710316000894705de04a405c409594ee296c53f853d183a000438785df191901ee1128094808f011c03d80651cfa1ba437786f30c9e18cc33380c501d2396c10181d101ea279408088eb0516092207ac0c501d201ec032804705ba39f43738dd30dde177c37481f10b063fd43f18f850d8603d414f84a3004a23a207ac25b02f21e2c01ec2e50cb200f2074c04700f603a44f08a7f053e239a074c07b0b0603a473e86ef0bbe1ba40f880f501ee14ec4c140f781d2040207ac07b0b0603a40628e7d0dd207c435c80651f460402074c07b01d2052c53f40e9808e01ec73e86eb00ca031416e858301d23fd414f828f11ce0314032807b1fea09f42c18e7d0dce374c7c282df0dde177c36183ef0fc6142c0bc83d1044a1ba40f8846303aa14ec85587b112a903a64f0821113c90316023805b018a01ec07a80e91fe903d603d80471cfa1bcc33386e90c7e01944f2894d19e2) (q (ReplayFast.packedGroup 6 0x11d40204141870e0102098c131008104ce0998040825f04bc020413f82ee064a07fc7c1000103760fa8c7e810f093c07f8087004a011c77680dd03de04d206ec24f01fe021c01280471dda1b8429a901706fa36145a98dd501b903fe03b8001008e021c01280ff015604d2043c0ef010d04961bf849104dd021e16a8087026a011c01b81b11fbe42ea043ce5b011200dc122800101d60e94356860b0736021a080ccdd084103fe1fa8333105a011a067c4790ac5031e8528f991f09014e17a805281073074023407780ee05c4041816e80ef00040b880250356011c03b853d098220b426a8f7b07f21adc35f837d02ce374c32a8f53054e120c2b485c2818b026401240a3993216b4655408182e60002033c3590001012670181ec808f019c02385330092173c7a4404780ce011c062812505ba14d402485cf0b7d011e0248025019e0404023808102820a2c32f86d520a61562023c0a30082040407f8001004a011c0d88593224612f407890830101028e08080ff004a11ec05140c5804a0404051847d018d028e615808080cf019c00a80fe80cf00040518049019e03140cb8c470cbe198432786bb020215fc09f80f10542009415380410ada103c63e87eb03610096012806682cf00940b34063804a018a0d8c025079506be01283aa8357009486041a1804a371a0ccc02510e5065601290fe82f300948764171804a43aa0b7c025217d05ae01287cc828700944cb4137804a24e209ac025131504a60128a3c824b009452b4121804a2742087c02514990416012881e81ff009444240f3804a25ba067c02513f5031e0128a92818b009453a40b5804a1d2a053c025123d028e012896081230094420408f804a2512046c025121d02260128830810f00944564053804a22fa024c02520b2048c54980250092010423b82ef0fee29d409484ab02d206840ca85430a8a03ca024c02519fe3504080802500a60124033405380a603bc0128a93010e295c1fb847d21fe155c2ef8f790201021e01280530202396c4428025152641640918025026e441430c808714e902161b980008107103c8474053804a014c5494081804a23fa029c02520b2048c00a888512c20404078910511fe050c30d4049985623fa01ec40f008100e60428164805f0a1c145891c804b00f4012803d0072012401782db0b2a3e4c82c8bc7002a07140958b210fea031201cc02f007a165401c8f9320b204cc0298ff3216e071474980230a66022201cc041005e00f42ca808108f63e4c1698bc70106087c590908f0071020e017803d1f260b4c82c82e705f63e6c6d582bd0ae604d421640819cfa1b9c6e981bf1c5a1f8c44040399cfa1b9c6e986ef0bbe1ba40f8829b01b6043c51d8b4d14cd00be2ca803d0b9e0c0c7b58081007200ba040c08d007901b624c8000807300f401c83410b2a3b1a01cc03d040600e42998ff30b2a00942918f5915ae13b47634039807a080c85b80390b2a306474981e70b263e4c0e18523052e0b0470f403d8072020c01e806d010221f47f3881a81030204020847b1ed5020603680010072020c040890d1fce0402040c05d1cfa1bc42f086ef0d8a1ba43278deb010603c4155812103ae0cd40cb895b0b1a246c051895880db01b401e808310fa2a2c041830714d901b673e86e71ba600f4041806d183a1cfc432406d807a020c01c806d10ea0b6473e86e71ba600e47fa808302de2a2413e86e903e215ec2c982a10382010452485352272103c10b849a807b00e4041808105de160c73e86ef0dce177c6e9905919fe048c020808f04fe1f9c3f18ff50d863e1424982810079023e04180a68103165402d85950b9600e473e86eb010615ec040808f00820a7c7da8a4e811f160c1458f370bb9020673e86ef0bbe020c4f98081139501b60418a8b053e27a2029c5951bd20bf2024c0b50406444c7f980ce807300e4024848b000211141fc808f11c50126036805315ee03bc024405381fe024401c80530082005403685310b0616541a080011dc23db422290d50ff9014e01c84490072121c23b809101fe01b42ce8e25075e078437486f107de0f4c133869b0d623dcc063816b1c560df422e8461081a04943098053002a1c6a048c015095101b60418091101601b446a8e7d0dd2105c45440918072020c89581050082024479b83ae820b02442ce86f10d62020c03688d50072121c3a240918072020c86c406d807201b4048804110ba0002048c08301fe202c67f809081ff01b42ce86e90ad600e2048c08300da167437580390b2a15ec2e7870306f6202a036c4490073024401c806d011b14c42ca83410002009473385230582402a036c08d1cfa1ba42bd806d1f062282036c06d05fa074473e86e90c9e0f8a046c09100da39f4374864f0ffa023417e81d1054a15b40128805000218ec406408d80da1ff404885950a620d040008ee1004a201421f81d10a4603fc6184039812201b4046803903a201b401b880306a5023673e86e90c9e16542988341011a00dc56c8ee0812301b473e86e71ba61ba40f880830af6202c0488f9311ee085c3f182a10a5a120c88580408123020c036880b1cfa1b9c6e986e903e2165402d85831ed611ec02088f703323e12044c5231eb101b6041859511de01b43028089010623bc01b8e7d0dd2193c10181d105560d4c07580911751) (ReplayFast.packedGroup 6 0x2f7420f80df00f63a7c5f5876903c606720abc05d168103ce057809f01620f7c07941538e02075a0a6cef51efe075a09ec00f086e02042d680a310a6070c64b413b811a2b5422f841f06820a6489983ff00cd04de67b8b17037e33aa09ac5b9007a01247ea808d1b36094407e807d008104960468037024a00dc21e847f035604ea092c0c9024a228a094c1c5062504960d58f688247336c66c81c3161904862c4858b01b5047e20f810a820b2dbc08b81e481ff3f5411140f39cba075a06ac0a703ad024604880bb81563642048c091169e07545ac40ab9b3e070c5b240a783e631bc0428134812302140e08d88811f01745b7408d968e003a045c2d505ae0c42044c05d166d01fe62981c118b101de0a781ac80e732b465f842b197501be14b8cd7027a33e2034c57d0afe0cdc0ab899080c710f42428cb880b7049400340539b3a36d40df8b62808f00f40b38f770841003e023800f00dd011e007806300a60484053805b068203cc2bf80c900fe01dc2eb86e10df238bc36385df1ba602ac01e80d50546011c07590a50a7a0eb4155405380c6003c053805300fe0242029c00f01e612047bc864300a5018e031807500fe01dc039805b00d200f403181f50afe1b842ef813718fa0532031c08900e6016c034803d00fe01dc045808f00c5022603f8077020a02242bf81e71fa5022e02d8069007a01fc03b808b011a023e2bf8c7d0b3606c2045c28900e601a401e807f1b9601dc0078123153a2a6c5ff829480d301cc047808b08f204a4023853d00d1022e039808b00e6023c2bf86e10bbe079c781408f811e023409b840b0afe124408f4073801e016c298834100fe01dc039808d1ef2177c0cc82970aba0fbc07f40738176177c02d807303a2444c0a6c1b12026011a05dc66300fe01dc370857f0112065c62340738512016c32185df046a373403983ef0175016e007805a8247065c2b74025830a3744167400f804a164c0078162823f37bc0234087967a357c0e18d68804b00940d88523010e054a05ac4110841021e22780d6804b06c408f8087044a3bb401282ef00fe01dc05a80771856009208fc025097e06bc7b7807f00ed03f60568e0480b701bc02d40ef8836053c0f1819e81d307040ef8bda81bb05340428892818f0b5405e40c5837e32a2061c85315fe071457e40bd86760d0c79185350b1e16fc7f285a90b4e02f421180c50046382406f80c2818b007418640bd8a6a16fc2d48f230a6a3f9405e8388818706b43df40bd8826163c40c40b797d60f04059c0e907fd017e0d6831c801f2d1c02f8b47001e03bc03f80871f26087c82c812300ee07440f6803d02f202ca007c0b7001e002c5a382e71f26065403f8047042e01dc16a8bc701ba15cc0fb80c4816f2d1c05b845302f2148c19640b7968e3e4c0ca8013036201fc10f905905aa2f1c099802301fa1dbc0ff4099817a059a02fc087008e017c29e80b70186009429e806f00be01dc84a8098818715fc03b8bb91fda0d040d040b7808e01bc177805f05aa08940d884c30b12031c06180250a66011c29e857f00ee156413e824b042e02da061c1b109861624063853d04221acc35d80c316923fe485485590c4e0964148864b0c5607e205ac0b5023d01be0b0802500de011a063c6d50da607c46e980c680df14f4260857d00be01dc16a8225010e1b8437c86830bae405c04c86c71ba6197c7178217018e3a1c2b4858b05be0a94064816b0b9237dc17981b907ae0a3c0374161810e017c2bf807705aa011c34186f901de1c2c36084a30361050e09780408283432c210413598ee36ec22d8dae822b30e46ba81151675049607b8950821f05dc59b4101996a32bc22d8c62819f357459d81c31acd02de0d880b7008d02f66de8040816f06546fe40b38afe16dc39984ce815714a4023408b826a050c092804681070b5c0cd82df05960b24091812f042e033a03fc05f002901be0b6895480bf0b5c02f812f00fe14d404587030b9e1e4c03780b280ff017c097905900be04bc16b85cf1e920b2c02f812f05ae0b7c03f823f02c205fc0418ed302dd020e023837d216606c42c9903b20860e3203fc12f1e01017e02f82d7010614d404587030b9e1e4c037807e8107017c080802503b2011c29e80831e62043a041c0470202009426082650252020c38581f12276429202fc101004a017c055804680bf048c02f810f02f240d4023405f82020094091804700be011c23b82650a7a05a4094407f81161c0c29a82d72172069c3c983050a16123403f8bba8167022c05e812f217202dc0d3869d016605040b74101a2aa04047c980ef03a5040672d81010362054e0ca801303fd040616b8bc70ae614cc2ba8e29039e04040a9841f1dbd07fe1ff81a109e6148c6df41e383c635c20b7c12f02dd07f6070874c83ef2b5c27541f580ea04d20f9cb6d16be2bca0f7ccb7195a070458241e78a7a011a0f2cbf517ae15545fd41e39aee116c6364139827220ec21290c50c59044601e842280c3018418b8c5f02222daa0c0c181094107861ef84a083b311dc23c810e83af00f40cf4001869600020eac365000107161b5800083870da400041c186da00020dfc36f000106f61ba800080bb017400041ab87f200020c9c367000105de1bb800082e71104000417186a20002020c471008105be239804082cf))) (q (q (ReplayFast.packedGroup 6 0x3dfc0444085810a327c0d188ef00ba2cfa042c1f9167e0d8402e8d6b02e2237a031c0db151206140d1848b11ea017457d811d167d013e0f981c1008b36646d4845b18e100be0178897051205aa013c53f04ad0046013822d044a002c02780111dce030a013c045004e02140054027804e26b41ff80a5068214846b681bf168101160d681690b72075401380450a0a02cc005806302ee4102022c1ad02d216ec2dc81d5044e009c05280450186002c8308f17013e0ffc1de825301562cdc1078d2c813f009c061800b20c23c5c05285bb0b72021c1de8253013e02ae0df8b3f018e2c9204fcd2d018e35aa043c20107fe002a022c759008a0d2405e81e8804f027c0d681d502d216e42dd8027015634c474b800b20c20ffc0598f17010e35f405e80c6815708b4112800b009f02ac79d8010804f027c0ea85051ad2009c73f80ab0015009e04f81d50a0a35a40278507005234c412c8b3d010e02ac060800b07c241841ff8da51eee3c5c1ca83bd193a35cc6be8ba302da0f5406380270249027e04f8d7d024e03f405d819f1506049c07e8fff1e2e06340c5821c813f02fc1168225013e002a05fc013017e036c065848301c620f47288d5681c73aac065c48b11e102fe00980be818f090c2458138817f14fc6bf40bb81fa3e02042c011015639340878d68802302140088177166902166af8085167902ae0e281c1167902960528b37037a3562052c193037e2cd204fc09f167a02140e08d5f06ba35a204fc01102ee071459a835d166d024e057874c80c7002c0bb8b2480330294055809f017d003605d80190a4204fc00680c700c6005407383ff0125031e00c80bb0a4204fc0bc40c382ee071459b40bb80c6026c00e81090775027e0e182408033081404d801d003204246704019840a008404f8019003a003417f81e7013e39ba055c193037a2caa052cb291a7206fc69e4079818605dc0e080a280c7008404f8e0f01a601e4031806680f3034c0a3807909ca361c06981470322027c76a8053014a054a029c05301562d5c0e28b66815705dc0e08da2814b124424380c9146a237403a910880f31484031c0d3028e032c879841d01b100c60318129163d003e0a0800b046a093c05580bb03a600c420e84fd001d018e2748313037e2c42007c00b028202ac11a824f0176074c018841d056643cc021811b028a27bc035800f03ca018c0cc406b89fe3b9c0529120801f02ec0058141046a02ac127811b006205144f7841d21e6010c19881d3018a0794031800f018d018e07c86af047a16f40354031801608d40e9811b028e108411785050a1a2fac071803d0f3e02bc0fc806300621d3401d81010786084410a82390a9630aa031c00b046a074c0a3850d0a0a10843cf822f015e01e411681f9014a00f408d80fb207e09440e881e900c613a410681150226096a031c4390b4223cc0ca88e30346018a128cf5f002902ee0058141046a02ac76b841f083602ec5f58f9f21c615e477780a5015e075c35781fd014d02ae055825f0282002c11a824f0156074c1288520818b2bfc0628cb284a3074c20e84dd03d502ae0a080ab06be0cac19481ea8157002c76b80ab083e3642117c261028d08365a58d1704a208341178d3a84c30fa4871425f80e2051a12ec5310a41096e57381bd18a909465a584031a2d093e127800b039e01745b2424f8016073c0b18db701ee05cc46e424d91ba068c06440b586c60d7405a408d801633cc76b8cee811702340454139811a3b62037c08d00dd031e0468138801f031c00740bd817a003a051c0a3001d030e061800e80bf023402f402f811a00ba04ac095001d092e04689ea825b02340964249811a0de205fc0bf001d027604e800e848b02341264243811a2d12120c27b001d08fe0468c08847b023421d423b811a3b2208dc11b001d08e6046842482a302340a84237811a0c4206cc00f011a036211ac08d15a908ce0468ace846302347a6422f811a0902116c08d158d08a60468e8a844f0e040074225811a14aa110c08d133d087e0468b9c843b2eb4007421b811a18e210cc08d0c590856046883a842702346004211811a1ffa105c08d0cfd080e046903083ff023430441f9811a410a0fbc08d198907d60468f6083e3023471041ed9756003a0f5d0af001d079e4ca800e83cb400c00741e39892003a0efc1eb001d0766816800e83ab37fc00741d38b5e003a0e7c5a9001d06e62d2800e836b168c00741b18b3e003a0d7c591001d06b62c7800e8353023445c41a7811a272a0d0c08d13d1067e046829c833702340d44199811a06b20cbc08d12d5065604688bc830b02344f8417f8a3a003a0bcc08d052d05be04688b682d7023445d41698b66003a0b1c5ab001d05060078bf5045a05045f381bf159505060a08e4d001e02345fa81411596002c2d6850d17a204447738ef1158e2fcc5ea820d0922058624388dc8283003c5fa822d17ca06f45654125844a1bb208ec08d2115032604680c8822f16f41e44077811a01da08acc8b15fe083464840ef807a050408840df824a1ff2067c08d03690106020816707ca423200fc3bf1789002e00590c9022a007c5f5841f019d007e04680df1936002c8648115035a410c20d80ef029e06040b3400b811a037c64d817d0212007400b800b003e2f8c0d640df9676047408b911b1aea) (ReplayFast.packedGroup 6 0x1a01bc0570036019401180570036004406b85bb009e00dc008801b13de008c5608421009e015c06b8049092200e4116822514be009a01cc0eb0b7216ec02b801b1866094c70d83b900fa0ef401f800f02ba004a011c0110b721d8c00d89ef00ae035c2dd804f0aee104c20e806d016e252c28a8247028e2bac73f911f004500de0ce81d7026a3b2a008c057003600dc01c801108a60444032cea30775004601b8077002205cc03240118b76013c00d848b0922402401e8111033a075c2108ac10ed203841908ecb061a04d40a6817902720042032c0570036370201cc1f9007100de064807900ca00dc451898103460a2c23e83f705d20e4436f86dd104e199c35882f70366052a032c0c900f201dc03d88dd1a3e28d40328c2b07320e8c8118a6680f7032403c857d0346040c46780f715c501e603b8079019228dc4c88a6311be11f42bf81a3086101de02b85b900363d641ff807702ba019c12381471fee44ca03cc17300f206840cb81a709160f3203cc079115200dc4c3828b091611f425a40798afe01e44778a49051601fc1c2807b042901fe524885900f7020c54540798afe068c2458ae311aa0a2c25a847710b2010601e812f0082052203bc0570b72006c7ac83ff00ce24f41f981df101244ca01cc01b00163b5435380b5004e00e200cc48719a9000600c800080d704ec0004063813a0002030cced00010166158800080af073c000405583720002029c1b50001013e0d88000809b3b5c0004045855e000200dc16300010056021801b002a0d04022815b067e107400580990096019c12a802b8056007a025c001039e3012022c0010016384c3538067036a0a6200dc14f1df50056005801b0029009e24880528037006c20e800b01a60ec47718213004e059a00dc41d00164334300814f02ce006c12a80278a42007e0e481f3037e011200dc00b002b1484033400b835a002c0bf8015003e0514000800b02fe005400f8c7900363b5c2118027208d007e000800b1dae08cc2108147082207e47074015800208cc00581cf1dae27bc00a801f1ca6012c0cc80f901f601341f38146809b000476b89ef083a43cc11e404b8002002c76b81cf002a007c74c823302fe394c0f481790b7a056c08b835b1a96117c20e8223056600c455788951d76226200ac0010016073c8834011958608240fd8c16801708cc00580150331002e000819905ba07e411f81ad03e2002c03b90490a9e0ab43578516801706640fc81f5025e002c11f854f009a0b7411d81ad0436438c047801100960582026c15902a207d2008c01116da04345fc404b802238d4086876c807f013c6dd4039822201dc0ce40299aa235340bb8b30803f10a4211834301b2007c84b4027807e0362012c0790189004e191855500c1004603f8aec801707e40c040058002051c76b80908003009c00981af000200142bb8b1d015e418403140058002004c392803880032734012800b033206bc000805d15f6085411c81db00922c32000c011139a00e400990f300520134012800b033213cc0d784370422037c0438afb00ae012464081b71c72176442b84271ffa2f0c03580ed01e2028c0028001100900e6005819902ae08446504025802605fc2648027004a0152013c01320e6002c009802702fe14340cc8011176e1b6c20f8953027a085411c81db0421009e0058199187d0096057800b20c20cf40dd400b804a004c01c80270016418402580550a0202542dd821e801706bc0058059015e041c0c1818b033a018c692851b17d60d3c06e4063802206bc87181bb00f61064392405980960154280850f037501560d78b1c809706bc025402780260044012803900aa08cc0058231056a009c286807b083e01640749040804f08cc0134055a18e0ad40088bb7083e30fc0d780111f9e05fc286879900f604f409183ff1bea092a01ccbef004a06bc01c8d25030e0ad201cc0130a0e00e2025cd25163900e628881ba804f08c4723800a804b004c008802507fe00cc2dc8fcf0406009c10280390aee012c05981e280972fbc01240399f3e0882013c013004a00cc2dd8038804b004c0128095037616ec0138513007341cc0c4821e804f009404a82030b7606ec00981af002215dc4e6820521c6106c89081f900720052012c013002200944e6850d083201ea012c013004a1c9416b821b20e500960098011083e01ec286804a804303240ff88628027004c2698025004e14840dd836106be02c41168021040e1142013ce4d004a004c269852103750096008801309a606bc4d6823307fe0f3c2a68025083e0ef420c8521044a01240e5809517c22e9443b805517322032012d0610026134c0d781190a4209a404a85b90b7607ac15d80e504e2033c00a80248027018c04280130356002c4d6823307fe41841e7854d1e42046478b84f7004e022429f824881131eec0d7830b21623f3466f40279932327c2198c02802702140318013004e027c044816e813f048404f8139051614cc04388f11cce05c46b7409f835e0e8416f9118810b036c042853f00262374044c05d1685021606d80c9034606ac29f800b04660f3c2a68ca280c7018c04281a90192068402e817109162cfc7798b36810b06bc042845301fa00f40e582b700821da413b408580c6021404488df00ba14845a0408982e2124424581d711de)) (q (ReplayFast.packedGroup 6 0x8aa009c01b000e003c00a8427001606b40008c3d0022441c5e48013001a074c21b800903de085400b823703ba023467581c1162d006e003800f002a109c00581ad000230f400891071792003459980131dce057475b851300dd0066003800b035a31f405c4015802a002c0038c7c802b001c00784270002002433681090215004e000800f001606b401c800d0022002400383ff079e0e548838ffd084e2f2478c9075071601443b1830d003a088c1158237179632546438b87191e00d42f98174801f00340088001001606b40e98009000e107c0078efb00fa42d400980050102006400d81fd1e2e00540eb401b8002004400581ad03a6107c0098030803300040068011001606b40e9800f083e004c00280af03fa03ca009c00f001a2e545f58e0f1dde075c05781fc801f0044000800b035a074c0068013067a107c00785bd03be001c16a80b90012001404082150116005c0ee90610df6308200bc00d0471003e008800b035a001c7e88de107fe003a009c00d0022000400581ad03a6107c5ca8009001e37e401b80f2801f0044005800d000206b40e98b95083e00145f58eef014e007a006c00905ae003c0af80f90019003e095800d8022002c00081ad03a60b5c0f88009000e069420f91270619002e006805521b6003400580090002003c00281ef083e114c01484910046042a007d061002200cc006800b00120004009800f083e00da007c00b20c2078400880330012001c0008039084e3ddc198800f0042092410a84910dc9004e0088033001200043b481fd02150036005800700020044560842300ce114c00680331df5003e65f8cb108b63192006c0710016001c00084210056019a005c00b03ae3dfc0ce8133008200240008011001a003c0098f770102396403e801587fe441c1d98237058a10141154013800e3ddc213400f8002019c00581d71efe00240ce8769023e0012006c00b03ae3dfc0ce8009000203cc0028067083e1da4085400b80820024000800b07d203cc1f681ef004209240b8853f1b59002e24180070016059c24f8f7f06fa0104004800120c207bc12490ad0431002e098849e8013001c008800b03320b5c00481f900660d84002841f001a050c09781f6801b066400880090066002c0fc83610002060401482d7000a107c10d8703003201d40e640098016001c21084231c9a0052003c001002215d40f680070016066486d803e800f0044000803d03da001c00480f5006d0026003803d000215d42298011082607b40028beb21c6024c06a4007800215d400881d308360b5c10d810a800301340088009001e005c00680010016034c002801b208e0d1c0ec4001809a003c00b809b0022004c37d8127005a00940028421006608942098e5900020ffc8838d870486016c0038491049632e2012c00f002e004c093802d01361bec026800d0012014c20e8043064a382402280268027013400780170136014c2118577163a02a2007c04d00a601c470690e30016104c0578109015201340388e0d0826014c87180af021208b40059087085e03ac009800e802f004400b903f004a00bc07c80fb007600fe019800480770024029841d09c20c3412e8144805f0b5c008903f009a014c2148165064a13841df8ecc804b004400b903f009a002c01290f70851009616b800b00c63bf416f8011207e0e740308009009a03ec00a801b084200041f78f5f086a00ba00bc053002e117c012800b048a066c6a5817d1f11009600b80250df6386c0218030804b005c0758009009a00ec0028025066210740358239042208540f584bd09b100ee01f801708be00240088045083a373c6e8803b07fe2eec88385bd04e5011678b802d044a014c026801108420a64883804d158210840f584dd038e00440ec872500d204b201fc01708be014c05682ed057a081c392841d006341840024017809a005c018817b0ed202a2018c01705da014c018800b02fa034415e4031809a10a400b82ed2092384400480af019a3ef4088803f00b2418402680250062084201fc2ed08a6063a00bc04d0846104c084803e8013013400b809701423d8c0848009007f066c0544027804a009c01040398e7a0ffa01bc453010200842488da91b2a070c5b6401f807a2fac00f81d6805b00f40268ac108420444008819d03ae3bec0aa8321009616fc1db80ee805336ec5b681c11b51007e1f48beb0059006e0058071002a0012008c05700360044005823300cd0046008801f00ba015c00d83bb160a008e02287690fb6008200fc0570036237412680f71975004600f80110b72015c00d80d7006e00a421080b7007a008c040845303d2092c0324029803e00442dc8763003627bc02b80d7009e0d0c20e80490af200e44d386af01c201cc01f80fd08a6049c738819f008e017c1458028807f1074036803e80e7015c2dc8ee702ba02cc289822d00df2efc02f406d80ae006c01580268073013c02b801b0022035c00f841d009216e42dd8e4d00ce089483083bd1e2e04dc03982530495007e00885b90ec6006c4f78057022210a42118453071215dc20980391c9a019c8308f77077a363c3a6801e8073015c02789e2806f004402b801b01ae00dc0f4820b0072019401e803e80cb015c037403f802216e43b1801b1582108402b804f033a075c0708f77061a019a01cc01b1d46) (ReplayFast.packedGroup 2 0x13001602bc0008e0f000e3e7a000c0130452004c007800d002200040049061000a07bc198800305aa3df410a8219002a085c4e38539020900560098b7700070004004800b035a004c83081ef000a026c056800d000e000c00c823701fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25861 : (runProg 6 (evenMask 217) (s25861,get4 s25861 0) p25861).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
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
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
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
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h52 h54 h56 h63 h64 h68 h76 h84 h90 h91 h93 h100 h106 h107 h110 h112 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s25861 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4909 u84 84) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z943 u27 27),(R (R Z5656 u100 100) u112 112),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R (R Z2078 u100 100) u112 112),Z7191,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,Z3390⟩,⟨⟨Z288,(R Z5047 u117 117),Z288,Z288⟩,⟨(R u56 Z1189 56),Z5826,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u62 Z2368 62),(R Z7401 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3671⟩,⟨⟨(R u12 Z497 12),(R Z5195 u90 90),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1640,(R Z6789 u68 68),Z1640,Z1640⟩,⟨Z2643,Z7584,Z2643,Z2643⟩,Z3877⟩,⟨⟨(R u71 Z740 71),(R (R Z5364 u90 90) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1893,Z6926,Z1893,Z1893⟩,⟨Z3018,(R Z7767 u28 28),Z3018,Z3018⟩,(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4939 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u93 Z1060 93),(R (R Z5687 u100 100) u112 112),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z7213 u52 52),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,Z3458⟩,⟨⟨(R u71 Z324 71),(R (R Z5077 u84 84) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1245 57),(R Z6493 u28 28),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R Z7451 u28 28) u52 52),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3739⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z5247 u100 100),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u65 Z1692 65),(R (R Z6816 u52 52) u68 68),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z7633 u28 28),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,Z4071⟩,⟨⟨(R u12 Z776 12),(R Z5395 u90 90),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1933,(R Z6994 u28 28),Z1933,Z1933⟩,⟨Z3105,Z7826,Z3105,Z3105⟩,(R (R Z4488 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4989,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1115,Z5726,Z1115,Z1115⟩,⟨(R u12 Z2251 12),(R Z7256 u28 28),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3530⟩,⟨⟨(R u7 Z340 7),(R (R Z5127 u84 84) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z6731 u68 68),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2512 57),(R Z7488 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3784⟩,⟨⟨Z665,(R Z5280 u107 107),Z665,Z665⟩,⟨(R u106 Z1755 106),(R (R (R Z6846 u28 28) u52 52) u68 68),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u56 Z2832 56),Z7713,(R u56 Z2832 56),(R u56 Z2832 56)⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R u1 Z828 1),(R (R Z5594 u100 100) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1971 u110 110),(R Z7051 u52 52),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u63 Z3231 63),(R Z7849 u52 52),(R u63 Z3231 63),(R u63 Z3231 63)⟩,(R (R Z4594 u107 107) u112 112)⟩⟩,⟨⟨⟨Z194,(R Z5021 u107 107),Z194,Z194⟩,⟨(R u7 Z1143 7),(R Z5794 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2319 u61 61),(R Z7290 u52 52),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3616⟩,⟨⟨(R u65 Z418 65),(R (R Z5160 u84 84) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u63 Z1562 63),(R Z6756 u68 68),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2598,Z7539,Z2598,Z2598⟩,Z3833⟩,⟨⟨(R Z702 u110 110),(R Z5308 u117 117),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z6874 u68 68),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u57 Z2935 57),(R Z7745 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4263 u90 90)⟩,⟨⟨Z887,Z5626,Z887,Z887⟩,⟨(R u71 Z2013 71),(R (R Z7135 u28 28) u52 52),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3337,Z4641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4914 u84 84) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z971,(R Z5661 u100 100),Z971,Z971⟩,⟨Z2083,Z7198,Z2083,Z2083⟩,Z3427⟩,⟨⟨Z292,(R Z5060 u84 84),Z292,Z292⟩,⟨(R u56 Z1197 56),(R Z5838 u112 112),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2406,(R Z7413 u28 28),Z2406,Z2406⟩,Z3689⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5200 u90 90),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1646,(R Z6794 u68 68),Z1646,Z1646⟩,⟨Z2647,(R Z7590 u28 28),Z2647,Z2647⟩,Z3881⟩,⟨⟨(R u71 Z748 71),(R (R Z5369 u90 90) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1902,Z6955,Z1902,Z1902⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7801 u52 52),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4435 u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4944 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1079,(R (R Z5694 u100 100) u117 117),Z1079,Z1079⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z7222,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,Z3500⟩,⟨⟨(R u71 Z328 71),(R (R Z5082 u84 84) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1312 u28 28),Z6705,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2459,Z7469,Z2459,Z2459⟩,Z3758⟩,⟨⟨(R u93 Z628 93),(R Z5252 u100 100),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u65 Z1700 65),(R Z6831 u68 68),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7679,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4091⟩,⟨⟨(R Z805 u76 76),(R (R Z5401 u90 90) u112 112),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1945 u54 54),Z7011,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z3115,(R Z7830 u52 52),Z3115,Z3115⟩,(R (R Z4499 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4995 u100 100) u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1123,(R Z5732 u112 112),Z1123,Z1123⟩,⟨(R u12 Z2261 12),Z7267,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3546⟩,⟨⟨(R u7 Z344 7),(R (R Z5132 u84 84) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R u93 (R Z1495 u89 89) 93) u125 125),(R Z6741 u68 68),(R (R u93 (R Z1495 u89 89) 93) u125 125),(R (R u93 (R Z1495 u89 89) 93) u125 125)⟩,⟨(R u121 Z2535 121),(R Z7499 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3803⟩,⟨⟨(R Z675 u30 30),Z5286,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R Z1761 u100 100),(R Z6856 u68 68),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7723,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R (R Z4175 u84 84) u117 117)⟩,⟨⟨(R u65 Z849 65),(R Z5601 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1976 u110 110),Z7079,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z4604 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5025 u107 107) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5800 u107 107) u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2334,(R Z7343 u28 28),Z2334,Z2334⟩,Z3620⟩,⟨⟨(R u65 Z431 65),(R Z5167 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u93 Z1581 93),(R Z6760 u68 68),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2607 u122 122),Z7548,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3859⟩,⟨⟨(R u7 Z707 7),(R (R Z5345 u90 90) u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1822,(R (R Z6879 u52 52) u68 68),Z1822,Z1822⟩,⟨(R u57 Z2941 57),(R Z7750 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4271 u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5632 u112 112),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2021 71),Z7154,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3353,(R Z4655 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4921 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5675 u100 100) u107 107),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7202,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3443⟩,⟨⟨Z296,(R Z5065 u84 84),Z296,Z296⟩,⟨Z1203,(R Z5845 u112 112),Z1203,Z1203⟩,⟨(R u63 Z2413 63),Z7439,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3716⟩,⟨⟨(R u12 Z551 12),(R Z5235 u100 100),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1652,(R Z6801 u68 68),Z1652,Z1652⟩,⟨Z2658,(R Z7594 u28 28),Z2658,Z2658⟩,Z3885⟩,⟨⟨Z758,(R (R Z5384 u90 90) u107 107),Z758,Z758⟩,⟨(R Z1922 u117 117),Z6976,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7810 u52 52),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩,(R Z4455 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4950 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5703 u100 100) u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2204,Z7243,Z2204,Z2204⟩,Z3510⟩,⟨⟨(R u71 Z332 71),(R Z5116 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1375 91),(R Z6718 u68 68),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2472,(R Z7477 u52 52),Z2472,Z2472⟩,Z3762⟩,⟨⟨(R u93 Z641 93),Z5260,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1712,(R (R Z6837 u52 52) u68 68),Z1712,Z1712⟩,⟨(R u126 Z2815 126),(R Z7693 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4123 u84 84)⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R Z5410 u90 90),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1951,Z7026,Z1951,Z1951⟩,⟨(R Z3119 u122 122),(R Z7838 u52 52),(R Z3119 u122 122),(R Z3119 u122 122)⟩,Z4521⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5000 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1127,Z5741,Z1127,Z1127⟩,⟨Z2295,Z7275,Z2295,Z2295⟩,Z3566⟩,⟨⟨(R u71 Z368 71),(R Z5140 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),(R Z6748 u68 68),(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨(R u121 Z2548 121),Z7515,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3823⟩,⟨⟨Z680,(R Z5292 u112 112),Z680,Z680⟩,⟨Z1773,(R Z6862 u68 68),Z1773,Z1773⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7728 u52 52),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4191 u90 90)⟩,⟨⟨Z864,Z5606,Z864,Z864⟩,⟨(R u7 Z1986 7),Z7102,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3317,(R Z4615 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5032 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5807 u107 107) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7381 u52 52),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3644⟩,⟨⟨(R u12 Z452 12),(R (R Z5173 u84 84) u112 112),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z6769 u28 28) u68 68),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2612 u122 122),Z7558,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3863⟩,⟨⟨(R u7 Z719 7),(R (R Z5352 u90 90) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1829,Z6896,Z1829,Z1829⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7754 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R Z4283 u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5638,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u56 Z2036 56),Z7163,(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3375,(R Z4667 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4930 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1044 u29 29),(R Z5681 u100 100),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u106 Z2164 106),Z7207,(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3452⟩,⟨⟨(R u71 Z319 71),(R (R Z5069 u84 84) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5961 u68 68),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z7446 u28 28),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3733⟩,⟨⟨(R u12 Z559 12),(R Z5240 u112 112),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u1 Z1663 1),(R (R Z6808 u28 28) u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2663,Z7613,Z2663,Z2663⟩,(R Z3939 u107 107)⟩,⟨⟨(R u12 Z771 12),(R (R Z5390 u90 90) u112 112),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1926,Z6988,Z1926,Z1926⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7821 u52 52),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R (R Z4478 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4984 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1106,(R Z5720 u107 107),Z1106,Z1106⟩,⟨Z2247,(R Z7252 u28 28),Z2247,Z2247⟩,Z3522⟩,⟨⟨(R u7 Z336 7),(R Z5121 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 (R Z1390 u89 89) 91),(R Z6722 u68 68),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨(R Z2479 u64 64),Z7483,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3776⟩,⟨⟨Z653,Z5266,Z653,Z653⟩,⟨(R Z1737 u42 42),(R (R Z6842 u28 28) u68 68),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2825,Z7705,Z2825,Z2825⟩,(R (R Z4144 u84 84) u100 100)⟩,⟨⟨(R u1 Z817 1),(R Z5590 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1957,Z7044,Z1957,Z1957⟩,⟨(R u126 Z3201 126),Z7845,(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R Z4527 u112 112)⟩⟩,⟨⟨⟨(R u12 Z156 12),Z5006,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u7 Z1135 7),(R (R Z5789 u107 107) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2306,(R Z7285 u52 52),Z2306,Z2306⟩,Z3611⟩,⟨⟨(R u1 Z389 1),(R Z5146 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1541 126),(R Z6752 u68 68),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2585 u54 54),(R Z7523 u28 28),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3829⟩,⟨⟨Z689,Z5298,Z689,Z689⟩,⟨Z1791,(R (R Z6867 u52 52) u68 68),Z1791,Z1791⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z7741 u28 28),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩,Z4209⟩,⟨⟨Z877,(R Z5620 u107 107),Z877,Z877⟩,⟨(R u7 Z1995 7),(R Z7129 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3326,(R Z4624 u112 112)⟩⟩,⟨⟨⟨Z268,(R (R Z5038 u112 112) u117 117),Z268,Z268⟩,⟨(R u71 Z1174 71),(R Z5818 u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u62 Z2356 62),Z7392,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3661⟩,⟨⟨(R u106 Z473 106),(R Z5181 u84 84),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6782 u68 68),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2635 u52 52),(R Z7564 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3873⟩,⟨⟨(R u7 Z725 7),(R (R Z5357 u90 90) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1839 u52 52),Z6910,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R Z7761 u28 28) u52 52),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩,(R Z4291 u90 90)⟩,⟨⟨(R Z938 u27 27),Z5645,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u56 Z2047 56),(R Z7170 u52 52),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3384,(R Z4715 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4910 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z954 91),(R Z5657 u100 100),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z7192 u28 28),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3412⟩,⟨⟨Z289,Z5049,Z289,Z289⟩,⟨(R u56 Z1191 56),(R Z5828 u117 117),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2401,Z7407,Z2401,Z2401⟩,Z3672⟩,⟨⟨(R u12 Z500 12),(R (R Z5196 u90 90) u100 100),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1641,(R Z6790 u68 68),Z1641,Z1641⟩,⟨Z2644,(R Z7586 u52 52),Z2644,Z2644⟩,Z3878⟩,⟨⟨(R u71 Z742 71),(R Z5365 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1894,Z6934,Z1894,Z1894⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7768 u28 28) u52 52),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4424 u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4940 u90 90) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1072 u117 117),(R (R Z5688 u100 100) u112 112),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z7216,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,Z3488⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1309 u28 28) u30 30),Z6529,(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨Z2455,(R Z7452 u28 28),Z2455,Z2455⟩,Z3741⟩,⟨⟨Z599,(R (R Z5249 u100 100) u107 107),Z599,Z599⟩,⟨(R u65 Z1694 65),(R Z6818 u68 68),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z7639,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,Z4079⟩,⟨⟨(R u12 Z777 12),(R (R Z5397 u90 90) u112 112),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1935,(R Z6997 u28 28),Z1935,Z1935⟩,⟨Z3106,Z7827,Z3106,Z3106⟩,(R Z4490 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4991 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1118,Z5727,Z1118,Z1118⟩,⟨(R u12 Z2252 12),Z7258,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3531⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5129 u84 84) u100 100) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u93 Z1475 93),(R Z6733 u68 68),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R u57 Z2518 57),(R Z7491 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3787⟩,⟨⟨Z667,(R (R Z5281 u107 107) u117 117),Z667,Z667⟩,⟨(R u106 Z1756 106),(R (R Z6847 u28 28) u68 68),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u63 (R u56 Z2833 56) 63),Z7714,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,(R (R Z4161 u84 84) u112 112)⟩,⟨⟨(R u65 Z840 65),(R Z5596 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1972 u110 110),(R Z7072 u28 28),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7850,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,(R (R Z4595 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5022 u107 107) u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5796 u107 107) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2320 u61 61),Z7302,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3617⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u63 Z1563 63),(R Z6757 u68 68),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2599,Z7541,Z2599,Z2599⟩,Z3835⟩,⟨⟨(R Z703 u110 110),(R (R Z5340 u90 90) u100 100),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1817 u107 107),(R Z6875 u68 68),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2936 57),(R (R Z7746 u28 28) u52 52),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z4266 u90 90) u100 100)⟩,⟨⟨Z897,Z5627,Z897,Z897⟩,⟨(R u71 Z2016 71),Z7141,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3341,Z4642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4915 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z973,(R (R Z5672 u100 100) u107 107),Z973,Z973⟩,⟨(R u57 Z2095 57),Z7199,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3434⟩,⟨⟨Z293,(R (R Z5061 u84 84) u100 100),Z293,Z293⟩,⟨(R u56 Z1200 56),(R (R Z5839 u112 112) u117 117),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u63 Z2407 63),Z7418,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3690⟩,⟨⟨(R u12 Z547 12),(R (R Z5201 u90 90) u112 112),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1649,(R Z6795 u68 68),Z1649,Z1649⟩,⟨Z2648,(R Z7591 u28 28),Z2648,Z2648⟩,Z3882⟩,⟨⟨(R u71 Z749 71),(R Z5371 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1919,(R Z6957 u52 52),Z1919,Z1919⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7802,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,Z4437⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4945 u90 90) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1082,(R Z5696 u100 100),Z1082,Z1082⟩,⟨Z2194,Z7227,Z2194,Z2194⟩,Z3501⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z6714 u68 68),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2461,Z7470,Z2461,Z2461⟩,Z3759⟩,⟨⟨(R u93 Z631 93),(R Z5253 u100 100),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u65 Z1701 65),(R Z6832 u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7689 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4094 u112 112)⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R Z5404 u90 90) u117 117),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R Z1948 u54 54),Z7015,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z3116,Z7831,Z3116,Z3116⟩,(R Z4506 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4996 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1124,(R (R Z5734 u112 112) u117 117),Z1124,Z1124⟩,⟨(R u12 Z2262 12),(R Z7270 u52 52),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3547⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5134 u84 84) u100 100) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R u93 (R Z1496 u89 89) 93) u125 125),(R Z6743 u68 68),(R (R u93 (R Z1496 u89 89) 93) u125 125),(R (R u93 (R Z1496 u89 89) 93) u125 125)⟩,⟨(R u121 Z2541 121),Z7508,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3805⟩,⟨⟨(R Z676 u30 30),Z5287,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1767,(R Z6858 u68 68),Z1767,Z1767⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7724,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R Z4181 u84 84)⟩,⟨⟨(R u65 Z853 65),Z5602,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1977,(R Z7080 u52 52),Z1977,Z1977⟩,(R u63 (R Z3237 u61 61) 63),(R (R Z4607 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5029 u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5802 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2336,(R Z7354 u28 28),Z2336,Z2336⟩,Z3635⟩,⟨⟨Z440,(R (R Z5168 u84 84) u117 117),Z440,Z440⟩,⟨(R u93 (R u91 Z1590 91) 93),(R Z6761 u68 68),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R Z2608 u122 122),(R Z7550 u52 52),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3860⟩,⟨⟨(R u7 Z713 7),(R Z5346 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1823,(R Z6880 u68 68),Z1823,Z1823⟩,⟨(R u57 Z2945 57),(R Z7751 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4272 u90 90)⟩,⟨⟨(R Z913 u84 84),(R Z5633 u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2022 71),Z7155,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3359,(R (R Z4658 u112 112) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4924,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R (R Z5676 u100 100) u107 107) u117 117),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7203,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3446⟩,⟨⟨Z298,(R (R Z5066 u84 84) u112 112),Z298,Z298⟩,⟨Z1222,(R (R Z5848 u112 112) u117 117),Z1222,Z1222⟩,⟨(R u63 Z2417 63),Z7440,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3719⟩,⟨⟨(R u12 Z553 12),Z5236,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1654,(R Z6802 u68 68),Z1654,Z1654⟩,⟨Z2659,(R (R Z7595 u28 28) u52 52),Z2659,Z2659⟩,Z3886⟩,⟨⟨Z761,(R (R Z5385 u90 90) u107 107),Z761,Z761⟩,⟨(R Z1923 u117 117),Z6978,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7813 u52 52),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩,Z4462⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4979 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5717 u107 107),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2207,Z7244,Z2207,Z2207⟩,Z3512⟩,⟨⟨(R u71 Z333 71),(R (R Z5118 u84 84) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u91 Z1376 91),(R Z6719 u68 68),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2475 u64 64),Z7479,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3763⟩,⟨⟨(R u93 Z644 93),(R Z5261 u112 112),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1724,(R Z6838 u68 68),Z1724,Z1724⟩,⟨(R u126 Z2816 126),(R Z7694 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z5413 u90 90) u117 117),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1953,(R Z7029 u52 52),Z1953,Z1953⟩,⟨(R Z3120 u122 122),Z7841,(R Z3120 u122 122),(R Z3120 u122 122)⟩,Z4523⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5003 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1128,(R Z5743 u117 117),Z1128,Z1128⟩,⟨Z2297,(R Z7276 u52 52),Z2297,Z2297⟩,Z3568⟩,⟨⟨(R u71 Z369 71),(R (R Z5141 u84 84) u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z6749 u68 68),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2560,Z7518,Z2560,Z2560⟩,Z3826⟩,⟨⟨Z683,(R Z5293 u112 112),Z683,Z683⟩,⟨Z1787,(R Z6864 u68 68),Z1787,Z1787⟩,⟨(R (R Z2877 u117 117) u127 127),Z7731,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4203⟩,⟨⟨Z866,(R Z5617 u107 107),Z866,Z866⟩,⟨(R u7 Z1987 7),(R Z7118 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3319,(R Z4621 u112 112)⟩⟩,⟨⟨⟨Z247,Z5034,Z247,Z247⟩,⟨(R u71 Z1169 71),(R Z5809 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7387,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3645⟩,⟨⟨(R u12 Z454 12),(R (R (R Z5174 u84 84) u112 112) u117 117),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z6777 u52 52) u68 68),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2613,(R Z7559 u52 52),Z2613,Z2613⟩,Z3864⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1831,Z6903,Z1831,Z1831⟩,⟨(R u121 Z2955 121),(R Z7755 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4285 u90 90) u112 112)⟩,⟨⟨Z917,(R Z5639 u117 117),Z917,Z917⟩,⟨Z2041,Z7164,Z2041,Z2041⟩,Z3378,(R Z4679 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4931,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1049 u29 29),(R Z5682 u100 100),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u106 Z2166 106),Z7208,(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3454⟩,⟨⟨(R u71 Z320 71),(R Z5071 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1232 u120 120),Z6057,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z7448 u28 28),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,Z3735⟩,⟨⟨(R u12 Z561 12),Z5241,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u1 Z1666 1),(R Z6811 u68 68),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2665,Z7614,Z2665,Z2665⟩,(R Z4049 u84 84)⟩,⟨⟨Z772,(R Z5391 u90 90),Z772,Z772⟩,⟨Z1928,(R Z6990 u52 52),Z1928,Z1928⟩,⟨(R (R Z3094 u28 28) u64 64),Z7823,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R (R Z4479 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4985,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1108,(R (R Z5721 u107 107) u117 117),Z1108,Z1108⟩,⟨Z2248,(R Z7253 u28 28),Z2248,Z2248⟩,Z3524⟩,⟨⟨(R u7 Z337 7),(R Z5122 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 (R Z1391 u89 89) 91),(R Z6725 u68 68),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨(R Z2480 u64 64),(R Z7484 u52 52),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3778⟩,⟨⟨Z654,(R Z5277 u107 107),Z654,Z654⟩,⟨(R u106 Z1743 106),(R (R Z6843 u28 28) u68 68),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u56 Z2826 56),Z7707,(R u56 Z2826 56),(R u56 Z2826 56)⟩,(R Z4145 u84 84)⟩,⟨⟨(R u1 Z823 1),(R (R Z5591 u100 100) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1962,Z7048,Z1962,Z1962⟩,⟨(R u126 Z3203 126),(R Z7846 u52 52),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4528 u112 112)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z5007,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u7 Z1137 7),(R Z5790 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2310,Z7287,Z2310,Z2310⟩,Z3613⟩,⟨⟨(R u1 Z392 1),(R (R Z5157 u84 84) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1542 126),(R Z6753 u68 68),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z7524 u28 28),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3830⟩,⟨⟨Z690,(R Z5299 u117 117),Z690,Z690⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z6868 u68 68),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R Z7742 u28 28),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩,Z4210⟩,⟨⟨Z879,(R (R Z5621 u107 107) u117 117),Z879,Z879⟩,⟨(R u71 Z2007 71),(R Z7130 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3328,Z4630⟩⟩,⟨⟨⟨Z269,(R Z5040 u112 112),Z269,Z269⟩,⟨(R u71 Z1175 71),(R (R Z5819 u112 112) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u62 Z2358 62),(R Z7393 u52 52),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3663⟩,⟨⟨(R u106 Z484 106),(R (R Z5183 u84 84) u117 117),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1634,(R (R Z6783 u28 28) u68 68),Z1634,Z1634⟩,⟨(R Z2638 u52 52),(R Z7568 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3874⟩,⟨⟨(R u71 Z733 71),(R (R Z5358 u90 90) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1844 u52 52),Z6911,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7762 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4297 u90 90) u117 117)⟩,⟨⟨Z940,(R Z5648 u117 117),Z940,Z940⟩,⟨(R u56 Z2049 56),(R Z7172 u52 52),(R u56 Z2049 56),(R u56 Z2049 56)⟩,Z3385,(R Z4904 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4912 u84 84) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z958 91),(R Z5658 u100 100),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z7195,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,Z3420⟩,⟨⟨Z290,(R Z5052 u117 117),Z290,Z290⟩,⟨Z1193,Z5830,Z1193,Z1193⟩,⟨Z2402,Z7408,Z2402,Z2402⟩,Z3675⟩,⟨⟨(R Z519 u27 27),(R Z5197 u90 90),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1642,(R (R Z6791 u52 52) u68 68),Z1642,Z1642⟩,⟨Z2645,(R Z7588 u28 28),Z2645,Z2645⟩,Z3879⟩,⟨⟨(R u71 Z745 71),(R (R Z5366 u90 90) u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1898,Z6940,Z1898,Z1898⟩,⟨(R u57 Z3020 57),Z7798,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4427⟩⟩,⟨⟨⟨Z35,(R Z4941 u90 90),Z35,Z35⟩,⟨Z1076,(R (R (R Z5689 u100 100) u112 112) u117 117),Z1076,Z1076⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z7217 u28 28),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,Z3491⟩,⟨⟨(R u71 Z326 71),(R (R Z5080 u84 84) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z6565 u28 28),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2456,Z7463,Z2456,Z2456⟩,Z3754⟩,⟨⟨(R Z620 u29 29),(R Z5250 u100 100),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u65 Z1695 65),(R (R Z6829 u28 28) u68 68),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z7641 u52 52),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,(R Z4086 u107 107)⟩,⟨⟨Z787,(R (R Z5398 u90 90) u112 112),Z787,Z787⟩,⟨Z1937,(R (R Z6999 u28 28) u52 52),Z1937,Z1937⟩,⟨Z3107,(R Z7828 u52 52),Z3107,Z3107⟩,(R Z4492 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4993 u100 100) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1119,(R Z5728 u117 117),Z1119,Z1119⟩,⟨Z2259,Z7261,Z2259,Z2259⟩,Z3534⟩,⟨⟨(R u7 Z342 7),(R (R Z5130 u84 84) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u93 Z1481 93),(R (R Z6738 u28 28) u68 68),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u57 Z2524 57),Z7494,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3789⟩,⟨⟨Z670,(R Z5283 u107 107),Z670,Z670⟩,⟨Z1757,(R Z6852 u68 68),Z1757,Z1757⟩,⟨(R u63 (R u56 Z2834 56) 63),Z7715,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,(R (R Z4162 u84 84) u112 112)⟩,⟨⟨(R u65 Z843 65),(R Z5599 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1974 u110 110),Z7075,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7851 u52 52),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5023 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5797 u107 107) u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2321 u61 61),(R Z7305 u52 52),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3618⟩,⟨⟨(R u65 Z424 65),(R (R Z5165 u84 84) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1574 u27 27) u29 29),(R Z6758 u68 68),(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩,⟨Z2602,Z7543,Z2602,Z2602⟩,Z3854⟩,⟨⟨(R Z704 u110 110),(R (R Z5343 u90 90) u107 107),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1819,(R (R Z6876 u52 52) u68 68),Z1819,Z1819⟩,⟨(R u57 Z2939 57),(R Z7747 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4267 u90 90) u100 100)⟩,⟨⟨Z909,(R Z5628 u117 117),Z909,Z909⟩,⟨(R u71 Z2018 71),Z7147,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3351,Z4643⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4916 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z976,(R (R (R Z5673 u100 100) u107 107) u112 112),Z976,Z976⟩,⟨(R u57 Z2102 57),(R Z7200 u52 52),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3437⟩,⟨⟨Z294,(R Z5062 u84 84),Z294,Z294⟩,⟨(R u56 Z1201 56),(R Z5841 u112 112),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2408,(R Z7421 u52 52),Z2408,Z2408⟩,Z3691⟩,⟨⟨(R u12 Z548 12),(R Z5202 u90 90),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1650,(R (R Z6796 u28 28) u68 68),Z1650,Z1650⟩,⟨Z2649,(R Z7592 u28 28),Z2649,Z2649⟩,Z3883⟩,⟨⟨(R u71 Z751 71),(R (R Z5382 u90 90) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1920 u117 117),(R Z6961 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z3032 57),(R Z7806 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4439⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4946 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1088,(R (R Z5698 u100 100) u117 117),Z1088,Z1088⟩,⟨Z2196,(R Z7238 u28 28),Z2196,Z2196⟩,Z3505⟩,⟨⟨(R u71 Z330 71),(R (R Z5086 u84 84) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 Z1372 91),(R Z6716 u68 68),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2463,(R Z7472 u52 52),Z2463,Z2463⟩,Z3760⟩,⟨⟨Z632,(R (R Z5254 u100 100) u117 117),Z632,Z632⟩,⟨(R u65 Z1703 65),(R Z6834 u68 68),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7690 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4107 u117 117)⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R Z5406 u90 90),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨(R Z1949 u54 54),Z7018,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨Z3117,(R Z7832 u52 52),Z3117,Z3117⟩,(R Z4508 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4997 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1125,(R Z5736 u112 112),Z1125,Z1125⟩,⟨(R Z2263 u42 42),Z7273,(R Z2263 u42 42),(R Z2263 u42 42)⟩,Z3563⟩,⟨⟨(R u71 Z363 71),(R (R Z5136 u84 84) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z6744 u68 68),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u121 Z2542 121),(R Z7510 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3806⟩,⟨⟨(R Z677 u30 30),(R Z5288 u117 117),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1768,(R Z6859 u68 68),Z1768,Z1768⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7725 u52 52),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R Z4182 u84 84)⟩,⟨⟨(R u65 Z856 65),Z5603,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1981 7),Z7090,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3303 126),(R Z4613 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5030,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5803 u107 107) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2339,(R Z7357 u28 28),Z2339,Z2339⟩,Z3641⟩,⟨⟨(R u12 Z443 12),(R Z5170 u84 84),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R (R Z6762 u52 52) u68 68),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R Z2610 u122 122),Z7551,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3861⟩,⟨⟨(R u7 Z714 7),(R (R Z5348 u90 90) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1825,(R (R Z6881 u52 52) u68 68),Z1825,Z1825⟩,⟨(R u57 Z2946 57),(R (R Z7752 u28 28) u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4278 u90 90) u107 107)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5634 u112 112) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),(R Z7156 u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3372,(R (R Z4659 u112 112) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4925 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5678 u100 100) u107 107),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u121 Z2126 121),Z7204,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3447⟩,⟨⟨(R u7 Z317 7),(R Z5067 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1229 u84 84),(R Z5858 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2423,(R Z7442 u52 52),Z2423,Z2423⟩,Z3722⟩,⟨⟨(R u12 Z555 12),(R Z5238 u107 107),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1655,(R Z6803 u68 68),Z1655,Z1655⟩,⟨Z2660,(R Z7596 u28 28),Z2660,Z2660⟩,Z3899⟩,⟨⟨(R u12 Z765 12),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1924,(R Z6980 u52 52),Z1924,Z1924⟩,⟨Z3071,(R Z7815 u52 52),Z3071,Z3071⟩,Z4463⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4982 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5718 u107 107) u112 112),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2212,Z7245,Z2212,Z2212⟩,Z3515⟩,⟨⟨Z334,(R Z5119 u84 84),Z334,Z334⟩,⟨(R u91 (R Z1388 u89 89) 91),(R Z6720 u68 68),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨(R Z2477 u64 64),Z7480,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3764⟩,⟨⟨Z647,Z5262,Z647,Z647⟩,⟨(R Z1734 u42 42),(R (R Z6840 u28 28) u68 68),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u126 Z2818 126),(R (R Z7695 u28 28) u52 52),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4139 u84 84)⟩,⟨⟨Z811,(R Z5587 u100 100),Z811,Z811⟩,⟨Z1954,Z7038,Z1954,Z1954⟩,⟨(R Z3121 u122 122),Z7843,(R Z3121 u122 122),(R Z3121 u122 122)⟩,Z4524⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5004,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1129,Z5745,Z1129,Z1129⟩,⟨Z2299,Z7283,Z2299,Z2299⟩,Z3570⟩,⟨⟨(R u71 Z370 71),(R Z5142 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z6750 u68 68),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R (R Z2581 u52 52) u54 54),Z7519,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3827⟩,⟨⟨Z684,(R (R Z5294 u112 112) u117 117),Z684,Z684⟩,⟨Z1788,(R Z6865 u68 68),Z1788,Z1788⟩,⟨(R u56 Z2888 56),(R Z7732 u52 52),(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R Z4206 u100 100)⟩,⟨⟨Z873,(R (R Z5618 u107 107) u112 112),Z873,Z873⟩,⟨(R u7 Z1990 7),Z7123,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3321,(R Z4622 u112 112)⟩⟩,⟨⟨⟨Z263,(R Z5036 u112 112),Z263,Z263⟩,⟨(R u71 Z1171 71),(R (R Z5812 u107 107) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7388,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3651⟩,⟨⟨Z457,(R Z5178 u84 84),Z457,Z457⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z6779 u68 68),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2632,Z7561,Z2632,Z2632⟩,Z3866⟩,⟨⟨(R u7 Z722 7),(R (R Z5355 u90 90) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1833,Z6905,Z1833,Z1833⟩,⟨(R u121 Z2956 121),(R Z7759 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4287 u90 90) u112 112)⟩,⟨⟨Z921,Z5641,Z921,Z921⟩,⟨(R u56 Z2042 56),(R Z7165 u52 52),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3380,(R Z4695 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4933 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1051 93),(R (R Z5683 u100 100) u117 117),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u106 Z2171 106),Z7210,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3455⟩,⟨⟨(R u71 Z321 71),(R (R Z5075 u84 84) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6081,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z7449 u28 28),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3737⟩,⟨⟨(R u12 Z564 12),Z5242,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u1 Z1672 1),(R Z6813 u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2694,Z7623,Z2694,Z2694⟩,(R Z4051 u84 84)⟩,⟨⟨Z774,(R Z5392 u90 90),Z774,Z774⟩,⟨Z1929,Z6991,Z1929,Z1929⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7824,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,(R (R Z4480 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4986,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1110,(R Z5723 u107 107),Z1110,Z1110⟩,⟨(R u12 Z2249 12),(R Z7254 u28 28),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3527⟩,⟨⟨(R u7 Z338 7),(R (R Z5123 u84 84) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 (R Z1393 u89 89) 91),(R Z6726 u68 68),(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨Z2507,Z7485,Z2507,Z2507⟩,Z3780⟩,⟨⟨Z661,(R (R Z5278 u107 107) u112 112),Z661,Z661⟩,⟨Z1744,(R (R Z6844 u28 28) u68 68),Z1744,Z1744⟩,⟨(R u63 (R u56 Z2827 56) 63),Z7708,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,(R Z4146 u84 84)⟩,⟨⟨(R u1 Z825 1),(R Z5592 u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1963,Z7049,Z1963,Z1963⟩,⟨(R u126 Z3208 126),Z7847,(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z5008 u117 117),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u7 Z1139 7),(R Z5791 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2316 u61 61),(R Z7288 u52 52),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3614⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5158 u84 84) u107 107) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1546 126),(R (R Z6754 u28 28) u68 68),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2589,(R Z7527 u28 28),Z2589,Z2589⟩,Z3831⟩,⟨⟨Z692,Z5301,Z692,Z692⟩,⟨(R Z1814 u100 100),(R Z6870 u68 68),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z7743 u28 28),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩,(R Z4226 u112 112)⟩,⟨⟨Z882,(R Z5623 u107 107),Z882,Z882⟩,⟨(R u71 Z2010 71),(R Z7132 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3333,(R Z4634 u117 117)⟩⟩,⟨⟨⟨Z270,(R Z5043 u117 117),Z270,Z270⟩,⟨Z1182,(R Z5821 u112 112),Z1182,Z1182⟩,⟨(R u62 Z2362 62),Z7396,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3665⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5185 u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1637,(R Z6786 u68 68),Z1637,Z1637⟩,⟨Z2640,(R Z7578 u28 28),Z2640,Z2640⟩,Z3875⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5359 u90 90) u100 100) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1871,Z6912,Z1871,Z1871⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7763 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4299 u90 90) u117 117)⟩,⟨⟨(R Z941 u27 27),(R (R Z5654 u100 100) u107 107),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z2052,Z7181,Z2052,Z2052⟩,Z3386,(R (R Z4905 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4913 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),(R (R Z5659 u100 100) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z7197,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,Z3425⟩,⟨⟨Z291,(R (R Z5057 u84 84) u90 90),Z291,Z291⟩,⟨(R u56 Z1195 56),(R Z5833 u117 117),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u63 Z2404 63),(R Z7409 u52 52),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3677⟩,⟨⟨(R u91 Z531 91),(R (R Z5199 u90 90) u107 107),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1643,(R Z6792 u68 68),Z1643,Z1643⟩,⟨Z2646,(R Z7589 u28 28),Z2646,Z2646⟩,Z3880⟩,⟨⟨(R u71 Z746 71),(R Z5367 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1899,(R Z6944 u52 52),Z1899,Z1899⟩,⟨(R u57 Z3021 57),Z7799,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4943 u90 90) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1077,(R (R Z5691 u100 100) u112 112),Z1077,Z1077⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z7220,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3498⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5081 u84 84) u90 90) u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6685,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2458,(R Z7466 u52 52),Z2458,Z2458⟩,Z3756⟩,⟨⟨Z621,(R (R Z5251 u100 100) u112 112),Z621,Z621⟩,⟨(R u65 Z1698 65),(R Z6830 u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2735,Z7677,Z2735,Z2735⟩,(R Z4087 u107 107)⟩,⟨⟨Z798,(R (R (R Z5399 u90 90) u112 112) u117 117),Z798,Z798⟩,⟨Z1942,Z7003,Z1942,Z1942⟩,⟨Z3114,Z7829,Z3114,Z3114⟩,(R Z4495 u100 100)⟩⟩,⟨⟨⟨Z88,(R Z4994 u100 100),Z88,Z88⟩,⟨Z1121,Z5730,Z1121,Z1121⟩,⟨(R u12 Z2260 12),Z7265,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3545⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5131 u84 84) u100 100) u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u93 Z1487 93),(R Z6739 u68 68),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u57 Z2525 57),Z7497,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3801⟩,⟨⟨(R Z673 u30 30),(R Z5285 u112 112),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u106 Z1758 106),(R Z6855 u68 68),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u63 Z2836 63),(R Z7716 u52 52),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R (R Z4164 u84 84) u112 112)⟩,⟨⟨(R u65 Z847 65),Z5600,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1975 u110 110),Z7078,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4603 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5024 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z5798 u107 107) u112 112) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2332,(R Z7322 u28 28),Z2332,Z2332⟩,Z3619⟩,⟨⟨(R u65 Z428 65),(R Z5166 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R Z6759 u68 68),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨Z2605,Z7547,Z2605,Z2605⟩,Z3858⟩,⟨⟨Z705,(R Z5344 u90 90),Z705,Z705⟩,⟨Z1820,(R Z6878 u68 68),Z1820,Z1820⟩,⟨(R u57 Z2940 57),(R Z7749 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4268 u90 90) u100 100)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5630,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2019 71),Z7153,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3352,(R Z4649 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4919 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z982,(R (R Z5674 u100 100) u107 107),Z982,Z982⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7201,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3441⟩,⟨⟨Z295,(R (R Z5064 u84 84) u107 107),Z295,Z295⟩,⟨(R u56 Z1202 56),(R (R Z5843 u112 112) u117 117),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u63 Z2409 63),(R Z7432 u52 52),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3696⟩,⟨⟨(R u12 Z550 12),(R Z5206 u90 90),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1651,(R Z6799 u68 68),Z1651,Z1651⟩,⟨Z2655,(R Z7593 u28 28),Z2655,Z2655⟩,Z3884⟩,⟨⟨Z754,(R (R (R Z5383 u90 90) u107 107) u112 112),Z754,Z754⟩,⟨(R Z1921 u117 117),(R Z6972 u28 28),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z3046 121),Z7808,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4443 u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4948 u90 90) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5700 u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2198,Z7241,Z2198,Z2198⟩,Z3509⟩,⟨⟨(R u71 Z331 71),(R (R Z5115 u84 84) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1373 91),(R Z6717 u68 68),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2469,Z7474,Z2469,Z2469⟩,Z3761⟩,⟨⟨(R u93 Z635 93),(R Z5256 u100 100),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u65 Z1704 65),(R Z6835 u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7692 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4115⟩,⟨⟨(R Z808 u112 112),(R (R Z5408 u90 90) u117 117),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R Z1950 u54 54),Z7024,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R Z3118 u122 122),(R Z7835 u52 52),(R Z3118 u122 122),(R Z3118 u122 122)⟩,(R Z4518 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4998 u100 100) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1126,(R Z5739 u117 117),Z1126,Z1126⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),Z7274,(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112)⟩,Z3564⟩,⟨⟨(R u71 Z364 71),(R (R Z5139 u84 84) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R u93 (R Z1498 u89 89) 93) u125 125),(R (R Z6746 u52 52) u68 68),(R (R u93 (R Z1498 u89 89) 93) u125 125),(R (R u93 (R Z1498 u89 89) 93) u125 125)⟩,⟨(R u121 Z2547 121),(R Z7512 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3809⟩,⟨⟨Z679,Z5290,Z679,Z679⟩,⟨Z1771,(R (R Z6861 u52 52) u68 68),Z1771,Z1771⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7727,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R Z4184 u84 84)⟩,⟨⟨(R Z859 u89 89),(R Z5604 u117 117),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u7 Z1984 7),(R Z7097 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R Z3315 u112 112) u120 120) u127 127),(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5031,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5805 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7375 u52 52),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3642⟩,⟨⟨Z446,(R (R Z5172 u84 84) u112 112),Z446,Z446⟩,⟨Z1606,(R Z6763 u68 68),Z1606,Z1606⟩,⟨(R Z2611 u122 122),Z7557,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3862⟩,⟨⟨(R u7 Z716 7),(R Z5350 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1827,(R (R Z6883 u52 52) u68 68),Z1827,Z1827⟩,⟨(R u57 Z2947 57),(R Z7753 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4282 u90 90)⟩,⟨⟨(R Z915 u90 90),(R Z5636 u112 112),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2030,Z7158,Z2030,Z2030⟩,Z3373,(R Z4666 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4929,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R (R Z5680 u100 100) u112 112),Z1023,Z1023⟩,⟨(R u121 Z2128 121),(R Z7205 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3451⟩,⟨⟨(R u71 Z318 71),(R Z5068 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5864 u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),(R Z7445 u28 28),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,Z3725⟩,⟨⟨(R u12 Z557 12),Z5239,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1659,(R (R Z6804 u52 52) u68 68),Z1659,Z1659⟩,⟨Z2661,Z7607,Z2661,Z2661⟩,Z3931⟩,⟨⟨(R u12 Z770 12),(R (R Z5388 u90 90) u107 107),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1925,(R Z6982 u28 28),Z1925,Z1925⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7817 u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R (R Z4477 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4983,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1105,(R Z5719 u107 107),Z1105,Z1105⟩,⟨Z2242,(R Z7250 u28 28),Z2242,Z2242⟩,Z3519⟩,⟨⟨(R u7 Z335 7),(R (R Z5120 u84 84) u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 (R Z1389 u89 89) 91),(R (R Z6721 u28 28) u68 68),(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨(R Z2478 u64 64),(R Z7481 u52 52),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3775⟩,⟨⟨Z652,Z5263,Z652,Z652⟩,⟨Z1735,(R (R Z6841 u28 28) u68 68),Z1735,Z1735⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7696 u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R (R Z4142 u84 84) u100 100)⟩,⟨⟨(R u1 Z814 1),(R (R Z5589 u100 100) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1956,(R Z7043 u28 28),Z1956,Z1956⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64),(R Z7844 u52 52),(R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64)⟩,(R Z4526 u112 112)⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z5005 u112 112),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R u7 Z1132 7),(R Z5748 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2304,Z7284,Z2304,Z2304⟩,Z3610⟩,⟨⟨(R Z386 u68 68),(R (R Z5144 u84 84) u117 117),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z6751 u68 68),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z7520 u52 52),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3828⟩,⟨⟨Z686,(R Z5296 u112 112),Z686,Z686⟩,⟨Z1790,(R Z6866 u68 68),Z1790,Z1790⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z7737 u28 28),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,(R Z4208 u100 100)⟩,⟨⟨Z875,(R Z5619 u107 107),Z875,Z875⟩,⟨(R u7 Z1992 7),(R Z7126 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3325,(R Z4623 u112 112)⟩⟩,⟨⟨⟨Z267,(R Z5037 u112 112),Z267,Z267⟩,⟨(R u71 Z1172 71),(R Z5817 u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u62 Z2351 62),(R Z7390 u52 52),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3656⟩,⟨⟨(R Z465 u42 42),(R (R Z5179 u84 84) u117 117),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z6780 u68 68),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2634 u52 52),(R Z7562 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3868⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5356 u90 90) u100 100) u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1836,Z6906,Z1836,Z1836⟩,⟨(R u121 Z2961 121),(R Z7760 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4288 u90 90) u112 112)⟩,⟨⟨Z924,(R Z5643 u117 117),Z924,Z924⟩,⟨(R u56 Z2044 56),Z7167,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3382,(R Z4713 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4935,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1054 93),(R Z5685 u100 100),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u106 Z2177 106),Z7211,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3456⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6337,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z7450 u28 28),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,Z3738⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z5245,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R u65 Z1689 65),(R Z6814 u68 68),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2713 u100 100) u120 120),Z7627,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,Z4055⟩,⟨⟨(R u12 Z775 12),(R (R Z5393 u90 90) u117 117),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1931,(R Z6993 u28 28),Z1931,Z1931⟩,⟨Z3104,(R Z7825 u52 52),Z3104,Z3104⟩,(R (R Z4486 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4987 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1112,(R Z5725 u112 112),Z1112,Z1112⟩,⟨Z2250,(R (R Z7255 u28 28) u52 52),Z2250,Z2250⟩,Z3528⟩,⟨⟨(R u7 Z339 7),(R Z5125 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u91 Z1427 91),(R (R Z6729 u52 52) u68 68),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u57 Z2509 57),(R Z7486 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3783⟩,⟨⟨Z663,(R Z5279 u107 107),Z663,Z663⟩,⟨(R u106 Z1746 106),(R (R Z6845 u28 28) u68 68),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u63 (R u56 Z2830 56) 63),Z7709,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,(R Z4147 u84 84)⟩,⟨⟨(R u1 Z827 1),(R Z5593 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1969,Z7050,Z1969,Z1969⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z7848 u52 52),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩,(R Z4590 u107 107)⟩⟩,⟨⟨⟨Z164,Z5010,Z164,Z164⟩,⟨(R u7 Z1141 7),(R (R Z5792 u107 107) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2318 u61 61),Z7289,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3615⟩,⟨⟨(R u65 Z415 65),(R (R Z5159 u84 84) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1553,(R Z6755 u68 68),Z1553,Z1553⟩,⟨Z2596,(R (R Z7529 u28 28) u52 52),Z2596,Z2596⟩,Z3832⟩,⟨⟨(R Z701 u110 110),Z5305,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z6872 u52 52) u68 68),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u57 Z2933 57),(R Z7744 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R Z4239 u117 117)⟩,⟨⟨Z885,(R Z5625 u112 112),Z885,Z885⟩,⟨(R u71 Z2012 71),(R Z7134 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3335,(R Z4635 u117 117)⟩⟩,⟨⟨⟨Z287,Z5045,Z287,Z287⟩,⟨Z1183,(R Z5824 u117 117),Z1183,Z1183⟩,⟨(R u62 Z2364 62),Z7400,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3670⟩,⟨⟨Z493,(R (R Z5188 u84 84) u117 117),Z493,Z493⟩,⟨Z1638,(R Z6788 u68 68),Z1638,Z1638⟩,⟨Z2642,Z7581,Z2642,Z2642⟩,Z3876⟩,⟨⟨(R u71 Z739 71),(R (R Z5361 u90 90) u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1879,Z6920,Z1879,Z1879⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7765 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4307 u90 90)⟩,⟨⟨(R Z942 u27 27),(R Z5655 u100 100),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z7188,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,Z3388,(R Z4908 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25861 ok25861)
