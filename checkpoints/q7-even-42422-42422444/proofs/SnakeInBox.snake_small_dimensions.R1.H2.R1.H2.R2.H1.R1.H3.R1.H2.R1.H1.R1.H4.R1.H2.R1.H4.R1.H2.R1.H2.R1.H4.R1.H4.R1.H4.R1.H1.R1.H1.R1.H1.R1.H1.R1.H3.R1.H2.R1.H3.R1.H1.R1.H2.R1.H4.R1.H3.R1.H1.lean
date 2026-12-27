import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s33145 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035922481624170540) (lf 7969885249331675054128) (lf 90117)) (node (lf 11208532131) (lf 105560230330420) (lf 11208532131) (lf 11208532131)) (node (lf 954873085387358340) (lf 1103486371706159116) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 2056419) (lf 8781388844198808289288) (lf 2056419) (lf 2056419))) (node (node (lf 352267) (lf 981894678989979720) (lf 352267) (lf 352267)) (node (lf 24741897609229) (lf 1008906378532274230) (lf 24741897609229) (lf 24741897609229)) (node (lf 22280699916) (lf 137999849668634) (lf 22280699916) (lf 22280699916)) (node (lf 3178761) (lf 101164465209356) (lf 3178761) (lf 3178761))) (node (node (lf 945853788350218387) (lf 774704901304713244) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12282388643) (lf 981890278997311552) (lf 12282388643) (lf 12282388643)) (node (lf 12691900407449987498056) (lf 1103490771497566246) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3359031) (lf 7305703368091958116372) (lf 3359031) (lf 3359031))) (node (node (lf 1286173) (lf 900814488306352172) (lf 1286173) (lf 1286173)) (node (lf 96111964126363120197550110) (lf 1008926171352268890) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 57731273252903) (lf 1103500669249847366) (lf 57731273252903) (lf 57731273252903)) (node (lf 3539307) (lf 891813892027105312) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1335431) (lf 119856096297012) (lf 1071965575314260038) (lf 1335431)) (node (lf 125905692565667) (lf 119852807929908) (lf 125905692565667) (lf 125905692565667)) (node (lf 127007486189767) (lf 1103472078591655956) (lf 127007486189767) (lf 127007486189767)) (node (lf 8121147495) (lf 7305703361494888349704) (lf 8121147495) (lf 8121147495))) (node (node (lf 774704907479523466) (lf 1008922874092453972) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 130303739076749) (lf 8043645209526441345082) (lf 130303739076749) (lf 130303739076749)) (node (lf 1843407) (lf 138004682096666) (lf 1843407) (lf 1843407)) (node (lf 3178773) (lf 6272631652368769122316) (lf 3178773) (lf 3178773))) (node (node (lf 954848892909928580) (lf 85769960456220) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015777091735) (lf 1035937872303800392) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832853149) (lf 1103492970789290026) (lf 14832853149) (lf 14832853149)) (node (lf 3522881) (lf 6125057705276382412822) (lf 3522881) (lf 3522881))) (node (node (lf 990879889489035404) (lf 864785692227010604) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 175926223028272) (lf 1103458883646619656) (lf 175926223028272) (lf 175926223028272)) (node (lf 7047274569) (lf 5534653800828964536328) (lf 7047274569) (lf 7047274569)) (node (lf 3187075) (lf 7453250307880231714852) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483200005) (lf 1008906381149601846) (lf 1071964470836527172) (lf 2483200005)) (node (lf 1035927981531652230) (lf 126451891093556) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57730333745161) (lf 134700107366420) (lf 57730333745161) (lf 57730333745161)) (node (lf 2056379) (lf 7453376393276635529224) (lf 2056379) (lf 2056379))) (node (node (lf 1433759) (lf 126453166162006) (lf 1433759) (lf 1433759)) (node (lf 7449468967) (lf 954865383637680186) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 1103500666699710496) (lf 1744981) (lf 1744981)) (node (lf 3490077) (lf 972878683977744396) (lf 3490077) (lf 3490077))) (node (node (lf 14563860629) (lf 864776898415689756) (lf 14563860629) (lf 14563860629)) (node (lf 9076653868811560468630) (lf 1026937269984608340) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288929) (lf 1103500667773452336) (lf 6510288929) (lf 6510288929)) (node (lf 3457357) (lf 738678302235164698) (lf 3457357) (lf 3457357))) (node (node (lf 10805829783) (lf 1026915279752052780) (lf 10805829783) (lf 10805829783)) (node (lf 869298094524989600) (lf 134702523547656) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1957999) (lf 7305577260705321746440) (lf 1957999) (lf 1957999)) (node (lf 116557292929035) (lf 828759099599880230) (lf 116557292929035) (lf 116557292929035)))) (node (node (node (lf 188423) (lf 102263910383674) (lf 188423) (lf 188423)) (node (lf 32438613270563) (lf 8486367065097252634678) (lf 32438613270563) (lf 32438613270563)) (node (lf 6107521091) (lf 138001058545686) (lf 6107521091) (lf 6107521091)) (node (lf 210014640652350) (lf 7010429357724455305228) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 11879456905) (lf 1035951066443415563) (lf 11879456905) (lf 11879456905)) (node (lf 35737416605713) (lf 8043681241621995257920) (lf 35737416605713) (lf 35737416605713)) (node (lf 5973401623) (lf 1103490771363348516) (lf 5973401623) (lf 5973401623)) (node (lf 3309867) (lf 1071938082556821524) (lf 3309867) (lf 3309867))) (node (node (lf 14564139145) (lf 1026906483659030556) (lf 14564139145) (lf 14564139145)) (node (lf 12953559227) (lf 1026940568519524438) (lf 12953559227) (lf 12953559227)) (node (lf 57731139018789) (lf 138004682702958) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490145) (lf 93465468026906) (lf 3490145) (lf 3490145))) (node (node (lf 123708011454623) (lf 100061329932340) (lf 123708011454623) (lf 123708011454623)) (node (lf 8338874188302428700867) (lf 1103463281961631756) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 974947) (lf 74773770223624) (lf 974947) (lf 974947)) (node (lf 1035913685531148316) (lf 909818391173873702) (lf 1035913685531148316) (lf 1035913685531148316))))) (node (node (node (node (lf 548875) (lf 94567329103916) (lf 891817192172601406) (lf 548875)) (node (lf 11476983971) (lf 981894675969933364) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276696404100) (lf 1103492968776024076) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1859763) (lf 7231871349203642138632) (lf 1859763) (lf 1859763))) (node (node (lf 1663115) (lf 1026930675263766600) (lf 1663115) (lf 1663115)) (node (lf 1351106279510458380) (lf 981884781439172662) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449731147) (lf 138000520839194) (lf 7449731147) (lf 7449731147)) (node (lf 3326217) (lf 909804095509053452) (lf 3326217) (lf 3326217))) (node (node (lf 46731190509573) (lf 8043555121041219354652) (lf 46731190509573) (lf 46731190509573)) (node (lf 1387172460461703204) (lf 1026926276210622528) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15101272265) (lf 1103500667102363686) (lf 15101272265) (lf 15101272265)) (node (lf 3359035) (lf 7969876226739257507860) (lf 3359035) (lf 3359035))) (node (node (lf 18143888187405) (lf 1008900880973856812) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691372719) (lf 119854821359706) (lf 106115691372719) (lf 106115691372719)) (node (lf 131407143526567) (lf 1130534361642156102) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359091) (lf 972865487422292000) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1597579) (lf 125353654517812) (lf 130854232637544) (lf 1597579)) (node (lf 1026915284114751620) (lf 7114244148) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035941177416278150) (lf 1103475377126588436) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 974935) (lf 882806691161735176) (lf 974935) (lf 974935))) (node (node (lf 81605370723245044590002182) (lf 116557561544788) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8707709976289488486540) (lf 864793390150582330) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1843345) (lf 1130494776672829472) (lf 1843345) (lf 1843345)) (node (lf 3211543) (lf 6272640659568023879692) (lf 3211543) (lf 3211543))) (node (node (lf 10256777031044682629126) (lf 819740899860201500) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135802102669463) (lf 8412697192288196706376) (lf 135802102669463) (lf 135802102669463)) (node (lf 1008927827197329564) (lf 134701583761450) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3227975) (lf 828755799991205910) (lf 3227975) (lf 3227975))) (node (node (lf 8117414157133615890572) (lf 8043681230626878980140) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115691421873) (lf 1130485978969063432) (lf 106115691421873) (lf 106115691421873)) (node (lf 8121032777) (lf 6272523563778688778248) (lf 8121032777) (lf 8121032777)) (node (lf 3416479) (lf 7305703376888051138596) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10000343173) (lf 100064887242806) (lf 8781623065464292442182) (lf 10000343173)) (node (lf 7046750245) (lf 837769592020877366) (lf 7046750245) (lf 7046750245)) (node (lf 119310502125765) (lf 134700240945174) (lf 119310502125765) (lf 119310502125765)) (node (lf 2056381) (lf 909801898499457032) (lf 2056381) (lf 2056381))) (node (node (lf 1187857) (lf 9329115222) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 8265123232001670463546) (lf 12819243183) (lf 12819243183)) (node (lf 102762974708232082422267924) (lf 1103473179177041956) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3244321) (lf 909804097522712588) (lf 3244321) (lf 3244321))) (node (node (lf 12416376969) (lf 8265042150715703230492) (lf 12416376969) (lf 12416376969)) (node (lf 34638576050203) (lf 8265123246295321624660) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101272225) (lf 1130534360165761072) (lf 15101272225) (lf 15101272225)) (node (lf 3473749) (lf 855771894291628058) (lf 3473749) (lf 3473749))) (node (node (lf 1318945) (lf 8265123224305089069100) (lf 1318945) (lf 1318945)) (node (lf 5033746499) (lf 1103489669972656136) (lf 5033746499) (lf 5033746499)) (node (lf 7449927759) (lf 6051207670890045292552) (lf 7449927759) (lf 7449927759)) (node (lf 85771235524636) (lf 882806693175001126) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 1237127) (lf 900825487919087680) (lf 1237127) (lf 1237127)) (node (lf 90068884532267570048622602) (lf 900819986804178998) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 58829979607107) (lf 1103490770423824406) (lf 58829979607107) (lf 58829979607107)) (node (lf 3219847) (lf 7969660049559096819724) (lf 3219847) (lf 3219847))) (node (node (lf 1450129) (lf 123153356161035) (lf 1450129) (lf 1450129)) (node (lf 11879702701) (lf 900825485704495168) (lf 11879702701) (lf 11879702701)) (node (lf 53332287348821) (lf 1103500666968145956) (lf 53332287348821) (lf 53332287348821)) (node (lf 3457325) (lf 828750302298767380) (lf 3457325) (lf 3457325))) (node (node (lf 972878684649324680) (lf 8265123215508996046876) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12953559197) (lf 1026943867054456918) (lf 12953559197) (lf 12953559197)) (node (lf 13134604253569890156580) (lf 1130514569895690302) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3424613) (lf 12348882970) (lf 3424613) (lf 3424613))) (node (node (lf 106113677893777) (lf 100063611633716) (lf 106113677893777) (lf 106113677893777)) (node (lf 6778593349) (lf 137998104739852) (lf 6778593349) (lf 6778593349)) (node (lf 811059) (lf 7231844327605877866504) (lf 811059) (lf 811059)) (node (lf 85771236081692) (lf 828759099868315690) (lf 85771236081692) (lf 85771236081692))))) (node (node (node (node (lf 77978150488493595035746308) (lf 109960223064116) (lf 1071961177267748926) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 109958276907060) (lf 15235113123) (lf 15235113123)) (node (lf 56630687899719) (lf 137998105378828) (lf 56630687899719) (lf 56630687899719)) (node (lf 991349) (lf 747672311913824264) (lf 991349) (lf 991349))) (node (node (lf 3020005381) (lf 109960223342664) (lf 3020005381) (lf 3020005381)) (node (lf 97318390292621) (lf 1008906380142968886) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695947) (lf 134703328296986) (lf 1695947) (lf 1695947)) (node (lf 3260685) (lf 6272613637970259607564) (lf 3260685) (lf 3260685))) (node (node (lf 10182981046450943836164) (lf 774704905868115996) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1499191) (lf 8265096218100487585864) (lf 1499191) (lf 1499191)) (node (lf 50033349713947) (lf 1130534359494672422) (lf 50033349713947) (lf 50033349713947)) (node (lf 3506491) (lf 972858890352525332) (lf 3506491) (lf 3506491))) (node (node (lf 88521223348365) (lf 7379517379178834346028) (lf 88521223348365) (lf 88521223348365)) (node (lf 7084410014100092207262) (lf 123153356243040) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1108016365720846502) (lf 1103512764146368586) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3252619) (lf 7010510435711887654948) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7158066364012550996100) (lf 8053489675) (lf 891817186803892286) (lf 7158066364012550996100)) (node (lf 6912663591) (lf 119853881704500) (lf 6912663591) (lf 6912663591)) (node (lf 57729259987013) (lf 134702523645972) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986667575) (lf 1071957875511640072) (lf 7986667575) (lf 7986667575))) (node (node (lf 1433745) (lf 119855827861590) (lf 1433745) (lf 1433745)) (node (lf 3288719403) (lf 8043681238323460374586) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 134702523744288) (lf 6107603027) (lf 6107603027)) (node (lf 3326231) (lf 747674510937079820) (lf 3326231) (lf 3326231))) (node (node (lf 10671546515) (lf 837755298369716252) (lf 10671546515) (lf 10671546515)) (node (lf 105015642742935) (lf 1008916275747618888) (lf 105015642742935) (lf 105015642742935)) (node (lf 794703) (lf 138001058758704) (lf 794703) (lf 794703)) (node (lf 3408201) (lf 101165136936982) (lf 3408201) (lf 3408201))) (node (node (lf 4228128799) (lf 900814491527741484) (lf 4228128799) (lf 4228128799)) (node (lf 106115691323553) (lf 1130491476527284232) (lf 106115691323553) (lf 106115691323553)) (node (lf 58830516477995) (lf 7453115184498247565320) (lf 58830516477995) (lf 58830516477995)) (node (lf 3539325) (lf 882806693040783396) (lf 3539325) (lf 3539325)))) (node (node (node (lf 11074117765) (lf 102263641784378) (lf 1071967769371410506) (lf 11074117765)) (node (lf 3288637449) (lf 8486340043499488362550) (lf 3288637449) (lf 3288637449)) (node (lf 119310502125705) (lf 1103472078725873686) (lf 119310502125705) (lf 119310502125705)) (node (lf 1941725) (lf 5534689831825006821388) (lf 1941725) (lf 1941725))) (node (node (lf 2214731785) (lf 1035947770123173978) (lf 2214731785) (lf 2214731785)) (node (lf 16040452267) (lf 8412724206189379584058) (lf 16040452267) (lf 16040452267)) (node (lf 119311307415701) (lf 1103478676735262756) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227943) (lf 747678904554307604) (lf 3227943) (lf 3227943))) (node (node (lf 12416458901) (lf 954848888681562140) (lf 12416458901) (lf 12416458901)) (node (lf 1414164371814563866) (lf 1008922871877861460) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 7181475939) (lf 134703463465030) (lf 7181475939) (lf 7181475939)) (node (lf 3277145) (lf 972865486348091418) (lf 3277145) (lf 3277145))) (node (node (lf 10625756950164884652048) (lf 8412724198492798189612) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13624713411) (lf 1103492968507588616) (lf 13624713411) (lf 13624713411)) (node (lf 131407076245678) (lf 7305586267904576503816) (lf 131407076245678) (lf 131407076245678)) (node (lf 900805696441352220) (lf 101166210678822) (lf 900805696441352220) (lf 900805696441352220)))) (node (node (node (lf 4899086345) (lf 1008911878707740736) (lf 4899086345) (lf 4899086345)) (node (lf 6862972516324592599178) (lf 8486403093894271664182) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 113263322349706) (lf 134700241584150) (lf 113263322349706) (lf 113263322349706)) (node (lf 3293443) (lf 6051207673089068548108) (lf 3293443) (lf 3293443))) (node (node (lf 1812127763) (lf 125352379449355) (lf 1812127763) (lf 1812127763)) (node (lf 11879686289) (lf 8265096213702441074752) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769431) (lf 1130534359360454692) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260721) (lf 7453205263087864905748) (lf 3260721) (lf 3260721))) (node (node (lf 50029725442067) (lf 8412724189696705167388) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356244535) (lf 1035953265466703958) (lf 35738356244535) (lf 35738356244535)) (node (lf 1099008066820260036) (lf 138001460822078) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3424615) (lf 118754235842586) (lf 3424615) (lf 3424615))) (node (node (lf 15101075617) (lf 1026922976333217844) (lf 15101075617) (lf 15101075617)) (node (lf 117111478853827) (lf 1130493675819008012) (lf 117111478853827) (lf 117111478853827)) (node (lf 2056437) (lf 6125057697579801018376) (lf 2056437) (lf 2056437)) (node (lf 864785695783780396) (lf 7453340383171314171946) (lf 864785695783780396) (lf 864785695783780396))))) (node (node (node (node (lf 1335429) (lf 9060401204) (lf 1071964475802632260) (lf 1335429)) (node (lf 3557138469) (lf 1008922871206674484) (lf 3557138469) (lf 3557138469)) (node (lf 98531217821732469624815622) (lf 134700106727444) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2007269) (lf 7453250292487068925960) (lf 2007269) (lf 2007269))) (node (node (lf 95118293049477) (lf 116557292945492) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390243469) (lf 100063612059702) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 134704670638106) (lf 16040714443) (lf 16040714443)) (node (lf 3244303) (lf 7305631306099873546252) (lf 3244303) (lf 3244303))) (node (node (lf 10537312389) (lf 981870486713958428) (lf 10537312389) (lf 10537312389)) (node (lf 105015777091763) (lf 954873080219074632) (lf 105015777091763) (lf 105015777091763)) (node (lf 137453719216330) (lf 1130507971483648042) (lf 137453719216330) (lf 137453719216330)) (node (lf 3350935) (lf 855766396733440022) (lf 3350935) (lf 3350935))) (node (node (lf 121506840682637) (lf 8412535047308448284716) (lf 121506840682637) (lf 121506840682637)) (node (lf 864796144030826654) (lf 137998776573974) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9076870067985174806694) (lf 1130534362850115672) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3449251) (lf 8781397866791225835556) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630585349) (lf 954863185889493046) (lf 7969885260326791331908) (lf 4630585349)) (node (lf 127005875364007) (lf 123153356161076) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259986953) (lf 1103490770289606676) (lf 57729259986953) (lf 57729259986953)) (node (lf 1693419988264583272) (lf 7305793433487435923464) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1695883) (lf 123154631229526) (lf 1695883) (lf 1695883)) (node (lf 3154468903) (lf 900822188109135930) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 1103489671583268896) (lf 14295916691) (lf 14295916691)) (node (lf 3277083) (lf 828759097855049740) (lf 3277083) (lf 3277083))) (node (node (lf 819742003734659206) (lf 837755300651417628) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651925158) (lf 1035937873511891016) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 745503) (lf 1103490772168654896) (lf 745503) (lf 745503)) (node (lf 3195211) (lf 882787997316579350) (lf 3195211) (lf 3195211))) (node (node (lf 253979) (lf 954857686116761644) (lf 253979) (lf 253979)) (node (lf 869299194305118384) (lf 1130494775062216712) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1630361895557480490) (lf 5903624711100845686792) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3441023) (lf 1071946878650482724) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13221798021) (lf 1008908580172857402) (lf 13221798021) (lf 13221798021)) (node (lf 1333122667527831560) (lf 7822284278442500816950) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 14564270217) (lf 1130496975025029142) (lf 14564270217) (lf 14564270217)) (node (lf 974959) (lf 6124985642184786214924) (lf 974959) (lf 974959))) (node (node (lf 10805715085) (lf 119854821228555) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 1035930176930496570) (lf 1450033) (lf 1450033)) (node (lf 9002984002601856041108) (lf 1103486373316771876) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162411) (lf 882786895388688404) (lf 3162411) (lf 3162411))) (node (node (lf 14564139157) (lf 954848890023739420) (lf 14564139157) (lf 14564139157)) (node (lf 1126004373065261234) (lf 1026937271326900308) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 15369789635) (lf 134704671424600) (lf 15369789635) (lf 15369789635)) (node (lf 3490139) (lf 765703198936973338) (lf 3490139) (lf 3490139))) (node (node (lf 106113677910173) (lf 1026915281094344748) (lf 106113677910173) (lf 106113677910173)) (node (lf 14161600707) (lf 134699302060040) (lf 14161600707) (lf 14161600707)) (node (lf 15973843120) (lf 765686706262458376) (lf 15973843120) (lf 15973843120)) (node (lf 85771235803164) (lf 7453376409769309945894) (lf 85771235803164) (lf 85771235803164)))) (node (node (node (lf 900799099506311300) (lf 105561169854475) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 837765199679471754) (lf 8486457137089800208438) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5033730061) (lf 137999446966298) (lf 5033730061) (lf 5033730061)) (node (lf 3449251) (lf 738667307118837772) (lf 3449251) (lf 3449251))) (node (node (lf 12013707411) (lf 126451891093515) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 1008911876090413120) (lf 3691421747) (lf 3691421747)) (node (lf 66526426865737) (lf 134702523793446) (lf 66526426865737) (lf 66526426865737)) (node (lf 3424565) (lf 828753600833699860) (lf 3424565) (lf 3424565))) (node (node (lf 85231410240267290920763402) (lf 1035913683316555804) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576148527) (lf 8053932118) (lf 34638576148527) (lf 34638576148527)) (node (lf 1099008066820014244) (lf 134703328591940) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3391851) (lf 7305658338692754096160) (lf 3391851) (lf 3391851))) (node (node (lf 2885984291) (lf 105558888153140) (lf 2885984291) (lf 2885984291)) (node (lf 117111478853765) (lf 1130496974353940492) (lf 117111478853765) (lf 117111478853765)) (node (lf 2056439) (lf 7010501413119470108680) (lf 2056439) (lf 2056439)) (node (lf 981879286095626284) (lf 855785096081817648) (lf 981879286095626284) (lf 981879286095626284)))))) (node (node (node (node (node (lf 155653) (lf 94565113888779) (lf 891809490222497840) (lf 155653)) (node (lf 11476967587) (lf 105561169854516) (lf 11476967587) (lf 11476967587)) (node (lf 1026930679425286276) (lf 1130507969470382092) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2056403) (lf 6272640657369000624136) (lf 2056403) (lf 2056403))) (node (node (lf 614411) (lf 981894679258415176) (lf 614411) (lf 614411)) (node (lf 26941055082509) (lf 100062672371766) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 134701583253530) (lf 1695823) (lf 1695823)) (node (lf 3211529) (lf 855760899175301132) (lf 3211529) (lf 3211529))) (node (node (lf 1220629) (lf 6862963500321660567580) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 981890279936835648) (lf 12282388627) (lf 12282388627)) (node (lf 123709622493385) (lf 1130512369261789222) (lf 123709622493385) (lf 123709622493385)) (node (lf 3408183) (lf 7969786154746709934100) (lf 3408183) (lf 3408183))) (node (node (lf 18143888236565) (lf 954857684640104492) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691405495) (lf 1026940569861783642) (lf 106115691405495) (lf 106115691405495)) (node (lf 61029808136231) (lf 134703462809670) (lf 61029808136231) (lf 61029808136231)) (node (lf 3285391) (lf 101165808025632) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597575) (lf 123151745187851) (lf 972888582535184458) (lf 1597575)) (node (lf 125905692565637) (lf 123151745466420) (lf 125905692565637) (lf 125905692565637)) (node (lf 927851487757353094) (lf 1130493676355878932) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 8121147479) (lf 7453277314084833198088) (lf 8121147479) (lf 8121147479))) (node (node (lf 253969) (lf 1026937272333533268) (lf 253969) (lf 253969)) (node (lf 6936768500368374268044) (lf 8265006138411358617658) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1843401) (lf 1103472079396962336) (lf 1843401) (lf 1843401)) (node (lf 3195157) (lf 828752500785184780) (lf 3195157) (lf 3195157))) (node (node (lf 1237015) (lf 7084369465202851627036) (lf 1237015) (lf 1237015)) (node (lf 135802505339063) (lf 109958277021768) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101305045) (lf 1130514568553513002) (lf 15101305045) (lf 15101305045)) (node (lf 3547567) (lf 6272631657866327261206) (lf 3547567) (lf 3547567))) (node (node (lf 990895282853224596) (lf 8043645201829859950636) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 175926223028256) (lf 1130480481410842632) (lf 175926223028256) (lf 175926223028256)) (node (lf 66527500738633) (lf 630578716367486984) (lf 66527500738633) (lf 66527500738633)) (node (lf 3219847) (lf 765702103586127908) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 1008906381418037302) (lf 909835983359918150) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 8053932084) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12101532535098123534404) (lf 137998642249748) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 3113076) (lf 7969885227341442498568) (lf 3113076) (lf 3113076))) (node (node (lf 1695903) (lf 9329000534) (lf 1695903) (lf 1695903)) (node (lf 7449600047) (lf 981886979388653626) (lf 7449600047) (lf 7449600047)) (node (lf 48933972254741) (lf 134700912672800) (lf 48933972254741) (lf 48933972254741)) (node (lf 3522845) (lf 101164465848332) (lf 3522845) (lf 3522845))) (node (node (lf 10805764233) (lf 7822320292945868685340) (lf 10805764233) (lf 10805764233)) (node (lf 12953526455) (lf 1035944469373567060) (lf 12953526455) (lf 12953526455)) (node (lf 193520556769312) (lf 1130522265537675312) (lf 193520556769312) (lf 193520556769312)) (node (lf 3490125) (lf 747685501624123418) (lf 3490125) (lf 3490125))) (node (node (lf 12819112095) (lf 1035922479141011500) (lf 12819112095) (lf 12819112095)) (node (lf 1597507) (lf 138001058430984) (lf 1597507) (lf 1597507)) (node (lf 7449960551) (lf 7969660047360073564168) (lf 7449960551) (lf 7449960551)) (node (lf 9060401163) (lf 7305703377987562766374) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 319495) (lf 102262634921995) (lf 319495) (lf 319495)) (node (lf 58827831877675) (lf 864791191127326774) (lf 58827831877675) (lf 58827831877675)) (node (lf 7181262915) (lf 1130507970141470742) (lf 7181262915) (lf 7181262915)) (node (lf 3162371) (lf 7231790286609372577804) (lf 3162371) (lf 3162371))) (node (node (lf 1187977) (lf 123154362876000) (lf 1187977) (lf 1187977)) (node (lf 4362477585) (lf 8265042170506912530496) (lf 4362477585) (lf 4362477585)) (node (lf 48934106488855) (lf 1130512369127571492) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326251) (lf 6051252713483388846100) (lf 3326251) (lf 3326251))) (node (node (lf 828750302433935496) (lf 1035913683047989276) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12685107373) (lf 1035947767908483158) (lf 12685107373) (lf 12685107373)) (node (lf 13134604255219359170628) (lf 1103489673596534846) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3514795) (lf 104465953177626) (lf 3514795) (lf 3514795))) (node (node (lf 10805813393) (lf 981884780365135924) (lf 10805813393) (lf 10805813393)) (node (lf 1613893) (lf 1130484879725854732) (lf 1613893) (lf 1613893)) (node (lf 974931) (lf 6125039683181291503624) (lf 974931) (lf 974931)) (node (lf 85771235967004) (lf 8781559997477323096102) (lf 85771235967004) (lf 85771235967004))))) (node (node (node (node (lf 286739) (lf 100064886702132) (lf 909831590682116158) (lf 286739)) (node (lf 12013854883) (lf 1008916274136809524) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 1130514566540247052) (lf 1630279) (lf 1630279)) (node (lf 1728691) (lf 7305658325498614562824) (lf 1728691) (lf 1728691))) (node (node (lf 1155085) (lf 1026930672914726923) (lf 1155085) (lf 1155085)) (node (lf 1351104630041640972) (lf 981884782378696758) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 647239) (lf 16443179034) (lf 647239) (lf 647239)) (node (lf 3178765) (lf 972854491231764492) (lf 3178765) (lf 3178765))) (node (node (lf 46732801187861) (lf 8264916049926136627228) (lf 46732801187861) (lf 46732801187861)) (node (lf 1387172460461703188) (lf 1035933475465379904) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 123159866671304) (lf 134701315325990) (lf 123159866671304) (lf 123159866671304)) (node (lf 3391803) (lf 882786897804951572) (lf 3391803) (lf 3391803))) (node (node (lf 1279039888305635340) (lf 1026915279751774252) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691372703) (lf 8486529217773582450784) (lf 106115691372703) (lf 106115691372703)) (node (lf 135805726941351) (lf 1103500669518282826) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391859) (lf 6272640672762163413028) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1335443) (lf 126453166161972) (lf 7305793463174249873470) (lf 1335443)) (node (lf 125355399856260) (lf 8053768244) (lf 125355399856260) (lf 125355399856260)) (node (lf 1035941177349128326) (lf 1130496974890811412) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 974903) (lf 891813890416492552) (lf 974903) (lf 974903))) (node (node (lf 1187979) (lf 116557293224020) (lf 1187979) (lf 1187979)) (node (lf 8707709974640019669132) (lf 864793391090106426) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123159128375440) (lf 1130496975696117792) (lf 123159128375440) (lf 123159128375440)) (node (lf 3227927) (lf 6494001588452941152268) (lf 3227927) (lf 3227927))) (node (node (lf 10256777044238822162438) (lf 8412535038512355262492) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105015642841255) (lf 981894677983346760) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510305367) (lf 138000118644778) (lf 6510305367) (lf 6510305367)) (node (lf 3260743) (lf 7453250300183650320406) (lf 3260743) (lf 3260743))) (node (node (lf 1302559) (lf 8412616112101741101100) (lf 1302559) (lf 1302559)) (node (lf 106115691421857) (lf 134699301421064) (lf 106115691421857) (lf 106115691421857)) (node (lf 13282196222757368004680) (lf 6493884492663606050824) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3441021) (lf 7453277329477995986980) (lf 3441021) (lf 3441021)))) (node (node (node (lf 11074084997) (lf 900822189115768890) (lf 1071965570348154950) (lf 11074084997)) (node (lf 3288653833) (lf 8043618185729653817398) (lf 3288653833) (lf 3288653833)) (node (lf 110514274869385) (lf 137998775828502) (lf 110514274869385) (lf 110514274869385)) (node (lf 2007277) (lf 972852293282758664) (lf 2007277) (lf 2007277))) (node (node (lf 1140957193) (lf 1008926169741606923) (lf 1140957193) (lf 1140957193)) (node (lf 16040468655) (lf 8486484160886587736122) (lf 16040468655) (lf 16040468655)) (node (lf 12544308434414017740820) (lf 1130494776941264932) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3277089) (lf 972854492306014220) (lf 3277089) (lf 3277089))) (node (node (lf 14563860617) (lf 8412616103305648078876) (lf 14563860617) (lf 14563860617)) (node (lf 32439015923739) (lf 981901275053113428) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709823844512) (lf 134702926594110) (lf 123709823844512) (lf 123709823844512)) (node (lf 3490133) (lf 882793492458504218) (lf 3490133) (lf 3490133))) (node (node (lf 53330676293661) (lf 8486484153190006341676) (lf 53330676293661) (lf 53330676293661)) (node (lf 5570650179) (lf 1130511267736879112) (lf 5570650179) (lf 5570650179)) (node (lf 13503516619794991923246) (lf 6124994647185017716744) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 819740903416971292) (lf 891813892429758502) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 1368199) (lf 954868683447631936) (lf 1368199) (lf 1368199)) (node (lf 90068884532267569981440010) (lf 8043681236124437119030) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291233317385788735498) (lf 1130512368188047382) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 3252619) (lf 666609717644263436) (lf 3252619) (lf 3252619))) (node (node (lf 1204243) (lf 123154631426144) (lf 1204243) (lf 1204243)) (node (lf 12953460911) (lf 900825486644019264) (lf 12953460911) (lf 12953460911)) (node (lf 48934106603593) (lf 134701181108260) (lf 48934106603593) (lf 48934106603593)) (node (lf 3506477) (lf 7010483405318030360596) (lf 3506477) (lf 3506477))) (node (node (lf 972878685320429704) (lf 8486484144393913319452) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12684992669) (lf 1035951066443415638) (lf 12684992669) (lf 12684992669)) (node (lf 13134604255219358924836) (lf 1103500668712976446) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3457381) (lf 891817184522125338) (lf 3457381) (lf 3457381))) (node (node (lf 123705863938193) (lf 900822184887795764) (lf 123705863938193) (lf 123705863938193)) (node (lf 55531042054213) (lf 1103469879031496716) (lf 55531042054213) (lf 55531042054213)) (node (lf 679987) (lf 7305631303900850290696) (lf 679987) (lf 679987)) (node (lf 94567328546860) (lf 855785095679164458) (lf 94567328546860) (lf 94567328546860))))) (node (node (node (node (lf 1106053) (lf 109955995041803) (lf 891820490707484740) (lf 1106053)) (node (lf 1351717) (lf 109959216431156) (lf 1351717) (lf 1351717)) (node (lf 56630687948871) (lf 1103512759985618956) (lf 56630687948871) (lf 56630687948871)) (node (lf 958565) (lf 8781397851398063046664) (lf 958565) (lf 958565))) (node (node (lf 3020136461) (lf 109960491778120) (lf 3020136461) (lf 3020136461)) (node (lf 103915460059301) (lf 1026920778652483638) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695943) (lf 138001863180314) (lf 1695943) (lf 1695943)) (node (lf 3293453) (lf 828750301761896460) (lf 3293453) (lf 3293453))) (node (node (lf 10537312403) (lf 900805692213329948) (lf 10537312403) (lf 10537312403)) (node (lf 34638307581975) (lf 8412670170690432434248) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558295504352788506) (lf 1130500274902138922) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522875) (lf 720658405899059222) (lf 3522875) (lf 3522875))) (node (node (lf 103914654638229) (lf 7822239236948668891180) (lf 103914654638229) (lf 103914654638229)) (node (lf 864796144299327662) (lf 1035953266674679908) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1071983720075411622) (lf 1130534361910591562) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3375481) (lf 7305658340891777351716) (lf 3375481) (lf 3375481)))) (node (node (node (lf 872488965) (lf 9329115188) (lf 7969903271426765963326) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 119854821228596) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 1103486372243030036) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781943) (lf 7231979435594699227144) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695889) (lf 119856096297046) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 8265042167208377647162) (lf 3288719399) (lf 3288719399)) (node (lf 6107619411) (lf 138001058627616) (lf 6107619411) (lf 6107619411)) (node (lf 3162395) (lf 828755799320117260) (lf 3162395) (lf 3162395))) (node (node (lf 12282159251) (lf 8043618171436002656284) (lf 12282159251) (lf 12282159251)) (node (lf 135802505322647) (lf 8486529204579442917448) (lf 135802505322647) (lf 135802505322647)) (node (lf 794655) (lf 1103486374122078256) (lf 794655) (lf 794655)) (node (lf 3457353) (lf 7305766419586253045782) (lf 3457353) (lf 3457353))) (node (node (lf 270367) (lf 954857684774584364) (lf 270367) (lf 270367)) (node (lf 106115557171377) (lf 1103472077786349576) (lf 106115557171377) (lf 106115557171377)) (node (lf 1630363545429098570) (lf 7969624018563054534664) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3359103) (lf 101166076461092) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13221601413) (lf 102263910219834) (lf 13221601413) (lf 13221601413)) (node (lf 7046832165) (lf 837769593363054646) (lf 7046832165) (lf 7046832165)) (node (lf 14564270277) (lf 1130493676490096662) (lf 14564270277) (lf 14564270277)) (node (lf 1941693) (lf 666609712409772044) (lf 1941693) (lf 1941693))) (node (node (lf 3288473609) (lf 1035947770391609434) (lf 3288473609) (lf 3288473609)) (node (lf 12819226791) (lf 1008908579166224442) (lf 12819226791) (lf 12819226791)) (node (lf 121510330671253) (lf 1130500274499485732) (lf 121510330671253) (lf 121510330671253)) (node (lf 3260711) (lf 765693303332225044) (lf 3260711) (lf 3260711))) (node (node (lf 14563942549) (lf 8265096193911231774748) (lf 14563942549) (lf 14563942549)) (node (lf 1414162721943142426) (lf 1008922872817385556) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7181492323) (lf 138001998348358) (lf 7181492323) (lf 7181492323)) (node (lf 3342681) (lf 747687700647411738) (lf 3342681) (lf 3342681))) (node (node (lf 87046201075363972919820304) (lf 1008900881645305900) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14161584323) (lf 1130514566271811592) (lf 14161584323) (lf 14161584323)) (node (lf 1958125) (lf 7969669054559328321544) (lf 1958125) (lf 1958125)) (node (lf 954848891969896476) (lf 1071957877524906022) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 9740205138888510980100) (lf 1008911878976176192) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 783720904639398026) (lf 900819989085880374) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 119860593516682) (lf 137998776467478) (lf 119860593516682) (lf 119860593516682)) (node (lf 3318163) (lf 6272568601973985820684) (lf 3318163) (lf 3318163))) (node (node (lf 3422773267) (lf 125353654681700) (lf 3422773267) (lf 3422773267)) (node (lf 12953460881) (lf 954868681233039424) (lf 12953460881) (lf 12953460881)) (node (lf 66526426882121) (lf 1130496976098770982) (lf 66526426882121) (lf 66526426882121)) (node (lf 3309873) (lf 7969714097152671875092) (lf 3309873) (lf 3309873))) (node (node (lf 50031738724379) (lf 1008892086491807772) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362592315) (lf 125351439925334) (lf 4362592315) (lf 4362592315)) (node (lf 1099008066820260004) (lf 1130534361105285182) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3457383) (lf 6272631663363885400096) (lf 3457383) (lf 3457383))) (node (node (lf 8265006124671624773776) (lf 102262634922036) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125907571876035) (lf 1103473177566429196) (lf 125907571876035) (lf 125907571876035)) (node (lf 2007267) (lf 6272631650169745866760) (lf 2007267) (lf 2007267)) (node (lf 900814492534374444) (lf 882798992432857130) (lf 900814492534374444) (lf 900814492534374444))))) (node (node (node (node (lf 1597573) (lf 5771788299) (lf 909835988728627270) (lf 1597573)) (node (lf 6778363941) (lf 1026937269984591924) (lf 6778363941) (lf 6778363941)) (node (lf 98531217821735768226848774) (lf 137998641610772) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2007253) (lf 765686710423339016) (lf 2007253) (lf 2007253))) (node (node (lf 6346382602072256233604) (lf 116557561380948) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915728511117) (lf 7379562422871689527354) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714439) (lf 138003205521434) (lf 16040714439) (lf 16040714439)) (node (lf 3260687) (lf 7453205258689818394636) (lf 3260687) (lf 3260687))) (node (node (lf 14295474325) (lf 1026906483658752028) (lf 14295474325) (lf 14295474325)) (node (lf 101717107957927) (lf 981894675970048072) (lf 101717107957927) (lf 101717107957927)) (node (lf 137453652033738) (lf 1103489672254357546) (lf 137453652033738) (lf 137453652033738)) (node (lf 3375425) (lf 828750302432985110) (lf 3375425) (lf 3375425))) (node (node (lf 103914386137229) (lf 819749698234925100) (lf 103914386137229) (lf 103914386137229)) (node (lf 860289795624386718) (lf 138000521404464) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7047274597) (lf 134706147213416) (lf 7047274597) (lf 7047274597)) (node (lf 3473785) (lf 6494019616045590200356) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1409392645) (lf 100064618528822) (lf 891820485338775620) (lf 1409392645)) (node (lf 819750800901554310) (lf 1035953265466703924) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57730333745221) (lf 1103492969312894996) (lf 57730333745221) (lf 57730333745221)) (node (lf 1693419988264583256) (lf 7453367386077380771848) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1302663) (lf 125353654517846) (lf 1302663) (lf 1302663)) (node (lf 4228243499) (lf 954865381355978810) (lf 4228243499) (lf 4228243499)) (node (lf 14698569923) (lf 1130512368859136032) (lf 14698569923) (lf 14698569923)) (node (lf 3293467) (lf 7010555458514021908492) (lf 3293467) (lf 3293467))) (node (node (lf 10805764245) (lf 7379562406379015110684) (lf 10805764245) (lf 10805764245)) (node (lf 9076653869361651925142) (lf 109959216709704) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 712783) (lf 1130512369932877872) (lf 712783) (lf 712783)) (node (lf 3244363) (lf 891795196571336726) (lf 3244363) (lf 3244363))) (node (node (lf 4228112407) (lf 954857687056285740) (lf 4228112407) (lf 4228112407)) (node (lf 869299194305118368) (lf 1103475376321282056) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1941733) (lf 6124985639985762959368) (lf 1941733) (lf 1941733)) (node (lf 3539327) (lf 828755801064947750) (lf 3539327) (lf 3539327)))) (node (node (node (lf 7231862348606289805445) (lf 1008908580441292858) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1400875) (lf 8043645207327418089526) (lf 1400875) (lf 1400875)) (node (lf 972888033719779464) (lf 1103478675795738646) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7986864191) (lf 6272559594774731063308) (lf 7986864191) (lf 7986864191))) (node (node (lf 11879456909) (lf 119856096542810) (lf 11879456909) (lf 11879456909)) (node (lf 35737416622125) (lf 102262635315258) (lf 35737416622125) (lf 35737416622125)) (node (lf 9003002017000365523092) (lf 1130507971080994852) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195179) (lf 891794094777647124) (lf 3195179) (lf 3195179))) (node (node (lf 12416458889) (lf 954848890963263516) (lf 12416458889) (lf 12416458889)) (node (lf 1126004373065261226) (lf 1035944470581657684) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 15369789603) (lf 16443179112) (lf 15369789603) (lf 15369789603)) (node (lf 3211615) (lf 101166210138138) (lf 3211615) (lf 3211615))) (node (node (lf 123705863954589) (lf 1035922480349102124) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235342531) (lf 137997836943368) (lf 15235342531) (lf 15235342531)) (node (lf 974965) (lf 891787497707880456) (lf 974965) (lf 974965)) (node (lf 981870490002604060) (lf 7969885243834116915238) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 1138699) (lf 105562445381696) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 954863183674900534) (lf 1417261) (lf 1417261)) (node (lf 22280749124) (lf 134701180551194) (lf 22280749124) (lf 22280749124)) (node (lf 3514795) (lf 747674506507796492) (lf 3514795) (lf 3514795))) (node (node (lf 14161191059) (lf 126453166309478) (lf 14161191059) (lf 14161191059)) (node (lf 3959857203) (lf 1026926274868330560) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769417) (lf 138001058676774) (lf 66526963769417) (lf 66526963769417)) (node (lf 3473717) (lf 7305658332095684329492) (lf 3473717) (lf 3473717))) (node (node (lf 85232590831888008332066826) (lf 1035913684256079900) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576148511) (lf 8412724223781565628506) (lf 34638576148511) (lf 34638576148511)) (node (lf 1892455) (lf 1103512763743715396) (lf 1892455) (lf 1892455)) (node (lf 3441003) (lf 747685506053357600) (lf 3441003) (lf 3441003))) (node (node (lf 2886000675) (lf 981890277923356724) (lf 2886000675) (lf 2886000675)) (node (lf 125907571875973) (lf 1130500272888872972) (lf 125907571875973) (lf 125907571875973)) (node (lf 2023651) (lf 7305649318299359805448) (lf 2023651) (lf 2023651)) (node (lf 1008900883859898412) (lf 891813893100847152) (lf 1008900883859898412) (lf 1008900883859898412)))))) (node (node (node (node (node (lf 286725) (lf 94567328989228) (lf 7969903263730184568880) (lf 286725)) (node (lf 12013838499) (lf 954873077803057204) (lf 12013838499) (lf 12013838499)) (node (lf 8412670170696942895236) (lf 1103489670241091596) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2056371) (lf 6494001586253917896712) (lf 2056371) (lf 2056371))) (node (node (lf 1155211) (lf 1008916276754251848) (lf 1155211) (lf 1155211)) (node (lf 11068262641749675245580) (lf 100063611895862) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5302214727) (lf 138000118136858) (lf 5302214727) (lf 5302214727)) (node (lf 3227913) (lf 882782497342177292) (lf 3227913) (lf 3227913))) (node (node (lf 46731190509587) (lf 7822194192156302082076) (lf 46731190509587) (lf 46731190509587)) (node (lf 12550824099) (lf 1008911876761583680) (lf 12550824099) (lf 12550824099)) (node (lf 15101272277) (lf 1103492970520854566) (lf 15101272277) (lf 15101272277)) (node (lf 3424567) (lf 792714905257377812) (lf 3424567) (lf 3424567))) (node (node (lf 18143888236557) (lf 94563771777068) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691405487) (lf 1035947768177016922) (lf 106115691405487) (lf 106115691405487)) (node (lf 108203214782563847118798918) (lf 138001997692998) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342703) (lf 882793494874718240) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1204363) (lf 123154631229492) (lf 111063023288394) (lf 1204363)) (node (lf 94569074278532) (lf 125351037157428) (lf 94569074278532) (lf 94569074278532)) (node (lf 8486430125394151096454) (lf 1103473178103300116) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8121147447) (lf 792708308187611144) (lf 8121147447) (lf 8121147447))) (node (node (lf 385041) (lf 1026937272601968724) (lf 385041) (lf 385041)) (node (lf 8707709976289488486564) (lf 8412580091001303466042) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15101141137) (lf 1130493677161185312) (lf 15101141137) (lf 15101141137)) (node (lf 3227925) (lf 7010501415318493364236) (lf 3227925) (lf 3227925))) (node (node (lf 47832446984211) (lf 7379517370382741323804) (lf 47832446984211) (lf 47832446984211)) (node (lf 101717107859607) (lf 109959216545864) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101304989) (lf 1103500667370799146) (lf 15101304989) (lf 15101304989)) (node (lf 3162439) (lf 828753600967917590) (lf 3162439) (lf 3162439))) (node (node (lf 990895282853224588) (lf 864785694508711980) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 175926222913568) (lf 1103463281693196296) (lf 175926222913568) (lf 175926222913568)) (node (lf 8121032805) (lf 5903588682303826657288) (lf 8121032805) (lf 8121032805)) (node (lf 3375485) (lf 828759099465662500) (lf 3375485) (lf 3375485)))) (node (node (node (lf 4630814725) (lf 100064887128118) (lf 8781560015069509140550) (lf 4630814725)) (node (lf 3288653861) (lf 7379535399074901999670) (lf 3288653861) (lf 3288653861)) (node (lf 12101532535098123534344) (lf 1103512760522489876) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 2056429) (lf 891787499989942280) (lf 2056429) (lf 2056429))) (node (node (lf 1695919) (lf 9060679766) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 102261695627322) (lf 11879702699) (lf 11879702699)) (node (lf 12544308436063486623812) (lf 137999447556128) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3178785) (lf 882782499758440460) (lf 3178785) (lf 3178785))) (node (node (lf 12416458903) (lf 900805693153017884) (lf 12416458903) (lf 12416458903)) (node (lf 12886417590) (lf 116555346788436) (lf 12886417590) (lf 12886417590)) (node (lf 15101305049) (lf 134701986414640) (lf 15101305049) (lf 15101305049)) (node (lf 3391829) (lf 765699900402040858) (lf 3391829) (lf 3391829))) (node (node (lf 12819095703) (lf 94565114232876) (lf 12819095703) (lf 12819095703)) (node (lf 4765294659) (lf 1103486371437723656) (lf 4765294659) (lf 4765294659)) (node (lf 61030076833871) (lf 666607518621007880) (lf 61030076833871) (lf 61030076833871)) (node (lf 123154362793995) (lf 792724800862027814) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 581639) (lf 102263910498362) (lf 581639) (lf 581639)) (node (lf 90067113590792198824411146) (lf 864791192066850870) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7181393995) (lf 1103489670912180246) (lf 7181393995) (lf 7181393995)) (node (lf 3187075) (lf 7305577262904345001996) (lf 3187075) (lf 3187075))) (node (node (lf 11879587985) (lf 123154631311456) (lf 11879587985) (lf 11879587985)) (node (lf 11215908654132681342992) (lf 8412616123096857378880) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5839052823) (lf 1103492970386636836) (lf 5839052823) (lf 5839052823)) (node (lf 3375405) (lf 6125039689778361270292) (lf 3375405) (lf 3375405))) (node (node (lf 972865490509791368) (lf 85769021210652) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12685107357) (lf 119853881704534) (lf 12685107357) (lf 12685107357)) (node (lf 13134604255219359170596) (lf 1130511271360757822) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3309923) (lf 107764488110106) (lf 3309923) (lf 3309923))) (node (node (lf 12953329821) (lf 1008906378532012084) (lf 12953329821) (lf 12953329821)) (node (lf 5704818755) (lf 1130485979237498892) (lf 5704818755) (lf 5704818755)) (node (lf 974899) (lf 6272613635771236352008) (lf 974899) (lf 974899)) (node (lf 85770967646236) (lf 972868785957175334) (lf 85770967646236) (lf 85770967646236))))) (node (node (node (node (lf 548883) (lf 102263909990452) (lf 972881985465417790) (lf 548883)) (node (lf 15235080355) (lf 1026930672914726964) (lf 15235080355) (lf 15235080355)) (node (lf 47834058006599) (lf 1103500665357533196) (lf 47834058006599) (lf 47834058006599)) (node (lf 9224480056518695862450) (lf 7453232278088559411208) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 24740957921293) (lf 1035937874518523976) (lf 24740957921293) (lf 24740957921293)) (node (lf 1351106279510409228) (lf 8486511180285328752694) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449731143) (lf 16845832218) (lf 7449731143) (lf 7449731143)) (node (lf 3195149) (lf 6051252709085342334988) (lf 3195149) (lf 3195149))) (node (node (lf 46732801122309) (lf 8412490002516081475612) (lf 46732801122309) (lf 46732801122309)) (node (lf 11363716796102272647188) (lf 105561170198592) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1794139) (lf 137999850209318) (lf 1794139) (lf 1794139)) (node (lf 3440955) (lf 7969885233938512265236) (lf 3440955) (lf 3440955))) (node (node (lf 1279038238836817932) (lf 94565113954348) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015911309487) (lf 1026943868396666976) (lf 105015911309487) (lf 105015911309487)) (node (lf 131407143297191) (lf 134703731245130) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424627) (lf 6494001601647080685604) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1597587) (lf 7113965579) (lf 7969876249829001691198) (lf 1597587)) (node (lf 125355869642884) (lf 1008926169741606964) (lf 125355869642884) (lf 125355869642884)) (node (lf 1646665) (lf 1103478675661520916) (lf 1646665) (lf 1646665)) (node (lf 7986798679) (lf 972878683709308936) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187975) (lf 116556286296075) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488437388) (lf 7822320309438543102010) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728595) (lf 1103478676466827296) (lf 1728595) (lf 1728595)) (node (lf 3277079) (lf 828753600296828940) (lf 3277079) (lf 3277079))) (node (node (lf 10256777044239291965446) (lf 819740902141902876) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015642841239) (lf 8412724213885960978504) (lf 105015642841239) (lf 105015642841239)) (node (lf 794715) (lf 1130534359763107882) (lf 794715) (lf 794715)) (node (lf 3293511) (lf 7231916392896497319958) (lf 3293511) (lf 3293511))) (node (node (lf 2214846491) (lf 8486403088396713525292) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389105) (lf 137997836304392) (lf 106115691389105) (lf 106115691389105)) (node (lf 61030076801099) (lf 7231754255613330292744) (lf 61030076801099) (lf 61030076801099)) (node (lf 3473789) (lf 792723701350400036) (lf 3473789) (lf 3473789)))) (node (node (node (lf 13221568645) (lf 900822189384204346) (lf 972888577166475338) (lf 13221568645)) (node (lf 7046832167) (lf 8264979114614571089974) (lf 7046832167) (lf 7046832167)) (node (lf 14564270279) (lf 1103469879702585366) (lf 14564270279) (lf 14564270279)) (node (lf 2007261) (lf 8781623031379431981064) (lf 2007261) (lf 2007261))) (node (node (lf 2214731789) (lf 1008926172627337306) (lf 2214731789) (lf 2214731789)) (node (lf 11745452199) (lf 981886980462428218) (lf 11745452199) (lf 11745452199)) (node (lf 12544308436063486509076) (lf 1103475378200330276) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3326241) (lf 675621309711040532) (lf 3326241) (lf 3326241))) (node (node (lf 14564139159) (lf 8486403079600620503068) (lf 14564139159) (lf 14564139159)) (node (lf 1414164371814629418) (lf 8412724220483030745172) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1859683) (lf 138001461477438) (lf 1859683) (lf 1859683)) (node (lf 3539285) (lf 891800691847462938) (lf 3539285) (lf 3539285))) (node (node (lf 53330676293649) (lf 981879283881033772) (lf 53330676293649) (lf 53330676293649)) (node (lf 6644392003) (lf 1103490769484300296) (lf 6644392003) (lf 6644392003)) (node (lf 16040911055) (lf 6272568599774962565128) (lf 16040911055) (lf 16040911055)) (node (lf 837755301926486044) (lf 909828290939273254) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 1630343) (lf 105562176667712) (lf 1630343) (lf 1630343)) (node (lf 102816082665643) (lf 8265042165009354391606) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410416439491) (lf 1130514567211335702) (lf 120410416439491) (lf 120410416439491)) (node (lf 3260675) (lf 8781316788803793485836) (lf 3260675) (lf 3260675))) (node (node (lf 1543675923) (lf 125351439925259) (lf 1543675923) (lf 1543675923)) (node (lf 106114751766673) (lf 954868679890862144) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426882133) (lf 137999715991588) (lf 66526426882133) (lf 66526426882133)) (node (lf 3522861) (lf 7231844334202947633172) (lf 3522861) (lf 3522861))) (node (node (lf 972878685320413320) (lf 981870487788011548) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 864795044787617948) (lf 123152416637014) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 125909316706469) (lf 1130522266477199422) (lf 125909316706469) (lf 125909316706469)) (node (lf 3506533) (lf 909831583300042778) (lf 3506533) (lf 3506533))) (node (node (lf 123708011454621) (lf 102260353220660) (lf 123708011454621) (lf 123708011454621)) (node (lf 6778691653) (lf 1130491476795719692) (lf 6778691653) (lf 6778691653)) (node (lf 13651122103079349665842) (lf 7453205256490795139080) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 819749699509993516) (lf 909828291207708714) (lf 819749699509993516) (lf 819749699509993516))))) (node (node (node (node (lf 1138821) (lf 116553870114827) (lf 972885284000301124) (lf 1138821)) (node (lf 3557072931) (lf 116554004594740) (lf 3557072931) (lf 3557072931)) (node (lf 98530627489893313900199942) (lf 1130534357749841932) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 958549) (lf 6494019600652427411464) (lf 958549) (lf 958549))) (node (node (lf 80999653353768227677749252) (lf 109960223457352) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 1035927976967716918) (lf 95119232770189) (lf 95119232770189)) (node (lf 1958095) (lf 138001997414426) (lf 1958095) (lf 1958095)) (node (lf 3162383) (lf 7010483400919983849484) (lf 3162383) (lf 3162383))) (node (node (lf 14295408787) (lf 954848888547082268) (lf 14295408787) (lf 14295408787)) (node (lf 11437512784544503578662) (lf 8486457146985404858440) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1126020867820241098) (lf 134702523826218) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3244351) (lf 738672804676976662) (lf 3244351) (lf 3244351))) (node (node (lf 121506840682645) (lf 819749695953223724) (lf 121506840682645) (lf 121506840682645)) (node (lf 864796144299327646) (lf 125352379498596) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1108012517094375590) (lf 134704670769240) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3408249) (lf 7453232293481722200100) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1409359877) (lf 837769595577647158) (lf 972881980096708670) (lf 1409359877)) (node (lf 100617059360931) (lf 1026943867054456884) (lf 100617059360931) (lf 100617059360931)) (node (lf 57730333745223) (lf 1130507970007253012) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577773750) (lf 7305766411889671651336) (lf 16577773750) (lf 16577773750))) (node (node (lf 1302667) (lf 123154362794070) (lf 1302667) (lf 1302667)) (node (lf 4228259887) (lf 8412616119798322495546) (lf 4228259887) (lf 4228259887)) (node (lf 14698586323) (lf 1103486373048336416) (lf 14698586323) (lf 14698586323)) (node (lf 3195163) (lf 7010528436916257636364) (lf 3195163) (lf 3195163))) (node (node (lf 12282224791) (lf 8486340029205837201436) (lf 12282224791) (lf 12282224791)) (node (lf 135801968320663) (lf 1026930673317609544) (lf 135801968320663) (lf 135801968320663)) (node (lf 745559) (lf 1130507971886301232) (lf 745559) (lf 745559)) (node (lf 3490121) (lf 7453340372176197894166) (lf 3490121) (lf 3490121))) (node (node (lf 2080595991) (lf 8265096202707324796972) (lf 2080595991) (lf 2080595991)) (node (lf 106115557171361) (lf 1130493675550572552) (lf 106115557171361) (lf 106115557171361)) (node (lf 1630363545429098538) (lf 630578721601978376) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3383707) (lf 891802893152731172) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074183301) (lf 981886982408585274) (lf 11074183301) (lf 11074183301)) (node (lf 7046733833) (lf 837769594302578742) (lf 7046733833) (lf 7046733833)) (node (lf 13490495625) (lf 1103473178237517846) (lf 13490495625) (lf 13490495625)) (node (lf 1810621) (lf 5903624713299868942348) (lf 1810621) (lf 1810621))) (node (node (lf 3288604689) (lf 119853881704455) (lf 3288604689) (lf 3288604689)) (node (lf 16040452263) (lf 1026922977675739194) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834406084) (lf 134702523777060) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3309863) (lf 101165002080276) (lf 3309863) (lf 3309863))) (node (node (lf 12416360585) (lf 8412670146501176623132) (lf 12416360585) (lf 12416360585)) (node (lf 105015911276715) (lf 8486529211176512684116) (lf 105015911276715) (lf 105015911276715)) (node (lf 106993846205060452603936802) (lf 134703731900490) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3359067) (lf 765702099425329178) (lf 3359067) (lf 3359067))) (node (node (lf 10625756967207516225552) (lf 1008900882584829996) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15235326147) (lf 1103500665089097736) (lf 15235326147) (lf 15235326147)) (node (lf 1958065) (lf 675614717875765256) (lf 1958065) (lf 1958065)) (node (lf 954848892238331932) (lf 7453340380972290916390) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 13490004101) (lf 1026926277485690944) (lf 13490004101) (lf 13490004101)) (node (lf 837765199746654346) (lf 954863182332723254) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 119860392116362) (lf 1130534358420930582) (lf 119860392116362) (lf 119860392116362)) (node (lf 3350935) (lf 828744804203675660) (lf 3350935) (lf 3350935))) (node (node (lf 5570256915) (lf 126452897759334) (lf 5570256915) (lf 5570256915)) (node (lf 864788446912544912) (lf 954868682172563520) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287332425) (lf 1130500274633703462) (lf 53332287332425) (lf 53332287332425)) (node (lf 3375413) (lf 8781370836397368541204) (lf 3375413) (lf 3375413))) (node (node (lf 50031738740763) (lf 1026906484061798428) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362592311) (lf 125352379449430) (lf 4362592311) (lf 4362592311)) (node (lf 1099004218327990436) (lf 1103490773510832196) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3309929) (lf 6494001599448057430048) (lf 3309929) (lf 3309929))) (node (node (lf 1335331) (lf 900825483422728244) (lf 1335331) (lf 1335331)) (node (lf 125908377182403) (lf 1130494775330652172) (lf 125908377182403) (lf 125908377182403)) (node (lf 2007251) (lf 6493992579054663139336) (lf 2007251) (lf 2007251)) (node (lf 954857688331354156) (lf 891806191687614506) (lf 954857688331354156) (lf 954857688331354156))))) (node (node (node (node (lf 1138823) (lf 9328836660) (lf 972886383511928902) (lf 1138823)) (node (lf 6778429477) (lf 116555346772020) (lf 6778429477) (lf 6778429477)) (node (lf 98531217821735768159698950) (lf 1103469879568367636) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023543) (lf 828759097586614280) (lf 2023543) (lf 2023543))) (node (node (lf 702640716170477700) (lf 981901276328181844) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 130304007577741) (lf 7822284280641524072506) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101190345) (lf 16442523674) (lf 15101190345) (lf 15101190345)) (node (lf 3293455) (lf 7969714092754625363980) (lf 3293455) (lf 3293455))) (node (node (lf 14295408773) (lf 1035913683047710748) (lf 14295408773) (lf 14295408773)) (node (lf 101717107957911) (lf 1008916274136924232) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101305051) (lf 1130511270018580522) (lf 15101305051) (lf 15101305051)) (node (lf 3408193) (lf 7010483406417541988374) (lf 3408193) (lf 3408193))) (node (node (lf 121506572181645) (lf 8043618180232095678508) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581121) (lf 138001460928574) (lf 1581121) (lf 1581121)) (node (lf 66527500755017) (lf 138004682096744) (lf 66527500755017) (lf 66527500755017)) (node (lf 3506553) (lf 828755800930730020) (lf 3506553) (lf 3506553)))) (node (node (node (lf 2483134469) (lf 100064886964278) (lf 909834883848290372) (lf 2483134469)) (node (lf 1035923583015338118) (lf 125351439925300) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166948361) (lf 1130514567077117972) (lf 48933166948361) (lf 48933166948361)) (node (lf 1693419988130267224) (lf 7969876220142187741192) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1433735) (lf 126452897726550) (lf 1433735) (lf 1433735)) (node (lf 7449468971) (lf 8043735281518988918842) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 1103492970118201376) (lf 14698569875) (lf 14698569875)) (node (lf 3440925) (lf 792710507210866700) (lf 3440925) (lf 3440925))) (node (node (lf 10134659209) (lf 8043645193033766928412) (lf 10134659209) (lf 10134659209)) (node (lf 9076626847213796245654) (lf 981901273039814740) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12913153246644708950046) (lf 1103492971191943216) (lf 12913153246644708950046) (lf 12913153246644708950046)) (node (lf 3293515) (lf 972859989864153110) (lf 3293515) (lf 3293515))) (node (node (lf 253975) (lf 981879282807259180) (lf 253975) (lf 253975)) (node (lf 869299194305052832) (lf 1130496974085505032) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1941677) (lf 6493920521460625080328) (lf 1941677) (lf 1941677)) (node (lf 85771235328007) (lf 7453250308979743342630) (lf 85771235328007) (lf 85771235328007)))) (node (node (node (lf 1105927) (lf 1026922978950807610) (lf 1105927) (lf 1105927)) (node (lf 25841543503907) (lf 8265006136212335362102) (lf 25841543503907) (lf 25841543503907)) (node (lf 1663051) (lf 1130500273559961622) (lf 1663051) (lf 1663051)) (node (lf 974911) (lf 6493920523659648335884) (lf 974911) (lf 974911))) (node (node (lf 1187981) (lf 1026943869403299936) (lf 1187981) (lf 1187981)) (node (lf 4362477615) (lf 7822320312737077985344) (lf 4362477615) (lf 4362477615)) (node (lf 9003002018649834291348) (lf 1103489671851704356) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3244331) (lf 909808493555564564) (lf 3244331) (lf 3244331))) (node (node (lf 14563942537) (lf 981870486714236956) (lf 14563942537) (lf 14563942537)) (node (lf 1126003273486450858) (lf 116556286476372) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 15504007363) (lf 16845832296) (lf 15504007363) (lf 15504007363)) (node (lf 3318163) (lf 792726996127137818) (lf 3318163) (lf 3318163))) (node (node (lf 12953329823) (lf 94566053920812) (lf 12953329823) (lf 12953329823)) (node (lf 14161633475) (lf 1103512759717183496) (lf 14161633475) (lf 14161633475)) (node (lf 958563) (lf 909801896485797896) (lf 958563) (lf 958563)) (node (lf 1008892087766876188) (lf 891803992664358950) (lf 1008892087766876188) (lf 1008892087766876188)))) (node (node (node (lf 106507) (lf 954873081225707592) (lf 106507) (lf 106507)) (node (lf 26941055131685) (lf 954863184614424630) (lf 26941055131685) (lf 26941055131685)) (node (lf 22280749068) (lf 137999715434522) (lf 22280749068) (lf 22280749068)) (node (lf 3547567) (lf 765688905285713932) (lf 3547567) (lf 3547567))) (node (node (lf 12013723795) (lf 8053932043) (lf 12013723795) (lf 12013723795)) (node (lf 3959873587) (lf 105561170034752) (lf 3959873587) (lf 3959873587)) (node (lf 12691792317210438565960) (lf 1130507971215212582) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3506485) (lf 7969741118750436147220) (lf 3506485) (lf 3506485))) (node (node (lf 85232590957989897477251082) (lf 85769960898588) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4228341815) (lf 8486511200076538052698) (lf 4228341815) (lf 4228341815)) (node (lf 61029942616135) (lf 1130534361507938372) (lf 61029942616135) (lf 61029942616135)) (node (lf 3457387) (lf 792721502327144480) (lf 3457387) (lf 3457387))) (node (node (lf 3422904355) (lf 1008911876090232884) (lf 3422904355) (lf 3422904355)) (node (lf 125908377182341) (lf 134702523580428) (lf 125908377182341) (lf 125908377182341)) (node (lf 2023635) (lf 7453223270889304653832) (lf 2023635) (lf 2023635)) (node (lf 1026915279751708683) (lf 972878686393663536) (lf 1026915279751708683) (lf 1026915279751708683)))))) (node (node (node (node (node (lf 548869) (lf 94566053412875) (lf 972874283515314224) (lf 548869)) (node (lf 15235063971) (lf 109956934729780) (lf 15235063971) (lf 15235063971)) (node (lf 1026937276495052932) (lf 1103490769752735756) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1859795) (lf 828753600028393480) (lf 1859795) (lf 1859795))) (node (node (lf 1400971) (lf 1026930672914726919) (lf 1400971) (lf 1400971)) (node (lf 1351106279510458404) (lf 8486484158687564480566) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 647243) (lf 134701985955866) (lf 647243) (lf 647243)) (node (lf 3260681) (lf 891789696731136012) (lf 3260681) (lf 3260681))) (node (node (lf 46732801122323) (lf 774704903586414620) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550824083) (lf 1008911877701107776) (lf 12550824083) (lf 12550824083)) (node (lf 14564368585) (lf 1130514568285077542) (lf 14564368585) (lf 14564368585)) (node (lf 3522871) (lf 7305793440084505690132) (lf 3522871) (lf 3522871))) (node (node (lf 15944730714125) (lf 981879282806980652) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691405471) (lf 1035947769116541018) (lf 106115691405471) (lf 106115691405471)) (node (lf 108203214782563847118798886) (lf 1103512763877933126) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3482023) (lf 891800694129475616) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335435) (lf 125351036878859) (lf 118759604682840) (lf 1335435)) (node (lf 125355869642914) (lf 126450683002932) (lf 125355869642914) (lf 125355869642914)) (node (lf 1035937878814244998) (lf 1130494775867523092) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 974951) (lf 855785093397463048) (lf 974951) (lf 974951))) (node (node (lf 647185) (lf 1035944471856726100) (lf 647185) (lf 647185)) (node (lf 8707655931444491223180) (lf 8486367067296275890234) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1646737) (lf 1103473178908606496) (lf 1646737) (lf 1646737)) (node (lf 3162391) (lf 7453223273088327909388) (lf 3162391) (lf 3162391))) (node (node (lf 10256632915856606773254) (lf 7822239228152575868956) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135802102669479) (lf 8265123239698251857992) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832803997) (lf 1130522265135022122) (lf 14832803997) (lf 14832803997)) (node (lf 3211591) (lf 7305658333195195957270) (lf 3211591) (lf 3211591))) (node (node (lf 990895282651824268) (lf 900814489246040108) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 106115691421881) (lf 1103464381204840456) (lf 106115691421881) (lf 106115691421881)) (node (lf 7047258185) (lf 6124949611188743929864) (lf 7047258185) (lf 7047258185)) (node (lf 3391869) (lf 7010555471708161441828) (lf 3391869) (lf 3391869)))) (node (node (node (lf 9463472261) (lf 100063611633675) (lf 972886378143219782) (lf 9463472261)) (node (lf 2617548809) (lf 7822257256844736544822) (lf 2617548809) (lf 2617548809)) (node (lf 13490512069) (lf 1130534358286712852) (lf 13490512069) (lf 13490512069)) (node (lf 2056413) (lf 7969903241739952013320) (lf 2056413) (lf 2056413))) (node (node (lf 7600842271574581133446) (lf 8053768203) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702695) (lf 102262635151418) (lf 11879702695) (lf 11879702695)) (node (lf 12544308436063486623764) (lf 1130534359092019232) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3211553) (lf 891789699013197836) (lf 3211553) (lf 3211553))) (node (node (lf 14563942551) (lf 8043681221830785957916) (lf 14563942551) (lf 14563942551)) (node (lf 1531963) (lf 116556286312532) (lf 1531963) (lf 1531963)) (node (lf 15101304993) (lf 138000521297968) (lf 15101304993) (lf 15101304993)) (node (lf 3424597) (lf 101165807435802) (lf 3424597) (lf 3424597))) (node (node (lf 104464343359638) (lf 94566053756972) (lf 104464343359638) (lf 104464343359638)) (node (lf 5033730115) (lf 1130507969201946632) (lf 5033730115) (lf 5033730115)) (node (lf 7449960495) (lf 5903633718300100444168) (lf 7449960495) (lf 7449960495)) (node (lf 774704907143184412) (lf 855785095410728998) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 1122439) (lf 900825487650652224) (lf 1122439) (lf 1122439)) (node (lf 90068884478223274941366282) (lf 7822320307239519846454) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829979639883) (lf 1130511268676403222) (lf 58829979639883) (lf 58829979639883)) (node (lf 3195139) (lf 7453151215494289850380) (lf 3195139) (lf 3195139))) (node (node (lf 1319057) (lf 123154362990688) (lf 1319057) (lf 1319057)) (node (lf 106114751783085) (lf 8486403099391829803072) (lf 106114751783085) (lf 106114751783085)) (node (lf 1777753) (lf 1130514568150859812) (lf 1777753) (lf 1777753)) (node (lf 3391789) (lf 6272613642368306118676) (lf 3391789) (lf 3391789))) (node (node (lf 972878685320429716) (lf 85769960734748) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12953559213) (lf 119854821228630) (lf 12953559213) (lf 12953559213)) (node (lf 107598678058756990325784612) (lf 1130512370872401982) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3391845) (lf 111063023042586) (lf 3391845) (lf 3391845))) (node (node (lf 15100813469) (lf 1026920777309929524) (lf 15100813469) (lf 15100813469)) (node (lf 5704851525) (lf 134699569856524) (lf 5704851525) (lf 5704851525)) (node (lf 811091) (lf 6493974564656153624584) (lf 811091) (lf 811091)) (node (lf 85769960259595) (lf 1071947978162110502) (lf 85769960259595) (lf 85769960259595))))) (node (node (node (node (lf 548899) (lf 105562444922932) (lf 104465953521726) (lf 548899)) (node (lf 12013887651) (lf 1035937872303685684) (lf 12013887651) (lf 12013887651)) (node (lf 56630151028807) (lf 134699570495500) (lf 56630151028807) (lf 56630151028807)) (node (lf 2007157) (lf 7969741112153366380552) (lf 2007157) (lf 2007157))) (node (node (lf 3020038157) (lf 1035937872303685643) (lf 3020038157) (lf 3020038157)) (node (lf 97318390292645) (lf 1008906379203444790) (lf 97318390292645) (lf 97318390292645)) (node (lf 909391) (lf 138001460477978) (lf 909391) (lf 909391)) (node (lf 3244301) (lf 6125039685380314759180) (lf 3244301) (lf 3244301))) (node (node (lf 10182836931262867980292) (lf 774704904928591900) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1387172460461588500) (lf 954873077937373256) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6107521051) (lf 1103512761730449446) (lf 6107521051) (lf 6107521051)) (node (lf 3473723) (lf 891794097059708948) (lf 3473723) (lf 3473723))) (node (node (lf 1279039888305586188) (lf 94566053478444) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105015911309471) (lf 1035951067651424352) (lf 105015911309471) (lf 105015911309471)) (node (lf 1108016365720846534) (lf 138002266128458) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3506547) (lf 828753601907441700) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1597603) (lf 9329000500) (lf 7969885257028256448574) (lf 1597603)) (node (lf 3691307043) (lf 1035947767908483124) (lf 3691307043) (lf 3691307043)) (node (lf 48933166964805) (lf 1130500273425743892) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986798647) (lf 101164197412872) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302673) (lf 116557561659476) (lf 1302673) (lf 1302673)) (node (lf 1433647) (lf 900822185827434554) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 1130500274231050272) (lf 5839167571) (lf 5839167571)) (node (lf 3293463) (lf 7305658327697637818380) (lf 3293463) (lf 3293463))) (node (node (lf 84023517546408279781031942) (lf 7379535384781250838556) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 100617327796375) (lf 8486511190180933402696) (lf 100617327796375) (lf 100617327796375)) (node (lf 794711) (lf 134702523875376) (lf 794711) (lf 794711)) (node (lf 3342663) (lf 792716004769005590) (lf 3342663) (lf 3342663))) (node (node (lf 2214846487) (lf 900814490588217388) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389089) (lf 1103469878763061256) (lf 106115691389089) (lf 106115691389089)) (node (lf 61030076604459) (lf 7305541231908302716936) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506557) (lf 855785095276511268) (lf 3506557) (lf 3506557)))) (node (node (node (lf 10000375941) (lf 954865384912748602) (lf 8781623067663315697738) (lf 10000375941)) (node (lf 7046750217) (lf 8412553067204515938358) (lf 7046750217) (lf 7046750217)) (node (lf 13490512009) (lf 1130491477466808342) (lf 13490512009) (lf 13490512009)) (node (lf 2007229) (lf 1071931485487693832) (lf 2007229) (lf 2007229))) (node (node (lf 3288473613) (lf 1026940571136852058) (lf 3288473613) (lf 3288473613)) (node (lf 12819226795) (lf 981886981401952314) (lf 12819226795) (lf 12819226795)) (node (lf 121510599237829) (lf 1130496975964553252) (lf 121510599237829) (lf 121510599237829)) (node (lf 3211559) (lf 738671705165348884) (lf 3211559) (lf 3211559))) (node (node (lf 10805747849) (lf 900805695434719260) (lf 10805747849) (lf 10805747849)) (node (lf 1414164371814629402) (lf 8486511196778003169364) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6913040483) (lf 134703329247300) (lf 6913040483) (lf 6913040483)) (node (lf 3178841) (lf 909815090625380378) (lf 3178841) (lf 3178841))) (node (node (lf 10625612834976808796176) (lf 981879284820557868) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 13356277955) (lf 1130512367248523272) (lf 13356277955) (lf 13356277955)) (node (lf 16040911023) (lf 7231799291609604079624) (lf 16040911023) (lf 16040911023)) (node (lf 864776899690758172) (lf 972878685722574886) (lf 864776899690758172) (lf 864776899690758172)))) (node (node (node (lf 1122313) (lf 105562445103168) (lf 1122313) (lf 1122313)) (node (lf 102815948431523) (lf 8412616117599299239990) (lf 102815948431523) (lf 102815948431523)) (node (lf 981897982089117834) (lf 1103500666028621846) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3285391) (lf 675616911664529420) (lf 3285391) (lf 3285391))) (node (node (lf 1812111379) (lf 125353654567012) (lf 1812111379) (lf 1812111379)) (node (lf 12953460909) (lf 8043735284817523802176) (lf 12953460909) (lf 12953460909)) (node (lf 53332287348809) (lf 1103512761596231716) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178801) (lf 7305631310497920057364) (lf 3178801) (lf 3178801))) (node (node (lf 32437539397651) (lf 981870488727535644) (lf 32437539397651) (lf 32437539397651)) (node (lf 1564735) (lf 123153356161110) (lf 1564735) (lf 1564735)) (node (lf 130307497435301) (lf 134702925938750) (lf 130307497435301) (lf 130307497435301)) (node (lf 3539301) (lf 972881979022753818) (lf 3539301) (lf 3539301))) (node (node (lf 12953329809) (lf 981886979388424244) (lf 12953329809) (lf 12953329809)) (node (lf 5704818693) (lf 1103472078054785036) (lf 5704818693) (lf 5704818693)) (node (lf 2023669) (lf 720650714149552136) (lf 2023669) (lf 2023669)) (node (lf 837764098019508268) (lf 101166479114282) (lf 837764098019508268) (lf 837764098019508268))))) (node (node (node (node (lf 1204357) (lf 116557561364532) (lf 107764488405060) (lf 1204357)) (node (lf 29140078338083) (lf 981901273039798324) (lf 29140078338083) (lf 29140078338083)) (node (lf 98531217785703672605851654) (lf 1103464382010146836) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 958517) (lf 7010528434717234380808) (lf 958517) (lf 958517))) (node (node (lf 95118293082253) (lf 109960491892808) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915728511141) (lf 1035927977907241014) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893198023) (lf 138002265882650) (lf 13893198023) (lf 13893198023)) (node (lf 3211535) (lf 7231844329804901122060) (lf 3211535) (lf 3211535))) (node (node (lf 117108525670547) (lf 85767678754844) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512784544503578646) (lf 954873079279550536) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 137453719216338) (lf 138001058709546) (lf 137453719216338) (lf 137453719216338)) (node (lf 3277119) (lf 101165136298006) (lf 3277119) (lf 3277119))) (node (node (lf 103914654638221) (lf 8264961094718503436332) (lf 103914654638221) (lf 103914654638221)) (node (lf 864796144299262110) (lf 126451891126374) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1108016365720617126) (lf 1103512765085892696) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424633) (lf 747687705076613156) (lf 3424633) (lf 3424633)))) (node (node (node (lf 2483101701) (lf 900819990092513334) (lf 7453376426261984362564) (lf 2483101701)) (node (lf 127005875298467) (lf 123152416636980) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166964745) (lf 1103489670777962516) (lf 48933166964745) (lf 48933166964745)) (node (lf 13872496543863466164312) (lf 7969849198544423469064) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1433739) (lf 123151745466379) (lf 1433739) (lf 1433739)) (node (lf 7449485359) (lf 900822187169611834) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 1130507970812559392) (lf 14295916739) (lf 14295916739)) (node (lf 3244315) (lf 7453250294686092181516) (lf 3244315) (lf 3244315))) (node (node (lf 100615985488019) (lf 837755299711893532) (lf 100615985488019) (lf 100615985488019)) (node (lf 7010591510958326464662) (lf 1026930674257133640) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 745551) (lf 1103489672657010736) (lf 745551) (lf 745551)) (node (lf 3162443) (lf 7969849206241004863510) (lf 3162443) (lf 3162443))) (node (node (lf 4228112411) (lf 8412670155297269645356) (lf 4228112411) (lf 4228112411)) (node (lf 106115288670369) (lf 1103473177297993736) (lf 106115288670369) (lf 106115288670369)) (node (lf 1630363545428901930) (lf 666607513386516488) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3408255) (lf 972867686445547556) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13221666949) (lf 981886982677020730) (lf 13221666949) (lf 13221666949)) (node (lf 7046832137) (lf 7379562420672666271798) (lf 7046832137) (lf 7046832137)) (node (lf 119310502109321) (lf 1130494776001740822) (lf 119310502109321) (lf 119310502109321)) (node (lf 1126034063100707004) (lf 6051198665889813790732) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 9731940489) (lf 119856096428122) (lf 9731940489) (lf 9731940489)) (node (lf 16040583343) (lf 1035930175990972474) (lf 16040583343) (lf 16040583343)) (node (lf 9003002018649834406036) (lf 138001058660388) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3408169) (lf 855765297221812244) (lf 3408169) (lf 3408169))) (node (node (lf 14563844233) (lf 8486457122796149047324) (lf 14563844233) (lf 14563844233)) (node (lf 9224227824150620029098) (lf 1026937270387376212) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15504023779) (lf 138002266783818) (lf 15504023779) (lf 15504023779)) (node (lf 3473755) (lf 792723697592205338) (lf 3473755) (lf 3473755))) (node (node (lf 10805829789) (lf 1026915280154820652) (lf 10805829789) (lf 10805829789)) (node (lf 13624729795) (lf 1130522262853320712) (lf 13624729795) (lf 13624729795)) (node (lf 1941681) (lf 720650709317664776) (lf 1941681) (lf 1941681)) (node (lf 85770967367708) (lf 855775195645329446) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 13490069641) (lf 1035933476740448320) (lf 13490069641) (lf 13490069641)) (node (lf 837764100167843978) (lf 8265096208204882935862) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 981897982089117834) (lf 134700912082970) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3416479) (lf 7231799293808627335180) (lf 3416479) (lf 3416479))) (node (node (lf 10134659219) (lf 126453166194790) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 981890277923536960) (lf 1466419) (lf 1466419)) (node (lf 66526963769429) (lf 101166210785318) (lf 66526963769429) (lf 66526963769429)) (node (lf 3391797) (lf 6494001592850987663380) (lf 3391797) (lf 3391797))) (node (node (lf 50031738707987) (lf 1026906485001322524) (lf 50031738707987) (lf 50031738707987)) (node (lf 4362592303) (lf 126451891093590) (lf 4362592303) (lf 4362592303)) (node (lf 9003074083391570215076) (lf 1103500669115629636) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359083) (lf 828753601639006240) (lf 3359083) (lf 3359083))) (node (node (lf 2617548835) (lf 954868679756480564) (lf 2617548835) (lf 2617548835)) (node (lf 125908377215173) (lf 1103475376589717516) (lf 125908377215173) (lf 125908377215173)) (node (lf 2007219) (lf 828752500516749320) (lf 2007219) (lf 2007219)) (node (lf 94567328825388) (lf 972870984980430890) (lf 94567328825388) (lf 94567328825388))))) (node (node (node (node (lf 1204359) (lf 119852807651339) (lf 108864000032838) (lf 1204359)) (node (lf 55528894341157) (lf 116556286296116) (lf 55528894341157) (lf 55528894341157)) (node (lf 127007083520195) (lf 1130491477332590612) (lf 127007083520195) (lf 127007083520195)) (node (lf 991351) (lf 7231916385199915925512) (lf 991351) (lf 991351))) (node (node (lf 774698310208405636) (lf 1008922873824018516) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915460010125) (lf 864793388808405050) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695945) (lf 16845176858) (lf 1695945) (lf 1695945)) (node (lf 3326223) (lf 6125057699778824273932) (lf 3326223) (lf 3326223))) (node (node (lf 117108525670533) (lf 85769020932124) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015777091751) (lf 1026930672914841672) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832853205) (lf 1130512369530224682) (lf 14832853205) (lf 14832853205)) (node (lf 3440961) (lf 720658410730946582) (lf 3440961) (lf 3440961))) (node (node (lf 846764701413179532) (lf 837764096744439852) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 35738356162593) (lf 138004682154094) (lf 35738356162593) (lf 35738356162593)) (node (lf 8121032807) (lf 5460866824533992112136) (lf 8121032807) (lf 8121032807)) (node (lf 3539321) (lf 7010528450110397169700) (lf 3539321) (lf 3539321)))) (node (node (node (lf 4630618117) (lf 981884783653765174) (lf 972885278631592004) (lf 4630618117)) (node (lf 1035927981061849222) (lf 125352379449396) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259970569) (lf 1103500665894404116) (lf 57729259970569) (lf 57729259970569)) (node (lf 2056411) (lf 882780300735184904) (lf 2056411) (lf 2056411))) (node (node (lf 1695879) (lf 126450683002891) (lf 1695879) (lf 1695879)) (node (lf 4228243495) (lf 8265096210403906191418) (lf 4228243495) (lf 4228243495)) (node (lf 981901281160872082) (lf 1130514567882424352) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3473693) (lf 855785093665898508) (lf 3473693) (lf 3473693))) (node (node (lf 12416376981) (lf 864776897476165660) (lf 12416376981) (lf 12416376981)) (node (lf 9076653869361651826838) (lf 1008922871206690900) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843297) (lf 1130514568956166192) (lf 1843297) (lf 1843297)) (node (lf 3391821) (lf 1071939182069088278) (lf 3391821) (lf 3391821))) (node (node (lf 516127) (lf 1008900880974135340) (lf 516127) (lf 516127)) (node (lf 869299194036617376) (lf 1130500272620437512) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15906676909) (lf 7231790284410349322248) (lf 15906676909) (lf 15906676909)) (node (lf 100064886702087) (lf 765703203097755686) (lf 100064886702087) (lf 100064886702087)))) (node (node (node (lf 73735) (lf 1035930178205564986) (lf 73735) (lf 73735)) (node (lf 32438747504683) (lf 8412580088802280210486) (lf 32438747504683) (lf 32438747504683)) (node (lf 7181295691) (lf 134702523662358) (lf 7181295691) (lf 7181295691)) (node (lf 909375) (lf 828743704692031500) (lf 909375) (lf 909375))) (node (node (lf 10805715081) (lf 1035951068658057312) (lf 10805715081) (lf 10805715081)) (node (lf 4362477613) (lf 900825484362317888) (lf 4362477613) (lf 4362477613)) (node (lf 5973401671) (lf 1130511269615927332) (lf 5973401671) (lf 5973401671)) (node (lf 3260715) (lf 972858889278275604) (lf 3260715) (lf 3260715))) (node (node (lf 14564139169) (lf 1008892084881113116) (lf 14564139169) (lf 14564139169)) (node (lf 1126004372998078634) (lf 1008926169741606998) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15504007331) (lf 134706147819630) (lf 15504007331) (lf 15504007331)) (node (lf 3342687) (lf 101166478606362) (lf 3342687) (lf 3342687))) (node (node (lf 15100813471) (lf 900819985864507444) (lf 15100813471) (lf 15100813471)) (node (lf 15235375299) (lf 1130534357481406472) (lf 15235375299) (lf 15235375299)) (node (lf 958547) (lf 972852292208508936) (lf 958547) (lf 958547)) (node (lf 1026906486276390940) (lf 7969903258232626429990) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 221195) (lf 109960223178824) (lf 221195) (lf 221195)) (node (lf 26941055131661) (lf 981884780365398070) (lf 26941055131661) (lf 26941055131661)) (node (lf 182523896823820) (lf 134701314785306) (lf 182523896823820) (lf 182523896823820)) (node (lf 3383707) (lf 792710503452590092) (lf 3383707) (lf 3383707))) (node (node (lf 14161207443) (lf 9329115242) (lf 14161207443) (lf 14161207443)) (node (lf 12550856883) (lf 8265123235300205346880) (lf 12550856883) (lf 12550856883)) (node (lf 12691900403601495457864) (lf 1103489671985922086) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3522869) (lf 747678908983590932) (lf 3522869) (lf 3522869))) (node (node (lf 85232590957989897410068490) (lf 819749693805723692) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4228309039) (lf 1008926170412744794) (lf 4228309039) (lf 4228309039)) (node (lf 61029942616103) (lf 1130514570432561222) (lf 61029942616103) (lf 61029942616103)) (node (lf 3506539) (lf 882806692772347936) (lf 3506539) (lf 3506539))) (node (node (lf 6644129827) (lf 1026926274868150324) (lf 6644129827) (lf 6644129827)) (node (lf 1026937276696404162) (lf 138001058463756) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 2023603) (lf 738665112659066888) (lf 2023603) (lf 2023603)) (node (lf 1026915282369413164) (lf 101166881767472) (lf 1026915282369413164) (lf 1026915282369413164)))))))
set_option maxRecDepth 524288 in
private def p33145 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f7c485824b218a3442878c1b5024d242e4858cc70c8243c41c950eb9216331c0ad8d60921743bc1ca82991a92242c06a910705a63444031910f17be44541888d610642058463a8d9921d6049c35386650d8a15040e85115a20e0b4c688806321de0e5414c8d4901aa242c14a8d2d056202043208393073a073c36286650d2a435c054510fa1de0e5488382d31a220a641258d48a20f0724877839505321924320839b072e0d0c1e050efa20e02d48775107982a0e548869103198e0334164807d221e34b488390ef0176071463a8ca1030a03c403090d7121643ec05482b91a2208ec18881270d4e1aa433286690d8a1ad40e8852d02f543be1ca910d059219048775107872a44341648641220e43be8778396a20f30541ca910d2206331c6508185221e34b432486450556080468882b900c600bc066890b00fa18fc06181c508ee31d46c990d701e2143c88351138f461ad2887cc15072a44348818cc7019a242c164807d04f6190431f828f04f233c4017803d1942061404a868b0cca1acc88783970186071423b8c751b2603c4888c50f02f5443e1ca90ef221b1924322864105520ab404382cf221143de1ca86490c8a190405580af01620e5c17690f70552442e1569109840609e287bc3950c8202bc058839705da3524868864901b2035c1e090f717bd1c963d08724a20f05ec05486b5220b1e8c34b510383861904164910187620e5a1cac3951ac143fe36281d0a1f703c403090faa1cf073c05490dfa1be1b1286dd0db030a021460a50d38c0a17e4034806b067a434a1cac64121ce43d41ca8d49075a0e5c87cc0af05e943d632081c3075e0e5a1cad0ed1a5a0e5413e8cf104fe3054028808521ce331c87a8bdf21f2060404d90f721a143e602f80d512160ac404090f9038a31d465090d721fb03c405490fb8d2a1a5c34c86650cd219ac36286b50d5607440bd852b025143e6320839b21ef0c7c1258d10a1eb014404286490c8e035c04d81550345439e05880b721da34b41ca82c91a9209f4678827f182a014404d82d31a22439c125815517bd43ce35687830da5439e32486470346056c1258bdea1bb1a9c3d08680937b1e8c3514395a1ce35841d68d49137a0e54320822719e2091468890dd063e0e6a873c9bd0c8243741cb49bda1ce26f286ec39505a60b246888d49048a089c67849bd8c7e1fe405781c5038631d486e8d932132362427289bca1e30ebc6b050ef875a3582876c641045b021c11650eb81e23282874c6730da9439e31f80b501863284871c50f21c543963db87798f521de2871c4731b2508b61678274844f089c00c822ca1c3190419083af0725242e0d68ca0872b0e54869890aa1bf1e8434a50dd9942331c86d86490c8e18fc2878909034a068c027809ea1b706040c18185188e305486cc04f0135435e31f848b090e43566c490991b25434e32080bb017a0e6a485c64512160b242ec490b872a19041c9839b0386242c5ef8d61075a352412582511a22270c678490b9ac2331c65086490c8e05840aa8d990a96311c0d185410306242a868c641219f02bc058839aa18701ac16989c3840208ea4d7c3c1072d0e564e186450c7e18042f885730ae2430c229846f13520e544d750c380b2433c6ce86010bf210e46c4907b218a16424e1c6450c0217c46cc89c3218615cc2b88d9d00b226c422090cfa0f22f7a866c01b219700bc11250c9809a41e2863c6270f67198433fc7b30cfe1e963d28642a187191431f86010be215c41f989dd139e202423a83949387430c8628d990c0217e463a8d9d0b2213842cf89c2a0cb187c83250c5863e3582861c3211ac10e562328d9287270e540608392a183190416b85d101860e5a383c4950ba119f633e87068cef0d3c384870b0cfe19dc37a87930e060c2431c8249062942be8578708841b082c106860c8cf719ec3ce50bf8c36195a85ec7950def1ea437b46798f2e19e438f83a0a177039c0f94207840e00c285cc67f0e3542de1d183170e361c063da8700a16b078c859c11b0345270627889c0a1631ecc857c7b50de9421e18586f98c86421c37c463b8c2218ea3c6c78d0bd91af635e87478f321d1a3aac7b50ea942b6320835906b60c1413950ab8f321be2854c2f305d6031a853c3690cad42961668272a14718ac1ba8314a143185427584af0989427e00b802d080142761028203212d426e1ac9097010e080c1678272a133022424b83d708ed0d76320836306b9425e320835ca12b0d9c32b509380da108a848c72b211f1e0c356508d817202fc018508b8c2615ac844c6430ed2421e3cc87aa840f0814103860ca10b01b424b8422a10700b4090508180ce038403c507f8a8e195a83ec50f17a511be04483d108dd41ee249806d088e0f3c212507980ce038c22a8078a0ef019c249844f084911be248846ea0eb124c2278422a0e7190c1d087a70f521c72838c7b50f4941be1048270a0db184431c85650f2a1d9e3d48766a0d70a1c834c6430dd21e1c3d6506788ca144a252c49d094a031a832c63920c71984830c79320bf1ed43d9505d8c0e17f42ca858f05aa08ea25cc6110c4a18ea25bc4b7097200c282dc6110c761794184505985fa0dc41a65057a0ae13c42798ae2a0af2b7c27d8af8a0ab415453484fb1501415627884f314d9414e57e8b0709de2baa31bc6110c6d) (ReplayFast.packedGroup 6 0xd3c1d090b90e1145f61ba8a52a2f70bec18451779ad212246b95171a2da312a667c2fd06fa0d3a351c6a30f461a0a4d0cc850b5e325a481c2d9134219a44818cfb049a35724d1d07d1759268632082d713420e5c48190d30e0e192416c83c10de6173406f863f018e1fe429a87f693430b5c48190ed05b2192432080c3035607140e185d118a60f04667858d07260c444d08d5309160b741718c61191a1394078915c934318fc4d185351341459e24a80c6a2bf122c243915ea26b035c89a490385b2459c33282d721ea0dbc324864722ea240c0d1811902aa0b64332917122ee09445ed51779a1a0b5c8ba80bb063e08ec1008ceca2e3094c12b8bb9176a080411249038b8219048b889011206244430b82fb20ca187c129866121620c228b8c0af016a45c40aa90d922ee45ec0c28bb104ae33128bdcbad22f3095c64f51779746304612b8c10a1b302bc05a90d8a2e3028460fcc1f22e22f8c0c18be8a2e306240c28c1a983f307c63c818717d9459e1b786490c8e459c2e082d721ea45c40aa81a322f245da8bac64122e945e62e0836f0c7e19041229179139e267c4c7817322e7185c8b951798c220934832517792022444126861720c945d61cd8343072d45ce17d9156a2e3092c1268bdaa2df451c62581ad189d45b609380f101da306a2e4c0630d361b4c05485c9046545ae13380a9220a1b6a8b4c7a10db1459e16c9144a2cb18fc69190991a3d458e0fd85830465439e3c886d0a1c309141258bb4984f1b24342c7910d0919ae31f8bd321322f3a332c395056e19a432091610cd6456c332832121c232041c98ca9073a06b40a4813f1772309c02f818321cd1996334915b0cd6315c0de8664a2b701fc640466b81aa456c65446658cd2315c8ac8061072a458415b864101521a5434c86650cd61b14355916319520ebc1c98311024d458e8ac80610c82049c094831107260e7429781d4a2c318fc244848d22bf341c84c8d02a2bb0184054911f025d456e069815b177145660788c80a2af0c24857834ea2ab1ed43844d858afe160c6c2515381860e6a8a8c63f229f0224239514d81aa034c5d8514ba17a18e28a4c085013d451e0d781b518f1451632285d8a28713845b251418c8218142fc81c321ea0cf41cd513f9a0e160c6bf468d8f461a3289ec63f1902325c2c19099192941c62f6864320e21e2289dc0dd2273014404d46cf8d9e44de3d186daa26b0214023809aa26719243238143226304f40d1512f8c92191c0238049034d44862489120a25b12242468d7e8ceb1cbc05486750d3d44ae34c80a8a24f1e4439446d58daa1d74396512380c601946815121810a446631f8472999f192432086050bf20cf41e0839298470f24272841c97e318fc244848d135f34fc84c8d3a900b16bc1e4850f08d519a64d7910d21da0e543348d17072a26bc33482d30c9219040408bf1100a0f041c9839706220cc40d59120900b2fc41ca89af0cd24434169864103860e5c1cd833117fe31840358c8d036a0184067827f073a0af4040880501ce031c2418672900b022440285af1aad2fc61ca89af0cd234c2484c0890922031a334d10d21da0b4c03586490c8e190431f831f21ea0e6c11d80b5018606ac01781f50402069423b8c230cd232bc6448bfb19a6344c69f81850a1e0a04484466980c2314c66791190cd209f413f8bf0a2330adc65f8c0b192e03540c2848f21f9333e3248647034a18fc5fc8ccf190a32ac6918283030a143c4844c23838a02d4876911918b126be169806b1846080489182d3072a192432089af035607140e183c107260c44893466f8cde02a2894c7910d55449e042890b18a634c4890c2b718c232cc646806101e203540939127223f1aac3c886988cdf19bc34d46f38de62f0a4d7c2d3135e308c100808500d6031c11e911d8c0217e4249858e8de7095c6ae469d81a619ce054869d05ca19cc379511b837206f46254c5380fe02046424c239846314a88bc7a10d4d314e169864107360c7c88f80472239308e88b86490c8a0b4c042890b054a01ac1ca86470c0217e405781ab038a070c8908081057a308c11d823d063e446c02380790136068c0898031083e163a611ccd318a631f465280d5091e43f404281810306026c0278c22a1fb018487e512798c2018424780a8a24b0b4c0359123863e08ea890c2d300d608ec18f8d168d731e0c35c4669857a020431f84890b5e273413386db0cd21a5c05480d50a1e31e288fc6490c8a0b4c042890b054a19041cb839b063e26bc1e081e50135447666b911b9a6209445e15119805e18fc06181c508ee31746298c4b18da09f42d7850f1399445e324864505a6021448582a5222d26be3248641015e03644d75117803243be04280dd013d337e66f8bb50866338a485c64122310e5632486450c820e5487780851216311c1699117054a44661048278a22f311c8628d60a22b15ec20e510f843a2da2883c7250d89431632083ad063e0e4a623c90b19e234441248d9c8cdf19bc3568126921743bc1ca8295053234b46a480810562242c0d581c5038631d46508cc721ae018406a80a9218a311c68850f7873a0c441c94c4781aa092c5ef8d61188e43ea485d0ef1216060402890f721d7021404e4c4782b605546638183188d431603582d30402431411d490ba1de0e5414c8d4921d6)) (q (ReplayFast.packedGroup 6 0x33ea8acd1190d4e479c2e2915f22b2456c64080d10356030402f91a915e61ab40c2878317ea1a6c8df80a919e60af42ea8d10a233479c35385c521f747ac67a4bff879e134420045c58b8a092c369c24f1a8d17162e2831122ae1b4c1238cd68da7323403f80d10356030c05a805f236246cc68b90fb057202a424391191aad171612586d3191232341d685c48da706ac12580d100be01fc07891a915e61ab40c081850f06171434d86d3048e478c1d68bff233a335a8f6c2ef077947ae12b8d0c8d4f19041ce86a706220e4c8f3517d818202d432081f503f645f28f3c1c90246071a384c183030a30d4601804f01391a9e1ce80d10356017c38485c5190201fc8d486a70d5a1e843c1868b0d36457c05491e71996095468651e7990201fc1ce80d1015e030416e8cf5233a0bd45fa827b23a700cc8f345c58b8a093c64f45c58356092c068805f00fe46a435687830d361b4c2e2824723c517162e291d2a3d315ec2e851d3848e093c8e951e7830a025236fcd2d236233c22e2c05f035646a435687830dbe01fc06880c3015e03040fd82b905ea09ec2e28266a3c706ac06180c119a607ec15c80a904662fc42bd91118ba23522384c39d0392192432381a523c61c2403f86490c8e07240d2805f03561c248d486ab0f221adc07881812222479a384c0c10496091c38451e78392479a384c7091911479e3248647034a0304125824723ca339c36c8d3ea3cb030c05a9118a3c706040d580c3016a017c31f8c8100fe03c48d486ab0f221adc0bd850f08e6341a8f0c2bb056234d28efc58d0ba1477602f8039087e01ca8afc63f22bd44562398d7e99c70b0c6964cdf818602d402f806f0c7e339c84c847719c60f0c1e884e519be1052121c0c3018202ec05a863f1ad2426423b8d67005e0f0c27291150485270e06080bb138533b6128825719d9476e2198416a3b315ec11e51d7891e435a8eac63f0c820dcc52551d399da46c46954ca5995646c465251d181a233128e7c24f1ae1437e05490df03a947361ce827b05e9171615c81fb01021a6c36980a9046615ec2e285d121ad472e89486b694c7298c5545105802202a48828666a2131d743704cd38c82334c6898087221147261909156a38f471c65051b1840646c28e3c3491a59471623b8d3ea387080c15451c18d3e106c397c7190e5d46fe0428641052209d28dec051052a080c11251bb8d2e02a28dccd13069234d28dbc087183546d68cc83a4a36706040c2919d17fd46c63208087051e09da8d7c2d50bb146b617782a8a24b080489251ab80be032c04a80730d0a1a3a8d4c0f1024d469e1a48264a34b01ac8c651a385920e5a8d0c08104c9465e1278cf4a31318448c4511d8b9a44728c8c2df074945e61b983a0a28f0b1413c4c1b8c82465a385c7a90e152bce02f80d1035e073c09391290d911bbe273854a8cef1bbc60d867715e62eb233bc677217345e46444af382aa323233bc6ef183619dc0ab814f027a326c63c8c4b1217191c8c84677975a19dc3778c1b02b2323233bcc9b121619da500c06d09260f3c21146778cee327a349c6e10eba1a4a384cc7d0db3036c14c82f48cef017c3778c1b0cee0c4412a824f191a31f4640805504020c9418f82251896323c0a8827b05320a3c8a38c7917d2321462980d100660aec03986810f421a9c36c81270016099a377c6770622040c64683430dde05140ad815f18962eb464d8061006a1c2464790b9037645b435387a10d0245e464480e5058e0bd4485807301962fa414c8c7d04aa327a485c441193d1c2618f910323291bbe646867718f21bbc0d8916f0642323a377c6ef1912192432381030346323433b83430e12307c8ce8c7d01b602141888af3191e468419282c71896242c17a806122da3214629827b0d5a0aec0fc87831401468633b8c8d0686320485c824702922eb2579c6ef1912192432381030346323433b83430e12307c8ce8c7d01b60c4418f83210592320462582f500c607dc8b6827b05221ab46428c530f060ae4500c6df04cd1c26320891f127e24dc17d83730e111bbe32486470206068c63c8677191a0d0c32086ef123e24fc49b839f22e6323c122831f19011bbe63c86490c8e040c0d18677191a0d0c2f88603183e021437784d714020e7c647832102ca011c06b809c94032bcc50046ef8206307c63c80d50cee3234188814d02c2312c8b78bad00c245b4128824b0d4e31f464087a100a20c7c10086ef191e089415a839f04f60b92579c10b15e54676042919ca33f192432381a311fe25f460f919d81b60a6489c519b83ca068a8ccc7970e3d465e10482cd04f14656640824b1911464e163823a958b18e4541c6430f2a1ea43d346778cee2b141be8a828cf719ec3a5518d858e270a33bc677158b18fc3208ac51599455e32083ad07252b1629a8ac48cef19dc5414a898c2e0bec10c9156950718fc5418a88a313187c31c46778c5618fc8c48677231946462a084e10a962db2332c66519e9463e2e08590a31b28c429a8a288cef184417e8676a31709346b851898c7e461e5c4853516f146163128639062a09341d04a838a6a2a0a8c1c5c10bb11e5e3cc87968e8b1ea43a251818c2e0bec185517f88ee35a28bec2791a31298e1ce864114c645f285ccc81191e18142fc864118960d041898a5314c70df41b98a628e13) (ReplayFast.packedGroup 6 0x171c5b24c61986a07140fe8123218a122c8db8c530356017c05486990f221aac63084e50e2d30d60c08381091609ac0fe8123236e314c0d5805f1a3235cc65b82bd030606140548c3518061a5c8ce90d90f46336c13d86670db645fa134c123236e314c132826903f233c42d78cde99c7122c13581230186030405d80b50c7e31cc23b851107a2324a615ccab030630aa38bc05f02510e0609191b704d61c5413591e518e6048c8db8c53091606ac02f865b01521a5c3d186db06921c5c132827b07011c5e13581230816030405d81f50c0217e42c7823c870309ac8f28c730692048c8db8c53091606ac02f865b01521a6c3c18717081607f405780c1017618042fc858f04820bd4188839d0701331602f80a90d361e0c38b86990f221ca434b87a30db610cc1e284170af608f412081f5062209948e6838098e7048c8db89a18cee268465049c38b5e11aa32dc2bb19c5144634c87910e520f0c017805f0866476420b426b8baa07f20ffd0c518c107f609181ab0186030402f89c3191207f469a81c50cd231742e891df01e215ec6a38d3b0872122c27281292122106a0fec1231386030c06080b50c7e07f45f88d4923be34ec24284731a7d07f609191b71386344c15d8c8906922e6c62981ab0186030402f863f0c8202a434b87a30db631cc69d90991a7e477c6a485af159a09ac32d851103fe07f4838446985760d24006800f02fe11a41354c73824646dc62989c31a260aec0d5805f01521a643c88729018602d431f8d47087231cc20b83c307924712639c0c3018215ec2be91109387048c8db8c530356030c06080b500be18fc86b85d10af6163466282b51386070487180a90d321e4439490fb04ae31cc61184e51b1e10741e18476a1f7048c8db8c53056a06ac02f80a90d2e1e8c35a80c3192a347c635834901e205fc2878d7fa2a235fa871c0c3016a18fc24584872229331686b8123018603042e8858d0af643ec8db8c530356017c8718cab196e331465d82b1038a10e42458c4f015213948e050e3a1ae048c06180c10ba216342bd91b718a606ac02f81c10386318c6768d711ace10e4272848b0cea106a86bc123236e19a467690fb18a606ac06180b500be18fc87191db1942331c8e381c118ea03c486b80a90d2e1a643d187910d6a1ca40bf850f1b26426423b8d8907860f442728415086635f28edc05f024643ec33491b719da197c871d1b718a606ac65b8c8f173a35cc68c81c121c6318c05480f10d2e1e8c35a8739048616bc287846b079605fc1e68659069641c2121c1ab21c602a434c87910e5218fc6b4824321320c446b384e522b945fe09191b71a32314c06180b500be18fc01b81f90022099c1e185af22fd44b68968d89090a364a8e9c695015144e68908d68a1f707244e14ceda3c20ad468c49c3824601bc67686f313860c9418f81c6824744e487d85d50245474606985d5195d44e6091824b049e17546a350e38c7e121c2458d69194b42646b34123824607146528ca999520b041618cfc9953344415f8d72994b44e409181c1038a030405a8641194a34446638d73195234b413c8203048e33c2654cca100fe06ac02f90d701521a5c3d186db0d6a030c05780b50c7e0d240fd826504f6436c871817c994b048c0e28ca51952478c060824b048e334a89ec50f1a7d32a665291d12329329624791390356030c05a805f0c7e329433b8c811952314c64289a1015216bc84c84770d3244f464a83c307a21e44649872923b532a68d8824718f9329609181c123a2474c65482471949474e24791390356017c03f80a923a21a543d0868b0246071432f807f018202d43208d1904ea46fc13d91d31805478e32f8cfca3a3123c89c81ab00be01fc05486970f461ce409181c5018602d431f847300fe123c31f86410cbe2e746b4850f228316bc566846b06961a9e32c86a6949318fc3208a49196d44e609181c1038a030431f864101a2034c0658c79196e331c6578bed237e44846558a49997e17261a485af0a1e2b32091c1230b92315a491c0d30baa3172353c3cb079a41c22e4c24f18e5171606080b50c8207d40fd827918b1048e30285f902461714353913922820dbc1a085c88e2b197c69645c9849e327c127824704960c4c15f81ab0186030402f807f124632bc8e88ca503f60d241c087150e2e1e443c186d10b9208cc8f48cc69247091c1258313018229241a48cd323c60edc52d81730a5a248c0ed8a5ca3c7345c8d88cd6949318fc3208a49149547562d78d18a2b70bbc8765139a272450635385c5024603041278d71228233128acc7a90f1617b289cc6a7024618142fc836f06820c4c8ea83731493190429a8a488d4f171409180c3018202d431f86050bf219046408ca922820d0467e86a72232143c683909908ee340c01784e504f233cc1a48375149144661ba91d48d4f1714654915f0182048c8a08cfd0c0a17e41a08c8100fe06ac06180b500be18fc32086a719e609e413a802f04f611dc683850f14b60bbc67a80d3056a19ca52dc63f0c82296c1be8aa08d4f171465480c10246450467e8c810c7e19041a486a7153f2a8429a8a9e8d4f030409185c51952450467e82bb22be07643538cf5076e33ea353cc8100fe06ac05780b500be034c339827b04fe09f45fa91391995171635391e70b8a44648ac831122ae))) (q (q (ReplayFast.packedGroup 6 0x436e68885811b3943666018d1d1a31435e054911f0251001e05486950d321e843c886810e5201cc0038414a1ab0cc41cd50c58c7e11de04484769b33434c0634d7f80d60b1c0634d2d9a5a347460a41718c0217e40b84c1b85aa477a0b8c2cb02e11b7e69680871836344412386de857f0ad415f8cf49ae70b440ff4d1d858a46fa0b7c63f02de11ce044849108e519963328cfa98e7022431f8c7299c712448a84c73892203a4353c6a708ed319e1ca8d7282df143c0b78c671ad20b4c1648c7298cf143c633865a82df319c2878d9302de348c15e91d7037201fc02f8ce3015203440698cbf1a7e440c32f8d6899c7319c28781b90246017c32086990f221aac32d8d6907360e5c1888d1d19c6341a0b7c50f0c8205ba68ec24b1aae0eb469f4cf189324542671c33123521c5a66fc2571ae132ee06980cb17f531ce69f824b1a0d319e287849522a231862ea8d3f04ae363a61ec2571a5507fe320808704f2008432486450c82021c13a8279018e080c0ff4a49800601ca0b7c087183605ba353c023018d09ae13e890283ff037415641fd892a18042fc808718360b440b8c5950ba105be13c8d070406091c673412382de034c065812319122fa489085d518e5048e52481ff018645440fe81c30c7e19043538acd0246197c0b8412383fe190431f86a70182030c091816f01a609ac28881fd038231d456184e10a5e36642a48ac88d4f292406080c3024605bc069826b0a2207fc8a881fd0386070431f834918c635cc6b485af0d4e450c6b646a783fa070c061826b14920d243538d6694930304061812302de034c135851103fa070c491d1b70d5914468ef85d51a7507fe0b780cb04d607f40e180d3048607fc28846a7815e1134234c549095509ae0fe81c3038205bc0658123236e18fc320826b08d21ab43848349159a2b0c40285af0d4e196a402c4e518e91c2631f8c631ae6300c272912102e22d92234c26b03fa070c0b780cb08d21a9c287865a8d4f197c8908c148cb7197c6c944699806143c89c426b83fa07040e1816f01a6048c8db863f0c82248c13585d52372108e2728ac284d705bc06980cb03ff17545fd9121227907f60b780d301a2048c65781fd218a32ca0fec16f01a2032c5f69121024646dc65581fd1492331a0fec16f01a247420b7c1230186030431f816f03fa325484c91df18e507f60b781fd024646dc62981ab0186030402f81ff04d607040e1865b186a02a434b87a30d6a1b6c39c870923be18fc38490990d5a11a421180f102fe0d241a58b9d1ad21a9c4e1446998ea11a46b9470998d6347c6b3846981e20d240bf442398c631b423489c284d7048c8db842304d60304061816f0cb60e5415e81fd218a345a211c26b024607f40b78c3503fe46dc62981ab00be02a438490c5072a30f4402863f2132048c8db8c530356017c05486970f461ce434a87a10d0207fc21189c31aad108e06180bb00be0f0c0038423085a01ca61ec16f1aa5201609191b71a2d1c2634b87a30e721b6c35a8c53035618fc384817d02f6003435683491ace35cc84c89c31ad11c260d580af016a060435688050cbe1c2465b4805998e35cc86d834904f605fc00582648d5b1c5468c469f8d3e02a20ffc16f03fe070c35647178a1e31b21c0c50f0701196e32d82bb057a359c8ef8d728cb746dc68c8d1f23be196a134c65b0e2d07fe1348123236e05bc0ff8805038e31841ca82bd03fa30d462981ab0c7e143c61e9099197e43f46364c3d82de048c8db8c53035632ec87e8c6a84d305cc0c08123236e314c0fe816f186a06ac02f81ff100a071c6308395057a02a434c87910e521a5c3d186db0c7e143c6339099197e31b40c18185187a302c8ce90d904f609a2633c50f018635fa630c1fd0246071c862816f018603048ef8d52900b05bc4024c358baa475a402c1c50d5b09ac12185118a1e197c1c0c63f21a9090e31f8d672132143c6b441ff8a1e45920b7c123236e314c0d5805f04d6122c0b78ca1190a338c15e80a882e316bc6b4416f8c7e07fc0b7864102e22b34402826b081618042fc81c7072a170c2c78aca82e307fc402848b04d6048c8db8c530356017c0e3839502e202a415e86ad01e231620b8c17103fe14420b8c1ff100a122c13581710d5a31820ffc805070209ac09191b70c7e070c68c8d730486318c2728d690b5e143c5b2416f82de2014245826b024646dc62981ab00be30d40ff80a90c7e071c66f839483ff20141c081fd024646dc62981ab0d2e1e8c35a817b01e207fc6314c3582de2014245826b024646dc62981ab00be05dc28886ad01511c5e68c82bd1ae51ab609191b70356030c05a805f0c7e071c1ca82bd18b2139428787171a461ab423b878307860f44395841508663472288c6990f221aac34a87a10d8a20140fe81230356017c32081c7218a32cc28881cf21ee46a2288c8050916048c06180c1017602d431f850f18da11dc28883d118cd20161c0848b04d6048c8db8c530356017c0e28d191ae60af405486970f461ce412188051ad1090e09191b718a6122c0d5805f070209ac6b98d19057a02a406180c1017602d431f84770a220f446b2416f870209ac09191b718a6017c31f817302de30d40e081c318c634646b984e5057a2d942d78242986b09ac61a8395038a048c8db863f18c2337e15e8c5909ca) (ReplayFast.packedGroup 6 0x125487a8d98828f01c407980d1194901c607980d302fa07fc03f816f01e6029c0fe817d093a319c09185c7058e01ac662865d019631cc6b48cd70e761e4439480d10e120f2465b805f00e210540a384df1ad912760fe8349024605bc07980c90b8e190431f88571afe03cc0b7863f0c8201c4558849d1585171e2e390fa8ccb33f4633863f0c0217e42cc8d670b062e122e3c65f02fa34440be824f1b3914460a2834083fb03cc069817d03fa07fe69a865f1a9107f607980cb21b203cc065817d0cbe34b20bec0f301a603240b781230c7e190424a85d502fa32ec69a80850692215406382d519ea03cc06986d281eb444c39340f381e603d40fe8511072a19a40ff824b22c114460fe80f501e6048c037864105ae0e6c6788511063e1bcc2e345118a22171e2438d3e83fb03d40fe91d684cb0e7c55041fd83fa03d42418265183633c42e38d67090a35a22e3ccf102de18fc320834918c2117c566426581ea0994288c24b22bd099607980f504ca121c4d742bfa232296a132c48b01e907f607a81fd23ad07fe5f88d4883fb03d4079812303fa122c243916483fb120c6b9417d9ae6344a07ac0f301ea05f40fe86690cc907f60be80f5024601bc32082d7073607f418f86f283fb03d48f5824b01e905f60fe81b900fe017c07a80f302fa46dc67680a90d2e1e8c36d86b503fe337c16a806b02de01fc091863f0c820d2442b817f0016099413f8495018e037460841ffa36e30f20bec17d03fb03cc8a2417d837203d407981fd23c205f20fec49501ea03cc52485c682fb05bc03f805f0c7e190405486970f461ad436d824b19fa0d2442b817f02fa002c0c0826504f609fc13e8bf52276332a07ac0f302de048c31f8641173603d40fe8d490cd233d415f8d3b135e124c0ff8d130b5e2b341a5824f048e28c45c483090c3e452a0ffc2cf03fd0afe3348cf51a92192431f86010bf21914320840b0b0616645c28acb048e0afc12d85af04c634fc4e5912105510afe68982cf19a507f607a80f3092a0b5c6a381fd0a22465a0fec12305ae12542e88641073618042fc840b0b2a0c7c69840f581e645140798d35036e125407a91b705aa144468986df0872351a07ac0f3092a34d40db8b9b02de01fc091805f0c7e190415f80a90d2e1e8c35a80f5135e35cc68991b9223d03d60798d35036e05bc03f840b03fa344c8dc86df02fe10dc07780f101e92bce1a48313149526be31f89ae8ccb092c3324a49824635ca36fc07f00be03cc8f080a90d2e1e8c35a86950f421a0412d816f237229222e3c24b19e503d662e8d43028230ba079c12305b21b7c16380f3090603d428891d681eb0b1c2058c730baa44b2079c1b90dbe0b1c8db806b05b205bc09186490c8e18fc32080f31a3e440c1cb839b073a0c4419880f50a220e542e380e918e6031c04288d7034a16bc3ed8cbf030a302a2e3c1231956316407480f1018e2bcc042818517f103d603f805f01ea171c15e80a90d321e44355849318d5347e07986df058e46dc03582d902de048c5cf8511198a16c43564cc598ce03a46398d53018d16c631f86410b612e7e2e3865f0cbb124c6b345c7892a124c6c440f58926347a079c6df058e05bc091864101e60e6c18885d5072a03d407986df02460b1c320839b066246dc0b7807f00be316463982bd18da02a466b91150d2d03d603f863f01e213945b285c722b903ce36f82c7236e05bc03f812300be175413480a90d2e1e8c39c80f50dbe0b1c07985d500d605bc091863f0c8243dc2d8c34910ae32ca079c6df058e46dc0b7807f0246017c24a826901521a5c3d1873901e603d668c8c6718e6335c6b440f380fe017c05486970f461ad405986df058e01ac0b7863f0c8243dc1a48acd198a05fc32f865d1afa03d40798b9f08de196c2d890709aa7450c6b44c6ba35231aa66bc3c913852e7631f8b9c95932dfc2978b64958718fc3208ac90a5e2b0a61ac2ef013d2e765b285c308351b7e61a86df0c820b240918397075a434c0b7863f173a335c0748c730baa031c6838395010e235c2d78cf299af1b7c0b78b9d0baa0e5432082c902460e5c1d690d30c7e335c6a9909901d2355c063808711ae16bc68b4cd7973a1b7c32082c902460e5c1d690d302de18fc30085f9081605c41ca85990b06234c659c0e9018d32a63089064973b06e45ce4ca582460b243208397075a440c6594b9d892a1b7c1ca86410592048c1cb83ad19f6048c36f82c90c820e5c1d6839d220601fc02f82c101521a5412387a11966335c36291b3039d1b7e0b781230c7e1b7c0748b9d090617548bb88d119492e7636f80e9173a05bc03f812300be18fc32081b9227217546548c6701521a5c3d1873911a2359c03690991ad2450c06382c5228234628a1c63f010e475446b48d198ce33f431f86010bf2190420585830b3223444698b851596031c1628d1905d2098c4e551398dbe33f403f805f0922124c24a8d691ace32a463383c90b0602a434c87910e52105c21c8d708dbf30d42ea91390baa32a432f86dea27b03a488846df836e01fc02f80a90d2e1e8c36d86b502de18fc32086df01d20d240fd885702fa0994049818104f6028460a51398cbe344288fcacd02fe16c432e80f501e641c288ac7a30e71444604382c5018d43ee8e78cfc949329240bf50f78cbe1b7a871c2f1018d)) (q (ReplayFast.packedGroup 6 0x3cc2ea86d3094a25ac163806b0a1e0afc19281c7124616c41a484a1158525ae32f8d60894b46dc3248647077625ac0d284a492d70384163806b0c0217e402380790686113c2c7824091a3126c60d41ff991a01c40ad8bac81e703cc0ff8c811912093464f451180e2056c5e341ff83fe03cc28846f38c5641c2288c51119f9199616885d08b33019c02580788a23462c69a42658c820d2433241ff8de607fc038859883ff099437980f30c0a17e428781ff0a220afa132c0f30c920ee413286f302b61b4a379c2650de6196a2e3c3490b8d1bce07982650c920ef437986d28dbf021c32486450c82442c13a426580e21b7c1328599935e2f4a132c0f304ca1b7c4b585990c820b4404382790406292236fc2650c820b440438279040603cc36f8d071a7e091467346df81e6099404382d10c8209e41018021003218042fc86df015e030c2e889cb11a229224e5c02f004201c430085f9177e41d42ca46df8c8a192404382d10c8209d413c8203055a00844e586df149301c48708bb8939701c45df80d722cd23462ca844f00f10996079807104ca2f4c46889af82b6355a468cd23069234fc32483bd197e0e7c2e3c63f0c822a7a132c0f304ca23442cc85c692f319240ad83b88b8f03cc03885c7134605140ff496b80e216645df48d18a1e07fc038815b177921561a4839f15521194550409f854a027a34dc69b0151099632480f3077a1bcc13246df8a1e19241de86050bf21b7a379c6050bf2143c36fc1ff057e1b6e0a483408d5b192432386450552069435683490db6143c31f8641154226741cf827f17d91b6e31f8641195e2fec0c2850f12651ab631f8d1317f232ac0c2839f0a1e24f2132c0710c7e19045de8bbf1762268c1a482648b33143c0ad81ff8c9218142fc833907720afa079c64103fe02d406080f3192e17544d08d1d04f22fa400c817180e22eb423c9079192503ce0798cfd02e234648d88cdb049235c20b8c0f30baa319c0ff8d6902e216bc2cc80af0382090a2ccc1c700e22f1c0ad8d4c81e718142fc85d50b32341c356834118da0c4c36d80f31b1d1b6e6c986010bf219041a48a530b86164452846ad8b3201c43798bd28ccb16bc53145998c0a17e435685d502e207fc06080b50c820704369844f2266166400c804704f212922ccc0af017601e2252c63f0c821c541a4850f0cbe24cc4688cc681e70924079417180fe07fc061912302e244b42528d6919fa319c6b3917d0792160c2cc8c6301e219942d78d1921b246c466d803d10a9199606181710db5166667e80c302e2319c6b385830bf218042cc86490c8e18fc0e08cb70a1e19942d78d1921b234740c281a512d512960ff84a5018605c432d44a58c0a17e425286ad868207fc0e3850f03ba0afa252c5f903fe030c0b886490c0a0704369814906720eec1c0c50f057d07fe03886410702021c1628279004212945d680e1018e1ab420581fe8d5b12942ea8ca11902325c64786050c0217e42cc8c950b061ab41a08c4b06261b7a356c4a500e22eb40a48c8c894b19041c08087058a09e401088050702096c25290d92362336c01e8cfd00c617548bb8c671ad201fc3208087058a09e40fa8d670792160c3568c6301e2215600886670f461c9c61146ad80e21ab45e344a58c820e0404382c504f20084252880581d2124c06346ad8702021c32082c50d5a09e236fc63f150e119454a44a58baa196c3208381010e0b1413c80210baa1b4c07085f90dbe18141a08019100a143c03c84a506fa2b0a402c5f90c02166431f88051a22340c686850f0afa2a1a402c63f0a1e2a1c53f8d85100a362236fc5d50c820e0404382c504f21ab4369c0710cbe2f7a356c02b004218142fc8149067204e21c0c071070217544d086ad0da61b7c5e38d6918ce03842d78d4d02b6090e0388bc7081601b431f8243089e01e40248047225e307c4b646df8cb60d2430285f9068218fc32086df0a1e2b340fe85af0626344236fc3490c7e19042878a4a8da71ab42ea89a10da635a463385af0db7143c33246d38bf2175430085990d5a26843028381068219041a486d31a0e31b46c9913f06262942369c6ad0baa1b6c4d045c78c0a17e41a080710c7e19045dc8ba9178e268c57943818d5a17544d086d302861ab42ea89a10dbe215420586d30c7e0e046b48cb70486319c2d7844f2266171c4b6818518050e064d0865f0692102c31f8641198e0e0422791330b8e24cc468c1851829215636981430bf218042cc86d301c21924323864110aa35a467e8d6718ce23442c185af15ae05cc898897890ab196c36dc65f0bf218042cc8d890a1e1b6a379c1491aad1b7e2ea86ad09261b7c32d8d688dbf17e430085990a1e2e7c36d86650b5e319a36dc63f0c820d2432f90db15951b4e038863f0c822f1c5e98bdf069216bc4d18acc8d5b175435646b5a26202722e3c04701c201a403c417d8a1e355a038c17d00e2171a091c1e5078101c6091864105a60e6c18f80711919171e2e3817d00e2048c32082c9072e0eb4646465d8906121460d8d6683fb07f463a417d82fa01c485c45c780e2465224ed1e119da344a0bec071191e17540be41ff892632520fec5af18b105f6038865f1941051e392868081e7348c8d88ce680e3048c07980c901a2034c0388147197632bc042816f0cd21b4c67a416f85ae) (q (ReplayFast.packedGroup 6 0x1e8c33346438f62190a394c7af0c851c5e3d386428e2b1eb432147098f56190a2f6c78f0bd919c63c485ec8aab1d942aa40118ce20042336c66d0021199e33380108cc7198c00846e981e21b8603090f08da7149c85a43cb835a0f2a368c06b23251b1630b917a8d6b021c85246b380da41d22b9c6190ae508ee035823a88e302242384475811211d211fc06b047d08f6035823c848301ac1204279810e09e2138c08704e109ce043827284eb021c13a46ab810e41ba13bc08704ed0d66320835889af186c26b45178c7e145a28cc63f0a31145631f8514884b01b4212413980d204e204dc0850135028604280a08ae318642b845798c3215e22bac6190ae915de30c857689bb186c26e44d98c36136226ac61b09a9136e30d84da80f3019c03c435f8c820d7a1adc64106b50d5e32083568a3718fc28d442780da109a214c06d085100f622e803c8cd701c4335469987ae421234bc04b21011a560388bde8cef01c45eb465d80e22f4a32dc071179d17c60388bca8b8f01c45df45c580e22ef22d8c071177114460388bb488d701c45d8442b80e22ea2211c071175910760388bda879b0b5c8b343cb80fe03bc0c18178857f1bec0ffc7870dd106861b382a4833f068432a819e83fb07f40c281831ccd07f674d81871de105c629a853722b902a6036842a813b19541dc403d813e190401e839322b600f404e809f22ae02a40be409d813a19dc04f91030c92191c31f81a502e2143c4b68c1f02ae152c564417180e2268c0b840a9808e027c1648641073602d41c990d11869027601e809f22ae02a201ec09f059218142fc8641007a0cf40e2839722b6027404f85f90c0a00f419e82bf03fa440c33b86490c8e069431f813d03fd0afe2fc8605067a027c0708085008e440c32486470d6907f604f803d01530f2c68b409d82fa00f6188809f2206020c32486470c7e47248b781fd015219dc04e91b11a3a43b40d2827b007a05540ffcc1f0a1e25b204ec3110152190404f82c9075a0e5c05780b52206192432381ff057e011c0aa81a301390afe320809f05920eb41cb80af05ea440c16c836f0c92191c32281a5055605548cf8c1f0c2241cc49f41ff862202a404f82c9075a440c0388bb9134605c403886d9176a09245ed417180e22ec433b86490c8e18fc0d28ba3030a25b2054c1fd013e190416483ad072e02d488191c922de02a404182bf2362347487681ff04f6006401e815522da307c35587910d6e0f340b88be8879b020c078846502f500f60388bad1762268c5da8ba301e200f40c280cd012a05ec345834b8f421aca15fc09f22060afc1a583cb8b5e1754623434b8c92191c31f8c851956143c0b081550a96349c0d18c2b0a8225a215fc071057d07f604f864105920eb41cb80af239202a416c808306de18fc62b8c4b1732171438b848705ea09ec20e8c5903fa0ae45808267159a1b74370834b07421e443ae871d0da21cf43d4823308d61e2c31383cb079a17b220ec09f23920eb462587171732440c62782d906de1924323863f1a3a06945f2818520e624f20fec5d503f90e060768126857f2ef42ea85af17bd09960168406848700b400b8455080907fe320914682fb01c45e140f3843a41b2054c06100c6315a04fc0f3236e027c64b89a111a2325424283c902fa07fc8db8c53191e31e40d888d1192a019464282bb1912035405486990f221aac39486950f421b141cf82d500e22eb403586050bf209941008243047608f419d857b03aa052c20b841d09de326a132cc8918fa094c64f424391a2325403282d500e22eb40358201047605540a4831122e105f604f80f3236e17544d0409f82fa35340be8511013d05f604f824304ca056c0a186050bf20cec0be82be84cb027c121826512f1090e121834904ca03cc8db80710c9218fc3228641177e1b4c21185b115420b7c4ce8bc3054a08041c045b180e241f2211c0f30c920ee48db8071177e192431f86450c820e041008bb5054a09f44d1899c870301c44688bcf05aa01ac31f864104760c945d489a30845099604f86050bf2175412186d30286056c19d8d61070209946ab438181e6027c2ea91b70da619241c086450b620aac02380e5010a079404e45b181ca0b1c2d882f48703056c1c045b1876e0394163806b0c0a17e40a1833b03ba464c1208027223a35fa252c1c1018d12760178406870301ac30285f9231a050c19d424381e6027c03891b7177a056c68b409f81e646dc6298243013e35a48a28d35196e03540d68071178e46dc24e82d511a219746b38065079202a434c87910e5212542e8857b1ae2105c21890c91ac9027e3248243077a03cc8db809f1a7e32fc691839f0b8d027e07982430c920ef41c0865b0d2e021425283490b62038c8db86490be2180432290790ae2027c100822a8d5b04cc0804697a36e1ab232dd1b70e290e0607982430c920ef41c084a48b6318fc3208049008e44bc60f893308ca24da1c0c2d5092a038c32483bd236e01ac3568085018e071c09a8380894b46dc038863f0c822ef45df8855176109a62be84e316e216945bb424381e646dc629806b00e218fc0dc84a5178e35a468c8cb701c2121c28785d518ce09a42d788d50486359c66b873b0e721e443d187290d2e02a40668c030e12011c03c814b085a35b426f8b9c894b12942ea865a894b) (ReplayFast.packedGroup 6 0x3a0e7418f48a13b0c5c31d867d8cfa1e7a84dc025002a0482842c713069d420e17d9086a103009400a861b024141f645484f711c941e60f283baa0eb20e427b8842a0df0214292905b83ce0692829c62505fa0dc485b4ef18216203247cc4f7096223e276bcc8909893a0e76b81891d053a760c181851cc13a6e0c38e9c9b3b0b34104823c9b330b1c6b94d938c2e1c5a6c2c5c3218d35f613187a522aa0d326b9c201047935b6877836b21d535a607283b705e9359e2c1841a9acb03c467e4d6184ae3f426abc6270cc1354e0728d4d8386031a6a4c49b0851350e16282729a770b14147820304e134d638e871f0dee1e5c82d4d318aa215a2696cd17212d349e1f683e71111348e3088d1f950612e25e3cbc708291a4e13f80950d26468268ec1b501e205e268cc2c905e925a602189689a2f021c16780c69a270b4c11d4d118a42069a686c4c309f91a8e21e84c30d4601ca683c0ed01e2394a351c6a30221340e2de914899fb018486b4cf5836a05e48e5812899e701640184cf18aba33b6319860c99cf12342be841699bf0314059823d003201e266dc5b506de096c1ab4cd7a1561c7a669c38305fe0d5a665c4af09d2131a663c5250a95331629186569977148c26a46bd8d7a131a65bc4b509a932be361818c9957185447ccc89098d223e44788f8994b1d8c3bd4ca19912133264dc5bb0cad325e1b58c958b7a195a601c07d0102300a204c6170e290ffe1ff801b0811324e0298c8f87a21002646c2f90dfe0c22644c74b0e5132160e4854a9903147c25a84d68ac71d143b385630bce1312629c4b509b50d461b98350911f223c470c7970c221c222dbc7a50ea616da447c88f11c2187c629863a98fb13dc31d48bf87ee1372447c4a30c3e223c45f863a98f31c543b285b887a7181c2b9857100b20f4c20048bf89e622fa63ac7530dc931ce2768c61098d31b60f683ba98d7148428b4c678d821ca2631c2f7061531863a5879d0c75317630f863a98b31e5431d4c578ab615640184c5389e222fa627c4b50a29312e17490e2988f0d8c32b4c3da3320e8a0f5c1eb03b6031a61ac4e7185f046c26b4c2b82160632611c4ed17fd307e3b2871498370dbc1d143538f4a0bec8aa8352982b2a0c31b4c1185f60d4a605c08301022fe2601c21b05152ffe541863a97f701fc03e81cb03152fe62a885b897eb12c42894bf18106122439b4bed810a03640634be9802e08925f2c05321d52f7e02a822a97b701842728785212204ba345c03b00c203345eb8381222e1a2a5ebc18901292f4e30c822a979f14940d44bcb807210cc20b8bc7828e01ca53fc09514fe07425e1c1bb0626049a3d6c2b903f61eb25dfc05322912ef6293865697730f6c1ec860c976b06648754bb187aa100214ec29d22912eb616480e507620bd25d4c069038a031a5d1c3ad05e92e7e1d98656973b013c8a44acb872e0e641b28aca97370b2c17a44a580d212925ccc5d70cad2e1617a8b01818a12aa579c0e50956175c83f4ad7802643aa566c04f21d52a7e06d8051153d2b2e17f909695930dac2de82aa95870e1c0634a9f8532452254ac3c508292a1e02c8400879b071403483cc94ff1a343634a638e8211ea199c333065a183252dc6a50d1d1eae34286a522521eac0394a5385f60d32525c7150e8211fa524c05717fd272e249909293870c2437b871d074126be09489a3a11e19b2150c4930955066e0cd8656853f0a8414f8656934303740ce90ea933b0f3c84949798252445c350496d89ca04ba4b5c73721fd25a62618110927f4274112493d8042089249bc3470721248e02890ea8ce319c437a490b892602a246ac04721d50a9e390864285470a9c32982a290ab0da40d1409b80a2036414f81970135201684485688f6b01443d8c0dd21d51ebe1e784048f5b025434982668f57044427581288f53190c39083a28f4f065c0cc865687ab0f541e9860c8f47437437447a180a20a848a44799830243aa19fc0e709550cde19b85ff067d1b5636a841682e306fc0b84791837243f23c7c05721051e36273890a8f1702048d347898106270a0b7c1c302dd1e1e03291628f0b121c611478380fa46aa3bec64121351dde82b9052870306bc1c0477580da20123b9c07113451dc602a822480e7017c03945678c26159a2b4c6130ad105e603f817884cf0204133417b80fe05ea0bfc07f02fd10660328418882f019420b409580fa025220ac0650829106e032841a8467018c119412f80c204ba094c061025104ae030812a825b0184096412780c2049a186c61706190c2e30b830a861f185c18744c98c2a1322266c6150999132e30a84ca898f185426343098c2e0c2231cc6110c7118f6308863c898b1854262456b8c2615aa2b1c6130ac5159630985648ed71e643c647698f321dc2382c7990e091d8e3cc87688e2f1ea438b473f8f521cfa373c7a90dcd1a963c886a48e6f1e848e946638f42198a391c7a10e6d1c8639187208e271c8c38946ff8e461bfa376c7230dd91b0e39186c28ec31d8c3b047598ec61d623a5c7630e951d0e3b187428e6b1d8c39a46c18ec61b023b2c7870ef91d7e3c387728e831e1c3a047338f0e1cca3aec7870ed519c63da86708ea71ed43bb47198e321e123a8c7190ebd1cf638c87528aab1d742aa473b8eba1dd239cc7830ea11b2e3c186ca8ccf))))) (q (q (q (ReplayFast.packedGroup 6 0x118c422c85b1506202e25c84f110a5118e3e686250c22118c4278c2310a5118e13d8085002a009c30d8f150a46215c4058657074e0ecc112880d0432118c6fc80931ce20c4c74f480b84f602240428015004e16ec430885d0452086c04984651d4d1ef677181851cad023e54490e1214a023c013827b002a08943de80b7004e08ec13d80871f16202c7cd824d1f45202e0438f55016e009c11d83ad1ad243c23dec0b7004e08ec13d80870432202c42287bd1c0609547df47bd816e021404382470f7a37346d483ad1ad2385c6f28313030a1f2a422c15b02aa3a443e4480b810e3d641248f6088c7021c7aa9081075e3e7a048c61106fa4192047c08f21c22a2485280b7004e08ec13d826301220eb46b48611108a1f8c231880b0206024c5f3ccaf0c85202e0428ecd1dd502460478655016e02d4048839b07791c4613184638c22211484e86250a3e147483e8bfe812309ec0428015004e0ebc04883490e2208946fc409184f600540138fa6811f4384544827b1be60054013808f076e056c048880b1cfe3d5c5e98462901702dc013823b010e3d647ae824b1bb1024685281f101211ef612382451c291c46140827d1d75118e1da8657002a009c2dd822881230ebc1db80b7004e08ec752846321b20242231c6111016086422fc6f90d890246042808701263aa473983131d69023e8708a89214a09ec6f98015004e1c4411290f51da6320c86c80b7004e08ec044808500f6021c5f385bb21363b9c7cd90811f423a847c58f731e460acc3e587bd08be118c0478091035e03c41179104a1eb3b4c64190d9016e009c11d8087075a2f9c2dd8ee721e33e7c84087caa137426c10d88eea1b3098c84d8219105d426e422909d0c4a3c5483e863b105e3cae3ca86f70d89320e7698c8304c63caa7d3ce7f044a3d5a795c27b010a00540138be70b761f8c11490ff11dd320e769827b010a021c6418e7d21b23d541418b991eb93b4e042808707663cac76990f51cff0214140827d1cfd3b4e1d383b31d4a05cc84d8ed31d213cae1d383b31d4a09ec00a8027044a3d5c0b9908121363b4e1a48eea9d4b09ec00a8027044a02dc11d8085010e1f2c3e482191eae3e7c1a48df99d4a09fc7d34711a1c22a2485280b7004e08ec13d80ab002a1c441d383b3044a3b4c3e587c91bf2128c03c4ed38e220ecc8708a89214a3cac769909b84f60054013822507660e9c05b823b2136055478a883f1bf22082795c27b002a009c11291189dcf086410d88288e23438454490a504f637cc00a802717ce1c44773850d1e563a4413185bb0452442c4774f2b816e009c11d87cb0fc60bf41318f2b06de0d3438687630b761f7c2d2821b218f15442b24f2b8112021c7954ee7a1c22a248528df317ce1c4404485191dcd3b4e74882631da53b9e3ed88d704c63a42769c0b7016a0e6c8638eea9d23021c7698e91030a061c7734e919da602140438e5b03063a42840c085010e3a840c28f7297cf022400a8087004e195c2fa908117a6145488a8be7104243c446b5115802a009c5e980870f921f8c878c21904c633325f3c08502e62f9c60c818918ed37ce05b80b501120e6c04f4711a1363c540aa802704f61dc405b823b010a1c443e5883f02e6024c8788e788e23426c78a8155004e09ec3b88711222a37ca88cc085010e05cc0498f571cfe09f473e51158e22009c13d877121363c541d680872216098c10d8f9ea21702143f1909d21ff024c10d8e788e23009c13d877102aa426c78a81030112021c38883ad0b76233c79588ee8e230ef41b780850e22098c3f1909d01263d5c878ce7b048e368a388c2fd069a1c4436085bb0fbe233c0438173031a43c47ab4df3810e086c7ab909d04c63e6c6f9824b1f15427684e87e2a1c714940f681a4a14b0da404281e520de067c0d281030236148447c91810dfe184432148f98c22209440b88f910413e4623285b29bf3021c10c8f571f3e0d247c88df904963e9a7cfcf9f1e460c4c7c54ff18962131a7dec4c7096220fa78ac0891d2b147c6274a89a1c221944248a891e2a1fa40b988db1d2a147428f88eb115e20cc17e810b06161bf43a58ccb11913a5643290e115123c543f4817311b6212417e80b7016a02240428515119212d4457909b1066042c18586fd0e96332c47581f107360df474a4f15909202dc0138f150476438c7de90a510113ef629088db01120214043802704f61dc40cf83af11fe3cae13184651e563fc278acf151012438c29088db0112021c41988ff0432098c2328fa09e573cac1898fbca1fb11942dc50fb898e43de185874d8dfe1d3287ace7d21e30a0c7ae4f57810a021c73c8f5504fe3d5a871c369010a3d4e0f281a49e2b0da4042808705460aac1db865103492a2678a8f53151220ca78acf53109202dc01390e304763c54876c2191065438e13d90d9802a009c1124f53909220241be90e29e2b3d4c1898f149d9b43641898ecd1e26062473750e386ce0214043883322e6084c10e82ab0b7e23ca870c0b5004a04e286dc1731ec543660428f431da2062473d50d797a60aaa7a2c5bd05513b4e04280871cfa3d140c48ed2a1a71d942da50c786fa211285cc2ab216f0054013822aa16b307c2da50a58caa19440428087235942760b988d69dd70214741ce951d053a76312909c9d2b3a7477581871d29) (ReplayFast.packedGroup 6 0x3e2e722842f1c7d325605680131ada32548774f7d8046004c30d861908093dee0a8854a84d709ac2e24f75817e01ac0338023218a00f601e865c9a4f0bfc1ac48a39a4e0fa44514de59bca4602714ce2f086238a27b9c023002614142004f678aae15ca712ce251c211cd639a879c97e32fc434045978dee0c3a2c9c5970bf6164a7b1cf6308823d9621b901e9ec7407421c90269e9b3d3421f8433203d3d368098439202d3a66036806b1f96093c80f4ad7815a2b5a743ce871e9a061c74c4e878312060c7434f618c32326a7afc023002616ec2014f5d817e008c2384d65836a35926ebc7951b731bdc1844db7843a1b126d2cda31b72367c0c28db69b47368c6d281871bad368e0c481831b45296e52d81109eb3086404e4ed586ca3b527abc5bb0ae13d561b382ef07813bae775887c9ea708ac7a2c5bf0cad3ca625784c493870be44e14bcb878a2f2a791c06d00d6019c7058f9304a23f0a78bc8e10611393603680671c9a160c7214f0586de0d02775c7d102162042774c7210f7538961228e249dab14840d14df58cae149c2004de7849a37d26f1cde3049a379a769c24f04ae3dd2766c36107793afe29086569b7b3c146de824f1ded3aee17f83409d6b092c1238fa49d6701b40358ea98aae1652752c06d00ce38ac1258ffa9d3f02fc05684aa9cff193c86b4e7d85fe39d61b183588d770f1421784148d73126c21246939efa092c7bd417985a64352005c0b301621742002c20d0475000e1a4827f000a05e4001800b0d25001635d86b922121a443c58005012939ce287817e8d270ac4349412f836a03c40974e7187be183238cc2b904651b8e06b80788b97099c37187190b9539be22e85189c631c543b285b28eaf1d943ab4e178ea61bd2669c36119a5380e034806703e205926e6c64106c2195a647c5e30bca43ea5fac5e50c712e7625a85169513070c68b49a38ca619440d288f9973a068a479c5570ae121863a1876c90b715cc2b88059191d212604988458e2a1d04240484387e60fec0184265802e099241fc21b05be0a3241ec505190120d680c8e31086640823fcc61708bd1fbe7038fc908663f2a3dfc2311fa10276384808fa1560c22046c08d10ca184441a8845011a20d405b80270476023c3f790e1016a021443087cd012639d4756831307363afa046c08d011e02240438809013a3c5446d883d11fd0dee30a837a813b0234404809d11fe098c457861505fa023c3fc87bf107e0b64835483f8bb2194c2dd83b911e60dbc1f68551069a15a43b1870c8f7f098c04780b7016a17543df828b01261fa41b4839b07711fe604690ed10111fb61418eb28f7f18548344461811209862908518831714d429788cc820b0f24882409d9092023604790e101121fb404687f9013a1f2c421885b020a20fc084c51d0a31041641c87bf0c22021403d808702e6190c3d286c30eaa2fd404984611cfa39bc0c6818b04c2042408289a30701216e78a883f02e602140498e80813b438404787ed011a1fe4312809d1e2a216c47c88cd1e2a208430886430e2e1bfc3ca91810c76040c27381f102cd23e630880b7004e05cc17e8f170c861c4c1a7831304763d6a42dcf150fb6023c0448087107a1f8a388c1f1078102763f68611013a0dee17e837a813b1fb4046808f0ff202743888089010a024c740851921391c4617e86110fc60dee1be8d7c813b023c3f6808d0ff2022404387110a3a216c131809d06f61f6a04ec2fd0c22098c6be864306de1bb404e485b8fda023404787f90e22147484e8dcc8e23023c3ee8093010a021c75987111d011fe6430884310b61fe22f6c5ed0e96131242dc8610112021c78a88cd11ca20f6131837b88ca3fb2046c085011a0dec41e837986d20de241ec08d06f63c543ed852b0fb10dee1bd853f0ff20dec312861110b61f523fcc2fd0c2202141b481e5034a067c2908103210e23e21bdc53f0c2202143e5836906f641d441c87290e9607940d2819f0a42040c7de437b86d202141bcc5271ea502363fc808d10723c5441f852b10790236870808f011a1fb204ec09d01260b64144408d8c4a1844044808500f6021c38b87950c7613c446182fd04c635f47af8f291d663fb41bd8379011a121c6b247f98c2213dc68f84f70c221c5c3ca863b0c4620f23fbc63b1b261e523f6c08f0fda1fdc3fa87f90f8e18940428025002a2a243fd87eb0242042c0f88dd99dd23b540c28e5e9b9b02240428029002a3a047b384791eca128c2004a898c22216e27b8bfe8ff318941b488610ff613dc31d87950f3a1d143b08dcd0a8707242a147f78fda023c87080b7010a009c78a87f90476216c3fb87ed21c202dc05a81731e2e3d6c189839b1ec5216e78a87f905fa184429387c702e63c5c7ad8643062642123fbc7c706d2320a047ca89011e216c40587ed1bb21f1c17e86250c221fdc3fa8f150ff237e60b986430e26333a3fbc7c71bf213b43fb4df98fd6042c6f9c30b1bcb1bfc3cf863a9bb31fb4312836910c232bc3fd87f509ee18ec3ca874503ca373604281a5033e14840818ff10ff136a6042808705520a8c2df90b691c31d7437d485b811e1fbc405c367010a021c1778f4488c70be4185408f951237cc87080b7004e023c41a823b08c6218442d88e1101532be04285271907046c0d3486186d2021487144638c22)) (q (ReplayFast.packedGroup 6 0x3b421680bf015a01ac03384ab0a0a1f4c7048e1f056613946f48da3835e035467e4c95844a15da3e9c10300ce368c0cf83e70fa5228e23481710f320a6c21680bf015a12ac64a85450a0a228c32b806b00ce3c347048e1f049a38fa451c0670c32228c5e44dad8c36142a64ac0bd017645d404f47c1817e019c01180830f82431432e47c19b5a10b405f80ad00ce12ac2828c950f820f9c5e44dad80fa019c6d684311b691f9605680131ad9103635491bb081a04a214dc79902e211a4399829b1179175e1d68398853710b405f80ad1c06019c74585d702be38a47ba8b991eea019c7458b9f1bd6019c13d836b05360d141888da30d161f942d48db49d172f642188bc89c53019c6f484311bdd1e660b88e9f0f321ccc21c843302e211a40af8f849c07151425547998e6610e421988bd02e210b405f80ad095603440768023002614fc2828799080206bc0768daf22521b240e881891d891e6629f81af01a202b40098daf22521b243cc81d09b671d142624751897e18320b8c8bd020601a4033817102c90dde0c481831d1505c645e81031ec6380c0e4853f0e6636cc21b843901da06f424584e51b5e38a43e1886d0d621d4431e853d0f3e1c841d183a506ea0ddc06981709c5313944624db3917a36cc399843509c6040c03580691c5207247b185471c0621b446284f91132135c2fe860b1c720e8c1b783411d330dd441d4e398e3e1e5c8c44e29820638a26d9c8bd020601a403381650e6622f421680bf015a12ac0568067002613940f387d71bbe061c8758db29b8719dc32b497982fa195a234c979085a02fc056846900ce22f40818dc180d205a26d7c1bd0f43139409447338f421ccc2168dc28f4322f403487a100ce040c0b447a18e661e8445e806d1b5e370471c90010882400a71ccdc10f4201b40358e39088239061258fdc9c7301b4035824b1fb537ee77d846e9b83057c3994daf9bf636bc6e04dfb885a370c216806d1ebe3efa6e0c06d00ce196c081842d017e02b4011801302be3efc2558af30802100c2a384d70c0e15cc14b893c9b5f10b40368f7d1b062b5e21f8d748e671e84399806b00da3de41278f8692f322f408187ab80d2019c0b14733836610b405f80ad09561e8445e8ad70d921ccc4bc80d1006a01b4033865b00d601a46d78f271a0203b43d58c951fb536be03680670cb6040c03482471b5e059464ac545192936be036801300422f4c6704733917a040c03480671b822f3c6d7816509ce14143e987d70fca188c2d486370f361ccc1f384429b831e8445e80d1006a1b1c346806d00ce196c329864f0caa37045eb827b1d3237ac49e8f9b1e46091c7d4493d802624f26f5c0bd015a2e7c17a4dc180da01ac757824f1d8d2b5e29f87a1117a03440368ad703a136be03688bd15af3a1c4bcc18115ad1e8603680670cb622f40348bcd1c5637440768dc10f42390c4bc8deb035e04a489486c91ec615146fd80cd1b5d37ee2a2853f00ce01b40348dd1035e2f3432d81d1031236be64a8dae9bb702040fd866692f301b403387a102be390a3d0c06700da10b401180130f42130426184011c711e86033806d1bb6019c03689791b5e02b400990eb00ce01b40348dd101da06d409486a9137a25e46d784e70206060408880411bf6059405687a100ce01b45e6865b0f4d25e6033806d00d237440768ddb036a25e47204efb99021002720c03b030e0442352c6a50d6d37067b1806700da2f3432d88bd020610b405f8023002637042a285050802325471c8daf08e211e47204dc19b8238a6033806902c93706033806d00d237442a484e11c8536fe2ea8592917b3bf477d806d00ce22f47148e2a917b3bf445e806d00ce36fc0ac8dc09c2b0acc70a4f0d8b76228e21688a29b7f3bec77e8dbf11793c2605f806900ce008c31f842b218a13943b988b09c2b0ae470a4dcf80d2019c6e784311ba936fe7848067086236fa784c06702b237126dfc1591b7d3c1e00f80130a0a048277ecf07087e3c247868efd00da3c3a786cefb00da3d32783cf091df622f4036901302b23c1a785c5bb11e53c2621c84331df622f40368f4d02b23c2a781c06900ce06cc0de8dc69e031c841d04efd82b222f277dc8bd1d3f10b47b98f629c1f1bfc1874dc38a923a7a45ec8bd085a008c00f80131ec6149429184011c1e04846e14ea58c4618ea707c01f0026048403680671c1e370421e8f069c1f10dc2178dbe9b8701b40338dc31e1a10cc78448bd9df622f47078ea51ec610dc77e8f7b04963c0a77ec06b1ef63bf277dcea51ec601b40358f011ef63bea780c8bd1d4a3d8c0368fed1ef63c027f6c24b1c1d3e9e31c90bd06153a9670788bd00d63a947d1cfcf04963ff2752c06d00d610dc7528fca9c1f01b40338fed1c1e3d8e2168e9e9c1f3dec7074e4d886a10ec71c4e0f80da019c72648bd80da019c45e8e0f1c9b37046e184351b89383e45e8e0f087210dc7884e0f80da3c342208f0e917b01b445e8fa71ec522f6036806900ce3fc40a8854b0baa3e8c035806d0b2601a40338ffb1ba6383c72684e511793fee03384df086a22d42a08dee9fe301b40338fed9c5638b421a8e2e9f7f3efc81c844120753efe21e843f208d3ef62198439086e40fa7d3c42d02a2152c74f4fa39bd6390c2a08dd109c222d27cfc8e10ad53e6e16c824b1e45) (q (ReplayFast.packedGroup 6 0x28f2878ce7f146a14bc5124a83a17a18545b68a82a1db0f5c24b8470a1b3182c73a50d789e22d325b6c4f709da2db473f8b68a1ab435479ccf391721435630b8e7f1e7b3cf45c650bd947e3a9c52150af8a423d32852c2f9096641c284ec4ed12bd426e30c8c46a10b0d140b150838aa2420684485649baf0be46eb4e318aa238c25b2cb7f09e22d9283ec173129541d62cb863a988f1904623506581860e6281fc52f16c132966528d30a07718443098a3e912b05c444a486782e2219a81cc1cb187b0dd461e501982e22242714c6231c51405e0718078a02746d431d500189e22d027fec4ed16d13fee2748b749fe318ac1ba86609fdb075c0634dfda15e294a3abc6172105177e3a5876c8a2737f42ee85df0b721d5c2894dfd8f4a31e43aa8dfc9fbb0f7c1e885709fb7084410185729f7f13b45b6467185f219c42314fbda16219827d5c4ed12c93ea61b786609f4313b45144c7d8c2e39fc38b8c7912ee1e542f08c7c9f3714d45b64f958396063a763cec7098d322664484ca9f0f14b42978b3c9f0b13c427d8b0e8b2f165c3ca4f7d8a6a2daa7bdc05904553de62318cd707493dd62968b8881e716940794c73895e31ca7b9c01b0455304660890af0d893d8e1b98ad49ebf1d2c3ce863c9ea302f40184c73821631ca7a6c5170bea18fc6234c738c4631ca79ec52f16e93ce62978b789e5b187c3148a2a987b30f425c4f27844615da791c6110c2a287a790c7170f2a462278fc37322e520460b888109e1f13d427b8b369e1b1e5431b4f098a5e28a2781c16708ae058a77ec10b1da51f460b887d09da71334763c74d061d3b160b8887c9d5f286c50e8ea78c2639fa750c2d10bb13a7e10482cd04f13a6e22685929d1713d427b84e9164939fe2a88c7897cf18540858be69cef187c5ff4a83950618f2739c62317fd38fe27b84e9145538ee1a28d589c5313c45ff4003856a000a53fc0cd14fd19d624586749c47192c73f46939da61a4a3dfc59f0f7d387e06881d097b706f45ed4ddd81ca377270ccfbd1f7d38360dc8e72973b148c5ce4d0381ba340a6b3c48d1acd354e1648d5299eb03c467a4bd780762f5a3c5c2bb0f151e26244878882df039c0b74787857a1e1a3c2c0650f091e0e01987829bd7147c5ce4179838a05e26b6c0dd1ad90a7606e829c976b03645da438180c20e025e3c06700da3c2432d46e3808e1b8a4d0c04f13411aae16686aa8ffb16f43ac87fd01664524476801b08e91ff62de875911da453a3accbc71bda4522375cdeb0dd601f404185bd0b761d643fe82271d4d1ff62dd85bd0ff938268a78471096a0f4426d4e03a29e11c41ee85168dd71bac6f5807d01021d642de85bb044e1ff47504ded8032006c40dc273018a11c2375c7590b7a1ad43758ded018a0b4423883d7103537b635a8273005e11c424c84971037020c0408593111e206c2a985b89bd71d646f580dd1bd937f62f385129bdb16f42dd914900a2020c0408ded0ffa3e826f6d14900a2011c00c86b504e60b143fe80831f5637f41258f949bd703742de9149003637a6248847091db194c32888038a2e182c84b47fd843a08643fe46eb810601f404088030b7623b410f828b0dd61d0c23e4c1f80fe02046084bc7816202cc139802f08e120b625a88278236136a401c5bd1005208e10f828a903f080411d481b8c2e307a40ac7150e8211f2409c2ff06711d66328808300fa16ec416882718161dfc3a1875908fe0fa44098bc71046205440f852b10352056328882d0b76209c605877f0e86020c03e847f07da20541f1877b0f2e12d426a84e710623a9440d4bc780fe020c1f183ed102a140c26a84ad096a144c40f46d7858e0902004c7670dad001e015801704550006003800100122f1a6eec3b703e5376e100823e9ba7182c19e4419878a1062050c0dd01411c660fd87189b9f01540904dc987da34c21bbc3771d363d426e3c52309ad36c631985570b1d368684b828f0ef923565068b130216252a06bc0d711a9347648683ed120908a61018228992f18341ea893d8abe00c245ec361212d1ad610486b49147228c480821d1219228e10c821b12351f962de82f48fa7149464b43358b26163c19a81388f830b1c11e467580fe019426f81b90cea1aea3ccc01b21251cce234889f09e22262234c4f709da22d20b8c46902e21ccc0348799086e10e479e479980d2019c6e984351ba911a67b1817108d21ccc45e842d0f3210cc21c87d30ca61f023e9c7d30a8a01a4033842b0cae3d7c79c47d380d23df463247c1887215243e081b300d23c7a3e0c4390a9201a478f8433085a1f040568069002635b47b98e768f83034432780350a8a14fc0348067085601ac0c48a7f04f637ac49e87c10496094479047c1886610b40348f731e591e66034806702e210ac3998ba70f3210343f28da100d2019c0b885491e06371c29f88bd007603340c48dd50f8209ec53f47c180ce05c4034806b1b9624f41248dc88f3310b47af8dce853712c4262417182e23a7c7ae829a881b151432b429b8e6605c43cc87c1053611a40af88bd01da02f4035806700ba00843e98ded1c1a38ec71181af078a010c06a82b3081a444c34686671bb607dc70c8dfd114609c46ee834703063472451c27b052a2f5c6d847d388d21ccc0b88799053622f40568013090a228c6b687c102be) (ReplayFast.packedGroup 6 0x261a88cc5350a5a2dba87bc527104d439684b8359059e09ca718c61117fd37b61ad825b18f130563088c1494371c248558763061a286c2b44c978aa203ca4dbc6110e1242ac30f8463136e2ffa62cc51f096a135464083d100ae100a470c8e11a612d1630884e71ced286e1f1810309b5271628384d6938718cc64b49b78206139c26b498d89e22d124c3c617191925d616f907292b3170c89990e51aad204e1a1881292af086418446798cf218e248fc2ff06bd24561ba89c2921f12cc5a3490d895e2d9a483c52d130d24161f68ed69203167c8c448ed89623b5a451c2f922b231622b1c3ed0ac5206e29a8b689007086c8364289851211ca3fec5ef0be6163a144c289103616f422e88ed0ffa200c4ac88a31371200e3fe881b0b7a23b414488030b76255430b845d1c6224042e18956920316ec4aa85bd120a087c30b845d0e1238c485585c11646286c493480390061ff430b881b0512117489685bd1375228e30b912c90071ff4144881b0b7a16ec40186170e2e20563ca911e9007117448089b68ffb206c2de88ed051216ec22e88151229179e12d8bf88513206c2dd85bd08ba23b414487fd12ea247c2f3890e8ffb16ec2de87fd131a228c08589c48ffb1854897428988ba243473f82888eb343dc2664289903616ec2de88ed051224344bb845d120d0a263ac890d103616f447687fd0ca61944049810b0c2a2dcc38a81ff1006096c35a8ded05120a2c09082451cb142b608591191a612436486845d21593d36085896587da246e30a8f4c921b206c2de88ed0eb216ec48689d90216259430f91388eb3450c40d85bd11da117473f85bb0eb2246a8a1c81b0b7a16ec22e90ad131523b6328846d11d9286e31990ed1435306e0e48c1aa28340045a648e191c20c3a87dc6090ef93ff6319833c9ff71c848c84fab8bd60f8c7fd830c9deb13b427c8b1c9daf185476b4dd7843e34766eb84b8992b1ad440949d7861e0c2c2f585e50996158431c4965821644147fe8fa09147024c4eb481ba1f639c44b2881b114624544828d1d192a255268ec9590c2e1c243b18551043e15942d2895a9147259464a881b12ca117445188150c2e117489689ba94373bd42c748159306286c04986131029228e45189018c2244b2451c6110e2e1e5488f89b6903743ec738896510362404451890f0bce32544ba45e7843e0fb44be86150e521c243a587630ad2179c7d584c49147259464a896521f639c440d845d1146450468e46f385f21bca8a0c45d1cfe25da68ec61508ba347451d513f9e2e3722451ce71120e228a5b6c21f16470be418449079cfe2db459148a39ce2243430f88a30f2a18ec276890691471d9c45149019202325448f845d123639fe1f686150e521c2473f87430ec611fc1408dc89ce314841b28802949712bc26349d78c2a0fb452543dd87ba39c24e2c61513ae0fb4394874b099612bc4e24e0f9c1e190a631c7150eca44ca40dc81b21f6042c30a86430dfe44fc32a8c63212d44fe28b83dd1bd11d6630a87290e8611743ac513b89da13dc5b451398c2a1ca43a586430dfe1fdc18584f90bd6132c25183ed1355206e4b2881b192b37a4017801b192944ce2a985c30b65206e4b2881aa22b024c23f481b88ba206c856c6152229380e07482f49037185422e872913161d0c3acc09308f911b640d8ded0eb21ad40448e0306ca069406280c308da423428b81a7215a083c2fe813b02a2079419e8398991b323432148a391463722898c36105fe0e0c1ac512f93ae44b60498814a24707c42a550fb92ca1244238802f1d4309cc1628ea0a1eb087c51ec09320d20a2a4c6c6151319206e015802d103526364c68a3d07da024c5254c9587be0f4464a50af82163e824b2c363215e25941ad90970c120c1417f912321f643d41cc5123815e030c238801b07a243ac1558571045544860e587a896af2d5c50e4951922a256c30f87f712a213cc27889430946254a88fc5a5231144663b6876f0dfe1d2c644830ca22b0fb451d510b89f2128c503510989da288a882c10b1dc143fe17f835ca1f702c406282e908e20aa400d90eaa1eb0bbc878c2a50f6a0aa286ac245074142f62978966a0eb187c3fb4ffb842615e27a6c7290df20c2c3a58c898bd6132a591c6151ced25964b2826f19122c8c14785731deb0f7c6f44ee189ee3e82647c10b191e41d2644cc89005a37a2739cee11dea06147364c898aae15cc2b8822318fb0f44846847096e712f428b4b6d89da2582591c5d90922199251dc7290e8611ea4b2ca3b04b642bc22e896516463a9c5abcb4516ae2d7427984f1162e128c5a84b578c521fdc5ae4b238c2e2d5c5a086290c8631e437f85e916b21fdc18584f309e223542518b4c92cb28ec30b825b215e11745b98ea712ca2c8c4be8b7902160fb42578c8896472db427684f909462c8a4b2cea70c2e259408583ed1941259630b897d1ce625925b9ca3b215e11745b9851d1e992dce5b9861704b631f45b68c739ff62e325b9cb9516e631cc4ba4c7d84b631f408590d51f43185c7d04c7d98fa25c27d0cc8f17fd3abe1f68f2895073c2451b4a3b88ba096c75790ed217a2a0c28e8c470bde17cc30a8a3b147a28a47d084af07da3b5a51dc6151cfe16dc2e085c30b1e28ea678c64105fe33c2541c45d04b63abc85e8a8321ea185487850f58b4a)))) (q (q (ReplayFast.packedGroup 6 0x278e292865693c307144e9c50b02c90e161c28ac2939b004c011806700da101c22d49c989e628a24dccadd09e62bb24d3cf9f0611096604e825903ce331c04e4997816202bc1cc498793b6087c520490f8bfa30ba12cc09d0a0a0962413c4a1095234b2353c4990d4d096659e82588de70dd41d045e7896212bc57b42598bce0962108c1030421179e17f8613130e243c8e788270aa2265c25885e70de6266a4cbd1c1139d243e4dd8a1f223e29f2413c9dd17122a641f688268bcf087c1f685e6904f2db440dc74d0535179e8e6829a84b30d9448782591036200c2f38826921f2d1c12c853516952416314862b1509228e7748660904f24145ae481b9d162d9a401c4b1121d027604e82e11006209c6f5881b16f5209e413809d05c2200c5c6913b1699209e04e82e110062e3451a914b16d1200e4018deb23a6027417086d30a5a2d82401d1d3013a0b848d9913b20011b4e3088e2888db13c45124211811606a204ec09d08da084451b89d305fe447c547421188da182c1088527186a209c40182110a4e154404e846d05fe0bdc305861316fe1b4c4cb89c9114612cc4df4827934e200e04e8a3913aa209c108ce6f0422027423682ff131227943128802934f027423682ff23a10276236860b013a149c61a8b64813b027423682ff0422269c27b8a1d14f6447c4dc49a7967a0842483d0a907811b4e2a889cc813b027429389a70aa211b417f82f70c16241c4e68c9709e213ec36949cd8c26286a483cb7f120e02745bf89a708da0bfc4f18bf913c102764e689a708da0bfc17b809d1366325a04ec613013927364d38613139a39da5bfc98708d9209e236860b104d269e4d3855108da0bfc3098b7f1336271c3188987214a273a5bfc9a708da182c108882785ee087c29383090df61d7469883e3104d269e236860b22ee31ac519446d88da269c7848deb16fd347e8a38564934f450c2a88d1f134d24f62ae893ca28711b47848deb22322e02784c9a708da3c244e9821f0422187c2d2906c9e13269c737c2110aa2347e30f80f2934f11b451b846d1312269c30f8802934f28e4236c52d08d91b4e1b289a70da6458264bd14b22ae2652401c55110052fe6309914307c61ca43a1919296cb2cf48e949e196ca14ac4f04b658c26347a59ec6131ced27362788e3f142911b68e98bf90c3e11b46f58b3d192e273259ecbf9043e11b46f591d30c261c243b1907509e22d948b1918f1a6111b68e9861f17f211b43fb84f109ee2cf24d9c4f109ee26ca236c52108d92fe68e9861317f245ec73b4bf986ca425c12d85210c261c543b28f091cde2fe278bcf171a61278e8bd89e2a3a714b41088deb238b14bc5b3518f87c64582401c5a51005084610882e11e793dd635a881284233dd44ea8a39043e2e4484482109eeb47147ba852d139d3dd68e28f75042247142969089043e28ca4c3c60b18d509661b282588dcf1b9c38e4211943e0d944dd821f16ba184c38b87a5130e1edc3a98a7d05fe425c8728cdb04b61ad41088b5b238e18cc8c749e38c26278c10f85e49147189445151d18c26347c4f251cf931e28cc8e48a429b931d3426545df8bbe37228e6c5df1a61472e30b913985f23d62516ca2d0a6a288a353c0890d4d1dae17c86310ed5098689c8260a393119473f50b1a1622c8a8afc52d22bd471e2a885b4a38b0d94635860b04b3096484b446d8512146212cc52108da1462047c5eb011d00260048258a1a71c542a890d287bb12641ee8476813b087c04e47498a4e313a2f3c46507da0a6c3a487650bce425a745c3ed1d15470610f9088a37f2ee405450838c26420a844c61521123722002c2d5000946ee2b880590449418e831863aa373030c25551b38c2239da7fdcffb0c8546364de872685c30d9417050fb908615c2865c5730ae224fe02c90cb08010b868c685bb21f615cc02c893e85b70b8416d869aa36308042ca51ad87ce42828d5c3e31ead46a616a823aa34f0be48434d438406350a8cfc6231845465e2dd8f6693c7347c4f1447b8962119427a83e7098a11ec3a08748a32b16ec2bc519388ca11ea833c4b120cd33b600c802f08012ffe30c855719d9179632186ff061217945ff51918b3e46425facbf5061146462d48b14a31b18242ad90e49f0b3e14578504985be0e827c2c4fb15b93bd65988b9116de2e3c20885c320913a2e2578ed6803b00748b944ef9dea3a2c7c284eea2ff45bc1ab4ef5a31a3bd48bf518d967e2d4c2798b10a317424c2c9517f966213ac5b744ef968e13bc58c517d8352022c42246d38a4e046c3698bbf034d45ee51984f11441450e29384e7228545de2958a2aa2eb14bc2968a20a2e70d641ad808722dd45c6043835aa2df0c141838030a2db02140d350878c2e421a8b2c3d108e1458e83a84fb1635336e2a985c319b6355a64dc3650c32190464d51618a4e046c28384dca2bf14bc57b48138706204a87dc57121f615e28aec5950b22126c849515b84322c8a8abc6250fed319e0e58c67031d15d62ab8574992b334c1c18c94a2a30a0c187514b8c461fda836d18920da1e542f48db8a28f179478b4a31a28e28c27cdd13908e52dfe7cd8b7ea28f14ac514467986de19e28a1c11b09b944e66f58288a25f16f46234c678c2e319a50dc21f143540fe296903ea25b0b1c2ec4a8b95160dd4581511f843e) (ReplayFast.packedGroup 6 0x1c6c38b905f0bb6185c54e866094772b6c567846513e6185c51d513394062aac4d291bd0ff13c863088f20a1ab096c52950b1810e425a3b4d0b10ed11eee3dd87a50e121d4c85591330d8a2b623ddcadb06e61a523b4c99f134a263c4ed89dd06e6189c2a985c30cc21edc3dc87bb0dee1da439086c521aa161a561cad314722b0c5c851bd8432280a8ddc37320913fa62dd85728fdb3fa43f68f9c860f02241834b658c922d9433b504fa1662e165c285bb200914461b9834e84d7171c04f826b0a2140ce827865f206546e60d28151034d46d605580b705e9460e238855910b543e62859026a1c707248da8c5c86f303141bc50b38b7642ca5f4c5270a4a2fa42dd900521673c2c49f8f66970b06745c250a5815e46e2802cf09001617627efc0590ae1391e06090f897d306742928b8581d22e121bcc0b305e9067604b836921c6025c1bc8097033a079427d4b67840609da27dc369034908163048205237506760f2819d012e13ec5b383690b760bbc1548221239d2d9e0ce85bb16ce0464112802f0ab610042b84b67812e067a532c02b17d113ee0ce8369012e02741778f55077a44940cf815502b213bc177836f0a4211cc27d8a6517222e042328668957f14bc5b3846516f119a67ef8e470496401227dc5bb0c3e31743c9905f23061982183c3d1006106760f2819c85c30b8455984f9157d0b8627b84fa833b025c2dd85730af215642008057033d05be076812881b70bbc15640978cd216ec30c816f1b9a066404b8f5505c1025e334836902de18642dd8dcd0332067406d83ad0c82278c04b809c81b716ec1ac83bd0c120bbc06d8bbf0aed06760b786690b7618646e691310332067429383690c82278c37191bd212e0d6c1c389d3060e04e24f0c5d909423e120b7c6690c3216ec1b4816f0a4e195c371817d13c20ebc8594097812e3c224f0c6190b760da429386570c7e11cc04f416f8cd20da42dd816f13c206648ca8053080200bc85282ef054a473e1de91cd859e09e2649c9d5043228e2598d0c1131d27862dd8369073a1b8c0c086190cae18040be85771926027c1d683af0b8e11ac8a681a3084604fc0d6842b01e22cc429f81d30d8e444c3b9817a84d708b4135416f8cd20da437185bb0c32278429289e302de18042b8416f82de42924f0c66906d21b8c2dd861913c2067432b817d16630564277867693c319a41b486e3239e06648e6809705de0ef45808f55068627841cd481b96a628e45988b8115a60f9c40d86c4a39f0da42dd86190cae18fc0be8473013e0ebc0d1519b86d2466a862d0c5013d473602890ee971344645b3852f1701273e51989cf159e2b0c5c44a658a5e44645b3466994ca19a417085bb0ae215e4304829506b9418e08990629f473e8c71651c183ce152a791c6171e45325e30b86431dae1bfc3628c96a2f70ce40a68340a11b0b4c11e4f8585ae1742721c341068935960898100953b28bc51c4a3189ca3592334ca9d00a219a487746cf86e60e8a34ad04919ae1b12334ca651e161b8c2dd861904f60dac5188e430a4a278c300863f0aee11d414a82991f0a197404f85c50b8e1a541c986690562109c2d783110b62196c0fd87870d9e099a721c09714ca16ec8bd8578955342342554aa18862390a54eca6523292436401890d169528c62dd855914ca15c2517ca310a5a170c517447b8f2a1bdc3628a9d15362a8c550847b1551464e2ff8eb322dd463e2cf89aca2f70a647844df58c820d1417f83d506460d5a532c0530dc602142dd86191bea3d9c5328525214a0dac1108299053e05bc2ec8bc7223a0fd42e7803103d6045c0d1416f9926014c04285bb0302186404b829505320a7c20085d90cba027c2e285c7079e020c1e6816f08464534158865b085611ac24287909587098c5614a65a14a37d42dd8f67012e088453285cd095545de58c88ed1655458e3198f9f0c19299625580c50926164c6d8823a81f703ec532514b858e16428a3c37314893ad6569852f158d2dfe5bf8df71d6a3e3a27dc4fb1559450e10c86c4a23f2bd41b98ac0a18327cc1318a42a16326c42d089da9f3f0c047cf4f859f0a195a6facdf5214b014c8775063868a38a6099816496ff38a45bf4df59bea400624891649f3f0c0c0184df59bea0a6404b836b0b7618647cf8f089bab37542728e449e5f3cbc27290029fdb0b5411e4f9f93c617647c2d0c1013d3c2625584950bb13ba630f90629d172b641b98b0a94cb2aac1be8a6496933e1c5a44e77880215642b94df580a637d2737cadb0b862b62714c251048a381a70ec1d7034537d61b585bb0c3215cc30085591be937f67178fff04963f426abc11303ae067a698c527096e00c408b84d69a5b04d40b24c97992e2b02663cd57170e14b45c74c9787ce2ae261ac1d7038d0d4e30b8352948f13dc52344f5986a2bac57a84f5160d30d67c284f909ee2b8a611c4f9155d2fe61b9834c96932cfc29a8b4896ff3f0475a8e1c800301940004a59953a0df452c40fb86ea0dcc52a40f981f203ec30649058c3e24120f1c1e31fd92dee0e1839696db286c7e0824f1c392d960d28153034d2d8672587831d952bde290851495871b141b98dfc951f167c46f4a7b86e621642978850946f3cac8c44a29a1623fc24fec9fd0a5a27ea50ec9fb0a6a27e250dc24d04ae381a4f2c6111845)) (q (ReplayFast.packedGroup 6 0x21624e2cccf0e161c74367487189ce271439948418ef2216443880911082147c2908c83220a14bc44c4c838a5e1f5a420c5fd108130be74c886c951f05c443f49c58a4e30ba473c70b1169238e238851a91bf042c23148dd8a4e046c4e248b585f60d3a458c52f0121227e08581031132141c640488585fa0c52438c0910a5e206242cc0910a5e14b445848419eba14523e2c5071f9d1de629d80908d3b0fdc7ab453b8a5e2312234c4e51f95024604888e686ff16f417785d88123024454788df017e02f40368069116a238c2e885c31e7e1394825409182e2024444285a51906237444f85571eae11a445a83e304e731743ca87451e5102463e280bd00da01ac034806700ba00842c985c111c64624654879506de06fc3bc8c97108202441ba837f10b221c41b08cb70bfe0d5c45a82730a76375413d82ef0d3a3cba65bc06b00da164c2e085951d66182446e835704b6471a64bc06d00d601a4649c633011e18241a04c838b4a23745f4c5bb17af0fdc47948ab8e6622ac27488e6979f16347f6478d83921e325c2c0cd17ad2d962908b72860f16fc1834b018a3e32da574c61720750e5631f8d89072a426404f4ae78c224612337c0610cdd1e4603f8790959706bc0b74ac38e2e1c2438e90ab22a20e92173c2ed05ce031a55fc10b23012aa602b84009543039c8b34a9d8a0a371a531c505224528ee70c8e3d1542392a4fec5fd0bfe040200ec365010e02d405b8acb0039033e2ac83f50ae1000e0678002938739dc2bc497995ce170c574493f816e3d42487d103013d206e30485fb0675162e889868289eb162c306447b86d207b45e7409786e641ca047c6330b29008e0118527011e0dac04b8c82860f156c110857285133f6c13c419d8b9e09e2011c2890aae16ec785808f1ece088c20083cf004600a41e9909f04420dac0ce80970c320c1c531905b09ea0aa434b897908f613bc5b243078512155c2dd8f0b011e3d9c1118401079e008c01483d3213e08841b5819d012e18643238525060e27f4174869708f636fc8d289c31b620cbc2e681e30a1605aa23dc3450c66270c18d8594860f14941b58cf1060e0aa4784826d132e08ec2ca85ff06b10c1e1b591a50b2a17fc6d04289811e0dac04b85bb05120aa41568203060e11ec82d8ac288f70c1c04780970b760dac14482a91b3a18644e7850b09de2aa2183c5250b764014144c08f06d6025c183828908f6416c34b808f06d616ec580447b8b7618646238a9c85130a24290852508f6084c48784ef2232471440d490f8b76023c23d8223060e0a2444a836b0ae218242ac90b1147511ee8ca830785122254047836b0b76186484f890f0446088434b8d99060e00f432b8289011e0dac2dd8619121e366434b88950442427c1118307007a278c0ce8401051e084c174852108f6142c277881b214a17541cb8abf206511ee30c8df50a1613bc23d490f811e0dac04b85bb0c3224fc623890e927f149429086470b76023c04b836b055636741f182890c3215cc30485fb0ab22ec4026850b09de109c8bb85d51dea14bc49f85a116ed2c0630c850b09de370a554c1a7034a46e40a78fa28513023c1b580970512416c5544aefa29e027a554c097011e0dac1448aa9121e08842dd86190a1613bc56182a90d2e370a561cd3b13f92aa6144808f14c716ec84d447ba04e38b41278fce8513023c1b5827b012e16ec0c0852508f60a2428584ef1d82243c11089fd0d2e38b43c185a9204d243e2dd82ab055a298c2b9428988f6149404b890f0512142c2778ec1204611e480a4a3ba2de36824dcc24f1c4d11ee2dd890f1476023c04b836b121e26e454e82210446084c0ce85250a4216ec23d850b09de27f416c82f10d2e438c8318aa893fb0aa427ac27901622c0223dc4f513fa11ec62e4a9d8b760aac156857714c70ba42ad8278947715642b849b9811e06741a2890f0a4a0dac2dd8579200a0bfc6d0495982261ab2487c90f07c6149429080970b76401416c84ef18ba1e543a290e3033e040c2668b48927f3edc72582471fc9243e0ce852509ea31740ce852509ea14841f1890f0bce2d22487c7950e8a1314578852d15dd1eee0f385b6811f1eec785893f07ea16ec7b380590aae023c5f482250402139c487915c927f42cc3dd482d86e63ef436247bb97d2023c27391c117091da613182868813167c59041eb937213b427c8ade811f023c78585bb1ece24fc1fa8059044a0804010802717d21024250918b0b9e07ac2dbc5050a95023e0ce8409011e18642dd89cf23661da441685b68e37098c8a18e170b6916de2db87bb06e61a545198a41148611944ac45b7961a280c5858aab1606098c30b85c308ca16da047c409033a16ec30c89cf23661da4791871b011e0dcc51d8a411b0a290a51dc3730d29023e791808f13e528be17d8510939f19041b289e2905b046c41e469584321a52047cac104321c240478c968e373c8c5018aab237a117a2edc27d07411026827819d0b76176c7858f6707c6084c8008749013a46cc89989cf081214b45614409931e2774204846514c5176e04e904f033a2fa42ed91b30ed244cc4168a3b0f760dcc8dd871d0e361c5c82f8617145e331a3ddcadb13e62b3c30b821908ca1eea2edc09d209e06741f191b30ed244cc2ed90010e9128ee6498ac28bb728ec1b991bb0e3a) (q (ReplayFast.packedGroup 6 0x2e4043891f1f0a17625fac08721fd2f3e2ea8fd29683084c22f49d1894607ca4c4c1871d1d231611286090ae5228e8648cb690e33a1c71e48199cae158473147d784c63e723c2cde71be11dee05b80b90ba11dae0c281d0880700a400a84028ecf021c38fc36306b503d63c280f51c1916ce475852f1191165e2cb91888967185c25984650ed61dec2d9460f86c645ca2f0c5bf07fa3c9a2b3c37311461b3a1dbc2912269075e1008bce825712940b440e58256183c0728d5a82572d042fa87d710e22312072c5e102560edc16c8b410392183c30d898901ca2d1c7de8aed074a1c7438f86f70f2e2fd2072cb411312178409583b705b2072430786190986039427b8b7515fa08741d2871d0ece36e42f4856681cb2d042f0812b01ca3f6c4e888191172075c24f8e429313186c4c48a14825717840ad8f4b13a2183c5ec8c711a8a00d407680d302553f6e5a08ef4944b19343278ddd01ca45b4721412b80e61a0488b8a25025635bc18883af0689390e2f785f71aa60edc6bf8e429e972d0430d8f4a9f8b35fc2c84f4b885a13ba77ac61b09dd2da610e8b5896832da42f081e71dea2d0427c810b094625125a0cb690bc2079c77a860f0c32186c5a04b6f868a356a5b4c61b142a442c51549d18bc2183c0a28d5a931338fc5114961946a086c4c445e18bc23f1471f8a2b2216288a430c21d043227422f0cfc50c1e218477a8961043a1782430cfc50986183c30c886109ee2dd410e908a90c3040c7e284c30c1e1864430910f043a2dba430c64f0c9a06a40458b690c3221845b7cb7509f23d2a430c48110c215aa5b4c61916d217845b74fd98bd20c227e2c60f1f8a186430d8b4716832d047de85e09f8b186c50a4fbd8c32186c5a0821d14293ede30c804b0456080c113864f0c961b8c34b82a88e9f1c943a74b4d8c32186c5a6821d14313eb624e822a828f051c351473d83da152a366c73d0d993e8e2238d7892ab18644aa89769ebf186451f810b12ed28960dd816e92c318644b08a249ebb186c58c8a130216253a7a8c64d03be152a77aca2b0c362d1c08589668e67186c063873311892a365968f0f16251ebe02687ae94f3186430d87ae92e3186c53c8a9709ee128c54649558c32186c4aa84f712e1258608589608c1f186c30784c31de9183e7a381030c323d445158b750216166c2d3896716ee2c94462864b119217cc2f7849f0c1e075c79781e322961762307c64d0c9e183c8be4f518c3213e427b85a516d23d2e2518b1e9e8f186c77acef5168d3cee22786e29e5f173c5504f198b9e176277ac6190c3616945a048198c36257c511810b167d1f5e30d88990fae042c40c4ef38c660d02712c21d146d19ee33d86d70bb138467ee8470977b186c1b58bbc910b16fc2b9467d86fa18942cf88850cfa4622442c231110937fe7088e251bfd3846708824b048e3eb2708cf9704a23f126e8c05f1ba109ae3248645054a09aa6e8c06100ca3742122c253048a38425efc20117bd3bc630d863f0a3e195a76fc6510caa0aa270bd0c507a2027a1a6c37d05fa0d326facedf1bea385a772c52709b53b8604382d115413b7e0c48e169cf706240c18e7a954f40242c08fc694c32a9c1be8a609db70b4413c4ed1892610a2760cebb1f663ffc1228fd09d773aec12982491f813aee7d2824d1f1d3ac6073854a9d33185438b4e979d2e3f84821858320a13a5e74b8fd90afa3f8a74bc5810afe4112742ce85030e060c74b4e859d0a06247a54e3d9c7a3992713ce271cb13a4e778884e9d03272c73bc01b00f1392e7348edf030a3bca71eceef030a3b6a713ced1030a3b9270bce9303063a026fac1871e8d378610c821b147d25fe4bf89e7043226624bfc21d043625fa6efc24b1d61372e01b80728de31b2c378420d848208f4193820c9b8703c40944dbf81e205ea6c4c441086e3cea6c2c1b11e3134ee69d8437086a378269dcddf08723dc21d9c3b31731347e2238a0099fb0f242428416998f00cc03945b78a4616da1a7c2fd069d32de025822b044a325e2df8570928f25242968946859b0824166823a985f2e2c5aa84f7172529ee074896d889e01e20d0c5bd034119ee16a82408bc341b42f08d1e8993132433d8ea491cf01648ae88b1846e08923adc4af09da3d7c263453d8a7a05ec889875a913f07741c583be90db0d9c8f648598c26434a428c5bd1b9909ce27682729083143c7ad483b8b0615fc80f481384da02723e1c3c7008a19b23cec1c32201162e01a80ef030603440bd858b00e51de60de84e102dd1d8624586ba8e63021c16680c68d4712141e484148a8703bc0d6817a8a7715040d98e1e8a6700d435143ab8756195a0e6c1bd12d90436473871c820f1d14398405d91621de429d84e710822064083810300ba187c0358c5d1bca1e5442886f71026118c41d4107908214ec3bc88190a860176273886d18ba1e7c390817110fe1f0c048806d00d601a4033805d0a0e22647d08107021a14cc298876107463ba41d081cd056e33f489591270d0a01cc6e58d671ba11d86436806b00d20dbc6178ebb14f5150e29d8779103205c443f885909ce141c44c8fa1113e1f5c290919a8a771de464b80910a7631743ce876100d2019c2a18164992f1de429d873319022162641c60b06b114ee048852f19060244081881911323b8429d4c839bd6) (ReplayFast.packedGroup 6 0xbbc2de87dd17b22dbc2ea8fb70dc61f5c2c782ab1b0636742178d9502c2052c19e47dd85de10c43ee83451aa21f5c5e047dd887610c421685f30bde17dc32785bd0fba2f346c085d502c23edc371814b0b1e0cf46ce82aa8fbb10b43eb85d50fba2e8434c847917a11f765ee861905220a645dd8bb30ac243b45e885af0b522e523edc02f0036388a3e5c0c313391a3630c861b07fe319204ac42d04f602543ed82990f96095466e409588821aa434686190c36032c01980950302169c2d48255147e2d647af8ed28fb7186430d83ff18091f665d3843f18e11f5e21682f11d011f5600d89ca8f9f05846ad47cb80a629e23e3c6190c360ffa3c2c00d08291d9e3aa8fb31fa2091c71747558eaa093c1248df68eab3e3c12a8e068d9b151c19f46bd8d7a1b346d5824d1b4d1b3612782571d551af675e8ddf1b691a4e5b68dfc8b671a4c6f18dee8a6f0d04102c205044d140e124824f1c010e461b9837514990d466de83511b8a092c77f43519dee09346dd42dd9bfe0b7471e878485c70dd48a342dd9bfe094c12a82491c0905de0708175809a01e2086c10b1912421a084c027002a02ac05b810d0b761af43e3810904f60bd40ba8177047a217c6dc8225068a3aea0bbc109021a09ec00a80271e9505d63e3810904f6043435e8015004e05d47a5887682eb04242d98611012f0b7c04b41098b66043435e87c7021216a40ba817705ba213442f8f0b07c60fdc281839085bb02dc05a8bf507321d9a0bbc015004e08944004175821a16cc35e861102ea23dc8cb8b41105d05d61a387c7016e02d41cb81090b6616a430887a522aa1d5438b87b70f8e1af4086861f0a6e0d440b981750fe21f3c1b5906f0a5a21ca0bac5b30212043435e87c70b5205cc0ba82e302ee184438b871d011201ec1b990730d9e467c12682dd1b46143c79a900b1faa0c9487042e38c221c5c3ca871d0f920dcc83986cf18ba14d4171854109fa1b340e84351a0ce0d443e4c87710d22fa4435435181120dcc1a886610b5e3db23e3c80b021a16ec3e3808d06861af400a8087004e08948cb880111ee20ac42f82190fad1f1e00a8027118a3b8a35ec59f0b6519fe1b9884c88bf111c2b8439191da41d440b410d8b661694086418b8c2241ca086c8290b6600540438027045623bc086880b0ffe3b9c0c5885d011a098c1a18f9c8317202c3ff86111dc60bdc7ac410d810e16cc30888750316043442e8bf5123e1ffc0c7c36f12e904364148015004e08ac0848085010e0dcc34a87ff15920a8c3ef82d902e604341d0418b90ea0054013822b021202dc05a80ab010a021c11d83451d820bd43f28ac905561f7c1b1885d07220dcc86d41098212063c22f818a8a07213c276885288bf00540128461024107f631189e4831f16cc78a85031e2a042408188210b6618440c782131c1d063e2dd8f150b66465c2bc88d307ee117a084c1fd031616cc0e48f15021219fc2308377031e1af4297881c8d7b3c5435e90af0a5e226a35ec52f0fb1063e41288a111721f743fd84af02161af40c7467f816a02ac40581f306d60214688437786ee13b427b88b886ef226c27888a083170ddc0c588b286ef20842d988b30c461fdc27984a31105063e049810b031d07f60fe85b306ee140e2d288ce86ef07f441085b30cfe0ddc45984f309e2220c28188cc86ef02140cf87db06ee141446686d3116519fe2d98611010a067c3ed88d70fc2227222fc59d110507f6042819f0b66229422f87c9105e3a440fe85af0c22187c33f880f10161fac1318717101a1edc7d48f4e8cff184433f8e9888bf02140cf85b308be1fd43f187d5010a067c40587c70c22021c8ab87150f9607fc66983430f9a0bec6be836f077e0b6410c87688feb117c40585bb1e2a16cc3088e911126229c8ab87290e121d2c85587f5021632847d584c68feb021c3fa883904c6334c42748a79e2a16cc85788a89127117c78a85b30c22224c73988a71151224e4058015004e042c7a588928fc3042c739445f88be1f823eacf150faa13b43ec47e18b6602140cf8f150c221f84449810b1f4239cc453c4ed1185224e2d9859f114d1f862d9859f0fc1117e2d98085033e3c543088015004e465c1098893044a117c45d87d488bf0214739810b1bea117c1a28bf5109d224e2d98f150fc622a48828c8f11ca13e425188929177467c3ec48a5810a067c2d98edd1e2a16cc45d89d7021622924ebc9d70b653a6630f866106de0dcc7a7880c917716cc45d89d78b4a20a245dcf150b6622ec452c5a5114922ee3088e990e521c243ca874b21563e344eb88ba9f1b12bc27684c69e9f0224043835b06be195430585149d13042c8434e4b88ca3a9a45fc8210f9220bc23281fc86ef0ddc72541fd811202140fe88bf1e9e06247444edd8b4a1f7a739c8bf1d2202e405b80850b5e39cc38490ab061e084c8cb85d0917f022404281fd1db9140e2918503117d20062d985a50b3e1ffc8cb8800959302140438ac89e9708948cb4ecf8052009425f45b39d9e16ca7a0c02921253bde12782571ded3c9e0428025002a04840a881a49dc70d848584ecf9192042429a88da821302240844e8f84761642746c5ff0c12163a743c09309011ef63de8ece9c873a347a081871dc538f6127825704aa3e32082c485020937c642b826311ad379e17f90b09b73)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11d20fbc265093a017c32782f105d216f41558bef010e01f40658033012a01cc34085d503ee33bc66e8479091e339424884a518a206f439b82c30582336466481c300d6345a3c3c04f02411c9e30c861b1eba169446a45c980a6186430d878684cb0a641488ccd093a0ba413d85d503ee025467782bd04ca0a641488ccd010a19342fb85f500da124c8768d5306ba339428a8cd90b9231ea132ccdd0baa33bc67585f30bde33842c783c519ce0994393823d226e07d48d083470cbe1e7466c449d85d20bbc24e80d10196328c36c8bea902f016420347a380ae04823c3c3d1080d1b562c08cc8893b0ba417781f7093a328c65c86d9051e2fac3ed8de908f232f224ec1f7012a17542f985ef05d20bbc2de827b093a16442c7806b0926011436a844d0f0e337436c820117a6301402a8783031230da3c3c1ab00be00e43c382910532333467782bd21da33945f880728f0f00e40378787040246945e980551a591e1e0d5864f19d20aac166807306221a0488b813518a2138409646d5892618648498699005e006c1158cdd19ca1b54148847917dd1b5667786190c3633348768ce50b5e2cd41f68b16893b02542ea805f0c320ba424e806b1b3208f46ce8ceb19de00bc0fa8ccd0daa109c670857d0f451b562ea8cef057a020413d849f1bd2011467281ab0b5e12248b5449d83ee02542ea82e905de099436c828f0fb6127421387d91af22dbc6cd8d0b1a52360c18883c5091a1e1c2c186d48fb3186439d87a396721694599449d83ee099414782ef05d21b643ed849f08e212746bc8c0f08f2363224ec24f19fe2fcc23c8d0483ef175430c85f30bde186c17483ff088e163c0fb823d1ef60996675824f199107de30c861b00321272022c6190c9e0bc42de8c4b2222021485c40078c320bc41778017000e01143ec80f703ee0d140a88113062209946288c7b19461ba4068908f0d0e025466390eb17dd099630c861b04ca01140fb87d90226054400b82f10fee1e8c12a8d788fef034406590eb17d51e8e17781f7068a0c443ec80f7008a1fdc3d147fb84aa31c23fbc2550fed1e8e17781f7068a0c443ec815901ee011464c809518de1e8c6e547f7887a372c34091170fe331c43748c9c83ef1f6407b804505de0bc40fb801f004a312c3f8806f0fee05aa3f8c1130cc712840f941f781861f6407b8c5f191618640038cd5008a007c012802b0c9a17d417487f11aa6145c65880d1102e353c3fd86630d0207dc88b8cf90dd20c4436848178c32186c1324663808a007c01282e900561f6407b8619000e335464587f11aa632c40688c5f00fe00dc02f80eb0ff61a0488b86631b5e0f1c6a890991aa91fc62f785f7067608ec3ff47d98bee17d43ec87f0901f423c343880d812a01ca400c25519851ffe1238cf88fe31fc400f80250fee312a3fdc0951b951fde30d849f0942142a3f8c7f1008a18640038ce904aa36523fac1bb048e35ac18f8d088fe3007c01282f105d21fac06385f70bea1f623f5c61b093e128427747e58f8e03923ebcc5109c633823e3c61b0f8e1f5c27484f1143d1f5e3e387d716991f1e30c87c7169a13b410e8b8c8f8f186430d84e909e22da22d5c61919aa357c6ac8c5f1aa233e42718583144e08745b8404585e216ac17782e900891f0e0aa81008cb331a46c08c39093713840724243893602a2022c01700f21864003801f004a00ac2f985ef0c36175422782430946127c22c858f018e08f40d58131008a35e466e824919fd01162f785f30b1e186400380eb0c3601146758c5119d2338439d84e3185e0fb47a340458be617bc2c780450cb22dbc6cd8c711b06342c1888061024e0f140fb8583211e223c33646598ac2196439dc73b0afe16046c3473b9a1e15f468046598c32186c61782491a1116ae17782f1002e186400380eb005a00ac30d82e917661f841888133174e175404a8bd90cb22ebc0d781270d5e1cec3e184a3080e2f242b085ab047a09245db45ab97b218642f985ef0c3615ec2c785ab089a2f5489d90d71f791f0e07582ef05e2005c3f08133174e0c4417480950cb22ebc0d78127211e2f642ea80610c32001c5d9802d0be617bc30d8405179215845068b37111608542cf87c316662f4434c858e8cb317545ee8bd90fc218640038bb3002e00b430d82d903921f1c2028bc90ac22b9459b8b130cb2404c3f1c4ed163d1f1e099801f004a17bc2fb849f1aa6078c19d81510f8d1f861a28bc08fbb05645e047d9826204023ebc4ed14711f1e2fb85f513a20704080468d8bde17dc09a8340812b0bbc3ec80950d1a10b42f985ef0bee193c2de85d50b1e1f1c6bc8d75086a10e46bb8bc902c21b8c0a587cb06791f1e21687c68f9736746cc82aa8d1b0d145b78d511a9e10e48648bc0812b1f6421685f30bde0ba417785d5012a0d146a78a7920f6006474740958fae1f64216809514022f2204ac3110fc21f7417481090eea124c3ec842d05e22ea434680950f961ba464847e18baa1f6421687e1140235ea3f0c6190c360ffc32f8d628fbb1f6421686190c360ffc6bc47d985de09ec3ee806f00be10f4219843f1b2a360c5b783110fc205340ac815f0fb2310466180ed07021a2c8478c0f05220a646948ceb21da02040fc87c31b191f863ee843f1ab51f7e2498135212600a43ba47dd885a17cc2f785f70c9e) (ReplayFast.packedGroup 6 0x7e40938baa84cb003c5ec85d5176607245ea86190be617bc32785bd0f96163c13384a3088e1f1c1328bc884cf193430d854b09dd054e00485f30bde193c2de81530baa099c3e580370b1d099e0aa90c9186e310461f861905321b8c61084a30f8e09962b08f4722762dd20a9c15505de00241a2831f064a09ec1328c6f02a635ac03080ed07020a4414c86a91a4a33a489b808103f20aec13380410cce0f0c2ea8de91b2e16bc6c5426585de0d1419285f30bde193c2de80e50baa00dc2c78d990f961b8c25187e50fad00de359801b14f500260078009176e00dc6848cf902aa0524612849b18a900de0b08cf88013003c01b800903ee05345e041f780d20bbc00787e1026a01143f58bd4801300dc09e81491862072401b82ef027a052c04c8149001e0ba40048d58813319342a540098392193432782d904f61f9466a86d9051e06a45fe8d15019a06245c2803b0f5a255434790e70e32166c00490c6806f09ec01b81f7013209940b08c5f0d16055c0b08c3084cb05845fe409983ee00dc177827b01320992155c1af09c604b2132c5ef0bee38ec0a98155067902660fb90c90baa026401b82f105de099432c84df055603940668be08557137c0728c45186e3064160867484cb17bc2f985950bee0554024833d00f22dbc39d897083ef026401b800f0bde17dc177827b0fc22e9c5e68ba1067a06bc3458ba502b22f54271812d0d621cbc2ea80951ace2f7204cc037001e1934327861b05d209ec04c81f7174e2e843458ba51e4e05645ea85f30bde17543ba8bd90b222f747a8857f09c215045b541f78bde17cc17885d50926113c2c88079003610920a9cc0d18de1a2c61f4099801e17bc2fb82f105de09ec19e87e117fa317c3458c31009225b201bc5ef0bee0bbc14c803702a60a6400781f71e7602620fbcbb318a21b8c228815519d2126c61040378baa00da0a9c33d16de092466a40378bde17cc2ca8299001e054c371803708b216aa0a9cbb3013309245ec40378c9a193c1788067008e1b8c0aa849f008a3874875400f813203440fb82ef068a00dc190831f0622003c04a8dcb0d02445c1238c550dd231fa04cc1f705de0d1401b831f0132003c1238ca6806f0264007880103ee054c0a680370ff6003a01bc00f03ee054c0ac803704aa310201bc0d1001e0bbc0fb8345062200dc407838082a7054c148800f04ca0954694426585de07dc04c800f068a0994155831104f607e420380d1078d101e65a8c4d024e31da1e3c2ef03ee003c1a2826505560f1c12a8d6e878f003c0fc82ef03ee0d14188827b078e31bc64c8127824e1ba21e3c00f03f200dc13d83c718921e2c36e868510190f1e0d8815300de0bbc0fb809902ca186c003878703020d14188800f078e387c364825522521fc21e3c1b1001e0bbc0fb8345062200dc29f87c7101e04b2155c13f064a0aaa132c09905de07dc1a2800f00de040c0b28d2d00d20c9402287eb048e342204cc2ef03ee0d140a98291010a17bc2fb82f105d2051404c81df06ba1e741a084a11afd02660fb82ef028a057c0a883450622054c148800f04f6026461f8c29182e1f1c0fc82650302306467a834918660c7c155c247184909966ee81ab038630640968c33024f1aa489b878a813307dc177814502be0d1418881530522003c01b805f04f61f946928c6f010207e407687f5024e1aa489b8667013237740e18c990f1635aa04cc3c30c32186c04c84071aee0f141e38d8121da362a0fbc00f04aa356a0a9c0950b7a193c00782130556001c17882e905de09ec0fb815304ca1e0c24c81851001126612a8c9c84cb09546074153810e054c0a8813b0932070c132818103ce1e0c60687c70fd61cca132c61b0242004c13244998bde17dc19d82cd0ffd09960e186631a2d07de04a864f00be17dc17882e905de09ec0fb8be10baa01f40658783198e31140c0868104ca30742478c1903721cdc16182c1186630940e1879d00d6209c0f94265830a30620fbc0950b7a193c0078213055601bc32682ef04f607dc1a2831104ca06a424c81351a5a14e43938cc3181e1a2c63845398c9a193c0d48311012a003c01b821300de0bc4229805b0fee01cc340911704aa1fc224cc5d50b7a193c00782130556021c2f985ef05d21dd42c787cb04aa091c685426585de0d142ea80870be617bc32782e90b7a057c0a282650eea163c3e584990fb231c46ca8d83093b138c07244998c32186c251849f139a2892132c5f7038639d474f868c83ef2ff43c18187191500ce24c8470801f09940fb828f0fb6186430d881704ca025400780330baa123c6094033812a003c0fb8265051e1f6c40e85d50066123c6c84033891211e46bd400f84ca07dc14787db093a003c0198de9181100ce2ea8c13051e17cc6078bf70c3242dc2f782e90b5e00cc3ba8c070b1e15f46cc88f50fb2127c02240339826070c32f8c00801f032c13281f7051e1f6c30c90b700be0ba40078bf7180a17540408039181e304c6f482bd18120f1c03986810e4a1cdc67381ab0eea301a007c26503ee0a3c3ed849d000e0bc4177827b103a208423c8d1b0baa35ec2d782bd006601f402f80730d0245a4391873704ce003c29c8788904300cc03e805f0c3634842ea8d8d1b220af403987830d02060439b8dcf035630ec0f984a30e4d207632685f50a2e)) (q (ReplayFast.packedGroup 6 0x9e4728807f036a03ac0bf866e839b01dc13c801f004a000416982d5039a120c15d80c6839b09e403b82d305aa0b0472881b500fe3994030817f01d61a6c847845103990b4e4fe8e8d0b1e181c080407785a6396403b84f485a701dc6cf849d062200ac368858c80ef127418882791ca200ac03b86631cc101de20385c9003e0094000842100ee39ac06382c905a6397433ac24d1cb1101e0168017080d198e1898e590cea08ea2e4c02d12151276249802d2126113c6cf849d0b1b1a3472e44f58b92367a24ec2791ca203ac24e82cb058e0b241628e6d1cb2398472d8e6b0afe1c6487486af1785127601280010ee9114601586b288330c4411f439184ca397213cc279083239741638390883307dc34743dd8a1a11da13cc279072339642e483dc8583007c01280010192459a13cc39104f10aee07480e31cba095c6cf4279805608ea0bfc2c1055e00ac11d82c104f239b4161817e84f3125416082af003e00940158001018e106413c8e5b0576398424e868a88330094157801f058200b400b802b17c62f848b78419047a10962c484f4883300b41a382c1055e03ac07f84bd1ca211dc7298e670ba215ec2c680f51cc90f1e73a86b506bd0b0672c801f058239b400084950cc50aae31982370b2104be16084e50b0604ba134c2cb22cd08ce0688072835709241268e570d2e3972000c0011cb202bc1348d9f04ce395473582491cbe395c0b08599029239a422783c71ca23994395908f0002396415581ab04650f760fb8d9e878f39ac1348d9f000239642168459089e11547348e651cc6160426f841884d339ac0008241849e3962119c3131cc1082606a80d31caa099c6cf41ab835607147288d070f4105fe1348e608183030c05784510f3201e2000c0c11ca207dc00040c1818205fc00040c1818208ec1008e57041239ac12987268413030411d80af0002090473684250f1105fe0bf82371cd608cc72e82531cae012c1158557114505fe1338e55015e03046b9823d0482395c1888e6b04a6397c72e816106860bd473482091cca138c15586b10e5e0f1c2ea848d1cd900067358d9f035603045f18be104aa095c72b8e5f1cba207c192831f06360c441938e511cc2000472a8d691ca6341c14786e91cb61aa41a491131c1a05fc32f8e670a1a0f74736478ba12204b2399c44d0d31106e272841a8003367c73087891cda095472b8733000239923c4c65f1cc11cce060858d1ae5000606881ab08721394245800105860ad473687278baa3972359c3110475109610082d3005e009c00c826700f21acc7328425084239ac5d4816704122e8c29c46b3803201e42168e6d046e00ac2bd848d0d66106c39386dd1ca11c9e395908f04ce39540d78d0702511c8e24f8d7e8d6700ac35986dd838a04e2119ce5f063e39842ea8232897f01ac197860d07aa03fc25b84be8d77113c73b90768ceb0b54119c65f1cd904be11990f3025d06c60d781b11ca20cc4730449d9cd602cc05780b101561aec6cf867509391aee12a8e6a8d671394728468f9b3e1a3612b8e6a8d17397c8928e568ceb019c07080c68ccf020415d912a8cc70acc15c8e5d227a396a32cc48b1cc9172e5dc86b28b93093c73545ab87ae1aca2b0c3d519e5082610482010546006453d45399cae12761298e5c8933038472e82531cd510962288407a12602cc03c43c78d7643247314391864a397a1c0c24f04aa396440f8e5685330af42e54269863e397a133c15b1cbd09961268e6a83f3058472f41f78292397a0a9d04919ae255a093cdf51bb102667b18b08812b025452f837d154902561ba8373149d0116530837506e62942007c00f06e60e441ba8a46801f296427b8a5d06fa2a8a004caf51282042c5014007801e001c0048baf008a05440af8145174a2f5424d8ba6808b003c5e080098012001c022815b02c2052460e8cc109363132022c007196201140ae8d58808b00246188007196203940a184e118bd01066748c5119c212746104009800e05540a78cb0800f003c17882ef000e0c443f08009009204f403c81571c760d1462f86190be617bc2ea844f16de357c6a8858f04d10026177800f000e0c443f0834503921934327827b186200240d48bfd170a1a3c89385d5219202545b78d5f1a9e1c9c2278d51006f0f14673400985de001c18883451862003c3f082990dc6335425187e508b238ea003c0070012003c2f985ef05d20bbc2ea8041006e163c120814b064a2f0201bc44d006e1f7c3f040418baa001c004800f0082011404c8a7b17ba197c5e24045801e0bbc0228099889a1f52022ca7b0fc20c7c5e04041812a17540038009001e17cc2f785f70c9e0bc417485bd0b1e36643e58d9d047a090400c81f500820cec02284a300f22f645ee8ba7179a15f42728b20808305840ac8ba7179a37445d98bbb174a010404080ed07021aa433383c507922f242e48bd0808b0c7c6d684591781001e00481c90be617bc174812702a617540038167009229ec2c7823d005e37a462f8c8b1abe35446aa80f117b615f46ad40078baa01ac2f985ef05d202640038ef5093e113c022858f026a0902003c5d500d6001c2f982e905de38ec6ca8135021201143ba849f066a337a0a9c1c903ee05aa093c0090392003c30c82ef068a0c9418f8153174e05945e28bdf1766099413d82911776) (ReplayFast.packedGroup 6 0x24e449086530fb63d9a314c36b12ce1fc44ad84af12420d8c49c82fb0c2e1f9431447f186d637ac3f5c96f0a6a259a314c62920e11f961b5855112f91f8618186ac8fbf42f44b947db84261fe23ecc59f0b52283a3ebc59f129913d61ca84f48fab38e41d147b18f6215c23e5c02d003604823ddc5a50b522b923d8cc57044615e23d6c30721f51e860c380028f3b427c3d14799820224f23c6c1cb0d9d1e260e585668a6714cc62e474d83061b3a186c74d061903f607e86dc8ed7045408e80308d7706b435d45d78a3e175a2c6c0e70b19162e0d6858a866b00e419a441b8916106a3b0c5a51c490916128824484d719041354003836e000a3aec24b1ac11c8e22687228ccf141c33342c18be60b0239ec0cb198d068617781a08e63137c3b045438306150a353c06b0e6119ae1a1889e803b00a400e40db8b7a036a2e2c1c301ce18fc16b86a7178e16340848d8f193e143c32091031a8e192404286451dc20aa44818df11a550e5606e8be482f318042fc858f0c8a113c2c88641223a18fc8a7809f02f21764487846b081619ac1ca91b70b8a16bc22686770f1a10aa2f6c6150bd9179630b85e48e5b185437c47278a4a1eea00ec0150039036e1b380da8e47124c24e4719963614bc59346e986c245ca36bc4470541081e02a82068d7703343b546b3836a370a01bc431006d1abe2fe8dd2858317ec3048601058115d62ba8a828d3f16f45de468f8c2a41c476b854d23551a3611e8d990ab615ca345c5d9234a19d668f85928cdf16f417783df01b50d261b483488ccf04741fc84d88cc7040c0d146598a4a1cf22ebcb012002313a2e4c6191e89163624a80f48aeb290c2518a11139246ca2b2c5bd212915862918a628a73186c6624533a3321b3a104c3670411140e08584cc851b024c834828c89eb0ab415183631db512762a4833e89331844562448386fa267a228c21d0c2e1c54321875d0dfe3f642b244199e563172096c12d0b21105e2788ea4880f42a401543df844e08ac2de91c287b732a444a43c9835e0742180c60906060c044218f5687730bec4d34391811609fc3f643819772424a1a4c34320f10cd621e853b184e08ca193c0ef0a6504160418104862702ac05a81f285a719947c28356825f0d9c09742c5809e1ec2160cbb9084d0aee1ef84748533185c8394285850a3f9c7dc82471c9d0a162818e1304aa3e6213cc36b034509a68078fef06923da2133cb630a5e2df2132c361077509061b48c6c84130bbc1dc40a780d6029a0fcc285057e0c220fbc3f709b2181c7ab41cd84f602720d8c4e1062d06ae131834c82ff13b4757412f8b7a3bc2096c6090bf60ce207ac2d71a9900ae1b483bc8003000401580e91cb9029e100856080ef13c427b8aec80030004015c02b0d1d000672e80011cd5007e2d78298800300042bd80a6800300ac6cf800100d60902000c1090056367c00f800117c62f8412782551cb2395c72f8d7f234a0804193832509060c6c03b85611cc6124c5e58e64814f00ac6cf824f04aa39646cc8e56805700040338e6b0212029c736802b01c603d472e82cb0b9a031a07ac0e3014e39b4735810900ce000424a80f4805739ac09680a71cda04240338001025e00ac72e412f84ca3962096c0a71cda39ac084806700020b546b98e570932459a07ac0c705aa19d2053ce6b014e15ec2be8e650193038c35d40a7814e39942468e6b2192398c21883c5082e1cb487480c901ea396409680e30212019c00082651cba07dc72883131cc20b2424f80c6825b038c735806700021c641268e5b1cba127c88840f581ea223c06480a71cca123473590c91cc610c41e284170e5e038c032810904ce39540008d9d1cb60af409681b10d3e08243918e5c825b39ac36b8ddb0a7103d60538e65091a39ac8648e6308620f1420b912700ca170408482671caa019c00f80010b2603d40258201006215742c783350c6639448d282cd218606bc72e8e5b1cc2082433340f58b82029c2c98e6b0192038c08480010e4614e2064ce6b014e39948648e63086207e473480e30b32206426f8b210aea2c7a053c4931cd60424033801f014e397412682531cb2395c025820100620f3c1ed8cb6814f39ac084800101c235fc72c844f035501de08482091cba000403780c90eea39940688e551ca201dc2718e6902be397a03bce510212082472e800100de03243ba8e650872029c05180f500ee106c03585811cb103d6395908f025a0c441c040c99b3e082472e82c7048101de00080c90212082472e82691cda1dd40638e65092201dc1e48e6680ef10e4673402b81d209a200fce5300ee399413c8e5102fe01fc00f8e5d0412122c518401f805639b400f802500020b2c659802b092a39b2015c02b1cb20e4407a80771cca00ac72c82791ca20b141648e5b1cc207ec189812e81eb01dc732802b1cb2160c13c8e5101d6007c012800105760b040648209039a031c72e83130922398472f8e67075a24dc07a42c1805639641c882791ca200ac72c82c11cbe0c4c73082bb0002175a160c0770582399215dc0771cca12340158e590b0609e472881b500fe05fc07583110cde073603b8e6504f23944075801f004a000406480c709222f6c733402b8056073415d82090f82397215dc1cd05a600ac20c82ba85a701dc32c41cd839a39aa160c48d0577))) (q (q (ReplayFast.packedGroup 6 0xd34273811b19021c6638c852d0a6a2c721a6c18106991bbe596852f163d123e39380be82ff02fc3938171956614bc55740bf91120b8c0c08171017e05fc24784b995c614bc56f448f891e2c442978b0e891f06041a684f704831d84505417f96262b94120834c817f05c41718889017e123c56e81eb0c4a18ec3ca874502fd123e292818103ce1bbc1a6c2fd09721fd42998e9d0f2a1e7c247870b0e420d34288917905621e4205fc52515ca28340f386ef0c4a12e468e8de50f2a1e7c081870b0e4209e405f89aa82e3222455681711a4522264448727111b299c0fe8a68911329b42978a688f2303543c8488383da00aa440c76113bd0b86273865905c121fe83e8b288f171e2c4a142e385c6295c171837d153521f641184790b711d7e073875e81e703cc4f548778ff22ae243acab90c26190c37f8db68d3f1a7c04e487394161b4c503486b8b3e2cca434cedb05511d2662c874890cf316474a478b929e13b44a244998c461262009c0130f15205e0098816901f004c407479980261e6240ec0131039081e00982068ed7004c3b547b180261ec2374c0130dd11eb600987ac8b1b004c2c6430180260c0242ec0131279101e00984069097004c48440f5802603d2307c0130c1d210e0099162906f004c62b482780263cba408c0131dc12036009917e85cf004c17347f380262a820f1c01303c50e1600983848fa3004c69847ab8026209a3cdc0131f3d1d7e00989068d5f004c8b74679802645ca2f1c0131085176e0098a888b0f004c625458580262fb22b1c0132151031e00980c68063004c01844b7802612da264c01320b909663e98258898f087c355446389d23b5a0bfc17f15bd0ece76b85e31c610e962b18f0c84833c3c596417189da2aba048c36519062bda036c3d30a2901ae1b28ebe80d32c641f68b3680cf13c4557405d802639c4635826f101d00862578caa802721a444a8021002621a4439806d03e205c4762887f1d4a1e5437b805d074a1eac7838103102209048c0884b07060c2c17c883680bb3a943ca87450dee05c40368bc70686204441b90af22b61f443f983690a4a17240bf88888043004c434806d00d2019c048805d1156142c0b884171d8a1e542578745098e040c010816480bb21a4547402183ca3baa009c05d0a4601b430d8bc700d6019c231801307660b72009c013004208940368367178e004c0108bd31ea5118e28283a487b71f4c8a443a580da01a403381f102d50a1628f8c52848b16cc0c486bc833f0d9469340bf86e2176c82c40bd834635b40cf40ad86d60a92036c869015a2254408806d02e2087444482190fe616fc109886700d601a40338245110a3d9c30485fb111a0d042cf86210cf101b60568811112a05c40098021074a22342cf89010c421e543cd86f70ebe0c2436285e905ee212c0368225017e161405e8586817f170c44840bd82e2223405f80690b060f6c1b7880d10fe19942728f3e80db02fc05e806d00d6019c7da8f970b06174414243a582e218cc7598889203216948414337814601ca05dd0dd0d6502b61a2805d094602b43d58103112a01a4033881101763b140b584e71f4102ee43380ad017602443d5817100da01a408d87d110fe072c78d84e51f0102ee03480670a0a05aa056c06900d60cdc05681c9112a05c4433883710e6204425c879f0e4234741d2821305b221aa056c1c908c60f8c0b880bb106e21dc42e8505012221fc05684b50a56220205dc46307c601ac03486af015a141465d40ad817602b443a446390ce118c264806900d60cde19b836f112a18440e487a910cd132644a806900ce1eac0b584c91d8a1414268811b01223dfc0e587d08993139c081817110fe12bc264446380d2019c231816b02e220dc0e4806900ce05a443bc103112a1894433806b00ce204417c8fa714363de2231c171017602b423188770a0a02440f9887f0a56220425a8c6a90ef22540b888370c4a139c31d87950e8a3b14794887e88c722540b888370c4a139c31d87950dee1eac0818463102121d687b81f290e721cc27c84f3113121ce43f84ed10f921ae035806716fd207e40f8f3690cf219c434c4a300b9217e1098ca48c0b18145c985a7167118162d0859b166d001630485ff0c0a182c2ca80051d1921760338dc0909f1704514484d8a0e07da41cc55b040215ca417c9b3137e13b44da482b90c225823dec7bd1c8606240c18e78800706140014829a2ea28b2412c27d1d45140e49d817315c10c36281810b06191e2e1978817097d106e0de84e50f16106a406c36306ad1f06100880d1fda012c11587c1044a16fc2ec4821810201f40418eb6903f1394270902e903b1dac26c48199d3e0aa240bc63f0c1a203e25e880e84f3079c2928278901f12ec018480da1920804025822b0aae32da3ccc6070f3120066e787a30aed06ee028822a836f06dc0da81af03763d220dbc801035a06dc78e48019b0a3c4a355c6170216383a116c6ab045a0ce2080c4bd02011ffe27086b28ff73cac31b47f786c20d5a3fac4b920c23fc23f8cf9b1d291f968208ff30b5e40f23d8c5bf0f620c1c421468f89be138479944438bfe18242c8410789d6428408384428c530dac4b387f112b60d8c49c89210c5225dc3fa87e512f618b425782fb0d1d1fd627484eb12e6128c4a747e586d618a44bb836306d6) (ReplayFast.packedGroup 6 0x156c1a08fed1b3217621c1cf5502120d261bf858d04110cee19e834906750d3e2ad876a869320e4846401380ea008c2dd8f0b232e01642ab86330212004c067915d0f3608dc01884b70ed61ab2009c0590aae18cc30c810919da10041e9850b09de0f3c75487c10cee2ffc3c78013063605a212cc64104b10cc62328c62842308440cf427184b628f2132c80f0a35090628e865680eb090403a81c6848301d425180c0838f169412086d3038d09062cf8b70838f167c5c5417f83b20da429083c6825b00bc13840c18b4a16a44354075821218cc03a8343025a128c25484a103e205fc063838b026a19ac1a4881b02ce17542c785050182272c3e58162825b01d41a18611021204b42e085d50b9e19ac3f983bf0c3e0dbc3d9412d80ea0d0c0968389071609942c986330b1e181c19881090482071c285816703de0ec442581250a2a0d3a0b3c16702d6012480b426582121dd424985d9018e194c3af412d80ea0d0c09681c7093e09948d941c78c22071c1b7861f070617043d9438380ea071c1c58389068604241c180c70ac6039c20c83c0870701d408481c704820f920e3c075068604241c181c70baa173c1df866b0fe5071e1a1812d825a12ac19f80e9077d04b61a1812d047204242d681dd026a071a1c1c491093e0e0a1f0c47b23650f1e47c84fa86fb04242b18f19018d0c861b3866e84830e2c1c485ac82f3186c31f84b50c1904560b2832102d901d612084db078e123c0bc837d026a070c283861b0c6604241f0832b063e05ac0b385cb00ea045442e858e87c3141c08485910b26181c2af855d088e20721bec50706fa04242d6437d8c66042411c82c90b2204941be43c78482136c1e385cf0a0e04242d685d708e604d404f8471192608dc2c484d7096e0f8432844d78a0e01d41fc845a88e3107c4688ef30c16199c3cd43c78482136c238813509b208dc3198109078e3a342c786070aba199c3b58798878f090426d8471094604d426c82370a0e042420f844f088e1dac0b2881d160213740e4860b024a0f1c16c85670c22197c26b90730cb20e022b3c61f0ace0e048af86598a6a2bfa2b3c5670b4a196226cc6330212164422186070682199c099885c88e318cc08485ad047216442c98443025a181c1a0813f09b10fc600d847087c30fc41f04659a07e2b4226cce9b088e1362328c61b096e210a096c633025916b624f8555894e031a281c95f167e42bc51144db848212ee25d91b289af169481f44bb894611ea25cc6db067111ee23d85a52281123e2e0836f0c3e18443d944818b7a176223dc5a52275106632985d887df0e341c780c6874b12ec23885188703169457d434d8b4a27fa120c3ef05fe0bdc1d2861f0b9a17041a682e10f760e042738ee9069e0dcc74a851f048237cc0818e0887df0e942e0834d05c2186c319838109ce3ba41a7836f0c7e12d4212917a86fb157c1be43a5869a0b841d283e5869e124474a43a5869a0b8431983a50b1e15742388382874b1a641c1ce95069d0e06170834d10ce0d3a1bec6070aba1dac26b434d85c2141417085230212152c1a685cf03be1fca1a6c523094212a42a5863302120d3411c81df018d0d3e2d4871885c30b848d941bb854a06ec15442e18b521694170434d8b2616442ae89ca85fb001c72342658b5216945464207840e136a120c9eb0b4627c2117c4930701084660d8ed483630e0c132417f871208e41df863305920b2c09641718a121962079c237011d02fe69a83a08117448457240678716031a008c01101e605fc05f808b02e208bc03382411bd606c41084241965a14b46f58b2880cf019c559422f81e6158405f41b18c2237e20b8c011129624bc3b08912811731743ca870b02e206c41be834f1bd605cc045887e83632cf455a41718ac237ac4a340bf82fe00440b8878b017e0b8417e837d0c4a184411787170e0606c4587422f89da205437b88df140d05c6691817e81e70044171822f069a0e94079817120ae0f941f7824103960bf43128419199e1c3438281b1163910660b98deb164d0fbe4a4854108f50f964a58b2d03960fba079cc5d01e61e543cf870b1bd61c841a7894702e62b843c68b26874b0d341718611074a139c1f2841912762e746fc8ae08833139c2918419190a090223dd05309c2251220cc523190a0fbe4e28deb10fd0f962918a9b190a1ea21d2cc5d0f2a1c2c1f28deb069e140c29183a487cb148c54d83a5987a1414642434d948a249452b834d20aa0d342738523074a321436743a58c220a9a1a6c5330392072c2db8a6c845f46cc44684ef05c60b840f584e7045d0b863f18b12845f08bc120c5a50fa908be0e486110e2e41cc3db82d91fe2152c2e081258ca21762079ca9b125e40e4559408b86fa31743ca870b141210646eb8a530426022c4d440bf956a2adc2a8861f01e5004600880bf024a1bba108c76114110496120852f0ec2281a05fc17100231c9c05f817f0422004409284e70cb1049631281250ec22812092c5a50749022e12d81a080232c4c3f1867d1116221c1be82fd0c4a184462e8ee91d3a1e543c9873f0e8a1c0418a8b1f045e12bc1398f8d024a45641f783e50206004423d8555011616b423e4211956a2ab417081ed0a4a0da462e87950e7e1d141f68481042213320bfca6f1102291205fc2e3111202fc0bf848f0972)) (q (ReplayFast.packedGroup 6 0x1c244db90ab0c0e2c8c1098fe8851707fc14541eb83d600441c5838323210e2e00887d88707167c2d48011002629c44a682f91d11092623d82a4840f042c3ac41eb804606ae00880c08117004c2cf8a70802300440f5808b0a4e06ac30d912e802316a400981eb0116149c0d581090022155c2df8307040e221406782130fa2139c6918382811706ac045855703d60c1c08485e1096e16fc06782490356022c009838b0b5207ac2ab85bf019e22141d885570bc2084c1b183b307420dbc33c43b394da1b4c53443b18b520e2c00981ab0116155c442821307060b8c1d0c87305f22c8c68e86f50dfe1bdc3bb87010f3e1c74573438b83d616a40d5808b021216fc1838557019e178425b8249025e1c6206cc0d905510d561aa8f088707277c3fc8a448117004c0f585a903560e0c2de801106c6190429c808b0c4a16a40d580130b7a07ac00883630c8214e4308837f0b82173419f87a510da417c7d443838b7a00441b186410a7229b429687f114d506ae2d481eb0706465c1098f0b07fa0f8c2dd8023002606ac1c583a10a461a2c2e0822504020b742fe86110f4a26dc82f8ff113e90e2e009838a83570e0c2d481eb232e084c78583e30b76186c00986110762148c6e683b30f4a190c8aa86ff164615d44c081ab13d50ece011838b8c220e2a1d8c383004616a48cb82131e160f8c009861107160e8630886430dfe2c8c439438b93222124492408b8c221eec1ba85a51296022c59643838b520e0c30886f90b4a26ac8ad8a0c8707004c2d485a514dd0d5606e82a885c3407421c8e2c8513187c33041eb85c2004c8cb8213051207ac2d48add14ce28141aa82f9071624520f5c2e10512465c1098f0b0b76004c1c184f909da1a2c0f58a69109e281a1c5c24d0dea1c04851438385c23c2c1f183b2867729dc2978a7485130a2419d435594ce2c8c502428985c23c2c01185bb0c32004c1b382ef06fe43242e685cf072a0aa4144912f0d9a427c3ce886d0dba0e1c1aa81650f56142a19dd0b305c108de2ab8109019e15c48ae823700e90cbe1b585c8861b288c7c68a1885eb014402a81a885bb155c75483cf22b901d61fa807482d3117c75441358b7e1eb2099c31b065e05a203ac55707fa1942009c0130946004c03a85bb021204cc29180cf040e04d418382c9896e09263b58a9c840f005c1fe8207076104d60098075004616ec0998523026a09241f1919514ca081a124c6110b521f5c424918e840f033c30c81090ae2181c30085fb040d04d62dd80cf0c663c2c8cb855711cd04ce009824900ea008c16485bb060e0f4c25484a1026a176409b82130446248c09983e3213e31f430f91910cca3b7c28a833b061904ce2dd81090ae217ec41b8f8502660e2a09bc30709ea15e209ac013094212a4124807500460b2416e85bb060e0c0430c810905b2161c09a82230b320a5c8c1803d15e61034214833b026e1e74696413780ea04242b886090bf620dc09b8f0505e90cee8c885a909da102217acee918ba28ec3cf8f0112f104d600984a1021209242c382d900ea008c164919105ba16ec18383010af215cc4e183e3219218242fd85591bd2015c09a81df068234b41b784e70a8a146462e87950f3e1d1439084c50742179a16ec34307050b2603a85bb07a60c1c30c81090c663c2c8cb85570f3a016411c848f10b60f3c6788ea91b6206743e085cd059212a41ca80c71dbe0aa428a8649097e2ffc18d81df02c50b2603a8f0b079e17546d8424980ea16ec26680750b76004c01190b3091e156c18085fb0c120b2408482490bb212a41e6833905ea15b486482dc85eb01d48ca821323660d0c2d482f503d6167c16f89ac84930b6403a80232166123c2dd855b06020cec2008aa9009a46cc2d482f50f16167c12a8249141e2c540858dba86770b6403a80232166465410991b305eb18442d4878b0b3e0a344d642c98b76156c18085fb0c120cec1a089e1075a0b2425482f4899b00bc00d8225138512b608485e3106e15c2180c23d1fda44b2009c01300ea16ec180847187ee141c2384301860246cc20dc41b095a13c426b441b89ee13b42cf8b6a853718ec3cf87210f2a1d1437b841b1e5217ac2818309122e27e43c689ec82030a6c2668f290206040451090af12b9135e2cf8b4e895b167c5a1430d883612c42578a210bd612c4257830d12b9106e63084c48603004c03a8557047216ec4798633232e115c24f810908360c040f1833d095a178a19ec1131c5108e631985cf04721642180c07500262fa48cb821309ae0cf4215830088af112c3e08ea8860318cc03a8109060218642ab85bb11e60fec183881717d22d22215c4f709da115c3558a2280ef01dc57c84ed15e10cf603a80130b7623cc08483010c6618642ab83fb09ae0c1c40b8be90f5a04cc20d919707e60cf421588430f8619da19ec133067a1f0433b84d981f205a226bc0750026465c2dd88f307f618cc11284ad9072111c7544457a13a254a20dc01300ea2fa42dd88f307f6155c319857b02120c0421686190622139c22b84491d5208dc2f188170266106c5ff842b895a0f8c62e87951b662d2220dc42b0836196a247c5bb1eae2a1c2b94013802616a41f2447b92460aa21c5c5bb0c120e2a238c0cf021215c4303855b10390f962cf8b2f0a5e2c821d8c1090af215cc1fe88368717) (q (ReplayFast.packedGroup 6 0x102622287350c6d10161f483e716b10fe65c783e58a5e2dda120c63f04810f86309908087bf38dc219902e86ef0ddc45788eb09d223221d9c63f15dd0ec60d68422848f091c6d2437d94763864726837c869b401c7b88ff7206a3c443d08eca848b09141a8418590e236942198e8500020d340c28ed8869b3bb42198eee848f1ef4123834c86770cec813434986923d521d1c52321290e862878b5e87370e6c2bf858120410e6e7e5857d1fa50e4602b84048693202c1a44381819a437a196c3810fca10cc196438b851e350a0eac0d103a90e067248e1b0b5e393a1bece191f150cee7b28e2e8357181c2fe81aa865b412c82185af1fe90c365ba853517050c160629152858b40847e985812051041e1f38106855718fc29085c8852328bc3a6918084df1b8c156420b800a3c820fec6e31c0d071e251802283771ec4011417f955a13cc55d400f801e28542788a18823f0d8c858876b060a09bc84b4117823e045c41b41698c821a7a02ec46100b901ae320806a8183030430241318abe0aaa07ec32d01f904ae30b8ac2820b0194082411d837214f204ac2c70d19022e16c839080b745c4406401f8b7a14e2008c1030509003e27b9108800b022c00880050b7a11c400884a3038e00440458005001e0dac293801f0c06237200fc5bd217d003e0078011094e001404585bd17ae007c1b382ef06fe06ec00c90eb0641007e0078011000a022c2de8bd70af609ec0098345012a0e4c02d82e90baa404400f8fc70b26113c4dc401f859a08ec7f5802f03ea37a48058489003d016e009800f01160e4c00285bd00222f5c04a8345094e3fe402d811d0caa10642e081fd09ce04ac1158201049a3f1a095c3f900aa137208ec9230b7a09241ef82cd00961a4a02dc013001e022c1c980050b7a00445eb8095068a3fe41298fae801f004424f84a709460014045864100b61a7c007405b8b7a04241be838503ba21b2007c08b002200140098109068a04ac17485d50702003c20f844d1a3e113c221835d05360a44137805b096e207202dc11d00b504ae1b1849f094e16f45eb8109049209b413781310456012c02a812a826304242de84a7093e0ab416280d70257141c095816c808b04c461a400f859a08ec105835c800b003c04585bd0022004c08484a7093e0e2c3d88307000a0dfc0f2811310da3e1416b83cd0aae08ec4fe8168800b0044251808b0716004c1a2800502fe106c008801301160c1c11f81090f6217540088013068a127c0458f850552167c349804508b240320bfc08b07160c1c0098011001e04243d8849f068a001411f830d05d2161c0bf86d91aad05fe8ca90c90ecd00160bf83070c3216f400985571e16465c22f90c9000a132419d85d5084a1a4a19dc5bd00261a2a186c481011506ee76d81ba83fb025477441eb89ee2632007c011094e003c24f801082030d9c2de847b0341003e30f808b002204241c587b10736003c25181eb05520dbc7c2841b00260424008808b068a1ec401680a9060e08fc0808ee9024a2dcc0fe857f0afa3f2a154c363005a005c33c410188360424008808b0c761e543a287b1005a005c3578587053604c48ca82a907c604047c384d683d7004c008808b09460d141c981090f6200b40548307047e07ac55381fd055304243d88017060e203c01688e283d7004c2cf8044801f0044251838b232e084c7858011011604243d8802d002e43ac009839b068a187c2de800f06c6464c14d82a9059a09b40f580c70b8204c473a836f01ea3c0c0818ee90cc210ac3db87b90dee1d143cb830f061a105c50a429b86c63682007d19704263c2c1f1829b05b2003a14dc5bd0536173c0f5841910310a6e1a28f0b060e08ec03bd0c90d25003e308829b00ee003c839429b8c3e317414d879f0e420cec68e86f313ed0e6e08487b1005a005c18385bd06ce0bbc1bf90eb05523b6c1c286e8871712ec00843838bee00121c0ce8d0b260b341ae434d9c4e39ec4c48f4284cf44ec8a041fd84ce14b47be41f78bc63d5a045c011094607f404580112366139c0e3869d07ee07dc2ad8771232907f68d9808b083505fe300817d21923d5a045c011094600440bf91b301162fa40fe809d00260e4c1138095068a3ebc415809509e2184432187210a820e8c1c041fd802205fc045809d0026042413983690a4e458408d81e5177e06a20c5c5bb0c32429a0bfc011094605fc045809d2366004c03b882f05be003c0c5417f802600441f085bb232e0424045809d04e6127c1be817f042646cc5a481fd09ee20a41a68a8084e702c405780b303d20e6c20341eb8b76155c22f8592812b004c2d28094835746c4264408b8022022c5f48f0b232e0f8c1098013035607ac1a6898304e626121a6c611191907ae4c981fd132906ae0d5861f002207ac718834d142a13c42518a18869b13b427b84a3144507ae30891388357004c3088849124e07f4494408b811606ac008861103d616944c5870921562c8c25189c110c107ae0458d230357004c2d289988117004c04583450c2202840d59139069a0b7c1ba818a8357089c00985a512fe24ac0498ea2811700440d5808b0c22169438490ab22b6128c2368a348357348c045c6110e1242ac00985a512fe279c4958a3d06121b1412d82f7117a293a008c0110fb216a40f580110356022c1f285230c22) (ReplayFast.packedGroup 6 0x10b40c084df02ea14ea006c725222e105400681288cd719ac330850a8cd73f3c33084ee82eb441c351416b82ea05aa331c13d1c0d19863308fc90cc63f341fa811b159a199e23c8eac8cc70fd424884ab0f8a19842738b0108e519861fa86d70cc2115432c44ff8e9e13fa32cc6590baa1a4a330c3f50dae12ac24a86599fa2164c1cd800502d1194e3598f5a8c8b10dc2718147828e1cf22f4cd1f1f9509fe13f82831f7608a47c74587829e3dda2c1c58b1eb515a609d8f248a4f052c79244f988723f4226bc43f1fa112c62208fd088d711e47e444178d0216bc0a08f2487f311e47e643f581d23f04071875d1c0d0f9641c91a88763310c6208656850f0d9417f819f212e0dbc12d828687230ec423543218962042c27c416987f201ae0b98321161601ac4bd89db05be290410c8617051901ae1c88ad907ca02742de8b9702d22d6c03586191726027400385bd06ca422410982a50bb2204c383406b87ca2e3c1c88ad900d614b45c3425989ce09621f2ca410c2e0f945c986430e121bfc3b18173130e0c242f4856907d2128c59c43e58a4a0e4464d8ad887bf185c32187130ff2084c14c8a5305b2096c056439194820f7c36286ff07210f7e1f28b8f0b060f7c4c381c717250f7e1f28173171d0e4652086170c8505ce1908b0b02e60dbc1c883750ca50e460b983211d1505ce2de85270c8a16f42c3841709460e445ad861b0a46311c5208ad912f60f7c37a918102062ddc6a48505107a2e1c0b98f6b09be3dba1efd155116a05cc6f58b868723128c59c841712f6161c2608a4102160fd456c84d70c32352c61987cb02aa05641c886b907bd135e1b185bd04822e1c25883e709ae194e73e8a9687eb042c2608abf0dfa1d2c5bb83f51495105e0e384a31672194c30d8d6f07fe105c6b146538fa603046b845878b7a149e29385d88b0729044bd861706422c2c29cc62f0c85149e250853915b20c8458582d922f21c7437b88fb0b0e160c314897b03b614942938a408b0714e456c800706422c2c16c91790e3a1bdc2c18b870e1605cc5178a408b0718fc3e98a412302040c41e85828b3f2bbc32b45398b7a19041b1853909462d6c30a87090e8e167a2bec36704910c862be83210ca30dfc322c4951f0915f6190886d03ca077419085bd05de0d9c1bf881101b1045e08b802287bb185c384432193b60c8454b91cb14810c8652086170df20c844ed913115b2450c520432186ce0bbc26e83f885eb07b4292836901b60bd419042db925a042c53e425d8d1e207a10bc3dd02f5073e3488487010603345c2869b039e085c12e82db20d502b62de80ac880f15f44c741e9880e07a406343b3844e33ac135c0711bc208744c740719bc2276201ec01b005200bc3208071076619142d8806319c6027c32e803d0726434418291cd0106171c1ce8e1504d6433413d914505ae03d45d4911b229a121c33946458c8a1b448d7823a8767190403c80b3219e0eca31dc5350c6d188e31182088c630b7c31840758c661864320807505fe2ec231bc20b164918c610c82bf8ed20afc8a1462f8e421bfc38982908c1f088c307462d95d62cac509894f157205cc78f462595d60dcc55c4623868a07bc4364621924224e441689408c23088c11080308907120c4cd460586da08141af46038b76179a122c5b3048a0d4435e803b14b62e122f6c5ed0c0639141268e0a8c07095c72045eda00638841278fc28bcf3f746f44231848e24b4488892112ce253c4bd8219082208c47c944259672170c59d420d85aa0834212831b070517860328083090a44aa13ac09d04e908a62f0852516ce19041b28f610452079c17a45e1813a2d9a086c3ed0219177e3b382970d25172e30b8e0e8b5f445c39284e509161e146d7422f845e0df2143c2df050d16a62458fca8b4b004c65445a3963206144ad433d85be0a3209ac5bf0c6623cc7b3855708ae0cf409a411787ee045c2b844d59b3a42341ab44b78c0e178425b40d981b209221facb3909d62d6a164c5230a0a0b2425b83f509a9167e59c8b77235a2d6a1a7c5bb0d3a2134067834e8b3b18cc785919705ba0164458458992fa042c5ae458396b6042c4bd457d9376042c48844cb8bbe132a2b3c4eb095e18b42f64563947238fc50f455d9d62031a23dc6f70a4d07ae0f5847a8a7b00bc7b945278cc64602283d0310b063f5a281c1f110d9132e1f684ca89f7024c2328ec8846f2f5c11b44f98c2e19c209bc5bf026d0406177810089ef02d413241b1868606c227acf7519a513ce0098f2089db0794015417f82fe13b461142ab86d60aaa278c6230c422302091c3690686048a08bc607022e3b921e3c1ed0a4a0da41e340f981f2200226ec3430e21136e24a866489af042c6e488de899b28840b989168993147428b44c588ca2b3a174cb8308ca2e52143c2870dce4122167c5bd01620ba41678248897f26ec4e384e913a912ee6398b58891f123c542862d152d123e317863116ed122604989c688f73efc5a8447196f22e442748b5c83ef20dc0fb446d82be0584122446187da2d4a222cb4716b6104458c4069880a01a2221c6131009108e2118b9488570f543a8442989d6256a20bc40507ce105a1efc42b08520f7a215d02b1c6610dc8164429887a10bc71a442395aa098c4ec441f818a419220dc63f1d7d105e2ce85a316a9))))) (q (q (q (ReplayFast.packedGroup 6 0x6241db8eac81770fd415a82b1056e3f1c7dd8fd3010e0f32030c0371f9a01947e4803f1df22b2c0518e0700c23ab4371803f1df203b401b8fcd090e10b422780f71f95028e8478687014a01940948fc880cb01948648e071fa210e42f440659eb601947e780371f9a00fc77c80ef0a1e162c2a18e070d6e44a40a58f251b5e17a2032c065036600fc77c854101e200d41198c271c3d019601f8ef9030206241ca8eac80af10d47e8404781de3d6a01bc0371eee011c3998056806f02ec7e4804707ea33e467d811d1d5a1244391849d1f9611640328e071fa2032c15780bd1fa63a6c1cd8037091a223c5e580a3024102f624885d30f4e02f2090ce07224e44ac0698fc1153e1d52065c0470922127421687231f9602ec7e48089007e3be41fa84a50b523d6c79284e501de032c6d7411d808e02ec0ae811c81ef36bc27280cb8d621cbc54a40bb808e04f424884530259011e01f80cb1d5a02ec02380f702423f242258140824304840c080f707ae125c7ad81b9007e3be40778fcf12d21a841a582168243032c75680bb008e0fd487540f781963ab405d804707ea43ac7e78fcb017600fc77c8f5b01de060402781208177032c7568fcf08ba33e467d8e070176034c0688fc11eee43b47e5843701ee06640cb8b9881ef137c01f8ef9072a082c7e484c309fe1cc2065c0cb01ee3dda065c45d019616ac01f8157024304847e441579f9e050c7928fcb007e3be43bc90910e6103de22e80cb007e3be47e780cd036606242a081d102421b247e491270e6203da065ce07019602ee05d8fcc829f00fc77c81c10b063dda05dc03f1df2381c01a83f5092202ec255842d00e61a0439290011f9e3f2439890ed1f9502ee2488e0722ca3f3c01f8ef9006a3f2421e80730d021c9439880bb1f9505061e88efb213104f62248698825b015c24e8f76823b00fc77c8f5b030e381c06580ef1f920c9c7e787330fde1cf4340834b037205ec286847282233c94030846b1e4a347c234410f87ea0a842344061835e00fc77c80ed00c2062401d808319ee2b2c3549129211e26f43648111021e11e42608fc9009a115420083c3039e19b205ec3f121d5015e7e581c9007e3be47ad80ef030606b402b8e07006a034405e86c90d8e1a14889807302f604743f740bd83923f2c02b8e0701a200fc77c80351eb606b40c1849107ea074429f84ab085a114c039858b1f921a0429587250b522a5202bcf5b092200fc1fa84590956151402b8ead008e02f4875412187a2013422a8dfa823b143423740f78b563f2a02bc03f1df200ec03e848b00ca14fc07781b9030e015c7e785491eee033435d8a7f12d61b1c13d82af222605ec1e5850d068e097c23a812d1f75015e01f8ef901de122c26f811d0a1a11bc7e4804f8e6246344b4404989be13942938fce807f03dc7e584930242424c07b8fcb00ae013c024803f07b232ec3e54121894600fa089c039046503de1fa8049159a3ab420581131e4a16a407b4113809e3f3c02b8fc9085e04f4703873d0d021c9439840f7809e3f3c02b8fc9085e00fc29f84e3152a1cac39c820b0a01015e68f8fcb009e3f3c8648e07086e013c8648e0700920e547568d1f1f96015c7e7873d0d021a1c88b87390226130409080f71e4a3d6c27186b28227013c7e7803f0a7e137c27e404f8226013c0a08a491f9105060a08ead07f2044c027869882830fd40248acc8227013c02481131f9213443ce4113807e15247bb81571c0e03447e584330072105c039404f8a1200fa024ccfb19f200fc0248ead07ea013c1ed40f1a192381a024cf5b029e3ddc0898e0700923f2401f853f0d761b2434291290e7a10b407884b11f9d03c62688aa902820f3c7928fcb01e236ba0a7c0491f92060401f8f5b0ad206d42a48fcf0ffe1aa48898dbf0a1a143c2378fcc822701247e483f502ae115409e814f02d5012602480cb019a161c7034049807e01247e781131e4a055c0c0853f1c0e15247bb83c90d9204ee3428129a3ba3f42089c4150093012479286631eb600fc29f843d0e7a1a1c36586bb02763dda024c04909c63f2c01f84791f9a02ee2518698809305d439587311f9611e48768fcc807f14ec01f8f77032a064c0a78cfb19f22e64349403f9fa2066c756853b030204a47e4866b085a158c7e583c5007e3f3c0ab8e070e7a1e0c340827b0e4a339c7e985d504fe3f0201fc1291f9219ac29d856309ce116c330813d1e4a06bc7e584e3009204a47e483c500ca066c756803f00fa14ec05d80890cd6044c00781f5135e03c47ad41f583ea08540fb822b1f1d158e0c0844d089e3f3c19a8e06801f003c2b1419b833614ee33080bb0f9637a220ac1411f9d02ee20a8ead0cc202ec29d84151d5a066e0278d03134233e467d819a8a7703dc3c3441582520fe47e440bb9e4a3f3420a80bb1f9d1056335842d089a3f2c20a866b089a11a205dcf2509c23c947e6866b085a02ec22784151f9502ee7928fcd0cd610b470380bb03221a0488b86528323381c39e86930ece467475640bb82523f2401c866b085a11e475681911eee3d6c05d8232825319ac2168453088e3f3c7e581291e4a138c8008fcd082b1a8c3958175a11e194a094d0011f9a19ac2238fcb08aa381c2298fcf085a04a41ca8ead09be051a094c66b02763ddc2238fcb1f9a115470384531f9e) (ReplayFast.packedGroup 6 0x43941be820b00d61094078404d9fbe15ca024c4a30b7601b42a585230a4a191c254804b0c32270c0248571080233b4112879d02ca05b4026834506520c741ea404980da128c025854b0a4616ec4e185590ab6155c213856d06fa18dc2f38301009201ac5958b3b08ca3a5c2ea866909be17b2026c80b06fe0f34436404b894601b42dd8619009615cc8ca86010c1217ec02685b71761012e251804b095201e209dc97d12ce24844b784b3125904862e18574821f0b6c4f440f195722cec4d88a130aa61c6a036c54900d9026e0098c1480db16ec25185470bce01b408780f1027617042c682d70046186432485bb07560dbc090809b028644bc5bd4143821232a40a0c10910121fa447f84fb11b504ee2dd85470c32179c087864901e20eac09084a90bb20a5c68c410f8b76186483f81410b8a243c2ec40f1828604ec0f881df03ce16ec32a84a300da128430184a9024218642cc810f04460a5c8978307052617640a3814b0212031c41380f10bbd052e1349025098a2b6a0a3c01304d240948138f6902fe143c42b82c8821f043c302414383e2079c2dd8121028617641c582970c09050e251813b095204842ea85bb0b320f94349413b8b761954251806d028605440a281df076a04840ad86550942128c04d8603013e12a42dd86190276155c78582dd00b2347c10086a70b1e08941f285c10baa209c106912f02123b3c1a684c1028e052c464885300ae21ba0a5cdd509c236220a3c57b0c6e1f2433f825c8277050c0a283b5024216ec09d8d99052e14dc1a2413b8b76128c7688143076a048425085d90b82174416a834502a205140f383b502b6026c1098341040a0bfc09d414382a2077c0f383b50242056c32a84a10946026c30182130b7617f42ff85fb0a2a371c2b8814300b2347c2ec84010b8220441af802906da1574413863501e204ee0a386370c5a004c09d414786a21af42f681471a76061c4b189170c5224c42d08a36828f17b435e83511a7610440c38169002604f20a1c5ff07160a5c5d681e706be0db2036c5d70bce01b205dc0bb146504861059197028e050c09041478a8e12841d284c88287461c30b81f100d6050c2e185530c4e0cc43d990b506de0dcc545825b123e2b3a0a1cb030a6a2bf20a0c6190b76090425085470b3d04f649a8a371239041e4ad8967014a041a09dc62d23121e4c82f82890a6a0b8c5708057156104b637882e482530e1c766411d89ce04743ca8c5d024328ac29a8a32823b0bfc17b84e70e16287408e8511099a14d45198919142e004c29981830eb504764f6853513dd000e8078f691f063fbc7ff80031d85032e1a280ca82230fbc48f410f84063a8207bc26b19a903c611a830081db0e143fb40d18c9e17dc84b40cb801a00fc0b440bd8cbe141a05dc3310ae902964b38411129d028e0f5847080cb1194821405786e61692027c20b16a501260028498808f2c1c5c889d515a618c451c403782d203ec01b403f90760b1201bcaa7201d00d605882cb1f89003600680571f910036030842d006a381c0248f7719f233ec7e882551f1e0034341873d03223ab43498051009d003601f8ef9001a3f3c01a8e07006e3f347e882551f1e0fd44de84791d5a248c0c0804712d10036030844d0019018600680612126006c02b8fc9006e3f341fa8cf919f611e40518eac80c3124c00640579a3e003201ad0c91f9200dc7e6800d089e1b8c333400d80923ddc00681430cb1003601f8ef91e4a03b401b8fcd1f96121401a8fc908f23ab400687ef01ed010e0218a950e561cbc8478689066e05ba006c03f1df203b401b8fcd090a01247bb80d702ba06047ad8fcf036a10bc2718969001a1a8201acf251f9600d475681bd00923ddc0308e0702ba3f3c271803f1df200dc7e6816f0d621cbc02b86a280c300dc7e680610c8a3f3a030c0371f9a01247bb84530a92043c27c8146806b3c9401b8fcd1f9612140248f77007e3be467c8cfb072a3d6c0da80611f824324703803501a601947e78453093a12542c98fd100460302032c43709c601cc006868080c30e54029804f853a1e9a024c1b3006e3f3401f8ef900ca3f240218049009e01842168459089a381c7e580d100e61a142f040a39a060a848758d6d13c5018602480651f9200dc7e684870366020c0518ead014a0184703805f027644aa052c0d103f9028e0328fc9006e0fe2030c04f006e3f343718ead02960442027cfcf00ca3f2401b8fcd007e3be47ad80ef0306143c4b486a50a8501261fa804f00c2381c05180491d023f2a051c44f08b23f2c26f8fce80c30294157803f1df201947e48043006e3f3424380a3017a10b4039868100c202ec7e54061885a00fc77c83f5089a124c7e78fd10ef204247928061018d02f60328fc909ae019403782af007e3f240e483f5017a3f2c24989cb0052031c0308162817b00fc77c8043014a01cc34080371f9a121c20580bb979616bc79280bb1f8217541cd8fd080c300dc7e68841029d013e05280651f92013c703806109ae18da030c03f1df201947e48043006e3f34243842d00e61a0434387250e722a547e5844d1f9e1504686404f807e3be402380611e4a02ec7e0804f1f760af45e7404f80c23c9405d8fc1055e01947e4803f1df2021c2ea8fd305863f1c0e287751f9602f4027814b1f9d02f601f8ef90302)) (q (ReplayFast.packedGroup 6 0x52c0ab8863115a1904088415d98161e043768c0282af055c3f3807f00fa1b04615883082af23f4418815d02ae0044292836902ca23c460587810e26307c4318641070e15942fb87aa82cb000c008415d900e23f4418801102ba058e00188f082bb01f40408c0b18ea208a0abc831002207b4436815710c6004444182d906d201f40408807043207e417b835882af307c38690ab02ae450c4034157802207b4436414b983e20c2008c0110296053e29688d8829700444658535116d050e03f808106a5004631f80110fce148441888fd0286218c60f870f0eca302c0c588f08287004413087e6802320c403f807d0c2e052c40386430e522f9c3618743115a06340a180108297051c09788ac828f01fc03e8be682870f8c0419114828323c460588fc827b00ac0f440678712019a09dc7c1001904e68e182ac8057076401541278cbe1ea208ec6ff1fb1045e30b82990ff2190c16c82130e26435415240ed9dc603b2089c30312b1044630d83a2820f10f408940f38abe03ca07ec633046d03c60558272817b082c59b40af851e136c2ec402d815e0bbc253802c8177005c177836710da0aa45da886880670dfc24a833f0ca221b2016c65109da0bbc1bf813704460c1c40583670b7e1ed478481010f620b4401686df006617241328528815f0bbc40585bf069e3c243288622814b154c7c8409f86860d2204dc20b147101b62dd811680d7087c032c55105f6098c3628f170df607fc3b2887c80c30d9c177835480ab082c56940538912259a028cd83086635e2025c551088500fe16690c30549000e25180030a3a16ec01f86030a2901264c789bb080e246a01fc4b507a500c6085891a801718ec595400380922d1430c80310bf216ec2fd857300921414251857119da013411287d3000601541a285ff07a62ffc7918401079e0f8c109885b09ce05cc05d80651dfa2d2c1988b5c80070124251803100d6008c2fc85ff0b7614141e98bff0bf615cc2b8909f009a10040288ced04261874025806d0c320c0401f85c100162f940308dcf02c6049c1998e7d1db6188402980051ec20a5c00140618092128c01885050b7617ec865403f80d6128c0308049006217e42ff85bb0a0a0f4c5ff85fb0ae2013420083cf0c3a139c01f809b02d101ae2dd80310bf615c402485050946013420085730bf2186403585d90a8a195c14b90cc80d7012428284a30b7600c42fd85730ae2427c026840100a2082c676861d0bfe012c03685c10046084c1128dcf02c604e436e8e75015e188407d8be51d050146036809e8063128c2dd80490a0a01b401885730ae20134676840100a201ac04fcf55219901ae02a83430079014602484a30b7600c42b8857300a201ac89282dd0a0a013420083cf10b60f4c025809f083a196c3b985b1000a16045c3409f8c32183418c834480d7012428284a30b7600c4028885b013e0f4c30c860d0a8a01241a2831b0b7615cc28284a30ae233b402682250046056410986191ec20a7c14b806b08da18a2035c2f709ce001431e87950dee0c2408e40518b7600c42b880490a0a128c026909f19da216c2b9806d0c32014404f80231b9e08940298f61053e0a5c14981270006001431440538a8a0122028c5bb006215c40248505094615cc1e984a3213e012c0368619038e373c0be816301fa1832018c0490a0a128c2dd86010ab601444e180310a4a0cbc112403180a600c202ac5050b76270c30c822506ce1032029c0490c0218643048505094601445d8855705820aec105804902b2040c28285bb0946270c10984e7121a014c7638b4b16ba1114232901a80a701ac2518a13009214142ba8a33143e28ac23283e7082240da018c0490a0a16ec25180511386084c30086190c122ec42ab82c10576156c2ac854d07a6139c025806d00a600c43f0820b00d6123c02a8a130f6a06142d1897d12de029423283e7206d015602a8b191656253c1908a7280ab1ed40c285a3125a259c1f382f90acd014e2ab82c105761824084805509e218f43ca86f7117e042404380530ff60c3c1ae8e930f9901560428897030a1fa2029c0850bca0502028c6090b76014c2bc822301e201441b0877c80a303c402486090ab6014c2dd8579044601542ab8301002a01440e3810722f615142dd855b0aae0c042bc82130946012416082bb0c02012c03686190a7e12840888b9f0baa02f4093894f124a1efc4a640bd830a20d405e806500d502f600280bd027904461ce82bb0b76156c75088210aae0c042bc8213058215342ec83bf0b8217440a682af1ba206dc0888185027600142d986bd0bda04f420783808223155c160814d1ba218dc23685b30d7a17b44a684130701041e025806d0b76041c1d383a902c612a41e685d8820f16ec02486010c321032078c0490c12156c00b80530b7615e411180550c0200540e38ea10c3203c41b6840c81e3012c036835f094212a408886dd2109014e251802300a501964be896f129e02942d0806480a701242ab8059041601ac029855909461414554804b00da082c2ab855b0b760c04123894f0b42041a024c5bb00920134251801b0aae109c036854b0032148c292804b01e2082c8ca8395155205940b68143068a0c9412387ea8287036c1a18301046103c62dd8049009a128c00d8557084e1824036854b0caa0064025822300b2) (q (ReplayFast.packedGroup 6 0x740148169096e02ec75a87570ff2040c10988850af20ff43f088368053004c00b80030b7e00740b480bb1d6a3c8c38b86430eae1c7437f871300120a441b98629022d009601280b9015601d2012c01d005202e40548307004a00540418003002e0c4c05b80b5001a004c0198c970c1217ec01b845b072e12e201bc0b7016a0e5c8bd4033821202240428025010e0fdc1bb87a308a63f948238ecb1fee3dc47c4904d1e22033401d82b903f606e40778104803b00340098307000616fc30c85571e16465c2798633009a0f8c1098037011e164416e844b089217345eb8e11008a00cc00e860b0a3501162df8bd7085a155c11c800304f60604022808502120ddc5b0404583c604d201bc0170b7e0c1c009800d006e18cc2ab82391e16186418d831f00b6127c5eb80570556385c306842b1d9e01142d64057801a13cc001919704263c2c1f185bf0aae013431983070c32015a02dc0370636465c2ab82131e160f8c026863309e6000c30c802300af2e2400ec81702f20ddc00e40378aae0134319823909e6465c78580030c32022c16e80230f8200dc5c48057201e0cac1cb80b5102d015e7178b890c4a197c81488d1203e400421b8e9521f100de0be808b0c66155c30c810901fa142c07c8133102e2e22006c00d0446005c009834504160c1c001839301f6403c5c48109101e180c28d400d802e004c1a2820b060e465c442823f0ab200340b4839301f600dc80782430afe404200ec833115e3bf43f44013802e16fc0098573192e007402b805b05ba17fc3198345053601da02dc0130b7e15cc1b1805b015e0d6a02dc01700b600744cb841f00eb000c255405b80260bfc1ae85bf015e15ca02bc363060e015c11f82ff09a9015e2df804d192e0d8c18380571a260b341ab805b079e0e0a02bc5bf009a325c1838bf500e900760098c9707e616fc02685731f360d8c1838017003a015c30784f7059e16b46f3839880af007400980030d3a015a00ec0130b7e15cc1b18c9707e6013400b801d0d5e1ec484b829504da355c2d640138c1239d400b8095083e181c7cd80810a36004a040c3630c1242c4303802302261ec2009c619225e0d8c30490b10006004c1a78528802718642ab8095002e107c89780b306de15647cd80030b7e109c06584e70a16133c784919505b203fc10980af010220a45c48719017e004c196915f1609032e06180170166000c0f98619225e107c2ac86090b7e12542ec80ff022a047c29440958c12155c2fd86410c3246fc2ab83630c120b4c85880170b7e1764178809507de082c06540bb8c4e026c4908a0313e604843c440818baa16fc04080031e1102061a78bd70ef5015e30c8529225d00ce00180170b82084c01980130c3e015c0408a370a5a015202bc09b0a5a27ec02b89ee8067000c5c4402d84923b6c00c90eb0271005e04f85bf0c320d9c016837f05a20bbc00b8023026e0a5436f8657092a0f9400180f3101609ec01985290d9a12ac78584c1019e134c071861101d60912016c143002f202c2df87b1094e0c1c1bf8495002e0684080802d079a3e142ab845f070606ac6b2402d892a03cc1b385bf0c3202ec2cf401786fe125440587b1002e0c1c25380f305de0d9c00185bf05a2051c09e8385033a00b20a3c2d10006186487586df0cae14a45eb85d081e70bbc1b3880b0b7e0aac0a382cf01e61ec425385ad060e0dfc25e8249070e06740a540f386920d0c0a383af06fe16fc155812f0006053c8cb80db02961b8c30384bd0aee1b74079414f86fe04bc40585bf04460884407814b0aae216c28d414b828e146c2488f84828f202c0a387b10c0612f428d414784120d0c2df82ef0006188c7844143800616fc0304141841605a2098c20b15e9046684385eb1955044604d8b9113aa0afc02a40ff8d2e05dc2bc40f98c3203e2079c7a313a500460088736814f0044339408b8aae3d5c319808b0026465c22b817d0212029c2ab83f307f61e6c5ff856f01e612b430c881701fe14245c440a78842022c08486330c32155c224919708ae05f41f983fb0f362ffc07f85e30262029c19c82d71ffa07142aa408b8aae3fa42ab8111011e407c08c842d0af61f0471784951e1645948128cfd0e5e1a2404580850e7a3b0a045c111203e10b42bd8119092a3c2c8b2902519fa1cac84783fb07e6155c0798d5d0c32178c04588428223155c08841198aae36c4088c4471ead03fe07f84d881170c4407580ff1e621b847b44083927e08f2040c6390f2a1bdc3628933157a042c2cb407f8fda022c1408fa480fb08a466e407b9242024c4c740118416004202ec6130c85004602e87e7002221e403d88e917f61afc3b286c30106020408888fc80f7000c478861300ba1f9c040883100f643d4403407b906201ec456861b0232236428e807f010244bc1a9886280f701743f381471061017602e807b0dca1d4c001814080f701ec403805d002221e403e8003107e23c208cc535118d0176474814f1062185c1538157108e050c431814b100e004443c8211023201720a1c1431061052e418827b02960274431414b80fe02040a541579062055c403807b80f601fc041808111fa3a9c478851311b22d940dd4157802221e40e6886306e21a520a5c219182104462dc85dd0c85004600881630dd623f40088c0b0f021dfc389815d100e) (ReplayFast.packedGroup 6 0x2d62037ca3f15aa0e7404c869513b20bec28e863f0d9e072402c89770946152c2db84e716b201a4103405b8c5216f402d406b87d2002a033c20b15f90006000822e80bf00042b2405d8002090202dc0010835016600087d280af000442840518002273a022c00113c5010e000840c8083000483f40398002195a01bd1a510720b3411d8225016215f201ad17904fa2fe2019c33b05c210d42208e2a805f110c08e805c802b0fa400a401b86e60f7a002c0050006082c5c1820b14660014008c011002b128c00540118b4e1142007c3eb0015001e000912e800b00141058b80800b082c8e240018002003c002864b0c9e05540b081490c9a0ec46ca849b18e100060078005000e186400085ef02b60584326854b0f82082c2f9861b089e165400a81690b360112003c001001e116400880010416003c30c861b000e006c017844b19d635e42618b69143d00be008801b005e039200dcd95000f001c00d8d4104a633a200dc01101ca006c017c1030002001400781490082128c3e3401b8002113c00740159a1236542f985ef1b02165400d4011800a003c003864d0c9e192c0aa8c21185a094c1d84001801e001c327864b002209bc00040119f6e003a000c00f0dc6003c002815502c20044005820b0c9a193c30d81a9002a00040178ca317de33a40c4842901c900be105861904d500060038c21185a0a0c00040158016186c4dd8407187e13ac4e34011800a056c0074005801e001400884591ab6001c697800f1ab200d4126813b19a900466ad80050016186c0088d51086a0052008c0050016186c0088d4f087600562858d588023003c30c861b0f5d001630c861b0946002c6ad83ff1a9e0014202400f8022186430d83ff0022003c00a800b087e10cc003864b005e17646c1824b04a2342c0eb8cea805f001c6a24015800e34dc12b8d78802300bc007801108a61134216814d02b200cc12b864d0c9e192c6c18d7918e200541d84033800e34dc69c8c5b185a005624584e50085004600880330946003c22d8007002a00d4668825719d500ce0078007006d00460078007088e00cc008805106de001c32585d90b82128c30c861b00723654638804509c20fb46548b468073001c32585d90bea127c25184a70c9a042407a85172132095c62d8d41195a321c69e84e10a820e82008c00f000e004469982571add00460038447001e014400781bf094610b402f80070c32186c01c80571b2a351402280d3056a0fb4039804f0d0214c400840578066128c00386190c36015c62d8d4109c201141f6820b168d015e12b800e8067003c01784a70946001c32585d9006600bc02b81451985015e0078007005e095c0a28cac8067111c003803300a33e8c12b8d368067001c01980379a82095c6ca4033800e1934327861b0c9615040838335009e026c343810b0d9600dc09f8c2d073e0ec46198109079900be00780071a5e095c6ad400f8c9a186c0288ba700662f5427080e5174a003c277802f0a95003e0728ba50c32186c2518045001e2f040a88baf0a822594027403380a22e9c0de8033085a11342298bcd179213942458a950e56423c0b787dd174900ce30d850b0066186c30c83ff179201a400584e70816187c00284088067186430d84a300160ffc0198bd880a32f04326861b029a051409f8bd5175e152c5d2854101ca013c26f84c309de2f342238bc8806f06cc0ea402f82a22f02013c0e70bb5006e2c08168802b016430c861b1f59001e2ea8015004e002c30c800701822f64070817700f235e400d84271b0610bc3e78d94800f005401386190ffa00bc5ec8005000e089c1358bb2805f03847404015806e005401385f30bde272c7688493005e001c2ea8591058e1b44701820b00ad00de013800b0c32186c1ff806f00a200ce0198ad7179900ce21884391791009e01980158c9e17dc8588085002a021c0138e23236a02341a18015010e009c0428e23041600da022c267097500d630c861b001e1f1c10e826716e900ce074820b0066019c105803505b218642f985ef0bee001c2518045044e09ac3ef8ce100d6030c02b80750b2a1ad402d80ed022101d632581690cf61b52035c06705d616b2033c20b006a0bf4019800706f22e6c6bf87fd0e7605a2019c0070065015e3278343006e0bb4173806703ba0eea01ac20b006a128c02287df00ae016e30c80070c3614bc5ba8a2b168e131c4e340578c32001c135861b0136013c5c68b9108c242b2022c619000e09ac11384a305d6027413a8ccd08462cc401b83ad0686336479c848300d63ad201ac0e9008a0bf42f985ef018e35fc01a8619015214f4003826b00660324664824f1765011617e80c50ee900ee1058b88806f186411380f6806718641d9402984360cf2012c62f00b9002e105800b142600944d88029006602f410f8037013a00ec03483ff008a01f40684045939e079c25489a28077186c12c8748806f00944d88033017a087c43b4033804600a60148a73004a185c37c82f912ae26c2014c94f0c2e00944d8821900522bac43b8025136209c46694029804a26c410c894f0c2e0cf2012ca13004a00a40118875017900a6012894f15720bec30b8e890c862c64317812f15d500961308013017a185c4a787090e8e04343f88b18803b1fb403f88251d7100360018013002e003418385bf004a)))) (q (q (ReplayFast.packedGroup 6 0x5c02f80ff020a089c00583ff00d215ac7d8876d0ede0d0c3a186ff020e2c8c743808c814f032410c80bc813f149408181ed10a9024602b80788097012c003407b80be087401f80fe80e7087401740718006017c01f807b094601ac422406383963fea005c5a70015001628b800480c31464002405d8a36001202dc5210009015e28f8004808b18fc002403f807e010e00b80cf019a0dcc02285c10b7a010c5748051000a010402e907305b21062028c53501c9011600b80cf00862ba401f80cd06e63cb43d940438006010604d852f01c900fe003801300be2ba42a887150eca010412d803f21fa001201fc017007e004c02f80070082096c42c8ae9011a033c2de836300ba026c0e581268083000438f403f80023e6c048800506c619042de80450a5a026a01ec05f0a9e03fc1f0403b8136015441587f880670bec17c80b080030d8c0198001212e182c7cd851a8003000401d402b8056013a01cc521007500ce009803305b200041b7801715d241cc04b4033800e096c009805f0066001442c8ea70b82117409285188067004c02f8007005b096c725402b826244844a840018b7a0d8c3208001002e00ac1c781c5068a128c0218166805716f41b18051059e005c1cc82ff0f55009e2cd814080030004013801703920dbc0098ae90f52033a000c001004e440c16c836f0056005c14c8096804f00040e180172345000601680170726009c18c8323007200cc0ad803d0b7a039c25184a10a92176c00582490c92106400084030b1900b60138363005a00fc6d48151034e1634092402d80820e34016802706c636a401e81c30b0a01fc0ad815f0b5a124c00583ff06f9010600b8345004d00fe01681c3002e42ea01ec0030073070c00b8038804f070c00b80270073039c0f9803386d636a42c68480805b19040154027805a037c25184a1004e166415180ad01ad00b62de84a3094215242ec800b0b1a3d04019402b8b7a0d8c02040178b7a0d9c00b807110160bbc1bf90f1094212a416880c703c204a40164017803e005c015806900be0bbc2de80070aa20dfc0308f090b82096c06e85b510be036a00fc09f025e0d9c01c8523003e015c003802b0a0600f4002836705de0e742de827b221a0c1401f86e308ee05f42e385b10cba0ebc159806308ce45341c880a6807300e401580a3060a433c255403990da00ac0f782ef0b7a3c22015c37f00b60d9c17785bd093e3e14436802b0cca0362015c36700e600e4015819910223b7a02dc4a30166016c01d40b38b7a129c1bf85cf1016127c06382ef06ce00b40ee812881471fc401d409781c214bc03340878a5e038203fcdeb00750046006836b00fd001e00380c10009001e6f58087016e00445ab8615012e190c06280d1018200142ba862f0166001c5ab809701f6028c08c4087812e15d410c8086812f0044062809701860dd407e80b716ae18544ba409781fa02dc5ab86150022031404b80b3031e067a04bc011012e031207ec0c1000a18fc02c80fc80df072c03740c18a6a030202fc20b00bd016e105805a821b082c25f400d8416003203dc20b00f504261058eb4820f082c08740538416014a023c20b008d01261058048820b082c203410184160b6a07fc20b04d503f61058f3881f7082c2c440f9841618a2004c20b001103de105911e81eb082c86040f3841639ba078c20b100503be105911881db082c43d40eb84162a12074c20b158d03961058a2a81c7082c55540e184162c1a06ac20b12e5034e105891081a3082c4be40cf8416280a066c20b13e5032e10589e88193082c50f40c584162c32061c20b153103061058b78817f082c53e40bd841626ea05dc20b13a902e610589a4816f082c4ee40b584162a42059c20b15b502c61058a54815f082c56040ab84162192054c20b128102661058938812b082c4e3408f8416263a046c20b1241022e10589668023082c0089186810f082c5ae86ab12f9001e28e80068023082c043808b0aea25f45ae8011002e3d3402f408b8416016c0084087825e0046105857513ba021c02f821f00221fe456d40878416000c79c40118416021c5c880030416017c2ba808700222e42043c20b13ba14fc04e897d010e334c12d85750c2e086451e40878aea082c54c820b23962772042c20b00060fb402f408396ca0012040c4b5000901fe657806c80fb040c142800480f3145400240779bd60012039c3690c8218fc323800505de079409183bd07820c148a781a302aa1dca038c56102e2005c0388069841601a2038c01702e215841ff805905ea1b8c2f8405f80be0c32037c12b18cd017e79e806f1612158402f897709462d640348031147d01be0378f3c80bf01c402f806f1611017e02f807180b601c404e8ad480b7060402d405f947e0e7402f807713b22a4c8ad86fd0e9601ca02fc525000e2b541ce8077152628fc17c827b03da0da4292853f0302017c43682ef00b60dbc23982e90c5611ec69f8cbf0e06035418b8315035e0acc09681d280ef2c2403c8b0903da01dc0d88ad480f307b41a18f5480e328fc03887f880ef0d1c1b483c705e6137407840758c2e1e92039c56109462d6400591ad16e901be51f8ae90a3a01bc00389d900e20b7c48a833d15260a1c4bb406f8c7e28fc1ce8ad501320bec34a89d900de1c7437b8059061625dc081810b107a) (ReplayFast.packedGroup 5 0x132c02f400f8006002404f896500bd0036001807b0012027c02f80c9000e238425180688013003c020800d001e00a400d80091e461e948aa8d930e3a0bec3fc802b006a02f2015c7f91e461ca43a587a522aa364c38e82fb00563ca401a810c805700d404a4029801e00a401c806f021100a600d800d001e002479180490052013c0318950805300c402e80d48037003c00d80010211006e00d80c10019006e000800f001a3c8c05780f7003600aa007c00d1e4600a4064800f017a0004057801b0185003e01480c90006017c004800e80533c8c0308009000601cc02f400d8052038c0678f230c861bfc0068db700bd003679180290c861bfc07180cf01da450c05c80670a6a0032014c0cf026200240008067095e00a4001846301c100a605c805f001f087c0174009801e002405c8001019e04c4791803b0f49002600780cf0262002401c806f01c61cb48a14009801e033c13d81311e460024394874b00ce332c070800301fe172a007c029007201bc00780af01920bec1b9801b02a602f2007c029007201bc791800f019a010c1b98975011d003e014803900de003c03a803b8ea616f41f183ed00be3c2c2bc81410fb6001c07980ab014a0032007c029007201bc02a804700be003c251803a808f00e40378003008d01be1b2808280ab14fc04e83e300aa1fe429780e880ab084c8ca80fe80530f8c79180550052021404d808d00de0316297809480df01bc02e408d811a018c0474085810a00a204dc09b01aa02ec26386ab00be084c8ca402980aa3c8c05e895100c6013c001805f1e4600a202acf23000200fc02a80af018714e44a8405580023c8c01f80550e121d1c0608059199603a2060c03f0eae00fc2de80c080ab0004791803f0b7a01543ab80c182160dcc05bc0f9022d015602c80550e12000c855805f043a0c3a053c21b009500a605e813100522542041c6411ec20012006c00d010606ea037c10b00dd00b605387f88027469c075400180024364009802c80bb14bc045402d9f360172009c0070002004c02f8363005a0d6a059c90501e241c2058ccdb028102268e580bc80e308b4107827680c300fc047800300be01c42928007239239fc22e806080b3026408580ae8073149401c4005800a0272028c08900f1006610f8050800b149402c80b10032182c00240198a4a0d941ac90e5003243bc0d281db0f5502c602f800701620d94232805107ba087c75390ab0612096c17b90968163027402c80070006017c07f90890e4e02f204ec09d00b3190402c801300be001c2a880ef00b6184c1b2800106b2182c03c845d1bd902b608d8278813f128c2b0809f0006)) (q (ReplayFast.packedGroup 4 0x2112003c0090146001c00b8ae9005201040198f58800f005c004801f01fe008400680290c66007416c84f5000e2ba4146906b04c6026200ec00d002e002400f8227004200a431983430142007464a80708043002400f801701fe017c0038551013a2ba4014802101ea31e438a804b08f20a2a010c0650211005e00685bb0012007c8cb8be90b3a008c7858557009a00dc16e86750bfa17348b280ef0121004e03b8008801b0034004800300fd003e0408090801b050402f80270012007c01e40098012005c0068013013a0084007802d015d003e010800d00260274004800f002e0d0c019802b008a016c0c5800700be03fc89f402b80420034009809d001e00241a180331e46005c38490ab0612084c07f8fe90a9a02ca010c009001e00841a180ca80430034009809d019a03240048017011e0dec00340138012003c01783430012005c01580130042032404480be8027004c072402189d20082015c00d0012005c05d802b016900be0048017001e04141a18107005700348e58040801f0034020800d001e08640048029802e006e06280ba801f006c00480171e461c2438b87150b9642ac3db8765001e04148ad895706c2040417b8c95000e18cc058401b801a02743fc8108801f1fe402c400d800e0034001807b0012027c00780e5095e) (q (ReplayFast.packedGroup 3 0x16000800301dd000600985350002002c002801300be025407480e500321fe2005c0130a6a002c000805f0c26190c376809500a620fa000c03f0002005400980170a6a003c07440178002002c009853500390056004801700fd003e005805f004a003c2de80b68017007c2518007019e017c03580150002002c0714015800e02e402f801f002a029a00fc007012d00761b980e8801701ec00583b8802f02b4004400f802e001c02f861300121c543a0801d00ce02a429a852f0126038400a800f08ba11fa00ec05f0c2625d200bc00700be184c00480b901a61ea489081c90b6e02ea003c0090ac2001a006c52f00a6) (ReplayFast.packedGroup 2 0x6000400880088007001c00280670002000c04340058002000c02080050016185c004808100ae1c543a0801b001a0354049847d08ba01e2006c6430d860024297800d00a6022c1f1807d1f29002e002800900ae0204028806d0001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33145 : (runProg 6 (evenMask 217) (s33145,get4 s33145 0) p33145).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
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
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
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
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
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
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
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
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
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
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h46 h47 h54 h63 h64 h76 h77 h84 h90 h102 h104 h107 h116 h117 h120 h124 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u40 := (R u104 Z2030 104)
  have u111 := (R u47 Z2401 47)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s33145 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4236,Z7714,(R u1 Z4 1)⟩,⟨(R u65 Z840 65),(R (R Z5348 u90 90) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1760 u102 102),Z6066,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u121 Z2958 121),Z6805,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4482,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,(R Z5474 u107 107),Z1082,Z1082⟩,⟨(R (R (R (R u38 Z1950 38) u40 40) u46 46) u54 54),(R Z6244 u77 77),(R (R (R (R u38 Z1950 38) u40 40) u46 46) u54 54),(R (R (R (R u38 Z1950 38) u40 40) u46 46) u54 54)⟩,⟨Z3351,(R (R Z6922 u28 28) u77 77),Z3351,Z3351⟩⟩,⟨⟨(R Z436 u77 77),(R Z4921 u90 90),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R u121 Z1276 121),(R Z5628 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2267 u12 12),Z6422,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3572,Z7121,Z3572,Z3572⟩⟩,⟨⟨Z652,(R Z5196 u90 90),Z652,Z652⟩,⟨Z1574,(R Z5821 u124 124),Z1574,Z1574⟩,⟨Z2623,Z6638,Z2623,Z2623⟩,⟨Z3809,(R Z7446 u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4284 u90 90),(R Z7753 u28 28),(R u65 Z26 65)⟩,⟨Z897,(R (R Z5382 u90 90) u107 107),Z897,Z897⟩,⟨Z1797,Z6114,Z1797,Z1797⟩,⟨(R u57 Z3020 57),Z6832,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z297 u102 102),Z4564,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1121,Z5513,Z1121,Z1121⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z6292 u77 77),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨Z3412,Z6947,Z3412,Z3412⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4950 u90 90) u124 124),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1373,(R Z5675 u107 107),Z1373,Z1373⟩,⟨(R u126 Z2384 126),Z6470,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3619,Z7202,Z3619,Z3619⟩⟩,⟨⟨(R Z700 u77 77),(R Z5238 u107 107),(R Z700 u77 77),(R Z700 u77 77)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5954,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u20 Z2676 20),Z6714,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3866,Z7506,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4342,(R Z7817 u116 116),(R u1 Z43 1)⟩,⟨(R Z968 u84 84),(R (R Z5410 u90 90) u124 124),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1838,(R Z6162 u116 116),Z1838,Z1838⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6863,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4604 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1148 7),(R Z5549 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2136,Z6334,Z2136,Z2136⟩,⟨Z3456,(R Z6997 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u76 Z576 76),(R Z4989 u124 124),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1393,(R Z5755 u107 107),Z1393,Z1393⟩,⟨(R u47 Z2461 47),Z6518,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3675,(R Z7293 u77 77),Z3675,Z3675⟩⟩,⟨⟨(R u71 Z736 71),(R Z5279 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1658 u128 128),(R Z5990 u28 28),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2825,Z6741,Z2825,Z2825⟩,⟨Z3935,(R Z7578 u28 28),Z3935,Z3935⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4408 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1028,Z5438,Z1028,Z1028⟩,⟨(R u38 Z1876 38),(R Z6196 u28 28),(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6892,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z4655,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1196,Z5590,Z1196,Z1196⟩,⟨(R u47 Z2196 47),Z6374,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3524,(R Z7067 u77 77),Z3524,Z3524⟩⟩,⟨⟨(R u76 Z592 76),(R Z5023 u107 107),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u126 Z1530 126),(R Z5790 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2576,(R Z6568 u28 28),Z2576,Z2576⟩,⟨Z3762,(R (R Z7341 u77 77) u116 116),Z3762,Z3762⟩⟩,⟨⟨Z794,(R (R Z5318 u90 90) u107 107),Z794,Z794⟩,⟨Z1706,Z6030,Z1706,Z1706⟩,⟨(R u57 Z2939 57),(R (R Z6777 u77 77) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4104,(R Z7621 u116 116),Z4104,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4248 u124 124),(R Z7734 u28 28),(R u1 Z14 1)⟩,⟨(R u65 Z849 65),(R Z5355 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1764 u102 102),Z6078,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u121 Z2962 121),Z6810,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4490,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5484 u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),(R Z6252 u77 77),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3359,(R Z6926 u77 77),Z3359,Z3359⟩⟩,⟨⟨Z458,Z4929,Z458,Z458⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5641 u124 124),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u76 Z2286 76),Z6434,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3589,Z7148,Z3589,Z3589⟩⟩,⟨⟨Z663,(R Z5201 u90 90),Z663,Z663⟩,⟨Z1584,(R (R Z5833 u117 117) u124 124),Z1584,Z1584⟩,⟨Z2652,Z6652,Z2652,Z2652⟩,⟨Z3833,(R Z7484 u116 116),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4292 u90 90),(R (R Z7768 u28 28) u116 116),(R u65 Z30 65)⟩,⟨(R Z913 u84 84),(R (R (R Z5386 u90 90) u107 107) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1816 u107 107),Z6122,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6840 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4576 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1126,(R Z5517 u117 117),Z1126,Z1126⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6300,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨Z3424,Z6959,Z3424,Z3424⟩⟩,⟨⟨(R Z515 u12 12),(R Z4957 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1377,Z5681,Z1377,Z1377⟩,⟨(R Z2396 u102 102),(R Z6486 u116 116),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3645,(R Z7228 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z704,Z5250,Z704,Z704⟩,⟨Z1634,Z5964,Z1634,Z1634⟩,⟨(R u20 Z2686 20),Z6719,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3875,Z7515,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4364 u124 124),Z7829,(R u65 Z63 65)⟩,⟨(R u20 Z974 20),(R Z5422 u107 107),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1846,(R Z6170 u77 77),Z1846,Z1846⟩,⟨(R u126 Z3199 126),(R Z6872 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z334,(R (R Z4616 u107 107) u124 124),Z334,Z334⟩,⟨(R u71 Z1163 71),Z5559,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2160,Z6350,Z2160,Z2160⟩,⟨Z3471,(R Z7025 u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u76 Z580 76),Z4995,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1461,Z5761,Z1461,Z1461⟩,⟨(R u104 Z2498 104),Z6532,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3712,(R Z7298 u77 77),Z3712,Z3712⟩⟩,⟨⟨Z758,Z5285,Z758,Z758⟩,⟨(R u1 Z1672 1),Z5998,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 Z2842 63),Z6750,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨(R Z4060 u90 90),(R Z7589 u28 28),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4424,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1047,(R Z5445 u107 107),Z1047,Z1047⟩,⟨Z1888,Z6206,Z1888,Z1888⟩,⟨Z3320,Z6897,Z3320,Z3320⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4667 u124 124),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u120 Z1212 120),(R Z5594 u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2243,Z6386,Z2243,Z2243⟩,⟨Z3531,(R Z7072 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u76 Z596 76),Z5029,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u126 Z1542 126),(R Z5796 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2585 u54 54),Z6580,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3778,(R (R (R Z7360 u28 28) u77 77) u116 116),Z3778,Z3778⟩⟩,⟨⟨Z798,(R (R Z5325 u90 90) u124 124),Z798,Z798⟩,⟨(R u38 Z1724 38),(R Z6040 u77 77),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u57 Z2946 57),Z6785,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4116 u124 124),(R Z7633 u28 28),(R Z4116 u124 124),(R Z4116 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4266 u90 90),(R Z7740 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),(R (R Z5359 u90 90) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1773,(R Z6096 u116 116),Z1773,Z1773⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6816 u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u38 Z266 38),(R Z4498 u117 117),(R u38 Z266 38),(R u38 Z266 38)⟩,⟨Z1105,(R Z5492 u124 124),Z1105,Z1105⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6262 u77 77),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3376,Z6934,Z3376,Z3376⟩⟩,⟨⟨(R Z462 u12 12),(R Z4935 u124 124),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1341,Z5665,Z1341,Z1341⟩,⟨Z2313,Z6448,Z2313,Z2313⟩,⟨Z3595,(R Z7168 u116 116),Z3595,Z3595⟩⟩,⟨⟨Z689,Z5210,Z689,Z689⟩,⟨Z1600,(R (R Z5848 u117 117) u124 124),Z1600,Z1600⟩,⟨(R Z2661 u116 116),Z6670,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3854,Z7492,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4307 u90 90) u124 124),(R Z7780 u116 116),(R u65 Z34 65)⟩,⟨(R u20 Z926 20),(R (R Z5393 u90 90) u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1821,(R Z6130 u28 28),Z1821,Z1821⟩,⟨(R u57 Z3034 57),(R Z6847 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4590 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),Z5524,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),(R Z6310 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3430,(R Z6969 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u76 Z520 76),(R Z4970 u107 107),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1384,(R Z5691 u124 124),Z1384,Z1384⟩,⟨(R u63 (R u47 Z2409 47) 63),(R Z6496 u28 28),(R u63 (R u47 Z2409 47) 63),(R u63 (R u47 Z2409 47) 63)⟩,⟨Z3653,(R (R Z7255 u28 28) u116 116),Z3653,Z3653⟩⟩,⟨⟨(R u7 Z713 7),(R Z5256 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1640,Z5972,Z1640,Z1640⟩,⟨Z2738,Z6725,Z2738,Z2738⟩,⟨Z3879,(R Z7523 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4386 u107 107),(R Z7842 u116 116),(R u65 Z67 65)⟩,⟨(R u20 Z982 20),Z5426,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1853,Z6178,Z1853,Z1853⟩,⟨(R u126 Z3207 126),Z6884,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4630,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),Z5566,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2177,Z6358,Z2177,Z2177⟩,⟨Z3501,(R Z7055 u77 77),Z3501,Z3501⟩⟩,⟨⟨(R u76 Z584 76),(R Z5012 u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5770 u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u57 Z2512 57),(R Z6542 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3729,(R Z7303 u77 77),Z3729,Z3729⟩⟩,⟨⟨(R Z780 u12 12),Z5292,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1692 65),Z6006,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6757,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z4074,(R (R Z7595 u28 28) u116 116),Z4074,Z4074⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4442,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1070,Z5449,Z1070,Z1070⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z6226 u116 116),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨Z3325,Z6903,Z3325,Z3325⟩⟩,⟨⟨(R u1 Z398 1),(R Z4687 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u120 Z1224 120),Z5610,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2248,Z6400,Z2248,Z2248⟩,⟨Z3548,Z7076,Z3548,Z3548⟩⟩,⟨⟨Z606,Z5036,Z606,Z606⟩,⟨Z1554,(R Z5802 u107 107),Z1554,Z1554⟩,⟨(R Z2607 u116 116),(R Z6596 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3787,(R (R Z7393 u77 77) u116 116),Z3787,Z3787⟩⟩,⟨⟨(R u76 Z803 76),(R Z5334 u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1740,Z6048,Z1740,Z1740⟩,⟨(R u121 Z2950 121),Z6793,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4204,Z7654,Z4204,Z4204⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4278 u90 90) u107 107),(R Z7747 u28 28),(R u65 Z22 65)⟩,⟨(R u20 Z875 20),(R Z5375 u90 90),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1789,(R Z6106 u77 77),Z1789,Z1789⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6823,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z290,(R Z4554 u107 107),Z290,Z290⟩,⟨Z1114,(R (R Z5504 u117 117) u124 124),Z1114,Z1114⟩,⟨(R u71 Z2019 71),(R Z6278 u77 77),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3385,Z6939,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z477 76),(R Z4944 u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1368,(R Z5670 u124 124),Z1368,Z1368⟩,⟨(R (R Z2345 u77 77) u111 111),Z6460,(R (R Z2345 u77 77) u111 111),(R (R Z2345 u77 77) u111 111)⟩,⟨Z3613,(R Z7179 u77 77),Z3613,Z3613⟩⟩,⟨⟨Z693,Z5216,Z693,Z693⟩,⟨(R Z1604 u127 127),Z5886,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2665,Z6700,Z2665,Z2665⟩,⟨Z3861,Z7500,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4332,Z7799,(R u1 Z39 1)⟩,⟨Z961,(R (R Z5401 u90 90) u124 124),Z961,Z961⟩,⟨Z1828,Z6142,Z1828,Z1828⟩,⟨(R (R Z3093 u28 28) u64 64),Z6856,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4596 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1141 7),(R Z5530 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),Z6318,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3446,(R Z6982 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R Z545 u107 107),(R Z4977 u124 124),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1389,(R Z5700 u124 124),Z1389,Z1389⟩,⟨(R u63 (R u47 Z2417 47) 63),Z6506,(R u63 (R u47 Z2417 47) 63),(R u63 (R u47 Z2417 47) 63)⟩,⟨Z3663,(R Z7270 u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u47 (R u7 Z720 7) 47),(R Z5273 u117 117),(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨(R Z1654 u128 128),Z5980,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6733,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3883,(R Z7566 u116 116),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4394,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u20 Z996 20) u28 28),Z5433,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u104 Z1862 104),Z6188,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u63 (R u47 Z3228 47) 63),Z6888,(R u63 (R u47 Z3228 47) 63),(R u63 (R u47 Z3228 47) 63)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4643 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,(R Z5579 u124 124),Z1182,Z1182⟩,⟨Z2186,Z6366,Z2186,Z2186⟩,⟨Z3517,(R Z7060 u77 77),Z3517,Z3517⟩⟩,⟨⟨(R u76 Z588 76),(R Z5017 u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1496 u77 77),(R Z5777 u124 124),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R u121 Z2541 121),(R Z6554 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3739,(R Z7320 u77 77),Z3739,Z3739⟩⟩,⟨⟨Z787,(R Z5301 u124 124),Z787,Z787⟩,⟨(R u65 Z1700 65),(R Z6022 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z6767 u77 77),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨(R Z4088 u107 107),Z7612,(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4463 u124 124),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1075 u117 117),Z5468,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u38 Z1931 38),(R Z6236 u77 77),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z3333,(R Z6918 u77 77),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z421 65),(R Z4703 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),(R Z5618 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2256,(R Z6410 u28 28),Z2256,Z2256⟩,⟨Z3566,(R Z7097 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z620,(R Z5047 u117 117),Z620,Z620⟩,⟨Z1564,(R (R (R Z5812 u107 107) u117 117) u124 124),Z1564,Z1564⟩,⟨(R Z2612 u116 116),(R Z6622 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3803,Z7416,Z3803,Z3803⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5343 u90 90) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1753,Z6056,Z1753,Z1753⟩,⟨(R u121 Z2954 121),Z6797,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4224,(R Z7688 u28 28),Z4224,Z4224⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4239 u117 117),(R Z7716 u116 116),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R (R Z5350 u90 90) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1761 u102 102),Z6068,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 Z2959 121),Z6806,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4484,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R (R Z5477 u107 107) u117 117),Z1088,Z1088⟩,⟨Z1977,(R Z6246 u77 77),Z1977,Z1977⟩,⟨Z3352,(R Z6923 u77 77),Z3352,Z3352⟩⟩,⟨⟨Z440,Z4923,Z440,Z440⟩,⟨(R u121 Z1277 121),(R Z5630 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2279,Z6424,Z2279,Z2279⟩,⟨Z3574,Z7124,Z3574,Z3574⟩⟩,⟨⟨Z653,(R Z5198 u90 90),Z653,Z653⟩,⟨Z1580,(R Z5826 u124 124),Z1580,Z1580⟩,⟨Z2632,(R Z6646 u116 116),Z2632,Z2632⟩,⟨Z3823,(R (R Z7451 u28 28) u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4287 u90 90),(R Z7755 u28 28),(R u65 Z27 65)⟩,⟨Z909,(R (R Z5383 u90 90) u107 107),Z909,Z909⟩,⟨(R Z1813 u107 107),Z6116,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u57 Z3021 57),Z6833,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4566,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1123,Z5514,Z1123,Z1123⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6294,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨Z3413,(R Z6949 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z493,Z4953,Z493,Z493⟩,⟨Z1374,(R (R Z5676 u107 107) u117 117),Z1374,Z1374⟩,⟨(R u126 Z2386 126),Z6472,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3620,Z7203,Z3620,Z3620⟩⟩,⟨⟨(R Z701 u77 77),Z5239,(R Z701 u77 77),(R Z701 u77 77)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5956,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2680,(R Z6715 u77 77),Z2680,Z2680⟩,⟨Z3868,(R Z7510 u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4344,(R Z7821 u116 116),(R u1 Z44 1)⟩,⟨Z969,(R (R (R Z5413 u90 90) u117 117) u124 124),Z969,Z969⟩,⟨(R Z1839 u40 40),(R Z6164 u116 116),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z6865,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4608 u107 107) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1149 7),(R Z5551 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2151,(R Z6342 u116 116),Z2151,Z2151⟩,⟨Z3458,(R (R Z6999 u28 28) u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u76 Z577 76),Z4992,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u76 Z1426 76),(R Z5756 u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6520,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3677,(R Z7294 u77 77),Z3677,Z3677⟩⟩,⟨⟨(R u71 Z739 71),(R Z5280 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1659,(R Z5992 u28 28),Z1659,Z1659⟩,⟨(R u63 Z2836 63),Z6744,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨(R Z3939 u107 107),Z7581,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4415 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1032,(R Z5439 u117 117),Z1032,Z1032⟩,⟨(R u38 Z1877 38),Z6200,(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨Z3317,Z6893,Z3317,Z3317⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4658 u117 117),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u20 Z1199 20),Z5591,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2198,Z6376,Z2198,Z2198⟩,⟨Z3525,Z7068,Z3525,Z3525⟩⟩,⟨⟨(R u76 Z593 76),(R Z5024 u107 107),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u126 Z1535 126),(R Z5791 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2581 u54 54),Z6570,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3763,(R (R Z7353 u28 28) u77 77),Z3763,Z3763⟩⟩,⟨⟨(R u76 Z795 76),(R Z5319 u90 90),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1712,Z6032,Z1712,Z1712⟩,⟨(R u57 Z2940 57),Z6780,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4108 u117 117),Z7622,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4256 u90 90),(R Z7735 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z851 65),(R Z5356 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,Z6080,Z1765,Z1765⟩,⟨(R u121 Z2963 121),Z6811,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z247,Z4491,Z247,Z247⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5486 u124 124),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u47 (R u7 Z1995 7) 47),(R (R Z6254 u28 28) u77 77),(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,⟨Z3372,(R Z6928 u77 77),Z3372,Z3372⟩⟩,⟨⟨Z459,Z4930,Z459,Z459⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5645 u124 124),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2289 u107 107) u124 124),(R Z6442 u116 116),(R (R Z2289 u107 107) u124 124),(R (R Z2289 u107 107) u124 124)⟩,⟨Z3591,(R Z7150 u116 116),Z3591,Z3591⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5202 u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1585,Z5838,Z1585,Z1585⟩,⟨Z2657,Z6658,Z2657,Z2657⟩,⟨Z3835,Z7489,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4296 u90 90),Z7769,(R u65 Z31 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5388 u90 90) u107 107) u124 124),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1817 u107 107),Z6124,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6841 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4582 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1127,(R Z5519 u124 124),Z1127,Z1127⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6304,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z3425,Z6960,Z3425,Z3425⟩⟩,⟨⟨(R Z517 u12 12),Z4960,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1378,(R Z5685 u124 124),Z1378,Z1378⟩,⟨(R u47 Z2402 47),(R Z6488 u116 116),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3647,Z7232,Z3647,Z3647⟩⟩,⟨⟨Z705,Z5252,Z705,Z705⟩,⟨Z1635,(R Z5966 u77 77),Z1635,Z1635⟩,⟨(R Z2687 u56 56),Z6720,(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨Z3876,Z7516,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4374,(R Z7832 u116 116),(R u65 Z64 65)⟩,⟨(R u20 Z976 20),Z5423,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1848,(R Z6172 u77 77),Z1848,Z1848⟩,⟨(R u126 Z3204 126),(R Z6879 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4623,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1165 71),Z5561,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2161 u46 46),Z6352,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3472,(R Z7032 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u76 Z581 76),Z4996,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1464,(R Z5766 u124 124),Z1464,Z1464⟩,⟨(R (R Z2503 u111 111) u128 128),(R Z6534 u28 28),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3713,(R Z7299 u77 77),Z3713,Z3713⟩⟩,⟨⟨Z774,Z5287,Z774,Z774⟩,⟨(R u1 Z1677 1),Z6000,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2848 u56 56),Z6751,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z4064,(R Z7590 u28 28),Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4432,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1049,Z5446,Z1049,Z1049⟩,⟨Z1897,Z6208,Z1897,Z1897⟩,⟨Z3322,(R Z6899 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z387,(R Z4668 u124 124),Z387,Z387⟩,⟨(R u120 Z1217 120),(R Z5596 u124 124),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2244,(R Z6394 u116 116),Z2244,Z2244⟩,⟨Z3533,Z7073,Z3533,Z3533⟩⟩,⟨⟨(R u76 Z597 76),Z5031,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u126 Z1546 126),(R Z5797 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2586 u54 54),Z6586,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3780,(R Z7363 u77 77),Z3780,Z3780⟩⟩,⟨⟨Z799,(R Z5328 u90 90),Z799,Z799⟩,⟨Z1726,Z6042,Z1726,Z1726⟩,⟨(R u57 Z2947 57),Z6786,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4192 u90 90),(R Z7643 u28 28),(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4267 u90 90),(R Z7741 u28 28),(R u65 Z19 65)⟩,⟨Z864,(R (R Z5361 u90 90) u124 124),Z864,Z864⟩,⟨Z1782,Z6098,Z1782,Z1782⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6817,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4500 u117 117),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1107,(R Z5497 u124 124),Z1107,Z1107⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6264 u77 77),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3378,(R Z6936 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z467 76),(R Z4940 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1358,Z5666,Z1358,Z1358⟩,⟨(R (R Z2320 u46 46) u61 61),Z6452,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3596,(R Z7173 u77 77),Z3596,Z3596⟩⟩,⟨⟨Z690,Z5212,Z690,Z690⟩,⟨(R Z1601 u127 127),(R Z5855 u124 124),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2662 u116 116),Z6672,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3858,Z7494,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4308 u90 90) u124 124),Z7783,(R u1 Z36 1)⟩,⟨Z943,(R (R Z5395 u90 90) u124 124),Z943,Z943⟩,⟨Z1822,Z6134,Z1822,Z1822⟩,⟨(R u121 Z3059 121),Z6848,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4592 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),Z5525,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2095 57),(R Z6312 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3441,(R Z6972 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u76 Z522 76),Z4971,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1386,Z5693,Z1386,Z1386⟩,⟨(R u63 (R u47 Z2411 47) 63),Z6498,(R u63 (R u47 Z2411 47) 63),(R u63 (R u47 Z2411 47) 63)⟩,⟨Z3656,Z7258,Z3656,Z3656⟩⟩,⟨⟨(R u47 (R u7 Z714 7) 47),(R Z5268 u107 107),(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨Z1643,Z5974,Z1643,Z1643⟩,⟨(R (R Z2740 u54 54) u61 61),Z6727,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3880,(R (R Z7529 u28 28) u116 116),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4388 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z983 20),(R Z5427 u117 117),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u104 Z1855 104),Z6180,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u126 Z3208 126),(R Z6885 u77 77),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4632,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1172 71),(R Z5570 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2180,Z6360,Z2180,Z2180⟩,⟨Z3503,(R Z7056 u77 77),Z3503,Z3503⟩⟩,⟨⟨(R u76 Z585 76),Z5014,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5772 u124 124),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2518 57),(R Z6544 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3732,(R Z7307 u77 77),Z3732,Z3732⟩⟩,⟨⟨Z782,(R Z5294 u117 117),Z782,Z782⟩,⟨(R u65 Z1694 65),Z6008,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 (R u104 Z2907 104) 120),Z6760,(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩,⟨Z4082,(R Z7596 u28 28),Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4444,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1072 u117 117),(R Z5452 u124 124),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z6228 u116 116),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨Z3326,Z6905,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z404 1),(R Z4688 u124 124),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u120 Z1228 120),(R Z5613 u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2250,Z6404,Z2250,Z2250⟩,⟨Z3550,Z7078,Z3550,Z3550⟩⟩,⟨⟨Z609,(R Z5040 u124 124),Z609,Z609⟩,⟨(R u63 Z1557 63),(R (R Z5803 u107 107) u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2608 u116 116),Z6600,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3789,Z7399,Z3789,Z3789⟩⟩,⟨⟨Z808,(R (R Z5338 u90 90) u124 124),Z808,Z808⟩,⟨Z1741,Z6050,Z1741,Z1741⟩,⟨(R u121 Z2951 121),Z6794,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4206,(R Z7665 u116 116),Z4206,Z4206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4279 u90 90) u107 107),(R Z7748 u28 28),(R u65 Z23 65)⟩,⟨(R u20 Z877 20),(R Z5376 u90 90),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1790,(R Z6108 u77 77),Z1790,Z1790⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6827 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z294,(R Z4556 u107 107),Z294,Z294⟩,⟨Z1116,Z5509,Z1116,Z1116⟩,⟨(R u71 Z2022 71),(R Z6280 u77 77),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3386,Z6940,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z479 76),(R Z4946 u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1369,(R Z5672 u107 107),Z1369,Z1369⟩,⟨(R (R Z2347 u77 77) u111 111),Z6462,(R (R Z2347 u77 77) u111 111),(R (R Z2347 u77 77) u111 111)⟩,⟨Z3614,(R Z7192 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z695,(R Z5220 u124 124),Z695,Z695⟩,⟨(R Z1605 u127 127),Z5910,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u20 Z2670 20),(R Z6710 u116 116),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3862,Z7501,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4334 u107 107),(R Z7801 u116 116),(R u1 Z40 1)⟩,⟨(R Z964 u84 84),(R Z5403 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1832,Z6146,Z1832,Z1832⟩,⟨(R (R Z3094 u28 28) u64 64),Z6857,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4600 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1143 7),(R Z5542 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2126 121),Z6324,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3447,Z6983,Z3447,Z3447⟩⟩,⟨⟨(R u76 Z573 76),Z4979,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1390,(R (R Z5703 u117 117) u124 124),Z1390,Z1390⟩,⟨(R u63 (R u47 Z2418 47) 63),Z6508,(R u63 (R u47 Z2418 47) 63),(R u63 (R u47 Z2418 47) 63)⟩,⟨Z3665,(R Z7276 u116 116),Z3665,Z3665⟩⟩,⟨⟨(R u7 Z722 7),(R Z5275 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1655 u128 128),Z5982,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6735,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3886,(R Z7568 u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z87,Z4396,Z87,Z87⟩,⟨Z1023,Z5435,Z1023,Z1023⟩,⟨(R Z1868 u116 116),Z6190,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u63 Z3229 63),Z6889,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4644 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1184,(R (R Z5582 u117 117) u124 124),Z1184,Z1184⟩,⟨Z2187,Z6368,Z2187,Z2187⟩,⟨Z3519,(R Z7061 u77 77),Z3519,Z3519⟩⟩,⟨⟨(R u76 Z589 76),(R Z5019 u124 124),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1497 u77 77),(R Z5781 u124 124),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R u121 Z2542 121),(R (R Z6562 u28 28) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3752,(R (R Z7322 u28 28) u77 77),Z3752,Z3752⟩⟩,⟨⟨Z788,(R Z5305 u124 124),Z788,Z788⟩,⟨(R u65 Z1701 65),(R Z6024 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2933 57),(R Z6772 u77 77),(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z4092,Z7614,Z4092,Z4092⟩⟩⟩,⟨⟨⟨Z194,(R Z4464 u124 124),Z194,Z194⟩,⟨Z1076,(R Z5469 u117 117),Z1076,Z1076⟩,⟨(R (R (R (R u38 Z1945 38) u40 40) u46 46) u54 54),(R Z6238 u77 77),(R (R (R (R u38 Z1945 38) u40 40) u46 46) u54 54),(R (R (R (R u38 Z1945 38) u40 40) u46 46) u54 54)⟩,⟨Z3337,(R Z6919 u77 77),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z422 65),(R Z4704 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),(R Z5619 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2259,(R Z6412 u28 28),Z2259,Z2259⟩,⟨Z3568,Z7100,Z3568,Z3568⟩⟩,⟨⟨Z621,(R Z5049 u124 124),Z621,Z621⟩,⟨Z1565,Z5817,Z1565,Z1565⟩,⟨Z2613,Z6626,Z2613,Z2613⟩,⟨Z3805,(R Z7421 u116 116),Z3805,Z3805⟩⟩,⟨⟨(R u1 Z823 1),(R Z5344 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1754,Z6060,Z1754,Z1754⟩,⟨(R u121 Z2955 121),Z6799,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4228,(R Z7690 u28 28),Z4228,Z4228⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4240 u117 117),Z7719,(R u1 Z6 1)⟩,⟨(R u65 Z845 65),(R Z5353 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1762,Z6070,Z1762,Z1762⟩,⟨(R u121 Z2960 121),Z6807,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4486,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1097 u30 30),(R (R Z5479 u107 107) u124 124),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1990 7),(R Z6248 u77 77),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3353,(R Z6924 u77 77),Z3353,Z3353⟩⟩,⟨⟨Z447,Z4927,Z447,Z447⟩,⟨(R u121 Z1279 121),(R Z5634 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u76 Z2281 76),Z6426,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3575,(R Z7126 u116 116),Z3575,Z3575⟩⟩,⟨⟨Z654,(R (R Z5199 u90 90) u107 107),Z654,Z654⟩,⟨Z1581,(R Z5828 u117 117),Z1581,Z1581⟩,⟨Z2634,(R Z6648 u116 116),Z2634,Z2634⟩,⟨Z3825,(R Z7466 u116 116),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4288 u90 90),(R (R Z7757 u28 28) u116 116),(R u65 Z28 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5384 u90 90) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1814,Z6118,Z1814,Z1814⟩,⟨(R u57 Z3022 57),(R Z6837 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4568,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1124,Z5515,Z1124,Z1124⟩,⟨(R u104 Z2074 104),Z6296,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3415,Z6950,Z3415,Z3415⟩⟩,⟨⟨Z509,Z4954,Z509,Z509⟩,⟨Z1375,(R (R Z5678 u107 107) u124 124),Z1375,Z1375⟩,⟨(R u126 Z2390 126),Z6478,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3642,(R Z7217 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R Z702 u77 77),(R Z5245 u124 124),(R Z702 u77 77),(R Z702 u77 77)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5958,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u20 Z2681 20),Z6716,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3873,(R Z7512 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4356 u117 117),Z7822,(R u1 Z45 1)⟩,⟨(R u20 Z971 20),Z5419,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1843 u40 40),Z6166,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u126 Z3197 126),(R Z6867 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4614 u107 107) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),(R (R Z5555 u107 107) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2157 u46 46),(R Z6344 u116 116),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3469,(R Z7014 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u76 Z578 76),(R Z4993 u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R Z5757 u107 107) u117 117),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R u104 Z2491 104),(R Z6526 u116 116),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3708,(R Z7295 u77 77),Z3708,Z3708⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5281 u107 107) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1663 1),Z5994,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2837,(R Z6746 u116 116),Z2837,Z2837⟩,⟨Z3947,(R Z7586 u116 116),Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4416 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,(R Z5441 u124 124),Z1044,Z1044⟩,⟨(R u38 Z1879 38),Z6202,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z3318,Z6894,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z368 71),(R Z4660 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1206 u56 56),Z5592,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u47 Z2207 47),Z6378,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3527,Z7069,Z3527,Z3527⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z5025 u107 107) u117 117),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u126 Z1536 126),(R (R Z5792 u107 107) u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2582 u54 54),Z6572,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3773,(R (R Z7354 u28 28) u77 77),Z3773,Z3773⟩⟩,⟨⟨(R u76 Z796 76),(R Z5320 u90 90),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u38 Z1717 38),Z6036,(R u38 Z1717 38),(R u38 Z1717 38)⟩,⟨(R u57 Z2941 57),Z6781,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4114 u124 124),(R Z7628 u116 116),(R Z4114 u124 124),(R Z4114 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4260 u90 90),(R Z7737 u28 28),(R u1 Z16 1)⟩,⟨(R u65 Z853 65),(R Z5357 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1770,Z6086,Z1770,Z1770⟩,⟨(R u121 Z2964 121),Z6812,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z261,Z4494,Z261,Z261⟩,⟨(R (R Z1102 u30 30) u54 54),Z5489,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),(R (R Z6256 u28 28) u77 77),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3373,Z6932,Z3373,Z3373⟩⟩,⟨⟨Z460,Z4931,Z460,Z460⟩,⟨(R Z1312 u28 28),(R (R Z5648 u117 117) u124 124),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2295,(R Z6444 u116 116),Z2295,Z2295⟩,⟨Z3593,Z7154,Z3593,Z3593⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5204 u90 90) u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1590,(R Z5841 u124 124),Z1590,Z1590⟩,⟨Z2658,(R Z6666 u116 116),Z2658,Z2658⟩,⟨Z3837,Z7490,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4299 u90 90) u117 117),Z7772,(R u65 Z32 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5390 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1818,Z6126,Z1818,Z1818⟩,⟨(R u57 Z3032 57),(R Z6844 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4583 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1128,Z5522,Z1128,Z1128⟩,⟨Z2083,Z6306,Z2083,Z2083⟩,⟨Z3427,(R Z6961 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z518 u12 12),(R Z4964 u124 124),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1379,Z5687,Z1379,Z1379⟩,⟨(R u63 (R u47 Z2404 47) 63),Z6492,(R u63 (R u47 Z2404 47) 63),(R u63 (R u47 Z2404 47) 63)⟩,⟨Z3649,Z7240,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z707 7),Z5253,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1637,(R Z5968 u77 77),Z1637,Z1637⟩,⟨Z2731,Z6723,Z2731,Z2731⟩,⟨Z3877,(R Z7520 u116 116),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4376,(R Z7838 u116 116),(R u65 Z65 65)⟩,⟨(R u20 Z977 20),Z5424,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u104 Z1849 104),Z6174,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u126 Z3205 126),Z6880,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4624,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),(R Z5562 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2162 u46 46),Z6354,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3475,(R Z7037 u77 77),Z3475,Z3475⟩⟩,⟨⟨(R u76 Z582 76),Z4997,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5768,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2507,(R Z6536 u28 28),Z2507,Z2507⟩,⟨Z3715,(R Z7300 u77 77),Z3715,Z3715⟩⟩,⟨⟨Z778,(R Z5288 u117 117),Z778,Z778⟩,⟨(R u1 Z1678 1),Z6002,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u120 Z2857 120),Z6752,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z4068,(R Z7591 u28 28),Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4434 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1051,Z5447,Z1051,Z1051⟩,⟨Z1908,Z6212,Z1908,Z1908⟩,⟨Z3323,Z6900,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z389 1),(R Z4679 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1222,(R Z5608 u107 107),Z1222,Z1222⟩,⟨Z2245,(R Z6396 u116 116),Z2245,Z2245⟩,⟨Z3534,Z7074,Z3534,Z3534⟩⟩,⟨⟨(R u76 Z598 76),(R Z5032 u117 117),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R Z1547 u90 90),(R (R Z5798 u107 107) u117 117),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2596,Z6588,Z2596,Z2596⟩,⟨Z3782,(R Z7364 u77 77),Z3782,Z3782⟩⟩,⟨⟨Z800,(R (R Z5331 u90 90) u107 107),Z800,Z800⟩,⟨(R u38 Z1729 38),Z6044,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6787,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨Z4196,(R Z7646 u28 28),Z4196,Z4196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4275 u90 90),(R Z7744 u28 28),(R u65 Z20 65)⟩,⟨(R u20 Z866 20),(R (R Z5373 u90 90) u107 107),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1787,Z6100,Z1787,Z1787⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6818,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z268,(R Z4506 u124 124),Z268,Z268⟩,⟨Z1108,(R Z5499 u117 117),Z1108,Z1108⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6268 u77 77),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3382,Z6937,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z470 76),(R Z4942 u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1363 u28 28),Z5667,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2342 u111 111),(R Z6454 u28 28),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3609,(R Z7174 u77 77),Z3609,Z3609⟩⟩,⟨⟨Z691,(R Z5213 u107 107),Z691,Z691⟩,⟨(R Z1602 u127 127),(R (R Z5858 u117 117) u124 124),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R Z2663 u116 116),(R Z6694 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3859,Z7495,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4316,(R Z7792 u116 116),(R u1 Z37 1)⟩,⟨Z954,(R Z5397 u90 90),Z954,Z954⟩,⟨Z1826,Z6136,Z1826,Z1826⟩,⟨(R (R (R Z3069 u107 107) u124 124) u127 127),Z6849,(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R (R Z3069 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4594 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1137 7),Z5526,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2115 121),Z6314,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3443,Z6973,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z525 76),Z4974,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1387,(R Z5694 u117 117),Z1387,Z1387⟩,⟨(R u63 (R u47 Z2413 47) 63),Z6500,(R u63 (R u47 Z2413 47) 63),(R u63 (R u47 Z2413 47) 63)⟩,⟨Z3658,Z7259,Z3658,Z3658⟩⟩,⟨⟨(R u7 Z716 7),Z5270,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1644,Z5976,Z1644,Z1644⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6729 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3881,(R Z7550 u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4390,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z986 20),(R Z5429 u124 124),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u104 Z1857 104),Z6182,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u126 Z3209 126),Z6886,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4633 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1174 71),(R Z5575 u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2183,(R Z6362 u28 28),Z2183,Z2183⟩,⟨Z3505,(R (R Z7058 u28 28) u77 77),Z3505,Z3505⟩⟩,⟨⟨(R u76 Z586 76),Z5015,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1484,Z5774,Z1484,Z1484⟩,⟨Z2530,(R Z6546 u28 28),Z2530,Z2530⟩,⟨Z3733,(R Z7308 u77 77),Z3733,Z3733⟩⟩,⟨⟨(R Z783 u12 12),(R Z5296 u124 124),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1695 65),Z6014,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z6762 u116 116),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨Z4084,Z7599,Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4448,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1073 u117 117),(R Z5464 u107 107),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R Z1922 u102 102) u117 117),Z6232,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨Z3328,(R Z6907 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u1 Z405 1),(R Z4694 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1229 u84 84),(R Z5615 u124 124),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2253,Z6408,Z2253,Z2253⟩,⟨Z3563,Z7081,Z3563,Z3563⟩⟩,⟨⟨Z615,(R Z5043 u117 117),Z615,Z615⟩,⟨(R u63 Z1560 63),(R (R Z5805 u107 107) u124 124),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2610 u116 116),Z6602,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3799,Z7412,Z3799,Z3799⟩⟩,⟨⟨Z811,(R Z5340 u90 90),Z811,Z811⟩,⟨Z1746,Z6052,Z1746,Z1746⟩,⟨(R u121 Z2952 121),Z6795,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4216,(R Z7671 u116 116),Z4216,Z4216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4280 u90 90) u107 107),(R Z7750 u28 28),(R u65 Z24 65)⟩,⟨(R u20 Z879 20),(R (R Z5378 u90 90) u117 117),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1791,Z6110,Z1791,Z1791⟩,⟨Z3018,(R Z6829 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R Z295 u102 102),Z4560,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1118,Z5511,Z1118,Z1118⟩,⟨(R u104 Z2061 104),(R (R Z6286 u77 77) u116 116),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3388,Z6942,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z481 76),(R Z4947 u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1370,(R Z5673 u107 107),Z1370,Z1370⟩,⟨(R u126 Z2377 126),Z6464,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3615,Z7193,Z3615,Z3615⟩⟩,⟨⟨Z696,Z5227,Z696,Z696⟩,⟨Z1606,Z5918,Z1606,Z1606⟩,⟨Z2674,(R Z6712 u116 116),Z2674,Z2674⟩,⟨Z3863,(R Z7502 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4336 u107 107),(R Z7806 u116 116),(R u1 Z41 1)⟩,⟨(R Z966 u84 84),(R (R Z5404 u90 90) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1833,Z6148,Z1833,Z1833⟩,⟨(R (R Z3097 u28 28) u64 64),Z6859,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4602 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1145 7),Z5543,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),Z6326,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3454,(R Z6990 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u76 Z574 76),Z4983,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1391,(R Z5753 u107 107),Z1391,Z1391⟩,⟨(R u47 Z2423 47),Z6510,(R u47 Z2423 47),(R u47 Z2423 47)⟩,⟨Z3668,(R Z7288 u116 116),Z3668,Z3668⟩⟩,⟨⟨(R u47 (R u7 Z723 7) 47),(R Z5277 u107 107),(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨(R Z1656 u128 128),Z5984,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6737,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3898,Z7572,Z3898,Z3898⟩⟩⟩,⟨⟨⟨Z88,Z4400,Z88,Z88⟩,⟨Z1024,Z5436,Z1024,Z1024⟩,⟨Z1871,Z6192,Z1871,Z1871⟩,⟨(R u63 (R u47 Z3230 47) 63),Z6890,(R u63 (R u47 Z3230 47) 63),(R u63 (R u47 Z3230 47) 63)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4650,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u20 Z1187 20),Z5588,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2188,Z6370,Z2188,Z2188⟩,⟨Z3521,(R Z7062 u77 77),Z3521,Z3521⟩⟩,⟨⟨(R u76 Z590 76),(R Z5021 u107 107),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1498 u77 77),(R (R Z5784 u117 117) u124 124),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R u121 Z2547 121),(R (R Z6564 u28 28) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3756,(R Z7332 u77 77),Z3756,Z3756⟩⟩,⟨⟨(R u76 Z790 76),(R (R Z5308 u117 117) u124 124),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1703 65),Z6026,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2935 57),(R Z6773 u77 77),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z4096,(R Z7616 u116 116),Z4096,Z4096⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4474,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,(R Z5471 u124 124),Z1077,Z1077⟩,⟨(R (R (R (R u38 Z1948 38) u40 40) u46 46) u54 54),(R Z6240 u77 77),(R (R (R (R u38 Z1948 38) u40 40) u46 46) u54 54),(R (R (R (R u38 Z1948 38) u40 40) u46 46) u54 54)⟩,⟨Z3339,(R Z6920 u77 77),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4715 u117 117) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),(R (R Z5623 u107 107) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2264 u12 12),Z6416,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3569,Z7103,Z3569,Z3569⟩⟩,⟨⟨Z623,(R (R Z5052 u117 117) u124 124),Z623,Z623⟩,⟨(R u63 Z1566 63),Z5818,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2619,Z6628,Z2619,Z2619⟩,⟨Z3806,(R Z7442 u116 116),Z3806,Z3806⟩⟩,⟨⟨(R u1 Z828 1),(R Z5345 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1758,(R Z6062 u28 28),Z1758,Z1758⟩,⟨(R u121 Z2956 121),Z6800,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4231,(R Z7693 u28 28),Z4231,Z4231⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4247 u124 124),(R Z7728 u116 116),(R u1 Z7 1)⟩,⟨(R u65 Z847 65),(R (R Z5354 u90 90) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1763 u102 102),Z6074,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 Z2961 121),(R Z6808 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4489,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5483,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u47 (R u7 Z1992 7) 47),(R Z6250 u77 77),(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,⟨Z3355,(R Z6925 u77 77),Z3355,Z3355⟩⟩,⟨⟨Z450,(R Z4928 u107 107),Z450,Z450⟩,⟨(R u121 Z1280 121),(R Z5636 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u76 Z2283 76),Z6428,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3579,Z7145,Z3579,Z3579⟩⟩,⟨⟨Z657,(R Z5200 u90 90),Z657,Z657⟩,⟨Z1582,(R Z5830 u124 124),Z1582,Z1582⟩,⟨Z2635,Z6650,Z2635,Z2635⟩,⟨Z3830,(R Z7472 u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4291 u90 90),(R (R Z7764 u28 28) u116 116),(R u65 Z29 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5385 u90 90) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1815 u107 107),Z6120,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6839 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z306 7),Z4572,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1125,Z5516,Z1125,Z1125⟩,⟨(R u120 (R u104 Z2075 104) 120),Z6298,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨Z3422,Z6953,Z3422,Z3422⟩⟩,⟨⟨(R Z514 u12 12),Z4956,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1376,Z5680,Z1376,Z1376⟩,⟨(R u126 Z2393 126),Z6480,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3644,Z7220,Z3644,Z3644⟩⟩,⟨⟨(R Z703 u77 77),(R Z5249 u107 107),(R Z703 u77 77),(R Z703 u77 77)⟩,⟨Z1633,Z5962,Z1633,Z1633⟩,⟨(R u20 Z2682 20),Z6718,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3874,Z7513,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4363 u124 124),(R Z7828 u116 116),(R u65 Z62 65)⟩,⟨(R u20 Z973 20),Z5421,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u104 Z1845 104),Z6168,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u126 Z3198 126),Z6870,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4615 u107 107) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1161 71),(R (R Z5557 u107 107) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2159 u46 46),Z6348,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3470,(R Z7020 u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u76 Z579 76),Z4994,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1447,(R (R Z5759 u107 107) u124 124),Z1447,Z1447⟩,⟨(R u104 Z2495 104),(R Z6528 u116 116),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3710,(R (R Z7297 u28 28) u77 77),Z3710,Z3710⟩⟩,⟨⟨(R (R Z754 u77 77) u111 111),(R (R Z5283 u107 107) u124 124),(R (R Z754 u77 77) u111 111),(R (R Z754 u77 77) u111 111)⟩,⟨(R u1 Z1666 1),Z5996,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u63 Z2840 63),Z6749,(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z4056,(R Z7588 u28 28),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4422,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1046,Z5444,Z1046,Z1046⟩,⟨Z1885,Z6204,Z1885,Z1885⟩,⟨Z3319,Z6895,Z3319,Z3319⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4666 u124 124),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1210,Z5593,Z1210,Z1210⟩,⟨Z2242,Z6380,Z2242,Z2242⟩,⟨Z3528,Z7070,Z3528,Z3528⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z5027 u107 107) u124 124),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u126 Z1541 126),(R (R Z5794 u107 107) u124 124),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2584,Z6576,Z2584,Z2584⟩,⟨Z3776,(R (R Z7356 u28 28) u77 77),Z3776,Z3776⟩⟩,⟨⟨(R u76 Z797 76),(R Z5321 u90 90),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u38 Z1723 38),(R Z6038 u77 77),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u57 Z2945 57),Z6782,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4115 u124 124),(R Z7632 u116 116),(R Z4115 u124 124),(R Z4115 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4264 u90 90),(R (R Z7739 u28 28) u116 116),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),(R Z5358 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1771,(R Z6094 u116 116),Z1771,Z1771⟩,⟨Z2965,Z6814,Z2965,Z2965⟩⟩,⟨⟨(R u38 Z263 38),Z4495,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1103,(R Z5490 u117 117),Z1103,Z1103⟩,⟨(R u47 (R u7 Z1997 7) 47),(R Z6260 u77 77),(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,⟨Z3375,Z6933,Z3375,Z3375⟩⟩,⟨⟨(R Z461 u12 12),(R Z4933 u117 117),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5663 u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u47 Z2310 47),Z6446,(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3594,(R Z7156 u116 116),Z3594,Z3594⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5206 u90 90) u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1591,(R Z5845 u124 124),Z1591,Z1591⟩,⟨(R Z2660 u116 116),(R Z6668 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3840,(R Z7491 u28 28),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4300 u90 90) u117 117),Z7778,(R u65 Z33 65)⟩,⟨(R u20 Z919 20),(R Z5392 u90 90),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1820,Z6128,Z1820,Z1820⟩,⟨(R u57 Z3033 57),(R (R Z6846 u28 28) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4584 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1129,(R Z5523 u107 107),Z1129,Z1129⟩,⟨(R u57 Z2086 57),Z6308,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3428,Z6964,Z3428,Z3428⟩⟩,⟨⟨Z519,Z4967,Z519,Z519⟩,⟨Z1381,Z5688,Z1381,Z1381⟩,⟨(R u63 (R u47 Z2407 47) 63),(R Z6494 u28 28),(R u63 (R u47 Z2407 47) 63),(R u63 (R u47 Z2407 47) 63)⟩,⟨Z3651,(R Z7246 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z710 7),(R Z5254 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1638,Z5970,Z1638,Z1638⟩,⟨Z2735,Z6724,Z2735,Z2735⟩,⟨Z3878,(R Z7522 u28 28),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4384,Z7839,(R u65 Z66 65)⟩,⟨(R u20 Z980 20),Z5425,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u104 Z1851 104),Z6176,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u126 Z3206 126),(R Z6883 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4628,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),(R Z5564 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2173,Z6356,Z2173,Z2173⟩,⟨Z3500,(R Z7054 u77 77),Z3500,Z3500⟩⟩,⟨⟨(R u76 Z583 76),(R Z5000 u124 124),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5769,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),(R Z6538 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3725,(R Z7301 u77 77),Z3725,Z3725⟩⟩,⟨⟨(R Z779 u12 12),(R Z5290 u124 124),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1689 65),Z6004,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 Z2858 120),Z6756,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z4072,(R Z7593 u28 28),Z4072,Z4072⟩⟩⟩,⟨⟨⟨Z141,(R Z4436 u107 107),Z141,Z141⟩,⟨Z1054,Z5448,Z1054,Z1054⟩,⟨(R Z1919 u102 102),Z6218,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z3324,(R Z6901 u77 77),Z3324,Z3324⟩⟩,⟨⟨(R u1 Z392 1),(R Z4680 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u120 Z1223 120),Z5609,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2247,Z6398,Z2247,Z2247⟩,⟨Z3545,Z7075,Z3545,Z3545⟩⟩,⟨⟨Z605,(R Z5034 u124 124),Z605,Z605⟩,⟨Z1553,(R (R Z5800 u107 107) u124 124),Z1553,Z1553⟩,⟨Z2605,(R Z6594 u116 116),Z2605,Z2605⟩,⟨Z3783,(R Z7366 u77 77),Z3783,Z3783⟩⟩,⟨⟨(R u76 Z801 76),(R Z5332 u90 90),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u38 Z1730 38),Z6046,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u121 Z2949 121),(R Z6791 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4200,(R (R Z7650 u28 28) u116 116),Z4200,Z4200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4276 u90 90),(R (R Z7746 u28 28) u116 116),(R u65 Z21 65)⟩,⟨Z869,(R Z5374 u90 90),Z869,Z869⟩,⟨Z1788,Z6102,Z1788,Z1788⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6820,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z287,(R Z4508 u124 124),Z287,Z287⟩,⟨Z1113,(R Z5501 u124 124),Z1113,Z1113⟩,⟨(R u71 Z2016 71),(R Z6272 u77 77),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3384,Z6938,Z3384,Z3384⟩⟩,⟨⟨Z473,(R (R Z4943 u90 90) u107 107),Z473,Z473⟩,⟨(R Z1364 u28 28),(R Z5668 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2344 u77 77) u111 111),(R Z6456 u28 28),(R (R Z2344 u77 77) u111 111),(R (R Z2344 u77 77) u111 111)⟩,⟨Z3610,(R (R Z7178 u28 28) u77 77),Z3610,Z3610⟩⟩,⟨⟨Z692,Z5215,Z692,Z692⟩,⟨(R Z1603 u127 127),(R (R Z5864 u117 117) u124 124),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2664 u116 116),Z6698,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3860,(R Z7499 u116 116),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4322,Z7797,(R u1 Z38 1)⟩,⟨Z958,(R (R Z5399 u90 90) u117 117),Z958,Z958⟩,⟨Z1827,Z6138,Z1827,Z1827⟩,⟨(R Z3092 u64 64),Z6852,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4595 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1139 7),(R Z5528 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),Z6316,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3445,Z6976,Z3445,Z3445⟩⟩,⟨⟨Z531,(R Z4975 u117 117),Z531,Z531⟩,⟨Z1388,(R Z5696 u124 124),Z1388,Z1388⟩,⟨(R u63 (R u47 Z2415 47) 63),Z6502,(R u63 (R u47 Z2415 47) 63),(R u63 (R u47 Z2415 47) 63)⟩,⟨Z3661,Z7261,Z3661,Z3661⟩⟩,⟨⟨(R u7 Z719 7),Z5271,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1649,Z5978,Z1649,Z1649⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6732 u77 77),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3882,(R Z7562 u116 116),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4392,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z989 20),Z5431,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1859,Z6184,Z1859,Z1859⟩,⟨(R (R u126 Z3210 126) u128 128),Z6887,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4636 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1175 71),(R Z5577 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2185,(R Z6364 u28 28),Z2185,Z2185⟩,⟨Z3509,(R Z7059 u77 77),Z3509,Z3509⟩⟩,⟨⟨(R u76 Z587 76),Z5016,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1495,(R Z5775 u117 117),Z1495,Z1495⟩,⟨(R u121 Z2535 121),(R Z6548 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3738,(R Z7309 u77 77),Z3738,Z3738⟩⟩,⟨⟨(R u76 Z785 76),(R Z5299 u117 117),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1698 65),Z6016,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 (R u104 Z2920 104) 120),(R Z6764 u77 77),(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,⟨(R Z4086 u107 107),(R Z7603 u116 116),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4452,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1074 u117 117),Z5466,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1923 u117 117),(R Z6234 u77 77),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3331,Z6909,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z415 65),(R Z4696 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,(R Z5617 u107 107),Z1235,Z1235⟩,⟨Z2254,(R Z6409 u28 28),Z2254,Z2254⟩,⟨Z3564,Z7096,Z3564,Z3564⟩⟩,⟨⟨Z618,(R Z5045 u124 124),Z618,Z618⟩,⟨(R u63 Z1562 63),(R (R Z5809 u107 107) u124 124),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2611,Z6614,Z2611,Z2611⟩,⟨Z3801,(R Z7413 u28 28),Z3801,Z3801⟩⟩,⟨⟨(R u1 Z814 1),(R Z5342 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1752,Z6054,Z1752,Z1752⟩,⟨(R u121 Z2953 121),(R Z6796 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4220 u107 107),(R Z7683 u116 116),(R Z4220 u107 107),(R Z4220 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4283 u90 90),(R (R Z7752 u28 28) u116 116),(R u65 Z25 65)⟩,⟨Z882,(R (R Z5380 u90 90) u124 124),Z882,Z882⟩,⟨Z1794,Z6112,Z1794,Z1794⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6831,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z296 u102 102),Z4562,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1119,(R Z5512 u107 107),Z1119,Z1119⟩,⟨(R u120 (R u104 Z2062 104) 120),(R (R Z6288 u77 77) u116 116),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨Z3390,Z6946,Z3390,Z3390⟩⟩,⟨⟨Z484,(R (R Z4948 u90 90) u117 117),Z484,Z484⟩,⟨Z1372,(R Z5674 u107 107),Z1372,Z1372⟩,⟨(R u126 Z2380 126),Z6468,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3616,(R Z7200 u116 116),Z3616,Z3616⟩⟩,⟨⟨(R Z699 u77 77),(R Z5233 u124 124),(R Z699 u77 77),(R Z699 u77 77)⟩,⟨Z1614,Z5950,Z1614,Z1614⟩,⟨(R u20 Z2675 20),Z6713,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3864,Z7503,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4340,(R Z7813 u116 116),(R u1 Z42 1)⟩,⟨(R Z967 u84 84),(R (R Z5406 u90 90) u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1834,Z6154,Z1834,Z1834⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6861 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4603 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1146 7),Z5544,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2131 u107 107),Z6328,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3455,(R Z6992 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u76 Z575 76),(R Z4987 u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1392,(R Z5754 u107 107),Z1392,Z1392⟩,⟨Z2454,Z6512,Z2454,Z2454⟩,⟨Z3672,(R Z7292 u116 116),Z3672,Z3672⟩⟩,⟨⟨(R u47 (R u7 Z725 7) 47),(R Z5278 u107 107),(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨(R Z1657 u128 128),Z5988,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u126 Z2816 126),Z6740,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3914,(R Z7576 u116 116),Z3914,Z3914⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4404,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1025,Z5437,Z1025,Z1025⟩,⟨(R u38 Z1874 38),(R Z6194 u28 28),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u63 (R u47 Z3231 47) 63),(R Z6891 u28 28),(R u63 (R u47 Z3231 47) 63),(R u63 (R u47 Z3231 47) 63)⟩⟩,⟨⟨(R u71 Z365 71),Z4654,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u20 Z1193 20),(R Z5589 u107 107),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u47 Z2194 47),Z6372,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3522,(R Z7064 u77 77),Z3522,Z3522⟩⟩,⟨⟨(R u76 Z591 76),(R Z5022 u107 107),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1499 u77 77),(R Z5789 u107 107),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R u121 Z2548 121),(R Z6566 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3757,(R (R Z7333 u28 28) u77 77),Z3757,Z3757⟩⟩,⟨⟨(R u76 Z791 76),(R Z5315 u90 90),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1704 65),Z6028,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2936 57),(R Z6775 u77 77),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z4100,Z7619,Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4478 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,(R Z5473 u107 107),Z1079,Z1079⟩,⟨(R (R (R u38 Z1949 38) u46 46) u54 54),(R Z6242 u77 77),(R (R (R u38 Z1949 38) u46 46) u54 54),(R (R (R u38 Z1949 38) u46 46) u54 54)⟩,⟨Z3341,(R Z6921 u77 77),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4716 u117 117) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1274 121),Z5625,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2266 u12 12),Z6418,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3570,(R Z7105 u116 116),Z3570,Z3570⟩⟩,⟨⟨Z625,(R Z5193 u90 90),Z625,Z625⟩,⟨(R u63 Z1571 63),(R Z5819 u117 117),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2620,Z6632,Z2620,Z2620⟩,⟨Z3808,(R Z7445 u28 28),Z3808,Z3808⟩⟩,⟨⟨(R u1 Z830 1),(R Z5346 u90 90),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1759 u102 102),(R Z6064 u28 28),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u121 Z2957 121),(R Z6804 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4232,(R (R Z7695 u28 28) u116 116),Z4232,Z4232⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33145 ok33145)
