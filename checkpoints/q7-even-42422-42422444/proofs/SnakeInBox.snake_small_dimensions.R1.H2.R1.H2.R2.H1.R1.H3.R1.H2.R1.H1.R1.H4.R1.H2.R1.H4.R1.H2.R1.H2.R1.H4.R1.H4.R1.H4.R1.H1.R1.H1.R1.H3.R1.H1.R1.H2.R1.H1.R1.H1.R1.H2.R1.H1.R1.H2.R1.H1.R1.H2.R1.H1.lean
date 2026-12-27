import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s32173 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7084360455804573614104) (lf 90117) (lf 90117)) (node (lf 87046200935750735069642768) (lf 1026920777309962294) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 48933166964745) (lf 1130488178260787212) (lf 48933166964745) (lf 48933166964745)) (node (lf 140754267570412) (lf 91269531746326) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 106507) (lf 1008889886931681304) (lf 106507) (lf 106507)) (node (lf 1450121) (lf 954875276826345530) (lf 1450121) (lf 1450121)) (node (lf 679955) (lf 1130500274499485732) (lf 679955) (lf 679955)) (node (lf 3326247) (lf 107763145932836) (lf 3326247) (lf 3326247))) (node (node (lf 12013707411) (lf 1117012564825030684) (lf 12013707411) (lf 12013707411)) (node (lf 12953460909) (lf 105560633327680) (lf 12953460909) (lf 12953460909)) (node (lf 9224371956382669815962) (lf 7010438362724686807048) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 85769423388683) (lf 7969903271426765963326) (lf 85769423388683) (lf 85769423388683))) (node (node (lf 119307280490633) (lf 1117015864433705004) (lf 119307280490633) (lf 119307280490633)) (node (lf 864796144030826654) (lf 1117015867118059604) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 61030076604459) (lf 7969732107153134878732) (lf 61030076604459) (lf 61030076604459)) (lf 123154631229512))) (node (node (node (lf 1335431) (lf 819738702581776408) (lf 1335431) (lf 1335431)) (node (lf 15235080355) (lf 1035927976699035702) (lf 15235080355) (lf 15235080355)) (node (lf 8043708269824413548682) (lf 1130496974890811412) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3293443) (lf 999881586957139990) (lf 3293443) (lf 3293443))) (node (node (lf 112711552835717) (lf 8486276978811053899804) (lf 112711552835717) (lf 112711552835717)) (node (lf 24741897609229) (lf 1035951066443415610) (lf 24741897609229) (lf 24741897609229)) (node (lf 1098997070630109380) (lf 1130522264866586662) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3227973) (lf 122056931524646) (lf 3227973) (lf 3227973))) (node (node (lf 86321931657363) (lf 8043591158634331406380) (lf 86321931657363) (lf 86321931657363)) (node (lf 819754100241744018) (lf 1026940568519524424) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1843297) (lf 96766150443016) (lf 1843297) (lf 1843297)) (lf 94565516541963)) (node (node (lf 120407060603027) (lf 981883680853540916) (lf 120407060603027) (lf 120407060603027)) (node (lf 140750441922736) (lf 8486529214475047567450) (lf 140750441922736) (lf 140750441922736)) (node (lf 7584210991) (lf 7231979437793722482700) (lf 7584210991) (lf 7584210991)) (lf 1008926172627337306))) (node (node (node (lf 4630618117) (lf 864774698452910104) (lf 4630618117) (lf 4630618117)) (node (lf 12148121765) (lf 981884781841825846) (lf 12148121765) (lf 12148121765)) (node (lf 129756131049612) (lf 1130507970141470742) (lf 129756131049612) (lf 129756131049612)) (node (lf 3211535) (lf 111061009776666) (lf 3211535) (lf 3211535))) (node (node (lf 1433739) (lf 819740901202378780) (lf 1433739) (lf 1433739)) (node (lf 1433647) (lf 1035933474257174592) (lf 1433647) (lf 1433647)) (node (lf 5973385289) (lf 1130514568956166192) (lf 5973385289) (lf 5973385289)) (node (lf 3293521) (lf 107763951239216) (lf 3293521) (lf 3293521))) (node (node (lf 6641530511650192507012) (lf 94565516656684) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 34088551858198) (lf 16643866696) (lf 34088551858198) (lf 34088551858198)) (node (lf 15369789635) (lf 8191237149027105013768) (lf 15369789635) (lf 15369789635)) (lf 100064618414134)) (node (node (lf 86322065875085) (lf 136351522029620) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530505150531) (lf 1117019166458298464) (lf 55530505150531) (lf 55530505150531)) (node (lf 679987) (lf 6051225691885624573972) (lf 679987) (lf 679987)) (lf 126451354222603))) (node (node (node (lf 73735) (lf 1117004867975086104) (lf 73735) (lf 73735)) (node (lf 88859811120685952352403462) (lf 105557948629050) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040845519) (lf 1130525562596212762) (lf 16040845519) (lf 16040845519)) (node (lf 3277083) (lf 14496235552) (lf 3277083) (lf 3277083))) (node (node (lf 139273) (lf 1008892084880998428) (lf 139273) (lf 139273)) (node (lf 12819226795) (lf 8486484164185122619456) (lf 12819226795) (lf 12819226795)) (node (lf 1794139) (lf 1130525565012131902) (lf 1794139) (lf 1794139)) (node (lf 981868290979348504) (lf 130855037943876) (lf 981868290979348504) (lf 981868290979348504))) (node (node (lf 819742003801809030) (lf 7822338316140471222316) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 34088820293658) (lf 1117018065604477004) (lf 34088820293658) (lf 34088820293658)) (node (lf 1892455) (lf 6051225687487578062860) (lf 1892455) (lf 1892455)) (lf 7516667915)) (node (node (lf 6375858207) (lf 1008905280094470196) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182341) (lf 1130485978969063432) (lf 125908377182341) (lf 125908377182341)) (node (lf 1728691) (lf 130851816718356) (lf 1728691) (lf 1728691)) (lf 8486204919017992585240)))) (node (node (node (node (lf 286731) (lf 8412526029114077249560) (lf 286731) (lf 286731)) (node (lf 87046201075363972785569808) (lf 136351656132662) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 5973286921) (lf 1130496974353940492) (lf 5973286921) (lf 5973286921)) (node (lf 770110) (lf 104463671476246) (lf 770110) (lf 770110))) (node (node (lf 1155211) (lf 1026904285441196056) (lf 1155211) (lf 1155211)) (node (lf 58827831877675) (lf 1008922871206674490) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698569923) (lf 137999715713060) (lf 14698569923) (lf 14698569923)) (node (lf 3309867) (lf 130852890460196) (lf 3309867) (lf 3309867))) (node (node (lf 14161207443) (lf 1008892085954936860) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 1008918473160097864) (lf 1466419) (lf 1466419)) (node (lf 794719) (lf 84671522357256) (lf 794719) (lf 794719)) (node (lf 94561892663307) (lf 972885277557702724) (lf 94561892663307) (lf 94561892663307))) (node (node (lf 118757524684936) (lf 1035922479812231212) (lf 118757524684936) (lf 118757524684936)) (node (lf 864796144030826654) (lf 1117018066141347924) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 60480320782378) (lf 93467883945996) (lf 60480320782378) (lf 60480320782378)) (lf 126452897726536))) (node (node (node (lf 1597579) (lf 918817891968040984) (lf 1597579) (lf 1597579)) (node (lf 1351717) (lf 7822338321638029361206) (lf 1351717) (lf 1351717)) (node (lf 981897982089117834) (lf 137998641971220) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3211529) (lf 10335027226) (lf 3211529) (lf 3211529))) (node (node (lf 7527046280383705464964) (lf 7084360458003596869660) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 24741830492172) (lf 1035953265466703930) (lf 24741830492172) (lf 24741830492172)) (node (lf 5973368903) (lf 16845717546) (lf 5973368903) (lf 5973368903)) (node (lf 3227975) (lf 7969786166841337839658) (lf 3227975) (lf 3227975))) (node (node (lf 117108525670547) (lf 819749694074175532) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557179412) (lf 1035951066443415624) (lf 3557179412) (lf 3557179412)) (node (lf 53332622901280) (lf 111059801817096) (lf 53332622901280) (lf 53332622901280)) (lf 98960878764043)) (node (node (lf 981870491076804746) (lf 864790089333997620) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 5033730115) (lf 1035947768177016922) (lf 5033730115) (lf 5033730115)) (node (lf 7449960527) (lf 8191210129628363997196) (lf 7449960527) (lf 7449960527)) (lf 136354072313867))) (node (node (node (lf 9463472261) (lf 954846689523990552) (lf 9463472261) (lf 9463472261)) (node (lf 15369412773) (lf 1008906379203444790) (lf 15369412773) (lf 15369412773)) (node (lf 647243) (lf 1130525562327777302) (lf 647243) (lf 647243)) (node (lf 3326223) (lf 999883785980395546) (lf 3326223) (lf 3326223))) (node (node (lf 1695879) (lf 981870486714007580) (lf 1695879) (lf 1695879)) (node (lf 7449485359) (lf 7822338327135587500096) (lf 7449485359) (lf 7449485359)) (node (lf 5973286937) (lf 16845881406) (lf 5973286937) (lf 5973286937)) (node (lf 3252619) (lf 122057602613296) (lf 3252619) (lf 3252619))) (node (node (lf 7822230220957683957892) (lf 8043645201829859950636) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802505322647) (lf 8412670172889455689804) (lf 135802505322647) (lf 135802505322647)) (node (lf 1035953273856082082) (lf 6051198665889813790732) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 105557411708939)) (node (node (lf 86321998758028) (lf 8412670159695316156468) (lf 86321998758028) (lf 86321998758028)) (node (lf 55531042086981) (lf 1035953265735155812) (lf 55531042086981) (lf 55531042086981)) (node (lf 2007267) (lf 738671705165398036) (lf 2007267) (lf 2007267)) (lf 16644137066))) (node (node (node (lf 1122439) (lf 8486457120597125791768) (lf 1122439) (lf 1122439)) (node (lf 15503646887) (lf 1035933474257109050) (lf 15503646887) (lf 15503646887)) (node (lf 6510190665) (lf 138000118136864) (lf 6510190665) (lf 6510190665)) (node (lf 3244321) (lf 104458302767136) (lf 3244321) (lf 3244321))) (node (node (lf 9731940489) (lf 136349911416860) (lf 9731940489) (lf 9731940489)) (node (lf 16040583343) (lf 8412724209487914467392) (lf 16040583343) (lf 16040583343)) (node (lf 51683154083914) (lf 1130534361507938372) (lf 51683154083914) (lf 51683154083914)) (node (lf 83572212711448) (lf 15972810822) (lf 83572212711448) (lf 83572212711448))) (node (node (lf 13745439023113) (lf 8043735273822407524396) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356244535) (lf 112157703094348) (lf 35738356244535) (lf 35738356244535)) (node (lf 60480052543526) (lf 693631313126834188) (lf 60480052543526) (lf 60480052543526)) (lf 105562176553024)) (node (node (lf 12819095703) (lf 1117018063993864244) (lf 12819095703) (lf 12819095703)) (node (lf 1026937276495052932) (lf 1130494775062216712) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2007253) (lf 6125012669280108625942) (lf 2007253) (lf 2007253)) (lf 6641602569237720039448)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819738698957897752) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 8412580088802280210486) (lf 2886000675) (lf 2886000675)) (node (lf 58829979607107) (lf 137998105100300) (lf 58829979607107) (lf 58829979607107)) (node (lf 17248821441) (lf 118757322850326) (lf 17248821441) (lf 17248821441))) (node (node (lf 1155085) (lf 1117019161626460184) (lf 1155085) (lf 1155085)) (node (lf 90068884532267569981440010) (lf 136353669611578) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48384216547396) (lf 1130496976098770982) (lf 48384216547396) (lf 48384216547396)) (node (lf 3260721) (lf 8781505953182282924068) (lf 3260721) (lf 3260721))) (node (node (lf 29139004465171) (lf 1035913683316555804) (lf 29139004465171) (lf 29139004465171)) (node (lf 3557187603) (lf 136353132675144) (lf 3557187603) (lf 3557187603)) (node (lf 123710025195727) (lf 9127067656) (lf 123710025195727) (lf 123710025195727)) (lf 94567328710700)) (node (node (lf 50031738740763) (lf 136350985486380) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362584112) (lf 116555749605460) (lf 4362584112) (lf 4362584112)) (node (lf 15906480301) (lf 96766418878476) (lf 15906480301) (lf 15906480301)) (lf 16644104264))) (node (node (node (lf 7158066364012550996100) (lf 83570400378904) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773132750418740527108) (lf 8043735279319965663286) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 42336231399437) (lf 1130488178931875862) (lf 42336231399437) (lf 42336231399437)) (node (lf 3326217) (lf 8191102050933888303130) (lf 3326217) (lf 3326217))) (node (node (lf 385055) (lf 8486313007608072929308) (lf 385055) (lf 385055)) (node (lf 130303739125901) (lf 126451354222650) (lf 130303739125901) (lf 130303739125901)) (node (lf 5570617367) (lf 1130514568553513002) (lf 5570617367) (lf 5570617367)) (node (lf 3162443) (lf 118758665027626) (lf 3162443) (lf 3162443))) (node (node (lf 117108525703317) (lf 8412535047308448284716) (lf 117108525703317) (lf 117108525703317)) (node (lf 134152566751380) (lf 1035953265466703944) (lf 134152566751380) (lf 134152566751380)) (node (lf 140752589668568) (lf 7231979435594699227144) (lf 140752589668568) (lf 140752589668568)) (lf 1026919677798285323)) (node (node (lf 18143888236557) (lf 1116998272784269364) (lf 18143888236557) (lf 18143888236557)) (node (lf 6644392003) (lf 136354072445018) (lf 6644392003) (lf 6644392003)) (node (lf 131407076245678) (lf 1071933684510670860) (lf 131407076245678) (lf 131407076245678)) (lf 136354475335776))) (node (node (node (lf 10000375941) (lf 83569997840408) (lf 10000375941) (lf 10000375941)) (node (lf 125906229436549) (lf 1026920777712959542) (lf 125906229436549) (lf 125906229436549)) (node (lf 5302214727) (lf 1130494776270176282) (lf 5302214727) (lf 5302214727)) (node (lf 3326229) (lf 11140382752) (lf 3326229) (lf 3326229))) (node (node (lf 7600842271574581133446) (lf 7822284264148849655836) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228243495) (lf 8265096213702441074752) (lf 4228243495) (lf 4228243495)) (node (lf 136903762026649) (lf 16845979722) (lf 136903762026649) (lf 136903762026649)) (node (lf 702645114081869848) (lf 111063425695806) (lf 702645114081869848) (lf 702645114081869848))) (node (node (lf 2080579607) (lf 918828887084433452) (lf 2080579607) (lf 2080579607)) (node (lf 1107986125593821334) (lf 8265123241897275113548) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6778798116) (lf 675616912067182604) (lf 6778798116) (lf 6778798116)) (lf 119852807700491)) (node (node (lf 2214846487) (lf 8265123228703135580212) (lf 2214846487) (lf 2214846487)) (node (lf 97926681115941660810297348) (lf 136354743533668) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2023651) (lf 90169885884436) (lf 2023651) (lf 2023651)) (lf 6346382606463792283672))) (node (node (node (lf 9739988966106397196292) (lf 8265123213309972791320) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11208532105) (lf 112155286896698) (lf 11208532105) (lf 11208532105)) (node (lf 12396644405983100600336) (lf 138001460477984) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 3195173) (lf 1071961172301299744) (lf 3195173) (lf 3195173))) (node (node (lf 1204243) (lf 8412670146501176623132) (lf 1204243) (lf 1204243)) (node (lf 62126769446957) (lf 1117015865775882304) (lf 62126769446957) (lf 62126769446957)) (node (lf 122610245066955) (lf 1130525565817438282) (lf 122610245066955) (lf 122610245066955)) (node (lf 85771235573788) (lf 130856380121176) (lf 85771235573788) (lf 85771235573788))) (node (node (lf 18143619751945) (lf 1117009267363840044) (lf 18143619751945) (lf 18143619751945)) (node (lf 4362592311) (lf 8412697198885266473044) (lf 4362592311) (lf 4362592311)) (node (lf 1108016365720846502) (lf 738667307118886924) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 1026926274868150283)) (node (node (lf 53330676293663) (lf 98963563561012) (lf 53330676293663) (lf 53330676293663)) (node (lf 6912794691) (lf 16845438984) (lf 6912794691) (lf 6912794691)) (node (lf 16577781943) (lf 8191048005539336503318) (lf 16577781943) (lf 16577781943)) (lf 7822194189957278826520)))) (node (node (node (node (lf 1335429) (lf 8043600154838469885976) (lf 1335429) (lf 1335429)) (node (lf 12013838499) (lf 918834384642572342) (lf 12013838499) (lf 12013838499)) (node (lf 99740291233317385788735498) (lf 1130485979774369812) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 3195139) (lf 7453340372176197894166) (lf 3195139) (lf 3195139))) (node (node (lf 81000834017446539126980612) (lf 6641602571436743295004) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95668988559498) (lf 119853881704506) (lf 95668988559498) (lf 95668988559498)) (node (lf 48384216432660) (lf 1130507971215212582) (lf 48384216432660) (lf 48384216432660)) (node (lf 3309887) (lf 107763280150566) (lf 3309887) (lf 3309887))) (node (node (lf 46732801187861) (lf 136349911695388) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170915) (lf 116555346772040) (lf 12148170915) (lf 12148170915)) (node (lf 123160269373598) (lf 7010501413119470108680) (lf 123160269373598) (lf 123160269373598)) (lf 1026915279751708683)) (node (node (lf 85232590957989897477251082) (lf 8412535051706494795828) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 141300197744817) (lf 8486511200076538052698) (lf 141300197744817) (lf 141300197744817)) (node (lf 7584211051) (lf 111060070252556) (lf 7584211051) (lf 7584211051)) (lf 1026937272333533268))) (node (node (node (lf 2483101701) (lf 8043645190834743672856) (lf 2483101701) (lf 2483101701)) (node (lf 12148056227) (lf 1117009268034928694) (lf 12148056227) (lf 12148056227)) (node (lf 130305886871693) (lf 1130496975025029142) (lf 130305886871693) (lf 130305886871693)) (node (lf 3260685) (lf 96767358402586) (lf 3260685) (lf 3260685))) (node (node (lf 1302673) (lf 7084369465202851627036) (lf 1302673) (lf 1302673)) (node (lf 1062946280693907620) (lf 16643915834) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 51682952658966) (lf 16443113520) (lf 51682952658966) (lf 51682952658966)) (node (lf 3178833) (lf 7453340383171314171946) (lf 3178833) (lf 3178833))) (node (node (lf 99516339626117) (lf 94562832302124) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638307680295) (lf 126450951569480) (lf 34638307680295) (lf 34638307680295)) (node (lf 6913040483) (lf 8191210127429340741640) (lf 6913040483) (lf 6913040483)) (lf 100059450884107)) (node (node (lf 17594132414484) (lf 1026919677798449204) (lf 17594132414484) (lf 17594132414484)) (node (lf 14161633475) (lf 1026943867859796064) (lf 14161633475) (lf 14161633475)) (node (lf 7584210993) (lf 8781650055176219508748) (lf 7584210993) (lf 7584210993)) (lf 136354743484423))) (node (node (node (lf 13221666949) (lf 8043699234030272217112) (lf 13221666949) (lf 13221666949)) (node (lf 10846928735012479320070) (lf 1035927977370370102) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7449731143) (lf 1130507970409906202) (lf 7449731143) (lf 7449731143)) (node (lf 3293463) (lf 12751192096) (lf 3293463) (lf 3293463))) (node (node (lf 3288473613) (lf 864776897476165660) (lf 3288473613) (lf 3288473613)) (node (lf 11879702695) (lf 954868681635692608) (lf 11879702695) (lf 11879702695)) (node (lf 1117015867454554264) (lf 16846274670) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 83572212318232) (lf 13153910852) (lf 83572212318232) (lf 83572212318232))) (node (node (lf 100615985504407) (lf 1026915279751938092) (lf 100615985504407) (lf 100615985504407)) (node (lf 34638576115739) (lf 1117015866581188684) (lf 34638576115739) (lf 34638576115739)) (node (lf 15906676933) (lf 7010438364923710062604) (lf 15906676933) (lf 15906676933)) (lf 126453166161978)) (node (node (lf 4228112411) (lf 1117012566435643444) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182403) (lf 136354877800550) (lf 125908377182403) (lf 125908377182403)) (node (lf 2056403) (lf 107762072190996) (lf 2056403) (lf 2056403)) (lf 702645109585575960))) (node (node (node (lf 9731907717) (lf 1117012564556595224) (lf 9731907717) (lf 9731907717)) (node (lf 1368201) (lf 126450682888250) (lf 1368201) (lf 1368201)) (node (lf 1728595) (lf 138003608223776) (lf 1728595) (lf 1728595)) (node (lf 3211559) (lf 93469494558756) (lf 3211559) (lf 3211559))) (node (node (lf 3422773267) (lf 8265123215508996046876) (lf 3422773267) (lf 3422773267)) (node (lf 91882494649641645491191824) (lf 1117018064799170624) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1126021967331868874) (lf 7010393326728413020168) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 954848888546885643) (lf 8781532989073698357310) (lf 954848888546885643) (lf 954848888546885643))) (node (node (lf 396334361072549896) (lf 1117012565898772524) (lf 396334361072549896) (lf 396334361072549896)) (node (lf 4228341815) (lf 1117012568583127124) (lf 4228341815) (lf 4228341815)) (node (lf 2040037) (lf 76970511826956) (lf 2040037) (lf 2040037)) (lf 112159246352456)) (node (node (lf 53330676293661) (lf 100060390441014) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933166964805) (lf 1130522262853320712) (lf 48933166964805) (lf 48933166964805)) (node (lf 2056411) (lf 82468069965846) (lf 2056411) (lf 2056411)) (lf 8486276976612030644248))))) (node (node (node (node (node (lf 155653) (lf 810731500642664472) (lf 155653) (lf 155653)) (node (lf 87046201075363972919820312) (lf 1035927976698921014) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 5973286981) (lf 137998104789004) (lf 5973286981) (lf 5973286981)) (node (lf 7449862207) (lf 93468555034646) (lf 7449862207) (lf 7449862207))) (node (node (lf 221195) (lf 1117015863091527704) (lf 221195) (lf 221195)) (node (lf 96768164659336) (lf 981896874993221690) (lf 96768164659336) (lf 96768164659336)) (node (lf 14698586323) (lf 16443015204) (lf 14698586323) (lf 14698586323)) (node (lf 3162411) (lf 11006427172) (lf 3162411) (lf 3162411))) (node (node (lf 14161191059) (lf 8412724189696705167388) (lf 14161191059) (lf 14161191059)) (node (lf 11879686289) (lf 136352327614528) (lf 11879686289) (lf 11879686289)) (node (lf 1826911) (lf 693629111553441800) (lf 1826911) (lf 1826911)) (node (lf 136349911965724) (lf 8191327250706466537534) (lf 136349911965724) (lf 136349911965724))) (node (node (lf 84122707067016) (lf 1026915280557473836) (lf 84122707067016) (lf 84122707067016)) (node (lf 105565935550638) (lf 8486529211176512684116) (lf 105565935550638) (lf 105565935550638)) (node (lf 58830516477995) (lf 91268860657676) (lf 58830516477995) (lf 58830516477995)) (lf 125353386082376))) (node (node (node (lf 1597575) (lf 1116992773347000344) (lf 1597575) (lf 1597575)) (node (lf 12013887651) (lf 100062672257078) (lf 12013887651) (lf 12013887651)) (node (lf 927853687049044106) (lf 1130500273425743892) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 3318163) (lf 8191327228716233981974) (lf 3318163) (lf 3318163))) (node (node (lf 112711552966797) (lf 774704905331245084) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055082509) (lf 123152416636986) (lf 26941055082509) (lf 26941055082509)) (node (lf 1098997070630109332) (lf 1130525563401519142) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3342661) (lf 130853024677926) (lf 3342661) (lf 3342661))) (node (node (lf 99516071190675) (lf 8412526040109193527340) (lf 99516071190675) (lf 99516071190675)) (node (lf 1482805) (lf 119854284357704) (lf 1482805) (lf 1482805)) (node (lf 6510338137) (lf 104462731952136) (lf 6510338137) (lf 6510338137)) (lf 136350985707564)) (node (node (lf 711654513434574986) (lf 1026919677798334516) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 17181450416) (lf 1026940568922259546) (lf 17181450416) (lf 17181450416)) (node (lf 7449960551) (lf 855760899712466956) (lf 7449960551) (lf 7449960551)) (lf 119853881704459))) (node (node (node (lf 2483200005) (lf 864774698855563288) (lf 2483200005) (lf 2483200005)) (node (lf 11611185285) (lf 1117012566569861174) (lf 11611185285) (lf 11611185285)) (node (lf 1062962225558880396) (lf 1130511268676403222) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3244303) (lf 118757591285786) (lf 3244303) (lf 3244303))) (node (node (lf 1695883) (lf 819740901605031964) (lf 1695883) (lf 1695883)) (node (lf 3288719403) (lf 105560230395968) (lf 3288719403) (lf 3288719403)) (node (lf 5973385241) (lf 1130522265537675312) (lf 5973385241) (lf 5973385241)) (node (lf 3342673) (lf 11811733552) (lf 3342673) (lf 3342673))) (node (node (lf 7822122132367603810436) (lf 136350985044012) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105015642841239) (lf 16643915848) (lf 105015642841239) (lf 105015642841239)) (node (lf 15369789603) (lf 972852292208869384) (lf 15369789603) (lf 15369789603)) (lf 1008906381149601846)) (node (node (lf 86321998758028) (lf 8412634130898297126964) (lf 86321998758028) (lf 86321998758028)) (node (lf 46734412161093) (lf 123152819372128) (lf 46734412161093) (lf 46734412161093)) (node (lf 6577340466) (lf 84672327663636) (lf 6577340466) (lf 6577340466)) (lf 136354878021734))) (node (node (node (lf 188423) (lf 8043735262827291246616) (lf 188423) (lf 188423)) (node (lf 12282290339) (lf 954868679756480570) (lf 12282290339) (lf 12282290339)) (node (lf 130856783569098) (lf 1130534358689366042) (lf 130856783569098) (lf 130856783569098)) (node (lf 3326235) (lf 14898937888) (lf 3326235) (lf 3326235))) (node (node (lf 3288604689) (lf 1026906483658915868) (lf 3288604689) (lf 3288604689)) (node (lf 16040452267) (lf 981890278997311552) (lf 16040452267) (lf 16040452267)) (node (lf 52232909905995) (lf 1130534361105285182) (lf 52232909905995) (lf 52232909905995)) (node (lf 1008889888475185176) (lf 13556596806) (lf 1008889888475185176) (lf 1008889888475185176))) (node (node (lf 819742003734659206) (lf 8412634126500250615852) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34088820228122) (lf 1035940071595622476) (lf 34088820228122) (lf 34088820228122)) (node (lf 61029808365607) (lf 6272586616372495335436) (lf 61029808365607) (lf 61029808365607)) (lf 9329049658)) (node (node (lf 10671579287) (lf 1117015864970575924) (lf 10671579287) (lf 10671579287)) (node (lf 1026937276964839618) (lf 1130488177992351752) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 9224480056518695862450) (lf 8191210134026410508308) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 702645111867277336)))) (node (node (node (node (lf 286739) (lf 8486313005409049673752) (lf 286739) (lf 286739)) (node (lf 1335331) (lf 864791188845625398) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 1130500272888872972) (lf 1663051) (lf 1663051)) (node (lf 7382745150) (lf 107762206408726) (lf 7382745150) (lf 7382745150))) (node (node (lf 1269899) (lf 1117018062114816024) (lf 1269899) (lf 1269899)) (node (lf 90067113590792198824411146) (lf 1026937269984591930) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698569875) (lf 1130514568150859812) (lf 14698569875) (lf 14698569875)) (node (lf 3178801) (lf 7231979450987862016036) (lf 3178801) (lf 3178801))) (node (node (lf 12013756563) (lf 1117015863359963164) (lf 12013756563) (lf 12013756563)) (node (lf 3691421747) (lf 1035940071326974024) (lf 3691421747) (lf 3691421747)) (node (lf 778331) (lf 7010456377123196321800) (lf 778331) (lf 778331)) (node (lf 864785690750451723) (lf 999906875724578884) (lf 864785690750451723) (lf 864785690750451723))) (node (node (lf 118757524668552) (lf 1117019162968637484) (lf 118757524668552) (lf 118757524668552)) (node (lf 105015575691422) (lf 1035944469642133588) (lf 105015575691422) (lf 105015575691422)) (node (lf 58830449360938) (lf 765688907164893196) (lf 58830449360938) (lf 58830449360938)) (lf 9060565064))) (node (node (node (lf 1335443) (lf 954846689523875864) (lf 1335443) (lf 1335443)) (node (lf 55528894275619) (lf 8043699250522946633782) (lf 55528894275619) (lf 55528894275619)) (node (lf 1679437) (lf 1130514567077117972) (lf 1679437) (lf 1679437)) (node (lf 3227913) (lf 855768595756744730) (lf 3227913) (lf 3227913))) (node (node (lf 7527046286980775231620) (lf 810733699665920028) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318390292645) (lf 125351842578490) (lf 97318390292645) (lf 97318390292645)) (node (lf 6376071239) (lf 1130507971483648042) (lf 6376071239) (lf 6376071239)) (node (lf 3260743) (lf 104465013653546) (lf 3260743) (lf 3260743))) (node (node (lf 117110136283283) (lf 7084369473998944649260) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557064724) (lf 123152416637000) (lf 3557064724) (lf 3557064724)) (node (lf 141302345490649) (lf 118756383326216) (lf 141302345490649) (lf 141302345490649)) (lf 918833285130780683)) (node (node (lf 981871590588432522) (lf 8043645206227906461748) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5033746499) (lf 1035947768579670106) (lf 5033746499) (lf 5033746499)) (node (lf 7449927759) (lf 8781505939988143390732) (lf 7449927759) (lf 7449927759)) (lf 1026943869403299936))) (node (node (node (lf 10000343173) (lf 1008889885857742872) (lf 10000343173) (lf 10000343173)) (node (lf 15369281669) (lf 1008906379606097974) (lf 15369281669) (lf 15369281669)) (node (lf 647239) (lf 1130534358420930582) (lf 647239) (lf 647239)) (node (lf 3178773) (lf 8191327230915257237530) (lf 3178773) (lf 3178773))) (node (node (lf 1433759) (lf 85769423634460) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 8265060184905422045248) (lf 3154468903) (lf 3154468903)) (node (lf 53332287332425) (lf 16845930564) (lf 53332287332425) (lf 53332287332425)) (node (lf 3187075) (lf 130853695766576) (lf 3187075) (lf 3187075))) (node (node (lf 7822230220957885309060) (lf 8412580083304722071596) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 855784546461073558) (lf 8486457149184428113996) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1876069) (lf 81373255860236) (lf 1876069) (lf 1876069)) (lf 9060286522)) (node (node (lf 10537304204) (lf 8486457135990288580660) (lf 10537304204) (lf 10537304204)) (node (lf 55530505150469) (lf 1035953266137808996) (lf 55530505150469) (lf 55530505150469)) (node (lf 2007251) (lf 9932374036) (lf 2007251) (lf 2007251)) (lf 16644104304))) (node (node (node (lf 1237127) (lf 954846691000483864) (lf 1237127) (lf 1237127)) (node (lf 127005875298467) (lf 105560230330426) (lf 127005875298467) (lf 127005875298467)) (node (lf 7583932489) (lf 138000520839200) (lf 7583932489) (lf 7583932489)) (node (lf 3277089) (lf 909831583300042784) (lf 3277089) (lf 3277089))) (node (node (lf 11879456909) (lf 8412634117704157593628) (lf 11879456909) (lf 11879456909)) (node (lf 8781505959783715651750) (lf 8486511185782886891584) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 51683154083866) (lf 138002265882694) (lf 51683154083866) (lf 51683154083866)) (node (lf 83571944325144) (lf 118760812511306) (lf 83571944325144) (lf 83571944325144))) (node (node (lf 18143619768329) (lf 8412670155297269645356) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738356244527) (lf 136353132920908) (lf 35738356244527) (lf 35738356244527)) (node (lf 16040911075) (lf 7453178237092054122508) (lf 16040911075) (lf 16040911075)) (lf 105557948629003)) (node (node (lf 14966579351) (lf 1035926877456089140) (lf 14966579351) (lf 14966579351)) (node (lf 1026937276964839556) (lf 1130496974085505032) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 2007221) (lf 84672461881366) (lf 2007221) (lf 2007221)) (lf 6715389545532692463640)))) (node (node (node (node (lf 1106053) (lf 7084369463003828371480) (lf 1106053) (lf 1106053)) (node (lf 3422904355) (lf 8486367065097252634678) (lf 3422904355) (lf 3422904355)) (node (lf 99739700883462732043010058) (lf 1130514566540247052) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 141303889002688) (lf 122055857782806) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 42334217805837) (lf 83570400772120) (lf 42334217805837) (lf 42334217805837)) (node (lf 783720904639398026) (lf 1008926169741606970) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 48384216547348) (lf 1130500274633703462) (lf 48384216547348) (lf 48384216547348)) (node (lf 3309873) (lf 93469628776486) (lf 3309873) (lf 3309873))) (node (node (lf 29139004497941) (lf 1035913683719208988) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959873587) (lf 1008922871206674504) (lf 3959873587) (lf 3959873587)) (node (lf 123710025195679) (lf 855758700152094728) (lf 123710025195679) (lf 123710025195679)) (lf 954857688331354156)) (node (node (lf 50031738707987) (lf 819754093060210740) (lf 50031738707987) (lf 50031738707987)) (node (lf 4362584096) (lf 136353669791828) (lf 4362584096) (lf 4362584096)) (node (lf 130307430383788) (lf 7969786150348663422988) (lf 130307430383788) (lf 130307430383788)) (lf 112157300195339))) (node (node (node (lf 1089541) (lf 136349642866712) (lf 1089541) (lf 1089541)) (node (lf 10773348923200854310916) (lf 8412670160794827784246) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5167947789) (lf 137998775877654) (lf 5167947789) (lf 5167947789)) (node (lf 3178765) (lf 93468823470106) (lf 3178765) (lf 3178765))) (node (node (lf 81605370723245044590002182) (lf 810733702350274588) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390243469) (lf 136354877718586) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375923735) (lf 1130522265135022122) (lf 6375923735) (lf 6375923735)) (node (lf 3195211) (lf 122057199960106) (lf 3195211) (lf 3195211))) (node (node (lf 99516071190661) (lf 819749697295401004) (lf 99516071190661) (lf 99516071190661)) (node (lf 1098977826827436180) (lf 125351439925320) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 17181712606) (lf 855758700689211400) (lf 17181712606) (lf 17181712606)) (lf 98963160465419)) (node (node (lf 15944730714125) (lf 918833285130944564) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624713411) (lf 136354072494170) (lf 13624713411) (lf 13624713411)) (node (lf 16040706222) (lf 8191264172823892541452) (lf 16040706222) (lf 16040706222)) (lf 1035953267681312868))) (node (node (node (lf 11074117765) (lf 83570400493592) (lf 11074117765) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 1026920778115612726) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6375989323) (lf 1130496975293464602) (lf 6375989323) (lf 6375989323)) (node (lf 3162391) (lf 855775192826560544) (lf 3162391) (lf 3162391))) (node (node (lf 1187857) (lf 8265006121918684200988) (lf 1187857) (lf 1187857)) (node (lf 7449468967) (lf 8412670166292385923136) (lf 7449468967) (lf 7449468967)) (node (lf 136904298930329) (lf 16443441240) (lf 136904298930329) (lf 136904298930329)) (node (lf 774702701744422923) (lf 118760007204926) (lf 774702701744422923) (lf 774702701744422923))) (node (node (lf 3691192343) (lf 954857684640268332) (lf 3691192343) (lf 3691192343)) (node (lf 1107989974220062870) (lf 981896876067078220) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 55531914428452) (lf 6124994649384040972300) (lf 55531914428452) (lf 55531914428452)) (lf 119856096297018)) (node (node (lf 4228128799) (lf 8412697181293080428596) (lf 4228128799) (lf 4228128799)) (node (lf 97926681115943860034904068) (lf 136354743582820) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 2023635) (lf 91269397528596) (lf 2023635) (lf 2023635)) (lf 6715317487938654404632))) (node (node (node (lf 79791760533807327459983364) (lf 8412697165899917639704) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1368229) (lf 119852807815226) (lf 1368229) (lf 1368229)) (node (lf 12396716463577138528272) (lf 138001863180320) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 3227941) (lf 122052099489824) (lf 3227941) (lf 3227941))) (node (node (lf 1543675923) (lf 8486457122796149047324) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446929) (lf 8486529200181396406336) (lf 62126769446929) (lf 62126769446929)) (node (lf 122610245066907) (lf 1130534361910591562) (lf 122610245066907) (lf 122610245066907)) (node (lf 864776894657298443) (lf 130856782774366) (lf 864776894657298443) (lf 864776894657298443))) (node (node (lf 48930482233365) (lf 8265123224305089069100) (lf 48930482233365) (lf 48930482233365)) (node (lf 4362592303) (lf 8486484175180238897236) (lf 4362592303) (lf 4362592303)) (node (lf 16711999717) (lf 747674506507845644) (lf 16711999717) (lf 16711999717)) (lf 105560230330379)) (node (node (lf 35736342732825) (lf 136351522308148) (lf 35736342732825) (lf 35736342732825)) (node (lf 6912860231) (lf 1130507969201946632) (lf 6912860231) (lf 6912860231)) (node (lf 16712130777) (lf 747680004065984534) (lf 16712130777) (lf 16712130777)) (lf 8043555118842196099096)))) (node (node (node (node (lf 1597573) (lf 8264961083723387158552) (lf 1597573) (lf 1597573)) (node (lf 15235063971) (lf 954863182198407222) (lf 15235063971) (lf 15235063971)) (node (lf 120410416455883) (lf 137998641659924) (lf 120410416455883) (lf 120410416455883)) (node (lf 3227907) (lf 8191210135125922136086) (lf 3227907) (lf 3227907))) (node (node (lf 112710479126669) (lf 774704902646890524) (lf 112710479126669) (lf 112710479126669)) (node (lf 1417261) (lf 119854284357690) (lf 1417261) (lf 1417261)) (node (lf 119311307530437) (lf 1130511269750145062) (lf 119311307530437) (lf 119311307530437)) (node (lf 3350935) (lf 11140644902) (lf 3350935) (lf 3350935))) (node (node (lf 83417800140907063963435012) (lf 136349911744540) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12148170899) (lf 116555749425224) (lf 12148170899) (lf 12148170899)) (node (lf 1008928926708908190) (lf 91268592222216) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 1035922481624170540)) (node (node (lf 85232590957989897410068490) (lf 819754095744565300) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953567408) (lf 1008926170412744794) (lf 12953567408) (lf 12953567408)) (node (lf 7584211047) (lf 118756651761676) (lf 7584211047) (lf 7584211047)) (lf 116557561544788))) (node (node (node (lf 4630585349) (lf 8265006119719660945432) (lf 4630585349) (lf 4630585349)) (node (lf 15369281699) (lf 8265123229802647207990) (lf 15369281699) (lf 15369281699)) (node (lf 130305886822541) (lf 1130500273559961622) (lf 130305886822541) (lf 130305886822541)) (node (lf 3293453) (lf 104463939911706) (lf 3293453) (lf 3293453))) (node (node (lf 1433745) (lf 7822239228152575868956) (lf 1433745) (lf 1433745)) (node (lf 1062946280693907596) (lf 918839882200711232) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 51682550005782) (lf 16845766704) (lf 51682550005782) (lf 51682550005782)) (node (lf 3211601) (lf 7969849217236121141290) (lf 3211601) (lf 3211601))) (node (node (lf 117108525670533) (lf 954857684640153644) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638307680279) (lf 126451354222664) (lf 34638307680279) (lf 34638307680279)) (node (lf 7181475939) (lf 8781505937789120135176) (lf 7181475939) (lf 7181475939)) (lf 100064886734902)) (node (node (lf 17594132414476) (lf 1035926877187407924) (lf 17594132414476) (lf 17594132414476)) (node (lf 15235375299) (lf 1117018066946654304) (lf 15235375299) (lf 15235375299)) (node (lf 7584202800) (lf 5682272796012252938260) (lf 7584202800) (lf 7584202800)) (lf 136354743484427))) (node (node (node (lf 13221798021) (lf 8265060162915189489688) (lf 13221798021) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 1117019163639726134) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449862223) (lf 1130511268944838682) (lf 7449862223) (lf 7449862223)) (node (lf 3162395) (lf 13153894432) (lf 3162395) (lf 3162395))) (node (node (lf 139277) (lf 1116998271173656604) (lf 139277) (lf 139277)) (node (lf 12819243183) (lf 1117009268706017344) (lf 12819243183) (lf 12819243183)) (node (lf 136354006204568) (lf 1130511271360757822) (lf 136354006204568) (lf 136354006204568)) (node (lf 83571943997464) (lf 111063828348996) (lf 83571943997464) (lf 83571943997464))) (node (node (lf 6715326495144419672198) (lf 1035922479140896812) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638576050203) (lf 8486529206778466173004) (lf 34638576050203) (lf 34638576050203)) (node (lf 15906676901) (lf 675616914617319436) (lf 15906676901) (lf 15906676901)) (lf 7114014727)) (node (node (lf 6375596059) (lf 8412724202890844700724) (lf 6375596059) (lf 6375596059)) (node (lf 125908377247941) (lf 16643915882) (lf 125908377247941) (lf 125908377247941)) (node (lf 2056371) (lf 9932685332) (lf 2056371) (lf 2056371)) (lf 7822122132363240767512))) (node (node (node (lf 10268778629) (lf 8412724187497681911832) (lf 10268778629) (lf 10268778629)) (node (lf 11879620745) (lf 7114129466) (lf 11879620745) (lf 11879620745)) (node (lf 696403) (lf 138004682096672) (lf 696403) (lf 696403)) (node (lf 3227943) (lf 7969759141945038684196) (lf 3227943) (lf 3227943))) (node (node (lf 5570256915) (lf 8412697168098940895260) (lf 5570256915) (lf 5570256915)) (node (lf 11216124835161333678096) (lf 1035933474525855808) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1126021967331868826) (lf 81372987424776) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 981870490002604060) (lf 972881979022819390) (lf 981870490002604060) (lf 981870490002604060))) (node (node (lf 84122774184073) (lf 8412724198492798189612) (lf 84122774184073) (lf 84122774184073)) (node (lf 96111964126363120197550110) (lf 8486511196778003169364) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 16644882660) (lf 909804095509102604) (lf 16644882660) (lf 16644882660)) (lf 116553870278663)) (node (node (lf 35736342700049) (lf 954863182198292534) (lf 35736342700049) (lf 35736342700049)) (node (lf 40136939708425) (lf 1130525561388253192) (lf 40136939708425) (lf 40136939708425)) (node (lf 2105595) (lf 909809593067241494) (lf 2105595) (lf 2105595)) (lf 774702706307989528))))) (node (node (node (node (node (lf 286725) (lf 7822230218754297856024) (lf 286725) (lf 286725)) (node (lf 87046201075363972919820304) (lf 100062672142390) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4899512329) (lf 1130493675819008012) (lf 4899512329) (lf 4899512329)) (node (lf 901214) (lf 7010528442413815775254) (lf 901214) (lf 901214))) (node (node (lf 352267) (lf 8486529178191163850776) (lf 352267) (lf 352267)) (node (lf 1400875) (lf 1026932871938015290) (lf 1400875) (lf 1400875)) (node (lf 14295916739) (lf 16845668388) (lf 14295916739) (lf 14295916739)) (node (lf 3195179) (lf 118758262374436) (lf 3195179) (lf 3195179))) (node (node (lf 10403111059) (lf 8486511165991677591580) (lf 10403111059) (lf 10403111059)) (node (lf 12953460881) (lf 136352327663680) (lf 12953460881) (lf 12953460881)) (node (lf 6510338139) (lf 6051225685288554807304) (lf 6510338139) (lf 6510338139)) (node (lf 810742494416699403) (lf 8781623061066245931070) (lf 810742494416699403) (lf 810742494416699403))) (node (node (lf 118757524684948) (lf 1117018063456993324) (lf 118757524684948) (lf 118757524684948)) (node (lf 105565935550622) (lf 1026937270387376212) (lf 105565935550622) (lf 105565935550622)) (node (lf 60480320979018) (lf 7010510422517748121612) (lf 60480320979018) (lf 60480320979018)) (lf 125351037042699))) (node (node (node (lf 1204363) (lf 864774695634288664) (lf 1204363) (lf 1204363)) (node (lf 15235113123) (lf 100063074910262) (lf 15235113123) (lf 15235113123)) (node (lf 981897982156300426) (lf 16845537300) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 3350935) (lf 738675003700281370) (lf 3350935) (lf 3350935))) (node (node (lf 6346382602072256233604) (lf 1116987276057215004) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26391299309604) (lf 123152819290170) (lf 26391299309604) (lf 26391299309604)) (node (lf 1098995421161226388) (lf 1130534359494672422) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3162439) (lf 7231979452087373643814) (lf 3162439) (lf 3162439))) (node (node (lf 117108257235091) (lf 810742498443296812) (lf 117108257235091) (lf 117108257235091)) (node (lf 29140413874196) (lf 136354072313928) (lf 29140413874196) (lf 29140413874196)) (node (lf 6510338081) (lf 107761266884616) (lf 6510338081) (lf 6510338081)) (lf 864790088797028363)) (node (node (lf 8043492070650799079562) (lf 1035926877187293236) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1597507) (lf 1026940569324912730) (lf 1597507) (lf 1597507)) (node (lf 61030076833871) (lf 7453340366678639755276) (lf 61030076833871) (lf 61030076833871)) (lf 119856096428122))) (node (node (node (lf 4630683653) (lf 1116998270905221144) (lf 4630683653) (lf 4630683653)) (node (lf 15369347237) (lf 8412724203990356328502) (lf 15369347237) (lf 15369347237)) (node (lf 129756131000460) (lf 137998776188950) (lf 129756131000460) (lf 129756131000460)) (node (lf 3260687) (lf 122056126218266) (lf 3260687) (lf 3260687))) (node (node (lf 1302663) (lf 864776894657544220) (lf 1302663) (lf 1302663)) (node (lf 3288719399) (lf 105560633049152) (lf 3288719399) (lf 3288719399)) (node (lf 6510288969) (lf 1130525564072607792) (lf 6510288969) (lf 6510288969)) (node (lf 3318163) (lf 111062486171696) (lf 3318163) (lf 3318163))) (node (node (lf 7822230220957885309074) (lf 864785691287486508) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 100617327796375) (lf 8043735291414593568844) (lf 100617327796375) (lf 100617327796375)) (node (lf 15504007363) (lf 999873890375745544) (lf 15504007363) (lf 15504007363)) (lf 100064618741814)) (node (node (lf 10537353364) (lf 1117004869854134324) (lf 10537353364) (lf 10537353364)) (node (lf 55530505183301) (lf 136354475098208) (lf 55530505183301) (lf 55530505183301)) (node (lf 2023669) (lf 7010456383720266088468) (lf 2023669) (lf 2023669)) (lf 7517061131))) (node (node (node (lf 319495) (lf 8265096191712208519192) (lf 319495) (lf 319495)) (node (lf 12282355879) (lf 981890277923356730) (lf 12282355879) (lf 12282355879)) (node (lf 7583948873) (lf 137999715434528) (lf 7583948873) (lf 7583948873)) (node (lf 3178785) (lf 15972810784) (lf 3178785) (lf 3178785))) (node (node (lf 270353) (lf 85769021095964) (lf 270353) (lf 270353)) (node (lf 12819226791) (lf 981890279399964736) (lf 12819226791) (lf 12819226791)) (node (lf 52232909840411) (lf 138001863196740) (lf 52232909840411) (lf 52232909840411)) (node (lf 1008889888743620632) (lf 14496235590) (lf 1008889888743620632) (lf 1008889888743620632))) (node (node (lf 1253401) (lf 8486421102795223040044) (lf 1253401) (lf 1253401)) (node (lf 32438948806682) (lf 1035940071998275660) (lf 32438948806682) (lf 32438948806682)) (node (lf 61029808136231) (lf 84671790792716) (lf 61029808136231) (lf 61029808136231)) (lf 16643473415)) (node (node (lf 12819095707) (lf 8486529193584326639668) (lf 12819095707) (lf 12819095707)) (node (lf 954875284410613892) (lf 137997836353544) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2040053) (lf 972858889278636052) (lf 2040053) (lf 2040053)) (lf 702645112269930520)))) (node (node (node (node (lf 548883) (lf 810731503327019032) (lf 548883) (lf 548883)) (node (lf 2617548835) (lf 7822284278442500816950) (lf 2617548835) (lf 2617548835)) (node (lf 58829979623499) (lf 16442818572) (lf 58829979623499) (lf 58829979623499)) (node (lf 17249018081) (lf 10066903062) (lf 17249018081) (lf 17249018081))) (node (node (lf 1400971) (lf 1035911484293300248) (lf 1400971) (lf 1400971)) (node (lf 90068884478223274941366282) (lf 1035944469373550650) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1744981) (lf 1130525563267301412) (lf 1744981) (lf 1744981)) (node (lf 3211569) (lf 855774093852000292) (lf 3211569) (lf 3211569))) (node (node (lf 14161240211) (lf 1026906484464451612) (lf 14161240211) (lf 14161240211)) (node (lf 3959857203) (lf 112157300195400) (lf 3959857203) (lf 3959857203)) (node (lf 778319) (lf 738665108095631368) (lf 778319) (lf 778319)) (node (lf 94562832187399) (lf 1071967769371164742) (lf 94562832187399) (lf 94562832187399))) (node (node (lf 1269787) (lf 94565517049900) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 1035944470044786772) (lf 1581121) (lf 1581121)) (node (lf 15906676941) (lf 7969759128750899150860) (lf 15906676941) (lf 15906676941)) (lf 7114129419))) (node (node (node (lf 1597587) (lf 1026904284635545624) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 8412634131997808754742) (lf 55528894341157) (lf 55528894341157)) (node (lf 5167996997) (lf 1130525562193559572) (lf 5167996997) (lf 5167996997)) (node (lf 3260681) (lf 84667093221402) (lf 3260681) (lf 3260681))) (node (node (lf 253969) (lf 8043591149838238384156) (lf 253969) (lf 253969)) (node (lf 97318390292621) (lf 136354743484474) (lf 97318390292621) (lf 97318390292621)) (node (lf 5973270551) (lf 1130511270018580522) (lf 5973270551) (lf 5973270551)) (node (lf 3293511) (lf 11409080362) (lf 3293511) (lf 3293511))) (node (node (lf 86321931657349) (lf 819749695013699628) (lf 86321931657349) (lf 86321931657349)) (node (lf 99517816152213) (lf 123152819290184) (lf 99517816152213) (lf 99517816152213)) (node (lf 140752589668568) (lf 122054918258696) (lf 140752589668568) (lf 140752589668568)) (lf 954862082686615563)) (node (node (lf 1286173) (lf 8412580087702768582708) (lf 1286173) (lf 1286173)) (node (lf 5570617411) (lf 1117019166055645274) (lf 5570617411) (lf 5570617411)) (node (lf 16040902862) (lf 909804095509413900) (lf 16040902862) (lf 16040902862)) (lf 123152416636939))) (node (node (node (lf 11074084997) (lf 1026904284635660312) (lf 11074084997) (lf 11074084997)) (node (lf 125906229502117) (lf 1117015865104793654) (lf 125906229502117) (lf 125906229502117)) (node (lf 778319) (lf 137999044313114) (lf 778319) (lf 778319)) (node (lf 3195157) (lf 8781650062872800903194) (lf 3195157) (lf 3195157))) (node (node (lf 1695903) (lf 136349911302172) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 8412634137495366893632) (lf 4228243499) (lf 4228243499)) (node (lf 136904298930389) (lf 2007110) (lf 136904298930389) (lf 136904298930389)) (node (lf 3219847) (lf 7453340386469849055280) (lf 3219847) (lf 3219847))) (node (node (lf 1237015) (lf 864785693569187884) (lf 1237015) (lf 1237015)) (node (lf 1107989974220161190) (lf 954875278705459276) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 55531981545509) (lf 7010429357724455305228) (lf 55531981545509) (lf 55531981545509)) (lf 9328721978)) (node (node (lf 1302559) (lf 954862084565925940) (lf 1302559) (lf 1302559)) (node (lf 97926090784102505085681668) (lf 1117019166726733924) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2007219) (lf 855765297221861396) (lf 2007219) (lf 2007219)) (lf 16643915787))) (node (node (node (lf 1368199) (lf 954846691403137048) (lf 1368199) (lf 1368199)) (node (lf 8486322024707295297670) (lf 105560632983610) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7584096333) (lf 2007072) (lf 7584096333) (lf 7584096333)) (node (lf 3326241) (lf 972881979022753824) (lf 3326241) (lf 3326241))) (node (node (lf 11879456905) (lf 1117004868243521564) (lf 11879456905) (lf 11879456905)) (node (lf 1450033) (lf 1008911876761583680) (lf 1450033) (lf 1450033)) (node (lf 51683154018330) (lf 138003608223814) (lf 51683154018330) (lf 51683154018330)) (node (lf 774704900767711243) (lf 130855440597066) (lf 774704900767711243) (lf 774704900767711243))) (node (node (lf 48930482233367) (lf 8486457131592242069548) (lf 48930482233367) (lf 48930482233367)) (node (lf 35738356244511) (lf 136353132970060) (lf 35738356244511) (lf 35738356244511)) (node (lf 16577847527) (lf 8191048000041778364428) (lf 16577847527) (lf 16577847527)) (lf 981890277923356679)) (node (node (lf 14966841503) (lf 1035926877858742324) (lf 14966841503) (lf 14966841503)) (node (lf 4899528771) (lf 1130500272620437512) (lf 4899528771) (lf 4899528771)) (node (lf 16712130791) (lf 7010456384819777716246) (lf 16712130791) (lf 16712130791)) (lf 774702702684110872)))) (node (node (node (node (lf 1138821) (lf 819738699897421848) (lf 1138821) (lf 1138821)) (node (lf 6644129827) (lf 864791191127326774) (lf 6644129827) (lf 6644129827)) (node (lf 99740291179273090748661770) (lf 1130525561656688652) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 3162371) (lf 130851950936086) (lf 3162371) (lf 3162371))) (node (node (lf 80999653353768227677749252) (lf 136349643259928) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 95669055742090) (lf 1026940568519524410) (lf 95669055742090) (lf 95669055742090)) (node (lf 396363501956268052) (lf 16443031590) (lf 396363501956268052) (lf 396363501956268052)) (node (lf 3244351) (lf 96768163708966) (lf 3244351) (lf 3244351))) (node (node (lf 46731190542357) (lf 1117019161894895644) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959840787) (lf 1026937269984591944) (lf 3959840787) (lf 3959840787)) (node (lf 123160269373646) (lf 6125057697579801018376) (lf 123160269373646) (lf 123160269373646)) (lf 981879286095626284)) (node (node (lf 85231410240267290920763402) (lf 7822239241346715402292) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738289045536) (lf 136353669840980) (lf 35738289045536) (lf 35738289045536)) (node (lf 1957999) (lf 107761535320076) (lf 1957999) (lf 1957999)) (lf 112157702848523))) (node (node (node (lf 872488965) (lf 864774696171208728) (lf 872488965) (lf 872488965)) (node (lf 10773348927598900822020) (lf 8486457137089800208438) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130305886871749) (lf 1130493676490096662) (lf 130305886871749) (lf 130305886871749)) (node (lf 3195149) (lf 7969759136447480545306) (lf 3195149) (lf 3195149))) (node (node (lf 1187979) (lf 1116991674103791644) (lf 1187979) (lf 1187979)) (node (lf 130304007577741) (lf 7517061178) (lf 130304007577741) (lf 130304007577741)) (node (lf 51682952757318) (lf 1130525563669954602) (lf 51682952757318) (lf 51682952757318)) (node (lf 3244363) (lf 130853293113386) (lf 3244363) (lf 3244363))) (node (node (lf 117108257235077) (lf 819749697698054188) (lf 117108257235077) (lf 117108257235077)) (node (lf 134152566636692) (lf 125351842578504) (lf 134152566636692) (lf 134152566636692)) (node (lf 17181712600) (lf 7453340364479616499720) (lf 17181712600) (lf 17181712600)) (lf 98963563118603)) (node (node (lf 18143888187405) (lf 954862082686779444) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161584323) (lf 8486529217773582450784) (lf 14161584323) (lf 14161584323)) (node (lf 131407076245678) (lf 8781559983183671934988) (lf 131407076245678) (lf 131407076245678)) (lf 125351439925259))) (node (node (node (lf 13221601413) (lf 136349642981400) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 1117018064128081974) (lf 1368103) (lf 1368103)) (node (lf 7449731147) (lf 1130500273828397082) (lf 7449731147) (lf 7449731147)) (node (lf 3227927) (lf 1071947978161569824) (lf 3227927) (lf 3227927))) (node (node (lf 1140957193) (lf 8412580074508629049372) (lf 1140957193) (lf 1140957193)) (node (lf 7449600047) (lf 8486457142587358347328) (lf 7449600047) (lf 7449600047)) (node (lf 136354476007636) (lf 16846094424) (lf 136354476007636) (lf 136354476007636)) (node (lf 774702708119928856) (lf 122058542137406) (lf 774702708119928856) (lf 774702708119928856))) (node (node (lf 84022336846697872777953286) (lf 981879282807144492) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653868811560468630) (lf 1117012568046256204) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6778552356) (lf 6272568601973985820684) (lf 6778552356) (lf 6778552356)) (lf 123154631229498)) (node (node (lf 6375612447) (lf 8486484157588052852788) (lf 6375612447) (lf 6375612447)) (node (lf 117111747289283) (lf 126451354255462) (lf 117111747289283) (lf 117111747289283)) (node (lf 2023603) (lf 96766955749396) (lf 2023603) (lf 2023603)) (lf 702645108646051864))) (node (node (node (lf 9740205138888510980100) (lf 981868288764755992) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879637129) (lf 123151745351738) (lf 11879637129) (lf 11879637129)) (node (lf 12396716473472877428752) (lf 16844898336) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 3309861) (lf 1071967769371164704) (lf 3309861) (lf 3309861))) (node (node (lf 1812111379) (lf 954848890426392604) (lf 1812111379) (lf 1812111379)) (node (lf 11215908654132681342992) (lf 1026926275271098432) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122610245001371) (lf 1130534363252768862) (lf 122610245001371) (lf 122610245001371)) (node (lf 85770967253020) (lf 882809985267433534) (lf 85770967253020) (lf 85770967253020))) (node (node (lf 48930482233353) (lf 8486484153190006341676) (lf 48930482233353) (lf 48930482233353)) (node (lf 4362592287) (lf 981901274113589332) (lf 4362592287) (lf 4362592287)) (node (lf 1892581) (lf 9395503116) (lf 1892581) (lf 1892581)) (lf 105562445267008)) (node (node (lf 53328528777241) (lf 136351522357300) (lf 53328528777241) (lf 53328528777241)) (node (lf 98531217785703672605851654) (lf 137997836664840) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17249018073) (lf 10066591766) (lf 17249018073) (lf 17249018073)) (lf 8264916047727113371672)))) (node (node (node (node (lf 1138823) (lf 8412535036313332006936) (lf 1138823) (lf 1138823)) (node (lf 11476983971) (lf 1008906378532159542) (lf 11476983971) (lf 11476983971)) (node (lf 120410282221763) (lf 1130493676355878932) (lf 120410282221763) (lf 120410282221763)) (node (lf 3252619) (lf 8781505945485701529622) (lf 3252619) (lf 3252619))) (node (node (lf 95118293049477) (lf 7822194192156302082076) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055131685) (lf 136354072313914) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311307530389) (lf 137999849930790) (lf 119311307530389) (lf 119311307530389)) (node (lf 3178821) (lf 111061815083046) (lf 3178821) (lf 3178821))) (node (node (lf 83418980732527781374738436) (lf 810742495758942252) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12282388643) (lf 136353669611592) (lf 12282388643) (lf 12282388643)) (node (lf 123160269275294) (lf 7010510420318724866056) (lf 123160269275294) (lf 123160269275294)) (lf 94565113888779)) (node (node (lf 87421711769747) (lf 1116992775226048564) (lf 87421711769747) (lf 87421711769747)) (node (lf 140750441922736) (lf 1008926170815397978) (lf 140750441922736) (lf 140750441922736)) (node (lf 62129856897071) (lf 122055186694156) (lf 62129856897071) (lf 62129856897071)) (lf 116557293158484))) (node (node (node (lf 1409392645) (lf 8412580072309605793816) (lf 1409392645) (lf 1409392645)) (node (lf 125905692565667) (lf 8412697182392592056374) (lf 125905692565667) (lf 125905692565667)) (node (lf 129756131049668) (lf 16442900502) (lf 129756131049668) (lf 129756131049668)) (node (lf 3326221) (lf 107762474844186) (lf 3326221) (lf 3326221))) (node (node (lf 1695889) (lf 8043600157037493141532) (lf 1695889) (lf 1695889)) (node (lf 1062944631225090188) (lf 954868679756546112) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1777753) (lf 1130507971886301232) (lf 1777753) (lf 1777753)) (node (lf 3244369) (lf 8781505956480817807402) (lf 3244369) (lf 3244369))) (node (node (lf 117110136348821) (lf 981879282807029804) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638307581975) (lf 136354877718600) (lf 34638307581975) (lf 34638307581975)) (node (lf 6778806339) (lf 882780298453483528) (lf 6778806339) (lf 6778806339)) (lf 864791188308672523)) (node (node (lf 15944663597068) (lf 98963160629300) (lf 15944663597068) (lf 15944663597068)) (node (lf 1017928978064244931) (lf 1035951066711900256) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 811091) (lf 82473304375316) (lf 811091) (lf 811091)) (lf 136354743804004))) (node (node (node (lf 7231862348606289805445) (lf 8412634115505134338072) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10847144912192639614982) (lf 136351656525878) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14966972619) (lf 137999044624410) (lf 14966972619) (lf 14966972619)) (node (lf 3195163) (lf 573472) (lf 3195163) (lf 3195163))) (node (node (lf 2214731785) (lf 954848888547246108) (lf 2214731785) (lf 2214731785)) (node (lf 16040468655) (lf 8265123235300205346880) (lf 16040468655) (lf 16040468655)) (node (lf 136354476007576) (lf 138001460543550) (lf 136354476007576) (lf 136354476007576)) (node (lf 954846689523597323) (lf 118760409858116) (lf 954846689523597323) (lf 954846689523597323))) (node (node (lf 711652314142883974) (lf 94565516771372) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 32439015923739) (lf 1026932872340865100) (lf 32439015923739) (lf 32439015923739)) (node (lf 15369543845) (lf 7453160222693544607756) (lf 15369543845) (lf 15369543845)) (lf 7114014731)) (node (node (lf 4228112407) (lf 8486511179185817124916) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289221) (lf 1130480481410842632) (lf 117111747289221) (lf 117111747289221)) (node (lf 1859795) (lf 118757188632596) (lf 1859795) (lf 1859795)) (lf 8043483061248158040088))) (node (node (node (lf 10268844169) (lf 8486511163792654336024) (lf 10268844169) (lf 10268844169)) (node (lf 1450149) (lf 7516782650) (lf 1450149) (lf 1450149)) (node (lf 6107603027) (lf 1130494776941264932) (lf 6107603027) (lf 6107603027)) (node (lf 3260711) (lf 96768029491236) (lf 3260711) (lf 3260711))) (node (node (lf 10134659219) (lf 8486484144393913319452) (lf 10134659219) (lf 10134659219)) (node (lf 11879702701) (lf 1035933474928508992) (lf 11879702701) (lf 11879702701)) (node (lf 1126021967331803290) (lf 6051207670890045292552) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 85769020735499) (lf 999903577189695550) (lf 85769020735499) (lf 85769020735499))) (node (node (lf 119307280507029) (lf 8486511174787770613804) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115691372719) (lf 1008922871877861460) (lf 106115691372719) (lf 106115691372719)) (node (lf 61030076801099) (lf 1071933684510359564) (lf 61030076801099) (lf 61030076801099)) (lf 116557292929096)) (node (node (lf 53330676293657) (lf 981884780365168694) (lf 53330676293657) (lf 53330676293657)) (node (lf 5973286983) (lf 1130534357481406472) (lf 5973286983) (lf 5973286983)) (node (lf 2056429) (lf 1071939182068498454) (lf 2056429) (lf 2056429)) (lf 1116987275788779544))))) (node (node (node (node (node (lf 548869) (lf 8264952076524132401176) (lf 548869) (lf 548869)) (node (lf 87046201075363972919787536) (lf 100063074795574) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 48933166948361) (lf 1130494775330652172) (lf 48933166948361) (lf 48933166948361)) (node (lf 901182) (lf 96767089967126) (lf 901182) (lf 901182))) (node (node (lf 614411) (lf 1026904285038542872) (lf 614411) (lf 614411)) (node (lf 32438747504683) (lf 136353132675130) (lf 32438747504683) (lf 32438747504683)) (node (lf 14295916691) (lf 1130507971080994852) (lf 14295916691) (lf 14295916691)) (node (lf 3244331) (lf 122056797306916) (lf 3244331) (lf 3244331))) (node (node (lf 12013723795) (lf 1008892085552283676) (lf 12013723795) (lf 12013723795)) (node (lf 864788446912544912) (lf 954875276826345544) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510338139) (lf 6125012661583527231496) (lf 6510338139) (lf 6510338139)) (node (lf 819749693805658123) (lf 8781650082664010203198) (lf 819749693805658123) (lf 819749693805658123))) (node (node (lf 972861642219094152) (lf 1035922479409578028) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105565935485086) (lf 1026937270790029396) (lf 105565935485086) (lf 105565935485086)) (node (lf 60480320978986) (lf 8191102043237306908684) (lf 60480320978986) (lf 60480320978986)) (lf 125353654517832))) (node (node (node (lf 1335435) (lf 83567716024344) (lf 1335435) (lf 1335435)) (node (lf 8338730055520019054755) (lf 136351656247350) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 981896882577490058) (lf 1130507970007253012) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 3178761) (lf 747682203089240090) (lf 3178761) (lf 3178761))) (node (node (lf 7526974222789667537028) (lf 6715425576528734748700) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26391299309580) (lf 136354475016250) (lf 26391299309580) (lf 26391299309580)) (node (lf 1098997070629994644) (lf 1130500274902138922) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3211591) (lf 96768432144426) (lf 3211591) (lf 3211591))) (node (node (lf 99516339626131) (lf 1116991675177533484) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557179428) (lf 1026943867054456904) (lf 3557179428) (lf 3557179428)) (node (lf 6510288929) (lf 9127378952) (lf 6510288929) (lf 6510288929)) (lf 98965106786356)) (node (node (lf 981871590655615114) (lf 136351521914932) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4765294659) (lf 1117018066544001114) (lf 4765294659) (lf 4765294659)) (node (lf 61030076833839) (lf 7969849200743446724620) (lf 61030076833839) (lf 61030076833839)) (lf 119856096477274))) (node (node (node (lf 4630814725) (lf 918817891968155672) (lf 4630814725) (lf 4630814725)) (node (lf 12148056197) (lf 8486511180285328752694) (lf 12148056197) (lf 12148056197)) (node (lf 1695823) (lf 1130514567211335702) (lf 1695823) (lf 1695823)) (node (lf 3293455) (lf 8191210137324945391642) (lf 3293455) (lf 3293455))) (node (node (lf 1433735) (lf 918820090991296540) (lf 1433735) (lf 1433735)) (node (lf 4228259887) (lf 136352327336000) (lf 4228259887) (lf 4228259887)) (node (lf 6510288921) (lf 1130534360165761072) (lf 6510288921) (lf 6510288921)) (node (lf 3285391) (lf 118759067680816) (lf 3285391) (lf 3285391))) (node (node (lf 7822230218758660702340) (lf 7822284272944942678060) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015642742935) (lf 8265096220299510841420) (lf 105015642742935) (lf 105015642742935)) (node (lf 15504007331) (lf 8191327221019652587528) (lf 15504007331) (lf 15504007331)) (lf 136351656796214)) (node (node (lf 10537353356) (lf 8043735278220454035508) (lf 10537353356) (lf 10537353356)) (node (lf 55531042054213) (lf 136354475147360) (lf 55531042054213) (lf 55531042054213)) (node (lf 2056437) (lf 693635711173345300) (lf 2056437) (lf 2056437)) (lf 16643866635))) (node (node (node (lf 581639) (lf 8412670144302153367576) (lf 581639) (lf 581639)) (node (lf 15503581351) (lf 1026926274868150330) (lf 15503581351) (lf 15503581351)) (node (lf 7584096335) (lf 137999849668640) (lf 7584096335) (lf 7584096335)) (node (lf 3211553) (lf 882809985133166624) (lf 3211553) (lf 3211553))) (node (node (lf 401425) (lf 85769423749148) (lf 401425) (lf 401425)) (node (lf 16040452263) (lf 1117012567240949824) (lf 16040452263) (lf 16040452263)) (node (lf 50033349713947) (lf 1130525565414785092) (lf 50033349713947) (lf 50033349713947)) (node (lf 1026904287253135384) (lf 14898937926) (lf 1026904287253135384) (lf 1026904287253135384))) (node (node (lf 18143619768341) (lf 1117004869317263404) (lf 18143619768341) (lf 18143619768341)) (node (lf 1564735) (lf 1117019165116121164) (lf 1564735) (lf 1564735)) (node (lf 60480052543558) (lf 7010456379322219577356) (lf 60480052543558) (lf 60480052543558)) (lf 16644137018)) (node (node (lf 14966579355) (lf 1026919678603984948) (lf 14966579355) (lf 14966579355)) (node (lf 1026932878448541828) (lf 1130493675550572552) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2007269) (lf 693636808134836246) (lf 2007269) (lf 2007269)) (lf 1116978479695626264)))) (node (node (node (node (lf 548899) (lf 1116991673835356184) (lf 548899) (lf 548899)) (node (lf 2885984291) (lf 8043645207327418089526) (lf 2885984291) (lf 2885984291)) (node (lf 58829979639883) (lf 1130507969470382092) (lf 58829979639883) (lf 58829979639883)) (node (lf 17249018049) (lf 111060741341206) (lf 17249018049) (lf 17249018049))) (node (node (lf 1663115) (lf 1035911484695953432) (lf 1663115) (lf 1663115)) (node (lf 90068884532267570048622602) (lf 116555749425210) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 48933972254741) (lf 1130534359360454692) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244337) (lf 7969849213937586257956) (lf 3244337) (lf 3244337))) (node (node (lf 1220629) (lf 1117018062383251484) (lf 1220629) (lf 1220629)) (node (lf 3557187619) (lf 112157702848584) (lf 3557187619) (lf 3557187619)) (node (lf 778271) (lf 747672307484590088) (lf 778271) (lf 778271)) (lf 94567060275244)) (node (node (lf 50031738724379) (lf 136350985437228) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356162593) (lf 1117019165652992084) (lf 35738356162593) (lf 35738356162593)) (node (lf 15906676909) (lf 8191120057635816423436) (lf 15906676909) (lf 15906676909)) (lf 9060614216))) (node (node (node (lf 1597603) (lf 1035911484024504344) (lf 1597603) (lf 1597603)) (node (lf 55528894275589) (lf 1117004869988352054) (lf 55528894275589) (lf 55528894275589)) (node (lf 5167996941) (lf 1130534358286712852) (lf 5167996941) (lf 5167996941)) (node (lf 3293449) (lf 91269800181786) (lf 3293449) (lf 3293449))) (node (node (lf 253959) (lf 8412526031313100505116) (lf 253959) (lf 253959)) (node (lf 95119232770189) (lf 126450951569466) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376022039) (lf 138000118366250) (lf 6376022039) (lf 6376022039)) (node (lf 3342663) (lf 111062083518506) (lf 3342663) (lf 3342663))) (node (node (lf 99516339658901) (lf 8043600165833586163756) (lf 99516339658901) (lf 99516339658901)) (node (lf 134152566751396) (lf 136354475016264) (lf 134152566751396) (lf 134152566751396)) (node (lf 15101313240) (lf 130851011411976) (lf 15101313240) (lf 15101313240)) (lf 981883680853491723)) (node (node (lf 18143888236565) (lf 8486367063997741006900) (lf 18143888236565) (lf 18143888236565)) (node (lf 5570650179) (lf 119854284488794) (lf 5570650179) (lf 5570650179)) (node (lf 16040902830) (lf 999876089399001100) (lf 16040902830) (lf 16040902830)) (lf 123152819290123))) (node (node (node (lf 13221568645) (lf 1035911484024619032) (lf 13221568645) (lf 13221568645)) (node (lf 125905692565637) (lf 8486529194683838267446) (lf 125905692565637) (lf 125905692565637)) (node (lf 909391) (lf 1130493676758532122) (lf 909391) (lf 909391)) (node (lf 3227925) (lf 11006148640) (lf 3227925) (lf 3227925))) (node (node (lf 1695919) (lf 864776895194464284) (lf 1695919) (lf 1695919)) (node (lf 7449468971) (lf 1117004870659440704) (lf 7449468971) (lf 7449468971)) (node (lf 123709622493337) (lf 2056262) (lf 123709622493337) (lf 123709622493337)) (node (lf 83571943604235) (lf 12751257662) (lf 83571943604235) (lf 83571943604235))) (node (node (lf 1677910035) (lf 1116998272247398444) (lf 1677910035) (lf 1677910035)) (node (lf 1107989974220161174) (lf 1117009269511323724) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6778798148) (lf 666609715362562060) (lf 6778798148) (lf 6778798148)) (lf 116557561364538)) (node (node (lf 2214846491) (lf 1117009267900710964) (lf 2214846491) (lf 2214846491)) (node (lf 97926681079912863791333380) (lf 125351842627684) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2056439) (lf 81368558338068) (lf 2056439) (lf 2056439)) (lf 16644137072))) (node (node (node (lf 1122313) (lf 1117009266021662744) (lf 1122313) (lf 1122313)) (node (lf 11879637157) (lf 136352327270458) (lf 11879637157) (lf 11879637157)) (node (lf 7584096329) (lf 2056224) (lf 7584096329) (lf 7584096329)) (node (lf 3178789) (lf 999903577189629984) (lf 3178789) (lf 3178789))) (node (node (lf 96766755176584) (lf 8043735265026314502172) (lf 96766755176584) (lf 96766755176584)) (node (lf 62126769446959) (lf 1008911877164236864) (lf 62126769446959) (lf 62126769446959)) (node (lf 50033282596890) (lf 138004682096710) (lf 50033282596890) (lf 50033282596890)) (node (lf 774704907143184412) (lf 122060286967896) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 48929945346057) (lf 954857686519414828) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362592315) (lf 8265123246295321624660) (lf 4362592315) (lf 4362592315)) (node (lf 16040911015) (lf 8781343810401557757964) (lf 16040911015) (lf 16040911015)) (lf 1008911876090232843)) (node (node (lf 999903581552459926) (lf 1117019163505508404) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 6912811079) (lf 16442785800) (lf 6912811079) (lf 6912811079)) (node (lf 16712130743) (lf 7453178242589612261398) (lf 16712130743) (lf 16712130743)) (lf 774702703623634968)))) (node (node (node (node (lf 1204357) (lf 7822239225953552613400) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 1116998272918487094) (lf 11476967587) (lf 11476967587)) (node (lf 99740291233317385855918090) (lf 1130534357749841932) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 3187075) (lf 855766397270605846) (lf 3187075) (lf 3187075))) (node (node (lf 81000833945388945089052676) (lf 136349643309080) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 94569476931722) (lf 1035947767908483130) (lf 94569476931722) (lf 94569476931722)) (node (lf 46734747664404) (lf 16845684774) (lf 46734747664404) (lf 46734747664404)) (node (lf 3277119) (lf 104464745218086) (lf 3277119) (lf 3277119))) (node (node (lf 46732801155093) (lf 85769424027676) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282405043) (lf 1035944469373550664) (lf 12282405043) (lf 12282405043)) (node (lf 1008928926708908190) (lf 90169080578056) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 1008900880973791243)) (node (node (lf 85232590831888008332066826) (lf 8043600170231632674868) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362469408) (lf 8412724223781565628506) (lf 4362469408) (lf 4362469408)) (node (lf 62129856929895) (lf 9395814412) (lf 62129856929895) (lf 62129856929895)) (lf 1008922873824018516))) (node (node (node (lf 1409359877) (lf 7822284261949826400280) (lf 1409359877) (lf 1409359877)) (node (lf 11611185315) (lf 954863184077553718) (lf 11611185315) (lf 11611185315)) (node (lf 112713566560397) (lf 1130494776001740822) (lf 112713566560397) (lf 112713566560397)) (node (lf 3244301) (lf 8191120065332397817882) (lf 3244301) (lf 3244301))) (node (node (lf 1187975) (lf 819740897981153308) (lf 1187975) (lf 1187975)) (node (lf 792728653582860428) (lf 16643866682) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 51682952757270) (lf 1130534359763107882) (lf 51682952757270) (lf 51682952757270)) (node (lf 3342667) (lf 7231979454286396899370) (lf 3342667) (lf 3342667))) (node (node (lf 117110136316053) (lf 864785690750566444) (lf 117110136316053) (lf 117110136316053)) (node (lf 1499191) (lf 136354743484488) (lf 1499191) (lf 1499191)) (node (lf 1859683) (lf 7969849198544423469064) (lf 1859683) (lf 1859683)) (lf 136351522578484)) (node (node (lf 144131132739452940) (lf 1008905279020531764) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 15235326147) (lf 1026943867457142880) (lf 15235326147) (lf 15235326147)) (node (lf 131407076245678) (lf 8191327223218675843084) (lf 131407076245678) (lf 131407076245678)) (lf 125351842578443))) (node (node (node (lf 11074183301) (lf 7822338305145354944536) (lf 11074183301) (lf 11074183301)) (node (lf 30239724199971) (lf 1035927976967716918) (lf 30239724199971) (lf 30239724199971)) (node (lf 6375989319) (lf 16845586458) (lf 6375989319) (lf 6375989319)) (node (lf 3277079) (lf 11811553312) (lf 3277079) (lf 3277079))) (node (node (lf 2214731789) (lf 8486367050803601473564) (lf 2214731789) (lf 2214731789)) (node (lf 11879702699) (lf 954868681233039424) (lf 11879702699) (lf 11879702699)) (node (lf 123159866671256) (lf 16846143582) (lf 123159866671256) (lf 123159866671256)) (node (lf 819738704393715736) (lf 130854635290686) (lf 819738704393715736) (lf 819738704393715736))) (node (node (lf 100615582834835) (lf 1008900880974020652) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638576115755) (lf 8486511192379956658252) (lf 34638576115755) (lf 34638576115755)) (node (lf 15369789637) (lf 82472767504396) (lf 15369789637) (lf 15369789637)) (lf 125353654517818)) (node (node (lf 2080595991) (lf 981883682330198068) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311491) (lf 136354877751398) (lf 125907840311491) (lf 125907840311491)) (node (lf 2056419) (lf 104463537258516) (lf 2056419) (lf 2056419)) (lf 7084252369413516525592))) (node (node (node (lf 9740205143287027277830) (lf 981868289167409176) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1450151) (lf 125351037042746) (lf 1450151) (lf 1450151)) (node (lf 12396716473472877395984) (lf 138002265882656) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 3162407) (lf 91270471270436) (lf 3162407) (lf 3162407))) (node (node (lf 1812127763) (lf 1117009266290098204) (lf 1812127763) (lf 1812127763)) (node (lf 11216124826914795126800) (lf 1026926275673751616) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 120410684874907) (lf 76974940848136) (lf 120410684874907) (lf 120410684874907)) (node (lf 918820090991050763) (lf 7969876249829001691198) (lf 918820090991050763) (lf 918820090991050763))) (node (node (lf 396334361072549908) (lf 981879284283686956) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 34638576148527) (lf 981901274516242516) (lf 34638576148527) (lf 34638576148527)) (node (lf 2040039) (lf 855760899175350284) (lf 2040039) (lf 2040039)) (lf 105560632983563)) (node (node (lf 35736342732817) (lf 864791188308705334) (lf 35736342732817) (lf 35736342732817)) (node (lf 4899528773) (lf 1130514566271811592) (lf 4899528773) (lf 4899528773)) (node (lf 1153058410315284696) (lf 855766396733489174) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 8412490000317058220056)))) (node (node (node (node (lf 1204359) (lf 8486322012608304431128) (lf 1204359) (lf 1204359)) (node (lf 12013854883) (lf 1026920777310076982) (lf 12013854883) (lf 12013854883)) (node (lf 120410416439491) (lf 1130494775867523092) (lf 120410416439491) (lf 120410416439491)) (node (lf 3260675) (lf 972859988790263830) (lf 3260675) (lf 3260675))) (node (node (lf 112710479093893) (lf 8412490002516081475612) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055131661) (lf 1026943867054456890) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307415701) (lf 1130514568285077542) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195205) (lf 118758396592166) (lf 3195205) (lf 3195205))) (node (node (lf 83418980840614172431630340) (lf 7822230229749414133804) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12282388627) (lf 1008926169741606984) (lf 12282388627) (lf 12282388627)) (node (lf 122610177917086) (lf 7010528434717234380808) (lf 122610177917086) (lf 122610177917086)) (lf 94567328989228)) (node (node (lf 120407194837147) (lf 98960878813236) (lf 120407194837147) (lf 120407194837147)) (node (lf 17181450430) (lf 1117015867520712794) (lf 17181450430) (lf 17181450430)) (node (lf 7584211023) (lf 130851279847436) (lf 7584211023) (lf 7584211023)) (lf 1008926169741606923))) (node (node (node (lf 2483134469) (lf 8486367048604578218008) (lf 2483134469) (lf 2483134469)) (node (lf 125906229436579) (lf 8486484158687564480566) (lf 125906229436579) (lf 125906229436579)) (node (lf 112713499443340) (lf 16845553686) (lf 112713499443340) (lf 112713499443340)) (node (lf 3162383) (lf 10335338522) (lf 3162383) (lf 3162383))) (node (node (lf 1302667) (lf 8412535038512355262492) (lf 1302667) (lf 1302667)) (node (lf 1062946280693858444) (lf 1026926274868215872) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6510288981) (lf 138000521019440) (lf 6510288981) (lf 6510288981)) (node (lf 3260753) (lf 104465416306736) (lf 3260753) (lf 3260753))) (node (node (lf 117110136283269) (lf 94565114003500) (lf 117110136283269) (lf 117110136283269)) (node (lf 34088551858214) (lf 7517061192) (lf 34088551858214) (lf 34088551858214)) (node (lf 7181492323) (lf 7969876220142187741192) (lf 7181492323) (lf 7181492323)) (lf 864791193341919286)) (node (node (lf 17594132365324) (lf 98963563282484) (lf 17594132365324) (lf 17594132365324)) (node (lf 1613893) (lf 1035951067114553440) (lf 1613893) (lf 1613893)) (node (lf 811059) (lf 7453160227091591118868) (lf 811059) (lf 811059)) (lf 126450951569419))) (node (node (node (lf 1105927) (lf 918817894384107544) (lf 1105927) (lf 1105927)) (node (lf 10847144912193109417990) (lf 136351656575030) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 16040714443) (lf 1130514567479771162) (lf 16040714443) (lf 16040714443)) (node (lf 3244315) (lf 13556596768) (lf 3244315) (lf 3244315))) (node (node (lf 3288473609) (lf 981870486714122268) (lf 3288473609) (lf 3288473609)) (node (lf 11745452199) (lf 8412697187890150195264) (lf 11745452199) (lf 11745452199)) (node (lf 1117015867454554264) (lf 1130514569895690302) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 981868287690473483) (lf 122058944790596) (lf 981868287690473483) (lf 981868287690473483))) (node (node (lf 819738705199775878) (lf 136350985158700) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 34088820293674) (lf 1026932872743518284) (lf 34088820293674) (lf 34088820293674)) (node (lf 9003074083391570215076) (lf 8781325796003048243212) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 9329000506)) (node (node (lf 6375596055) (lf 1008905279691817012) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311429) (lf 1130484879457419272) (lf 125907840311429) (lf 125907840311429)) (node (lf 1859763) (lf 122055723565076) (lf 1859763) (lf 1859763)) (lf 8412417942723020161048))) (node (node (node (lf 684626317392527492) (lf 1008889886529028120) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1351817) (lf 16643588154) (lf 1351817) (lf 1351817)) (node (lf 745555) (lf 1130496975964553252) (lf 745555) (lf 745555)) (node (lf 3309863) (lf 7969786163542802956324) (lf 3309863) (lf 3309863))) (node (node (lf 10403094675) (lf 981870488190664732) (lf 10403094675) (lf 10403094675)) (node (lf 12953460911) (lf 1117019164310814784) (lf 12953460911) (lf 12953460911)) (node (lf 1126020317460381850) (lf 82472499068936) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 85771235967004) (lf 1071961172301365310) (lf 85771235967004) (lf 85771235967004))) (node (node (lf 119307280507017) (lf 1008900882047959084) (lf 119307280507017) (lf 119307280507017)) (node (lf 106115691372703) (lf 1008922872280514644) (lf 106115691372703) (lf 106115691372703)) (node (lf 61030076801067) (lf 90169349013516) (lf 61030076801067) (lf 61030076801067)) (lf 123154362794056)) (node (node (lf 87045020344130017658339344) (lf 1008906378532044854) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 4899528713) (lf 1130485979237498892) (lf 4899528713) (lf 4899528713)) (node (lf 2105581) (lf 90170020102166) (lf 2105581) (lf 2105581)) (lf 6715425574329711493144))))))
set_option maxRecDepth 524288 in
private def p32173 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16e42d1821100ca17e45d78ab5204e064430b80b30d16190c17d861d071a19ec1c19039866e3e22815cc510aca3172813c63f0d0602cc0c88290a03724447ce8fd719221594657501780a60292805c08d05c20a5481381e90bfa17ec13f900b05713fbe36686849f8f3fbc33d4cad80ca404a488cf9d19763f5c2eb85cf0ae232b448885b91f8d40161e285549f8f403c5ea4911995a3f5c80c85cf0bae15c40f48f851f3a32ec164891118a2404c33b86170d16039c2dc901a922317f4656828520560ae411482451f8e02147eb90190b9e175c2b88f9d1976244481c85b901120b242fc900517aa2eac55880a30b52039c21280cf202d40e604285f91fce327c07385b904223f4c5d58191156124462fc858116722abc5d48bc9031e155448883c501462d8a815cfd70b9e175c2b8902b1f393f1e6568fd72032173c2eb857103d23e147ce8cbb05923f1c81d9039010a301c6008c032026038c0e78f8ea07711646089039853e40ae4c38fdb8b323f6a656cfd720323e7465d82c9195a409c6488caf17d6116406f902b18120ffc8165037839e06c40598097206b18fc3658632a05732b47eb902717d632bc1ff902aa04f02341708295204e3f1a656c1e90bf6402c656503381b20a8c17b503181120124052502f8b322aba802c5f917562ac40c789129967012402581c8995b3e74657845903d23e147f18fd72032173c2eb857100d632ec16485f901ce16e45d58ab11676405c1fe83f7017632cc656817f200940b601a862300ea096c313800f0c2e1a941fa4fe788aa116467546258d5e02cc31286488c4719dc33f86170c46189c3568fe6a0573f5c81390190b9e175c2b881e91f0a3e748128cbaa053190c059502781120b8414a82af0505409607382c90bf23f8c6298caf17d611642dc8bab15620644811c0b30c7e190c30b861d0c4e1aa47f3cfe700e9408636486a8a02f07a47c2838707160e3419b82fb0d16185c31f86770166097c80b501f855e0a5280ec67f0d8a1ab280dcbd515620a2417b501980ca019c64e50178322314280ac20b0531404e108825aa0230cdc0b0500f85122ac2806c5fb0bb6173c1a883a30705402e1708f6ea01300ac14c500780ca09647c4820b194e0b8414c5005809e01fa801c459197d4006068802502b93e160458f849fff17e428f4fd785ca3f5c0e68fca9fb726242d1898c9faf3e747eb82e50bf60e8c1c18387066e0d1c0f681e51976021461f82791fb53ff622c8cec9faf3f5c7e38f8d19513fee07b8fec9ff301c400181549fd73fac0594ff78b0233427fac09505ea1a3631a86cd0d193fb67f680b29fe71b2432a4afd9602168c57e4ff18caa3fbe36486429fb72fc403182c901be31bc62b8fdb02d603dc7f6c6451e633cc40aa4fd784e63f5a7f5c64705f21a4e31186929fd3075c0ed8c489fcf001c1fa4fe580ce31127f1c083010a314a7ebc2e50bf63f5c7b74fe1990a0a746544fdf8d96194a7ebcc851fae32ea7eec0711fb302cc7bfcf7f0c4d3f5e7ce82e501123f5c65481e903da073414e80e7059e02147ec868b0c2e18fc7edcc3f19ae018c22d80b29fb30b3c2dc82f68cc31b1c3304fd7843a0a627eac337071a3f3a7e9c2c500ca02cc7c18643071a18741c1867b066e09627e8c1d702a93f3e17a8f3504b13f3636586769f9717ec7b74fc98d9a19727e3c5fd05760afc04682e11f853f1615f8fc3842e0a627e0c45d0a3d3efe36586a49f7b19747ddc6cd0c813ee633282009ee317ec7b84fb7870e03441c6844703fe02cc7bf86649f6b17e47d9c08b034d3ec62fd83831f5f0e2c16d83a29f5b185c31380709f5707947b64fa984b23e9e32b86c70cf93e960aa80711f47194c36586269f43199c7cfc6cd0c993e761b386069f3709dc1d14f8d811a3e327ccc0cf0a3d3cb60478f2c9f2f196410882591f2b188c33f4f938a7616127c8c0e503fd3e3e33f80b30c46191a7c2c5f91f093e3617082949f17022c7c240af816202bc7c4c21104b13e1e28f8cf49f0b04140d54f8385ea3e06059868b1eff1b2c31f4f7d81ce0bd434586170c7e02cc2258cee9ef709f41d14f7980a202927bbc45719dd3dd605c80bb07153dce24f81469ee302ec0768f6f87460e1a7b6c5f9070b022c0d54383870a032c1c14221819a0e1a10fc21f0442178a7b5c30507450c96087822906493da60fa85289ecf063c0dc4f5f8bd63d7a7b2c2ed07213d8e23d84929ec30fbc25a4f5f862e0cc27aec1ed070e3d6e067851c9eb317bc7a74f57843600c27aac13103893d4e23f84ea9ea3054c1a04f4f8c1e17de2f285f69e9b178c7a5c02b005a152204dc09b038d3d262eb85c90c0107ee17981fb072d3d1e16f82929e8b16341ed843c867f0dc419f4f4389823d0623d84909e7f005c01683e49e7b023410b8f3b85c20a4a79cc32d02020502197c5eb065d3cde07e81409e6b19dc365868a9e6702e405e85169e631b1c32b4f2f81860324018421b8432086c2f14f2d88ba10a2795c46101a13ca622484749e4f1a94792c6cb0d713c8e16e85b49e432fdc2728bfa8a33184430045158a32033428a4f1f84a208fc01844e9881a13a278ec2e30529172e2ec85cb1e3716443004f19821a069278bc485090e00c278ac31306d20d7a789c21d05be09b2788c47f09d12bc657884c5158d3c3e235846f16b1) (ReplayFast.packedGroup 6 0x434e601906d183541a60f3906919ad43462c08cf0a19f00d401b8c0720da307a866c2d5196d43261c782faa0d341a4863c4b3199d421e1fd83f4a0d33e140f38c4903ca31048348c372122421a85ec52508ed424606680cb211715bc2db5069a11642f4834907d81ba039c6355069a0fa079c7c281cd00c2431c1688fa5212205ac60d8c7920da300c04090150cfe1b148345015819602fc7c48259202a31a27d2c0611ff21b1433f8259001600147d250bda0fa079c0e680cb017e018486382d1219242f463c816b1ff21b1433f8f8904b2405465a4ff980c218bc32c8ff8a193431c168907d039a032c03080dd01aa300c83690b1183631a40b480f31f123e9c0aa50bda18e0b4483e81cd019a032c03090bd0d8e191433e825904be00242b080b30b6e3dde22d8f76a17b431c83e90bd219243327e3cfc704bd433606680cb0c06433285ec66b0cae431c83e8f8503ca176c2e7825506aa033406590cb0c0642f4866c5b318f5431e83e81e503ce073405f80610bf241bc6388ce101ba05ac03886270c561b2c36486530cd205540788509218d432e2fc836f13f943263358657039a02fc03085f902d605540788505218f06a40d68200a18b1b1c34b50bd839a02fc03085f902d605540ff80f1217941f683e908b9f0a079462080cb2115430e2d98c4a9f5b3eb431f50c1a1622ffa85fc457188941f619e907ca17b06b40d4507d83ca079c83e50bb997a0cf461d45c785b6171a85cd07714d53eee00880b31f761862344c6c50d113f0e6408ca7011a3f0a85bc0fd216942ce8598c628557085c15550b580d607ac0ae50b386b632da350c6c90d411abe34d86aea16302241568294a01b111c8068ca5215f0b742d95035a06a02ca856c64101653ef61ad80b31f7a0652792c0b308ee3c9431f50ab994e0d6c65e50a9811a0b7a155c08d05560a5a848c1692121429e82281fea14b018406a809500e6428e8218636a14303dc0aa509f88fe1414275509d85b60e1a84dc085051542661b78390a0d3191c834509780c203740e881ff02aa42567f98668a1273db407f8f8520c23064848c1711865423e34486c50c75405e04480eb0566405a16fc21d05be0a62846c6c50c41422e7c280cd03ce16cc844cc49210f180c625508587fe3dfe0598f7f00e5420e32380b2a10331647c28c40929b3e1462b4315861a0ca20d3c1a7062a315c4a68cc8a0ff118483ecce10966337283cc299195525367c285fb20f225342ed85cf069d41e62ed85cf069e41de1c6907f20f925361d0906486cb0c341b2493f927e0dbc4a65065a0fe29aa7b7cc63131b180c630493380ca3e2412c901518a50c567b781a7834e176c2e7831520ce315c7c2864d03ca0e1c1a8830104d226348328986862b41dc2ed85cf20f231644998301062a41fa499d07918b241dc2ed85cf06f20c54499507f86f20dbc50a50799f0a41dc2ed85cf069e41e4180907f126541e62ed85cf069e41dc83c8a1520ff0de46645079a0ee0dbc66450778bb6173c49f830105fa29ac83b8c571f0a0d3c83c5077870e079462b41a78bb6173c0d3907718ae3e14326835104d22ad48328aaea0ef069c83b8c56a0fb0dc4502426f84de0d3283bc5db0b9e3e141a78a0520f641dc535507b8bf60e7a83cca0520ef0dc46645013a02641d62b085ac9edf3dbc62b507383d20d427b7cf6f197541c62848608850f022c143464da0ce171e0f2838a850f0a5c14a802b01963db20d3c287034d0c5613b834c850f315c1bc836706de3e142ed85cf0bf60d3c1cf8a14834f0d841b1831506260c34143864d0b8e0a6c62c8bf31f0a31048388c0f20da309c63881671f0a310463881d120da309c03181550ca6195c36586c70c9619f40d38f89008632641388c86a0e30a8414f8c8704f632f2326c5c718b231c47c28c4101ba05ac3264f8583c63e12326d06f00c20a6c03886270c521b2c36686770c9a3e2464c81a7181e0a8414f8c8704de32f20d3c08b0bf241b4613811b035a069c0d480b9002e0292836c08b0bf241b2837c08b0bf200d401b8c0f184e41b607f81c10351171e2e38c56a0d71914834c44d0165171e83381e51ede171c1c3506785d20b6c30b45c783ca3e1482a85c70bb6173c65d82ff07160cc41a8826913e227ac832c59b1f393dbe0f285fb05da185c1748f6ea0c70c4c1bc8360a0c305ac0b48c1aa0bf0c341b0505d98a6160462f4f7181723dc2790cf2117c5416e16182c51921416622b8c9ca0af03a4818505581fe3eaa7bcc0b9017e3de260ecc1d02ce30d2829c0cd0b65414663b81d1188d402e18683269e63402c61881cf186531fe0e68c69039e07446298f85187116ae79880650c8a19f405985ab04c11a0e3658682980b31fc6028c089fa70234170829505320a6c1058fd2a09f08442b28260a09b3f1c7c4504b8d9219ea824cc3918422fac823c16902a931fe151829f18fd411633490438d9218aa7c0c0651f0141062c08c9ea07f05ac0ff503d8bf212cc28f8ca2a077039c0595027819a0e2a80dccaf096632d2806c45919392bee57d859b15f9402e0e881d71899185e7eb86172019301614e8c049f0300dc03846179fae402c30b461d993e159467546178c2e187231ac6cd0c6924467c082f68c3b3f5c64b46179f3a3f5c0f48f85122240ac80d8fe31f3a32ec16480e7089e)) (q (ReplayFast.packedGroup 6 0x184834c03b07f601d2792c5251e49408e82c847698eb410c35e4c73859a0d6c006800f033610441484193997607bc8488192842b01848114193832607bc7eb8c71042a07bc8548fd71ff2064c8348fe3039a01842fd8c7b21be02cc3218c4d18d20e84364835b14d61aa42c08c72842b064c63d806120d207bc0c98fd721523fe46388fe3039a0854634858121be02cc32186c90d5231ce86f80cd017e01842fc85a318ee10a463a83a507660fd41fd8c7286770cec2e142159fc6069c10a8c68a10f180c65a4215839a0d6c10a86850d9a190486f80b2842b0a3c1788ab48427085410985c2832707bc7eb90bf03de033406585b31fae17ec1d08193210e42a47fc90691fc607340308f7d20d207bc8548fe3039a01842cf8f82a10f332417880cd019616cc0f790a920d2421c5359065216609a457d5087819a032c2d9859919b1064e2fd81ef019a032c2d98fd7074242a483485f9210e42fc5728a6d16020a2465b8c531956180c0c9818f06f232d40f58c39212f05ac84b50bf871e3322843c1ef2152033406585b31fae3fe42fd83a120d2073403090871fc63fac5368b010b5242cc6715087871e338c227906903de42a47f181cd00c224427f3cfe719de114467950798c7e02ca7fec00500e93fe686a82c7195507be06680cb0b6607ba7c7c2110761339e06580bf041608447fc465386b62a4a0f7c1ef03d2194c621cc4305a60b5464c4c43994a0b44671465399b203840f781e921e641a43298ca319c231846218cb506b63ff46218cb5042241a46308083039a033405f80610bf202cc32086430d9a1b2434286a905221604678842919da0e941d98565210e339a621d06918c2020c0e680cd019602fc03085f9053200bc105842919e211541d8856519d9194e07081ef03d2310c3298f8f03d2180c83c4f8f88b60734030808303d20ec42b2860319b9310e0f781e920d2180c62c43398672170a1d7c5f918e231dc1ad858109ca2a620f7d0f303de41a40e680cb00c230c461b8c49010643bc85f83af1872403462582d321e20ec406f80d5218230ea1d8cf8f04b50ebe0f780cd0196430c0f78c37059643cc62490bf20d230c404181cd00c217e46218c4709ca160454c835d1866037405986410d9a1acc20c83af0762170a621d0691862020c0e680cd017e01842fc8429188a0e941d9856518860fec1fa86a90d92190c05980dd186543ce0f781eb187d43c62b28c44a1df032c05f820b04220a6461c50e98c0632da86fc45918e9432e14d8294a01b033406585b29ff30a6463441ef83de3fe480681ed18e140360f78c7903de12cc63a4ff99ff207bc8348c4d067a0b4480650c784220d6c14d828aa01b020c63a81cd00c2038422580b30c861b2433d90149ff307bc6334f7986e2432a34ac5f9141e0de453246538c0632620f7c1ef03da431c66b462b80c2437a0f7c62b02d6037483481cd00c23fe40f790eb0d2a316465e80f72142425c32981ad03621b2c8778c0f0c4e01cc80b8039190d1a560e68ff903de05ac06e82d11f4907be7fc814d20d207bc315816b01ba0734065806118a2326407b90a1201a425c32a8c07035a06bc3648c1f0d2a3de48748c91059a43b61ad837a9ff33fe464b50e98536018485882af192631f4163803905ea01c486ed0430d1d40368348c51010618ac0b580dd039a032c05f81b103fe4034335835b0d8e324431c8295053600d404a500d81ee020c86e81949ff30cf4664462b82d603740a69069039a02e405f8061071a3fe419b8383201a0cf462c80830c5643bc83c90e9006600d401c803b181e321c66d80a7202e10dc85d8cdf058a11247ec8076a1d341a462c80f7010605ac06e80cd017e01842fc80730c4e1b2c30a8011074a10a466f83ab19b941e606580bf0416084483c462b866e0e0c19e816b01ba07340d690ed040219a4364862b21d243be1ff8cdca1db41a419b8383029a07bc2fc9058a1d305ac871c0dd21c3018403b50dd8bf219743668667040241662908514a01b0e347fc833707060dc464c4ff982d6037483481cd00c243747fc8c510106428432986570d961b1c3138645201a02cc82c8c7d21bf00e4038505981ba02e405f806100e200cc01a8c07202e029464982af20b5403682c8ca303da32641c7900d19253fe60b580dd20d2073487590df18aa3fe462782ab21c2314a7fcc16b01ba41a40e680cd019601841068fa51ff20b4c3628c630cfe43a286fc1cd21d6437c0b580dd00c2428432986cb0c4e438c605803500e143ae0b580dd058a3e92871c06102d6073485086570d8e19f432986cb0c4e037406680cb21c63e9403882d3000a00e487290e984ba439e2b085b6a1cb32dc1558c8ea1c705ac0e680dd21c30b2c7d250dda1ba41a40e390df80c205ac0e690df2142194c36586270cae1b1c33e816b01ba073406680cb00c23e9403882c505960b4c00280391f86097485885610b6e32da86fc16b01ba41a40e680cb1f4a0b141658c552162314a86ed069038e06b40b580dd029a073406680bf00c217e4628808301ee428432986570caa1b2c36386c90c4e191432f8195032e437464f8425086e327464d83ff007601ca86ec083039a176c2e784e5194607b41aa8c9920ee0dac20780b2a1b702142598caea1b305ac63750d780c23f7286ac2cd058632f27d6c0611f59) (ReplayFast.packedGroup 6 0x20c03081d907e202ca603d0cd085e32448588c0687e3112c1ff90af0c861b2435486410d9a1acc32e863f0d961ae431381d90b9e175c2b885f90ca60fc40478425085210ac1d284730b36446a1f8c5fb0a660ffc225828f01060fc488d861d0aca10646518c670b2e42f2329c5fb0a660a3c2fc8cf518f64394292865287e30a3c04180610bf2001c00683ab07e201cc0cb8c7703ea2e62843c3ff08960a3c04180610bf2175c2e7908719c232640ed90f519c6310c2b891598aca02cc5d4863f0b321b2c35c850908ed43d6067844b051e020c030845f19be0eac87a9157a22a446287ac6a70d521b3436486b30c86104c059842f0596303c8588caaa10f0ffc225808300c207648ab8c4301661904366865d210e0324147819321e9421e04181d900c202cc32086cd0cba033c061828f031a421c8819113053212cc1059141186d455e22f81d908960a3c04180610bf217ec2fe853322ae02cc16682d11916328c6488c67216214942208c07085e2d428abc45f019e112c32086430d9a1b2432e86a922a2445488d5155819243d62ed85cf21ea454e1a68162a1eb076406780c3010600ac07880fd0532066c0cb835b21e945460ec828f010600341d5819b06b6322a7e5cce305d2064c7e5514f831a073c7988c71229b0d1c1c5514b8bf2452604784289563166c558428f851e44a48a3c5030c1143ce32186c90d5218fc36586b907fe17e488c8565192614542dc90f29937450c0418061193633048a2c5b91221450e16482d319254096030806f194e32442b29024a27f1874558d02f156144f619e8a058b022812147c0e1051d44d603682d901a144be63490b11805084e3428212851f17e489481931f820a3a896c40508e141a604785f908520ecc01184250bfa0b6483480d0851f44a40c985f9051e111c28f4c89871e29aa147cc89059a07640418061016619043668685051e44b41098ceaa25b0a3c8949023832617e428f8ffd88c233ba147cc89059a020c0ec8061016619043668685051e084c81186430d921aa431f86cb0d72189c1ad91290a060ffc7fe829104ee330489785b907ea11cc1d684e8a24701840038074a1e7148423b5023851e3224166808303b2018405986410d9a1a141098c9f1f1f18747c7421386b60b340418212851f44a4811828f19e6422e23082e785ce422a811d02319a1305e23085b2851f3224166808303b2018405986410d9a1a1431f86cb0d72189c1ad9129032617e41ff8f990856103421790f30ebe0a3c28f829b017a11840548c16a0b31184857502399120b3404181d900c202cc32086cd0d0a18fc36586b906b644a40c985f91f321034148851f042211846524f998bf20ffc82c8470991344a47cc8c88919f0e3c4674f998bf2064c7e04c89a25244d47f3913d05aa0764894808300c202cc31f86cb0d7232248548caf1ee742a42fc8277194e16e41ff90229943064c7ff4c89a27a44a489f8ca119d644a40ec8083193a139c16a80610166064c2fc8f99011a0a5414c829b0416085c32186c90cf618fc365866f05aa018464480390462096c12c830b2245328604682d50106076403080b30c861b2433d863f0d96189c0c98c9b193e187412d825f0416001419b833d053201c462380c72259326e04180610166064c2fc83ab22863e6404686410d9a186431f86cb0cde189c0418061052a0a6414d80190056082c10b8c7d00720044038823100ea03d40b2832308020fec60f8ca11ee6326a8a1c08d00c2064c2fc85650a3e033c14c820b076145060309130a27f0b5404181d900c202cc32186c90d5232c46488caf0aca446289ed129226a3f9c65b808d05be0d9c62181d901060184059863f0d96189c677901f87fe02340c980610bf201d401a80390a3e305c64780cf203d439632186c90cf618fc3658627196e023416f8ca506ce310c0c9806121ca0b5c106862b053209640b2802100560cdc19e815b189544ee19e8fa4a273112c2248ceaa26f0b1c1688c92a26b17e40c9913388c2147a898c565076144be2dc85a3156944b60b28160a257159455750b185ae42c2894c50b19ad0ce62dc83388ac715f42e14339811a0b5405986430d9219ec488829b052e082c1d882590ac60ce2893c3b320d303ac2224ce39f3a338a674c06119de41a467442158aca0852892c0dd18ed448e2b185c2a24301847c4511f8c0633ca343d0430d0d447683a83b0a233112403083ab2231446e030911987fe0fd288bcf890c4644562b085aea227018416f82991946085c16890f91919444635c8472a21f01cc886c16502b93ff60308ffca217117c2d9510985d216ca883c08d05c60a6401785f908be10a2882c2e30b65322e0308c771962037404682df05c60a641ff8c9f042e0b4464590f9816600e487c510399ea12cc6255101995643a68748cb4832703840c950d18c064342324c6490165084e2c084e704260a4287fcc4909ca311a87ed0fd059a337287ed0a9195d4246364861aa11342fc65582cf19c5336e21490910766336a843cfe3210e066c07b9088a10f42cc1ad9086a1f702cc87cc63f0d96189c03a50f78856109287acc69035e30820f7c3ff02d201ca0c9c1ef04ee064a879c061006601d2878c4b3188d43be0d3905d18c543362c08418a1870d642e150c186d207fa85fc2cd2199424631f86cb0c4e))) (q (q (ReplayFast.packedGroup 6 0x16e45d7857f0b46446c1d685c299430a3c041806121c931f62fc90ab198e2a642cc8a9a987f17e46558ca7196e16e45d786030b4632d488c845d19611a9610a80cf03261184352910d229a3fa2352c45f08c2085485480cf01f2064c352838b068e30fc63e82c3191531f666b8c7d21e1322e66284b3187530fe80d8c388d4b117c06780f901060184650845f042a42a406780f9010601846558ca7058e30fa10ac3ff01f20a3c2eb85cf042a15c464386a503b2338c64d85b9191632f264dc5f9175e168c5d54c8b80c2324c64585650c451a9607c82150c2e03e410a8c870d4a0a1404180610166173c2eb857107fe330c64d8ca31932329422e835b21e644fa661c28501f2321c64d90c71931326e041806101661904366865d0c7e1b2c313828f031a456403a85650006338c859819a990f310c8a18f9c8d4b17f407c80cf018606341ff8215190e0a5414c8217057e0a6c017808300c202cc31f86cb0c4e1ae43528cc308c6326c80f4cc387fe17e4213842b086e11cc2dc8ce8990f173c2eb8571204a32da352cc931f86331c1069140842b033c1ff80f90326018423082150162076c8868ca3198a0e1c1c5838d066e1a9488b8cb48d4b033c0618299052a082c14d8fce842b118406780f90106064c030821507160cdc3528ca3198a0b14059904d19b51a9607c86a5050a321c82d82cb1925321e3528193019e08541c5833708be020c03080b30c861b2433d8c7d2242327a63ec08300c202cc32186c90d52455a352c0cf042a117c06183ff01f2020c0308c87053200ac105821719b6330c1628c9f18fa00e403a86270d961a948ab4cc3819e032407c8083032601846608fc3075600e403a86270d96185400884b3095603d461d8cc3184605f40ae4cdb819e030c1ff8193070e0e3464382950536018405986430d9219ec7c18c8b8326033c1c583370186401c6494c87994e3244162911522b1085623080cf01860ffc14780830bf208546709113224632d210ac45f019e030c1ff80f90106018466d82150532085c20c8c99197a321c16290f88833165407c828f0106018489b8c8b01660eac3208f990d9a1acc20c8fc78a7e161a66dc45f019e03e404180611943435461fcfc70165085607c828f0106064c0308ca719560b1c05986410d9a12cc32e9155187103e60c9821501f2111c225844920d233aa07cc21505b2064c07c81d9229d194e28f910c81f3194c10a819305b20e2c1a3833706ce03e48548c3f1941194e07c8cdb0ca6064c2fc851f19d9194e0418061042a336c87e80b31ffe194c66e4cdb81f2336c0c985f90a3e335a66dc0f9042a42a4147808300c217e47ff90890166190436686b30ca632ac6718f7319be023c66d46538a06180c3294fff842a0b642d980f9842a0b64854819301f20d9c1c5914f066e0d1c7ce8c3f8106018465482cf0166190c3648655187e43648504f73875643325cdc5091735303e2fc8509152503e66078cdd042a42a407c8c0f051e17e46778603195e0d6c54c858119da11746754c0f981e07646644c0f842a42a407c9089051e020c03080b31ffe190436686b31ee63384671845d19be0eac6074f73842a42a407c90890106018405986410d9a197431f86cb0c4e3ffc1ff828f1ee60d6c872c19b000601d27b9d0a9196a18fc36586b91ee643927ffc0f91992020c03080b307fe0a3c2fc8fff22470d6c5394fff8c06439207cc21521520a3c04180610bf2118422f910d1ffe33746578ceb06b60b3454c80b30b061904366865d01f2066a886c1d903b633827ffc08300c23ffc059910d059a3322886c215215232a27ffc45f042a0b647e3d1151f33190c36486a90c821b3432e91192236454466f421583260854223844b1ffe421a672c5991f3932862d98ce2842b333c10a81cf18dd085610a8f9d192e064c10a82db07160cdc041806105a615941f8cfc7016503ee1658f8881f303ec07c85c2842b0fc410a84471941085610a8c9907e2064c2fc851f051e020c230845d19ba338c66f8565075644646078c738d4e304636686b2842b0854223844b089e42bc677421587e2064c2fc82150a3d301e04682d701a1105e0478424842b07641f8828f01060184230845d188602cc31f86410d961b3435c86b3042a327464f8ca50756301c7cc42158106076403080b30c821b3435986850c7e1b2c319845d019e030c147821507fe3ff46758ce5082e104c2c080071821085604181d900c202cc32086cd0d661a1431f86cb0c4e173c23085d70ae21174064828f042a33ac67291230825085604181d900c202cc32086cd0cba18fc3658627051e064c2fc821506b6066c54b80f1000603dc2b28073221a312a10ac08303b20184059821521c90fc61f88c7319b9421e2268cec98e731cc1f890af210d456603080b30c7e1b2c3138075000a0ec2639c3f118e63372607d0cd082632ac21790b1181d31ce1f8828f00c231cc84350f59946431e3018ca4a10f33b43018cee98e7076422380cf0186020c22f8ceb193a0b44059863f0c821b2c36686330cba1a143598ce50826001c6398c11995e42c414a8c1105360262672c2d1017a030c041842b085a10bc6728c112162015465790c701510fc6147808300c217e42eb85cf08960ffc84390af188615c41f88ce11932338c0ed915887e3421c8578c430896) (ReplayFast.packedGroup 6 0x16cc17186a91f4b327c6238c2b1eff0cf40b48fa4983301dc0c985f90a3e1aca354c3ab08a2021c89b81931f0a0184059863f0c82190c36586cd0d92189c30c867b0d523064674d03d186d30662fc808b032606ac07f80f11f0a01841088011006e306419e8f888d5317e40458193035603fc7c28c2118721aa4648469588c601dc62f82e7084a01dc62a81930bf2147c03b8c510b660b8c629821108a2021c16380df00c21acc88e4463884a01dc0c980610bf2030c067844708c2038435984631f0a06ac01580ff05323dbc34a8ceb188a30a4043803702d23f7234ac425019e030c2fc819308c606ac0158f8501921a542b78ce89edf43547fc8ca699d3176c2e7834f04d907be0708061184230e401b81ee8d5305a47c04695884a44dc07080cf19d1118e03b84610d66038422380cf18aa317c62e82c70d51109603b81a7032601842fc8695084a31648408ce3011606ac837802d01fe309c0b48463010a0b3c2c08cdf08523374223845d01c233841ff81df1efd118e2128c3f05ae32aa212c695032617e42fe84631ede42a416c8cdb1ffa023c2128429224e44d27b7cf6f0d2a310c23181930bf2263466d851f20213e5e0308c4b196e32940ee833d1f2e3fc2808c2d7200640263018cec8caf17e40458193035603fc0788f8500ee069c030808708aa16046488c21187205a419e81550cae1b1c32280b301ba31a2801c0770d6617e40458193035603fc0788f8500c232dc67a8ff1010a3ddc32b86c70c8a400c0594f6f88c6064c2fc851f0d2a118c03b81930bf240240478429005a3db47b750098d2a118c03b81a703263f3c66d82d721d24344803cf852205400e06e8c7a99b717e466d4ffd80ee43ba650cc39212e31a2231c27700ee118c65086b30d2a310c8014ca1819e030c03b81a71ffa1174650858119d5400e0708447019e030c0c980610bf226347c281ab005603c407f8299195e32746228c29010a0cf40b48fec98fb111c03b81a700c231f404280b30c861b2432a8ff10b02327c6238c2d18553fc60308c4b185e30b46524c7d888e033c061806100de31f46488c39010e0cf40598ff12091263603b8c5c88c71a544c6827701f3033c06185f9032606ac015829901fe03c47c28077034e118c22e80f91fff07746258c470b57160461c40f9a17e03842238077034e01842d58fe9010a02cc32186c90caa03e40308565189630bc616c33d208d16ae0708447019e030c030862519e6327c63e8c470b5630aa231cf85019e030c2fc8193035600ac14c90bf01fe03c401683ff01c2111c03b80610d66118c213842b185a440404280b30c7e1b2c35c850908e130b603b86b3217e018467a8cb51946312461685ab810a084419e81690b553fa665b85651921263613b807718c60b541ff80e1088e069c62885651fd2417422e898c9fd301dc03090b1205a30027e7c0771edd330e1688c908d2b0b7403b81930bf21a5462c808b1f6a06ac00f80ff198601dc83f908099b7022c7da81ab003e03fc661ccdb01a11a5607090af00ee1184359845f088e030c34a82cd010a0b7403080b30c7e1b2c3138cc300ee064c03085f918ba3e140d58c4501fe30a47e1c0371f3305a40384cc380ee330a674c07708c21acc22f844719871aa462f8cf11f0a43c234ac2dd00ee064c2fc86952152314c0458fb5035603fc661913519b703ac0e54cc380ee314c7c28c390116118465a84b31941326e7df8626987f01dc0c985f918b232ac0458c3e8d2b42bc34a82dd00ee030c22f84611936328463e86b305a2111c16e86a8994301dc0c985f918ba30fc6574c9b80ee064c2fc8c51187e324263ec077032617e462f8cb1187f40240d546b383ba07846248f8518c11aa688a862580c2021c31291188d4b326467185f90bae173c2b88cdd0aca2ea234ac0d501ba44ba03bc0e100ed194e1c78a648aff147c67044199ef21a521aec38f0d290a3e8018cc6842b441c89c40f9a082329203bc0770896113c811908680ef333c07c828f0bf2175c2e7835d00ee3f5c7ce85710afe326c64985650b322ea203bc215032617e4329835d00ee42a4844828f01f231f410a83ff010601842fc80b30c7e190436586cd0d721acc20c8ce3195616e47b987a708e643dc66f441986ba01dc85490890106018405986410d9a197431f86cb0d72189c14780f918fa08541ff819308320d6c65044198bf232dc2dc84770c06148428d8cb480ef03e41ae8215051e020c03085d70b9e310c2b8807701660764671857f197901de2e785d70ae2310c1ff81930bf218fc32186cb0d92189c33d851f083215fc881806b00ed15fe2dc8c9a80ef064c0308ca5220601d403b800502ca404412c4419997a0eb6663860319890d7610a9109042a0b9c0c985f90ca608541ff80f90106064c030835d21aa02cc31f86410c861b2c36686c90c4e197433d8ca106b632648ac8f8900ee158419b81650b6e031c0a9816118810d7607c835d075a44dc1628c98875b08541ff808300c202cc1d6910705c6439c7cc43ad8106324483a915886bb03e465e8ca7220e106210ac0f9051e17e410a90a90d4a3f5c63e835d03b244346718cab08ba16e466f8581175d0d7614780f9042a42a43528fd718fa42241ff808300c217e4059863f0c82190c36586cd0d92189c32e86a9187e32841ad835d19c6)) (q (ReplayFast.packedGroup 6 0xcdc1a3807701f23cc4173845d19b503e62128077801202bc0c982e507160d1c85480771f3902be07c80af084b002430b800905d2442a057c0af01f20024212861680ef07bc03b81a718fe160482844258012064c2fc82e9070e0e2c1c6833722660b9e2fc808b032606ac0788fb5035a3e140f782e7212e077c63c42e79866075462440af81f207bc05680b1001201dc0c9806118a23154057808d1f1a0b8414c829b070e0e2c1058fd4815f01dc62f81ef0012064c7fe8c5305d20e2c19b80af0cfe16bc36285610d5a446462e41ef801203841738fd7001207bc07082e703260b941c58347066e0e1c1c690a9011e17e434a8fb5035615fc0d680f112990b9e0f7808f032617e407c8425035600b421480cf088e117c64382e6884b07bc07c800900ee314462a82c508c6185a0f7c00900ee069c0c985f903de42a4172838707160e3419b83470cae4494212808b1f6a06ac0d680f1194216047ce4657801207bc0c982e507160d1c85486570bf21aa40458193035603c47da81ad00120e2c19b8387071a253665082cf1f391aa603b8ffd0b6630c4230867798c212cc62e4657801207bc0c982e5070e17ec34a83a30aff17e40458193035603c47da81ad00124154172838b068e0cdc1c3838d215201b40308cdb2126328405e8447010a3edc0598c1b006e3eb20f7c0090bb6173c0f784251f0a41f41a885c6884b037403b8c4c83df00240c985db0b9e07bc160838b0d2a3e141a841ef81f2002430b81ef088e442400441ef801207bc83382e78bf2022c0c981ab01e200ac7da81ad1f0a0024030838707160a641c683372126328404280b30c7e190c36586c90cca19540ff8155186507be07c800906ce01dc62a8c5f18a207bc22a8fca83df01dc62f80870012064c03080b31fa6190c7fe8c530d920ba433d9039071503e600480770326176c2e782db071625341a8400980ee064c03085f9084a002462c8cbd2102022c0d5907d005600b407c8cdf0852109c66e80cf088e117c22e842b187e0a648448ce319c202140ef8c1f016503e603b8009210231642fc808b032606ac07f8c2702d2109483e906f034e021c07c8c99215232ac7b7858119c607bc86b81df211633820f7c45119b903e603b8009210203e40e88c7081f310940048cbd00ee420462c85f90116064c0d580ff184e05a483e8f810c4e1b2c31f82c5010e0184059844708a615fa004c42500ee064c2fc81ef001201b48548f6f05ce03e42fc808f00ee064c32b8cef18ba06ac016842908ba402232bc5f9011e064c03086770cae06ac83e802d01fe10a4213844708ba10ac1d686a9183e02cc0428c3921b632d260fc63f0d961ae41ff898d8b7211ca354c061196e312c6458c2e8caf01dc0c985f91862195c259851f18c119de03b819300c23e1462a8fe318c6037c22c80b30c7e1b2c3138657229600b41d98c5b00760fec88742e788be0b9a004c5f903de01dc0c9800901f33f043594009884a44dc2fc81ef011e01dc0c98009197e317464e80df1f0a06ac07f8c28801310940f7913708c617e40478193001206ac01680f90851002689b846300ee01846318c5518a240ac22c80df0cae452c1d98c5b07f64564311800904b5195e22e8fce88c701dc0c9806108be441c8a5802d07663db462d8c5518ba3144629803b07f6037c03a86270d9619dc80941ef80ee069c23181ef21523ff47c28fff08c607bc8548ffd0bf2022c0c981ab01fe109483e8f85217e018432b8c47185632c401b8169010a3eb405984471eee147c678465788c607bc8548ffd0bf2022c0c981ab01fe109483e8f85217e018404386570166111c22984551f0d195e03b81a7215216ac030863f0d96189c32b85811f86308232bc63f0d96189c0308fc3185d07be0f7898d1f0a195c0ee8c448caf109423181ef188626342fc808b032606ac07f907d1f0a3e942318c43084a07bc4c68f850bb6173c1aa865708920a1c04385f90116064c0d580ff01e241f47c28061016618fc32186cb0d92189c32a8ff10d5230b48678c371f32307a616c08700c202cc32186c90cf618fc365868b0c660a6c03b81a705ee3e0c2cb8f790762097c2068005041a0cf404c8c35055e2ffa354c0611876308c6168c928caf17e40458193035603fc0788f850cae3e5a0f7c463084a01dc0d386a921523ff47c2907d18323ffc7fe85f90116064c0d580ff1f0a42fc7f3806103de32c46238c2b1917021401b8169210907be85f8061010e02cc31f86cb0cca189c03b81a71f0a16ac2fc808b032606ac07f8fb5035a07bc2c0906118f631f61c781fe8b5716ac6254c199982329c2c08cc68d53118c34a86a901f23062354c42508c6310c34a85f90116064c0d580ff01e200ac7c2907d18fa147c2318c43084a1a540458f8520fa17e40c981ab005603c407f8c7d19d2118c2128c430d2a3e147fc907d1fce1aa4645828705363dfa7fcc087188e3e3e2598cf09eff173c2eb857100c2401c7c189110aca40bc1b483f08d531a540458f8520fa17e40c981ab005603c407f8c7d1fce018435490e9200602147c74c7d819e0a6463e469580ee315a231c46305ce10942318695131a022c7c2819320fa17e40d580ff226e327460c8c29988a3dfc61444e389c6170a34ac46305ce118c34a8f851832109483e85f90116064c0d580ff226e) (q (ReplayFast.packedGroup 6 0x24c147819107590a3e2fd80770742024c231835b051e0a4463d83af18f10a461c783ac851f17e45328a6b09ca160467a421380ee024c89b81d9010617e41098c9f198231dc1c780e3051e447c678851f088e0a42147ccc118ee0e3c67985fb074232c41ad8a6b0517166453642138bf601dc1d08093226e076404185f904260a2c0c8828f18ce31ec28f806521be023406782950536039c8a245638afa0ce686189f6851f44dc1c7828f194a175c2e785710afd0a3e071838f03b2020c2fc828f08aa147c148c065011a033c14a829b1f050a3e1c781d9010617e428f8065011a033c14a829b1ef9064603b8093051e064487a428f8ac631e20c8c28f0322038c273845500ca07640418338851f158c67a428ba26e076404185f919260a3c6638603198a0a2c28f425b80ca096a145c06518d602340678299197e082c0729130842b02342fe8fc50529084e2fd80770742024c89b81d90106175c2e7821506b240642b886a506b6195c32086cd0cba1a14145800b0422066c1098ca485170a2c148829d0b0209fc64746a5996e31a41c7857f8b722bf21acc00917fa2fac5f2858106b6322210ad1370bf230646498ca72156331c3ad8a9914d60dc410986cd0cf2413c65f409381260b8c0468295053601dc89b81d901060d6464f8cc118ee01941c780e3042a3e0a1acc07701260b8c82985fd011a0b8c14a8299042e0afc1058021053644dc0ec8083001208541ac846101a203a43548bec86b317ec1d085f90d4a14cc80c857f18ce0d64651457f8106076489b857f0c861b2433d911504b51aa60048be917ca039c032838f1f051a962fc85fb18d6331427285330a4a2b741b78a928127403404944638bf601dc1d08462812701dc04986a480ff01a403f46a599620d6c66085f90bf60e8463b838f22661a562fc8a650a1633c233bc6450165194e00485f917d62fb45f28f2106b6194a049c09319220d6c03b8c930bf217ec1d08c67071e299427291331945195e224903a8ac713940c8c5db0b9e17ec1a6839d0831024e03b8191226e17e42fd83a1012644cc074806503b2020c231835b042215fc32086cd0cba1a14145829b2062158c0d68199032a03dc87f457f889202cc0738cba8ac703a40349031038a03f40bd815c88c717ec29985f9194e31a465a8359871e13942928adc812717ec03b83a10bf217f422081c7226617f415d85f90bf614cc1ac835b0ac613944648a831526299449e809303f2300a1acc5fb0a66329c6048c69196a10bc1c78525159506460048beb06b617e489984e880ef01dc05f80cb039a064462c8c5f18a2021c03282d1201a43bc63182ab21620a5422a8c4f18020a6c01f842f015e035c626419186b233442bf8c430bb6173c231835503220aac85881c70502020c00485f917d22f845fe8be517ce2f74032833d08aa00fc0d880d7118240dc20688bc8323176c2e7846306aa15fc0c8461d8b0242e2231c57f00ee07ac14084628aff403403b4563982a31e40d8842f118d13a62fd8533001217e47908bfb17ca149454943598012064a0c8c28103210d5e1ad8a04832300245f5835b06b101de62b80090326020c1ab8077011a0b5c14a829b21620aac0ec828100122fdc0048bfd08aa2fa4032819089c711fc274446380122ff4212c60317f50d5e03b808d05ae0a642318461084a318462e8357096630c2212c07708c6118404682d7053210946708cdd06ae12cc620446385ae16ca212c077011a0b5c14c905906ae10942318c46884b41642e785db06aa406404190b1011a0b5c14c820b052a0a6c155842501ee138c27283010831138e6768c8d182a0eac01f842f01b6026400890910c6d10962fe84410bf243fc5ff842f15060de45154357805600842ed85cf22a506460048be917ce2f74168803f085e036c057d035013101de2eb85cf00ee02bc87781d919be32646558ce30b0215c466e86a50aca064455740af815e316482c86b2815f416488640778012064c2e780af0bae15c41ab90ef0bb601dc1aa835b084a327c6238cf30c3a0cf4501442586ae02bc87785db0b9e01dc1aa8424885322dc1b888c4884b0d6c140835980122fa45f0913d17f90d5e05790ef0bb6173c03b8355195632c46488c39067a32dc2fc85d70b9e32bc2b88fe9140628fc52b835909ce158a057c077015e30c482c867683df0d5c27140af80ee07bc2ed85cf06aa02bc7f18cc920b242bc1ad90190bf614cc21490ff084a118e7c78cea885317e44fe8c0f19460cf46244425888e139487f8ca318f203dc19e80e513fe02cc32086430d9a1b2432e8655032a07d40aa41ef9872416480d4077995201dc0f790ee85cf0bfc06841ef850200242eb85cf17d22fcc5fb8bfd06b616042b8912b17e901de05781ef189a039403b90ae83df42bc65480af08c201dc0f7842505ce039463c442581ca31da173c35b0bf614cc2728c0e83df039463840f9801203945f240af815e0b341658c98815f330c6554077a03211842238fe3016601dc83d80af18ae118400480f903270a045f940f9866e106466884e519ad02be22390190166190c364867b01860b74057893318a102be22390190166190c364867b08c2176c2e7834d1f12326464f8ca309ca106203bc6410d9a19746558cb118a632d427291548013064c00481ef015e0b941c3838b071a) (ReplayFast.packedGroup 6 0xfa21c0c38d07011b2e82190e08d93410c03846c7839e06bc01b83588d0f0a3434380708d8b00fc1078095211e0a32361c3b7076a178a35bc1db0cb51ace0388fa30c7d1ac617483888d530c2c19346a5858a1a5e06c803f05461a5a351c0fd02b90d4e82580fa86970d2c2ea83528d3f0a6c21580a88d37097c34cd01d07e91a5e0408ff4815f020405743b180ca0ec21f8c06507e11a5606b90368c4b1144312462380ce188a342c0e1225919fe22690bc8cf70b1c8644675810e3dca339c08121490ce60e883388ce30744875466b8896446a03ac06100e901c6030807080e7018403941958106065212cc06504b102660408098851b021414641978106065a0cdc08303350fd603383f4812b020404a4415810e10520ccc08303310976032825c84c30194130425f80ca097a0aac06302a9104e0438412812f020404b461b8d92186a32ec6c90ce5193e364864e8cb71b2c83c46158d96185232bc6cb0d61195634d86c28ca71a6c35146478d8a19d2322c6c70cd5186636686188c871b3434f46218d9a19c2008c6210021187e30f80108c37186c00846198c32004230ac61500210d6606e806106b119061ad81d9059a0dea07dc06501f518fe07b80631fa10d5e0e783568c3b02347a345ab811a3cea2d4c0571e71108604784208157022405540a9811202a2199c5eb0665108e0478422884f023c213426d80da09b214cc08d05310a4e0468292852b023414a4297811a0a5a251c5e9094513ee2fc84fa89fb17e427e44ff8bf213fa27cc5f909f1056e035815a82c701ac0b140a78112029a052c08901490576035815c8abf179c2af44a78bd2129a250c5e9094112962f484a4866317ac19843358bd60cd22c1c08b1e31069604581a48347022c0d141a9811606a2280c5f90a0115fe0368f128afb00245fe456380122fea274c00917f1139e0048bf688c700245fa442580122faa208c00917c9103e0048bdc875f00245f143ad80122fca1aec58d0c010d66853807086af020c07a81af03290d5607e815f80d6057a0b0c06b02c10cee2c882b885bf0b1c071838f05e90b660ec8215212a07fa148c591087908560ec8065067a42820f7c0bd0a3906ae362869881671a6c35b40938d96196a03bccd1199201dc0498193010e06342ed85cf1f0a0d3c0d385fb073a106420780b3215209c47b781ab1ede32ec63781dd00c6038c1c78fe11f0506ae0438f851fca0b7a059c0770126064c13f80b281f3020406c82a3007e0252059c5fb07423e1407c85db0b9e0d540f78087031a069c89b8419081e104420682df03ba06ac06580b9042a31ac6338c65067a339c80a867f0d8a191c31080b301b2434c07982d8842b077489b8f8501f20854836833b01c60e3c0598f830c7e0a6c3658287206219940d68356842b0a4410a8359071e30147c143599816320465382a1007e02ba0d5cf8501f244dc16f808b0bf206ac07880ff06b2319c6328c1b067a083402182590022423433f43598bf2022c0d580ff1f6a06b40ee91371f0a03e419d80e3071e02cc7c1863f05361b2c143866506af07fc0b38c1d053a308219dc0f91926308c64090bb041a3ea419c42df9f0a30cc61d8c3503a6038c1c78f8305360a741438c3883df021c0c681a71f0a022c00485db0b9e17ec5f98bed17c20b1c03181dd0742039c5f281ef071e0a1c16f829b06aa3e0c207835c83df021c7c2800917da039c5f08be500c607741c781ef17be03cc0b3833b03ce2fec22980b30c7e190c36586c90cca19541038155066e141420c433b80123e145f08063010e17e47da81ad03fe19ac36386450166111c229851f17f507be0048beb17da17e42fe906d01fe2f7415d8f6d053e24fc4a481e7126e160c0f78bfa867303cc0b3815481270024049827517e10b660218010851f0a040c9428b805a005c1f4419380122fc2049c009032601dc140809281f3018c0328c36812706340d38f85011600245f48bf717ca2f8416881d3067a024c5fe858117d60b5c14c802b1eda079c2124093810e019400482dd01f2112405986430d9219ec04982610416084414c8bea81270b7488a407798ae33242fd8093074201dc854828f198231dc658838f06b629ac34a908b051633ca148c0e301ae302a147c077012617ec1d08279215200245f6865321160d62049c07700120ce403b800905220a3c03b827500122ff400490a917d60d6c2c085fb156a2ac4134839f01250a3e03b82d9182e01dc004828f067309d45f9429184ea2fda147c077215209d40048beb06b613a2109c08d1e3901de62b80771991064617185b681270d6c30e4077812601dc89b81d90106176c2e785fb0742084c05f80cb0322327c6608cf318ee01941c780e3223e33c40f58355188e419419e89f706b616a42cc8cb121963faa0c8c213019602fc2fd80770742024c0c881eb051e0a54637829b0bb6173c1aa841909ce44dc0ec808306720e3c0719065081e0eb42be8357186e0cec14843ad994a0d5e0328f828673176c2e783551926331c85d829120ee0dbc2cc8a0685231064273856320c90a3e2ed85cf06aa17ec1d09137051e0a446338c6918f630cc19e83568523106427381d901060e3c0719065081e16ac03180b30c8a1b1c34b82910b0215f4648833d06710a460ec8ca5196e0cf4876428f983242ac85c419180ee))))) (q (q (q (ReplayFast.packedGroup 6 0x188e311825a844f17742f082269f83078c0bf815c9f7b08347d6c2d304b5231623888c50d793de602480e900fd16de05e80bb0b6d3dbe21b8eab876610826dfc4f30709066e272819a9b770eec2f140b7816e02d41d98059006109861658260991f071c0e580ff070923c622f83bb084522be4578c8f0fbe045c4784c8f8226046443348af901222bc08a89c88f9f01ac80047a5831e13aa3cdc3c70ec714ec2a7475f838e071402880a88eb314e42a747578bfe11123a9c31b02560cca3a7c59101460aea3a6c05501551d1e1ce873b85da16ea38fcee11a5e0fec774471b9a363a641fd8e9a8e2b11e438a8229048a1d5c6e6875e8e2b11e4044808d1edd1bfe37f84788e270224046858f049a0af237fc089011a0c04378c241056d1bbe12083348dab183c26885f688f311e43b384790daa1d8c3aa846f0e991ba62d18e148dab1cec78e808f004a00540458f2b0de21b5426684d30e9e050c36c847b022a054c7bc8dbb1b7e140c27284fd0ea51b56307873b1e3a030c06080bf0bee17b43ac85b707161d7c2d18e1502a61b64647839a88f33c743a38fad0c223cac3e784790daa17dc374871e8dab1bbc0478025002a022c26684d302861c4c36a847b022a054c7bc8dbb1b7e140c27284fd0e291ba606180c1017e17b438d85b70716168c1bc8ed688f33cac06080bf011a11e437f828907160de47554479818602fc045847909c2063c28f850b1c8911e630883791f7a0a24047808b0f4a3dcc27e84ff0f36140c23c85d31ef217dc26986e89f7b0c4c1af4fb9822a3dfa3e7c7470186030405f808d0e461f3c1c585b319361f227dbc3131f6b0de467a4d89854636227d6cfb50a063eb4047808b09f93ed63a380c3018202fc1c5851d06f23b527d6c50b0a121e827d4c08f011216342204fa7898e14a23a3c7470c1e030405f838b073d326e1bc8c9a9f4b0f242a745958b2a181a7d1cdcb1b8606c46a54f99822e0ca27cbc30b1f0d3e3e18583289f13022404581c89f0f044c1944f81845a402a6a4cdc9036235227b9c08f01163dca7bfc47b0986124a7bec11906513de60a984c3096d3dde29d8289081a162a7b9c48309fd3dbe18082b69e8f15ac2f14e3b831e38ea39fc37906de1cfa798c3131e61373629d85509b8b02240458d4d9b8a35346e681b31aed37166e28e2a9e7709ec1d14f398bd61802798c18f06c13cae0448f218116071a78ec025017e058a6e2cdc5036a359a6a6c1af0362353278cc5070ea53c4e7d181549c3701540544df18b46181a67ac28906bd33ce11182250bc533c604384530cb533be099833499db0144675c0eb055a02a2674c1e50345339e2028edc99c300b46538f170285337e026807e99b70f1c2aa4cd18a76154a663c2f10721331601a842f012d330e27284129983015c0a34cbf83ae03dc0ca46c98d9218da65ed0a3012924fe022893e9977037c0384caf82160e12655c20f0542426a653c5450be2178a652c5b905f5328e0f1810502c532862f785f6993f0ad464ec0eb0151326e14485991d7932661bc860899270b6c1c54c9188c23c8a647c2810311323623d84bf0925322e29c85509913134c2984c8786020e8a640c12f066131fe120832e98f704dc1984c798c1e18020a5c0ff034505160a58017028931de2cc860689db020c04384ec8f83120c25047bf810e02143df85890f8131c623085b498df0f1c7a14c6b8bf218021f5c081010a0aa611682a887c70f8c00d83ea98d3015421b83b307c9319e2ef855e98cb120c2514c61890612921b1c36f06c5316e0408085054d316605181ca98af0f6c252434186160dc41a04c5587b6157a2c4c5990b11313e184832889db141c2764c318106021c6184c4d85c20e1a625c3bf0a9d312609d84a4988f120c27c4c45827a0cca153c2f1054d310e08c81bc988309241974c3f8bce180261dc5e90c0130de0438085186530d6180839c8377020c04081f9037530ce29d858a986311f42774455810e115432d4c2f8136034404481c6985b01540534c2b985a075c6154c2d985a37b40ef8e46985b07740ec81e11be130ae0ed81d91c3530a61fa8c9b00e9309e01e806301ae0dec19c8fdf0c650dee0da809483570b1c1c7908303560dea611c03b07f60fd464d8072984301240534c1f83c604140d14c1d8b22110a2c1c4f30b05306e05e80bb0b652f7e04a8bdf0401306608581a2982b0e3c0e98358981f077419e81548d0f037c16582110d0d302e0d18fb3021a13e2602c1e902b9300e23f84b49803138428f4bff810a0b347de4215867a08547d3825897fb03f40bd815c8c8343143204bfb850234a25fcc317065d2fde226865a97eb01ac0f480d097e700d4202843300e62fc6851809697db035401a807097d70b3c8144be983da2ad25f3c143029604041974be58a4e11c25f1c0fd02c52f86100809717bf18d43334bdd8d860fa257ec46111912b2e1a483430bc52ad61748f2a9563193c31b4aafa1c231d42384a998812149c8708a93a08a0802362c2a10d8929b6219809694d7149c1004a65861a0d7a502c0bb01720e1a4ffc31306c127de32d8fb8929b196c88849498056094a49fc48f023924ce0d6814891930ba42da4687853e00d434348c783d2058210dc21b04a52316821807491830e9c1fa48b78d7211c23adc02b020e0cc412946cd8aba) (ReplayFast.packedGroup 6 0x17e40d4802d1f6603348a481e500ed04360f3810c8f1b04bc7af458383ce160a158c43905621e343da80a8a05b014c129502b882e108c24183b309491ed600c801b0526033c21140058aca00123cac083010a0d923c6c0bb017a0a4c017842287d71e343e287290f1a0faa399c46105c603422c5c5650ae21efa1f5c3eb0f2a10ac2c98087010a162c29f87328f2b163c61b87b68f1b1ca438e83eb08d61e323c9c10f06550fae043808507d61634395c7930b121e521f5c3eb0f6e1ed438ec087010a16221f5c3eb0e3a16443954f7f822e3dfa38ecc370e391cc62ff87308e5730dc3c947298e521caa812c4cd0bed1ca6394846b0e691cce2ba87be8e6312842e985f68e571cac2c68733186e1cc208fc48f023d408e2f083508c4705845f1818a84c3117c0c84005800a188a108c21104c1407e7f38d2aa03b3f9c67f8fe702da344280dcc8b0aa214ec5b14fd58a16138a7e8c59b0b322ce26dfcb8f07922d9a3d9c0350f6504360868dbe956b01a40748ab4984303a46104fad809603f40bd8142997b120c27d4cbb83ce052a549c547006118761d4842d0825087610e861c8f67035465e80708f3b11743d945af806e32ea2d6c5ad019e16ba3a2c4c3098e2e02367c04f00fd170e18585c28cbb15947d6461b8c1a18021f6c1b520350e0631b865d0465095e01e8fd480bf13d40d240098012043c3a2901d00d22a4c225800900d633fc079806d1a36043c06380c500be060c68886cf03a203943ce8fd11fe6303c19c8d23066e0fb412b86770c8a0e0410342578d9e01a40358cff01e601b468d805f058a095c690861b008609f468b4fd180d201ac67f81d100da346c02f801f0cd240a410082d1035a06bc7e88d22a03b0ffc549501b8546025280cc1df02a94056178839695272a4c72e4fe9891a0f926b4c1dd1ad12a4e80a8fe901ba002401b806b0f3a2a4c706479d8a421e7280ac01f035a031400481a3035e38fa549c1d1152540460e880dd15251e76292879ca00f06d406b80969fd301a46934fdd88f612d27eac1b517c11b8e01e80d70dc53f162ee84a480133f1400480691a4e34961fb8d249fa333a46844fc5880a3f12549c16b152601c27e5c2a301313f161ff80091db13c5610682589c5b0a2478a4cad8b36159a61fc59b00470dc43034009804601a4004849f046b33ec1ff8dda8013002411a806900d60ffc2598cfe846b00246ed8e5d0a4a01a46938fd1046a3972366c4b31c21008e3668022926708441d8462b845a0caa004c0090d9a18aa3d8c2cb19591ace01a86b28d9b0ffc2048ee48c570024011c0691a4e0ff46954009801201a46968fcb0f62002431580690a560fdc01184cf03262fbc7e28d24804701a40118013032638b4692462b80d2349c004c0090f62008c00990010a563f54267900907d2401c61f42358046004c1f4854b01ba01b4035801f07fe383474d81d10d9a3a0c01c820d0c5618a431686210c8a08d4100832312653f563d88fcb200214ac0048023002638b48044fd387fe3972716c49f07d20f942c68e2c86bb179c1ae4fcb9bb60ffc0348cfa9f8b401c30047b19f8a03243d84fc58a421e72716c01f00263ce40a3469581061a526b4c2d1227530a60e88e26956300d47ee46cd8046004c36646e3836a1b8a3e5c7cb1c5a06cc6bc47cb836a06bc6b447b389ea146a3d5c591014611123cec46f01921f2a3cbc20d1f851de61d5841288fb11f424846f5845a1552371c09715620472064c06901921bd43bc84d10f2e0ffc1fb8d25093e1d14371479789a23f447ea477980d2008c00987791a4e3f14804477980d2008c00983ff07ee1de2393d0091a4d1bd606486f50db61dfc26887970ef91bd63a2810f0dea3f2c3a583150e4d1bd637a816500d63f4c3a081531be90016007800518511e5e0358069191a043c0c146f58dea03243cb84d11fa91e5e2bc87968f330d9c83847978aee032425e87970f061ecc7b087988f2f1e5c3c78fe9021e1e5c3ce80c9097a40523cbc0c91fd2043c25e90110efe1e5c3d59015878e404e23d8494a023043c2378c8d0ef93fa67f48069200701ac0c14fe98dea3f5637186da8ef33f14692474580d601a47f446f580d601b437a834b0e870d9c30446f58192400c3a186f507fe10140358e0d1db205a424f8dda8deb1d0c00490030c1e17943bf874102a615e43c186010dea1d143bc846d0f1d1d16393806b1faa16446ff822d0e1d1bd637a813d0e891bd63bf806b0dea07d46fa4745818e01ac010833504821d2c38782930f160a2470147438e8640443a047438e8611bc80887448e871d0c808c06b00d2054c67f500987fe101476c50078046004c2ac83e8a00703240b284d6a0030ffc7734ffd8b1e1802375c11709311b8e371846f0dd503260648ffd1fff01ac03481889f9717bc7e54c23874e308a7fecffd098e13243bf4ffd8dc6131436d4ff98c860f327fac59b0c09032606480c50a3a3bba7f8cd2b02da33fa7f4cfe71fd233ec03580691fd7059c67f4fe980d63f9c0348d109fcf3f9c0b581711b793f9e6e581691be93f960b58e629fc73b9c2b28ef29fc30dc43044fd5802600842c6859104a53f4e3bf86db03fa1da27e8c06b00d23834693816b1cb93f3e2c7824d18cf319c1974fcb80da01ac18b83509f8b15e41f44f6188f63d827e1c2c50761)) (q (ReplayFast.packedGroup 6 0xdbc1b051a1834246828fcc2d7052947de28e84fca3eb3a146cd82a31d8d47ce0f1815c94db010453651f1842e0a5a8f7c1e3020a056a8f6c1e5070947ae1448364a3d30ecc01851e785c20a628e8d1d1124d0a362c0828c9f5700bc01585f9070a3eac06691e5a29601da8f1c351180a0d328f0c50b0a122e7a8c1c0b9230506760ce81c4a3bf0dbc1c94fd39fa6344289dd13b09fd47760cf84fa8ce338446958ec71d3e19c473051db9e3e47348ed51b18be247242f14a17a362285a8edc127066127e61b789f8a3b300dc03951d786a2475608485e2a3a73b1c742829d1d6147464d3828913e5473e0938030a39b0c6418d8030a3870f648e151c9863a47228e5c1eb0311472618f8030a38704f48e151c79d4234b47648e130ce2398a54cc1751531285e5378379142d2dbe2848b6ea38b0dbc30451bf8a2a46fc28e51c38ea60ccc18c8030942b28542d18a12a38304f419a51bf833e07128dec0a3088146ee0978334a3733b4c763838f1cc12dbe2858b6ea36f14242858870a2a312fc8a851b596fe130459651b394c60de450651b186e20dbc50451ad8bde46b28d7c1010206178a8d6c31f069946ae07f81c6a3530dbc81c51a1891613ea435d1a110d5469e11483bf0aa946962f084a0a343130c2608850a33f4684261919e90d721ac2648b18a347450450d51a190de132458e519f898221528cec6110a69466e50a81531081466665181c4a32f0a8c3d951958c1a32821c4c0bb01720e228c9c43b0395231621688c4a323054c708518fa2ea0cba8bec3c922f926764f989f522822672829c59720a546364c8822d13e914b6281852ca31742ac5b551898b322e528c3c5930c3546161f78cad8a7232b28c1c0bd0a3d46062bb8b72a2ff15dc51f517d878e2c428bdc59722e52a4e2a28a92a2f343c4018517787aa12928bac239048e00c28b9cdcd0b760a748af5171848e0cca8b7c0e70b720b24488510d831a4432587c3c9078e2c3a275c18d08fe142c275516d86e228ea8b5c09f0395459e36a85d322cd1e663cc839e8a0b14147d3516984e60d428b3c13122cb134425151638872071a8b0c22d064f0c9c2df8550a2bf14ec2c3515d88be36ec8a4515b8b2618028acc10f20f5455e0e29155838e454e0288146a2a313142638848a29f1304261884aa24f449c27f514d8212057a8a2c45d082d450e2368469163545062cc8022a27f17fc1d1513da21a0ca289dc45d084544e608b8854a26f0f5c2af51358112023c220513380121b6a898d13122651d1689984bf0e8a21ba899cb8109822cba898c4bf098a2c72897c15d069544b62a1823b0abd44ae29f85970b0d43d687a84a0a24f117428e51258152072a737c5230a4e39ba891c2d70525448608e8fa10401447e1d984229ff7018c7fd511d8b32181288dc1310395445e20690baa18717c486151158b32443a889c29d0b7544462cc90cca21f142c30250f989a243e2886c10f0389441e17885baa20708b464551018a123da2213c3b3084d43fe2cd90cca1fb014405250f98262129a87bc22d12e943d6252813109b943ce85e8978a1e317c42a385e2a1df070425241bd822606f2876c483094231941d990eb80b20f9a874c10f1f1d439625e90a6a1bf038c3cb50d980b6015c25250d586e20e42869c3c9078e2c32868c5a30c09433e1e485c0a19b142430250cb8a7e168c82950c986e241c2830c47b0a124182863c5f106a1431608b87d8a18709a41a650bf80a602aa85ec22d0d5136ee1dc8dbaa17714fc2d185848e8300243a050b984520bb415c50b382321702858c3bb0a9142be11485548b83170424b50ab88f60f2424850a78a1214a26b6cd671ade180c6b650a5912a13245a050a38ae215ea850c5ed0ae1425e0fc81f310f542562858608a12717d4300483d907a2352848c1f90fc531261ee8c48a11f17a4635479180121e423b4c0090ed1423615782ad0505422e015802d0532033c8a4506f81960334837508985c2421e0f28386a10b043c18a5081805a006c0a3507f8b462e821afc36f06bd41f608784928c37179430d507b897a124a83cc18f06c941de08c8314a0eb117c171906f853200bc8a4506d83c604140d250699722166c5c54b3b8b32168c59d4bbf8b32168c5df50658b32168c5c6506189220fdc25a47d78232045c3eb505d83f214a282dc5070c114166073894c99cf339c69550558c460622063c1e5038d008601080c7053131e62f28c78a0a70fbc2b3505186de2ab2827c36f20e141367e88b3ea0930464646504782323e3a820c11909250f7e1ef824f0abd40f62df8328a077246c08c8b94a073166c303477f80121dfa81bc3ef107d40d68058ab6907b07d441e503183f22c12817c1190931401e1b7905e9f97124c2e0c5c10651231607088c497bf035c5ef4fc183d6058a5ffc1d917fd2a660708a988eb703f43ad411f808a047a1f6c0e307d9095e06b8256994b0f143ac4c6381ce329210ac2d1042918960708624956b022455a4c5f807e3f2a0cdc1db033529b606d8a6c86f700f41bd4bf381b62fca363c1710d8d19fe072867e8cf7038c33d467588a219d2339c0350ce51876224861c8f3b079c3ce4c5d83ce017a629c03d200d31460828fc08d6307b4358433980c60ce22c5c083010e317c62e808518a642a4628910718c6175c2e7858a8f6b) (ReplayFast.packedGroup 6 0xec2028f46a58f0a6c17b52c587fe3d1a323c20d00723d1c11986470c5d4b0e16490289183112c1fb88c0a583074c9604cf183aa33c2960c38f040d4afe27a851e8d630e3435852bd867a096295dc4fb22913c960ea8f24a573113c16a9028a56f03740ba8072851b0b3c14652b58caa11c2959ccf3053143ee07090faa56307a40b150598b7241628eac10723a93c962268f24a07f074c163865a9f47002c12c4f4781c201d2278c45d09e124ce04289329e6b3cd412f469f81ce0b4c1ff800488eb039c22785b908ea1a7c17b4df58ada3d1a69fc3f707fe34fa509c32f1ebe015c0a14a11862633d2501c53d1f4528068288af8926f24dc508837914cd24de1b8836f140124a6509837106de280a48fc92912560de449b489d9cc234440b78df49133037481f47e995b6236c08c89b08fa31f443f4889d022e22623f4c113022a247a3e8c7f10fa204643f452af822e270a6dfcdbf17994ab6225852707fa11da7f6c0f31fd94aae0288148a55301640a4524f885a493a10ac20d04294a9e070840908ee31d403952a587660fa2458c7e111e6045c45848119022204a951c51b1c4a03424fcc37113f143068ba8332832b03dc31b86330c723fcc04986450c7e43040ca51f789a614527b9c019005e0fa26c9c13d1f11110e2c683db088500767b9801d011200a40128015004e050c6c981469c4b030c05f808f011647da6e4c089011a17fc15e4dc19cb205ac7044d7182d2375a6a4cd491b81353e6b88e25036637223e5c7cb1a9d4a860d88200a53f127c1f451fd818647f294ec24123753f161ed8fc518a9301e15e82bf00430084603529b805a1224932c4ff24ca13e294cc41b0a2213e294bc2bd252b03ac05352938a8608f462a431184820ae2088c31102220ca22e4c5110a6517162f385c90b8a17942bd82770ae14a461569056a1bb166494248178ffe205c08c87d285f7437417d425d841a0972947c2810745096e162825aa51b18d404b528b84da0a0a910c0e12441242e485811917014a26407822d111522d647b811711694a1e448811713dd48ce0229232a50b0de430344f1877213c48a452838bd24a061a6835103d2475c0ae527f89fe32ec27c527d80a202aa93dc3db09410c3e18783288d2f0e3c1638696a24303cc0e89120a40b01249025279a3ca0ecc03b510980b212826b2c5990b0d29ce23091088a7b29cc93c8d64801f0a8c00780070cf218d43108c5f046614f41e0854e9b9f03fc08184fa94e706d46b24a6985a2097a509ca6906f2284a002c459000910361448a71081a29ca6e3c1d301ca1922171c2e30531353e6a78dcf0362371a6b2cd75035e359293cc1b31c511cde3de8723045a1cda1c0c03f05460e0462f5277807201ca348c6450d213fc67f8817502d6384293ac02b028149ce67982929d57117427a8eaaa4e31174755526f853e0b0c17a526d8c220e826f6c1d31bd90ebe3da83aea4d70eac22883f4a4d300d4039526791161d8c44a525f802e497a4a0c925062a2502932c1e70345498e0f58160a4c302140418d62a4bf00b41f34321805e00b419086c29f070214161829d1f0524160d8803f012d2386329863c91af24143f081fd11ad237e470850711bd4976306853494d7039453551f3820a47ca79bc04b1e6d496e0258146a4b305840af80b924af005c03f4be587fa2f9292ac301073a17fc15c52539ef20a0a928c1370669125608b8494a49f1124239524d80b6094a925d1cd0062048c1985249822a1262923c13d1ebd491622e84209d4f17ac7535229a45231da920c28514c9234e92088d2a487166c3a39038a4530d9c91452419212242c2bb89050b361cec920474786ce1d1a920c90b0aee183c482839d06ce40e4484523f81ce11347c1523d80b636328dfc131237d2636073898c8c3f0ea4023861ea47707040d250fb80c243ea8ffc03701ea06bc06e819723fe01ca91cc0f5039e065a91bc10518b948d6053801b084548ce1d383f9091e0f32918ce9f067a3b4a917c0df00e90dae1b58390a45b063482f46b381aa1aca240c0f3090212da7f2ce131fca34b284fced70aca3b3a34cc459041a1a62822c18f213d1dfe06e81ff208a01ca064c77f0f22142406445d18bbe17441a8522b9a361594693522985da0e72913c60f073d0fb601e83ec98c70b246314c1d81463072912c6110a650f7e2c883de98ab163462a4ab583da2ad262fc0d918bd32263068c8886f7035c1bd52238bde4866306921899c300bc6704fed80c63fb20d5c1d303551a662b286990cb94886202803b00e5487e0268f56a43b016479f8142a437012c03f521989a617da90bc05907c9485618d8330a427133c251439585e20e52908c30d1f0d483e08a8492a41b015402c81c2a4173b1c7428d9b0d4a3a7a904c36f0c0d110e044808f0885481e0ab8350a40b03a405452039b1a13fa900c5df0ba20d3a8ffcfc90c5147f605f851ca3d3147c298481186de20428e1c1ed070d0f861f091c2a3b7120c2438384818f031c6264feb80b2051a7f3c31f07093aa612891da9b27072c0e381271b253a9e18b8ca6854b0a241524e7f9fce34447f58cfa9cf70a741c84e7987b212142524d93811600c26c4cea71b1239e26c6c08f23d136066c08ea91b260a8473f4d819b020a741518d8c9b03360414f8e7a92530dc41b78928a3f7))) (q (q (ReplayFast.packedGroup 6 0x117c211408d811a1cca35bc0830d6d22de22480e519e222da98dc1e518312d2e5858b4b078e2d6a523c0d50009287650e83ef148d1f9697087e50232203298cc04b04fe2f9a82cc44f20b1031660c92fd018a4a6c8e65317806e03740b88070a62b09fc19a5313810a0b0c8145311965e131c42a40079de23a1477280071d3d362e04280811b154c3e2f08485090e45d4622514b83ce11747b6802d22954c3603e8282a06749ec2ee8c548d1b317c3469032a617063c8314dc59b8a1c0a45cc02502810526016801b029110a645c8428846f08dc12180308d23038c17a8691040d22e61b78379117122d698588b5022a044c4e7530b90de1f9c08c880ea5bf4b7c44b4f99861a3e6275fcebf0b723b5a0d1cc191e9a068a984c1f323bd4c1e1e3902ea55b09dc85482b6859b0b441668e9293e7083400792ac920f27cc576890703e621fa982c881108607e43f25031978e40c448d5303835e477a980c1f923bd17362ea85cd0bb6178495952ff820e4ac297ec10b035112d623f84b4a58f15d45dd44b58a1612d295ec125026a00c2607c1cf181d41862609060a3ff073c8ff52ad85a24af2950c0e525594a6e20e929aa4df0364937489983a22262482c0d712092636227898c8ef311443bc41518c1e0542934c18124353cde0bd8f36a4c30354934523988be441290fc1af2471475e04092609f17078c7c54ce1805233828b7c069243d43c618f91d69f47113c8b74f57899e46720d5c0e303551d6e00b875a9dd70c748784b1f8a122c7a631c0571ead303e06b92a08d0305040a280590f8111d6016815e84ab3fcc8258fa3181d001e12a80071b350956106865d1f9a189c01f92c51a56003c0f8c2811d8d001e106865d0d021abc2b288c11dba412c34782d3045209540f88eeb086e001c763828301ce16e4963920483e3083432e86810d5e15944608edd00aa4bf4825868f0caa0b4c22c83ab22324bfc6958ec701d2039c6318475076207c473052fd841a197434086af0aca020404387bf1b363bac2ba88c11dba3ef602a83b3086e0f9a003c5651f7a3f3431392ff000e4b1497e52ff8aca3ef434086af0cd64bf61408d2aa0470e643004f2d89ea3cb234dc2d30d3534f62e99022926724cc1fe8d3e926724cc20184091a7924ce4998f08a40704ec0948a92a123183c28249f393e607d40fe88d893e7424442049f185de16742dd49eb842e0b8a4efc37920e126f64de89f113d611bc4ef49eb93e615dc901850313e23fd44f552fb899a128a94fc15d2446058a901c5330c1a27ca8acc269069545461b7909482a317b42fb414f82a2053c7dd4ffd8bce3ff28a7c47b241d43a62c88c3aa0f714e42b350258bc20c740d192029f973ad46cf829f1d953e9e7d38bd90b462f6a7d3c5990b362f5a6e0cdc11a452ac67328e1502d634ba30cc08100c20354558400f841a0194151803f010219e400786350c42186407c811104611a6e22c85650d353d9e9258c4b82663d7a2a3c54705312d363088f3890cb45448a78b13099221924abc49f21011c4602c929e83731c4449681b921d224720bbc15302ed1c460dc8711128a3d643078b4d099a1e644ab4b4d923a043c4a98f59097a3f2a388c1b90e222d344a9891d1efe1fba5a6c7110fde17bc44d895712ab1834812489b83fa14247d3471192ba488c4ab857721fe256a387ce511c0205ac68d42e585060b9413641b98372043c3878953098611ec24989528e1f257438789450372254c3f789390e220dbc83889570c1a488c2fb892d0bda30fc4ad471188f64562387c1b912a611ec087860f20f614120dcc10f0e221c3c09f813d026e226c3f781b90bfe141419784bd099a24e48e6895703ea25747b3852912aa140c5a6841d188d141619785d50bed06e609b87ef027a226c0dc85d90906255430d895703ea14120dcc57912b204dc3f7813d1136043c49c857712b614e40dc8957099a312c25041b983ea1d647b383bf12aa1f040dc84bd031a14a42818cbc9f4b14e47d252f7897e4bda97cc3bf0eb14bde2628952969b11bc236895091c301041e688e1012d2c3e5878b1b078a2d32790d2f718363c8297bc7910aee2bf297ac1d104013c867908be8a3ff05c48ff48d18226045c468508180b242041f452f381220a7c6c452f1803200ac0a1517980b22f72458c8b122f2045408c880aa2f321a408989ca9f4329d40fe8a6082e705cc5358fa1127d330e2298cc2a2570a2489550c1826e128c2f08485090e4302753c3171d4e45e2977c051014d05de0898176a3bb144c8ee507f805e0a5a5d1d07f17454bb68e68332a5d70f7425252e997f2015c7af52e78b220afa137c31717f209bc1ce52e59f2610b43b152e3805a006c0a052e1a5c2045408b88b2a5c323d408989cca5bf246c08989f4a5bb14245cc501f8a122e7280ed01d203d4b6e14483ef1d59350e308839e926734fc2028d4285970b2c499489d9fe22272192c5bf0a6e0f6c62a83250949419e8338386983b0efc2058c1ca33346640c152d983da147296bc5ff087946f62c891bca5ab478430252c382ca051473f4427886e109a91dc0ff2475209607192c2902320441b8837910494b4e0da8696a5a3113406d842f09ca065c3318661016618e42098007012d4b3e0f281c2a59b0b741834bf781ca2fda965c0551b194b2621b8e1a9e8f) (ReplayFast.packedGroup 6 0x4d348ba8334a7070c649a692eb239942661789098a453166491485ba84a3473412844878bc2121c9c0c48501910946925802b019108fe5c8896f1f6e2a3a104c13d04121294128823ea6db4db464ec2b319394dfe0af8355090e128a463c8c7073d4df66a19055a0aa07a40c44cef848e33ba0b7ce0902de348a9b2cecf1c1212cc76a4b858a124d92545ca8b14662e144b58e2d15a54b7628592dc9e3f4c6c0f2814b0661007e53182470472007a531c32f066a04e48e6401f803e47341984947928e298c7db8ad6847f08fc78b4203827a39e410184a3090e3c7a9bdd36118c94de68c18532a6ef09248dd537587b20c649a6537384924942533c1e70a39252e4a58af51f6e299a9b8c18d23d52aae7db8aaaa6df0ef48e4536d80a6015c0e5423b890e08ea725c48b09f1388e1248bf89b6f0c043a0424b8b1e146211dc24b047600c263dc58f18f5150e2a085432699351e23085328a27144c29946b3913a46dc6db8d471c461acc725536b9a5637740b88e60a6d33d2c8d75367802e02a29b2c50b172d4d8e65e845d26c3120c93f535fa6b20d420f7c0b903dd4d762f485f90906178a9adc04b0949151e089905685c30b842a34ce1803633829acc31702ba03f4198534d827e4d329abd355094612841ea92bca6ab121478b92bd07ba129a884d10909454d4e28f8532a6a307b4068534f85123ac2890c12b22414d3609580308f4b11fc28587a4989717c413492070bd6312c753534b8a161d0c1a65207863e481a288c511244944ce07e835082af055c0185121a2ea2fe2583d133160d416e0b3912086f30de482d534996823edc4af5343a4c6384258fc50b163d451e09e8d93268514c68a38530a68f028c0e3534586260de47a85343a61e128a9a0c30124d929865a18a2714fe0de463b8b40941707147c5818493f327e45308a0aa50700e48084a6193f20de45304cf399e60a5a860c4cf218105de0fa84c702ed1c5609b8714a2bb4bac018430385fa0c0c068443d8bd2178c8ae849b087915be2b7856b25054cfe02a8c9ea67b355c6ff82a11c054cee99d842f085a365299dcedb0866366299cc32107cd4cde8e48350a66b47cc0e2533384fe4662998c5dd0ae14cbe7bc81caa18b07940e24e17a65a4312173c30505cd00260048e16811b00240464e0580123812245c0090915318e0048c62a61f00249874237801208da95ec0092579480e0049202a04b00248124f6780123d9a860c00921814bb600492ec952700245494ea780123a9a965c009259548f6004923ca36300248d852a380124a8a173c00905cd492e004924a9b1b00246c64ea980123aa28e6c00923990f8600483e0a39300248e45175801245d2670c00919c130be0048c2e97d300245f44f1f80123c7a068c00901a100c600480309e2f002478b532d82320454401532b8792211a588cb43162211b45975329a376135a993c1191ec54c9688189a8a45f0a242c34c0b981613f28eac59118f1473e1808a4ca31f443482f517d8bd63c6a8a1c59101460af2899d14316250d861b383608f2303ac183477d88c2147236dcb1d22fa2cda064c009231d01b61e48abc80d30f54250401f801204e48e74013a3aa0572004c00900da1e44009922f066a032484884cd097a043c7b1877c8027004c0648791003e01a48994013801203243c884cd003e004c36d523186ce451a829c53f20a548be036879100d7183c7bd406980d201ac44e51a7993e072a802c27d17f1291e1698a469fff0e9c1e64699874e1a6263dc24d057d31168d383308e8318441d14209827a31ea101c13d234e3112056c209015a080a00fc4d31ffd004e0b2801f0026051c3a050039f9a189c9174f6581ee13840cb4def810e020c6f74c7b988a17842524b59827a129a526c0a325cd28be0878f628f1f07541004789a46238423c1c13d0ed312942f0833080db01b43c8474180d601a40c18e7f226501b63b4874100d601b4004834b06ce01a42bc85770f061e2464582291eca0a0a3c5c539078e153a3a0c7410ed200243c780230b321e2a38ac5e918f60cd499285e10bb6175418d871522ea45bc801471598f617848bb932309a2133c38a8bbb16c211a459b471598f617848bb9323099e13447af8715149a28bc2348a268e2b1c5499184d1066a31ec2f09177099e08a4993900513be2d62993d32309a2133c38a89df165d4c9609b8f5f0dfd4c8e09b8c7b234f178425150a384e6428a6a7c2e10b991d2e067838a8e2b3d5c63d85e1026e129409b833500b64c8c7af871518f60c6c6a791a7264a00c4004874aa64b04dc63d85e122ee0f64542846914ed1d2e3a58030a34f04dc8d38334a64731ec2ea86d5154d353e18c8c7a9a93353c6a450578a1623e26b0cc210522415a6a7cd4f036a06bc6b049d18a12142c4e8532181b6039c6c84d7f853a35fa6b5c081010e35aa7fdc0831ff522de29288b6a63f398c6ce81b11c893c3605f83869c2f3c5c2524e058bf2178c245c48b091200c233ace1d1c2e381433a8e189c57112c22784491e1937de22785b908ed37ce7ce80769bdb225c55c9309160937a65e384bf17291f2e1f787ca8c5f18bc34982de985330a40e781d71be530a66148de89bcf379c0eb81d103ba38aa6f3cde7039e07646fb4de79bda379a6b8cd711a454c765df8bc299e308747c6834c8e67)) (q (ReplayFast.packedGroup 6 0x485451b81530aee245e2d690651c292396472891710ca135c672839b0b323bc480682dd2216305c7778c0b23c1245e43284d70c1e17dc28285d50bda0cc42d68ad71fa23bc2472c8e5112e246c7dc8b9491cb219426b860f0bee14142ea85ed066216b456b8b3b1de11df64748b1d229e215217dc2fb1a860d9c3be88e518ee2d0a472cd4319ca350c3a0877d12362e54472847b098241f2484ca730a5d1df63a086112446134c282827b26f90bee17d913109aa242448b8a2f165e16642848ef11dde40343be4a2f945e2e043cd92c6945f11bc48bcb43178e41845ca490989aa44c434342fb8c1e24240a885ad05f62efc7789229236910062008ee885f7183c48490911e9e175419881510b5a0bec2378fd11de204cc7b5824104fa029497b83a11e7a3f2a17dc60f21223d3c2ea83311e7604cc0a882fb16362cec25f8ef085f705942628f6b048209f413980a51de234ac7638e9f1b360b4c06f82fb17d9242630789091ef62fe2484c60f122e24242b99229145e239a484c9170c1e2df4914890896fb16b448b84bd178a2df42cc85091de52df62848bc2922f15dc48b4b238a16407a50eca7d144a0de4591491796fa16b45df8ee9143a245c9428a74922f245c0c083ff1a5d2df63078b7d073e2f142d68cef0dfe094401692b108de3f4470a8ea79dd212cc7794d25a01234925bec60f073e183c6438ea719de3dac0528bc51e3e2df2753ca2514fa3edc4ae4bd5819e409a5e2c60f073e1d2e0f6874b25b12f0e47389131ec223d25bec3a3263e0a042928fd2945f24343cd88f4922f183c91388e507451dd624e89bc8d0f3e9c455449d8eea127438a8687122e2d042608b92922f12f438a860f1eb2424479d937d10d721ac58c84bf165521ae26084c516f91a1e48b868710d6224c3a08d431c460a0482a4a1388de2f1248bc68712322e4c26a87411a8628bc472c3351e3e405c501486b8d0e2f445c98c6f16811a1e34384d126451a1e4358f4f0baa0cc409990910c1e05947b58c7f04fa09cc13f8239014a3b1c1d08e9f1a56366c34385ab1d6121ae269886b16562c647b1810f1ebe29ec4ef8a2290d715e42bb84d310d62f545e7878b172121ae2378b7d18de2eda24ec775093a429425e860f0bee21ac43fc5cf15d912763ba887f0939156e02c8711005a050a24ec7c9093a33544728a13169a156c85484870b26128c25083d52242245a2adc55b0ab22a8e8d2832e9427246444a914f1725245e44a8a5d242a4642472c919112a2f140fa8e60893b1f2426d88e511262fe47af92e904fe127409581931d4e2d342ad857a91cb297444a9345156d224e5e28b4108de2f6a43fc87f122e284c5e19101112521fe43f88e514262cac880885090ff21fc524c5ef062e2fe4307826f06fe09cc9af487f942611bc43f8a49268a2a8a69fd2ad06692c0618086ef048217345f34af5878e12442de854e9427183c509909119aa17dc2ea85ed066216b47788aed15ae4132576c60f0bee175419885d321223d64250812b1e72157437f8311047245d41ea859295af015c0a1802d1dca15e413f83e91a7d284e266884111b3183c1d1839f192607b4299484197f23d7c18b85ef142603f48b447759606236456188410eea131457647758eea13048608ad69083132442048d99602183446c84d30bee17b457d88aa91b32364580857910822b0c57a8f4515ae0f1c9244f458c1a1334650919b26fe3842580cac3160211bc5764e799f8a110c1ed858d1cf2111402980092526029405e91491e8944ee444905311092aa653b90cb1551329e241913b076613fa549cca7152646c2506c1a100611c4e803930306290f7e50688bb13f628c40c791fa849b0f7c389824d1f9e0cbc09992fea25b133c89652ed8a9e16f424b51379f8a0f6c949824f00110f7e126859106660f7c2ef913687bf0934389833325da177c1ef406d878a01b2479c8f307de2372896c58d08860f6c93d912d26a94cb61ed8c60a5ff0f5c8e652e19bee0cc289dc483227632f2929c7af11a306ec38047d78fae234441b5097979e30fc5e44e17972230fc5c54a51a6d2050a3f2c7e525c221b2455c5ad1de116969968e1711550fce29f85a507e6159a104c249041115fe15c82bf0afe494a0cec15f033a05822a1cc550886150c7e248d594a6293c8298a50907b235484b883d15d137de2f0938297cb039c6fb43e181ca2f92104c3e11b260822101cd9304054bce3078c349ad7020c6b5517786864bfa82cc48522ed053e031814ea04b0c7c8124ea78bd63a9a509c317142507661649058832b07640ca52d185da4bca81fc0e3207d2fde0ea8bf69d53076c968400585a600125f2c44b17c9187e043861e92073aa453148d591aa1f7c0fe89028e2b4dcc38a538f84fa1d02956c05917cd48561aa921502bd42a618086ef048217341888be687c3364c1f0426784ce0bf414145cd80a2012c956828286230c04377813f0b9a42a489f8310a71b1bc415e538ba2862934378c2fd0531173663f824105063de403f86f1017617329b1d361084603340a5936290af0f1c1e28856a61f4c3c8bb801e95030f1c1e28a80a2f3027c02e51718bd645e48b88bdc847f08fc51b538992fe2f0c5258fb715493c360608f0ca6b309a41a6835103d24d6225cc60309714e1e1138030a70b091c02c8334a2eb) (q (ReplayFast.packedGroup 6 0x29521c5ccd514b909ee5808a5c84df22241e3886c8407127c90e40c981920616202826e819334c41ff8ef480d701ac064813985022922064c06b019204e48ce874104f647048dd84da8273080c09c806b01923d7c19a833104f60c6c1cd81cb256206147bc413980d60324097813900fe02ec05c8305073609fc5fc838a80d70324035849d0a82183c1ec854309ae4e3c6a187411e562fe4531832f0bc2176c2ef861b0b8e071c21d84390779150e6c989130f05150606485410a861d0419a936d0395150e2a08741200a032409c849d0a824e3c6a18741065e176c30d8c9f0b8e071a2a0c0c9093a183c1ec806b09ae183c09e83310bb63ce43c19385234e292224ec06b0192080c30887411a860f6426d813d248e171c0e2420389aa1c5426e406b840601ac84844799b2604f4473420388f20324101849d0aba0f5c7d48a62893b080c06485430af6127490a86ff117e150c530889d112a222c3cd886e840703242a1919d11ca11e424382030aba0cd4087854106223d8c424454188f20324101854317f23cfc274c15f1139121e8a383e288f3121c711848701923f3c23c89030a8213a42ff82490abd13a60648b59233a44c42748487108e121c0648fcf08f2240c00d802f16b24674898854b10b609242ba8c6705ca0a5c64f82771a563a147588d9b1d3e0a84323485b81922d648ce8d24908f163479c44878192121c2a1c12f0315121e2bd849d126629821ecc12f15ad0bee429884708da212a137c3f71a650326137871505f628bc05a8305122e121c52484dd094604ac1ec802f063203221ecc26f0e2a0bec51780b9060a02d41cd807901761ba41c5826f0e2a0bec5178305074602d424389171492137425083d9094617ec2f5831719c215ea289c55511150e6640e892c8623217c440846b10b50bee137831105f60e645fc832f066a11e42ed8319027e2d34374851307aa4dd42c9451387322a8c14182ff1bee442c17d831107322fe423c826f066a04fc19783190dd2245c551828305fe37dc28986110bc2128426685df0baa15c42bd8543228a14ca289c6110a26107c0684df7873209bc1978311066a04fc2f08bf908f20c643be86e89603246455b930b17612a8e17d86111f351a7e6fb8d1a893b09a45804399a71e0bee13782fb065e0c6419a813f06222fe423c86e9052e176c38a9215093a127c1d9937507aa42449b085930156239479c869f1b020e6413b8789113a208a34fc9791286260482288a4893b0bec24e8aa304dd0bee34f82fb1e3d1fbe3f788508d3f09bc38a849d02a223941398b01242a1a7c42a8b2f1fe2429a34fc26f0e2a12740a8869f11cb2394988431184de1c54188449d84de1c5426e82fb84de0e3417d849c96772cec82646e9a39a1ba242fc46908de217a34fc38d0d3e1272798d1e11ddd3c7e124857a9c07214c427859b1c05367639381b9163e367474382a11d653a9e7878b6d08d22f1a701c827250a20526fbc3ff1d35016602c83e895af2b5c1cf4d25a262339a576ce771b060a8474947758b1e2bb2137c38d064609bc3ba4cd592322adc7988bb098f7111420b4c0b805a006c0a14bc597ce0cd25e1c58d07ae319a137c38d04dd2df62f8834c96030c5c2f8834d06fe0c5c2f8935e95db0cd409985eb049a31ec15c80a701764aca50eca1d16592b5e19891770305296601b80351a951fbe3f7885285cb0b941ce4a498c1e0e8a51cc3ff1af11a7e13782fb0d3d28be66f807f027e0cd248bc6111ed51a7e34f8611251e245a503c1532679245e48b892d9a560ffc77249178d3e18440c98f390e2a0c44393849f0ab23d7c2c9847912251c9e69287269227127c473c3d525c11a7e38a869f11cb13142648882917f121c25084a307aa04ac43fcdf70191207620483fd1a4d1a7e38a84dd0d0e158438a8ee507fe34ac7bc827f04f20a046cd8e851d3e3b1c12dc20d001e096a200c58d18750bee38a860f05f612f443f85f685f7100417d84010aee16b438a8a490d3e3f4490a8e15244e1d2c753469f965a28944ef8a7c88031c542668cd515d90bee30782fb212217dc2f685ad04fe3bc4139827d1a563a7c763869f1dc90bee17d85770b5a183c2bb83a304fa0a0419a849f0e3e11bc5df42fba44e1c54188857714923e3478f8715242a1d2c65e840105f62204418837910ed1df62ef83bc8dd34d3419842fb8802054c7018e0d07de0bea200ca0714b24b6c49a42fba01e2622137c2fb11ca184413784bd233e328484892150bee17b42d6827f08022cec70a84ad1dd1100637484011a5d1ba6260906484df1ba43be88bf11ca1ba426d86110d0e15d440e83170be209bc1bf826926bd207690a8e11103a239c0a98a38903b207443748e782a61e6c52a48bf8dd2136c5ca8897123604546ee92f12152264455c8297269d1ba62bb88bf0dd2210490a85ad1fa238547e8857916021fbc0a9892d22e6287a3f7c84f0fde45ec42648bf917e1ba240ec8e70f362072473c79b21ba20b245fc5770b5a15e4420921511ce28bc2bc847b12261e6c90788be9227054c2cc8e1491cf15dc420921511ce245c0a98912945f1e6c89d4913a0a628d2473c82b0aee2c04434912b0fe11ba6374885311ce3ee458d46e9908228bc90a8ad716fa230c0a985770b5a1ba44894b7d908228bc7dc8ad78af21e6c4444a2f90da) (ReplayFast.packedGroup 6 0x1b668c58b928a272ab452a8bd10626144a2e6c9832536009492545c7991633445eb438b80d617341248a610852091c11c8229003a285c3f68f0f0b8e0cc40918983125a0e2a2e3ca1706120c6c2e384748daf0f0c1e38b608da30f141e38b4e8b9b0cbc18c8309003a0cd40998123085201ac1c18a170b9a1fb414b86d11e1e260c2ba8bc307163e9c2d6924b1d7a1c8c14487668da3289c9a48a7e8b9b01ac50b8a610fda11d478785c793060e2c3cd83d88a272ab467a898488eb11d44b8442980d60e0c00e813724a20cc411c85e10636459450b8dc522ea416421490bf25fa478428a8e471bc636a40d99095120110a682c9265083e40aa0b7c16f1da50e5630485510a724b721c4c7451da5056e06580b9145d04fe2848bc0803b007445f80790712056c00e88bf027e14bc05e8079017202d413f8335065e178455191cd00d210a428f413f803a22fc03c813f071309fc5e2437996763b5a09fc01d117e02f403583891ef2127405d80ed0bd604fc63f82410bc2175415b413f803a04fc0a1c27f065d04fe00e9315003a22fc03583891ef217ac05a8079239a056c92c84cd027e15d460d8512827f02e405e849f027e4a6c3ab9352827f133405e8389093a04fc295915a827f285c9b240c5904240e440f401d82b601ac1c180c5002a009405f80c3072a00740a1813f099a18348f4413f818a01ac1c18395003a3c74045813f113a204436c86d11c761b8209fc0c5002a00940358383072a0de40a140c5818a056c09f83310baa171c30685f6827f031409f806b070617342bc85750b5a285c7d3919f1e09173609f8c0b00d603140ad80590b8e1834298881113f2132467345c780d604fc06283830aff467c374455b9e023aec2c08f0488eb2e4c67a8a90818b04fc06286ef048234fc03584db0aee0d5439385c6818b01ac25e813f0706056c2f5855b066a0cc41148249048e176c18d84750c1a057c2bb8e7f1022171c2bf8727018a0efc30d8555087635343ef457fa17e15fc2c98c6a8aff4bf42bf8d4d15ea1f6a2adc13f08ea15e42ad84750aee0d542bc806b07061c9c4fc8dc10fdd171e1c18b3e8aff1f7c41687a510e50da649b89290a72153c65283c7150228a41b48ac88a27285c7d38ed688eb136c09fc15b027e090423a85130a3718342824513827e11d43778c7f0bc212849bf889d15460efc9334475827e056c2668a6100d61334377835518fe0c649a68383142e37043f38833112e1e9423588792536218209fc475027e3112207cd3707fe3bea09fc15b08ea04ac28d84a1027e144c2bf842900d64dfc44e80ab081e461c516457fa6ea310228dc5e12701144e1ea887e88eb056c03584cd08ea0cd419887690452092418d83bf02be0e0c50b86ff0a2513a62999145077911d60ad84cd06f32d34530415b80d6056c05a8f0d117e0e5400e8f1d018602fc28d83791b823f9439f8f190ea90de636b86e50db20de437043959e3a02240458e7f10223534368415b80d6056c63f82410dde175418c839517ce014423a87530bee17342ff938c88eb135c1cac15b18fe176c12085e10baa2d1c18c86ef027e4d341ca806908ea15dc2fb85ff0afe0bf494a8299057911d62f08aaa885343b49b0439582b61bbc63f85db048217842ea8b4700d60c6c24f815f1029056e1ca84750b8e0cd4198827f048e0c6c2f0806b070609f413984e902b62194409415ba3de3f040ad84fb0172029421445c7a632171a3a9c74507061ba650b8ed28b8f01ac1c18355113a20442e385770b5a21947368f05120e166498245c78ffa20cc4118a11112911d61ca84d688530e0c40887eb1a9a1f8c3ea8fb70fa5104615085c6881f0e0c1d683af0822103c0d88428872b1d4c13f87530472091c3748a630472091c78b824900d611d444e839494c71d4c11c82470dd200b478b806b16b22edc82c8e7f0156298c6308d8d24c92ede24f875300d608e41238b59102b1c9c40a4b5d991624a25acc4750dd11d4e03583830bd60cd419787530bc2176c2ea831922ea33cc5ac8aa3072a2edc45f8f7901da02e405e8c1b183212841ea8ca70a3a2d744fc891f099236025dbc35511392a8e2f0937509410e561ca857715461fba1cac8110ffa1f9c44b8883108a07e41ca4b59865e2d6445f8f790bb617ac2f085d519e602e460c806b01da0e0c60d80b903de239c5ae8429123e4c7c3018fca96bb3afc5918ed496b30cd4035835516b220561c189f91b8220d440a90c910952d6619a8b4d893e1c9a5a3c5eb117e3de407680bb056d2cfe4fc8dc11c052c064fc8ed295af09fc499475b8eb6057a409d1b90f12204a555c02d02be137444e8855154701a41884a85819602e41834a6390220e0c0d48d4d06221f62517c307251528b644a88791066222c4308f770ff9260e94d8e25006125866e685552036322c1e48b8a925b37341ec41df83be391248bd01d1045244e28a8f30920716b413e861691cf449c27d47ed93222f6c55c8fb714bd1fae3f587ed0fea0de43f948bf99be01fc0258334856f4acc15b485f830201fa42dcb3920722cfa423cb3b1f9606e238aca85145a2d747db89628dff35c470445418a82260a323ca45153e2edc64d897a8a83150452945c7878a0f1c4b04543878a0f1c5a3454195562f3a24ec5f90bfa01dc93c8c7a87b3243c5d38aad2616)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x742f58267041215e405583e3090e04f42fa86ef22b502ae00e814304ce08242bc83b900d61e0c1b48c7f065e02ac114827f126627e423a43698bc21df2055c01d0286099c10485f50f0615e4035802f070617ac14b859318d60da40558389019102ae1c18b3b07763be475e80ab0266434c216840d12a108260358383142e15ec7d3820926ee137c3a28f0484cf15dc2a282670aea0f8c26c827323810eee4fc85508773050c1dd8577003a0ecc3c183b900d60e0c2898c7f04824a742ed85d5168e219426b893313f22cec782451382860eec2bb8579003a0ecc3c1840b005e01ac1c182970a26150c2a880c904fe0cd48dd849306aa06122a8c383167602ac0998f931df20f245864543803a1e0c035891f13f224cc140827f240a124c6c04513877615e42c9802f0aee00741d9878300d60e0c2f585f518d6105c1b48389019e02f40648a2f045211d623a813287770ecc1dd801d028601ac50b838304ce3e9c77f8ef907ee2c4226cc2670ae2121c2ea8c8109b9124e8dd88648713007413f932884cf1e0c2ba8a6104ce428c2b891bb04f2137c49942678baa0cbc26a8266849b3cac00f4143892601ac1c1814300ee09343098f39201a285c1c4843b003a050c795801f038e00b41da851307090e2600e8389190204bc2f085df1f120ef400f4389803a1e0c26c83888287093400e808f003e107401685ad201a150c2bb806b0706285c30981431e71150e1c291628287176c0a183ac8a2713e427f846114cd14168098122849b0934249c5770b59099e2438266881f1554208424d803a09348dd827f025e4ddc24983e31eaa328c0c140c58f1205bc062424d80d6007426e91470e8a09342078c1b117d103e0358383142e103a249ca6104fe1c9a133cad714c1094600d802f011e381420b424d87062c020c2c06b12663de4140827904fe46e43c48d81125504ce5988b35143e30fc55f40ab962e2c6c55e8c3f1435007600e80ab026633bc120824d0b1e144c63f83190baa176c2f086f10ee904ce00e80ab0482494463f831900d60e0c677813304a2099c2e684930b5a1414118837900d631fc37782310b5a0c6412083830a860614140833b0532032c067851710d639bc5df8ed6830b08c41c1886b0a2a06141ec87631709150e2d6806b1e0a103c0bd828104f21e248dc8a148a370f1c13d4505815631fc09982670bb617d48be44938aee04ca1eccd3907fe3bf213dc9370eb224a2133c01d015609040998c7f06321bbc67782670a0a17fc28982990176032c06792ef180d099e035801d0156090492886ef021e04cc128857704620f8c1c184bd030205f42d680c916763bfc70e8b070962124a128c4d30a3508c649b812313f21e2c4944133803a02ac120925118fe176c099917d19de3724128929b00d60f6450b86ef021e0e0c530823104f63b5c37491888463285c2ca4133826602ac00e824124a201ac1c183e314c2285c11f857b18fe0c642ea85db0bc21bbc1208cef02ca17ac191856104ce08c474542678aa2099c2a182b684cf17fc13381810a6908c614d82fd252a0a646d08eb7007e083c118866f0c423f3431487b117da3a9413a8d308aa30afc2a1cc210191144e94b82b8826702ac00e824124a231fc18c806b070633bc09985cd085201ac50b442989aa44c428a91e11e0504ce00e80ab048249440358383142e0f8c5308133047f1b4436b8b8882673c3c8188e66815700740358cef047e02ac2bc82491786285c197825106121f243b38cf50e4502ae00e80ab026601ac21483df09a6146c11485131516150c5988b3314ee25648958b348a8724dc2d6838311aa252c84b8aa91c5a13047ed8f048a272d7423acdcd0aaa154442d83c70a722e2a1efc06b07bd10a62bb806b003a02ac50b85130266285c5308429045237346378b9288530cd4197810f06121ba423a423f80d608fc2bc8a17071715d47d38606847f0074055823f071601ac49b86090a063222208caad17a62be48d48bcc871701ac11f89370a2508fe00e80ab026601ac11f838b07be146c114896087bf3e9c50b860687170074055813300d615dc50b8a610da242bc19a832f021e0c249768474847f00740558133097a134c53086d10ec61b62099c4cf2645048e8d9836f06e227ea055c06b071615e42bb80ab126e1b841c585790156150403585770b5a0e0c2a183de81570e2c00e8cef00d602ac2bb85ad070604cc4fc8b3b024608a4208412399c617ac19a832f03723a4409185e10baa0c644c18cf3143a444c75e4133803a33bc214806b071602ac2bb8133045208e411f4133866a0cbc087812306120c644c181330dd30f1c97646e1966237c45994543a3e2150a1efc3830bd60cbc2f085db0baa33cc2a1423f8b9a08fa1cacb1f16763c1a11fcc8b12520e52099c23f07be251c8a08e1681570e2c2bc842900d60e0c055822923e215dc2d6836902661504323846d0e2904ce09984119b9a216a099c551191614ec5de846916c502ae1c5857908520f8c0358383003a17ac19a832f026617842ed85d5015633cc37085770b5a0da437284110a82150e23786468823150c208846f047d1b962d68b3b03723a4475e82a11b55104620884cb0a87150c9c444119d1e369c75d84111ded1b861c5832f0bb615e42f585f522b50da61b489f88a8711ac2a1875916ad) (ReplayFast.packedGroup 6 0x43ba0edc1312236071421d91db0949075e0eb81df1bd5075e0eb81db1c250b6607282d889b3442c8de44c3825a45aa249d18f0629122e26d919c890f120c06443bb8ebe0eec1c243af80ae25240a0418f831e0eba242c3c5162d11e642e886707862132014c8570051095619e825480d3121403444759fae09d40c9443da6ba10f20d1c7b5034510a62f8856e8437007410d4411850e49ca207c0e51e4910360eb8ffa84ab0b4412a40c99e56144406443df8b322d8a1eccd8d1c9508860678220866b120c19a935c877b04ec0e543bba6ce323a1dcc5f1043a084c9988cf2872b14547778ee51a560ffc58f438983d632f21c3c3010c2d0de607682be866b3064473432f858e0e3c348432d93f20fbc4944311971a0fbc58d42eb841a003c32e424987de254211cc61118d508c696e859b164504de2639100825f014c64e4127a65a39e2091c4c11ec50076091806b024e007418b85f104d2431c5be81591e1a419c1c38c4b05d24cc2093c123003a0c5c2f8935882470924091801d062e17bc3c68f5f17f2049c1184123803a0cbc09782eb026e09242f783170af2048c03585eb17f20d441a6823902fa3c344818f6722e232846dd92d685d70074197812f10820922097c2490bde04ba138c7df0f962212124c01d1c4615ea123c48b083a13fc0e0844084130064052416f84e20bac03f412b816a01fa091c12b024601ac00e83171c461e347af8bf9021e049c114832d0bde08c209bc27317f104ae09192470039048e00e812b0bde15e409185f9062e17ac1978311041208e41238a5124463894245816f1c0904ae095801d026e388c035820904520de209bc137065d04ae095919f09b609241f1823f065e043c784849904f72e3c1f78b1c8257048c035801d065e04ac1048273090609ec065814b225e48c427d42499c460072091c249003a048c2bc85ef062e21049118209045209cc4b0834d170a1d0a124c01d024617bc197812f862e04ac09b91e304e60822091c209049208a41c4812f02460f145b390cb16d5048e0918334847f08fc36d43898b8e04ba196c32d08210de62078dbf1916104219ad10f16490cbe7af801c865b0cb42a985bd0a72125c5c7401f803e2f42196cc8b1b7d0c469b18dbb26c10bee18882fa863700e496242eb940a0d32167c5150d6509ee126912f069607ac60f8cbc84cf17741269201183e42d427d424da10e470c27d4241a61a0342118c27323c508265fc801c82df42c493f415b8a7215a20a1c59b220d04f68b68adc825f2f445b08bcd222e2e9a091cb410b462cf2064d1dd01a1031644a8599112d02ae7538b1081374a94220402990924cac426401f955a0a244c2401d803a0934055801d0bd605bc2bc860d013631ac00f86ef0662164c20e919306d1007e035801f02de15e4055809b021e0074097813d0246122401691dd02c617e40178383005231fc12083890baa0f8c5a38dc106d2102c39388512176213a014c06b003e05bc2bc80ab0bd6183404d8c6b021e0074097813d024600b424491dd02c613841d2802f0b5a0e0c29082970b2610ac20e929909fe07040148281117e034c7158ed10826195c35c8ebf1e5100a62bc8593005216b429081ad1b820314197827d04e60bac07780d0818b10ac2d6832d0dca031474683ff1a31031606280c91a3e34d46898cf9059e160407286c48193032406e80d51aed032601c80710c4e18a432b86350cea025c9418a38813705bc055801d013604bc2698a0a813702ac0b78579003a026c37783310396176c30d8593087210ec1b4409b803a02ac0b7809b00d60e0c306801f0af2043c09e81230a6215e43068143075a04f42f991710b5a03241bc409b815600740b7860d028604f4016815f0af200bc00f85ad00d60e0c0d685db065a186c104838920fe056c1c2809b145e033c160851f185608c46e0827b076610ec37280c507b2113c13386191b4612cc6ac427b86d2032421c86e484cf34d46808d0b19f203dc7544209815605bc306801d0bbe178409e857907c613a20b7c01f07bd050e9bc88be8247048c49b89f9078e082200fc01d003e0cc409e8c7f065e15d4640875b00d60e0c2bb827f04e6467c26d87890706285c0b78822803f00742ba857714c2099c0a1801f002a02d46c988bf09b60fa44994267825e4ccc8dd41438636057c00d80290aee15d42ef85d500d60e0c00e81430dde0cd413f82732146306c892930f233e136c3c48916828700742bb806b027a0e0c26d857e81570074055824c82673edc52d40c59dfe0ffc69d40ab815600740178143071241fc133806b070603141eb8133028602ac00e80c504ce11e41df827b00d60e0c76b8b3b030a155457a8229092504ce2a0864708de04ca0c2d06520d103160358383003a1e0c13d8267005a06141b4832f190209fc139815f09ae21940624185803a099c055827b005e0e2483f841d028601ac1c1801d0a2a0e543c180c904fe0cd48dd835509ae21940c2427b84ce01ac50b857907720efc13d43b980d6007450b89f90af224dc13387830a36048a1c4c2412715099e035801d028602ac2bb8a1714c2184c1c185eb04ce11e41d980771e3641fc3f6913109aa156c50942678aee151400d8029005e1e0c13383bd091610a2133c577083a10a2104c1231022130c28240ab80d60e0c1dc80770286)) (q (ReplayFast.packedGroup 6 0x9dc1398a4d0cba15ec2f785e504c60f7478b834f85c200c211ac515046a0d3c4e891b70a12151a1a7d0011a5906e62de884e835309a42bd805d04f209dc13981a909ae21947428ec7069e05748408ce7037208748e9415da66a38440ae81d11cc10d3e0a2936b1bba398498288af0fa215bc17886b283bf39fc17d41a984e609e413181df1e2e06a409d834f06fb0bec99a8e7e869f04ec1a741a9890609a42bd827304f20994131805d06fa0a4c0d4437d84c63c5c24183dd04d209e418f42cf81064ae20efc2690af609e40ef859306fa0e241ca82cf0f810e561238957113a0bea1c4c2cf18c90df613482790a8a0df4393837f92ae20741ca437d8bd215ec2c9909309450b3e2fa908e835314540d492e324fa43ac6ce41a98a2a06a43938b1f1a5a377c731817105f506a61df925f0e9a06a450182cf1fa6237c73142cf907a1d6446b41df84c609a42bd85ef04f217a41678c4905c200c41ea81df07aa0c7e393854485c30c7c7a642cf84ca098c14982690af617bc139827704f217a432e85490b5a178c8e483dd25d60144393884680bb027c167857900ba122a167c57909ba23942ba868680bb027c02e8575090d01762bc84dd047602aa004c05d00110b2e0078f14829714540a58eee84e33a847438ef31dce1a6476f4211a5121ff20f8c5d3071105767088d2b066e40746ee85af01e63c4a0a5d1b713a2045c5b7409f813e0a043a0814a813f07c410885f102961844134837f0e820b9c04f85d10a6604262308570813f052c0f8837f013e1d040ae86a3021209c42518909233e3bc49b580c484e307c41bf815d0422052c308810905ce47cc2e486a30686027c26d85e90852129481181c524be10ec501860b1235084604f857a83e3350c0a541a39d36115c750414b813e0e3426e88e5029606b40d1837f0af615842f882690a3607c47bc8691218e0c7c0e5925b027601fc182827f241507c673082111d3e34ac0f880dd0602448c1738eb1088e0b2a108c1d1039e38448f98e4283e30cdc33a86708297027c47284dd071a0cdc0a58f791b3609c41be8e6101ae15ec2b085f104d2146c74f81f105360c0476382c50a8507c61c6833705263ac4108904b0d1e49bc0f8427191ca13740d1c1a30af5052e04f88e509ba15ec66983370be209a428d81a306fe052c75885ab05c20c0400986708297068c1bf82691d3e34ac19b80fb1f9a189c73093171bba09ac351814b02821a0402882ce834709a474f85f10a3615841c683371da645641cd8a6923e60c04891867d1c861904758409f8c1e321c2f785e50aee489c1bf851b23ce16b40eb809f0db605141c682711ef20a0413f8279083a068c2ee8dd51ba6370c6e88d4b1b9606c435245dd8fa20cd47e5427183ae027c2f785e50aee489c1bf85dd0db605147ac84bd0a361bbc20e81a31cfe1fbc2f58145249a0f8c1419023087609c450186d10fb517ae2bb85ad0db63d6425e871f030a3d8c19ac7e50b3622c20ebc5ef0aee183c7ac85e509ae489c1be837f0dde107419a8c3b1ed603442ee8c8703ad151628a85ad16762c7c77941d78bde0d4418f85770b5a3d6426b860f1ed61bc40d6851b0bca0e342f585930a2a32bc2a281d712ae1b1c8db92dd1646166c55846c79a5a3b7c7318fe50dad0cd63078c870dde17bc913837f0bca15dc2ee8351063e0c247ac84d7066a3ecc28a838d14920c1414086c7021e43f40a080330dfe0ca44e846ff83ae34b4731931f1fca0d62378c07f0d9e4d6a363c5151cfe46dc6968e631c8a1b1c6ef46ef84ee292215dcc4d213a0aea374ca0121291b9628490d08dc32c9c1f78bb48977103425d46db8bde2552243cd430af21b6204fd19d090e027c26d46d99f4e3e72243c5cd090d1b5e01d8358847701a4819823b24f509c6138884c8883363422046d195ea1f62362c763183a1612359caf5106d17ae63585eb0b251a4635181ca804f022400a802701161cdc1298d488ceb1a8c99a4647914a044c3fe409f8c8e027a337d139138117760098f4b02b90cd62ee83348cbb4b8c82c44c7898e3da21ddd1ad225d027e30885ef0aee17943a08d431ed6171c180827705ce323c1dd809f244a11741478519083a10ec32e85d126de0d4232ec5e5253e3d2c56546478c221d042e386110b920b9a2eec5dd0ba247cc473460b86ce09a42f886110a66140c2b885df0c1616649a58bb08a8b41649758f2e890f18443a08d431ed6171c18082ff090e323c2a2922514e615ec30885f104d215c42ee8f49240610ec25245eb8906171c62481df11ce0f5450645cd899a3d622e3c37f073d151630887411a863dac17f837f090e0eea20ec5ef0bca0e262ee85e12501091e8f983890a89077e6308483189204a4018841d048e13fc0ef843e8b7b212c87f88528b2b28145fa8d3d049909ae18f80fd04d5160600b91090bc2478a2bfc4cb1e8115be11682f11351156e2db92cc890b152c5a583c90909154e6898d771ca639a45238e708aa313447ac45458906239a1a7c3dd22f109ae13490c680af015c12941578be247241a6834f04d6055a1dec0a10011027604e83bc8a873cd417a45418bf217a4241929b1dd64af48ae451f9b9a26f228dc02b063a098c8f145138502348a288cc7521c1141606b8be089d331cc93541218396071c09091ec89bf3ebc1cf41df8876) (ReplayFast.packedGroup 6 0x397400282771ca107765f19198825b03840378183042a05940d6830521c218a431a81dd04aa04b404581c117d20b2c72f8cc51af2001413b8d72825b071c12a816521c218c432a806f031212f40c1812d039a140c1808305011202a4173842b088e14a4238425582ca43843168645035a0e340ff8899039e37ac0b290e10c5a19140d6838d11320774314863500de060c10a8305011607045f48e0f198a357c6ad800504ee354a0eec16521c218b432286290c6a01bc0c181cd042a06b418282ff071a350c951846104aa379c0e081dd1132074c6ac8cc51c31077615b81dd1bf633146a842b780de09dc2a9425585fe07341828d4325461184223816521c218b432286290c6a189c32b8fbf00de060c0308215035a0e340ff825503820b2c15b8e6b1cd235dc22a83ab24d610bc2d38414859739d46628d7c856f018416a861908aa35ea12ac165035a0e3417f81cd060a350c9518461042a0adc13b8254839b08540b281ad071a03340e681ed03ce07ac07090e10c5a19140ff8e59071a4384316864503fe189c7df904300c20bfc1658dfb1bde37e495c926b21ce37f2165c38d21c218b432281ff0c4e024c7ef90431cba397c71482370c7e0ddc65f42b781c2438431690430c8a07fc72c82d11ad237ec11b8df8842b023c22e82e703da07ac6a19227237e085403784d503110956070806121c218b4821864503fe394c71382cf1ca90856140838d035a023c22e82e7039a07b40f381eb1a8609dc0b282cb19fe08546818d0b1a0e3e4412a8668842b0adc7c88d13042a343a165c08f08ba0b9c0f5838d03da079c13b8165035a09f468c8d1519fa341416c8d0c856f199c7e480f704f7065c138c4e10a290906173824084d73a2476582a31b3d099e269919c84cb2d0c12ec26504ba41c4596425d8c1a09942988a7d04ba2894189826509a63d4442942658af22cd41328a2506e22b1403589bf04ce42f44ae426784ca28941b8826684cb099453e426786ce4bcc562426584ba2cb48278ac504c7183c3cc425d84ba1b6c58d425d803a26fc9118f7f10a509361ff824c82570054095424f958e0dbc53f423d849e08f4018425381e64062126ca5900e5091e0b59220847f159422c8fc2846f019c0438451205108d61628f148423052c0e541f19a5234b42728d0883bf085c00e82528373255c0e541a98c220d720aec3ff1d9d04ee224842d0d0904a60738911129a0a6c215920481bf0e0c1d6832d08c5010e03080671a4d00ce16282ca8013002402e83370086037c2b085f10aee146c4728e9f1226334c0f8812904d61a040d6813b2102051c66091531dba00cc7428d9b047e10ac0ae925b1a55057612e80d5251a19e209dd10902ba43d2094c57711ca244c6ee8c65116a4cbc2bb88e5122617c428d8ddd1a5600dc2bb8c65116a06b46698e9f066e02ac309842b1e3604a48168d9b01aa025c1dc863706a63ac2094ce8526d6084206fc0430012017406f857b0086002402e85ef083a146c094814502763de40a5d1ab24b504ee2f7851b0252219477290811dba0e9c74f833719ce1a6c45541298bde1604250813b0252478c0ae814b1ef21bc40e380b9195d057612383d91eba0d2a0a5c37f0a8904ee9718141239244ca06fc13b11ca244c06f8ee4827717bc20e85f70bfe128c4328ddd02763de4140827f039647d415f87d08277128c4328ddd029604ec99a815d06963b1c16d824c827721946ee83351155010e26e85770012137402e804303524cbc025813a8353010c26e85ef001201740d48f3700964b8c99b41a989ba135c20e84a5009e04ee03f80b9140a0eea021c05d001213742f7851b09ae0cdc02181a912ae06e409d81290062478c1b4831f048e107c1a585ad0b2a4b6439382fd1676471c77484b31c2906a62f7851b083a17942529335069617441a890c521e207147ae909d1fce311c91e82828087017400484dd083a17bc26b81a90086255c97181b903be08dc2d4913283bf135c28a84dd050617d487482fb0e4e2c7c1388fe51e46033435141b98bde146c02b8283150a42741dd41a98bde091c1a5835126363d7427d40438012137420e85ef0a36179426b80430cba4bac1a740df98ca377413d866f07de4a1a004c1a9001209a42bd85ef00ba09e413b827301be0df40dc84d70bee17fc17d82bf22a603f444e41b980ba0994134857b001209e413b827301be0df40d685ef0bca098c09d8f170372091c12682b7038216b46538727167634bc7658ed71cca2ac4770803b182906e6131805d04d215ec004827901be0df4094813b00620bec18f85ef0bca255c36183451139037e13c82690af617bc2f2826501be051497190eb0e4e06e418f824703be08d40a0803303de4bbc97190eb028a091c2418727021e17bc2f2826724ca32ec12685e30e66379c6e0830915620b541708fa106de0ca44d442e19cba34446ba844b010243ea11ac48305c1077e0a2848325c6311c6e784fb1fca1ccc6748ab10c06370206fc0df09ae21949b582fa81bf010c12381de8087145417d8235163e34b46ef81711cc50026134857b0bde1794131827704e62934004814525ce014478b82e10281002613b8273149a09e414d82690012135c4328e611bba4dac7428d2b1d8e22c43f2804301be01c43179038801309cc13c826307120ef4004438984d2))) (q (q (ReplayFast.packedGroup 6 0x9445fb86b908e210ac217843306fa3a72128c261089a0c0c68d80ed1d2a0b0c74982510d76304431a83091d3a0eac2178cc3082612cc71784e11f163802184c2e318be27ac73b42e3885610cc17142518132034c05e8c9508e210ac21782511d390c0e130844d0132034c15786bd08e210ac21784331d3a0b8e74c83b30e650abe037809901720b8a130cea304c23a540768d1b1ca2019c04c80b9055e168433f86bd05c7410c18142af9ca2020404c80b917ee189c18442618102019c04c82c90b72103c72841df82ca47ca017ce9b00ce3a8404c80eb1d2a39440178e9d010e077c75182c90b72103a0efce9d01d2346c750809904c2077c74c4261889a00ec46241df9d3a39440ea80eb1d2a03a468d81df1d260b0c171862483bf015474e80e91a36098418d82af0aba077a18dcd1b063639da130c6271f7e0b8c88c402f81d63a54226809901a600bc31386311f7e19541bd847117ca0e9421587331d4500be72881d501d63a54033844d0132034c05e8c95005e11c45f2842b1d460944749931306fe40841bd425191e21ccc130856d04a10dfe05e83a706fb447c74c437b813203ac74a8be51d4603a468d866b05c715842db402f9ca203a468d8067089a026406986b906f603ac74a80bd05920b0c7518e9306fa108c01782e286fb03a468d84371e8e3a621bdc37b0d6e059438791f31c5d0dee03086bd0d72410c5fb800100e5026604c83699d3e0d861fe8e9a86b3018c70043539ba6080e02f8e9c8133034c34f8e9b01da03a4033844b07ee3a546c18e511d320204101863501323a8c1648351a15a0d3e0e781d1068f38bc6288e00813303b474a8067089639440748d830102080c319903f1d2e02645398ea0867305fc70040999ca2075404c42e19a9e13c46fa85b68407013c170842b085e3a741d9820307ca127c6e942e198be09fc73b4099809e03a46c180811ca203b474a844b00ce034c1a38e9d076602640b2818102fe374c70081b5040618dc31986391fe640fc322833909663a5c0ff83370d623a82101c2e107da157473b4099809e03a46c180811ca203b474a80d304fe39dc01f82a3069e18cc04c837b01f210ac6e981ad04050d3e1d980d3192a325c81f865b1d2e0b0c749873304c210d46a7856d0ad615d421e8bdc868f03a46c180ed1d2a112c03380d3017a10bc13f8e77007e0a8c05782c3220a3a4a1a2c1df1d25017e0d681b11c5e03fc02f432d82fa1a8a18fcd1b1ca202e417e431382ca1c3c0b890b71ba50c2668d8e510607498417ec1650e1e05c43518dd285c30f9c388842b18a6374a16cc53b0d890b3e2bb8b7a85970a5406791e4857f15dc97985ad070d0aae2f7834c84bf097c16e84d884bf29344f5874e84ab169442488dd022626d2122c36f18ed085629f85688243163c2ec85cf0bae176c2fc8575048a16b4090821500ee109c14782be842b176c2e7838720ce0e0c23a9072827f4d1c0458245149a04fc0cf91bd08360c0a09fc13f268e316407f838520de46f20eed06f1ed904ce0998ab28313421462c413f848a450a099c18902662bfc1b78493122a04cc3898afe826704cc7d3813e82671b649a0813283b70014299413393162f5c5598133042a262c55981db03ba1e344f7830d0652043c0e2818d23d62f5a10acab303b607743c689ef061a0c0489e839b031a0d820eec18903ba0c5455941dd821e3d7c3e181dd175a17e402e41dd83b613ac0e241db95662f5c0ee898b05123e9c0ed85ad1d69077636c801d13de2acc0ed900b045249520edcbd903ba27bc14281da83bb2fe410b82ab23ce0e6a0edcbd70b322acc48a830d1efa2e3c0ed88911eae04fe09f860483b724545eb8599022606ce81e8586831300744f7415d81ba27da090c5e70abe17f42f1410d89ea491207dc1b3007a03d4041806708b20b2433b90ad0cc218d40cb809709c210ac21040c9830202b624f8fea8033006493a4043810a2faa002c00500860a047e9404385020c1402180fb060a00141cc81930e4e0c042e280ad1c36446c0ae40ad800a0bfc18280ad0b8a010c39383bf073220740c981ed204610ec0ed81cb038e0484087810d019213542bb8499030905761f185790ab2146426a4043800a05940d6838d0312111c230804300c203740ae81d303fe0d6433280010cb60b54056415d8086057400240439a4606241c6821508c203940b281ad03a63e4433280431a5e34a422a82d305aa09dc68e418985fe0c141cf8d43254607ac0c491bf0c1e1352056cd2f07fe3ba2002c0ad000a0a0468840ad800a02b41408d26825b2ad479040ad815a00140b281ad05fe0e3460b81cd24d604b435586451f22074c28941cd850234bc2b282771a3504b60f680ad000a05940d6838d24d61aac35686451f2a04b47c881d10502077467f412d82ca3e4419b80b103a2097c1408cff068e346a07dcbe901123c82056c005042a2fea002c21502ca06b4182838d00de073409680e121c218b4322825503fe074c0e780ad1c823b440458be91dda3b8c00281dd068e3a72056c165039a0384870862d0c8a0e340d68255015a14840ff81d30c4e195c7e6812d060203ec28a84e10ef20ade236826481f701bc0ee83371d9e0d1c7c68e9b01f63ab212ac2151cbe05940e680e121c218a431a81ad198a0954732846105ce02246ba425581c2) (ReplayFast.packedGroup 6 0x3a8401fc4b31d3500be0098ea10c06306c7514013800202640698e51020e00bc74c803f1a360c7c910803b0c4e18a431680930c6a19140098e2f00be29b43bf82011b0614840758f331d2a13841c781971d2e03dc080405f80be360c0178e99007e0c7c1304013805e3a6401f831f1a36488431386570026000405c810b034a3174181405f805e3a6401f831f1a36488431386570026394400080b90362017c7178e9d02160694270861c807f004c7288001017203a46c180ef005e3a640748d8300260004728810714da18cc049803f22ee4c6c8c18e011eca38ba01fc0ed002602641014013802600fc07481c6807f004c71781ad005e3a640008e51020e02640698d1b063e488401d8bf30c4e18b43bf8d830126191407582011d2a14841c78f331d2e13848bb819701ee3802009c1ad005e3a640098d1b063e2fcc1308d82802706b40178e990002394408385df0baa026406980b9192a325c07680e91d2a360c020843314da0abc31c863b0c7a19143498655131a3a8c0968e97071e0b1c10281ff05f20594233801306b202ba017c0011ca2041c04c80d3016e346c07680e91d2a360c040803f1d3e3a6c033844b02da01f40178dd3038600f415780950c660b0c32d8e9705923c84751407d9ca202dc68d80e91b0600fc74f816d01da000404c820322ee3804064807d0fb1080e74a8e511d2e0e6c467416d800202e40b6403f816e346c0748d830002394405c803f02db06b4077c1b1183238ba01fc0ef016e346c0748d83000239440838a6b0cda19540b6803f07663a6c74e842f07c105b60778e510002041c29380b71a3603a46c180ed1d2a08645ef410783a6074474b8101a2ee380201fc0e91b0600042ea85e1016a325464b803f007a39dc6e9810122dd03be72880010bbe175405c8c95192e05940b680131c0102de05b8e0101de3a7c07dc4ad1d35017e0da805e81df394405b8e0103a201bc18f80610002034c74d844b01de03ac74a80fb20864c4c7498223020e021c0418e9d1c5e042c9654107800201bc7288e9b01de03ac74a8061016e38040e8844b01a60c7c07d904326263a4c0838d4f1d2d041e0378e511d3603bc0758e9508960c7c030903f0c4e080a05bc06f063e018472880010132034c05c9177020e42d40b18e97063a02dc6e9818b006e01cc74d8627089603bc07592cb1d2a0c2674e8087207d02de00080b9020e058c18b831d22ee3a5c85a8e5102fa02dc74f8309035a4aa49bd91828613074c54c4219800202ec14d82a3053e39dc749821905250c0e2708302855f00042ea85e10176325414d829f055d0c0e30e8e9c855f104474942039a3603ee04c90e2819300041288e5102ce374c017c01d02020322000c3031d3203ec74f82af1a36080c6c18e5102ea149c0758e9500c200bc04c80d3017202d464a8c971d36112c1848ea3059216e45f284ad254e1ae47008001006e00e481f865b0c46374c73b8e97039e03f41a48e2f0d86318c279923a861303ec74f82af1a3639440ba809921c6080c6c180fb1d3e0abc68d8e5102ea149c0758e95005e034c316864514e64b0474b430381f63a7c1578d1b0406360c728817504c200ba171c4491d39080e72882af1a3600d407d8e9f005e026429392b702ea18a431686310c6a191432a8c0f1c5e0b8c74c8203085610bc18d42038132034c05c8c53012e11c46e9844904050b8e1578d1b01f63a7c01a8099256e18c432a86290c6a149c01780b9086629b409d8c5306a5017e02f8dd2855f3a6c0748d83010239440768e9501f63a7c01780d3055e3a64171842b085e3a741d99271021a138471781b1039e0c0c90f81971ba603c407b8e0102f642d2181c44b00ce149c33186610126195433b866525420bbc10242e39ca203a46c180fb1d3e02e41f086bb0c6a314c6e982e1895a2ff470042af9ca203a46c1809901a610cc02083e10d7a1aec3508635095a3ffc91980971c0212346e981ad1f5903ee0178e9b05c2360c15780fb1d3210cc18140fb855e39440768e9505c2360c74d802f01a602f40278309085610bc74e83b3021a0f94717849f039e374c07d82e31d450c2615782e11b063a6c01783039ca2112c04c80d3017207bc8c1852109c211c435d8fc9182218d4184877918a6000c74e8dd309ea017c0c090b71c5e30a40cb42af805e0b8474d8e5101df360c68d8035089612f404c80d3055e03bc12886370cbe19a435a86bd05da498431383031d320c4c2388c0f085610bc1b5ce2f06373aac74e43138102112c03380d30a423ccc2708309085e3a7427a8e2f0362073c0ff819906d6196a184c0d30172314c04b877906a50c0e93086290c8600d42198c531ec63ffa170c02f013203a468d8e5104a2438c0178e9b0896026406986270c62195417084770a4207ba170cfbf005e03a412882611d3239440758e951a363a6c22580670132325464b85b91d460b0c74b8afd0ac237d488c849b18d23a72161c367071e40fc1cd876a84c303ac74a80e91a363a6c225809901a602f405d803b184601cc2b086270c62410c32a82610b7216c475142619ca203ac74a844b00ce02640698c95192e493c23b8e9d0a421e747178083039e40fc41293131d2e3a8c1708e9284a339441898d1a805f00bc75085251ca100be7508e9b005e360c728808100ce113404c80d3017a)) (q (ReplayFast.packedGroup 6 0x3a5c0c88e9501ce39dc22580671d26083c14e80d508e210ac1f185790ab20ae44af40d5810a0b1c35d86c10d723fbc349865b21360db417a40c981923a52069ce9508c2032675185b904c902de25584b306723a7a04cc04b1ba6004c0f581e71c02394471781af25e901f69108c750275012e0258e9a807700ec95b404b81de3a7c03e809901a6032407784a102061f042468e991d3e0fe40258521002600048368e511c5e12ac75090b502f6346c01d80dd00e618a431686430c8a3ffc607842b016d034e02580d51b06034c07e8e0081ab03bc74f807d019203bc74f8e9907f2012c0098fad01ae346c74e80d508a2308c2b080ec81af03bc74f80c91d32012c7d68d1b09563a8491b816c81a703bc06b40c99d36032406986bc81933a6c06480eb01de3a7c72883e10856485a075c04b003a0522069c0ef1d3e0ff402580990a42004c82180eb1a36498472881351b050326077804b0002032401683b300d23a746168d83085e03ec0cc8d1a81933a6c0778e9f07fa066468d80e1019203840778e9f07fa112c04c8521025a11c46c1842b01a5066674d80ef01d63a7a07dc01301de3a7c20492610c621954316864501aa012c04c852108e211342248ea11d3a317407d8e2e825b012c00092ef01de3a7c04c852101c210240ba40ef800202649348d1b0a423a6c34f844b01c203bc74c849f025a10ac23880c981921af2096c0ef1d32038402580990a42004c0008c2d242e360c1d992611d3a18c421792b4824b12cc70040ef809602642908013024a488463a8684809702642908013000206b40258d830382394471781cf01de3a6407282010cd2410c9108d1b025a49a474f412d8132012c6c1801301de3a6472881c11c5e073c29081ad01ca08043349043244204b468d40ef8096360c72881c11c5e073c0d680990a42004c07282010cd2410c0778d1b0d3e438a077ce9b013200040778e9f0a5e12b4700817b216d05d6215843705c611c2025c099035a14840258e9902ea346c728869f006b03540099261006a18b475086450f1d05d604c804b1d3200040778e9f012214bc0e381e705c23a6a06bc4ad1d3d012e02580d71ca1012e0258e9f035a004c000926917e6346a0b6ce2f01321484009840724c218b432280fb981e3942025c0fb1c0206b474d83f9074e10cc0208013028e238468d848d0095051e93080d517e103f607e801d255504d6072801300024bbc21584371d3a1124557403581ca004c01a92610c5218b431a8645012e3314607842b06d5017e07280130a21012e07e804b02f6017a098c001104a0b1c7518be91d2d032668d80130d9502de9778d828133394404c80c9026202da064c0c91d320496000842b25de10cc6c140b781923a6405b83a71d3502de0928013000249a468d80c91d3200ec06e80730c52190c25e810f1ec60f3204cc001024a49a468d809901923a6400981ad016e2fcc6c140b7816e06b40008051038238bc04181cf04ca217c07280130002325464b8d1b00c200ec910877f0c4e18b41c686450402119c32d82c105de3a5418382b521250266092809909a904c609280c9016e3a62092ce9f01923a6404c810b10ca0494096c0eb1d35049628a84e10026346c91086270cae187474e845d23961472085cea102033a7c2558e9a81ef12ac75040c98192026474f8e9b077e043c1fe84a91ca2149c24b8b12819303dc215809909ae39440be8e0103a200040778d1b01ba135474d869f089612cc75080c900b20ed41db83b323ee3a7427084ff0ef2079c32b851d0d7211842398ea321423f42064ce9b01ba1354009825d0aba15cc73b92770c4e18a48218fbf0c6a032474e8c690f3a360c4828e2e819308dc935859d019103de00080ef013212f41df810f0d3e126458340ef83021b3a076cb3b019316b475140999d36026474f83fd192a325c25584ad01923a847008135024a04c40f58be31ca2149c3c085150f82120c8128a93165214742308ea30b360992075c4ad019205ec70040d38026498431686310c8a19542558ea11ca2149c60783e11c5e10bc0868e9c819312ac2568ea1216e380204cc0c908560262064c49f1d3202dc246801301a6060406440d3893e3a6405b848d0026000490d80c99a3600ec91086290c863ffc74d40b7800210149348d1a81333a6c24f8e99091a00041fb83a7013204c40be818125de38047288d1b1b0600ec12384331ff218a204cc01305f501f62568e008027004c728402f803a01740b0401382ca00040098d1b005e38040b3921b1ba500be0b291f30026346c0b28001005e01f204ac00100fb495c6e980011c5e06bc66f8f791cee360c1408e950d2e301474b402f82ca004c68d804b000201fa009c06f02ea3a7c12881711ba61c3c07e80dd02ca3a6c03e8e2f012a004c017848d093e3a6438d83a7003a05040288d83036201d621988e0805f00740a24013803a03f403780ad1d321c6c8aa8e2f03463a840e3848d035a07a474b80cb1d36075406e806100de00bc00983a7007607a474b808303aa0374030809907ea02dc3148074816f085c73b83a71d2e190c1e8854d0c0615a204cc6a72042190c8148fff058e10ac6768e94812b01bc17e407d80de077c387405f803a051a017ce93059a142c1ad8083033219848354013a11a0a4a000c001005e3a5c8bb8e010026) (q (ReplayFast.packedGroup 6 0x436784cf01a5016e0068d8301ca00841a7801b1d3a3a6c2288067010e016c71781e700be11847518053059216e4094405f81120394037801b1d3a0eac2288067010e004c000851701a2138416090ad0c9219dc4fb8c110d5e191420983f501da11b40e681291d29016e00086cf02fe012c0c680710096374c70080f300de006c74e845100ce10ac02d805f006a2ad474b820317fe4a44749405fa4d61a9c7e4827a80b7063402581c4806b006c74e8067010e3a8c0e681d91d29008600d8e9d1d3611441d58e9900b6008435d8629006a0fd4033808700264884072924f1a360d442b082c10b3a31c4751405b9d32006c74e8e9b08a2012c6e980130a420394216807d08e2346c35d86bf0c6a19146298d831ac23de40d6817f25ea380201ac01b1d3a3a6c22886a720421af4010852101ca10b4238402180363a7460882710c39006e00d80351b050036025800d1ba5006e74d8e5100b610ac0258dd300423a64009801b1c5e020c07a81cf035e0254058805f014e023c00082c101a207b474b82cd058e3a541568209052502c6025801b038902561fb844b074e019c07280450cb640a47dd864b0d3a408408d83cf0206230200dc05f00b610e400d8c95192e1804295879c80bf016c0108e9907ee112c72880e50856012c6e980131d4202540ea8525040211c40d7805f1c5e035c68d40a780b63944072804b1ba6004c22e841b1d4202540ea8525040206b40d78e2f096641b4700405b9ca2008474c801301ca016c223845d08be3a6c75080951d460fdc0ea8525040206b46108d1b1846017c2cd867e80b73a6c053804b0162346c610805b038902c60108e99014e140c728804b1ba6102c00992210c4e024c05885210f3a38bc07a81cf035e3c440cb40b18026008474c92210c5a19142258067014e3944072808f0096374c000809901a20b0405892bf1c5d02c604181cf035e0572053ce5101ca004c0008ea103aa149404a8201035a48d204ace9b0026008474c86692086488468d8ea11ca2024602580d7016e12cc04a8e0080c710ac675405385023a52010c04b1ba6014c0108d8280a7000421b8e1b00aa029c1d983e51f7a152c246804b1ba6014c68d8037035a3a6c14d808f00260ffc07080730c523e7c310811d01e2002c11e82331ced014e02a8001086e006c1d986cf07ca133c26880aa8037042c00d80351b06014c051804b1ba63a7c21b8e99091e100c25380631c5e23740258dd3035e3942029c04b006a360c00d8437094e3a640008dd300c638bc07a842b00a602940d680131d3e24fc328865324663a6a029c04b1ba63a7c24780450806004c02480531a3639dc91086290c863e7c1e9811f045a254a00dc04b1ba6024474c845d00c638bc01a8d831d3e02c400d80490842346c270840723fe3942058c0911d3200d46c18001014e06b4728804b1ba63a7c0318e2f01ea073c0b9409180c600d46c1804b000201c60e28c2c80c700d46c181011d42394427a845d1ede3a6474f806308563cb4201804b1ba6123c02283a5079a3a6c35086bd07c1018e0808ea100b713d48a240358096374c010ce51001b06d40318e95006a346c006802100b6004c2ae869f0ce60a6c14f834480c709f4010403584fe00860108e770096374c01a80f51c5e022c0798e01001a036c01e801300020a043678e9502fe0a8c07c8e9f1ca218ec2938bdf25a61a4c05881d51d2e0bdc7508be9027500860108d1b00261eca010c0fb1a36012c6e9803501e6380407a8e2f03c6003406d803d0122004c0008aed004201c43148635198a3a7434f845d1d4203bc7284035801a012c6e9803d002600d474f836100c6346c0a39261085618a47cf811d091a0f8c2bc818b10a9018e00680351d3e04b40258dd3007a004c74d8063085605b408e864b012603dc1d9804b1ba6043407e416d80c610ac006804f025a0ecc7f440639d36112c01a8e9f06c2036c0258dd3007a004c04b86370c7a193c32a8063023904b601a8e9f01b6012c6e9803d00263a7421780970c6e193c08e8361025904ee2dc8ea2825b012c6e9803d1d3e3a7421780db012e18f432a844900c712fc238403581b6012c6e9803d0026018c68d80351d3a1b24662403580c6346c25e80db0096374c01e809100263a6c34f824d0c4e18a40498f9f023a39440258dd3001a0efc07780351d4214843ce847d243e38ba031c4bd001a0efc06d804b1ba6004c000804f0d9e39440bf8e011d36112c0968e9d0766018c0e8803d04ae416c2158fe880c7023c06d85210a4a3a8422e879d1c5e018c09ac469056d018e031804b1ba600f40098001012e1a540ca82c126a23a5a096c42f0dc612c4248400d9d32003403ac3f71d35003674c8a6d0c6e193c0098bf31a36012c6e9803d001a3a7c03a811b1d3629b431b86a1204218cc219808100ce0e9c46083cf0c2a040e1158c8a80eb012c6e980f301ea0d1a006ca6d0c6e193c06d848f127e003403a40fda4e238bc270921f1ca103ee68d8e770026465c74a40ef8096374c0da8525006903b600982dd05d23a5474b80eb81c631f206bc4b3016e47cc70040d58096374c009800125a60e3c1978d83040e0a6c96483090cc9034e1408e9501ce000413f804f00fe3a6c2258521016e3a8406980c901aa15842ba83e307d210ac1d284711e4e0fd206ac52115fa) (ReplayFast.packedGroup 6 0x15dc07ed04f01fa43fc09985090c0a277c2cc8a57026e2bec2a8888c81fb43fc3df85090c0a277c0c280fb826e010a07cc0f90aee148405540f988de43fc58540f7803a272a07acbbf17790096015802526ae0a2a078c8330aee20bc41880f121fe0232079c5ef0af200242fd85f681e303cc078882c81e703cc00e805501b620cc07a822d0c56155408783bf078e20ac26684a681eb20cc075883081e7036c414846b106103c62bc883281df165c10a40ed803a0022075c0eb0b2203b407782bf18f103be2bb80db01de0e0a076c0eb25e6036c2bb80ed01df1b6c8c2882f10d20c347be81890fc103b640880db1d9e40dc81c881f0f7e0292075c0db0ff615dc8c287f881c315e405340dd8722402c176822924820ae206dc85110aa036c307922904c9036e41a82650b32181c1b78826814b0dc486a839305e6029206bc5f903b90356221913681a7110c11d404d809a05ba064cded123502de08b90ce807300e48018234815316648668b2e814f029c55f806b137229dc1868329014e2afc03589b90152287c59b80b7162a1e1408b884d2446010c59340b7966e02dc2fc80a9143e029c55f806b0f0e15442e681d6816f02a450f80a7157e2c8405b85150b9a2cda05bcb370152287c0538abf00d61e1c2a885cd164e141c058ccd7001102a605880a90a062cdc0538abf00d626e41858509164e32247a8884c816302a40538abf06ce14246a18b268153326453b40a7803a26e453b830d0e2647ec18a910d11c5029618580231fc21aa419f845b03aa1e5a04ac9e30af226dc04a89dd13b646144f0409998de003204ac57713c5024e57a800c811b2a9c2bc8aa70aee0232048c4bd15e9023654f8a75154a4614550407d9efe003203ac36f160901ce97184cf029101c63fe8927022e25c2031c7d711510186205858480bf3e1c48040559006203402a846f100d0156407805f099a01544048577101601842e992f909410186407805f099a18342bb8ca10ffe202c4068f4f187e200202ac05f101e0154406405f901e200c02f880918de201202fc5731006202c1f7880d0b36016e2d68ee880ab183426680550ae6202a02ac52d1fe9014e12a83ef1161014600e89c08097250c1b7894e8093166416c404586aa0672021c50908f612fc8538f630c0a18240e980e5089e0b547f684b6807f0454089899480773de410840358bce092a018c3671a85008602880ff0382050200dd22b1a5d00365c0800d00362b42006c38d004200345bd40218aee2e0200dcb7f0c1e490c16740138a7e168c917400d96fe2b448d48a8880170c9c28f40019ca2004c000800b03aa003407285251b0600ec74c801b085630b40d682010cd23a6c0108124803700d4005801b1d3a00fc45b8e9b00621a7a01fc03f1c02010c010c00d1b063a6c022869f07fa00847bc4045a08603940258dd3002600c48ec8d1a808700346c1803b1d320154044800b0a4a03940ea850300363a740258dd30026000433486bd0402081c79481ad035e0bbc0528e2f1d2a0ab4159810520da0f6411384f8807f00fc005403b801a360c005852500363a7422981d5002610b403e8d1b00ea0efc07284710d7e191410081ad1ac100c6048800a804305fc74f400b80363a7400584511d35002e010836900163a8c0188e9703a6008474f8ea100363a74043804b1ba6000401d8d1b006e037495b80430c5a0b34322808d0a4e026201dc0311d2e00ec01a8045058e014a022cea100163a8c23080311d2e074c00d8e9d010e012c6e9800121061a4c0068d830112012402281ad035e0294717829b03ce034416e82df1d2901160e9801b1d3a021c32d8665002603ac029404380c2010a005c00b001a360a005c02106d2002a021cfd9256d002e0058e9900623a5c16a80211d3e3a6c03381d300363a740438013000203942938dc713ee19540d681751859002e005803580ce3a6a005c0211d3e002c1fc8e9a8017006c74e808700423a7c0188e9703a60b5401a8d1b001600ee07180528017006c74e808703a60b5401a8d1b0752012c6e9848f008a004c81490ad08aa193c3508fef0cca0f3421584311b0601246109205035a0a6c075893f1d2a002c675828d1d2500d6030840701ba3f6401d403180423a7c750801b1d3a012c6e980130002003407285271b0602245f48ea30062346c01b807d08124adc9538e990c4e18c42dc80550d06195474a8175015233ac097829b1d2639dc107828c80630a04010800d1b063a841b4800101122fa4064402180363a7474d806708a2008434f83f7069e3a64140827f1d2a39dc30480e500363a7404380d508de19ec81f868a8043004c0258dd31d4200d468d803701ba01cc31886550c4e024c7ef90430042006c74e8e9b08a2019c043800d1b0601540188e0101e607440aa865b0086079c0f68e2f1d2e0ddc1ab40319d4200840068d8300aa022474d801b1d3a0eac009804b1ba600d468d803701ba01cc31386310caa410c03384bd010e325464b81eb0086073c08381d31c5e3a5c0828ca306921b0c018820b09021852021c08900363a7422883ab1f7e0fd403380870002196c160813101a23a542308ea300861674749806308e500d60108e9b0096374c000806f069e00346c1805f00b606b40d78c2d1c5e10ac0f3801b1d3a145428e84e108c21de401a84e880bf))))) (q (q (q (ReplayFast.packedGroup 6 0x33c3b985890eed033e09d80bb02ba164430d80cf0e3a1bf40dd87ac819f494c05dc0bb0f8e04c405dc12f019e051c06b80bb0106021c0408d991c8207047af816c828f035c2f780bb028e021c042815706ce3abc10e8e5f069a0e3c11191231d89055e04180871c82021c042815721123aba0abc0871da1035e05d8147010e0204042838301ae055c384873906e23ae46d2876105e23b3416b879082af061c06bc08302ad02ee04180d70176055e3a490630e7902ee05d850301ae061c7f0873881af02ec2818147003a05b40ab80d682db1d243ca872482af051c0ab821d01761e7404181870ec20bc41c88367055638e4111912282af02ec3ce817282a3140c8e240bb8316021405d8eb281af1c2c8e28708817705b40a385e501020a1c10e821321120a5406b80cb034213dc67985ef0bda058c3df80bb02de05d43018d850aca368a05dc147052a0a5c11280bb23e2021c04282b103824b240ab855f02a230cc0ce416d828e05b4109814702da08740418297044a42843df818b1c9a38c42b28e48831714240c5416d8106021471b81970bca00742c5816c832f062c29185f51c6905ce04280831c6505b61f58600828f051c0b9819702da02040438d6b1f1635746d984b31b59065e0b6814702e6065c042808123ae3e2c6aa8d8f0966362a0cbc14720ea065c62680d702da05cc04180811ad9065e0a3906e82eb36c42598d5e82db14540a3c01d02da05cc2c88175033e0aec043808104be06740a38da5033236d20a3c16d033a051c0b981750f3a065a0cec083010a1d741b289bc832f097c2c8813f02ea067c15d8087010202140cb8dab0b3230cc3db419784be02040cb85990a1236e20bac083010202146b58d632472031c6b78d670c0605d40ccc599032f065c3bb41758eba47143b9416d832a05b40ba419786de1d820cac083010a1d241b2801d0e49062e3b78175810602140ba4173810e02140b980a302d9061e041808506c505d61b1808c82e71eb42c487ae82db05b4041808508da1ddc1b1876082db021c042872a828f051c04640cf82da033c0a6416f9b0e36e42b28dae81af41bc8458384819f021c04080850bf2162c0678c0901ae304a067c58b1f5617e4051816f23ce0a6403b80cf082d05be2c58f85010e021461c8cb121b6452c65a416d8c1a021c042814d0b160a1c658914b0a65053600e814c82af47c414b83190665054604080850e321dc415387b6828315e43db412f825e050408084d3099a01ac0a8803b010e02140a685f90b16109427380d7a116035a0a8c12f028201ac0a8815d02ae1ca463c4157820201ac269861102ad05763da858a82af17941f58c6b1efe30c436f4151825e050408084d3099a01ac04180810e5a1b740de86f8829b0fac30d4115822a01520a0c14d0f76179c0a0812f0106021c11c87a908fe13ba0a6cc370f8d04be0a6812f003a13b439787950ea10536097879f08fe020c04384ee825f04bc09d41478f2a02520a0c01d07d504ee3e381318e3a1f32097c01d07d617e463c4015802a22e207dc0fb0129017e02f8878809b01340c9412d9ef20de403f41299d863b3c1c78e5c824b22d4194411f8c8e249a08ec9bb1efe2c5a083d00b01e100fe40b803f1176045c4534101823a0402081c16502a60492080c01d023e041c08181011eb2266c02a815304ca04961f784c91c3e0d546f2411f803a041c2bc89e7137a040c132879b0dca02547ab89cc820f041c08e81030af246745dc86e5179d041e08e81011eb2041c082862b1269047608e81030b361cea08ec1030b363e74307839c804b009492f410d8e8e181a083c1011f1d040e2bc860f02a20404081919d020e043408e811f131214243a18c34823f183c0a88103233a041c7ac8101021a04742378f8f144104765da897d165230d41b39095173231bc3e0800c821b04343158bb4821b18ac08d4107820a0efc8ce810302a215e4083810d02372f2c284911d1791043637a8763130d041e5da86f512f904163078c868207467400e860f0f320252080c60f0bee17540878331020e054408089bb020e183c2fb85d5021e0cc40a881050202272c260857915ea2792080c1010205042e2628eee82070414083810302a24674085887d13be20ba085c117001a277c54641078c1e041c08785f70ba64674251800d21fe1b945c84107a33a041c08581170202123406d8579110209bc2bf410b8206183c2fb85d5021e0cc47ac8095097e1424085805502a64d0c777410b8a1212fc23d8103021e12dc0a681870c120cf413c8e9e820f183c2fb85d5021e0cc408390ff0129041e08b81010af2036c63790ff10f5040e08381051eb246740818a3721fe0032081d19d0202040c7ac811704c6206a083c105020605447ac8a35022e040440f41058c1e17dc2e9810f0945040e30785f7021e174c2518f590c1e17dc2ea810f066226547ac860f0bee1754198899318de15e44cc41018c1e3d64913928f20a903f600e89f481f70c5404640f9822e170200bc46d222203f407c80170f4a277c3d180fb16e903f600b91110f4a2ec207cd111002e03f42f6850901f21b5426387a510e903e682787a515c5005e07e80f9035a1424290929b1c4a182430289df06ce166409b81010aee031452e8541002e055a080c1370a1218142cc89df02021f1c0218b928203) (ReplayFast.packedGroup 6 0x12f42669223007215e40d885770b5a00740a28179184a378402e8ba302424c1c37d41b1803a01544398863260e1f720bcc113022e23ba070c1791b6e03820bcc901153a2e7c00b8bb281c32ecc4bc801d13b203845d38bb10aea04cc8958a9c81c308b48058a9c80bf007407089d91486017c5d390f301c205e45d885991b6e4b520d1c01d13b245844bc405f81c200744ec8a430616017c01c80e103462d5400e89d9120206c45cf912d16f2046409141b188de05e20d1c179031f11ac01c417981c22eca0bad2111539038608080e109a6133409b817511de28c47cb886282eb038423d8101097a134c26681371efe41043ee4137803a22b402a80e79f72271a070c039003a03840a680e7138e31bc2bc89d281cf0384073813702da040425e8579264e23ea0b6c14d16e215cc5bb90ff16e504de07380e1029a00e4048846f16ed024601c80910201039e070814d003a025447c8a3b208e0032070c5150c1e0074070850901ce265c0b6805481cf038428485150c1e039c09b8113117a05b60a988c71c2504de01c846f10ed039e0738f8f1031039e09b8f8f1179038600e809511f228ec7cb887081b700e406d8cb901ce03842f385e50af609e413f85610002320c66682c504b6083422583fd181a05b46698f7902fe31b40e88c3c82df100c01c414f87fa00e2070c0e117dd04768c48b92821b0fec01c40db81c2036a077c4050071038666680dd87fe00e206dc28117dd029e55c8599156d01462d1805080db2f242cc8bca80a3166c5e74039803a029c02880390202134c06d84cd00da15dc08e4039836201b456080ef00da00e453c836f01c203744ad40e180a203847c080ef80da06c44dd40a9803a0172053c2650362029c7e890cc814f01b40d88b2880db01b4053856100a24bcc59d8f9c814f15841328b3b014e0a147e380a8814f01b42b08b3b04ca00e40288579014e322c85c85ba81532b0c8d48a7a80db0434053814f0e1a03bc054815b04ca01b42cd85bb207227c417981a306ea3e540b7415b8a72170c1a084af1fc1053e053910301df02a400e891d02860992054c0510152183c9218264816f166c303860503c2056c2dd82d1031d02a64a2810d014e0074992406d8a72166c2b384571fe900e603682650b1e00e400e89bd0b3216444d992e5014d01b60548039003a26a44cf891d06de331c1324039836e00e4054806d04ca00e405b80510aee256c8d48938816f441c116900b0b3229ea036d161128900e62c88265007201b4586846d165501b601c82650b2201b48888b0880db09942cc92e4807302dc0dd803900a215dc36d8b391f4a2c6201cc05104ca16640dd80b72446036c2f783370b22152c05485ff0aee17dc36d85ad097a0f8c77090ab00da0f2c1e084850ef6322c077822b03f60fcc4f885bb0c0e46a40a78175007205e20ddc05104ca16440548abb0aee2c2c8d48a70816f09942c880a9016e28645869141157502de0288265037606f425e84cd09a6036c0548051016e45040cf806d1e8106f60dd853b00a2153c0de83bf0e6106f6132853b0152153c03683c9234502de05b8a1a837709940548a2301022b0a0dbc10d014d06c62bb8050821b15e402840a980a209942bb8fd10bfe0432028c0a900a1020661f8080815306c447480a914fe093c24941b194fe02a43898ac681532d0413280a900d6270453f8611168206bc643895e835f0c340188cf4835708b474141279b12049c6bf8d90834b00141d1416b9a8a38840b58e72830f142482b402380463f8422d837106160e441c986a9067e038c0ea818683432b6c0cfc19f0aee2b520cfcadb033e068455e41a38b3614e464582350ad106868c28ad8833f15e4569412196ea16645bb4035824200d2026c5db009a3212052c46f0019020604080a480870204021419d810208fa0ccc08113ed065e04090de829f02040a741958102435a0c7c081247d062e0408fa2830f02043cb4175810206aa0b9c081205105be040908280230204008416d81020ec20aec08107e1055e73f8183018902f605e8f71093905362688100828f43dc4ea41418af221ca09dc4cb15e904c62668100825f15dc4ea41279b124b441508e7c81ff0c5455c40d79236166448c40c5818a02148668882810b0214430889708d6036a042c0d7010a211400e8055024e473c3fe80ff024a222a07fc085108a035c30885e706ba163463585d710f231542af886f077e03fc23e41279066049c00e831500a9049e3f380d7010a2114308801d00aa043c45a8127111603c47c087fd0b22172c874908f25d621e4096818e824b3e0407840ff897a467206bc229003a041c02a40cfa256021a05dc30d024902160428832810f15d40994085803a015404287130fcd02161b7801d09260152041c43b038e072c07f80ac810304bc0ca8087010a020400e87048103021404380bb010206ec38b4081810a021c39080850176021c041808101ae1b4c0f980ce81af0214043813b24461c1c2bb8c3f0f7d033e08981b6810b033c09d8081010a316c1548140819f007462d8734817704bc05d86f3010e1bb462d8700810f04ec05d815d019e035c04381310e3a05343d6413188da06ec37b408781ae1f14098813b028e02ec0ae8087010a30cc7fe87b6828f18343d741318176234206bc12f0329033e0978087010a)) (q (ReplayFast.packedGroup 6 0x1c4c4f44005803e2ab40028af906de1824287850d000a2be41b78521003a27a40d687b907260e4430380e3059206640b2905f0a06468400e818d197a455a00fc00515f22eec8289070800b007409a813b003e2f4404f8aad13d20c345dd898519ea0d9c1cd800523f21424759413b871a04b209ac135024304845dd409f955a17e43de809f14aa27a418689851f6a2f4209bc1db0e8104d65e88bd319ca4d02096caf91b6e04b2097c5db19e232a2096caf9003a26144f48bd1035e2ab2090cbd322222f4204dcedf1db6139471e40799ef201e404d844481d71fdc07587fa81b7036c9b4410b81b64ce2082c0db204503b606d832081c3036c78d40b781b62f72052c0db235d027606d8518810b036c10f405d81b61802026c0db21b2086a022c0db01061462009c0850af2004c0268ae50026013456f8085006215dc5704031a30a00e2009c031002600e4022846b1739011609a8013802600c6042803111b1004e009808500ba00c402285790c1e01ac08084d707460a048cc809901b60164147832081331c9c01c40458be60402009c08500ba459c30780990af215dc7b580b723aa02940228a9b175e2eac0098976808b16b40358031013a01147fa8a3f12ea2ea454b830b1f69011602e8031010a459c0228b9b25ba165c6458e15045a04da05bc05d0bb2312428a85ad00fe158c118857c814b02945cb409d806202744cb40a580622a544ef8a3c813300c45158a8313be2d42018c085003a15dc2bc80311742275454b8099028e402a04cc0a5020a0212018c085014a15e4307801d00622e944eb8c87220625da018c0a5010a15e400e803900ba0fbc87f80310b9a459c3d08ccf001100c6052803921fe166c05b90390062026205bc085014a15e45cb8f9d1a8502960428039009a038457080a5033e15e43c58ade814b01340428ae501c22b8436d90ff15b9013600e804d010a04bc02689d7207201341b789a0813b24844de8fb7134101f62cc89bc809b01340118120809b0214026807d244602740908039010a2e7428a8b23098a3bbc268813b16ed0276026807d024202dc04e82f1010a488c01c80a501da3d0c8c0808481db01741df83c5078e2d143d58968814b1d641e380a4816f0214911805d09a243e428a83bf0aee00e43ac8b9925ba042a04ec085009a048403e922302ca0e5c1c885bb01ca0dcc1ba86030b36167c0ae8001064e08bc0ca85151d9209d4696407d809a2904042917f00fa43fc51d407d810a32242bb850314823fd451f404d824245840a0804d03fa43940a6404d82a605041c6813d016e054c02e815b1e560504026822900fa03b42fe8193013a04b2026c0850bde054c1c6805d1e5602dc02680ec829b054c191805d1e560214079815302ea05041c6813d947604f40a64175913605020adc15312e6413c49e415382a603844ba897720720dbc49e4153810a15dc0a9812102b600e4042860d19422ebc266879b16ed056e01c80850c1a16b465084cd02b62ea43cd8b7282b7036c01c859b08d6336478d8b530f362d120a9c0db010a18341c681531e3610641c18cc882a700e40a9837102b5054e01c815302b729042358a2a82a705040a6c30b1ea105060428141029a45843f9414d90ea01740a6885910ee04fc0248872829b063c43b4137925e054c3f94121816e017454a810386de124a070c577010902de2bc808481270f1401c4085976602140c78b54810b2ecc02e8085174e04fc04983d70b1a2ec42cc8979153a0a2405b85750b5a3e741658cb6816f00e406d8599016e14649048ae681272ec42cc805d010a2e9c09f8979012614dc9178a9c81272a740428ba70b1a157c1148092816f11bc5cf408580ba02140d14093803a402c4ec408580922ec202fc3c30071017602f805d1202024c3898a9c80bf0174042805f244602dc5208577147e46a44fe40b780be0214049830b016e23fc7be8b771f1e043c97d85d3243102de02e808101270074042805f13b2488c049405d80ba00744d5808500be2b9c26980b6810b038402f80850282038443b801d00ba038402a88390206020440c410381c2017c04286db01c2218c3ee801d00aa42cc073c3c70071038601c80e101ce05d400e80e113b1039e48080e181ce0384264857711fa0fbc77240e180be039c0708577232a044c2bc81031f2e28fc8c28a40820728f40818ba0816f15dc02e8ae10eda017c306857919422b9456f8a0f217a02da07dc381037d039e02f80e7099a03ec0f988ef0af231bc47d40fb80ba15e42bb8ae515be461457040e781c2017c266817902ca00740a28dca81c3007402f88ad01c2133407340e181c2465402f40e1803a024e4cb805d1356275c2bb8c3f13a9008e0ad802280bf017c0498a9b00ba2b9498088fe812705b402fc01d012a01740468add0e2623e202ec0e1003a0174090805f029a00e408084bd012604dc2a580fa826f017402f8093026e2a6c18a811911fd024e02e805f029a00e408084bd012604dc0b688f920ee02320b6c46f007104de0a6816d0019024e237809281f723fc5bb93071749017e02f8039026e01742bc81b10a2a06ec07d86fb030e06da07dc01d022611bc07d41bb8a2a1e9c59181b799ae03b20d8c87710e203c400b87dc826f017400e8121915a268404a801713ad0176080805f099a488c09b805f0202) (ReplayFast.packedGroup 6 0xc34194810f022600aa030c03903d1012e005801d035e26c2005c01100fa002a021c0930329009e1df8194801702ac01385750086021c00e8301006a0014005822906760a141cd915f06ce29940534043800a047c00e91610345009e7d380870266009c29f80110a16140c03081dc804f3e9c30240198022034c2bd401781963d6a008c011003a005c4e780270346005e00c8043002e023403c8c8d1521010e0088071002e007c548402780e2007a00bc30d002e0ca400c801100e2242a00bc019064602ec0b280190086009c00b88f68033009c00880191b6e012c00c8189003200446db80aa8033004400c8611026e005200cc08700da009c00c80cf023d01b6013804b82da023200cc06d000a0044191802700961d0417680190b75012e002822d128625c40258980818b46348054027972a2ae40138bc7003a27d4025cf990085009e00e80111572009c4fa4011809600445ca80fd2076007a036c3270009011e0df8140802301b4008801d00961fa400f4011809601b4008801d03b5004604380750b320464195860706de0dcc3b28f7d2166044418781b30b7e011c2c283a90c3e004433086891956310c0cd860481470bcc0fb839680eb021c12288cc80db2a4400e81a1009623dc38989ce809700740368075009627140818a8680eb012c567806d831e01d2025c01d00da012c0c480348097021c03680750096028c062853b02f1031603680750b3248ba051c087225604ca025c04b008901b600e807500da250c053910714dd01b603a813f000a01b4099859b191608a439d8a4c80db269c036879318b101b605189a700da08a48a180c718b2043c62790c280eb03f45828b95157201d40cc8b6d1f320c54062810902ad066655c830d03120d7c8058e7b132101b650b8199092601b20ccc06d157229bc0408a0880db01b400e899c8087277c021414d829a02320abcb951bd2017c7a0414d83f2233204dc09b01de07c20a3c1f101ba3b9c71f84e51dc504be08e8dd8823f26440b68980821b076c4d84085810a0a0a084c071160a043c0e2818d157201d44ff8a5f200e1e344fa40c99f02001204ecab9019201d490990950279022648d8b050e262ae203ecf57002901e64668119152101b600e89b0808b0534303402f803a00d200ac0152449009e0388314802b48c4936801d007600540ef803b0602011403883150aea00143158942802b005430885c700760c04038801d00f1006603e814d045a07ea00acd43002a3cac649828f015100563088d4305fe0c14180801d007603140138fb103520054036802f050200645588157224605340a390fd075e281a00ac08b01121c0c00a8a02804f01142f88269060200ec00e86110aea009c17385330152175c08440278e0600540134079833e06641944045808a00ec03c8fa7013a0a042ac81059a5e3b840868ee8813b336404e407999224892022c03b0af500a60148478807715e4098801d00f236dc01d87411a86064c08280450b25047667d810d1bb501e6098801d00e2051403c8dd90072376a03cc131003a051403883e31bb6037467d82810d9e44fc03c407180e2047c308811d0aee099c00e839f066a3e7208ec11f0e82350c1b3811d0c0d01c63088533021e07140c681e7025e01c46a1412f8c2206946db8f2b0e820b9c22e80a90b9e069c6f98ff7025d077e0ef89f480e3043c30881a5038a193404e81fd018a47bc6db81cb00e2481480e811f09b501c6087809d03fa18440d280c5003a36dc08f8071035200140cf822d022e402c54841fd8c22069400e8db703963dac0228f791c3602620fdc087029a0a94053411f8c2214cc0878f57026207ec00e8503023e4b7c06281df0226035c30241df831e271208fc10f026207ec0fe8f570c2214d40ff84a5077e007462b81df000a1bd4643811e83ff160c24d853d09e210fc99d88ec83fb3d5c08781311ef2055c7bc8193011202a493141fb8262072c7ab8f79038a47cc0ab41eb8b322db20f4c0870ec600120f1c13d0945078628481cd20b9077e01a819f80fa067a0eec13d0259076e01a892713ea01f4883403987ee00e20ecc4650071075e2048038839f0fbc01c41cd898a00e20dfc4cb007106f62708384802713f400941bb8a02004a0dbc41b002506c6244801281d317e400940bd81d202f2014c54b005100d64fa803900fa00d400280871f26102c2358763138a0efc148403580fa068c01a89b10c0e06be1b789a6834702540b689f4833f474404381a3010e47442ba819e834701f47e381328057484c0624019805600640af8156833f457c0024199861a0c2c50441958ec6021a0c3d2cf0741054e0c48a6e810f00744de808702a62462043c08716061c4c55b41798aea00120a9c08716062adc1b7815282eb45840024087810e36dc4494087803a26f44c78087000a08b481a408797b605d41b39039010d05d66a1889282b7132401c415389262ada0a3ca5d0b32297a08ec01d00fa0c040a68147000a08b408e8cdb007105364c88599131d051e2ba8fa682832bd401c407d80fa27d2036cd470b650146028806c827b120c009413b9e8223d209acc61002504b627c8012824732f40094045820200e42fe813104ce011401d8726824317ec643409f81b6496a002c121025a0014009838d0dd1007e0918038800b2ab4002890f003a))) (q (q (ReplayFast.packedGroup 6 0x272a017c081034100ae0028013034200ac911802f10da4c24547402f80260014015801d244605142bb8579034200bc00f89c90062272a017c867006221a2015c013034200340fc802f0019007e08981f31b95004e00f803b0056039c03480130092012c824890c8057007c0b680050056183c643801900d6012201dc0050c1e321c0158019009200ec034806b971a25bc0259103170d01a60b6801e8077007c0028049020212f481780050056004c08084bd02da04ea00fc03b0056003400f807100260124015838d001a04644694035897a050200ac0e70eb1004e002860f07460a040028579002600ac1f180988027001400a80050c1e06941cf806903ca071c01a80050c1e03a402e8439002500d600281010c1e0e7c03490c5030207940e381a500d610dc285803480d70014080860f073e01a4862818103ca06940a34069800a183c26f80050c1e06941cf83a305b601a414a84c30bde171c13e82770502481c0c98c7900d601b40de81c7087610e404d406d818606dc09681b1270d01ae002860f074609dc13e85c7073e0b6c617808b048101a6002860f02420382030c1cf1fb90126024801d00760254025816d13cd00ee01d8004802b00ac00a81008077099c01d4049800a0074024805504ce02540b68005003a00ac04889cc809b12f47a04049800a00ac0808165002b005426b404599f603746ed402b800a183c64380050056040403584d1008a012402680790ff6249408988a2809b001408084d10ff60014015806b026224d44bf892502ee228a024c005008a15dc0268579000a04042688131009205b43fa4049800a0124015806b026201844bd8923126205dc44f4061877e05b43ac897c809b00140228577005604042688131071a01e4026806d0226234c87f88a0809b1fe487f87f4808b00142bb8049077e00ac080806b09a204c425e804d0af201e4030807300aa03c47c0804480c301d4034806100a901e600281010092127c2688c251bb602a406e812b19f501d648688b31f02232a039c0050af201cc080406d800a01ac098806c809b00142bc8005009a01ac2bb802b026201d403b8079116627b40fa81cf1cb901e603c8a5302ee243203cd0bd0c56044c4614077812a292c85e8bb880eb0014080804d00e701ac0248577093e00ac098838d00e605b4469407380da044c6ed862b02da1b82036c16d012901a60899101012901360028049009a0f6c08084d100d601542bb83bf00c20014080813109a201241df806b00aa0f6c37a8045808a21ea030c6f511110136002810109a204c417d404b8af20012024c00502720262015c0050c1e04042688f6b00563de4378828100fe486c0c391db1965010e77080391dd100ae0158098806b00d46a080391a8900d607780dd1e1500ae002810109a2183c0158c791ed61b3c0c9402b800a15dc08085f30bfa127c7c4849b00d613443078f6b01521b3c01a80430055011687f88848087072c041933e806b001408084d10bfa127c7c480a90ab217cc24d806b0c1e013412190e9021500ae002860f010a0b92013cf730131008652789e51796020457940198aee0012008d25d000b0074002400b839e142c0b54005803200d400580050a9600440438021085604fc06a8089021e166419581b3062a16ec1078a6f119a31dc1c780fa8043002c015804b000a0dbc1c54019803a002c00c8021159e2c144a7800500220f6c4d88027027a04d41928087021e35942cc91130655008604380190016253c5828011136244747ea850302464dc453740198042012c0ef8019200e00440c681510245008600c80e9000a00441ed813d18ae49ec2008043099e1d5c29580210245010e005861280330064285910f010e138c0f54019800a15d400880050266073c06984bd0969001600e80050032077a002c043008a0064024800512ce42645b64005800a063c0624049803200144a18a8701261bd2021c019006a010c024804b950e063c55c4049806a040c0224043808a01b40228019000a1c4c021404580160064015cacf031e2c1200cc045009200ac00c836f11990066015804900320dbc0f0808c80570064015850b00c2002c5788c0280930114015801900ee0e4c8a8814c805f0734853402b802204f400c8005010e1d8c1df8135094213740c08098803300bc0158018805f00bc024402b808a01cc013d115010d00660248011003a00d400c8045000a04f40ee808708163e4c053802b01ad006628187430022012c002801d003204f401384a08033011403b806d008a01240028503006a01cc03b804b00d2164419380a30452076489a8075050a0af419d80a105da006203bc00b11b61e94537401980160e4450b91c92186006203ac049008a001401a806100ea11fc25a8f5302b6008c3048373097501d600588db20f229ba039c00b0022027408780fe8097012c02480110a5643a2034c01100d2416400e807280970114008806101d201dc03a8cdd00d24164025832300e501de005822103da300203ac07708ba4792024c01d001604340ba89270016253c02288a50e26250a022c045009200740cf4049805e011603c804900ea0dbc064804480f301244a180751572029c8834049831201240024075801629bc00280751f02253a03ac00b02a5010e0218a8680932ae4024808680db01d448d402b8022) (ReplayFast.packedGroup 6 0xac138800f01d2005c22e80251a4e0264694807500960f8c21587790d6a02cc7f9863d000605f467d8d1118a6017467b40038096003419b816519fe18fc684800700e60f8c215801d1a22060c07281d100b205240aa81ad0382000c04b8cf6804b00ac0508007001205fc012800c802f00340f791fd002e059406892d902b2079c1a58279001a0cdc6978d111a4633fc684844f01ca0b54206402b8b5a00aa016c0c7119100ae015827f005609cc13e8d21001a00041628d2f1a5a116c19b8d1101c6075400d815c8057003419b802b0502345c6968d2f04ee116c0008065041a0b4c12c904b1a220754072817280570034003800902ca0cdc0088d2f1d963bcc744817f030238546f082530cb23e5411a802a804f00347c6834a804b09e41a5401180960042009c00d066e382c6ec8d95184e396a008c009000e01cc0288067008e0612005c00d066e38546f08e65184e367a004c00709ae0044005854b001a00740098009004a022c047812b028d00462ec8193017a1bc2005c04b00161b9c43d8509001a007400980b080170044006801d0026009400591290011002e05a80bf0182030c09587cf0015009600384d7001a0074074812301160022009c00d003a09c48fe80e90011004608d8bb4801b001c016804b00320274039801d001a00f4009400d801a012c003802d00e6006401280990516058c06680cb1f824ac42da80c9004e000404e909f1fc61494008402780320034003802d00e60094025803502c6032c013826c806b012c003802d00e600941458098805b00340af802d02c203348a692631946009495d814703750096006800702fe4962006c04b006e003400c8007097a00e401a8025028200ec61f8bb8806b00e400384bd0a12018401a90c9149d00e600384bd007205b40a08088807300d4043400d807200dc048800d0a1205b47f08a368073006401b800700e600e4020888f02da21f2020c0430082432461f88808087208440f90ff1035010603c808521fe020a01fce0d0082397201cc019000e01cc01f8f7904f20a0413f8001264200e402a80630086395c72d8d751c9e1b3c17585b71cc9018e00380731ef2382c6ab8e071bfe1b3c17585b71c29010e225800700e63de40b380631d8236546ec8e8105d649a42db804280c707440038073093e1b3c6ea8dd100c616dc7ba909f032d01560038e0d1db2397424f804182ce376a01cc0650072383472e8d971d863a0c0e8843300820b14151868d03b202ba01fc01d000e01cc73f8957013100f601f80e7007900fe00384bd1e8200f6006816d171900d601a80068077050452240378032001c04e8071003a00ec0348521007a00fc037805500a6349c01b8e5d20220464011406f803a001c038803b258500fe034803b000e01c404e801d00a6383201ec007013a01c400e803b00d200fc029803b000e01c404e85211c1a3de40378ecf1b2e3dd401e80d71cba059c0da81d10fb6017c2824069807e00740038071013a00ec0a28dd71b7a2f546ed8dcb03a201a47bc827f050209e46a58dd11baa000406c88c9041a06746f04069803a001c038809d00760514022403f803a001c04e8071007600fc0a28dbd008a018e7bc8d4b04fe0a0413c8dd11baa27cc000403f807e0dc40548063022a024201dc019000e01a405c807100ee012c00e809d0076025473f8055014a03c407683e9245a483203bc069013101b6003809d1ef200740dc4069800e02747bc8071003a052c003809d265d019e07a859b2639013e5b485a316c900960a08bb4802300340088015010d00461b880151489003e00b8c70800f003c0258019003a00440678007029e075c2938d27050209e4761800100ca01b4094874b1dce07540128bd511923ba2012c5b900ee062a003c01900d2033c072800f00963b94033844b01aa0a04027827f04f23b1c74280070b6e01fc012807b1192064476991b91d62074c7c1407b819a11840b186cd1ddd01a60518068801f003c03d80a382de053c76c407b801e01a676e80391dc9003e00c80d304f20004062807b04fe0a0402580a30bf6033c007814f0b5a001a007c0e500ca02dc04983371d863a0c16282352096003c6cb8fbd1dc611240b981d303aa07447678ee71c1a0d0c138817b00d1031605b801d018a04ac06940db809e3de422040d79db21b3c69340d5829e037469540d381a634ac06e8ee481a7075c0a78d26819f39840a78e5c8193344406e8e5c8043039c02f808c8027004c01040638026018a002c0eb0009031e0098220818b03cc00240bb8db6001205cc01301bd02de8ca8004815b004c2ad40ab80262a12054c0130fad029e009909c814b004c40840a399420012050c0131eb9027626980048137183400240958be60012049c5ef0009024600981a0811b004c566408980262bda043c01315d1021600988428107004c41d4081802626ba03ec013135901e6009883e80eb17d4002407389a20012038c4cd0009008e0d6802280db004c0e68aef15d232b4575406b80a2039c0c2406983c602da02ec43b00b9012606d9152807702b44ab80050be6155c052402f8d4602e490d402b84f20002011c005005615e42bb8023146e28d40188a3280470014015801d0af215dc01d802f170e004c01181a0805f004c002802b003a15dc017803b802606844ca89cd187e)) (q (ReplayFast.packedGroup 5 0x9c30b8127013e0034001804b003202ec009806b00150016007800501ce012c00c85ad00a203bc6974005801a005c007800700060274049851b0096006c00f80050042008c2cd802b004a0a5c08b8eb501e20a24443402b803216b2012c007013a007477089571bc1008e0018007013a003c00c804b002e001401084bd08f6125444240218c5608b408b8106800b001c04e84bd0dd6001200fc01b0032012c00e801f0102269412289bc803f00742cd875900fa48244d1401b8006006400b800f0096007400d89e70eb227b200dc007013a007400d8005022e250200dc007013a03e40928888802f003c00680030096006405d8007013a007400b801b0b22007c01088af0eb222c2010c003001e003400d8007003e02ec025801d013a0514049851b1bb20a2c06d8044803f0074003809d001a02ec0a2804b01ce22bc08e8f79050209fc13c80090001006e00e80070006027400680bb028a003c025801b0052039c02f802111d6007c4e1401b800e000c006804b01760f8c00e809d028a00646ec80531db1005e00780030136012c00c8007097a16b400b80e70036008c66580e12156013c2cd83de8047003405d809b00da0f8c0c980e08037003405d809b19b23b8407083e2802f000c04d800d003216b4007804b0176014466c80e107c63b8402f8b5b039e3ba2007c00d0006012c00c80bb003a003c4e489cd006203da007c00f0006026c00680190176012c2d6818519b203841f18ee1002e2e1c0c78b48802f12140188b0e801f003400180bb01220064003809d001e21a443681430fe1003e00680030176012c00c800f002e25b44b5803112dd005e0018011002e011400681930096006405d8007013a024c00e8048802f000c008801b001a012c00c80bb000e005c13b80ab015a0004011832d014e0d2a011cdd11bc2376c11685651705006e0068007013a024c28d804b003a015c926812e802f0044141821d024d0046003809d1ef20a0413f8279024e0004013802f0011003e00680030176012c00c8007013a004400b8f79050209fc0078311170e06ac4b7400f821e003405d802301220064003809d001e059c00d82f11c0e3b0c8f981c311e5006e087800d0176001c04e801d0fa225b40e181cf23e600fa00bc003001a006405d801712da073c69340178006005c00680bb0122012c00c82f11a4209f413b80ad1a2e006c1168b82802f003400c80bb0622349a008c00d003202ec048804b000e12f40b88169001e0c445c68b8720f612e41c9400f801a02ec048901523be24ea001c0190005002600683371baa352c0198dd08007000c06e801100b5000e003800900e6) (q (ReplayFast.packedGroup 3 0x3402580bb07c6004404c4009800e000c006801901760014025800107c6005c5ad808d16be258c2cd81cf05e2004408280ad1d85001e0038005001e12f402f8498800b003c00680070006012c05d8001003a0274002804d000d001601480e700be4aba000c0190b5a00740038003013a003405d80190096003c0028009028a00040224009915e00544584001803a001c001809d001a02ec0a2801700323de4140827f04f2000400487d1066a09aa002c00d0006012c00c800504f201b4009834b005a002a009c007013a3de401791f30391002e006800301760064003809d009609e413f82811ef2005c049801d0696) (ReplayFast.packedGroup 1 0xd000602ec00c804b001e005c00083e3000a001c00480e71db2002c12489648017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32173 : (runProg 6 (evenMask 217) (s32173,get4 s32173 0) p32173).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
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
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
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
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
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
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h43 h46 h54 h58 h61 h63 h64 h80 h84 h92 h93 h94 h99 h100 h104 h107 h110 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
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
  have u60 := (R (R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s32173 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4786,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z780,(R Z5425 u93 93),Z780,Z780⟩,⟨Z1827,Z6040,Z1827,Z1827⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (R Z7217 u28 28) u92 92),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4886 u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5532 u93 93),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u57 (R u43 Z2099 43) 57),Z6360,(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨Z3506,(R (R Z7523 u28 28) u92 92),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z421 65),(R Z5034 u60 60),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1219 84),(R (R Z5647 u117 117) u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2347,Z6755,Z2347,Z2347⟩,⟨(R Z4111 u120 120),Z7783,(R Z4111 u120 120),(R Z4111 u120 120)⟩⟩,⟨⟨Z587,(R Z5296 u60 60),Z587,Z587⟩,⟨(R Z1600 u93 93),(R Z5772 u60 60),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2735,Z6955,Z2735,Z2735⟩,(R Z4488 u100 100)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4810 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z853 65),(R Z5449 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1919,Z6124,Z1919,Z1919⟩,⟨Z3325,(R Z7275 u99 99),Z3325,Z3325⟩⟩,⟨⟨Z292,Z4932,Z292,Z292⟩,⟨Z1082,(R Z5567 u93 93),Z1082,Z1082⟩,⟨(R Z2183 u110 110),Z6436,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3635,(R (R Z7594 u28 28) u92 92),Z3635,Z3635⟩⟩,⟨⟨Z467,Z5200,Z467,Z467⟩,⟨(R Z1282 u93 93),(R Z5681 u100 100),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2454,(R (R Z6829 u28 28) u92 92),Z2454,Z2454⟩,(R Z4243 u120 120)⟩,⟨⟨Z632,(R Z5332 u93 93),Z632,Z632⟩,⟨(R (R Z1656 u80 80) u94 94),Z5823,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u63 Z2834 63),Z7001,(R u63 Z2834 63),(R u63 Z2834 63)⟩,Z4624⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4834 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z901 84),(R Z5485 u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1974 u104 104) u110 110),Z6200,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z3384,(R (R Z7356 u28 28) u92 92),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z325 71),(R Z4962 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1129,(R Z5593 u100 100),Z1129,Z1129⟩,⟨(R u43 Z2244 43),Z6512,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3694,(R (R Z7689 u28 28) u92 92),Z3694,Z3694⟩⟩,⟨⟨Z487,(R (R Z5232 u93 93) u120 120),Z487,Z487⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z5703 u60 60) u100 100) u117 117),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨(R u121 Z2541 121),Z6860,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4322 u100 100)⟩,⟨⟨Z683,(R (R Z5361 u60 60) u100 100),Z683,Z683⟩,⟨Z1718,(R Z5845 u60 60),Z1718,Z1718⟩,⟨(R u57 Z2947 57),Z7054,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4699 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4857 u60 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z943,(R (R Z5509 u93 93) u100 100),Z943,Z943⟩,⟨(R u71 Z2023 71),Z6284,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3446,(R (R (R Z7449 u28 28) u80 80) u92 92),Z3446,Z3446⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4995 u100 100),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u71 Z1169 71),Z5627,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2295,Z6592,Z2295,Z2295⟩,⟨Z4020,(R (R Z7747 u28 28) u92 92),Z4020,Z4020⟩⟩,⟨⟨(R Z544 u107 107),Z5258,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5741 u60 60),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2613,Z6918,Z2613,Z2613⟩,(R (R Z4411 u93 93) u120 120)⟩,⟨⟨(R u7 Z725 7),(R Z5400 u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1758,Z5964,Z1758,Z1758⟩,⟨(R u121 Z2963 121),(R (R Z7136 u28 28) u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4793,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z784,(R (R Z5429 u60 60) u93 93),Z784,Z784⟩,⟨(R u40 Z1836 40),Z6056,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R (R Z7248 u28 28) u92 92),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4891 u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1032,(R Z5544 u93 93),Z1032,Z1032⟩,⟨(R u121 Z2126 121),(R Z6376 u99 99),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3524,(R (R Z7530 u28 28) u92 92),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z428 65),(R Z5039 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,(R Z5656 u100 100),Z1235,Z1235⟩,⟨(R u63 (R u43 Z2407 43) 63),(R (R Z6769 u28 28) u92 92),(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,⟨(R Z4199 u93 93),(R Z7799 u99 99),(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩,⟨⟨(R (R Z597 u80 80) u92 92),(R Z5304 u120 120),(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨(R Z1604 u127 127),(R Z5777 u60 60),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z6972 u28 28) u92 92),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,(R Z4494 u100 100)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4815 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z864,Z5454,Z864,Z864⟩,⟨(R Z1923 u117 117),(R Z6144 u99 99),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3352,(R (R (R Z7297 u28 28) u80 80) u92 92),Z3352,Z3352⟩⟩,⟨⟨Z296,Z4939,Z296,Z296⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5572 u93 93),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u43 Z2191 43),(R (R Z6456 u28 28) u92 92),(R u43 Z2191 43),(R u43 Z2191 43)⟩,⟨Z3645,Z7639,Z3645,Z3645⟩⟩,⟨⟨Z473,(R Z5208 u93 93),Z473,Z473⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5688 u100 100),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R Z6842 u28 28) u92 92),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,(R Z4267 u100 100)⟩,⟨⟨(R Z650 u93 93),(R Z5340 u100 100),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u1 Z1666 1),(R Z5828 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u63 Z2839 63),Z7006,(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R Z4643 u60 60)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4839 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z905 84),(R Z5490 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z6224,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z3390,(R Z7380 u99 99),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z329 71),(R Z4971 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),Z5598,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u43 Z2251 43),(R (R Z6536 u28 28) u92 92),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3854,(R (R Z7694 u28 28) u92 92),Z3854,Z3854⟩⟩,⟨⟨Z491,Z5239,Z491,Z491⟩,⟨Z1386,Z5711,Z1386,Z1386⟩,⟨(R Z2556 u117 117),Z6887,(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R Z4371 u93 93)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5376,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1729,(R Z5853 u117 117),Z1729,Z1729⟩,⟨(R u121 Z2951 121),(R Z7068 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4716 u60 60) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4863,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z952 84),(R Z5516 u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u40 Z2041 40),(R Z6304 u80 80),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z3471,(R (R Z7454 u80 80) u99 99),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5000 u60 60) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1175 71),Z5632,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6628,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨(R Z4036 u117 117),(R (R (R Z7753 u28 28) u92 92) u99 99),(R Z4036 u117 117),(R Z4036 u117 117)⟩⟩,⟨⟨Z548,Z5269,Z548,Z548⟩,⟨Z1554,(R (R Z5747 u117 117) u120 120),Z1554,Z1554⟩,⟨(R (R (R Z2635 u52 52) u59 59) u179 179),(R Z6925 u99 99),(R (R (R Z2635 u52 52) u59 59) u179 179),(R (R (R Z2635 u52 52) u59 59) u179 179)⟩,(R Z4422 u100 100)⟩,⟨⟨(R u71 Z748 71),(R Z5406 u60 60),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1762 u100 100),Z5980,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7175,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4768⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4799 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),Z5437,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1888,(R Z6076 u99 99),Z1888,Z1888⟩,⟨(R u126 Z3306 126),(R (R Z7253 u28 28) u92 92),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z247,(R Z4896 u60 60),Z247,Z247⟩,⟨Z1049,(R (R Z5549 u60 60) u93 93),Z1049,Z1049⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6404,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3548,Z7538,Z3548,Z3548⟩⟩,⟨⟨Z446,(R Z5047 u117 117),Z446,Z446⟩,⟨(R u57 Z1245 57),(R (R Z5661 u60 60) u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2429,(R (R (R Z6783 u28 28) u80 80) u92 92),Z2429,Z2429⟩,(R Z4208 u100 100)⟩,⟨⟨Z615,(R (R Z5310 u60 60) u120 120),Z615,Z615⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z5783 u117 117) u120 120),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u126 Z2818 126),(R (R Z6982 u28 28) u92 92),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4506 u60 60) u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4823 u93 93) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z885 u20 20),Z5465,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1931,Z6172,Z1931,Z1931⟩,⟨Z3359,Z7329,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z314 7),Z4947,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1112,(R (R Z5578 u93 93) u120 120),Z1112,Z1112⟩,⟨(R u43 Z2204 43),Z6472,(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨Z3661,(R (R Z7648 u28 28) u92 92),Z3661,Z3661⟩⟩,⟨⟨Z479,Z5216,Z479,Z479⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5693 u100 100),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R (R Z2503 u80 80) u110 110),Z6848,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,Z4291⟩,⟨⟨Z654,(R Z5350 u60 60),Z654,Z654⟩,⟨(R u1 Z1678 1),(R (R Z5833 u60 60) u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7021 u99 99),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R Z4666 u60 60)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4845 u100 100) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z910,(R Z5495 u117 117),Z910,Z910⟩,⟨(R u7 Z1990 7),Z6244,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3420,(R (R (R Z7413 u28 28) u80 80) u92 92),Z3420,Z3420⟩⟩,⟨⟨(R u71 Z333 71),Z4981,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1146 7),Z5610,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2284,(R (R Z6548 u28 28) u92 92),Z2284,Z2284⟩,⟨Z3976,(R (R Z7735 u28 28) u92 92),Z3976,Z3976⟩⟩,⟨⟨(R u43 Z500 43),(R Z5247 u100 100),(R u43 Z500 43),(R u43 Z500 43)⟩,⟨(R Z1391 u92 92),Z5725,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z6902 u80 80),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,(R Z4391 u93 93)⟩,⟨⟨(R u7 Z710 7),Z5390,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1736,(R (R Z5858 u60 60) u117 117),Z1736,Z1736⟩,⟨(R u121 Z2955 121),(R (R Z7085 u28 28) u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4734⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4876,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z999 84),(R (R Z5521 u93 93) u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u40 Z2052 40),(R Z6316 u80 80),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z3489,(R Z7460 u80 80),Z3489,Z3489⟩⟩,⟨⟨Z387,Z5015,Z387,Z387⟩,⟨Z1197,(R Z5636 u60 60),Z1197,Z1197⟩,⟨Z2332,Z6664,Z2332,Z2332⟩,⟨(R Z4068 u93 93),(R (R Z7765 u28 28) u92 92),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩,⟨⟨Z557,(R Z5275 u60 60),Z557,Z557⟩,⟨(R u63 Z1560 63),Z5762,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2665 u99 99),(R Z6932 u80 80),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z4447⟩,⟨⟨Z768,(R (R Z5412 u117 117) u120 120),Z768,Z768⟩,⟨(R u43 Z1779 43),(R (R Z5992 u28 28) u92 92),(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨(R u121 Z3059 121),Z7185,(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4805,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),(R Z5443 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1897,Z6104,Z1897,Z1897⟩,⟨Z3319,Z7259,Z3319,Z3319⟩⟩,⟨⟨Z270,Z4921,Z270,Z270⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5562 u93 93) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6416,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3611,(R (R Z7589 u28 28) u92 92),Z3611,Z3611⟩⟩,⟨⟨Z459,(R (R Z5052 u60 60) u117 117),Z459,Z459⟩,⟨(R u121 Z1270 121),(R (R Z5668 u100 100) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6797,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z4231⟩,⟨⟨Z623,Z5321,Z623,Z623⟩,⟨Z1641,Z5818,Z1641,Z1641⟩,⟨(R u63 Z2827 63),(R (R Z6995 u28 28) u92 92),(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4566⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4830,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z892 84),(R Z5471 u60 60),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1960,Z6188,Z1960,Z1960⟩,⟨Z3376,(R (R Z7343 u28 28) u92 92),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z320 71),Z4953,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1124 u94 94),(R (R (R Z5584 u60 60) u93 93) u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R (R u43 Z2214 43) u59 59) u171 171),(R (R Z6494 u28 28) u92 92),(R (R (R u43 Z2214 43) u59 59) u171 171),(R (R (R u43 Z2214 43) u59 59) u171 171)⟩,⟨Z3689,Z7654,Z3689,Z3689⟩⟩,⟨⟨Z483,(R (R Z5223 u93 93) u100 100),Z483,Z483⟩,⟨Z1352,(R (R Z5698 u100 100) u117 117),Z1352,Z1352⟩,⟨(R u57 Z2509 57),Z6853,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4315 u93 93)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5357 u100 100),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1703 65),(R Z5840 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u40 Z2888 40),Z7035,(R u40 Z2888 40),(R u40 Z2888 40)⟩,(R Z4685 u60 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4851,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z938 u20 20),(R Z5500 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1996 7),Z6260,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3428,(R (R (R Z7444 u28 28) u80 80) u92 92),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z337 7),(R Z4987 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),(R Z5614 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2291 u107 107),(R (R Z6568 u28 28) u92 92),(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨(R Z3996 u93 93),(R (R (R Z7741 u28 28) u92 92) u99 99),(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩,⟨⟨Z525,(R Z5252 u100 100),Z525,Z525⟩,⟨Z1459,(R Z5736 u60 60),Z1459,Z1459⟩,⟨(R u116 Z2598 116),Z6908,(R u116 Z2598 116),(R u116 Z2598 116)⟩,(R Z4404 u93 93)⟩,⟨⟨(R u7 Z719 7),(R Z5395 u60 60),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1746,(R (R Z5866 u60 60) u120 120),Z1746,Z1746⟩,⟨(R u121 Z2959 121),(R (R Z7129 u28 28) u92 92),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4739 u100 100)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4881 u60 60),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5527 u93 93) u100 100),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z2083,(R Z6340 u80 80),Z2083,Z2083⟩,⟨Z3500,(R (R Z7502 u28 28) u92 92),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z404 1),Z5029,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1206,(R Z5641 u60 60),Z1206,Z1206⟩,⟨(R Z2342 u110 110),Z6722,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z4083,Z7775,Z4083,Z4083⟩⟩,⟨⟨(R (R Z571 u28 28) u140 140),(R Z5290 u60 60),(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,⟨(R u63 Z1566 63),(R Z5766 u60 60),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R (R Z6939 u80 80) u99 99),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,(R Z4470 u100 100)⟩,⟨⟨Z774,(R (R Z5419 u93 93) u100 100),Z774,Z774⟩,⟨Z1820,Z6016,Z1820,Z1820⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7195 u80 80) u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4779⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4787 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z781,(R Z5426 u93 93),Z781,Z781⟩,⟨(R u40 Z1829 40),(R Z6044 u80 80),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u63 Z3231 63),(R (R Z7228 u28 28) u92 92),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4887 u60 60),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5534 u93 93),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u121 Z2115 121),(R (R Z6362 u28 28) u92 92),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3517,(R (R (R Z7524 u28 28) u92 92) u99 99),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z422 65),Z5036,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1220 84),(R (R Z5648 u60 60) u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2401,(R Z6764 u80 80),Z2401,Z2401⟩,⟨(R Z4116 u60 60),Z7791,(R Z4116 u60 60),(R Z4116 u60 60)⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),(R Z5300 u120 120),(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5774,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2738,(R (R Z6961 u28 28) u92 92),Z2738,Z2738⟩,(R Z4490 u100 100)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4811 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z854 65),(R (R Z5450 u100 100) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1920 u117 117),Z6128,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3326,Z7287,Z3326,Z3326⟩⟩,⟨⟨Z293,(R Z4934 u120 120),Z293,Z293⟩,⟨Z1088,(R (R Z5568 u93 93) u117 117),Z1088,Z1088⟩,⟨(R Z2185 u110 110),Z6440,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3641,(R (R Z7596 u28 28) u92 92),Z3641,Z3641⟩⟩,⟨⟨Z469,Z5202,Z469,Z469⟩,⟨Z1288,(R (R Z5684 u100 100) u120 120),Z1288,Z1288⟩,⟨(R u40 Z2459 40),(R (R Z6839 u28 28) u92 92),(R u40 Z2459 40),(R u40 Z2459 40)⟩,(R Z4248 u60 60)⟩,⟨⟨(R Z646 u93 93),(R Z5334 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R (R Z1658 u80 80) u92 92) u94 94),(R Z5824 u117 117),(R (R (R Z1658 u80 80) u92 92) u94 94),(R (R (R Z1658 u80 80) u92 92) u94 94)⟩,⟨(R u63 Z2836 63),(R Z7002 u99 99),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4635 u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4835 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z902 84),(R Z5486 u60 60),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1975 u110 110),Z6204,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3385,(R (R Z7358 u28 28) u92 92),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z326 71),(R Z4963 u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1132 7),(R (R Z5594 u100 100) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u43 Z2246 43),Z6520,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3696,(R (R (R Z7690 u28 28) u92 92) u99 99),Z3696,Z3696⟩⟩,⟨⟨Z488,(R (R Z5233 u60 60) u93 93),Z488,Z488⟩,⟨Z1379,(R (R (R Z5705 u60 60) u100 100) u120 120),Z1379,Z1379⟩,⟨(R u121 Z2542 121),(R Z6865 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4342⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5367,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1723,(R (R Z5847 u117 117) u120 120),Z1723,Z1723⟩,⟨(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R (R Z7058 u28 28) u92 92),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185)⟩,(R Z4704 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4860,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z945 84),(R Z5511 u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z2024 u99 99) u104 104),Z6292,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨Z3449,(R (R (R Z7450 u28 28) u80 80) u92 92),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z342 7),(R Z4996 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),(R Z5628 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2306,Z6600,Z2306,Z2306⟩,⟨Z4022,(R (R (R Z7748 u28 28) u92 92) u99 99),Z4022,Z4022⟩⟩,⟨⟨(R Z545 u107 107),Z5262,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5743 u117 117),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2626,Z6920,Z2626,Z2626⟩,(R (R Z4412 u93 93) u120 120)⟩,⟨⟨(R u71 Z742 71),(R Z5401 u60 60),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1759 u100 100),Z5968,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2964 121),Z7142,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4747 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4794,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z811,(R Z5431 u100 100),Z811,Z811⟩,⟨Z1871,Z6060,Z1871,Z1871⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R Z7249 u28 28) u92 92),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4892 u60 60),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1044,(R Z5545 u93 93),Z1044,Z1044⟩,⟨(R u121 Z2128 121),Z6380,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3545,Z7531,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z430 65),(R Z5040 u60 60),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),(R Z5658 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u63 (R u43 Z2413 43) 63),Z6770,(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,⟨Z4203,(R Z7800 u99 99),Z4203,Z4203⟩⟩,⟨⟨(R (R Z598 u80 80) u92 92),(R Z5305 u60 60),(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5779 u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6975 u99 99),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R (R Z4498 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4816 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,Z5456,Z873,Z873⟩,⟨Z1924,Z6148,Z1924,Z1924⟩,⟨Z3353,(R Z7298 u80 80),Z3353,Z3353⟩⟩,⟨⟨Z298,(R Z4940 u100 100),Z298,Z298⟩,⟨Z1103,(R (R Z5574 u93 93) u120 120),Z1103,Z1103⟩,⟨(R u43 Z2194 43),Z6460,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3647,(R (R Z7643 u28 28) u92 92),Z3647,Z3647⟩⟩,⟨⟨Z476,Z5209,Z476,Z476⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z5689 u100 100) u117 117),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2486,(R (R Z6844 u28 28) u92 92),Z2486,Z2486⟩,Z4271⟩,⟨⟨(R Z651 u93 93),Z5344,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u1 Z1672 1),(R Z5829 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 Z2842 63),Z7008,(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z4650⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4842 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z906 84),(R Z5491 u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z6232,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨Z3412,Z7392,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4976 u93 93) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),Z5601,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2253,(R (R Z6540 u28 28) u92 92),Z2253,Z2253⟩,⟨Z3866,(R (R Z7696 u28 28) u92 92),Z3866,Z3866⟩⟩,⟨⟨Z492,Z5241,Z492,Z492⟩,⟨(R Z1388 u92 92),Z5712,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2560,(R (R Z6891 u28 28) u92 92),Z2560,Z2560⟩,(R (R Z4374 u93 93) u100 100)⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z5377,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1731,(R Z5854 u120 120),Z1731,Z1731⟩,⟨(R u121 Z2952 121),(R (R (R Z7072 u28 28) u80 80) u92 92),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4722 u60 60) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4864 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z958,(R (R Z5517 u93 93) u117 117),Z958,Z958⟩,⟨(R u40 Z2042 40),(R Z6308 u80 80),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z3472,(R Z7455 u80 80),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z363 71),Z5006,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1177,Z5633,Z1177,Z1177⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6632 u99 99),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨(R Z4038 u120 120),(R (R Z7755 u28 28) u92 92),(R Z4038 u120 120),(R Z4038 u120 120)⟩⟩,⟨⟨Z551,Z5271,Z551,Z551⟩,⟨Z1555,(R (R Z5748 u60 60) u117 117),Z1555,Z1555⟩,⟨(R u116 Z2640 116),Z6926,(R u116 Z2640 116),(R u116 Z2640 116)⟩,(R Z4423 u100 100)⟩,⟨⟨(R u71 Z749 71),(R Z5408 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1764 u100 100),Z5984,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7178 u28 28) u92 92),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4800,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z828 1),Z5438,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1893,Z6080,Z1893,Z1893⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z7254 u28 28) u92 92),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z267,(R (R Z4898 u117 117) u120 120),Z267,Z267⟩,⟨(R Z1072 u117 117),(R Z5559 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6408,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3550,(R (R Z7568 u28 28) u92 92),Z3550,Z3550⟩⟩,⟨⟨Z452,(R Z5048 u120 120),Z452,Z452⟩,⟨(R u57 Z1248 57),(R Z5665 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2431,(R Z6784 u80 80),Z2431,Z2431⟩,Z4216⟩,⟨⟨Z618,(R Z5315 u100 100),Z618,Z618⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z5784 u60 60) u117 117),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6988,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R Z4539 u117 117)⟩⟩,⟨⟨⟨Z35,(R (R Z4824 u60 60) u93 93),Z35,Z35⟩,⟨(R Z887 u20 20),Z5467,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u40 Z1937 40),(R Z6176 u80 80),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z3372,(R (R Z7333 u28 28) u92 92),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z317 7),(R Z4949 u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1114,(R (R Z5579 u60 60) u93 93),Z1114,Z1114⟩,⟨(R u43 Z2207 43),Z6480,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3663,(R (R Z7649 u28 28) u92 92),Z3663,Z3663⟩⟩,⟨⟨Z480,(R Z5218 u117 117),Z480,Z480⟩,⟨(R Z1339 u94 94),(R (R Z5694 u100 100) u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u110 110),(R Z6849 u99 99),(R (R (R Z2504 u80 80) u104 104) u110 110),(R (R (R Z2504 u80 80) u104 104) u110 110)⟩,(R Z4299 u117 117)⟩,⟨⟨Z657,(R Z5352 u100 100),Z657,Z657⟩,⟨(R u65 Z1692 65),(R (R Z5835 u60 60) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7024,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,Z4674⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4846 u100 100) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z915,(R Z5496 u120 120),Z915,Z915⟩,⟨(R u7 Z1992 7),Z6248,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3422,(R Z7414 u80 80),Z3422,Z3422⟩⟩,⟨⟨Z334,Z4984,Z334,Z334⟩,⟨(R u7 Z1148 7),Z5611,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2287,(R (R Z6554 u28 28) u92 92),Z2287,Z2287⟩,⟨Z3983,(R (R Z7737 u28 28) u92 92),Z3983,Z3983⟩⟩,⟨⟨(R u43 Z503 43),(R Z5248 u100 100),(R u43 Z503 43),(R u43 Z503 43)⟩,⟨(R Z1392 u92 92),(R Z5728 u117 117),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6904,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R Z4392 u93 93)⟩,⟨⟨(R u7 Z713 7),Z5391,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1738,(R (R Z5860 u60 60) u120 120),Z1738,Z1738⟩,⟨(R u121 Z2956 121),(R (R Z7097 u28 28) u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4736⟩⟩,⟨⟨⟨Z163,Z4877,Z163,Z163⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5524 u93 93) u100 100),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u40 Z2053 40),(R Z6320 u80 80),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z3491,(R (R Z7471 u80 80) u99 99),Z3491,Z3491⟩⟩,⟨⟨(R u1 Z389 1),Z5016,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1202,Z5638,Z1202,Z1202⟩,⟨Z2334,Z6672,Z2334,Z2334⟩,⟨Z4071,(R (R Z7767 u28 28) u92 92),Z4071,Z4071⟩⟩,⟨⟨Z559,Z5285,Z559,Z559⟩,⟨(R u63 Z1562 63),Z5763,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u116 Z2694 116),(R Z6933 u80 80),(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R Z4455 u117 117)⟩,⟨⟨Z770,(R (R Z5413 u60 60) u117 117),Z770,Z770⟩,⟨(R u43 Z1782 43),Z5996,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R u116 Z3105 116),(R Z7189 u80 80),(R u116 Z3105 116),(R u116 Z3105 116)⟩,Z4776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4806,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z847 65),(R Z5444 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1899,(R Z6112 u80 80),Z1899,Z1899⟩,⟨Z3321,Z7262,Z3321,Z3321⟩⟩,⟨⟨Z288,(R Z4925 u100 100),Z288,Z288⟩,⟨Z1076,(R (R Z5563 u93 93) u120 120),Z1076,Z1076⟩,⟨Z2164,Z6420,Z2164,Z2164⟩,⟨Z3613,(R (R (R Z7590 u28 28) u92 92) u99 99),Z3613,Z3613⟩⟩,⟨⟨Z461,(R (R Z5054 u60 60) u120 120),Z461,Z461⟩,⟨(R u121 Z1271 121),(R (R Z5669 u100 100) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2451 u127 127),(R (R Z6808 u28 28) u92 92),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z4236⟩,⟨⟨Z625,(R Z5324 u120 120),Z625,Z625⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R Z5819 u117 117),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R u63 Z2830 63),(R (R Z6997 u28 28) u92 92),(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R Z4576 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4831,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z894 84),Z5481,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1969,Z6192,Z1969,Z1969⟩,⟨Z3378,(R (R Z7353 u28 28) u92 92),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z321 71),Z4956,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1126 u94 94),(R Z5587 u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R (R u43 Z2215 43) u59 59) u171 171),(R (R Z6496 u28 28) u92 92),(R (R (R u43 Z2215 43) u59 59) u171 171),(R (R (R u43 Z2215 43) u59 59) u171 171)⟩,⟨Z3690,Z7656,Z3690,Z3690⟩⟩,⟨⟨Z484,(R Z5225 u93 93),Z484,Z484⟩,⟨Z1353,(R (R Z5699 u100 100) u120 120),Z1353,Z1353⟩,⟨(R u57 Z2512 57),Z6855,(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4316 u93 93)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5358 u100 100),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1704 65),(R Z5841 u60 60),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z7037,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩,(R Z4687 u60 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4852,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z940 u20 20),(R Z5501 u60 60),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1997 7),Z6264,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3441,(R (R (R Z7445 u28 28) u80 80) u92 92),Z3441,Z3441⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4989 u60 60),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u71 Z1163 71),(R Z5615 u60 60),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2292 u100 100) u107 107),Z6572,(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨(R Z4002 u100 100),(R (R Z7742 u28 28) u92 92),(R Z4002 u100 100),(R Z4002 u100 100)⟩⟩,⟨⟨Z540,(R Z5253 u100 100),Z540,Z540⟩,⟨Z1461,Z5738,Z1461,Z1461⟩,⟨(R u116 Z2599 116),(R Z6910 u99 99),(R u116 Z2599 116),(R u116 Z2599 116)⟩,(R (R Z4405 u93 93) u117 117)⟩,⟨⟨(R u7 Z720 7),Z5397,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1755,(R (R (R Z5869 u60 60) u117 117) u120 120),Z1755,Z1755⟩,⟨(R u121 Z2960 121),(R (R (R Z7130 u28 28) u92 92) u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4741⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4883,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1008 84),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z6348 u80 80),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3501,Z7508,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z405 1),Z5030,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1207 u20 20),(R Z5643 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2344 u110 110),(R (R Z6738 u28 28) u92 92),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z4092,(R Z7778 u99 99),Z4092,Z4092⟩⟩,⟨⟨Z574,Z5292,Z574,Z574⟩,⟨Z1574,Z5769,Z1574,Z1574⟩,⟨(R (R u116 (R Z2713 u100 100) 116) u120 120),(R Z6940 u80 80),(R (R u116 (R Z2713 u100 100) 116) u120 120),(R (R u116 (R Z2713 u100 100) 116) u120 120)⟩,(R Z4473 u100 100)⟩,⟨⟨Z775,(R Z5421 u93 93),Z775,Z775⟩,⟨Z1822,Z6020,Z1822,Z1822⟩,⟨(R u126 Z3195 126),(R Z7196 u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4781 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4789,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z782,(R (R Z5427 u93 93) u117 117),Z782,Z782⟩,⟨(R u40 Z1831 40),Z6048,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),Z7229,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4889,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,(R Z5536 u93 93),Z1023,Z1023⟩,⟨(R u121 Z2117 121),(R (R Z6364 u28 28) u92 92),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3519,(R (R Z7527 u28 28) u92 92),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z424 65),Z5037,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1225 84),(R (R Z5650 u60 60) u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u43 Z2402 43),Z6765,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z4191,Z7793,Z4191,Z4191⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R Z5301 u60 60),(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5775 u117 117),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6962,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R Z4491 u100 100)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4813 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z856 65),(R (R Z5451 u100 100) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1921 u117 117),(R (R Z6132 u28 28) u92 92),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z3328,(R Z7293 u80 80),Z3328,Z3328⟩⟩,⟨⟨Z294,(R Z4935 u60 60),Z294,Z294⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5569 u93 93) u120 120),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R Z2187 u110 110),Z6448,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3642,Z7597,Z3642,Z3642⟩⟩,⟨⟨Z470,(R Z5205 u120 120),Z470,Z470⟩,⟨(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R Z5685 u60 60) u100 100),(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R (R Z1309 u28 28) u30 30) u154 154)⟩,⟨(R u40 Z2463 40),(R (R Z6840 u28 28) u92 92),(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z4263⟩,⟨⟨Z647,(R Z5335 u93 93),Z647,Z647⟩,⟨Z1659,(R Z5825 u120 120),Z1659,Z1659⟩,⟨Z2837,Z7003,Z2837,Z2837⟩,(R Z4636 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4836 u60 60),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z903 84),Z5488,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6208 u99 99),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3386,(R (R Z7359 u28 28) u92 92),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z327 71),(R Z4966 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1135 7),(R (R Z5595 u100 100) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u43 Z2247 43),Z6524,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3756,(R (R Z7691 u28 28) u92 92),Z3756,Z3756⟩⟩,⟨⟨Z489,(R Z5235 u100 100),Z489,Z489⟩,⟨Z1381,Z5709,Z1381,Z1381⟩,⟨(R u121 Z2547 121),(R Z6866 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4358 u120 120)⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z5371 u60 60),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1724,(R (R Z5848 u60 60) u117 117),Z1724,Z1724⟩,⟨(R u121 Z2949 121),Z7059,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4711 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4861,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z948 84),(R Z5513 u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u40 Z2036 40),(R Z6296 u80 80),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z3469,(R (R (R Z7452 u28 28) u80 80) u92 92),Z3469,Z3469⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R Z4998 u100 100) u117 117),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u71 Z1172 71),(R Z5629 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2310,(R Z6604 u99 99),Z2310,Z2310⟩,⟨Z4024,(R (R (R Z7750 u28 28) u92 92) u99 99),Z4024,Z4024⟩⟩,⟨⟨Z546,Z5263,Z546,Z546⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5744 u120 120),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2632,(R (R Z6922 u28 28) u92 92),Z2632,Z2632⟩,(R (R Z4413 u60 60) u93 93)⟩,⟨⟨(R u71 Z745 71),Z5403,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1760 u100 100),(R Z5972 u80 80),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7154 u99 99),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4748 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4796 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z814 1),Z5433,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1879,(R (R Z6062 u28 28) u92 92),Z1879,Z1879⟩,⟨(R u126 Z3302 126),(R (R (R Z7250 u28 28) u92 92) u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4894 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1046,(R Z5546 u93 93),Z1046,Z1046⟩,⟨Z2136,Z6392,Z2136,Z2136⟩,⟨Z3546,(R Z7532 u99 99),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z431 65),(R Z5044 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),(R (R Z5659 u100 100) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u63 (R u43 Z2418 43) 63),(R Z6779 u80 80),(R u63 (R u43 Z2418 43) 63),(R u63 (R u43 Z2418 43) 63)⟩,⟨(R Z4205 u100 100),(R Z7822 u99 99),(R Z4205 u100 100),(R Z4205 u100 100)⟩⟩,⟨⟨Z599,(R (R Z5307 u117 117) u120 120),Z599,Z599⟩,⟨Z1606,(R Z5780 u120 120),Z1606,Z1606⟩,⟨(R u126 Z2815 126),Z6978,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4499 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4820 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z882,Z5458,Z882,Z882⟩,⟨(R u40 Z1925 40),Z6160,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z3355,(R (R Z7300 u80 80) u99 99),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z304 7),Z4944,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1105,(R (R Z5575 u60 60) u93 93),Z1105,Z1105⟩,⟨(R u43 Z2198 43),Z6464,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3649,(R (R (R Z7645 u28 28) u92 92) u99 99),Z3649,Z3649⟩⟩,⟨⟨Z477,(R Z5210 u100 100),Z477,Z477⟩,⟨Z1322,(R (R Z5690 u100 100) u120 120),Z1322,Z1322⟩,⟨(R (R Z2501 u104 104) u110 110),(R (R Z6845 u28 28) u92 92),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,Z4275⟩,⟨⟨Z652,Z5346,Z652,Z652⟩,⟨(R u1 Z1674 1),(R Z5830 u60 60),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7016 u99 99),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R Z4659 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4843 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z908,(R Z5492 u60 60),Z908,Z908⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z6236 u80 80),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨Z3413,Z7396,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4977 u60 60) u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),Z5602,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2280,(R (R (R Z6542 u28 28) u92 92) u99 99),Z2280,Z2280⟩,⟨Z3868,Z7699,Z3868,Z3868⟩⟩,⟨⟨Z493,(R Z5243 u117 117),Z493,Z493⟩,⟨(R Z1389 u92 92),(R Z5714 u120 120),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2570,Z6892,Z2570,Z2570⟩,(R (R Z4376 u93 93) u100 100)⟩,⟨⟨Z705,(R Z5379 u120 120),Z705,Z705⟩,⟨Z1734,(R Z5855 u60 60),Z1734,Z1734⟩,⟨(R u121 Z2953 121),(R Z7073 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4723 u60 60) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4865 u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z969,(R (R Z5518 u93 93) u120 120),Z969,Z969⟩,⟨(R u40 Z2044 40),(R (R (R Z6310 u28 28) u80 80) u92 92),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z3475,(R Z7457 u80 80),Z3475,Z3475⟩⟩,⟨⟨(R u71 Z366 71),(R Z5010 u60 60),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1182,(R Z5634 u117 117),Z1182,Z1182⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6644 u99 99),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z4055,(R (R Z7758 u28 28) u92 92),Z4055,Z4055⟩⟩,⟨⟨Z553,Z5272,Z553,Z553⟩,⟨Z1556,(R (R Z5750 u60 60) u120 120),Z1556,Z1556⟩,⟨(R u116 Z2644 116),Z6929,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z4437⟩,⟨⟨(R u71 Z751 71),(R Z5409 u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u43 Z1767 43),Z5988,(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨(R u121 Z3046 121),Z7179,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4770 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4801 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z830 1),(R Z5439 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1894,Z6092,Z1894,Z1894⟩,⟨Z3317,(R (R Z7256 u28 28) u92 92),Z3317,Z3317⟩⟩,⟨⟨Z268,(R (R Z4899 u60 60) u117 117),Z268,Z268⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5560 u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R (R Z2160 u58 58) u170 170),(R (R Z6410 u28 28) u92 92),(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,⟨Z3609,(R (R Z7578 u28 28) u92 92),Z3609,Z3609⟩⟩,⟨⟨Z453,(R Z5049 u60 60),Z453,Z453⟩,⟨(R u57 Z1254 57),(R Z5666 u100 100),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6793,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z4224⟩,⟨⟨Z620,Z5317,Z620,Z620⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R Z5786 u60 60) u120 120),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2825,(R (R Z6993 u28 28) u92 92),Z2825,Z2825⟩,(R Z4543 u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4826 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z888 u20 20),Z5468,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1956,Z6180,Z1956,Z1956⟩,⟨Z3373,Z7339,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z318 71),(R Z4950 u60 60),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1118,(R (R (R Z5581 u93 93) u117 117) u120 120),Z1118,Z1118⟩,⟨(R (R (R u43 Z2210 43) u59 59) u171 171),Z6484,(R (R (R u43 Z2210 43) u59 59) u171 171),(R (R (R u43 Z2210 43) u59 59) u171 171)⟩,⟨Z3665,(R (R Z7651 u28 28) u92 92),Z3665,Z3665⟩⟩,⟨⟨Z481,(R Z5219 u120 120),Z481,Z481⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5695 u100 100) u120 120),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u110 110),Z6850,(R (R (R Z2506 u80 80) u104 104) u110 110),(R (R (R Z2506 u80 80) u104 104) u110 110)⟩,(R Z4303 u120 120)⟩,⟨⟨Z663,(R Z5353 u100 100),Z663,Z663⟩,⟨(R u65 Z1694 65),Z5838,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7026,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4847 u60 60) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z917,(R Z5497 u60 60),Z917,Z917⟩,⟨(R u7 Z1993 7),Z6252,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3425,(R Z7422 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z335 7),Z4985,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),Z5612,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2289 u100 100) u107 107),(R (R Z6556 u28 28) u92 92),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3984,(R (R Z7738 u28 28) u92 92),Z3984,Z3984⟩⟩,⟨⟨Z514,(R Z5250 u100 100),Z514,Z514⟩,⟨Z1393,(R Z5730 u60 60),Z1393,Z1393⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z6905,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,(R Z4396 u93 93)⟩,⟨⟨(R u7 Z714 7),Z5392,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1743,(R (R Z5863 u117 117) u120 120),Z1743,Z1743⟩,⟨(R u121 Z2957 121),(R (R Z7118 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4737 u93 93)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4879 u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1002 84),(R (R Z5525 u93 93) u100 100),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u40 Z2054 40),(R (R Z6324 u80 80) u99 99),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨Z3495,(R Z7478 u80 80),Z3495,Z3495⟩⟩,⟨⟨(R u1 Z392 1),(R Z5018 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1203 u20 20),(R Z5639 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2336,Z6708,Z2336,Z2336⟩,⟨(R Z4074 u100 100),(R Z7769 u99 99),(R Z4074 u100 100),(R Z4074 u100 100)⟩⟩,⟨⟨Z564,Z5287,Z564,Z564⟩,⟨(R u63 Z1563 63),(R Z5764 u117 117),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R (R (R Z6936 u28 28) u80 80) u92 92),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,(R Z4456 u117 117)⟩,⟨⟨Z771,(R (R Z5415 u60 60) u120 120),Z771,Z771⟩,⟨Z1788,(R Z6004 u99 99),Z1788,Z1788⟩,⟨(R u116 Z3114 116),(R (R (R Z7192 u28 28) u80 80) u92 92),(R u116 Z3114 116),(R u116 Z3114 116)⟩,Z4777⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4807,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z849 65),(R Z5447 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1902,Z6116,Z1902,Z1902⟩,⟨Z3322,Z7264,Z3322,Z3322⟩⟩,⟨⟨Z290,Z4927,Z290,Z290⟩,⟨Z1077,(R (R Z5564 u60 60) u93 93),Z1077,Z1077⟩,⟨Z2166,(R Z6424 u99 99),Z2166,Z2166⟩,⟨Z3632,(R (R Z7591 u28 28) u92 92),Z3632,Z3632⟩⟩,⟨⟨Z462,(R Z5196 u100 100),Z462,Z462⟩,⟨(R u121 Z1276 121),(R (R Z5670 u60 60) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6809,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,(R Z4239 u117 117)⟩,⟨⟨Z626,(R Z5325 u60 60),Z626,Z626⟩,⟨(R (R Z1654 u92 92) u94 94),(R Z5820 u120 120),(R (R Z1654 u92 92) u94 94),(R (R Z1654 u92 92) u94 94)⟩,⟨Z2832,(R (R Z6998 u28 28) u92 92),Z2832,Z2832⟩,(R Z4578 u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4832,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z897,Z5482,Z897,Z897⟩,⟨(R (R Z1971 u104 104) u110 110),(R (R Z6194 u28 28) u92 92),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z3380,(R (R Z7354 u28 28) u92 92),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z322 71),Z4958,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1127 u94 94),(R Z5588 u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2242,Z6500,Z2242,Z2242⟩,⟨Z3691,Z7659,Z3691,Z3691⟩⟩,⟨⟨Z485,(R Z5227 u93 93),Z485,Z485⟩,⟨Z1358,(R (R Z5700 u60 60) u100 100),Z1358,Z1358⟩,⟨(R u57 Z2515 57),(R Z6856 u99 99),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z4319⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z5359 u100 100) u117 117),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R Z1706 u99 99),(R Z5843 u117 117),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u57 Z2945 57),(R (R Z7043 u28 28) u92 92),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4688 u60 60)⟩⟩,⟨⟨⟨Z87,Z4853,Z87,Z87⟩,⟨(R Z941 u20 20),(R (R Z5504 u60 60) u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u71 Z2018 71),(R Z6268 u99 99),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3443,(R (R (R (R Z7446 u28 28) u80 80) u92 92) u99 99),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z339 7),(R Z4992 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1165 71),Z5625,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z6576 u99 99),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z4011,(R (R Z7744 u28 28) u92 92),Z4011,Z4011⟩⟩,⟨⟨(R Z541 u107 107),(R (R Z5255 u100 100) u120 120),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1464,(R Z5739 u117 117),Z1464,Z1464⟩,⟨(R u116 Z2602 116),Z6911,(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R u7 Z722 7),Z5398,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1756,Z5956,Z1756,Z1756⟩,⟨(R u121 Z2961 121),(R (R Z7133 u28 28) u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4743⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4884,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R (R Z5529 u93 93) u100 100) u120 120),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u57 Z2089 57),Z6352,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3503,(R (R Z7512 u28 28) u92 92),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z415 65),Z5031,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1209 84),(R Z5644 u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2345 u110 110),Z6750,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z4107 u117 117),(R Z7779 u99 99),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩,⟨⟨Z576,Z5293,Z576,Z576⟩,⟨Z1584,(R Z5770 u117 117),Z1584,Z1584⟩,⟨Z2731,(R Z6945 u80 80),Z2731,Z2731⟩,(R Z4474 u100 100)⟩,⟨⟨Z777,(R Z5423 u93 93),Z777,Z777⟩,⟨(R u40 Z1823 40),Z6028,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u126 Z3197 126),(R Z7201 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4782 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4792,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z783,(R (R Z5428 u93 93) u120 120),Z783,Z783⟩,⟨Z1833,Z6052,Z1833,Z1833⟩,⟨(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R (R Z7238 u28 28) u92 92),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4890 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1025,(R (R Z5540 u60 60) u93 93),Z1025,Z1025⟩,⟨(R u121 Z2119 121),Z6368,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3521,(R (R Z7528 u28 28) u92 92),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z427 65),(R Z5038 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1232 u120 120),(R Z5653 u100 100),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u63 Z2404 63),Z6766,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z4195,Z7795,Z4195,Z4195⟩⟩,⟨⟨(R Z596 u92 92),(R Z5303 u117 117),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5776 u120 120),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6968,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R Z4492 u100 100)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4814 u93 93) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z859,(R (R Z5452 u60 60) u100 100),Z859,Z859⟩,⟨(R Z1922 u117 117),Z6136,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3351,(R Z7294 u80 80),Z3351,Z3351⟩⟩,⟨⟨Z295,Z4937,Z295,Z295⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z5570 u60 60) u93 93),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R Z2188 u110 110),Z6452,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3644,(R (R Z7633 u28 28) u92 92),Z3644,Z3644⟩⟩,⟨⟨Z472,(R Z5206 u60 60),Z472,Z472⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5687 u100 100),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u40 Z2472 40),(R (R (R Z6841 u28 28) u92 92) u99 99),(R u40 Z2472 40),(R u40 Z2472 40)⟩,(R Z4266 u100 100)⟩,⟨⟨(R Z649 u93 93),(R (R Z5338 u60 60) u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u1 Z1663 1),(R Z5826 u60 60),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2838,Z7005,Z2838,Z2838⟩,(R Z4640 u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4838 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z904 84),Z5489,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1977,Z6212,Z1977,Z1977⟩,⟨Z3388,Z7367,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z328 71),(R Z4968 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1137 7),(R (R Z5596 u60 60) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u43 Z2249 43),Z6532,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3823,(R (R Z7693 u28 28) u92 92),Z3823,Z3823⟩⟩,⟨⟨Z490,Z5237,Z490,Z490⟩,⟨Z1384,Z5710,Z1384,Z1384⟩,⟨(R u121 Z2548 121),Z6878,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4364 u60 60)⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z5374,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1726,(R (R Z5850 u60 60) u120 120),Z1726,Z1726⟩,⟨(R u121 Z2950 121),(R Z7061 u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4715 u60 60) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4862,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z950 84),(R Z5515 u93 93),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u40 Z2038 40),(R Z6300 u80 80),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z3470,(R Z7453 u80 80),Z3470,Z3470⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R Z4999 u100 100) u120 120),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u71 Z1174 71),(R Z5630 u60 60),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2313,Z6620,Z2313,Z2313⟩,⟨Z4028,(R (R (R Z7751 u28 28) u92 92) u99 99),Z4028,Z4028⟩⟩,⟨⟨Z547,(R Z5266 u60 60),Z547,Z547⟩,⟨Z1553,(R Z5745 u60 60),Z1553,Z1553⟩,⟨(R (R (R Z2634 u52 52) u59 59) u179 179),Z6923,(R (R (R Z2634 u52 52) u59 59) u179 179),(R (R (R Z2634 u52 52) u59 59) u179 179)⟩,(R (R Z4416 u60 60) u93 93)⟩,⟨⟨(R u71 Z746 71),(R Z5405 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1761 u100 100),Z5976,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7173 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4749 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4797 u60 60),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z817 1),Z5435,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1885,Z6068,Z1885,Z1885⟩,⟨(R u126 Z3303 126),(R (R Z7251 u28 28) u92 92),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4895 u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1047,(R (R Z5548 u93 93) u120 120),Z1047,Z1047⟩,⟨Z2151,Z6400,Z2151,Z2151⟩,⟨Z3547,Z7535,Z3547,Z3547⟩⟩,⟨⟨Z440,(R Z5045 u60 60),Z440,Z440⟩,⟨(R u57 Z1244 57),(R (R Z5660 u100 100) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u63 (R u43 Z2420 43) 63),(R Z6780 u80 80),(R u63 (R u43 Z2420 43) 63),(R u63 (R u43 Z2420 43) 63)⟩,(R Z4206 u100 100)⟩,⟨⟨Z609,(R (R Z5308 u60 60) u117 117),Z609,Z609⟩,⟨Z1614,(R Z5781 u60 60),Z1614,Z1614⟩,⟨(R u126 Z2816 126),Z6979,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4502 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4821 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z884,(R Z5462 u60 60),Z884,Z884⟩,⟨(R u40 Z1928 40),Z6168,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z3357,(R (R Z7322 u28 28) u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z311 7),Z4946,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1108,(R (R Z5577 u93 93) u117 117),Z1108,Z1108⟩,⟨(R u43 Z2202 43),(R Z6468 u99 99),(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3651,(R (R Z7646 u28 28) u92 92),Z3651,Z3651⟩⟩,⟨⟨Z478,Z5214,Z478,Z478⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5691 u60 60) u100 100),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R (R (R Z2502 u80 80) u104 104) u110 110),(R (R Z6847 u28 28) u92 92),(R (R (R Z2502 u80 80) u104 104) u110 110),(R (R (R Z2502 u80 80) u104 104) u110 110)⟩,Z4283⟩,⟨⟨Z653,Z5347,Z653,Z653⟩,⟨(R u1 Z1677 1),(R (R Z5832 u117 117) u120 120),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7019 u99 99),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R Z4663 u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4844 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z909,Z5494,Z909,Z909⟩,⟨(R u40 (R u7 Z1987 7) 40),Z6240,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨Z3415,(R (R (R Z7401 u28 28) u80 80) u92 92),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z332 71),(R Z4979 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1145 7),(R Z5606 u60 60),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2281,(R (R (R Z6544 u28 28) u92 92) u99 99),Z2281,Z2281⟩,⟨Z3895,(R (R (R Z7734 u28 28) u92 92) u99 99),Z3895,Z3895⟩⟩,⟨⟨(R u43 Z497 43),(R Z5245 u60 60),(R u43 Z497 43),(R u43 Z497 43)⟩,⟨(R Z1390 u92 92),(R Z5715 u60 60),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z6894 u99 99),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,(R Z4384 u93 93)⟩,⟨⟨(R u7 Z707 7),(R Z5380 u60 60),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1735,(R (R Z5857 u117 117) u120 120),Z1735,Z1735⟩,⟨(R u121 Z2954 121),(R (R Z7075 u80 80) u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4724 u60 60) u120 120)⟩⟩,⟨⟨⟨Z141,(R Z4866 u60 60),Z141,Z141⟩,⟨(R u84 Z997 84),(R (R Z5519 u60 60) u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u40 Z2047 40),(R (R (R Z6312 u28 28) u80 80) u92 92),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z3488,(R Z7458 u80 80),Z3488,Z3488⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z5013,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1191,(R Z5635 u120 120),Z1191,Z1191⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6652 u99 99),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z4056,(R (R Z7763 u28 28) u92 92),Z4056,Z4056⟩⟩,⟨⟨Z555,(R Z5274 u120 120),Z555,Z555⟩,⟨(R u63 Z1557 63),Z5761,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u116 Z2646 116),Z6931,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z4443⟩,⟨⟨(R Z754 u80 80),(R Z5410 u60 60),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u43 Z1773 43),(R (R Z5990 u28 28) u92 92),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u121 Z3048 121),Z7182,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4772 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4803,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),(R Z5441 u60 60),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1895,Z6100,Z1895,Z1895⟩,⟨Z3318,(R Z7258 u99 99),Z3318,Z3318⟩⟩,⟨⟨Z269,(R (R Z4901 u60 60) u120 120),Z269,Z269⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5561 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R Z6412 u28 28) u92 92),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3610,(R (R Z7588 u28 28) u92 92),Z3610,Z3610⟩⟩,⟨⟨Z456,(R (R Z5051 u117 117) u120 120),Z456,Z456⟩,⟨(R u121 Z1265 121),(R Z5667 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2449 u107 107),(R (R Z6796 u28 28) u92 92),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z4227⟩,⟨⟨Z621,Z5319,Z621,Z621⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5817,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2826,(R (R (R Z6994 u28 28) u92 92) u99 99),Z2826,Z2826⟩,Z4562⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4828,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z891 84),(R Z5470 u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1957,Z6184,Z1957,Z1957⟩,⟨Z3375,Z7340,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z319 71),(R Z4952 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1123 u94 94),(R (R (R Z5582 u60 60) u93 93) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R u43 Z2212 43) u59 59) u171 171),Z6492,(R (R (R u43 Z2212 43) u59 59) u171 171),(R (R (R u43 Z2212 43) u59 59) u171 171)⟩,⟨Z3670,Z7652,Z3670,Z3670⟩⟩,⟨⟨Z482,(R Z5222 u93 93),Z482,Z482⟩,⟨Z1341,(R (R Z5696 u60 60) u100 100),Z1341,Z1341⟩,⟨Z2507,Z6852,Z2507,Z2507⟩,(R Z4308 u60 60)⟩,⟨⟨(R (R Z673 u30 30) u142 142),(R Z5356 u100 100),(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨(R u65 Z1695 65),(R Z5839 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7031,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4683 u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4849,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z928,(R Z5499 u117 117),Z928,Z928⟩,⟨(R u7 Z1995 7),(R (R Z6256 u28 28) u92 92),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3427,(R (R (R Z7434 u28 28) u80 80) u92 92),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z336 7),Z4986,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),(R Z5613 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2290 u100 100) u107 107),(R (R Z6560 u28 28) u92 92),(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3992,(R (R Z7740 u28 28) u92 92),Z3992,Z3992⟩⟩,⟨⟨Z522,(R Z5251 u100 100),Z522,Z522⟩,⟨Z1458,Z5733,Z1458,Z1458⟩,⟨(R u116 Z2589 116),(R (R Z6907 u28 28) u92 92),(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R Z4400 u93 93)⟩,⟨⟨(R u7 Z716 7),(R Z5394 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1744,(R (R Z5864 u60 60) u117 117),Z1744,Z1744⟩,⟨(R u121 Z2958 121),(R (R Z7128 u28 28) u92 92),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4738⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4880 u120 120),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5526 u93 93) u100 100),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u40 Z2055 40),(R Z6328 u80 80),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨Z3498,(R (R Z7491 u28 28) u92 92),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z398 1),(R Z5019 u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1205 u20 20),(R Z5640 u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2339,(R (R Z6721 u28 28) u92 92),Z2339,Z2339⟩,⟨Z4079,Z7772,Z4079,Z4079⟩⟩,⟨⟨(R (R Z569 u28 28) u140 140),(R Z5289 u120 120),(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨Z1564,(R Z5765 u120 120),Z1564,Z1564⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6937 u80 80),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,(R Z4459 u120 120)⟩,⟨⟨Z772,(R Z5418 u93 93),Z772,Z772⟩,⟨(R u40 Z1819 40),Z6008,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z3120 u92 92),(R Z7193 u80 80),(R Z3120 u92 92),(R Z3120 u92 92)⟩,Z4778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4808,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z851 65),(R Z5448 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1908,Z6120,Z1908,Z1908⟩,⟨Z3323,(R Z7274 u99 99),Z3323,Z3323⟩⟩,⟨⟨Z291,Z4931,Z291,Z291⟩,⟨Z1079,(R Z5566 u93 93),Z1079,Z1079⟩,⟨Z2177,Z6428,Z2177,Z2177⟩,⟨Z3633,(R (R Z7593 u28 28) u92 92),Z3633,Z3633⟩⟩,⟨⟨Z464,Z5198,Z464,Z464⟩,⟨(R u121 Z1277 121),(R Z5680 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6820,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,(R Z4240 u117 117)⟩,⟨⟨Z629,(R (R Z5328 u93 93) u100 100),Z629,Z629⟩,⟨(R (R (R Z1655 u80 80) u92 92) u94 94),(R Z5821 u60 60),(R (R (R Z1655 u80 80) u92 92) u94 94),(R (R (R Z1655 u80 80) u92 92) u94 94)⟩,⟨(R u63 Z2833 63),(R (R Z7000 u28 28) u92 92),(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z4623⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4833,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z899,Z5483,Z899,Z899⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R Z6196 u28 28) u92 92),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3382,(R (R (R Z7355 u28 28) u92 92) u99 99),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z324 71),Z4960,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1128 u94 94),(R Z5592 u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u43 Z2243 43),(R Z6508 u99 99),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3692,(R (R Z7688 u28 28) u92 92),Z3692,Z3692⟩⟩,⟨⟨Z486,(R (R Z5231 u93 93) u117 117),Z486,Z486⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z5702 u100 100) u117 117) u120 120),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨(R u57 Z2518 57),Z6859,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4320⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z5360 u100 100) u120 120),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1712,(R Z5844 u120 120),Z1712,Z1712⟩,⟨(R u57 Z2946 57),Z7047,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4695 u117 117)⟩⟩,⟨⟨⟨Z88,(R Z4856 u120 120),Z88,Z88⟩,⟨(R Z942 u20 20),(R (R Z5506 u60 60) u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u71 Z2019 71),Z6272,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3445,(R (R (R Z7447 u28 28) u80 80) u92 92),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z340 7),(R Z4994 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),Z5626,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2294 u100 100),Z6580,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z4019,(R (R Z7745 u28 28) u92 92),Z4019,Z4019⟩⟩,⟨⟨(R Z543 u107 107),(R (R Z5256 u60 60) u100 100),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5740 u120 120),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2611,Z6916,Z2611,Z2611⟩,(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R u7 Z723 7),(R Z5399 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1757,Z5960,Z1757,Z1757⟩,⟨(R u121 Z2962 121),(R (R Z7134 u28 28) u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4745⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4885 u117 117),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R (R Z5530 u60 60) u93 93) u100 100),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6356,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3505,Z7518,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z418 65),(R Z5033 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1213 84),(R Z5645 u60 60),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2346 u110 110),(R (R Z6754 u28 28) u92 92),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z4108 u117 117),(R Z7781 u99 99),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩,⟨⟨Z581,(R Z5295 u120 120),Z581,Z581⟩,⟨Z1585,(R Z5771 u120 120),Z1585,Z1585⟩,⟨Z2732,(R (R Z6949 u28 28) u92 92),Z2732,Z2732⟩,(R Z4486 u100 100)⟩,⟨⟨Z779,(R Z5424 u93 93),Z779,Z779⟩,⟨(R u40 Z1825 40),Z6036,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u126 Z3201 126),(R (R Z7205 u28 28) u92 92),(R u126 Z3201 126),(R u126 Z3201 126)⟩,Z4784⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32173 ok32173)
