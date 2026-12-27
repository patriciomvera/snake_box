import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s35974 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85770967646236) (lf 891817192172601406) (lf 90117)) (node (lf 11476983971) (lf 981883680853753908) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177416278150) (lf 1130514566540247052) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15906676909) (lf 828753600028393480) (lf 15906676909) (lf 15906676909))) (node (node (lf 1155211) (lf 112159246417996) (lf 1155211) (lf 1155211)) (node (lf 837765199679471754) (lf 8265042170506912530496) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1958095) (lf 1130500273828397082) (lf 1958095) (lf 1958095)) (node (lf 206716307144808) (lf 7010528436916257636364) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 3422773267) (lf 8486276978811053899804) (lf 3422773267) (lf 3422773267)) (node (lf 12953460881) (lf 1035940071327039564) (lf 12953460881) (lf 12953460881)) (node (lf 66526426865737) (lf 1103500667102363686) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260715) (lf 972865490509299744) (lf 3260715) (lf 3260715))) (node (node (lf 18143888187405) (lf 7379535393577343860780) (lf 18143888187405) (lf 18143888187405)) (node (lf 105565935583390) (lf 1080990362460094566) (lf 105565935583390) (lf 105565935583390)) (node (lf 15504007363) (lf 1071961172771455038) (lf 15504007363) (lf 15504007363)) (node (lf 3490145) (lf 7231916395095520575514) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1138823) (lf 900818890580885556) (lf 909831585313407038) (lf 1138823)) (node (lf 11611185285) (lf 8855464075059188760628) (lf 11611185285) (lf 11611185285)) (node (lf 13490512009) (lf 1103478675661520916) (lf 13490512009) (lf 13490512009)) (node (lf 132507192058031) (lf 7969876220142187741192) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 112710479093893) (lf 9060565076) (lf 112710479093893) (lf 112710479093893)) (node (lf 130303739076749) (lf 981890278997311552) (lf 130303739076749) (lf 130303739076749)) (node (lf 16175079629) (lf 1103478676466827296) (lf 16175079629) (lf 16175079629)) (node (lf 3219847) (lf 693636815919464468) (lf 3219847) (lf 3219847))) (node (node (lf 5704491029) (lf 7379535384781250838556) (lf 5704491029) (lf 5704491029)) (node (lf 29140480991253) (lf 112158239965260) (lf 29140480991253) (lf 29140480991253)) (node (lf 1558297154224275530) (lf 1103500667370799146) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3359031) (lf 999892585831710762) (lf 3359031) (lf 3359031))) (node (node (lf 4228128799) (lf 918828890037256236) (lf 4228128799) (lf 4228128799)) (node (lf 106115221553312) (lf 1130491476527284232) (lf 106115221553312) (lf 106115221553312)) (node (lf 1099008066820014244) (lf 1130514570432561222) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3285391) (lf 828755800930730020) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409392645) (lf 98965107179572) (lf 972886378143219782) (lf 1409392645)) (node (lf 1035923583015338118) (lf 900822185693216826) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291233317385788735498) (lf 1103512760522489876) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507124990128) (lf 6124985642184786214924) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1187975) (lf 123154362876000) (lf 1187975) (lf 1187975)) (node (lf 7449600047) (lf 8265060189303468556360) (lf 7449600047) (lf 7449600047)) (node (lf 5704933443) (lf 137999447556128) (lf 5704933443) (lf 5704933443)) (node (lf 3293449) (lf 7305604288900155785236) (lf 3293449) (lf 3293449))) (node (node (lf 10604437638) (lf 900805694495195164) (lf 10604437638) (lf 10604437638)) (node (lf 20804157478) (lf 125352379449428) (lf 20804157478) (lf 20804157478)) (node (lf 6510338127) (lf 1130514568956166192) (lf 6510338127) (lf 6510338127)) (node (lf 3547567) (lf 104463671820350) (lf 3547567) (lf 3547567))) (node (node (lf 1318945) (lf 1035922479409578028) (lf 1318945) (lf 1318945)) (node (lf 8338874188302428700867) (lf 1130512367248523272) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805189808295) (lf 134704670769240) (lf 135805189808295) (lf 135805189808295)) (node (lf 3506553) (lf 7969903257133114802212) (lf 3506553) (lf 3506553)))) (node (node (node (lf 319495) (lf 102262634921995) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 8855419042361449857082) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 138001461198910) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056419) (lf 972859992280072204) (lf 2056419) (lf 2056419))) (node (node (lf 2214731789) (lf 126452897874022) (lf 2214731789) (lf 2214731789)) (node (lf 11215908654132681342992) (lf 8412724213885960978504) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1540282755513466950) (lf 1103500666968145956) (lf 1540282755513466950) (lf 1540282755513466950)) (node (lf 3490077) (lf 101165002719252) (lf 3490077) (lf 3490077))) (node (node (lf 102815008792731) (lf 1008892085552283676) (lf 102815008792731) (lf 102815008792731)) (node (lf 1126004372998078618) (lf 1080983764853407834) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1585320401457315872) (lf 138003206307928) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3424597) (lf 999917874599149656) (lf 3424597) (lf 3424597))) (node (node (lf 1008894837821505680) (lf 864790091615698996) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 918844288368394372) (lf 1130491476795719692) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66528037642313) (lf 747680010642702344) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506559) (lf 7969849217236121141290) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 286727) (lf 837764092583575559) (lf 909834889216999492) (lf 286727)) (node (lf 1351717) (lf 1080962874132299828) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 137998105378828) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129856929895) (lf 747672311913824264) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1155085) (lf 1080976068271767563) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 900825486644019264) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 1130511268944838682) (lf 14966972615) (lf 14966972615)) (node (lf 3113076) (lf 7010555458514021908492) (lf 3113076) (lf 3113076))) (node (node (lf 12013707411) (lf 6862999529118679597084) (lf 12013707411) (lf 12013707411)) (node (lf 8855301943827497320592) (lf 981896876067078220) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6510288969) (lf 1103512761730449446) (lf 6510288969) (lf 6510288969)) (node (lf 3522861) (lf 891802896239738916) (lf 3522861) (lf 3522861))) (node (node (lf 1279039888305586188) (lf 864785692092792876) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1581121) (lf 138001460928574) (lf 1581121) (lf 1581121)) (node (lf 57731139264549) (lf 1130512371275055172) (lf 57731139264549) (lf 57731139264549)) (node (lf 3424613) (lf 999900282681540634) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1204363) (lf 98965375320116) (lf 7969885260326791331908) (lf 1204363)) (node (lf 15369281669) (lf 1080962874132480052) (lf 15369281669) (lf 15369281669)) (node (lf 14564270217) (lf 1103486372243030036) (lf 14564270217) (lf 14564270217)) (node (lf 131957436039342) (lf 7969885227341442498568) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 7526974222789667537028) (lf 8053751819) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1062944631225090188) (lf 1008911876761583680) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101141137) (lf 1103486373048336416) (lf 15101141137) (lf 15101141137)) (node (lf 3285391) (lf 101165137297428) (lf 3285391) (lf 3285391))) (node (node (lf 46732801122309) (lf 837755299711893532) (lf 46732801122309) (lf 46732801122309)) (node (lf 1387172460461588500) (lf 1035947767908483156) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122610245066907) (lf 138000118644778) (lf 122610245066907) (lf 122610245066907)) (node (lf 3359035) (lf 999895884366594096) (lf 3359035) (lf 3359035))) (node (node (lf 6375858207) (lf 1035922479140995116) (lf 6375858207) (lf 6375858207)) (node (lf 5033746499) (lf 1130494775062216712) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616103) (lf 134703462809670) (lf 61029942616103) (lf 61029942616103)) (node (lf 3441009) (lf 828759099465662500) (lf 3441009) (lf 3441009)))) (node (node (node (lf 9463472261) (lf 864793387331960843) (lf 8191327257303536304202) (lf 9463472261)) (node (lf 12416589991) (lf 900822188109135930) (lf 12416589991) (lf 12416589991)) (node (lf 927853687049044106) (lf 134700913049632) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 811059) (lf 7010429357724455305228) (lf 811059) (lf 811059))) (node (node (lf 1302667) (lf 123154631426144) (lf 1302667) (lf 1302667)) (node (lf 16040468655) (lf 918844283200045128) (lf 16040468655) (lf 16040468655)) (node (lf 6107586579) (lf 1130496975964553252) (lf 6107586579) (lf 6107586579)) (node (lf 3293453) (lf 828750302298767380) (lf 3293453) (lf 3293453))) (node (node (lf 5972959241) (lf 918820093004709916) (lf 5972959241) (lf 5972959241)) (node (lf 1531963) (lf 8053932116) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 1130525564072607792) (lf 778319) (lf 778319)) (node (lf 3211591) (lf 999906879482871876) (lf 3211591) (lf 3211591))) (node (node (lf 53330676293661) (lf 94566053920812) (lf 53330676293661) (lf 53330676293661)) (node (lf 55531042054213) (lf 1130522262853320712) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108012517094375590) (lf 138003608305758) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3375485) (lf 7969849215037097885734) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1368199) (lf 1035933476472012864) (lf 1368199) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 1008908579166224442) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886822541) (lf 138001998069830) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859763) (lf 7010456379322219577356) (lf 1859763) (lf 1859763))) (node (node (lf 3288604689) (lf 9060679786) (lf 3288604689) (lf 3288604689)) (node (lf 11216124835161333661712) (lf 1008916275747618888) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 5973385289) (lf 137999715991588) (lf 5973385289) (lf 5973385289)) (node (lf 3277089) (lf 7969885233938512265236) (lf 3277089) (lf 3277089))) (node (node (lf 120409073885339) (lf 8855464061865049227292) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564735) (lf 8855464099248444571744) (lf 1564735) (lf 1564735)) (node (lf 15101321377) (lf 16845832296) (lf 15101321377) (lf 15101321377)) (node (lf 3359063) (lf 1071978767172091998) (lf 3359063) (lf 3359063))) (node (node (lf 1008911880453062800) (lf 900818887158333492) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1026932878649892996) (lf 1103475376589717516) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 13282196226605860028488) (lf 882787999464062984) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 9060679691) (lf 7969885246033140170794) (lf 9060679691) (lf 9060679691))))) (node (node (node (node (lf 548883) (lf 981879286095626284) (lf 1071965575314260038) (lf 548883)) (node (lf 10773132750418740527108) (lf 981883681927544884) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729259986953) (lf 137998776827924) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584211047) (lf 7305703361494888349704) (lf 7584211047) (lf 7584211047))) (node (node (lf 42334217805837) (lf 112159515148364) (lf 42334217805837) (lf 42334217805837)) (node (lf 1351104630041640972) (lf 981890277923520576) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 15101190349) (lf 1130522264061280282) (lf 15101190349) (lf 15101190349)) (node (lf 7449862207) (lf 891813890684928012) (lf 7449862207) (lf 7449862207))) (node (node (lf 14161207443) (lf 8043591149838238384156) (lf 14161207443) (lf 14161207443)) (node (lf 483379) (lf 1008918473831350348) (lf 483379) (lf 483379)) (node (lf 1835225) (lf 134702523826218) (lf 1835225) (lf 1835225)) (node (lf 3260721) (lf 855775198732337190) (lf 3260721) (lf 3260721))) (node (node (lf 88521223348365) (lf 900814489111822380) (lf 88521223348365) (lf 88521223348365)) (node (lf 175926222913568) (lf 1103458883646619656) (lf 175926222913568) (lf 175926222913568)) (node (lf 13134604253569890156580) (lf 1130522266879852612) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3309929) (lf 855785095008075808) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1597587) (lf 1026919677798285323) (lf 972885278631592004) (lf 1597587)) (node (lf 125906229436549) (lf 7527136375461634375738) (lf 125906229436549) (lf 125906229436549)) (node (lf 58829174317131) (lf 1130512368053829652) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129856913457) (lf 8191327221019652587528) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 139271) (lf 1035947770123173978) (lf 139271) (lf 139271)) (node (lf 3288719399) (lf 1026926276210622528) (lf 3288719399) (lf 3288719399)) (node (lf 1008919579920498832) (lf 1103490771094913056) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 3482023) (lf 972859992816943124) (lf 3482023) (lf 3482023))) (node (node (lf 85771907383428) (lf 864776895999770652) (lf 85771907383428) (lf 85771907383428)) (node (lf 101716973625493) (lf 1026943867054456916) (lf 101716973625493) (lf 101716973625493)) (node (lf 1126021967331868826) (lf 138001058758704) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3506491) (lf 111063023665226) (lf 3506491) (lf 3506491))) (node (node (lf 14966595743) (lf 8486484153190006341676) (lf 14966595743) (lf 14966595743)) (node (lf 13624713411) (lf 1130500272620437512) (lf 13624713411) (lf 13624713411)) (node (lf 61029808136231) (lf 1103500669518282826) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359091) (lf 891813892295540772) (lf 3359091) (lf 3359091)))) (node (node (node (lf 10000375941) (lf 1008908580441292858) (lf 1071975465952804952) (lf 10000375941)) (node (lf 11879620745) (lf 981886979388637242) (lf 11879620745) (lf 11879620745)) (node (lf 42336231399437) (lf 134701315702822) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056437) (lf 7969660049559096819724) (lf 2056437) (lf 2056437))) (node (node (lf 1433735) (lf 1080989262411497483) (lf 1433735) (lf 1433735)) (node (lf 12819226791) (lf 109958277005384) (lf 12819226791) (lf 12819226791)) (node (lf 48933972369429) (lf 138001058660388) (lf 48933972369429) (lf 48933972369429)) (node (lf 3293455) (lf 7969714097152671875092) (lf 3293455) (lf 3293455))) (node (node (lf 50029725442067) (lf 1026906483659014172) (lf 50029725442067) (lf 50029725442067)) (node (lf 1414164371814629418) (lf 8855446081551400173658) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123160269373598) (lf 1130534360165761072) (lf 123160269373598) (lf 123160269373598)) (node (lf 3162443) (lf 972886381230227526) (lf 3162443) (lf 3162443))) (node (node (lf 106113677910173) (lf 837768493851426868) (lf 106113677910173) (lf 106113677910173)) (node (lf 97926681115941660810297348) (lf 137997836943368) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500755045) (lf 5460866824533992112136) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473789) (lf 7010555475006696325162) (lf 3473789) (lf 3473789)))) (node (node (node (lf 13490004101) (lf 105561169854475) (lf 13490004101) (lf 13490004101)) (node (lf 96218878664867) (lf 1035930175990972474) (lf 96218878664867) (lf 96218878664867)) (node (lf 6375989323) (lf 138003608682590) (lf 6375989323) (lf 6375989323)) (node (lf 991349) (lf 828750301761896460) (lf 991349) (lf 991349))) (node (node (lf 1187981) (lf 131949449314315) (lf 1187981) (lf 1187981)) (node (lf 16174686383) (lf 1026930674257133640) (lf 16174686383) (lf 16174686383)) (node (lf 8120967257) (lf 1103478676869480486) (lf 8120967257) (lf 8120967257)) (node (lf 3162407) (lf 8191327227616722354196) (lf 3162407) (lf 3162407))) (node (node (lf 8043492070650799079562) (lf 85769960898588) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 532543) (lf 1080987063925211232) (lf 532543) (lf 532543)) (node (lf 6913040483) (lf 1130511271360757822) (lf 6913040483) (lf 6913040483)) (node (lf 3359067) (lf 6493974574551758274586) (lf 3359067) (lf 3359067))) (node (node (lf 2886000675) (lf 8855337974269622157364) (lf 2886000675) (lf 2886000675)) (node (lf 6912860231) (lf 101164465954828) (lf 6912860231) (lf 6912860231)) (node (lf 1630363545429098570) (lf 999881589775908872) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 837755301926486044) (lf 855785096081817648) (lf 837755301926486044) (lf 837755301926486044))))) (node (node (node (node (lf 1138821) (lf 94567060668460) (lf 1071975470918910040) (lf 1138821)) (node (lf 15369281699) (lf 1008905279691817012) (lf 15369281699) (lf 15369281699)) (node (lf 57730333745161) (lf 1103472078591655956) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449960527) (lf 972878683709308936) (lf 7449960527) (lf 7449960527))) (node (node (lf 95118293082253) (lf 123154362794068) (lf 95118293082253) (lf 95118293082253)) (node (lf 95119232770189) (lf 1080969471202066496) (lf 95119232770189) (lf 95119232770189)) (node (lf 16175079631) (lf 1130534358689366042) (lf 16175079631) (lf 16175079631)) (node (lf 210014103650366) (lf 7969885229540465754124) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1220629) (lf 810733701947621404) (lf 1220629) (lf 1220629)) (node (lf 12550824099) (lf 8855464088253328293964) (lf 12550824099) (lf 12550824099)) (node (lf 1794139) (lf 1130511270018580522) (lf 1794139) (lf 1794139)) (node (lf 3424565) (lf 855777397755592746) (lf 3424565) (lf 3424565))) (node (node (lf 86321998758028) (lf 918828887621337132) (lf 86321998758028) (lf 86321998758028)) (node (lf 106115288670369) (lf 134700241846280) (lf 106115288670369) (lf 106115288670369)) (node (lf 1099008066820260036) (lf 138001863475268) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3441003) (lf 8781541979780278698016) (lf 3441003) (lf 3441003)))) (node (node (node (lf 872488965) (lf 98963160465419) (lf 8191264204709729747014) (lf 872488965)) (node (lf 6912598055) (lf 8486367067296275890234) (lf 6912598055) (lf 6912598055)) (node (lf 58829979607107) (lf 1103503964429336596) (lf 58829979607107) (lf 58829979607107)) (node (lf 202317723664432) (lf 675621317361434636) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 647199) (lf 119854821228551) (lf 647199) (lf 647199)) (node (lf 4228243499) (lf 1080969471202246720) (lf 4228243499) (lf 4228243499)) (node (lf 1080987069563076752) (lf 1103500666699710496) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 3178761) (lf 6272586620770541846548) (lf 3178761) (lf 3178761))) (node (node (lf 98966516703364) (lf 864776898415689756) (lf 98966516703364) (lf 98966516703364)) (node (lf 1098979476296204436) (lf 123153356161108) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1826911) (lf 1130511270421233712) (lf 1826911) (lf 1826911)) (node (lf 3408193) (lf 130854232965230) (lf 3408193) (lf 3408193))) (node (node (lf 12819095703) (lf 1008900882584829996) (lf 12819095703) (lf 12819095703)) (node (lf 14161600707) (lf 1130507969201946632) (lf 14161600707) (lf 14161600707)) (node (lf 127008828350631) (lf 138002266128458) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375481) (lf 855774096133701668) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221666949) (lf 102263641948218) (lf 13221666949) (lf 13221666949)) (node (lf 96768164659336) (lf 102262635135034) (lf 96768164659336) (lf 96768164659336)) (node (lf 182524098150412) (lf 138000521674800) (lf 182524098150412) (lf 182524098150412)) (node (lf 2056439) (lf 693636815382593548) (lf 2056439) (lf 2056439))) (node (node (lf 1695919) (lf 125353654681700) (lf 1695919) (lf 1695919)) (node (lf 1450033) (lf 8486484168583169130568) (lf 1450033) (lf 1450033)) (node (lf 12544308436063486623764) (lf 1103490771363348516) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3195163) (lf 7969759133148945661972) (lf 3195163) (lf 3195163))) (node (node (lf 85232590831888008332066826) (lf 85769960718364) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911276715) (lf 1026940569861783642) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843297) (lf 138001998348358) (lf 1843297) (lf 1843297)) (node (lf 3457357) (lf 972888580253483082) (lf 3457357) (lf 3457357))) (node (node (lf 123705863938193) (lf 864790090139303988) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907840344261) (lf 134700241879052) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500755017) (lf 7305577260705321746440) (lf 66527500755017) (lf 66527500755017)) (node (lf 3383707) (lf 891813892698193962) (lf 3383707) (lf 3383707)))) (node (node (node (lf 106507) (lf 1026930675263766600) (lf 106507) (lf 106507)) (node (lf 6862972516324592599178) (lf 102262635315258) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449862223) (lf 1130491477735243802) (lf 7449862223) (lf 7449862223)) (node (lf 2007269) (lf 7010501415318493364236) (lf 2007269) (lf 2007269))) (node (node (lf 1319057) (lf 7527046286976412385308) (lf 1319057) (lf 1319057)) (node (lf 16174686381) (lf 109959216709704) (lf 16174686381) (lf 16174686381)) (node (lf 991321) (lf 1130511269750145062) (lf 991321) (lf 991321)) (node (lf 3326247) (lf 747685509140365344) (lf 3326247) (lf 3326247))) (node (node (lf 1286173) (lf 8412526040109193527340) (lf 1286173) (lf 1286173)) (node (lf 106115691405487) (lf 125352379498596) (lf 106115691405487) (lf 106115691405487)) (node (lf 7181459491) (lf 1103503967247908926) (lf 7181459491) (lf 7181459491)) (node (lf 3490139) (lf 6272631660065350516762) (lf 3490139) (lf 3490139))) (node (node (lf 11208532131) (lf 8486421107193269551156) (lf 11208532131) (lf 11208532131)) (node (lf 127007486173379) (lf 1130511268005314572) (lf 127007486173379) (lf 127007486173379)) (node (lf 16175177957) (lf 7969714090555602108424) (lf 16175177957) (lf 16175177957)) (node (lf 1008892087498440732) (lf 7969885249331675054128) (lf 1008892087498440732) (lf 1008892087498440732)))))) (node (node (node (node (node (lf 155653) (lf 85769960259595) (lf 972881985465417790) (lf 155653)) (node (lf 12013887651) (lf 1008905279020630068) (lf 12013887651) (lf 12013887651)) (node (lf 1035941177349128326) (lf 1103500665357533196) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906480301) (lf 7231871349203642138632) (lf 15906480301) (lf 15906480301))) (node (node (lf 1269899) (lf 1008918475777507404) (lf 1269899) (lf 1269899)) (node (lf 1417261) (lf 8412616123096857378880) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 138001058578458) (lf 13893198023) (lf 13893198023)) (node (lf 206716307144792) (lf 7453250294686092181516) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 5570256915) (lf 774704904928591900) (lf 5570256915) (lf 5570256915)) (node (lf 16174817457) (lf 112157300260940) (lf 16174817457) (lf 16174817457)) (node (lf 5973385289) (lf 1130525563401519142) (lf 5973385289) (lf 5973385289)) (node (lf 3309867) (lf 87970997403680) (lf 3309867) (lf 3309867))) (node (node (lf 1279039888305635348) (lf 8043618180232095678508) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 864796144299262110) (lf 131949449314410) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15504007331) (lf 1103512763341062206) (lf 15504007331) (lf 15504007331)) (node (lf 3514795) (lf 855785094605422618) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204359) (lf 918833285130780683) (lf 972881980096708670) (lf 1204359)) (node (lf 15369347237) (lf 1026919679140855860) (lf 15369347237) (lf 15369347237)) (node (lf 119310502125705) (lf 1130500273425743892) (lf 119310502125705) (lf 119310502125705)) (node (lf 131957436235982) (lf 8191237149027105013768) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 112711552835717) (lf 9329000532) (lf 112711552835717) (lf 112711552835717)) (node (lf 792728653582860428) (lf 8855419045659984740416) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15101173905) (lf 1130500274231050272) (lf 15101173905) (lf 15101173905)) (node (lf 3227907) (lf 720658413683736596) (lf 3227907) (lf 3227907))) (node (node (lf 5704425477) (lf 7527109337371195686940) (lf 5704425477) (lf 5704425477)) (node (lf 1387172460461703204) (lf 1080976068808933452) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1558297154224275482) (lf 1130522265135022122) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3408183) (lf 891809493309505584) (lf 3408183) (lf 3408183))) (node (node (lf 6375612447) (lf 981879282807242796) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 1103472077786349576) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 1103500669249847366) (lf 1892455) (lf 1892455)) (node (lf 3342703) (lf 7010528450110397169700) (lf 3342703) (lf 3342703)))) (node (node (node (lf 2483134469) (lf 98964099989515) (lf 999907975907491910) (lf 2483134469)) (node (lf 11879637157) (lf 8043681238323460374586) (lf 11879637157) (lf 11879637157)) (node (lf 120410416455883) (lf 1130534358286712852) (lf 120410416455883) (lf 120410416455883)) (node (lf 958563) (lf 6272559594774731063308) (lf 958563) (lf 958563))) (node (node (lf 1302673) (lf 123153356161031) (lf 1302673) (lf 1302673)) (node (lf 11879702699) (lf 8412634141893413404744) (lf 11879702699) (lf 11879702699)) (node (lf 5704933395) (lf 1130534359092019232) (lf 5704933395) (lf 5704933395)) (node (lf 3178765) (lf 7453178241490100633620) (lf 3178765) (lf 3178765))) (node (node (lf 2214764553) (lf 8855337961075482624028) (lf 2214764553) (lf 2214764553)) (node (lf 20804255782) (lf 1080990361923141716) (lf 20804255782) (lf 20804255782)) (node (lf 6510338079) (lf 1103500667773452336) (lf 6510338079) (lf 6510338079)) (node (lf 3178821) (lf 891820488425783364) (lf 3178821) (lf 3178821))) (node (node (lf 4362346527) (lf 8855473077860397006892) (lf 4362346527) (lf 4362346527)) (node (lf 1613893) (lf 1103492968507588616) (lf 1613893) (lf 1613893)) (node (lf 1108016365720846534) (lf 1103512765085892696) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3539321) (lf 8781623046772594769956) (lf 3539321) (lf 3539321)))) (node (node (node (lf 581639) (lf 102263910498362) (lf 581639) (lf 581639)) (node (lf 58827831877675) (lf 981886981401952314) (lf 58827831877675) (lf 58827831877675)) (node (lf 15906480325) (lf 134703328968772) (lf 15906480325) (lf 15906480325)) (node (lf 2056403) (lf 6051225687487578062860) (lf 2056403) (lf 2056403))) (node (node (lf 3288473613) (lf 126453166309478) (lf 3288473613) (lf 3288473613)) (node (lf 11216124826914795126800) (lf 8486511190180933402696) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 188022797303890) (lf 1103503965503078436) (lf 188022797303890) (lf 188022797303890)) (node (lf 3522845) (lf 7969849205141493235732) (lf 3522845) (lf 3522845))) (node (node (lf 120407194837147) (lf 1008892086491807772) (lf 120407194837147) (lf 120407194837147)) (node (lf 1126004372998013082) (lf 119854821359706) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 193520556769312) (lf 134705074077790) (lf 193520556769312) (lf 193520556769312)) (node (lf 3473749) (lf 118757322981464) (lf 3473749) (lf 3473749))) (node (node (lf 1008911880453079196) (lf 8855301945472603127860) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8412634141899923931268) (lf 1103472078054785036) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282160193960349040712) (lf 792716006916489224) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3539327) (lf 855777394668585002) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 286731) (lf 837764098019508268) (lf 972885284000301124) (lf 286731)) (node (lf 29140078338083) (lf 98964100251700) (lf 29140078338083) (lf 29140078338083)) (node (lf 40136939708425) (lf 1103512759985618956) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584211051) (lf 8781397851398063046664) (lf 7584211051) (lf 7584211051))) (node (node (lf 42333143965709) (lf 1080976070084001868) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941055082509) (lf 918839882737614912) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 1130512368456482842) (lf 16040714439) (lf 16040714439)) (node (lf 2056429) (lf 7969786150348663422988) (lf 2056429) (lf 2056429))) (node (node (lf 14161191059) (lf 7379508363183486566428) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 8855419052257054507084) (lf 1466419) (lf 1466419)) (node (lf 8120967257) (lf 1130534359494672422) (lf 8120967257) (lf 8120967257)) (node (lf 3178801) (lf 909817294749253668) (lf 3178801) (lf 3178801))) (node (node (lf 88521223397525) (lf 8412580083304722071596) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356162593) (lf 138002266234954) (lf 35738356162593) (lf 35738356162593)) (node (lf 57731139018789) (lf 1103492972534120516) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457381) (lf 8781541976481743814682) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1335435) (lf 981883680853491723) (lf 891820485338775620) (lf 1335435)) (node (lf 99517413499013) (lf 98964100431924) (lf 99517413499013) (lf 99517413499013)) (node (lf 972888033719779464) (lf 1130507970007253012) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1080995317645164718) (lf 8191246156226359771144) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 7527046280383705464964) (lf 9329115220) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062946280693858444) (lf 1008911877701107776) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16174882961) (lf 1130507970812559392) (lf 16174882961) (lf 16174882961)) (node (lf 3318163) (lf 855766402505097236) (lf 3318163) (lf 3318163))) (node (node (lf 99516339626131) (lf 8855274910680699322396) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973740197) (lf 119853881704532) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610245001371) (lf 1103512761998884906) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391803) (lf 104465953898558) (lf 3391803) (lf 3391803))) (node (node (lf 10805829787) (lf 94565114216492) (lf 10805829787) (lf 10805829787)) (node (lf 5570650179) (lf 1103475376321282056) (lf 5570650179) (lf 5570650179)) (node (lf 57731273252903) (lf 138001997692998) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457393) (lf 7010555471708161441828) (lf 3457393) (lf 3457393)))) (node (node (node (lf 10000343173) (lf 102263910203450) (lf 8781623067663315697738) (lf 10000343173)) (node (lf 11879637129) (lf 8043699252721969889338) (lf 11879637129) (lf 11879637129)) (node (lf 981897982156300426) (lf 137999447932960) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 679987) (lf 7231790286609372577804) (lf 679987) (lf 679987))) (node (node (lf 1433739) (lf 1035953267681312868) (lf 1433739) (lf 1433739)) (node (lf 11745452199) (lf 981894675970031688) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 1103478676735262756) (lf 14698569923) (lf 14698569923)) (node (lf 3162383) (lf 7010483405318030360596) (lf 3162383) (lf 3162383))) (node (node (lf 153937533730836) (lf 918820093944234012) (lf 153937533730836) (lf 153937533730836)) (node (lf 34638576115739) (lf 131949449314388) (lf 34638576115739) (lf 34638576115739)) (node (lf 123710025195727) (lf 134701986414640) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227975) (lf 107762206703684) (lf 3227975) (lf 3227975))) (node (node (lf 4362346513) (lf 1080958476622889004) (lf 4362346513) (lf 4362346513)) (node (lf 55531042086981) (lf 1103503963624030216) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108016365720617126) (lf 1130534363252768862) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3391869) (lf 7453376409769309945894) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1630343) (lf 1080969471201902599) (lf 1630343) (lf 1630343)) (node (lf 90068884478223274941366282) (lf 1026922976736215098) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062962225558880396) (lf 134703731621962) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1728691) (lf 7453178237092054122508) (lf 1728691) (lf 1728691))) (node (node (lf 9731940489) (lf 8053932043) (lf 9731940489) (lf 9731940489)) (node (lf 11879702701) (lf 8486529204579442917448) (lf 11879702701) (lf 11879702701)) (node (lf 8120901717) (lf 1103512761596231716) (lf 8120901717) (lf 8120901717)) (node (lf 3178789) (lf 8191246162823429537812) (lf 3178789) (lf 3178789))) (node (node (lf 120409073901723) (lf 1026906485001322524) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362592315) (lf 1026943868396666976) (lf 4362592315) (lf 4362592315)) (node (lf 15101272225) (lf 134706147819630) (lf 15101272225) (lf 15101272225)) (node (lf 3408215) (lf 130851950936168) (lf 3408215) (lf 3408215))) (node (node (lf 1335331) (lf 8265042163909842763828) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 1130496974353940492) (lf 1630279) (lf 1630279)) (node (lf 61030076801099) (lf 891795198718820360) (lf 61030076801099) (lf 61030076801099)) (node (lf 774704907143184412) (lf 8781541985277836836906) (lf 774704907143184412) (lf 774704907143184412))))) (node (node (node (node (lf 548899) (lf 1026915282369413164) (lf 972888582535184458) (lf 548899)) (node (lf 10773348923200854310916) (lf 8855419039062914973748) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57730333745221) (lf 1130488178797658132) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584211023) (lf 855785093397463048) (lf 7584211023) (lf 7584211023))) (node (node (lf 80999653353768227677749252) (lf 119855827861588) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 1008911876090396736) (lf 97318390292645) (lf 97318390292645)) (node (lf 16174932173) (lf 1130525562596212762) (lf 16174932173) (lf 16174932173)) (node (lf 25636487262) (lf 972878683977744396) (lf 25636487262) (lf 25636487262))) (node (node (lf 12013756563) (lf 8264952078723155656732) (lf 12013756563) (lf 12013756563)) (node (lf 12550840499) (lf 1008918474770874444) (lf 12550840499) (lf 12550840499)) (node (lf 1777864) (lf 138001058709546) (lf 1777864) (lf 1777864)) (node (lf 3309873) (lf 909818394260881446) (lf 3309873) (lf 3309873))) (node (node (lf 720662262378037388) (lf 8043681230626878980140) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691389105) (lf 1130480481410842632) (lf 106115691389105) (lf 106115691389105)) (node (lf 13134604255219358924836) (lf 1103503967650562116) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3342697) (lf 7969849211738563002400) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1597603) (lf 1026919680415924276) (lf 8781623064364780814404) (lf 1597603)) (node (lf 8412526040113556504708) (lf 864793388674187322) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 50032947060803) (lf 1103492969312894996) (lf 50032947060803) (lf 50032947060803)) (node (lf 202317723713640) (lf 972852293282758664) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 385041) (lf 1035947770391609434) (lf 385041) (lf 385041)) (node (lf 4228259887) (lf 1035933474525855808) (lf 4228259887) (lf 4228259887)) (node (lf 1080977173958426768) (lf 1130512368859136032) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 3514795) (lf 82473305047060) (lf 3514795) (lf 3514795))) (node (node (lf 98966516703378) (lf 8043645193033766928412) (lf 98966516703378) (lf 98966516703378)) (node (lf 1098979476296319140) (lf 1035951066443415636) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1126021967331803290) (lf 1103486374122078256) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3522875) (lf 118759605059672) (lf 3522875) (lf 3522875))) (node (node (lf 10671579287) (lf 981879283881033772) (lf 10671579287) (lf 10671579287)) (node (lf 14161584323) (lf 134702523547656) (lf 14161584323) (lf 14161584323)) (node (lf 13208364209916567371846) (lf 1130522267282505802) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 3391859) (lf 7305766427282834440228) (lf 3391859) (lf 3391859)))) (node (node (node (lf 11074117765) (lf 1026922978950807610) (lf 11074117765) (lf 11074117765)) (node (lf 12416491657) (lf 1008908577555513402) (lf 12416491657) (lf 12416491657)) (node (lf 182524098199620) (lf 137999850586150) (lf 182524098199620) (lf 182524098199620)) (node (lf 2007267) (lf 8191020978444014092300) (lf 2007267) (lf 2007267))) (node (node (lf 1695879) (lf 1080989264223535204) (lf 1695879) (lf 1695879)) (node (lf 16040452263) (lf 1080973869248577608) (lf 16040452263) (lf 16040452263)) (node (lf 46734814781461) (lf 1103486373316771876) (lf 46734814781461) (lf 46734814781461)) (node (lf 3408153) (lf 8191075026037589147668) (lf 3408153) (lf 3408153))) (node (node (lf 50031738724379) (lf 1035913683047972892) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414164371814629402) (lf 1008926171352268890) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1008928926708908190) (lf 138001461477438) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195211) (lf 999907978994499654) (lf 3195211) (lf 3195211))) (node (node (lf 123705863954589) (lf 837768494790950964) (lf 123705863954589) (lf 123705863954589)) (node (lf 112713432342723) (lf 1103512759717183496) (lf 112713432342723) (lf 112713432342723)) (node (lf 57731273498697) (lf 675616919046422536) (lf 57731273498697) (lf 57731273498697)) (node (lf 3506557) (lf 7969786166841337839658) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13490069641) (lf 105562445381696) (lf 13490069641) (lf 13490069641)) (node (lf 102816082665643) (lf 8855473085556978401338) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449731147) (lf 16442900584) (lf 7449731147) (lf 7449731147)) (node (lf 958565) (lf 7010483400919983849484) (lf 958565) (lf 958565))) (node (node (lf 10805715081) (lf 131950724448368) (lf 10805715081) (lf 10805715081)) (node (lf 132504104607919) (lf 8855473093253559795784) (lf 132504104607919) (lf 132504104607919)) (node (lf 794713) (lf 1130500274633703462) (lf 794713) (lf 794713)) (node (lf 3211559) (lf 972858890352525332) (lf 3211559) (lf 3211559))) (node (node (lf 8043618172539944263818) (lf 1080949680529866780) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4228341807) (lf 8855473108646722584676) (lf 4228341807) (lf 4228341807)) (node (lf 7181475939) (lf 1130512370872401982) (lf 7181475939) (lf 7181475939)) (node (lf 3391835) (lf 828750302701420570) (lf 3391835) (lf 3391835))) (node (node (lf 3422871587) (lf 900818889574252596) (lf 3422871587) (lf 3422871587)) (node (lf 98531217785703672605851654) (lf 134702523580428) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1630363545429098538) (lf 82472499740680) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 85770967351324) (lf 891813893100847152) (lf 85770967351324) (lf 85770967351324))))) (node (node (node (node (lf 1204357) (lf 94566053412875) (lf 130854232637544) (lf 1204357)) (node (lf 125905692565667) (lf 1008905280631341108) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490512069) (lf 1130493676355878932) (lf 13490512069) (lf 13490512069)) (node (lf 7449960495) (lf 101164197412872) (lf 7449960495) (lf 7449960495))) (node (node (lf 112710479126669) (lf 123151745449995) (lf 112710479126669) (lf 112710479126669)) (node (lf 130303739125901) (lf 105561170018368) (lf 130303739125901) (lf 130303739125901)) (node (lf 15101173961) (lf 1130493677161185312) (lf 15101173961) (lf 15101173961)) (node (lf 3162371) (lf 8781541968785162420236) (lf 3162371) (lf 3162371))) (node (node (lf 5704425491) (lf 8855247889082935050268) (lf 5704425491) (lf 5704425491)) (node (lf 12550824083) (lf 1026932873280389196) (lf 12550824083) (lf 12550824083)) (node (lf 52232909905947) (lf 1103490771766001706) (lf 52232909905947) (lf 52232909905947)) (node (lf 3473717) (lf 891806194774622250) (lf 3473717) (lf 3473717))) (node (node (lf 87971467526284) (lf 8265060173910305767468) (lf 87971467526284) (lf 87971467526284)) (node (lf 106115624272048) (lf 137998776729608) (lf 106115624272048) (lf 106115624272048)) (node (lf 1099008066820260004) (lf 1103512763743715396) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3457387) (lf 7969903254934091546656) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1409359877) (lf 98965375500340) (lf 909835983359918150) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 864793390150582330) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99739700883462732043010058) (lf 1130525562193559572) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194349) (lf 5682263784414951669772) (lf 16175194349) (lf 16175194349))) (node (node (lf 647215) (lf 119855828107354) (lf 647215) (lf 647215)) (node (lf 7449468971) (lf 105561170198592) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 1103503965234642976) (lf 1728595) (lf 1728595)) (node (lf 3211529) (lf 6493947549655459119124) (lf 3211529) (lf 3211529))) (node (node (lf 86871553228934) (lf 900805693018800156) (lf 86871553228934) (lf 86871553228934)) (node (lf 4228276263) (lf 1035953265466703956) (lf 4228276263) (lf 4228276263)) (node (lf 6510338139) (lf 1103490772168654896) (lf 6510338139) (lf 6510338139)) (node (lf 3440961) (lf 891817189890900030) (lf 3440961) (lf 3440961))) (node (node (lf 14966579351) (lf 8486529189186280128556) (lf 14966579351) (lf 14966579351)) (node (lf 15235342531) (lf 1103489669972656136) (lf 15235342531) (lf 15235342531)) (node (lf 135805726941383) (lf 1103512764146368586) (lf 135805726941383) (lf 135805726941383)) (node (lf 3408249) (lf 8781505953182282924068) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13221798021) (lf 102261695397899) (lf 13221798021) (lf 13221798021)) (node (lf 101166211170440) (lf 8412697184591615311930) (lf 101166211170440) (lf 101166211170440)) (node (lf 13758980293) (lf 16443179158) (lf 13758980293) (lf 13758980293)) (node (lf 2023651) (lf 101165137231884) (lf 2023651) (lf 2023651))) (node (node (lf 7600842271574581133446) (lf 126452897759334) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62126769446957) (lf 981894677043822664) (lf 62126769446957) (lf 62126769446957)) (node (lf 12544308434414017740820) (lf 1130512369127571492) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3244315) (lf 7010555462912068419604) (lf 3244315) (lf 3244315))) (node (node (lf 85232590957989897477251082) (lf 8412697168098940895260) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015911276699) (lf 1035947768177016922) (lf 105015911276699) (lf 105015911276699)) (node (lf 193520556818520) (lf 134703731900490) (lf 193520556818520) (lf 193520556818520)) (node (lf 3490125) (lf 999910178017755210) (lf 3490125) (lf 3490125))) (node (node (lf 123708011454621) (lf 8043645206227906461748) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907571875973) (lf 137998776762380) (lf 125907571875973) (lf 125907571875973)) (node (lf 66528037642341) (lf 693636815114158088) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408255) (lf 972878685991010346) (lf 3408255) (lf 3408255)))) (node (node (node (lf 221195) (lf 1035937874518523976) (lf 221195) (lf 221195)) (node (lf 783720904639398026) (lf 1080966173204283450) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1695947) (lf 1130493676758532122) (lf 1695947) (lf 1695947)) (node (lf 2007221) (lf 7969732107153134878732) (lf 2007221) (lf 2007221))) (node (node (lf 1450129) (lf 774704903452196892) (lf 1450129) (lf 1450129)) (node (lf 106114751766673) (lf 1080973869785677896) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287332425) (lf 1103490771497566246) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162411) (lf 101165808402464) (lf 3162411) (lf 3162411))) (node (node (lf 18143888236565) (lf 810742498040643628) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691405471) (lf 1080989262948466788) (lf 106115691405471) (lf 106115691405471)) (node (lf 15504023779) (lf 1130525565012131902) (lf 15504023779) (lf 15504023779)) (node (lf 3318163) (lf 6493992588950267789338) (lf 3318163) (lf 3318163))) (node (node (lf 11476967587) (lf 918833287144243252) (lf 11476967587) (lf 11476967587)) (node (lf 927851487757353094) (lf 1103490769752735756) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16175177933) (lf 720650714149552136) (lf 16175177933) (lf 16175177933)) (node (lf 1026906486007955484) (lf 8781541988576371720240) (lf 1026906486007955484) (lf 1026906486007955484)))))) (node (node (node (node (node (lf 286725) (lf 85771236081692) (lf 999903583229689918) (lf 286725)) (node (lf 15235113123) (lf 1026919677798547508) (lf 15235113123) (lf 15235113123)) (node (lf 1646665) (lf 1130525561656688652) (lf 1646665) (lf 1646665)) (node (lf 1080994217999302828) (lf 7305658325498614562824) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1400971) (lf 1026932871938015243) (lf 1400971) (lf 1400971)) (node (lf 26941055131685) (lf 900825485704495168) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 1130507970409906202) (lf 14966972619) (lf 14966972619)) (node (lf 2056411) (lf 7969759128750899150860) (lf 2056411) (lf 2056411))) (node (node (lf 10134659219) (lf 8855211860285916020764) (lf 10134659219) (lf 10134659219)) (node (lf 16174686353) (lf 1080976068271833164) (lf 16174686353) (lf 16174686353)) (node (lf 8120901717) (lf 134701315325990) (lf 8120901717) (lf 8120901717)) (node (lf 3375405) (lf 1071944682311630880) (lf 3375405) (lf 3375405))) (node (node (lf 1279039888305635340) (lf 837764095804915756) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 105565935485086) (lf 16845553781) (lf 105565935485086) (lf 105565935485086)) (node (lf 1035953273856082082) (lf 1130534361105285182) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3375461) (lf 882806692369694746) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1335431) (lf 98965106884660) (lf 8781623061066245931070) (lf 1335431)) (node (lf 12148056197) (lf 8855473082258443518004) (lf 12148056197) (lf 12148056197)) (node (lf 14564270277) (lf 134702523645972) (lf 14564270277) (lf 14564270277)) (node (lf 131957436235950) (lf 882780300735184904) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 112711552966797) (lf 131950724382804) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062946280693907620) (lf 981890279936835648) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16174915729) (lf 134702523744288) (lf 16174915729) (lf 16174915729)) (node (lf 3252619) (lf 738672812193251348) (lf 3252619) (lf 3252619))) (node (node (lf 5704687637) (lf 8043618171436002656284) (lf 5704687637) (lf 5704687637)) (node (lf 1387172460461703188) (lf 1008926169741606996) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1558297154224209946) (lf 1130525563669954602) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3424567) (lf 909823891819020336) (lf 3424567) (lf 3424567))) (node (node (lf 4228112411) (lf 1008900880974118956) (lf 4228112411) (lf 4228112411)) (node (lf 4765294659) (lf 1130493675550572552) (lf 4765294659) (lf 4765294659)) (node (lf 57731273482279) (lf 1130522267014070342) (lf 57731273482279) (lf 57731273482279)) (node (lf 3375473) (lf 7969759141945038684196) (lf 3375473) (lf 3375473)))) (node (node (node (lf 4630618117) (lf 98965375615028) (lf 8781650087062056714310) (lf 4630618117)) (node (lf 12416508069) (lf 8265042167208377647162) (lf 12416508069) (lf 12416508069)) (node (lf 120410282221763) (lf 134700510396442) (lf 120410282221763) (lf 120410282221763)) (node (lf 958547) (lf 6493920523659648335884) (lf 958547) (lf 958547))) (node (node (lf 1433745) (lf 123154362990688) (lf 1433745) (lf 1433745)) (node (lf 11879702695) (lf 8486421118188385828936) (lf 11879702695) (lf 11879702695)) (node (lf 745555) (lf 1130494776941264932) (lf 745555) (lf 745555)) (node (lf 3195149) (lf 6125039689778361270292) (lf 3195149) (lf 3195149))) (node (node (lf 5972959253) (lf 900805695434719260) (lf 5972959253) (lf 5972959253)) (node (lf 12953526453) (lf 126451891093588) (lf 12953526453) (lf 12953526453)) (node (lf 778331) (lf 1130522265537675312) (lf 778331) (lf 778331)) (node (lf 3195205) (lf 909834886935298116) (lf 3195205) (lf 3195205))) (node (node (lf 4362346525) (lf 1035922480349102124) (lf 4362346525) (lf 4362346525)) (node (lf 46734412161093) (lf 1130514566271811592) (lf 46734412161093) (lf 46734412161093)) (node (lf 1108016365720846502) (lf 1130534362850115672) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3187075) (lf 855785095410728998) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122439) (lf 900825487650652224) (lf 1122439) (lf 1122439)) (node (lf 58827831894059) (lf 8412724206189379584058) (lf 58827831894059) (lf 58827831894059)) (node (lf 13758931085) (lf 138001863852100) (lf 13758931085) (lf 13758931085)) (node (lf 2056371) (lf 6272586616372495335436) (lf 2056371) (lf 2056371))) (node (node (lf 2214731785) (lf 131950455947370) (lf 2214731785) (lf 2214731785)) (node (lf 91882494649641645491191824) (lf 1008916274808094792) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1777753) (lf 1130525563267301412) (lf 1777753) (lf 1777753)) (node (lf 3178785) (lf 8191237155624174780436) (lf 3178785) (lf 3178785))) (node (node (lf 102814874558611) (lf 8486529180390187106332) (lf 102814874558611) (lf 102814874558611)) (node (lf 1126002723126591642) (lf 1080983765390327898) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101321433) (lf 138003608961118) (lf 15101321433) (lf 15101321433)) (node (lf 3490133) (lf 1071975468637208664) (lf 3490133) (lf 3490133))) (node (node (lf 8265006124671624773776) (lf 864790092555223092) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1026930679425286276) (lf 1130493675819008012) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282196222757368004680) (lf 101165137199112) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 123154362793995) (lf 8781505956480817807402) (lf 123154362793995) (lf 123154362793995))))) (node (node (node (node (lf 548875) (lf 94567328809004) (lf 999906881764573252) (lf 548875)) (node (lf 29140078338053) (lf 8265123228703135580212) (lf 29140078338053) (lf 29140078338053)) (node (lf 57730333745223) (lf 1130534357749841932) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129856929871) (lf 7305676339897124077576) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 42334217707533) (lf 112159246712908) (lf 42334217707533) (lf 42334217707533)) (node (lf 1351106279510458404) (lf 8412634137495366893632) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16040845519) (lf 1103492969715548186) (lf 16040845519) (lf 16040845519)) (node (lf 2007277) (lf 792710507210866700) (lf 2007277) (lf 2007277))) (node (node (lf 10403111059) (lf 7527082315773431414812) (lf 10403111059) (lf 10403111059)) (node (lf 434227) (lf 981896877006602316) (lf 434227) (lf 434227)) (node (lf 8120901705) (lf 1103478677137915946) (lf 8120901705) (lf 8120901705)) (node (lf 3211569) (lf 972867689532555300) (lf 3211569) (lf 3211569))) (node (node (lf 88521223397517) (lf 864785693569187884) (lf 88521223397517) (lf 88521223397517)) (node (lf 175926223028272) (lf 138003608412254) (lf 175926223028272) (lf 175926223028272)) (node (lf 13134604255219359170628) (lf 1130514570298343492) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3506533) (lf 828753601639006240) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597579) (lf 1008905281637974068) (lf 8781541999571487998020) (lf 1597579)) (node (lf 125906229502117) (lf 1080962874669400116) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663051) (lf 1103489670777962516) (lf 1663051) (lf 1663051)) (node (lf 131407076245678) (lf 891787499989942280) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7527046286980976582794) (lf 1008926172358901850) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1433647) (lf 1026926275271098432) (lf 1433647) (lf 1433647)) (node (lf 16175079569) (lf 1103489671583268896) (lf 16175079569) (lf 16175079569)) (node (lf 3416479) (lf 882788000269369364) (lf 3416479) (lf 3416479))) (node (node (lf 99516339626117) (lf 837755300651417628) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973740181) (lf 1080983764853276756) (lf 101716973740181) (lf 101716973740181)) (node (lf 120410684874907) (lf 1130534359763107882) (lf 120410684874907) (lf 120410684874907)) (node (lf 3440955) (lf 107764488781892) (lf 3440955) (lf 3440955))) (node (node (lf 10805829783) (lf 94566053740588) (lf 10805829783) (lf 10805829783)) (node (lf 6644392003) (lf 1130496974085505032) (lf 6644392003) (lf 6644392003)) (node (lf 61029808365607) (lf 1103512763877933126) (lf 61029808365607) (lf 61029808365607)) (node (lf 3482023) (lf 7969786163542802956324) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074084997) (lf 981886982408585274) (lf 1071967769371410506) (lf 11074084997)) (node (lf 12416508041) (lf 918836585679126586) (lf 12416508041) (lf 12416508041)) (node (lf 981897982089117834) (lf 134701181485092) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1666395640378834994) (lf 7305577262904345001996) (lf 1666395640378834994) (lf 1666395640378834994))) (node (node (lf 1695883) (lf 125351439925259) (lf 1695883) (lf 1695883)) (node (lf 12819226795) (lf 1008916274136907848) (lf 12819226795) (lf 12819226795)) (node (lf 14698569875) (lf 1130500274499485732) (lf 14698569875) (lf 14698569875)) (node (lf 3211535) (lf 7231844334202947633172) (lf 3211535) (lf 3211535))) (node (node (lf 153937533632520) (lf 981870486714220572) (lf 153937533632520) (lf 153937533632520)) (node (lf 34638576050203) (lf 8412724223781565628506) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025195679) (lf 138000521297968) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293511) (lf 1071964473520930884) (lf 3293511) (lf 3293511))) (node (node (lf 6510092321) (lf 8264979113515059462196) (lf 6510092321) (lf 6510092321)) (node (lf 97926090784102505085681668) (lf 1130525561388253192) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870067985174806694) (lf 134706147213416) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3416479) (lf 909818391173873702) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1122313) (lf 1080969472745799744) (lf 1122313) (lf 1122313)) (node (lf 90068884532267570048622602) (lf 8855464078357723643962) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1695823) (lf 138002266505290) (lf 1695823) (lf 1695823)) (node (lf 9224480056518695862450) (lf 8781343810401557757964) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805715085) (lf 9329115242) (lf 10805715085) (lf 10805715085)) (node (lf 132503030849709) (lf 1026930673317609544) (lf 132503030849709) (lf 132503030849709)) (node (lf 729173) (lf 1130534359360454692) (lf 729173) (lf 729173)) (node (lf 3195173) (lf 891794097059708948) (lf 3195173) (lf 3195173))) (node (node (lf 120409073868947) (lf 1035913684256079900) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356244511) (lf 1035951067651424352) (lf 35738356244511) (lf 35738356244511)) (node (lf 123709958062240) (lf 138004682702958) (lf 123709958062240) (lf 123709958062240)) (node (lf 3424599) (lf 6051252716781923729434) (lf 3424599) (lf 3424599))) (node (node (lf 2617548835) (lf 8412616116499787612212) (lf 2617548835) (lf 2617548835)) (node (lf 6912811079) (lf 1103478675124649996) (lf 6912811079) (lf 6912811079)) (node (lf 61030076604459) (lf 909809597228335112) (lf 61030076604459) (lf 61030076604459)) (node (lf 810733703893778460) (lf 7969903260431649685546) (lf 810733703893778460) (lf 810733703893778460))))) (node (node (node (node (lf 77978150488493595035746308) (lf 94565113888779) (lf 999917876880851032) (lf 77978150488493595035746308)) (node (lf 11611185315) (lf 981883682867068980) (lf 11611185315) (lf 11611185315)) (node (lf 48933166948361) (lf 1103469879568367636) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449960551) (lf 882806691161735176) (lf 7449960551) (lf 7449960551))) (node (node (lf 81000833945388945089052676) (lf 119852807913483) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 1026926274868314176) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101190345) (lf 134700510019610) (lf 15101190345) (lf 15101190345)) (node (lf 25636487230) (lf 7231979437793722482700) (lf 25636487230) (lf 25636487230))) (node (node (lf 14161240211) (lf 8412526031313100505116) (lf 14161240211) (lf 14161240211)) (node (lf 12148170915) (lf 8486529206778466173004) (lf 12148170915) (lf 12148170915)) (node (lf 15034163400) (lf 1130507971483648042) (lf 15034163400) (lf 15034163400)) (node (lf 3375413) (lf 972868789044183078) (lf 3375413) (lf 3375413))) (node (node (lf 87971467575444) (lf 8412616112101741101100) (lf 87971467575444) (lf 87971467575444)) (node (lf 106115691389089) (lf 1103463281693196296) (lf 106115691389089) (lf 106115691389089)) (node (lf 125909316706469) (lf 1130525565414785092) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359083) (lf 7453376406470775062560) (lf 3359083) (lf 3359083)))) (node (node (node (lf 7158066364012550996100) (lf 1035926879402246196) (lf 999906876395864132) (lf 7158066364012550996100)) (node (lf 1368103) (lf 8043645209526441345082) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 1103500665894404116) (lf 58829979623499) (lf 58829979623499)) (node (lf 1657386792662138928) (lf 999873891047030792) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 647185) (lf 119855827992666) (lf 647185) (lf 647185)) (node (lf 7449485359) (lf 8855473088855513284672) (lf 7449485359) (lf 7449485359)) (node (lf 1080987069697327248) (lf 1103492970118201376) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 3547567) (lf 6051225691885624573972) (lf 3547567) (lf 3547567))) (node (node (lf 98966046916740) (lf 8412580074508629049372) (lf 98966046916740) (lf 98966046916740)) (node (lf 1098979476296319124) (lf 123152416637012) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1126020317460381850) (lf 1130507971886301232) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3350935) (lf 122058139943006) (lf 3350935) (lf 3350935))) (node (node (lf 12819095707) (lf 981879284820557868) (lf 12819095707) (lf 12819095707)) (node (lf 15235326147) (lf 138001058430984) (lf 15235326147) (lf 15235326147)) (node (lf 131407143526599) (lf 1130525565817438282) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424627) (lf 7453340379872779288612) (lf 3424627) (lf 3424627)))) (node (node (node (lf 13221601413) (lf 1035930177937129530) (lf 13221601413) (lf 13221601413)) (node (lf 12416589961) (lf 102261695610938) (lf 12416589961) (lf 12416589961)) (node (lf 182524098199564) (lf 138000119021610) (lf 182524098199564) (lf 182524098199564)) (node (lf 2007251) (lf 666609717644263436) (lf 2007251) (lf 2007251))) (node (node (lf 1433759) (lf 125353386246244) (lf 1433759) (lf 1433759)) (node (lf 16040583343) (lf 109959216529480) (lf 16040583343) (lf 16040583343)) (node (lf 48933972254741) (lf 1130507971080994852) (lf 48933972254741) (lf 48933972254741)) (node (lf 3424537) (lf 720657311219318804) (lf 3424537) (lf 3424537))) (node (node (lf 50031738740763) (lf 85769021194268) (lf 50031738740763) (lf 50031738740763)) (node (lf 1414164371814563866) (lf 1026940568922259546) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123160269275294) (lf 134703329247300) (lf 123160269275294) (lf 123160269275294)) (node (lf 3244363) (lf 108861718331462) (lf 3244363) (lf 3244363))) (node (node (lf 123708011454623) (lf 7379562419573154644020) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907571876035) (lf 1130534357481406472) (lf 125907571876035) (lf 125907571876035)) (node (lf 66528037642343) (lf 7305541231908302716936) (lf 66528037642343) (lf 66528037642343)) (node (lf 3539325) (lf 792726999885283370) (lf 3539325) (lf 3539325)))) (node (node (node (lf 900799099506311300) (lf 109960223162440) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 102815948431523) (lf 1035930176930496570) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989319) (lf 16845553768) (lf 6375989319) (lf 6375989319)) (node (lf 958549) (lf 8191075021639542636556) (lf 958549) (lf 958549))) (node (node (lf 1187977) (lf 6641602571436743295004) (lf 1187977) (lf 1187977)) (node (lf 12953460909) (lf 1035937873511891016) (lf 12953460909) (lf 12953460909)) (node (lf 8120901705) (lf 1130507971215212582) (lf 8120901705) (lf 8120901705)) (node (lf 3227943) (lf 999880488116797460) (lf 3227943) (lf 3227943))) (node (node (lf 8043618171440365453450) (lf 7527082324569524437036) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4228341791) (lf 1035953266674679908) (lf 4228341791) (lf 4228341791)) (node (lf 7181492323) (lf 1130514569895690302) (lf 7181492323) (lf 7181492323)) (node (lf 3440987) (lf 7010483408616565243930) (lf 3440987) (lf 3440987))) (node (node (lf 3422904355) (lf 918833285667848244) (lf 3422904355) (lf 3422904355)) (node (lf 127007083520195) (lf 1130507969470382092) (lf 127007083520195) (lf 127007083520195)) (node (lf 1630363545428901930) (lf 7231844327605877866504) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 85771235786780) (lf 972878686393663536) (lf 85771235786780) (lf 85771235786780))))) (node (node (node (node (lf 1335429) (lf 94567329103916) (lf 7969876249829001691198) (lf 1335429)) (node (lf 125906229436579) (lf 8486529193584326639668) (lf 125906229436579) (lf 125906229436579)) (node (lf 119310502125765) (lf 1103473178103300116) (lf 119310502125765) (lf 119310502125765)) (node (lf 110620845065368920025317422) (lf 7969849198544423469064) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 112711552868493) (lf 125353386082388) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390243469) (lf 8265123235300205346880) (lf 97318390243469) (lf 97318390243469)) (node (lf 16174915785) (lf 1130494776672829472) (lf 16174915785) (lf 16174915785)) (node (lf 3187075) (lf 7969903243938975268876) (lf 3187075) (lf 3187075))) (node (node (lf 46732801122323) (lf 810733702887145500) (lf 46732801122323) (lf 46732801122323)) (node (lf 837768498751226002) (lf 8855473095452583051340) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 52232909840411) (lf 1130512369530224682) (lf 52232909840411) (lf 52232909840411)) (node (lf 3506485) (lf 909820593284137002) (lf 3506485) (lf 3506485))) (node (node (lf 1302559) (lf 8412634126500250615852) (lf 1302559) (lf 1302559)) (node (lf 106115624272032) (lf 1130488177992351752) (lf 106115624272032) (lf 106115624272032)) (node (lf 1099004218327990436) (lf 1130534361507938372) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3506539) (lf 8781650066171335786528) (lf 3506539) (lf 3506539)))) (node (node (node (lf 2483101701) (lf 1080962874132037643) (lf 8781560015069509140550) (lf 2483101701)) (node (lf 15503515811) (lf 8855301948771138011194) (lf 15503515811) (lf 15503515811)) (node (lf 99740291179273090748661770) (lf 134700107366420) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194289) (lf 5903624713299868942348) (lf 16175194289) (lf 16175194289))) (node (node (lf 81605370723245044590002182) (lf 119854821228555) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 1080969471739166784) (lf 4228243495) (lf 4228243495)) (node (lf 696403) (lf 1130525562998865952) (lf 696403) (lf 696403)) (node (lf 3227913) (lf 828747003763834900) (lf 3227913) (lf 3227913))) (node (node (lf 86871553228934) (lf 8043681221830785957916) (lf 86871553228934) (lf 86871553228934)) (node (lf 170428463464486) (lf 125351439925332) (lf 170428463464486) (lf 170428463464486)) (node (lf 6510338139) (lf 1130512369932877872) (lf 6510338139) (lf 6510338139)) (node (lf 3473729) (lf 909831588400414782) (lf 3473729) (lf 3473729))) (node (node (lf 14966841503) (lf 1026915280154820652) (lf 14966841503) (lf 14966841503)) (node (lf 14161633475) (lf 1130511267736879112) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941351) (lf 1130534361910591562) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424633) (lf 7969885242734605287460) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1105927) (lf 102263910383674) (lf 1105927) (lf 1105927)) (node (lf 101166882275464) (lf 8486484160886587736122) (lf 101166882275464) (lf 101166882275464)) (node (lf 15906480331) (lf 16845832342) (lf 15906480331) (lf 15906480331)) (node (lf 2023635) (lf 891795198987255820) (lf 2023635) (lf 2023635))) (node (node (lf 1187857) (lf 126453166194790) (lf 1187857) (lf 1187857)) (node (lf 62125695672337) (lf 8855419050058031251528) (lf 62125695672337) (lf 62125695672337)) (node (lf 12544308436063486509076) (lf 1103492970386636836) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3277083) (lf 7969786154746709934100) (lf 3277083) (lf 3277083))) (node (node (lf 85232590957989897410068490) (lf 981870487788011548) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911211163) (lf 8855473103149164445786) (lf 105015911211163) (lf 105015911211163)) (node (lf 1585320401457315872) (lf 138002266783818) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3375445) (lf 111060741587018) (lf 3375445) (lf 3375445))) (node (node (lf 123708011454609) (lf 8265006135112823734324) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907840311429) (lf 1103466580496564236) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129454227529) (lf 720658412878430216) (lf 62129454227529) (lf 62129454227529)) (node (lf 3441023) (lf 7305766430581369323562) (lf 3441023) (lf 3441023)))) (node (node (node (lf 352267) (lf 109960223342664) (lf 352267) (lf 352267)) (node (lf 837765199746654346) (lf 900825484228100160) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1695943) (lf 1130494776270176282) (lf 1695943) (lf 1695943)) (node (lf 2023654) (lf 738667311682322444) (lf 2023654) (lf 2023654))) (node (node (lf 1204243) (lf 8264916049926136627228) (lf 1204243) (lf 1204243)) (node (lf 132504104607917) (lf 1008918473160163404) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526963769429) (lf 1130512369261789222) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195179) (lf 882793497961725984) (lf 3195179) (lf 3195179))) (node (node (lf 18143888236557) (lf 810742498980167724) (lf 18143888236557) (lf 18143888236557)) (node (lf 864796144299262110) (lf 1080990361923174502) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15369789635) (lf 134702925938750) (lf 15369789635) (lf 15369789635)) (node (lf 3375457) (lf 6494019610548032061466) (lf 3375457) (lf 3375457))) (node (node (lf 12013838499) (lf 8855355988668131672116) (lf 12013838499) (lf 12013838499)) (node (lf 8486430125394151096454) (lf 1130512367516958732) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175177901) (lf 7305649318299359805448) (lf 16175177901) (lf 16175177901)) (node (lf 85770967531548) (lf 7969903263730184568880) (lf 85770967531548) (lf 85770967531548)))))) (node (node (node (node (node (lf 548869) (lf 810742500255236140) (lf 1071961177267748926) (lf 548869)) (node (lf 8338730055520019054755) (lf 98963160727604) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166964805) (lf 134699570495500) (lf 48933166964805) (lf 48933166964805)) (node (lf 1957999) (lf 7453232278088559411208) (lf 1957999) (lf 1957999))) (node (node (lf 1663115) (lf 112157300195339) (lf 1663115) (lf 1663115)) (node (lf 26941055131661) (lf 8855337980866691924032) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 1103489671180615706) (lf 16040714443) (lf 16040714443)) (node (lf 2056379) (lf 765688909446594572) (lf 2056379) (lf 2056379))) (node (node (lf 10403094675) (lf 774704905868115996) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607889) (lf 112158239785036) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526963769417) (lf 137999850209318) (lf 66526963769417) (lf 66526963769417)) (node (lf 3457325) (lf 101166076837924) (lf 3457325) (lf 3457325))) (node (node (lf 1279038238836817932) (lf 837764096744439852) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015844126878) (lf 138000521404464) (lf 105015844126878) (lf 105015844126878)) (node (lf 1876069) (lf 1103490773510832196) (lf 1876069) (lf 1876069)) (node (lf 3391845) (lf 972878684917268506) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597575) (lf 98961684070411) (lf 1071961172301643838) (lf 1597575)) (node (lf 15369412773) (lf 1035926878395613236) (lf 15369412773) (lf 15369412773)) (node (lf 13490495625) (lf 138001058529300) (lf 13490495625) (lf 13490495625)) (node (lf 1080995317645164718) (lf 7453376393276635529224) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 6346382602072256233604) (lf 9060679764) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062946280693907596) (lf 8412724209487914467392) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16175079625) (lf 138001058627616) (lf 16175079625) (lf 16175079625)) (node (lf 3260675) (lf 765694409957523476) (lf 3260675) (lf 3260675))) (node (node (lf 46732801187861) (lf 8412553052910864777244) (lf 46732801187861) (lf 46732801187861)) (node (lf 11363716796102272647188) (lf 1026940568519524436) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1558295504352788506) (lf 134701583761450) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522871) (lf 972874286602321968) (lf 3522871) (lf 3522871))) (node (node (lf 6375596059) (lf 1026915279752036396) (lf 6375596059) (lf 6375596059)) (node (lf 5033730115) (lf 1103473177297993736) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616135) (lf 1130525565549002822) (lf 61029942616135) (lf 61029942616135)) (node (lf 3408241) (lf 765702103586127908) (lf 3408241) (lf 3408241)))) (node (node (node (lf 4630814725) (lf 864793387331960839) (lf 1071965570348154950) (lf 4630814725)) (node (lf 11208532105) (lf 8855337977568157040698) (lf 11208532105) (lf 11208532105)) (node (lf 8043708269824413548682) (lf 137999045279770) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 811091) (lf 828743704692031500) (lf 811091) (lf 811091))) (node (node (lf 1695889) (lf 123153356161035) (lf 1695889) (lf 1695889)) (node (lf 12819243183) (lf 918844282260521032) (lf 12819243183) (lf 12819243183)) (node (lf 6107586627) (lf 1103475378200330276) (lf 6107586627) (lf 6107586627)) (node (lf 3244301) (lf 6272613642368306118676) (lf 3244301) (lf 3244301))) (node (node (lf 5972860937) (lf 8412634117704157593628) (lf 5972860937) (lf 5972860937)) (node (lf 12886417588) (lf 131948912394324) (lf 12886417588) (lf 12886417588)) (node (lf 6376087631) (lf 1103503966308384816) (lf 6376087631) (lf 6376087631)) (node (lf 3162439) (lf 972885281718599748) (lf 3162439) (lf 3162439))) (node (node (lf 6509830173) (lf 1080958476085968940) (lf 6509830173) (lf 6509830173)) (node (lf 55530505183301) (lf 1103500665089097736) (lf 55530505183301) (lf 55530505183301)) (node (lf 1071983720075411622) (lf 134705073422430) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3219847) (lf 972878685722574886) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1237127) (lf 1008911878707740736) (lf 1237127) (lf 1237127)) (node (lf 58827831861283) (lf 1008908578226700346) (lf 58827831861283) (lf 58827831861283)) (node (lf 15906480269) (lf 134703463186502) (lf 15906480269) (lf 15906480269)) (node (lf 1859795) (lf 828747003226963980) (lf 1859795) (lf 1859795))) (node (node (lf 3288473609) (lf 131950724382826) (lf 3288473609) (lf 3288473609)) (node (lf 11216124835161333678096) (lf 8855446071655795523656) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6510288981) (lf 134701181108260) (lf 6510288981) (lf 6510288981)) (node (lf 3244321) (lf 7453376399873705295892) (lf 3244321) (lf 3244321))) (node (node (lf 120407060603027) (lf 1026906484061798428) (lf 120407060603027) (lf 120407060603027)) (node (lf 9224227823600260169882) (lf 1026943867457142880) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123710025179297) (lf 16443179112) (lf 123710025179297) (lf 123710025179297)) (node (lf 3539285) (lf 122055857864798) (lf 3539285) (lf 3539285))) (node (node (lf 1008911880453079184) (lf 7527172400960118521908) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1026932878448541828) (lf 1130494775330652172) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13282196226605860044872) (lf 855766401699790856) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 9329115143) (lf 7969876238833885413418) (lf 9329115143) (lf 9329115143))))) (node (node (node (node (lf 286739) (lf 981879282806915079) (lf 972886383511928902) (lf 286739)) (node (lf 55528894341157) (lf 8412697181293080428596) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166964745) (lf 134700241944596) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129856929839) (lf 7010555456314998652936) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 42333143932933) (lf 112158239719435) (lf 42333143932933) (lf 42333143932933)) (node (lf 1351106279510458380) (lf 918839885153534016) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 13893214409) (lf 1130514567479771162) (lf 13893214409) (lf 13893214409)) (node (lf 16779215084) (lf 855785093665898508) (lf 16779215084) (lf 16779215084))) (node (node (lf 12013723795) (lf 810733700471226396) (lf 12013723795) (lf 12013723795)) (node (lf 3959857203) (lf 8412724216084984234060) (lf 3959857203) (lf 3959857203)) (node (lf 15034163400) (lf 1130500274902138922) (lf 15034163400) (lf 15034163400)) (node (lf 3244337) (lf 101166211055654) (lf 3244337) (lf 3244337))) (node (node (lf 86322065875085) (lf 864785694508711980) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926223028256) (lf 138004682154094) (lf 175926223028256) (lf 175926223028256)) (node (lf 13134604255219359170596) (lf 1103500669115629636) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3424615) (lf 7969786161343779700768) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1335443) (lf 1026919680147488820) (lf 8191327254005001420868) (lf 1335443)) (node (lf 125905692565637) (lf 7379562422871689527354) (lf 125905692565637) (lf 125905692565637)) (node (lf 50033081294923) (lf 1103490770289606676) (lf 50033081294923) (lf 50033081294923)) (node (lf 1974385) (lf 8781541966586139164680) (lf 1974385) (lf 1974385))) (node (node (lf 7527046286980775231620) (lf 1008926172627337306) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288719403) (lf 8855464081656258527296) (lf 3288719403) (lf 3288719403)) (node (lf 1080987069697327304) (lf 1130511269347491872) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 3449251) (lf 909809598033641492) (lf 3449251) (lf 3449251))) (node (node (lf 810733704834072708) (lf 7379562406379015110684) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 99517816152213) (lf 119854821228628) (lf 99517816152213) (lf 99517816152213)) (node (lf 1126021967331868874) (lf 134702523875376) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3473723) (lf 108864000409670) (lf 3473723) (lf 3473723))) (node (node (lf 12819112095) (lf 8412697176895033917484) (lf 12819112095) (lf 12819112095)) (node (lf 13356277955) (lf 1103478674856214536) (lf 13356277955) (lf 13356277955)) (node (lf 56631493189671) (lf 1130534361642156102) (lf 56631493189671) (lf 56631493189671)) (node (lf 3539313) (lf 792723701350400036) (lf 3539313) (lf 3539313)))) (node (node (node (lf 13221568645) (lf 981886982677020730) (lf 999917871512141912) (lf 13221568645)) (node (lf 12416589989) (lf 918836586618650682) (lf 12416589989) (lf 12416589989)) (node (lf 1679437) (lf 137999716368420) (lf 1679437) (lf 1679437)) (node (lf 2023669) (lf 7453151215494289850380) (lf 2023669) (lf 2023669))) (node (node (lf 1302663) (lf 1080989263955099748) (lf 1302663) (lf 1302663)) (node (lf 16040452267) (lf 1026930672914825288) (lf 16040452267) (lf 16040452267)) (node (lf 119860928987282) (lf 134702523777060) (lf 119860928987282) (lf 119860928987282)) (node (lf 3244303) (lf 7305631310497920057364) (lf 3244303) (lf 3244303))) (node (node (lf 1269787) (lf 1008892084881096732) (lf 1269787) (lf 1269787)) (node (lf 32439015923739) (lf 1008926170412744794) (lf 32439015923739) (lf 32439015923739)) (node (lf 123160269373646) (lf 1103512762401538096) (lf 123160269373646) (lf 123160269373646)) (node (lf 3342663) (lf 909835986446925894) (lf 3342663) (lf 3342663))) (node (node (lf 87046201075363972919820304) (lf 8412553066105004310580) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 97926681079912863791333380) (lf 134699302060040) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454243941) (lf 138004682096744) (lf 62129454243941) (lf 62129454243941)) (node (lf 3441021) (lf 8781559997477323096102) (lf 3441021) (lf 3441021)))) (node (node (node (lf 9740205138888510980100) (lf 105562176946240) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90068884532267569981440010) (lf 1026922977675739194) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302214727) (lf 134704671146072) (lf 5302214727) (lf 5302214727)) (node (lf 2007157) (lf 6272613637970259607564) (lf 2007157) (lf 2007157))) (node (node (lf 11879456909) (lf 131950456012912) (lf 11879456909) (lf 11879456909)) (node (lf 12953460911) (lf 8855464086054305038408) (lf 12953460911) (lf 12953460911)) (node (lf 6510288969) (lf 1130496976098770982) (lf 6510288969) (lf 6510288969)) (node (lf 3227941) (lf 7969903248337021779988) (lf 3227941) (lf 3227941))) (node (node (lf 6862900449933387776138) (lf 1080949679992946716) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362592315) (lf 123153356243040) (lf 4362592315) (lf 4362592315)) (node (lf 1859683) (lf 1103489673596534846) (lf 1859683) (lf 1859683)) (node (lf 3490135) (lf 6272613645666841002010) (lf 3490135) (lf 3490135))) (node (node (lf 2885984291) (lf 900818888634728500) (lf 2885984291) (lf 2885984291)) (node (lf 6912794691) (lf 1130500272888872972) (lf 6912794691) (lf 6912794691)) (node (lf 58830516477995) (lf 972859992011636744) (lf 58830516477995) (lf 58830516477995)) (node (lf 810733704162213916) (lf 8781623050071129653290) (lf 810733704162213916) (lf 810733704162213916))))) (node (node (node (node (lf 1106053) (lf 94567328989228) (lf 118759604682840) (lf 1106053)) (node (lf 12148056227) (lf 8412724202890844700724) (lf 12148056227) (lf 12148056227)) (node (lf 57729259970569) (lf 1130491477332590612) (lf 57729259970569) (lf 57729259970569)) (node (lf 61030076833871) (lf 891813890416492552) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 81000834017446539126980612) (lf 123151745449991) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577771) (lf 105560230494272) (lf 130304007577771) (lf 130304007577771)) (node (lf 16174932169) (lf 137999044902938) (lf 16174932169) (lf 16174932169)) (node (lf 25636356158) (lf 855760901994168332) (lf 25636356158) (lf 25636356158))) (node (node (lf 7748434236364146507923) (lf 8486313007608072929308) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 1026932872340865100) (lf 12148170899) (lf 12148170899)) (node (lf 15034163400) (lf 1103489672254357546) (lf 15034163400) (lf 15034163400)) (node (lf 3391797) (lf 101166479491114) (lf 3391797) (lf 3391797))) (node (node (lf 87971467575436) (lf 900814491527741484) (lf 87971467575436) (lf 87971467575436)) (node (lf 106115691323553) (lf 1130484879457419272) (lf 106115691323553) (lf 106115691323553)) (node (lf 130307497435301) (lf 134703328591940) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391851) (lf 7969885240535582031904) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1089541) (lf 98965107064884) (lf 7969903275824812474438) (lf 1089541)) (node (lf 6912532515) (lf 8412580091001303466042) (lf 6912532515) (lf 6912532515)) (node (lf 58829979639883) (lf 1130522263658627092) (lf 58829979639883) (lf 58829979639883)) (node (lf 202317723713584) (lf 1071931485487693832) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 647175) (lf 119856096428122) (lf 647175) (lf 647175)) (node (lf 3154468903) (lf 1035933475465379904) (lf 3154468903) (lf 3154468903)) (node (lf 1080987069697294480) (lf 1130514567882424352) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 3383707) (lf 6125012668180596998164) (lf 3383707) (lf 3383707))) (node (node (lf 810733704834072708) (lf 864776897476165660) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1098977826827436180) (lf 1080987063388209236) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9224371956382669815962) (lf 1103489672657010736) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3375425) (lf 12349259880) (lf 3375425) (lf 3375425))) (node (node (lf 14966579355) (lf 8412724198492798189612) (lf 14966579355) (lf 14966579355)) (node (lf 13624729795) (lf 1103486371437723656) (lf 13624729795) (lf 13624729795)) (node (lf 131407143526567) (lf 134703731245130) (lf 131407143526567) (lf 131407143526567)) (node (lf 3252619) (lf 7969849213937586257956) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074183301) (lf 102261695397895) (lf 11074183301) (lf 11074183301)) (node (lf 101166882275492) (lf 1080966172667183162) (lf 101166882275492) (lf 101166882275492)) (node (lf 1495237412451287052) (lf 134701986791472) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007219) (lf 8781316788803793485836) (lf 2007219) (lf 2007219))) (node (node (lf 1695903) (lf 125352379449355) (lf 1695903) (lf 1695903)) (node (lf 8781505959783715651750) (lf 8265123239698251857992) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12544308436063486623812) (lf 1103489671851704356) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3162395) (lf 828753600833699860) (lf 3162395) (lf 3162395))) (node (node (lf 85231410240267290920763402) (lf 1080949679992766492) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414162721943142426) (lf 8855464095949909688410) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610177917086) (lf 134703463465030) (lf 122610177917086) (lf 122610177917086)) (node (lf 3375437) (lf 1071965573032558662) (lf 3375437) (lf 3375437))) (node (node (lf 106113677893777) (lf 7527136372163099492404) (lf 106113677893777) (lf 106113677893777)) (node (lf 125907840311491) (lf 1130484879725854732) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454243913) (lf 675621317092999176) (lf 62129454243913) (lf 62129454243913)) (node (lf 3359103) (lf 855785095679164458) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1138699) (lf 1008916276754251848) (lf 1138699) (lf 1138699)) (node (lf 102816082649251) (lf 1080966172667363386) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449731143) (lf 138004682424430) (lf 7449731143) (lf 7449731143)) (node (lf 958517) (lf 828752500785184780) (lf 958517) (lf 958517))) (node (node (lf 11879587985) (lf 7379472334386467536924) (lf 11879587985) (lf 11879587985)) (node (lf 11879686289) (lf 1080973869248757832) (lf 11879686289) (lf 11879686289)) (node (lf 729161) (lf 1103489671985922086) (lf 729161) (lf 729161)) (node (lf 3309863) (lf 738678309885607968) (lf 3309863) (lf 3309863))) (node (node (lf 8043618172539877081226) (lf 810742496564248620) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 516155) (lf 1080989262411546724) (lf 516155) (lf 516155)) (node (lf 7181459523) (lf 1103500668712976446) (lf 7181459523) (lf 7181459523)) (node (lf 3473755) (lf 8191075029336124031002) (lf 3473755) (lf 3473755))) (node (node (lf 6644129827) (lf 8412634130898297126964) (lf 6644129827) (lf 6644129827)) (node (lf 127007486189767) (lf 1103489670241091596) (lf 127007486189767) (lf 127007486189767)) (node (lf 1630361895557480490) (lf 7305631303900850290696) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 981870490002604060) (lf 7969849220534656024624) (lf 981870490002604060) (lf 981870490002604060))))) (node (node (node (node (lf 1597573) (lf 837768496066019380) (lf 8781532989073698357310) (lf 1597573)) (node (lf 12148121765) (lf 1026919678201331764) (lf 12148121765) (lf 12148121765)) (node (lf 14564270279) (lf 1130494775867523092) (lf 14564270279) (lf 14564270279)) (node (lf 132507192058063) (lf 7305793433487435923464) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 95118293049477) (lf 126452897726548) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577741) (lf 8412697187890150195264) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758963857) (lf 1130496975696117792) (lf 13758963857) (lf 13758963857)) (node (lf 3195139) (lf 8781623033578455236620) (lf 3195139) (lf 3195139))) (node (node (lf 3557007381) (lf 7084387479601361141788) (lf 3557007381) (lf 3557007381)) (node (lf 1482805) (lf 1035940072535146572) (lf 1482805) (lf 1482805)) (node (lf 50033349713947) (lf 1130514568553513002) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522869) (lf 972870988067438634) (lf 3522869) (lf 3522869))) (node (node (lf 2214846491) (lf 918828889097732140) (lf 2214846491) (lf 2214846491)) (node (lf 106115624206496) (lf 1103469878763061256) (lf 106115624206496) (lf 106115624206496)) (node (lf 9003074083391570215076) (lf 1103492972668338246) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3539307) (lf 828753601907441700) (lf 3539307) (lf 3539307)))) (node (node (node (lf 4630585349) (lf 1080962875944468532) (lf 8191327255104513048646) (lf 4630585349)) (node (lf 15503581351) (lf 864793391090106426) (lf 15503581351) (lf 15503581351)) (node (lf 99740291233317385855918090) (lf 137998642249748) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16175177905) (lf 6051198665889813790732) (lf 16175177905) (lf 16175177905))) (node (node (lf 1187979) (lf 119856096542810) (lf 1187979) (lf 1187979)) (node (lf 7449468967) (lf 918844280784126024) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 134700912672800) (lf 6107603027) (lf 6107603027)) (node (lf 3260681) (lf 7010456383720266088468) (lf 3260681) (lf 3260681))) (node (node (lf 10134634630) (lf 8412616103305648078876) (lf 10134634630) (lf 10134634630)) (node (lf 20804255794) (lf 1080989262411497556) (lf 20804255794) (lf 20804255794)) (node (lf 794719) (lf 1103492971191943216) (lf 794719) (lf 794719)) (node (lf 3522881) (lf 972881983183716414) (lf 3522881) (lf 3522881))) (node (node (lf 8191210140627843104918) (lf 1026915281094344748) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15235375299) (lf 1103490769484300296) (lf 15235375299) (lf 15235375299)) (node (lf 131407143297191) (lf 1103503968992739416) (lf 131407143297191) (lf 131407143297191)) (node (lf 3449251) (lf 8781541981979301953572) (lf 3449251) (lf 3449251)))) (node (node (node (lf 73735) (lf 1080966174479351866) (lf 73735) (lf 73735)) (node (lf 101166882259080) (lf 981886980462428218) (lf 101166882259080) (lf 101166882259080)) (node (lf 13758980237) (lf 134702926315582) (lf 13758980237) (lf 13758980237)) (node (lf 2023603) (lf 909809597496770572) (lf 2023603) (lf 2023603))) (node (node (lf 1140957193) (lf 1080990363466727526) (lf 1140957193) (lf 1140957193)) (node (lf 62126769446929) (lf 981894677983346760) (lf 62126769446929) (lf 62126769446929)) (node (lf 6376071239) (lf 1130514568150859812) (lf 6376071239) (lf 6376071239)) (node (lf 3391773) (lf 972878684514615316) (lf 3391773) (lf 3391773))) (node (node (lf 87421711769747) (lf 8412724189696705167388) (lf 87421711769747) (lf 87421711769747)) (node (lf 1126004372998078634) (lf 1035947769116541018) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 193520556818464) (lf 134704671424600) (lf 193520556818464) (lf 193520556818464)) (node (lf 3391829) (lf 1071967772055814218) (lf 3391829) (lf 3391829))) (node (node (lf 864779649745649808) (lf 8412580087702768582708) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1026932878649893058) (lf 1130488178260787212) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 66527500738633) (lf 738672811387944968) (lf 66527500738633) (lf 66527500738633)) (node (lf 3473791) (lf 7453340383171314171946) (lf 3473791) (lf 3473791)))) (node (node (node (lf 614411) (lf 109960223457352) (lf 614411) (lf 614411)) (node (lf 837764100167843978) (lf 8043681241621995257920) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1827023) (lf 1130496975293464602) (lf 1827023) (lf 1827023)) (node (lf 1693419988130267224) (lf 8781388846397831544844) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1812111379) (lf 8412490002516081475612) (lf 1812111379) (lf 1812111379)) (node (lf 132503030833297) (lf 1026932871938080844) (lf 132503030833297) (lf 132503030833297)) (node (lf 6510288981) (lf 1130514568285077542) (lf 6510288981) (lf 6510288981)) (node (lf 3244331) (lf 891800697216483360) (lf 3244331) (lf 3244331))) (node (node (lf 15944730714125) (lf 7084387488397454164012) (lf 15944730714125) (lf 15944730714125)) (node (lf 105565935583406) (lf 126451891126374) (lf 105565935583406) (lf 105565935583406)) (node (lf 15369789603) (lf 138001460822078) (lf 15369789603) (lf 15369789603)) (node (lf 3408225) (lf 7969759136447480545306) (lf 3408225) (lf 3408225))) (node (node (lf 15235063971) (lf 918833288083767348) (lf 15235063971) (lf 15235063971)) (node (lf 1035937878814244998) (lf 1103492968776024076) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676941) (lf 6272640657369000624136) (lf 15906676941) (lf 15906676941)) (node (lf 85771235967004) (lf 8781623053369664536624) (lf 85771235967004) (lf 85771235967004)))))))
set_option maxRecDepth 524288 in
private def p35974 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c60dc80b1189d306e040817902f6029c0288c1a816306e462c86a905a2020487d9113224e07bc15d807d035e06d40dc81bd033a035c34582a500d21a1c34286610cb20a14058837f04820e2417085c30e1642bc34e86fb228709ac350c5ed18d902c60408685016203a4350912b196d449e0dc8c5493671e8436e46a1857601f434284730bda26cc13586fd0d421b3405e80e918f2147465e5113805e44c4019868b05a2020487d82a50d521a1c342838701ae06f40dc844d18aa31646278c4718da31c414285ed0a3a26ca66fc2bb00fa350466f8cb71b6a0a140748479221543ee34391488d531a2c34386a92286020488990fb05a2449c152914984020a0289bc1ef00fa119422f8d9d1b7a011c1d38014a21f1a1c89b50fba2261aa4345868721f606748878cc322720a948a3c2cd070d43ee87d8d51224f1a1c893837ea1f7444c685914301021aa4141868b0d0e0b6415282cd050200bc8988c9900f643ec88a80e9198644d46b650fb8d0e0b348a180810502009487d846d2202036c0de8dcaa22b0ac40308687228e442a889d1152225451e1c4837ea23f447c378512f831a44ca889d113225e451c5ea512fa24a0344897514784a635b28a2c7c50de1450e3549141058e1a1c8a191150705450e354912722831a2c34382a70556021416681fb050144fe24285568e8f1f143a3513d8db244ee3e386cca27306bc34382c7072e0e0a354c6a91ad944ce3438685010605ca882d10502fa020460646a98d520344899513787260dfa89ac687035e0e541c146a98d5244ce88a9124a26306d487a46a98d52445c696868701aa0b1c6a8828519da0dfc1ca8cc3225e094c5ea512f8286310c63b912d820a04ea88fc7c50d711aa634391150d520dfa88ac1b918ed203e227843a8d531a1c1c38389222e34b43428687223e260c4d982651022203c88a807d0d51447e88b911f1a591aa606280d9058e35443548cc3072a35b2894c7d90f61449e1c98d6ca22f1a1c0429116a23f44641c4911f222a1a1403e91291b96449406280cb01b20ab416882c71a1635440309126a25301f488c838918ee447c88a8687070e440434280cb01b20ab416882c7221a342c6a88c9900c2442c28e80e3225236f2895c45f089544a6225845f1819449e354908b198544963438386a2471aac37b51218ae617c4874d0e90f29447e0de85451b9544763ed87978f9a1e5a88dc6f7017a1aac36851198d0e0dfa886c6870d0a443288bc2cd04f944568879113998635b4888c687072a0dfa887c19d0d0e1a140cf8c9918ee020c886c10d02ed442e1709109817a441e38587c50d951aa6343868501d20b8438587110d3a1aa436586e9017a44046e585530ab2073c0bc910502e63262882c17902f605f46218c0d2207014405351018d0a11d423890ff9b5e42bc6de50fd8d0e033c0688386a1f71a1c3d5c0c3018a0e1a358c6b10f5543e68758694a1ef089c85650f58d0e1a14879c08302ed1c9e24485568703198432c85c486ff0e0406a837e8d6b1ad439350dba1b61ca2878d0e70ab51a0e26c87650d061ace35987c0a1df43ac34b507d8f761ab635687cb20f943b63dd87178f9a1c5a871c4ab01b5157e344855f21c61f2a875c7d721d31adc3e4c7c90d11439e869877e8ec307341c747378e6e1c863ec87208d5f1d8435787cf8f9e1a22872c55b0ebe438e3e6877ea1c307241c750df898a148a38cc719071e1abc39d50dd8fae436e3ec8714a1b30c940ffc68903fe1c6286bc1c921ab0e3c39c90d38d5a1f2c34447b58f6a1932868c7bf0ec1433e3bc87830e6143363ae87718fb21dc2865c7710fb21ee2864c6af0e4a0cfa863c75d0ed31f643b450c58d0e0d841b1831904f50c1e3df871885e70c1c17980daa18700bc0188584a183026c0ec8196a17f0814167827aa17b13cc27150bb8cc2194c3474279859a09e285cc2cb04f512e634986330fae1f643d244af895e031c25c50b786e20cf285ac67509d212f426b50b3803600c41f050b186c20d9404281fb059a09ea857c08709060edc22650ad8cf60d141994b1996322c7658e85cf0bb62c7a58ecb230ba22c7258ccb1b1632175458a50ab85c642a637890a78f8a1c2a1b2c68706c90fee03583faa14b01940798074a1470c4c19950a1819a034c01a509f8d121e240ffc7bf0f9d07f60fe81ff0cd94276035848307f5426e03280f9085201d284cc48d01b5133e08584cea12f14f42af5095835a0782849c5192116423a0f4c1050261078e0f480c303c542462b4847f096d423e5e2851d1799423633d82270b41111e04383b1088d154623e806b08360ebc1fe454f8aa2035c2a7508b836215a423f8552a113019423e842107f9421e03280f5084e01d2223c45b08f6111a842c47d08420fea841c689071a1f2c3e68738843b08c410e8034a1031f2c35687bb0d0541fe2858682a0fb19c4344507b886a148483cc6890ee241de3ec87c8a0eb0b3c13e5073840209e2838c4350be941be33886810b1e1eec3c3c7cd0f0d41b634487070f5a1f42835c6630caa41a6301868ea0cf10d42935065892a12a406d50638f7241863ec87d6a0bf19c427c8682822b04540b8505d89e213ac59b505b8ce21a0a307c60d0c1e02f231cc2db0c714166188905786d60d4282ac20105960902829c53b098a148233fc6710cfd) (ReplayFast.packedGroup 6 0x1994330868b0d0e215c6428c83049e31ec2cd8a6b041e274485691ec90af1a1c42b91d30d0e216442e868514be0e741778301035605cc06d81db14ce14f423f8d6490af1944330868b0d0e093c2cd8a6b10ae28ec1a2830314f227446748a7690af0dc48ed4323a39e479442b832323d547b61b88a3aa3d7443462c4323a3d60a0c8e6868710ba1a148f68a3b068a0e7c53c89d1035619c41868173225e076c6648a67041241fc8768322a3db0dc48ec51eb8d0e0e6c8e9ca3b238f0dc46a94857990632048e791e5190a1a1c42e82830d0a471c06280d501b2215c63d8285051631fc5ef827f059e007464c80ab014e1a446498553094229dc16d8a3b10b7076c1cf4857a39e47946428c81238e1a1c42e8283048a094c5ce80e723a631f406c8c8519020acc343885b10ae31fc16b81f123d309bc37f86fd0f6e1f1c37a870d22ce0dc42d191e785ce18bc31151c785661a1c8e7885b10ba215c141827d18fe0a148e38c7b173a09140738c7d192e07c413786ff0dfa1edc3e386f50e1a459c1b885a30b520b9c64c862f0c4947968e2916522d745ac62351e3861e478633b8322a3bf14fc34b51cf86ee476c8e751dd9aa609141248cd5050a34d28edd16523b3443463051d7a34a35d28eacd7508e636128e6c0830d0e47328e9c1fb04fd47460da8386a39f0ddc3438c85238a0e1c0dc8c46a39b09fc13e802f01aa43d28e5c417007e01ba674c20f0bb633a28e4c50b2103420434451c784aa094c640828518f544360d9910ca387020c3428687020e063c0ba5165a38a1a1c0da91c322ca0e0a8e2c2d5058e02c28b2c1b50d0e45941778386a38706d434382d901620b541c351c186220ddc1a9511381da444a8dfcc7f0bda323a847d08f1739270e4e19116a37b198432c91bb8b9218b28dcc48101b546ce15782b119dd445e16c80b105aa1a1c88c80b7816e0e824e1d11705b2270c05882d5226a45ac89280d7033a06d40de862d0c5245243178c53049a16fc8d18c55173631c4157805f221211d423891b31b41270623a8471138146de0758916a207041c8984c17818603248814bd7982e46dc5eb817b17bd46de0c0817d1825305e60b8c7902fe2f82855c0e917c1270e8db8065138646d416a9135046a445c3308659224a42ac06180d701c603a43168be12307460c2e451b7938646d416a9135222e468c855c2d5056208d403086610cb2449406b81bd0c5a18a431781b50b9245241f590ab221246bc2388d24a22b019c0dc813aa1570b541588061222a11b431686290b4618bc8559166938746d416a8687138546d616c80b0a34f0c3c8d3519b8f8a1bea664ccc923362faa8d9c685236342bc63451af8d0a347c8578d1ca3431a1422591a5089e00e404a51998f6e1bd2664c28b050e33228c8c7b70d792df62f68cfe938333fc8578cfc816346645be91a122c61aa48b280090d16198432c86410b8a31b434290af23222704058912b2281469e19190db06a51ca63ec872893831a148579191234e2704318917704c634a24e0c9c118a9469e04386870d0a469a8d6c0f9235715ac0f351a981ce038c8958b92a34f0b341408033089a467e06b838696fb46848b1916500121aa434586610cb219042e2919f16f946963428087215e112c22f8bfc96fb1a1467f8d07215e18c467e85a716f9468e07480e717412ad65598611156946868cc86a908e601fc8b1916500121a1c8d08c55010a0b3413e8281232e0a0c0178c4b226203a4623819f222946862f6919f8d16198432c86410b8a31d48cec6310b522df28cdc28517c9429602590a4a33300248b18c52a32f1a1c05b519599fe16c46d051938f8e1b12884d10905c546462d885a91b55463e3428c7d191e16c48578c8aa0ef193434490770f611f5e33890ee8d6f1adc3eb8696a25319348948784a31b427c2c7518b81e2462602980a6a30f01f403081f122ce09ac37987c70df946162e28b5aa30701248c0c42100e945fe0ed83a0a2fb01848b3515f8912337a4e0c68722be2df2058c9c10c1602c28bdc19f02fa45e605e809512cb1b2c3e286c2922f020402480a69203240448b820f12c945de343860b14e145d6033807522e701240258198a25711ec89546ab88e611dc6d0469d8de21bdc34e86ab0d721d348a146a58d4a45c636780bca2df02f436586cf0d3a1a9435c874b2287450c037516d8f6e1d2a8b5c1b9224945a6030806319f9444665e91111ac9459e0f8823aa2cb31648b1c1b922c3019c0a0512b81021a14895515f84c629ca8a3c687228d45768978ca2a2b71a14239847722a735048578d3ca24f17b41d4851d08814436041910c99bf1a142ab40098d0e0b4400489c3833a0e1a058c9c30c2a271a004c6a9224e02c41688687001202de0d7838680131a1c8a99141222e0b44343824506fe0e1c1c481bd037202dc62c8bdb00fa0a1c0718008816f1a1405b847308f211dc66f9159a15e369a893c0b12282445c1688687224e0e1a8abcc8b215e323a8a6d14d0179455604982e10d8a1f1c386514f88f6036a058c0b1048a1a1c8a781af22a70e841bf4ab59572185455a51518d1619028a7c2d12249453636882e522971aac3895143800e0fca004c2b50d0a0b84885870b0012018c34e8c5518d21bec8579142a29301ec03e8c7e81630b4434380b1070d444e04081912205)) (q (ReplayFast.packedGroup 6 0x17c31686290b46185c5c282b105f231625c2d11b04750eb63078c712362314c3648849188e01ec0ce80d701aa017c15b83ad18ee18b431485a304761bdc3bd86d1017a185e073863d18b10eb662982b70c1e31c48d88849188e01ec5c2819d01aa017c34286870c2e31b428e85ed14be1a441a78c61232e312c07280bd0d9a1f1c3a9844107570eac1d690768c2f1b244248c4700f6067406b80c900be1a14857844d18d200c400f83a3076216c4632803f08160fcc3a4874b0f8e1edc34f86cf002a02f407f80e501be30446258bdb032204c2307c1bb037a31841b881bb18a61b244248c4700f606f463082bd0362312c072819d01ae035402f86850c1e08ec2d186170c5a316463b85b118d242bc6368473017a1b2c36687c50f8e1b0c37e923318aa0d342f6826e8c2f1b244248c4700f6312c0728c61033a017c16c839f131a42a463b861715691b2606a80c90d0e07ac0f8828118a9183e02f81bb037a31844248c4718a606c462580e500f60af40ce80d701aa1bdc378877b0f8a1b4438586c918b20e7c173898d0c5e183c3148c768d9306ec0d88c4b01ca2124623807b18a606f463082bd033a017c37b877b0da202f437a87b70dfe1b2406b80d5246631540f8834d04de18649055233909206ec623807b0362312c07280d501921a1c13e91ff050648645ed52318d2234b2917c68508e611dc8d3522d81ae035487d522b8bda345255ac2bf00be039c05e86cb0d9e1f143db870b0dea0b9c11d862f0c12168c55a50a98562035c06a862d0c52168c317823b21520b9a914c281193d489e0d881bd195548961fe840500dd1ece3e687b30c99488e1418268a443324c0d88c78a43f1a143438377146948763488cf4a437464438749c781aa032434381eb03e2271a90cc03902fa024a90bc62d1aa1485615c82af1a69484e06b80d508de11cc6d38dcb242316fc316520f8bda36d24e0c685138148361608d2ca4130e2c173514399da09146b648499092053c05b81ab036e06d4886819d00be314c6258c6118e247ec07291b118aa01f415c80bd0d961b3c3e287b70d721d2c9048c6d0bda450c63b520981ae035406780c900be1a14857844d18d200cc1d183b1048231942d191d988160fca8a1c0d701aa017c31685bf0b4631a463a84112285470e23c9100a34f32dc8578cb2909306ac0da910d00be1a1c6258c6101ca0af48e1839f18b20e2c8d383771091469e88681ab189606d4630838b036e31c48d8819d01aa02f436587c50e160b9c31791a6a38744340db8c71236206d463082bd0356312c072814f016e067406b80d50192017c3428687241202f436587c50d86470c5ed803923b23044083817502f20254049844f0506112c8e68c6d18aa17b4905d0fb18ed470e88681ab1896470c0a18c10a41301f403c8c55240f47fc5ed51b18d0a11c423a91b118d944ee00a80bd22761a7a381c6d104d21dec3815205a40a3262149c1fb052548161a68d2ca40711346a05201820a44523a7c7350e9d47fe0408687052a09f24b2c965017944f61a680bd227a055a8fecd0f069a34d28fdc085239d47e61ea821c85271a1c042829304fd47de8c886c6a3eb13148f9c53b0a4547c603e82688d0319c434051efa1ea041c0cd51eb86de0e328f2c2c30501473e34391cea3b71f6c395c7cd0e5547660a18c4aa3130204077829d2311474e3de873aa39f08041658280a38f047c0928954a34f443406b81b70c5245ae638869118ed450634087cb8d121eec3e687caa26b006c024819b02e943ee31e86288d0719c425f85050d051ace3598764a14f19dc8d348578fb61dce3e687728f7b1efc3de476fa3b232123afd13922811bee3b787830fc10c8e3e6875e82e70c3c19240b78646215c05b86fb221a05cc6304a779b0a18c46bf4a6b848a354a4e3c2811a2905ce89a86850cc21964345868706e245ac4c6839b073e06ac0bb8173225e00bc0ed82a705560a04122822301b20b3c2e2855306ee1a143438a5f14f2299c5358a710a7a17446e446fb816e32141b88323016e32148b5885719020acc345898d0736271c63f9149238e0a9463e825303e22e7413580e70df6429c17049c790ae02dc642898d073e271c1678a76931b1a1c4c64a7799321a14348908b1925271e05b8857064643ec63e8a77138e445c1cf50fba26a43ec8e3cc850d1645ac1528245190545ae34383771309271e1918857138e44d6345808501020a9c40b5117835a311a674cc990d22324a4e3c9c710ae320405b8c8505660c8c3458687130a216453c8c47027600bc1408c7f054a461c1118c970ba229aa53bc0b7190a1a1c8f689c7816e0ddc642498d86ee28ea05bc68706fe215c19191651902263405891c50d0e0e2405b8c7d056201848e28685224a44d406b819d037a31e48de8c9301d242bc647807f08e2442a4c6c9c3228202048e2868b21f6445c12282a490af0c8c4c691650646215c4c6ca7706ee33a416c8b891afe420c3308651049e1a2c2cd89c7049219644c68aad05f20bac55c85cf22d62aca4e3c2f50606271c4de85db139133a653b83771aa529de343898505f20bd41758a3b19d2471c3438a770ca2198432c868b0492093c2cd8a6b06e235fc2e78a7122d717142e4848b0c5133a63438383036a215a191c32322ca0c8c42bd1c522d50c8e19191cf0ca2) (q (ReplayFast.packedGroup 6 0x1a444bf4905a3f60e2c8ee8d148d570eac8fd80d701aa0b943148009138e07041cf8849033a017c34589c307161aac642808902fa065c153890493874524343914d147a2ae430c92051b091aae06b838b1b0a1aac239847723ad1aae42483ab23f645240ce805f22110b9634582e50c81183e3558daf08de36f2172c60f05ca270c1429118a34f1b2c05e5119875644640dd8ce5048a359288dd12b1ae94466627824518b9270e1d5860f23f625fe69286bd83763152172c68b0756035c06a862d0b7e183c317884923f645240ce805f12fe0a9c89582e51a4a347468f81bd08de271c88442e58d160eac8fd897f054e44ac06b80d50c5a16fc307862f109245240ce805f055e1af40de910705ca0e2c6458c8f08de453235ec3ab01ae035431685bf109247ec8a4819d00be369c6da846f22110b96157868b075647ec4bf82a72256035c06a862d0b7e183c31781c1109245240ce805f0d0a1a1c1cf910707160d348a682e5146a28ec387870d086e1edc3e38db91b421af437e841104d20014037497f8c1e070434389c3073e441c1c5837712fd441e6bd81bb18c129ae1c5834d12fd183e0e083ab23f6212406b80d501921a14345860f08f211c423a9157220246bc31685bf1b4236ac225912b088e469424e8197054e36240be8287082e23da307c62f10920eac8fd9149033a017c30789c7017a270436587c50e16482453549c7a42a0acc68a49c1817a442436587c50e16482468a828519a9183e1d5884923f645240ce805f22320e2430782af220e02f2307c3ab03720eb68fd8c54875721240ce80d701aa017c30783ad037206b41d586290c5e446c4e38c7d193a33d468189c100f6039405e86cb0f8a1c2c8d3920919e5469e06b80d521f60eaa4e3c0d507560eb40d6860f0192017c34389c7234e32f4072922d1a920e2c85481eb03e20a0469251a7a236035c06a83ab0c5a168c1d681ad10920674064805f0d0a1a1c8d38c7901ca455c91a8281006607ac2268b8500fe323a91ad14918fe48a60f88b84a2af1a14238847522ad469e88d80d701aa0eac31685a30c520eb40d6819d00be1a1403d9235245248dc5c2847108ea469a91bc0e70c7a328a914c0d501921a1c0f581f1245148d603d89c72236035c06a83ab0c5a168c314819d0192017c34286610cb21a1c07285c907d642bc91a81eb001e07c414091af08e2147405e86cd0f8e1b641bb815ca46b18bc5c2823b08e21bc43e2863d0e1648246a05233817a0e2c883d10705cd271e88d80d701aa0eac31685a3075a06b40dc860f033a017c3b78cab138e35ec03d80e5170a4896342847108ea35d490ed0af1ae5446e06b80d5075618a41d681b901921a1c90e82bd05620adc68a911b1a69487606b80d5075618a41d681b901921a1c67a82b9056633bc679911b85f209f21d5c3ad03720eac55acab5057e0b0467a4ab59a160af46c243aba2360eb40d681b90c1e21240ce80d50192017c34383ab1a1632646618d851b96440403d80bd0d961f1435c86eb156a34b4140827d03d607ec1418ced007a2e1403782130ba6373a55ac849193201ec0ce805f220202f436687c70dfa1b6406b80c301921a141a681f104d20a0c882815702b6000c28e8dbd0896113c8bd912b18190eae88d83ad0372183c42486850756340c6bd8c93156a34941a6921d08e611dc8acd1591b69487655a8d2503e22124649807b033a035c064805f0d0a02f436686cf0f8e1edc37e874b04de17b46da90af089a369c1d183b10b6247668ec8d94956b2124649807b033a035c06a80cf0192017c3428687050200cc0f581fb089a33946da803d08e62e1405e85a30b621b2c6d387c524490eae88d83ad03720eac55a921d246606e434889c6a46711e40ce805f00f606e45c285b10d22168c06b80d5019e03243438d731a2a0a040198402a43314746a04ab5875a06e4424869119090eae1d681b9035a48641cf84791092067403e83ab18fa321463c8c8103e20e2c55a521988f2446c424819d01ae032402f8685243202dc63e9233229231fc8df80bd0bda42bc22686cf231e322c1d183b10f6e32243a591d8a46721240ce80d701aa033c064805f0d0e0a048ff803303d62f7c03c8039017a2e1436585a30b621f1464592258d72489290cc3ad035a035406780c90d0e0eac90c8c9f050200bc09f521988f2446c0ce805f00f602f41d586cb0f8a1b0c1d681b90d2201ec06a80c90d0e345413e91ff050648645fa52078b8a10028d0c6911a290eae23c911b033a017c03d80bd0d9e1edc37a874b0d9a1f1c3a986cb0f8a1b0c1d681ad0372035c0648685075642bc225844d089e0e8c1d8912b240e48d49198bfd02fa468291ac07b19f22f9c01f817d012948ce02f920b8b62459a903c05f193a32cc65785b123b10eae03d84790d0a1a1c3488b891aea14741a7c5ed14be11041a783aaa3630cec83b46c98d0a1a1c3648caaa32f17b452f511b875a06b40dc860f10920354342868701ca039c06f8c79195632f46618ca317c247fc8958c9f0d9332dc1a685ed0a3a297a1d6c60f1092067406a80c900be1a1c6238c5318e201ec36491b1075a31541408033223631dc15f9197170a039c06f920718b1465e06b80cf0b4616c42018c68a2372124623860f18e2032406b868701aa0eb462a8c5304fa46c4364807b033a) (ReplayFast.packedGroup 6 0x35402f8685017a1b343e386d90dfa31a485792110d7a0eb40ab800f04de10be3508c76875b30ec35e81bd0a720d34883426d987606ec1d6922304da2414661426d875647ec1728bf903ee21248a480d70186017c0be826d08e64694636426d82fa02ec0a881530d0e43fc8828c0d086e10bc141829d149a09b467691370dfe1edc3514bf9a35e11cc69643ad987606ec0de83ab23f6488c1d6843da3ae45ba1d6cc3b0376488c0a9817905ca07dc42483ab23f645240ce80c30192017c34280bd0d9a1f1c36c86fd0ea60eb45f290af17f2330c9138cb7087217b421e826d089e024414180ad17c12fe60a98179037607dc42483ab23f645240bd817d18222f6c8c48bf897cb05e4659817b02fa30c45fe9189182e2f9466d43ad875a0eaa911c2e50756035c06a921118d130ee61d8c7118761a1428e9101215e31b2880c2e518d130ee1d581f705ca449c8fd897f109245240ce805f0d0a06e46b4834d057202f461d86cd0f8e1b6437e8ab902ae003c13791011b4e372c857920ea2030b94880512781ae035434290fb2386369c90986aa987705e41d591fb05ca25fc0dc8d6905720d344249149033a017c34280bd0d9a1f1c37e8ab9224e369c6e58cbd215e05ec0be8db5187630142f68c17050609b2893cd692203147434890ff8d0a43fa6b4c6851ae635ec857851d1ae925fe8d7851d1a490b9642483ab23f645240ce805f157244041728c9918fe35a415d80bc85cb449c4bf81f705ca31828b7cd1505763612893c97f22022ae442483ab23f645240ce805f0372441c68a8d85057602f436687c70ea645bc8938d74a2df21241d591fb229244040ce805f12fe2ae46c28d15057602f406b80c90d0a11348b783b11ae148861a68c54a42f02f436587c50d7201ba6b4cab91092035c0648685241a11348b783b11911306e227844a97f331545ed8c4f182e2f960f7922292ff0eac8fd8ab912fe2ae45fc920d10920eac8fd91492202067402f91d7017a1b343e386fd069a306c134828317c9306e55c8849075647ec8a49101033a017c8eb80bd0d961f1435c81f7000a306c208806e97cb485c55c8bf9241a0d341d581f717ca104460dc2491ad12f9642483ab23f64524880819d00be2ae48eb80bd0d9a1f1c36c86cb0f8a1ae40fb80c3048601bc0018039007a055c64d8c1b17c9319602f8c64a42f06c40d68ab922d548361d591fb1092481605b91bf1931480e6008c0d0a3a11062f68440a3bb1a446de497f92fe34b28ecc34b20ed1af61d591fb0d79475e15c920c97f3440455c8849075647ec8a4819d01ae032402f86850896116c895844f17f234b468c82c118cb45bc05e4bf9a20221241d591fb2292067402f82b9017a45bc6448bf9007231948bd81ad195d45be36587c50d72017c8a1c03f081601ba880cab908ee11d46e581bb18ed2ae691681f69387113468f4921a21e3592172d10f18b907de17281f71a6a06e462c41f7875647ec1728d0f1092320406b80d501921a14343834d03ee456c6a886292422353469e841108ea11bc6a48d410362112c8958ca3093a065c5f7861382fa24820fbc3ab23f60b9468782b9109232041a68b872292067406b80d500be1a1434380bd0d9a1f1c37e86131a7a42bc6a092111aa217b452f826f0a3e07d60fb81f520ed10e615c834d0022004c0ae843904dd184e42483ab23f645241728d0f0572067402f80bd0d9e1edc3a580d701921a146a684110c260fcc1d183a92405184e06b80d50b46169c90b42e590920eac8fd9149033a035c06a82e50c2618b431485a30b7e270c1599101035a06c455c8c6918ea44662088a7695731a2c1d591fb1092035c06486850d0e2ae46458da71a3a36ac238834d1b42112c8d2912b088e127414382a71b12105c4c04ab98d160eac8fd884901ae0324342868708ea11bc9108d251b9236d41a68411089644ac24e8c05054e2ae2880c9c30566035c06a86130c521a2c1d5862d0b7e168c172884923f645240ce80c90d0a1a1c63c8c9f198232cc1a6841114ee11bc65b844b225612741538be115730a1c4c04a7780be45ba4e1c2e5138632ac0dc8c4a938706b40d78c608c270b941d580090c2629dc1d591fb0012271c17288492292067402f86872202241405e8ab90d9e31e464f839f0f6e0d3451d874b0bda270a482c47312092ae60d882e5075600248fd89c714ee44044249149033a017c05e86cb0f8a1c2c3488d251aca091455c8ce4a20321241d591fb2292067402f8cc31a5a06c46e59101017a1b2c3e2870b22862ae614282e094ef0eac172800906e2184a4e1c90501ae032402f86850d2218544e181b1196e42bc2268cb307460ec41f9840b195d270e06b80c900be1a146da90af089a369c1d183b123b12416342922f08f211dc0d891588d5742bc6da4613995606b463042e58756035c06a82e50c5200243558613071629da309c2e50756035c06a8629001207041cf86ab120a47ec4e388492292067402f86850d161a1c4e18613193234b49028a6b146a28ec153910b086e44ac6de461390920eac8fd9149033a017c30949c390920eac8fd9149033a017c6c286138c26442a482c0d701aa18a453b82db131a035c06a8629075647ec3058d2d050a450a355c1c10756035c06a82e50c5200241cf91fb0d0e1aac4828a3d1572098c6968d1512ff)))) (q (q (ReplayFast.packedGroup 6 0x11ec07d9107089935a62d58dce8d531aa46c24b8b80be36bc8a18d9c8b4b021c0fb868701ba037c30b8281004a453a172c039012d055603d81f700be1a140aa82e50b4a021c857848717ca11346d38d250762365401f840b2256301406f8849055a0b241698d491a060a1c0f8826900de270e8c886fe9093021c2438685089a009c389c9c30c511696172815500f6017c6da84810b4a0ab416482d305aa0b3c6a48d031af6349407381f1034a1c4c6d38849086e47a2424c05f017a2e1436585a30f8a154435c8d9523963722389c46f170a16ac6e445a589020b946da815500f607dc34386290c7a352435e8dc91a4a169415780e70c5a168c02f86a51b4e484468181f122ce2e1437a84370f6e1bfc13746a581ce11bc88c45a5834a21222a3c3931ac9146e0fb912485cb01ec0d382e5055a0b2416982d50a3635a469a8cf5221e35fa28dc2e5059e0b4c16482ad01b2032c28d851d034e055403d86850b4a42bc225912b08b611341d1871319f2151c250849d22361a946c484171b551a96208840b1b31151e02f86230b461a942a38cfc8d4b017c23a86a5171533e607380df17dd2e2e02f874b0dea0fcc205916719f11c4e28e81a700f6017c30b91af1a32037c01c84750e25169616782d305920ab406c805f1716347c6a08cff01ce151c3108db9221e36842a88d8d007e105c03786b90f8a1bc48b385a52361443e07384750b5644622a3c1f10c46168c2a38b848e27102c90b42e58a3a069c03d81f700be1a1c17284810c5218b4317863d0b461af48878d751a3e35041c180e7055e0e24173870f0e261edc3bd86f50da2459c05e8cff08ea48446d0510f8d0a443a88dc6870a7a2912172c51d02aa07dc34284810c5218b431e85a30d7a0b94600910f810e113401389c2980307dc24086290c7a1af48878c0101b601a403591bc98033504345868718010b9628e81a700f646bc30b82e51a5211d406f82b322311af634380850502009435e4c018102300415382871015443e6a08d1f06d21a2c34380f901e232dc1cf910598020a9c615c28714d5270e342808712fe112a35ec68b0d0e021413e828101b607ec615415582aa1af406882d5220a35ea35ec1f70d0e1af4424c3871af51af6343834d220a34940128021050105560a9815500f6017c42489c3055a0b2416a82cf0d7a34549128d3501be00e414389650125270e24081f70d0a18a44e18087089611342529107804e036a4e1c8490a3a07dc34383871ae9212628e86850d0e0d3442480250042009c06880d30502270a882c1f70d161a1c1a68d25010a0b3c13e828103f61204882497f894a036a424c51d03ee1a2c343834d109225fc04282cf04fa0a040fd8be51b4211f4882c62901b618f4615c0f105552f963438085059e0a040198685090e113255cc5a3170921261a6851d02a6055403d81f700be1a141f58475109203e4240826d1a3e185c043844b01be00e406d844f012a0ab44b2484988ea0fac28e807b00be1a14240826d1a3e327c30b80870896039401c844f22f60ab415982e50c5109b624086610cb202148e782cf237507de06a80d7109207dc07380df04da32045ef912b21f64832526d1fb182d0eb631492110c7a34f2136c26d036206bc0d683ad22d63182482d12b18091b2661d8dbc8d7b35ec5fa851d2235185e6928beb0a3a44ac68f43ad84da06b40fb80d701aa185c31443ab8c7a2fbc6a4912b24310b9631e8d0e84db07dc07380e5194609b48878ca684db07dc07280df17c244ac1d591fb193e09b466186c9197a06ec625426d83ee039406b80d5246e18a20fbc3ab1092035c06a868505ca07dc64590af242248320fbc2e503ee21241d591fb2292067406b80d500be09b435e81ad035e06c41d69127017a1b343e386d90dfa1d4c63492110d0a31a48578c17220e31da35ec26d05ca21241d591fb2292067406b80d500be1a1455c81bd03760eb46158be5120a42bc35e91050db21f1c3668a4d017944160ad834d18c12f966158ab903760b9406b868517ca336c8578a4c99b732cc307817d23492f968828c2b01aa035c1d582e5157206f41d681bb04da07dc42491fb22920674061805f0d0a02f436687c70db21bf43a98cdb17ca42bc883cc6118da10e42204be59ae60d345f251058d7a2ae2615c0d501ae0eac55c921112092ae61d591fb18562ae406a80d705ca0eb435482bb03ee443c6894c2b95720eac0fb82e5224e09b442491fb2292067402f80bd1856443c0dc8c5c98571b343e387530dfa1b648a4819d0d0a30ac0ad81590022305c1a68d731b0a42bc2208d749857067406180c90d0a05e460b8cdb220a35cc65590af02f605f46ba8c2b17ea17b4028843f089e02a2882c6850d0e0d345f28a5f215e4406348920e99b7330c6c29105069a0a0c0ae800f04d1305e68a8bf9a4623492136c2e503ee21241d591fb2292067406b80d500be1a1413681af036235a41d6897f224e02f436687c70dfa2ae45fc90af182e07d461dc6911b6907d61a685ed0a3a147c1378b8d03e930c6638851d18d9305e6e5851d21fd2fe61248d5884db0b941d580d701aa1a1461d81bd03760eb41368905215e4844526cc7708e631b2482c1bb22010eb61d682b9057635cc9088d84875b47ec68a8d1d2422475a136c26d187606ec1728849075647ec8a4819d01ae) (ReplayFast.packedGroup 6 0x3ec06d410185da47ec03d805f0202120421e80bd0bde11fc6bd45ef8d9a1f1c3a9848105da47ec23f843882030bb416291fb001201ec0fb805f090210f405e86cd0f8e1d4c08081039a2a1aa46c283831ae9040603d805f017a1b343e386d900121a143438d89069a297c632815d0d2236740818101171e111c8ee85ef20ed36263488d8c99b71d2c6ba4ca7a3f600240fb86850aae26c634286871b4e34946e590af069a465c6da48b38d9a1f1c3a982ed23f607dc34285a58aae10e6004807b1b9634942d28db507070ea4220434f834a069c6bd42ff83ee0b1c3438383072644e465342ed85da07dc163912485db00240fb868505fe03ec1a7846d21f64754176921c869f0bfc0fb8685069e36546bd434f85fe03ec5c4800900f607dc02f86850d0e069c21c90fb156a1aa405e86cd0f8e1d4c1768d7300d642bc6ba874b01b60b0c1a78d148e971a14042922b116d0bb63548cf50d0a198432c868707d616c42e688b111662d6c52e80db0c160b0c5ae8d1505da098c4d8443985fe33d403d805f08f611f42408d751ae62ad435483a90b6202f436787b70e960fcc2088d7e85ff07dc34282ff08da155c21c46ab8d0a11b40fb85530012053c3078087089644ac223908b0aca126c0cb8d8919b6369420a893c88731a1421c91c31b9611dc23986ab241d10e623690fa85ff36ac91690fb2422069403d805f245a43ec55a80bd00121a1434382ff07d642bc21c922f069a440452f522f80d607dc2d7c6911a4a03ec9134439834a01ec02f80bd0d9a1f1c3a986fd0db2002434286871b1a43fc07d834d03e210e421d884f02b609a4227809102f20a0c0568c0c85ff00240fb86850cc2196434385cd241e16bc2d888b116b629741a686910c16349417f8b5c8b5f1b343e386d9034a002403d86850d0e2e3c6c6834d02ba297408181010b5e41da87dc2c921f548b62408ab5245a11f4907522d8cc219641f585cd242200243428687245a16c41bb8a5ca45b069403d805f017a1b343e386d900121a143438dcb171e363423d91dd069a48a652f815d0bde040c08090768e931d243e38752a44f021416180daa447021c22542ff85860bfa90cc05f017a1b2c3e286b900de00145c242ff8d0e021413e82ff01b5484668186911a15483e6d386911b5d483667782e517cd47fe6b48d0aa3d32fd41728d148a370b5428d51d78d0a475a8ddc6610cb20ab48dd51d7a11632aa8e7c687033e0e1c65551b18d0a422a8cac6852313021c22650fda1fa036a539c68722ee29ca659d15f196545ee03482c501b544de342908b1945446e342908b193e0b945f04a479a5a0b9460649818cc2196488d4613810e1a14242844d076207dc2a9844b069a09841b4868b0d0e44dc895908b0aca128424d82a7073e184c6c88a4713020b6c5174d91881e102c6c84613829e065c3438d3917de328c2058612a2df0b4c908514786d21a143438d3d211632cc1cf9143871628ea89bc6610cb20b24316915f0b9136ce34281f708da154c237908b0aca32dc0a48db29573017c55c5127a32a48a288dc2c9237534660438685090a11341d881f70aa6112c2168369029e46bc68c8477081634b489588492116126c5f581970592327c1cf817d1a1e0e2c497511183ee337a004cdab0011441e0fb86850e4e33f2375c0850d9a1f1c34f86cb0f8a1bac03d805f0d0e09f41408283003a00bc0f581fb198a00f400a821101fe0c7c09a8c1e9b7307ac5c2485980be21626d5c1f71b331a146cac47f0aad3636696808503ee1a1c1618281004a00bc53bc13b18ed241642a826d1a3921561f5846f04da347a35ec2b3057a33ca0aac2cf0d7902ce34281f70165054634280b3891a155a004c68502aa151405990af1b4e054442a85a51af600240cf91108013372c00482bb08ee01ec02f81f110b316c45c245a590aa01ec0d2834d0b49215606f89048b4b372c15d8685215e369c23b808700be02f436587c50d8616946a4912b08f6306c60245a58d0a42bc2d281f7058a36122d2cdcb1b4e07dc33086590d0e340c2e685b110aa07d60a08c7082a305542a28dcb0d0a02cc8578da708ee021c03d8d25239e340c15f85b10b4a07d46bd81a502a116962a28d250166039c2d282c31a9105460a88685215e29dc6d341518d0a42bc6d3840b088e3652059c1550a8a372c03d81f70cc219643438db502a2037407280e701be32f46a48c05227202046bd82e51a4a17b41a6885901660b1406d847d1b4e170c6e48a718b4e29c2059c0e71a92037c60282e51a4a02cc6e58d0303e209bc37f87b70dea36342d48dc89b1b02cc02f91669243340c6e586610cb21a1c6d385cd0a8f16c453842e5858647fa0a8c5451b6a05441728d7a8013340c490800885cb05542a280b103ee1a1c1638547070507d60fb914682a305542a28dcb08e601ec02f81a5058202f436687c70dfa05448fd81f51a4905460aa85451b9611cc03d81a500be0b0405e86cd0f8e1bf468181511a4a17b41a681f104dd05462a28d0302aa372c239807b034a017c16080bd0a3e05446a482e50c623722219c5eb20ed0b9604282c1171a1a1c884828304fe07ac5c285ad2361054604286cd0f8e1a7c36587c50d86151403d805f0d0e0b0c8ff827d0502301414181eb00720b94049843302a2005260dc28718360b926c2c0870d0a)) (q (ReplayFast.packedGroup 6 0xbb68ad8d508167001c08081f702b6345417691af08e202cc69242ed88ea215468c8d2482b711b40aa401182aa343a003c101000e02c428d800785da0404004807b03ee017c342918b000e47ec4e380bd0d9a1f1c36c86fd0ea60e04367838302b61aa46b990af1aea1d2c2f68441087e0044009844f02b209ac0bc8283050e2fd407880ac82b731944e3918b00f61a14343834d14be213c0ae815b001e03fc0bc826905060a1c14291a50dd61a442f689b122be36821c1c6cf0702462c03d805f05da040400391fb138e02f436687c70ea61b2c3e286c300121a1421c86a9070635d4043912b08f6306c5fa44398d9e0e048c5807b00be0bb4080800723f6271c05e86cd0f8e1d4c37e86d9001207dc3428687069a213c0ae815b0022003c07f817904d20a0c143828508721bac34885a48dd7310c6068ced00ae2e1a21cc6870d0a00241a6884f00f6031c23f847b0872480c34880a71886015c67646cf800e47ec68a8381020201a400481f70d0a0dc490f839f211605048b54381a31601ec02f82ed0202001c8fd89c7017a1b343e386fd0db20b4c1c086cf090218b48b785a31ae644646bf46cf85a601a4004807b03ee1a14343834d109e05740078269050e1204424862d01b630042d180f1181245bc3528bfc87030b4c8fd84810c5a45bc2d18d1d223234a2003d18b05da002403d805f0d0a203c55a80bd0d961b3436787c50f8e1edc38586d90dfa1d4c37a86eb000e0e046b98cf50d5242bc6ba91670882168c1d385511ae10e06004826118ca2ad48c5807b0d0a1a1c1a68a5f02ba003c1348287234a0e045be8d0a8703462c03d8009069a057407e86870d0a21340fb805f22ce2d7453b40078dd6462c03d805f101e2ad405e86cb0f8a1ae40038d73116601ac1c085511ae200fc6d540078dd6203c0038d0b220e3312003c6eb231601ec02f880f156a02f436587c50e160bb40048b8f010a2e2c6d280d101b2168c0038b5d8d0a1a1c30a861116ba297a003c2ed00f6017c05e86cb0f8a1ae487f8daf000e36ae037840508012e3e375880f001234b46d58b8e9b4b021405e86cb0f8a1c2c3438b8503d60dc413f828305c12e2e04282ed0d0e4872375d18b00f6017c4078ab5017a1b3c3db86f50d9a1f1c37e86d90d961f1435c82ed07d61bac5c5834d19ea482c3544b8b8cb219842e6800900f61a143438a5f109e05740ad8a5d001e03fc0bc861504d2310c5c58283050e01646068b8781e2029a375c659101e19841f585cd156a462c176800900f6017c34286870dd633d468a86a9010a16c45ad8b8503d6182c13f828322111bae407918b00f6017c55a80bd170e342c67786eb222233163488d028dd7036423d86eb075233fa5c3c80f231601ec02f8ab5017a1b2c3e2870b05da2e1c89c86590cc20fac2e680090d0a33142d88da50bdd331603d82ed2222372c8878dce970f203c8c5807b00be2ad405e86cd0f8e1d4c1768687019a036423f921d1a5a468421c480fa316040403d805f170e203c90a80bd0d961f1435c8cc51ae633d40f88ab90aa235c48e58d7e998b01ec02f80bd0d9a1f1c37e86d909020bb400486850d0e0d34427815d02b6003c0bc826905060a1c1428cc51b13017c05e86cb0f8a1c2c55c837123cd203e240810103ee203c0aa8d14901f462c5c3848105da040403d81f700be0acc05e86cb0f8a1c2c8cb91af19de3624202880f0c5e0b9c9048d290712327c20c80f92356348a407c07b00be02f436687c70ea6120400486290c46031455c84b30026203a8c5c1a5033e475c1a74b87970e040490a82ed001201ec02f86850d0e02f436687c70db21bf48dd8cf5069a213c0ae815b001e05e41348283050e0a14662cbe7231633128ddc6cf0f6e1bd436587c50e16120402f91670b4616ac311862f05ce0dc46bf4b8787d60bb4240826d237634540d28d89082234a2176c10105da02c428d82ed82020bb46d58d9c85db040469a81a5170e47ec1764b878202120469a81a5170e002403d81f700be1a1434386bd017a1b343e386d9239e454c0aa8d0f23fa48a28e7c1011a6a06941f5826d05db0bb468751538d0a454a003c07b00be02f436687c70ea61b640048037000e000c01c843b02b2473c606844f02f20a0c057521d84fa0a0c8e7c07b00be46c61b8910aa32f07dc0aa51398c5e0dc41734da58c162d6a6cecd351b1b35443488d4885db01ec02f8101242a02f436687c70db2098400481f70d0a1a1c8fe884d02ba03f41764d8980f6017c05e86cd0f8e1b6436587c50e161ae40048cef1a2a486403785a30006188c0ae862f16bb0dac17345ef8d0a2d8430a8b5c85db04f462c4101801207dc34282d905da01a48fd82c5020211b42f783ad1b121aa407d80db0c3222da6c4d1c3001207dc4d88ca7a2be1aaa2f7c46d058a0fac6c290fb0c1d040617682c503ee04040d291cf227246c41a7410185da0b140fb8687070e040417682c523f601a416c800903ee31941d68cdb194e17bc6c44cdb8d5203ec6c28cdb01b517be34286870bdd36268d08d2c98cb11fc240843d11662e3e34889b0916711f46b9443d890211f46d7410388fa3472080c2ed058a07dc343838705da0b148fd800900f607dc02f810121f610f405e86cd0f8e1d4c08188b305da0b1408090fb00d200240fb86850d0e36242f7c34d109e) (q (ReplayFast.packedGroup 6 0x17c14191b083eb44340fa8c768a93001c0fb8c99085e32046478c8b00fe11cc2a4915f00111526073800700be02f436587c50e16311c0738085000e07dc3438549005e041413f828118260a0c06282e10286051c1c48c79235632422a4c1f700d604f221ec155087a47ec2a4842e8a37146c63b46139a82343c2f68d50887b001c21e800908fe1b3a21ec10302aa2ad430986850d0e020c0fb8177005e44342d2855702aa2ad40818613221a314c0aa8103156a184c88686a10d560fac307861918b24734141843c8d4301fc636443d87d6196433085cd00be10f488591090b620dac8bb46198c261aac1f5860f00be1a945fc843d00fa449a2d2c68701b21692309c3eb0c1e001c3428c99191e31f435085b100fe001c64080e72232325a0aac00703ee1a1434384810c26055403482d322de322c041913302ee036c08386ea82ab1204367848103ee1a142ab8103090205548868c53020612043098155010644340fb91330d561a1434381770046041c30c82cf00621af462a8c69080631b40f8807d157211c4638461983ee1d2a0aac6bd000e07dc3428c8f18fa155c00381f702aa31fc0f8807f1902039c0048c9322ae3622309c48103ee1a143438619010644cc0bb8023020e184c169874b81b61bae07c80f10335184e2408619221a1b3c08186ab0c260b3c3528c6c8d9f001c0fb86850aae0022355c1f701ca039c8ae8cf88d4b0ea4237807f0d7a443402f80bd0d9a1f1c34f86a518a61a14343808303ee05dc08380fd221a017c0f8801500763042352d10d18a918662408103000e1a146408c8f056601fc30c82d30c5a168c64b86a50d430684004908b18f118660818007190207dc3428557000e31f403f82b30012324c8878c968c270fac8de45afa42a271c6874103800e040c3b74549a21a10f463681f5a21a001c28d80b68207040c0fb86850aae0044081800703ee1a140fa8087089a00c487a8ce883eb00440818007016e07dc225910d03ea0b0c5fc86a1087b443463b41f58d0a1a1c0fa442f800e4812081c007016e07dc06c842f23f6152421e81030bda361423e8da08a930364069801123f615243428687019a07dc0bb802f0482198432c83eb0b85152600380b703ee32646c291be885f001c23f80d9019a00440fb86850d0e15242d7910d02ee00bc1408d85085d16be23e8c8a8a9303640fb8d85000e00240088ab501b203340fb86850d0e15248868177005e1696140842e8a9311b406c80cd000e02dc3438c9918fa323c8df807f05ca0a045ef81eb01be2162217c007016e10bc62a451b8bda3152225c00719d1111e15e8cee870716ac64b41f5810644cc0bb8023020e07d406d42ff9916443463441f581de03dc0cd41018e8e1ae2008c48121f500260d48c71221a324a003c1f7000e0374004801119f2020405880b385aa120487e40118012001c07282fe8013001c07380e50022040405981f70012004434286610cb207d403482c51b0a0e0c3548cdb1aea11f445985ed1afe170c2d38b5a870707dc004800703ea0b146c280b301ba1a14343834d14be213c8bd847f220207dc0048007002203740fa86870d0a213c8bd847d0ca2198432c868b0486166c6e785c314b629742e88a6283eb02cc0fb8009000e037c00880dd0d0a198432c81f517ea1aa4040912b1aea17b445a82ed08fa036c1788b610c224612176ccf50d521a1433086590b9a35cc2d88b5a83eb02cc1308009000e004407286850d0e0d3452f82ed07d642bc0fa86910bda26c48458cb683eb1a140fb800701ba1a1c00480b3069a213c42680e50022039c13081f501b60bc41778a61146a18dc3d787410e7e0e42176c6870d0a0024059834d0022297c33086590b9a297430a8d0b1ad236ba0fac6870d0a297c330865908fa31942e68a5d0c2a47fa059c00701ce004407280b3020344dc6ce40b3800e037c00880e5223647a4526800701be4834072911b0022291c0fb800901660404907806b0b5d040634286610cb20fac2d885cd116216ba059c0090022198432c847d0b9a483c2d880b30d2210446e440b38d0a2d6c56c860b092e17ba008c48121f6001c07381f70d0e1a1400480111a6a0d34426814118b1001e08080070162146c003c007020200243428687016607d48e182ed07060d3452f86191b96422c1cf8cc308830e2c51a4383800e07d48e1868523aa1aa46bd90af08ee1aaa0fac0b3000e11b40fb81f500d245bc1698849070635cc2378d74870711b431481f7109200243428687069a300452f884f0862036c2528a4a83eb001c23681f70d0a07d491285571af507d622083830166040400481f70d0a1a1c1a681f521160e7c51a838b196507d622386870d0a0024059834d109a07dc0fa44478a92001a220c3830166001c2368009029e07dc342846f08ea11046bd8d750aa6475c84580872256111c22585650936065c5fa8d9102fa24f2220c00708ea11bc0808009069a11043098db288830984342868b0d0e36d489582a7180a0eb614389828707001c236810103ee0e0c16983ad109211bc6a04383820234d4059800703ee0e0c69e915308e2457c6a4443f86e2487a1c1c007020211bc23a8d410c263522059c00708da07dc05991c3070211dc2398ca7070510e61c5921e87071a148ac438183ee1a146e585532116159466181491b89) (ReplayFast.packedGroup 6 0x1b62007c00301ae035431680c3019e198432c800f037609a4137d183088d09a60fa839f0006035c06a862d001e06ec21f85a30d7a069403d868b0d0e0a9c62a834d18b209a464e8c2b17cd09a6030916703e2018437b86f50ef61edc36886ff04de09a421b8287215602f21d6c68b054e001c5d6860f1761003e0fa839f0882151c1d6834d001e1aac681851d0c310eb60078cee8007000c1d642ff890203cc032807505fe079a1d6c007178a01940a08c6c85ff198432c8421094e0bfa149c6850d0e28d42a28db482bb347c6a0868b0d0e4412001c1f50d0a198432c868b09021bf484580f900061b64176808102ba019402483ad0d9a0a4a1d6c0650d0a422c0a08c3082bb03e4342908b03ea1af40038ba9088e423c0f88293087e019c040834d034a01ec00386510cc21a2c09d802f003603f40ae86dd0f421c041348283050a02ac5d28465068a166411942ed869a07d435e81a500f61a143458687054e0eb4176828701c6260c40489850a3a10dc68180bd03e21c0a1d6c0070d0a1a1c84783ad17251b661a686852116001c34586871762352428e829304a60a94666898305122fbc0249113210e426c6118d391a8a1354528400381f21a1484584810d7a069400386610cb21a2c5d68d0f19de3494032806108e21474149800301020124366c07504a6108415285c9015612743114003800e2eb403286852116349407c807b17d6038c05e86cb0d9a1f143e386c30db2000c0f0856b1a46137c62a8d1d027a00c4842400381c601ec0bc815904a6000c66480928dfb12040fa86bd034a01ec00386850d0e0e7c37e8ba919de33cc64e806501ea0d341c580e9108e28ec51a8435086e147451880bd1a061b2c2a987c50ab2126c37281cf02f605f460f8be700a201d237ec4810d0a155c007460f800e1a1c5d08c2b1725003e03081f5073e1af40d2807b0d0e11042a3860f069a1aac30c851d197a0e2c0748a3b086e02f436687c70db21bf4007828519ca094c6b2461980920e7c32886850cc21a2c3438293146a0e2c84382530b3e32bc64d861919811aae02486510d0a198434586871a921474149908704a634e42cf8ccd1a9a18662c58a5a8c1f02241cf8d0f193e185c21c45478d161a1c15381970a8e0d3430786190a3a32f46158c048c331a143438a3513060e2c1438be08c1f1a143438ca317de35240be851d1249151e3428d0f17d6327c692817d071614744994441800e1a143438bad17622e84847834d08810bfe2e4862285db1a2c15386850d0e2fbc602851d130633241298293873610fa0fac68705da032406a80c301ae06740fa8c85191e31f403f8061057a00449028c9905260b9413e847318f62f7c141804305fe1134070911718f10bfe0038b9d089e1144644842703ef0be425941f585fe0bb432c81f7002207d406b80cf0cc2111c2109206870717b48f641f785da06ec0d680110d4a09541ce81f683eb07d417fc007089507d617681f518da035c4c08dbd037630ea0fac2ed01ae260455a860f22d201ec0ce80d501921a1c0fa8383036231dc17f82e5050207ac6298c6918962f6c2d880e117090bfe32c86610b9a1a1c17f8cfd19de341c1a685ed14e10e0e0fa82ed01ae260406a80c90d0e0e0c60b861904f907d617680d7130206b40dd86a504aa0e740fa843e85ff48842a342ed85da001c17f42ed85da1aac630471381f611f406d42ed8d0e0bb404282c305020094375868705da0214161827d0d56186661886188de317ac8ec46eb81f61b3e23f80da8d571a1c17680850586169414046a5800e2f54350c6911799186617a843e8b4b00bc012813a889b259404b42ed800e45840089205089a1694225868505da36f434887271b690bb61a686850d0e0bb430c851b14bd1866342855718610bb624482ec8b4b001c2d2844b88962ee22d2d16118da113400892051b320e0a2a4c371123d151e3438c6918ee146c2a3444da2c231521a5c34b0a3e10ca225c2551aa5111e0038b9a887b0bbc06d442f85e2036a1c1c34d070617b434889208707196433085cd1b5e372c28e838285db11f417686c91ae90bb61768d7b1b960d342f6892085db196433085cd0a3a31941c182ed0bda1aa21c1c6850d0e0d3434891ff14b90e061c082b9056e33d21c0c4471a290bfe5ce8255190507de003843f211e09546ae81f58a3a35920aac51d087d003e134800f03e2057467f851d1a05001e00391c50d0e07dc1c3800682070b1c1c34007800e1dbc0fb8155020601a40fa8685010e07dc34382ff0706001c62342ff83ee44341c09195006204f20fac069090e0b4c38941038d0a055400381f7020644fc00441038d0a0554857800705fe040c0aa8685010e07dc34381f5070705dc018847b089907d635e81f5085a001c02f8c99190231f48c7847701ce0e048ca83b11912102c90c869d001608ea1c0c485089507d634290af000e07dc02f848717ca465401883b121ea32246408c8b18fa31fc01f840b01ce01bc35c87c50de20e0c8b3415582aa07d48fd842f221a31b40aa81f523f610bc8868007016e47ec28d41f5887a0554081800703ee1a1455a8549221a07d4004872718d107d60818155087a2ad42a4910d18da055455a8103087a1524041910d0d0a1a1c0fb8177005e16940fa861908e211cc1c04619a39a1aac8868c5900fe))))) (q (q (q (ReplayFast.packedGroup 6 0x53c05b910d0a3635720a8c04b01061a143439134817b0184629400f829e02dc04180070d0e2f140088bd50bda2eb41618281005e43d40db86a08007001c001800f173a0934641400f8006001c05e800f000647ec342868b02a207d4134824d048e0a946ae908b069a1a143438d311aca14744c1828519a109a60fa834d02a2003c00191fb000e0a4c1348245176909a60038bb10d0a1a2c3438ba5054a09a216bc069027706b409d4293800e424a0fac00323f6001c5d6824d1a250546001824b02a105760d680da82ab00cc1f34151800e09245da400f801e000c00380bd977209346a9400f82a20e7c00191fb000e1a2c343800f178a350465b8d1f02ba0e2c1a68a3b052602f46de860b0c8228f205ec04923f61a2c169848d0c520d2c12382a4801f05441cf800323f61a2c343800f017a055412382a505ae0e0c6618ced050a29aa0aac1a5073e47ec2d791490d16343c6968c9f08e603a41c582470c8234a4318886b138102f60018151073e003c0d291fb0b5e452434582d300121204314862f02aa07d41a682ff049a091c21f82a507560eb41a580bd0872328c0718be0887303a40708bee875b11bc21b91468757018c6ac434b81ea1a1404080ab0942153a05ec0bd0d961f14361834b194633345f7817d00860a24049434b9992442217fc6850d161a1c025804922e6013c5eb846b124a24a421a892283eb343c64f89051a3a03a4031923282ab0b4c24086290c5e03d400481a5073e47ec2d7914900d21a1c2a380890102036c0df843f0a3a185c1d58cbd1b4e484c1a6838b01d2018c51d914d086a0a0c5188917093a45d2007d1fb000e1a143438bad17622e8422083ad069a003c1c582d3091a002451d8a350c522f0421a8a3117a212742328a2f08122ef20a8c003000e0554001800702a20044001824b000e2f5400391fb175a09241ce838282ab092c5dc415184962f12004c48b22dd000e3428155211605540018c8f00fe07d46428c9300121a4464c4009990a0d2c6418c7d1902120464991570012001c5ce80f300ca1af432886610d16094c0f98c7b192e166c644858b02a210e40718bdf009201d417f842101aa46f221cc1ed00c22e1488485a3050a10e4316415199021204345862f02a218a416f82dd059e0a944c5434b98fa32046499157190a00240038b9d01e6018403286bd07120e6c1298c7b06962f7c024909b00ea324421084df191510e61678c7e82ab000c63e8061191e01fc0fa8c850d7a320405b8687073e31e40d0838b01d2055421c92051932021423980bd0d961f14385910b24120a0c3048db904fd10e66428c7d016e147c21b84388a3f01fc30780e903420184919426d810a41d20aac1f50006321463e86bd190231e40748c8f00fe06840308c9322ae02f436587c50e1648243178151193218c464b415180c212043148623059e168c91a400383ea1a140018d7502aa422c30c826d03620542136cd7b0a3a354c0038bb901e6019432886610d161a1c12981f31ae2167c1368cd51a6a1a143458d15054a0a144d7858b1afd07ce027908682ab000c0fa8d75195605548ea86a91a6a03a40cf8cf5056201845c4807b0cc2196434586410b8a35fc2f785a9233a147c5c285eb03e641da30ccd7b0a3a17be3548d350cc2196434586410b8a35fc31885ee8c270b3c316460f891a1a14317862901aa155a136c085059e09b41408421003a01d20aac607171243e2001c68502aa422c00143838d0e0d341c142ed8a3e41da001c1f502aa000c1768cc505da198432c868b0c8217143488dc90b520ddc539434b8516038c88542ed98ee06b40038bd500ca0502134c28513050556001826902aa47746da81bb18d9055613480d5019207d41cf80030d0e05540dd82ed04fa312c141843f0d7a069403d8c59071603a44c6843718a6018488542ed873e0b5c625838b0a36263216bc6870c2647f48f6415583ea000c0aa8d8c84d307d400186bd034a01ec34282ed19fe350465b838b01d20b5c8ee8db50aae11b413442d79a8232dc1c58007178a01941cf82d71a3e05741a6808101d61b3c14942ed83ea000c34282ed1b2a0552134c061010a1a1c06c827d0506442a0aac1f500060554352834b04d248421a5ccc30d2232f2134c0eb00920e7c342838b04d20d2c550860b22a22a8a1a5c39f0d220e2c03291810a3e2e3433086590d0e17346d385b114721bc455942699b96147421c4155873e065c134839f02aa32f2134c6850d0e0e2c1a58691171a09a4602434b8d0a372c606851d02fa24ca176c6851aa21a446ca8d4884df018411d426982fa24cc48f834b126d003e003868717aa2eb45d085ed069a450a001c1f50d161a1c0018085059e09f4140802503f60aac00780ed2372000c04282cf0d0e0a040078033004a198432c80d70c5a09a40d68446801f07d40018085059e1a1c14081eb006600943308659001e035c316826f04d2001c5d48ba1234601841c590a884df00cc01280070cc219645d88269a10a1722007c68b010a0b3c343827d050207ec15580250506056c35e81a500f609a4007800717522e848d180610716442a134c0071762003e07591b8800707d4001800f19fe09a40d68c6c84d3347c0f880611a8232dc1c580e92151003e00180d701aa18b406180cf0cc2196400781ad036209bc0fa8c5505da) (ReplayFast.packedGroup 6 0x2fd6333859b0b32016c1d983e097df13ac5e2cbc509b12fae30585f497cf43443964be586c22f8632b868e97bf076c1ce4bdb86d20d823abc6f70ead2f5e3bf855a97ab05a42984bd18afe00d25e6c53d14b614925e4c53d0a492f1638687c120b52f0652584bf177b1dd486884d897730c0c1d04bb58afe15f401a4bb189fa136408c819b0382158a5d6c78308a92ea682d91d3071d2e960ec81d301b52e863de905e973b0b6c1474b9b824e061a5cbc70905212e4e275905a971f13ac8404b8d844e0cca5c5c07b00fe2e262628526970f19e43474b858dc61a225bec67716bb1f24187872906ad1f2e3e5867e96b70c3c1ab4ad9859e2ae60fd827a956b01fc03c8454956719cc36b4aa3868a1b0a53bc07f00fa2932539c6730d4d29c63de879894d713c4530c6712101297617a839a94b71dd4528c7bd20b529362b985f6949712fc2934a47859a0d748e8474d80c21d348b6912322e2002c1374a3d80aa02a251cc3a9082204061f9810100dd1b3e0d880f90d9d28c601f80e7082e01ba4e3c2c90c7a270e24086268a53180c23541158a5204524e0c0c7018a18a24d8c113062605ba0fec66d03fa00d42be8232935f193c347498d807a01ba4c5c47f0aa926162da85bb0cd9260e163830887770eec1dc866c9303118c34742b980fa0ae489e4965a23e09ba49ec3b507c1249620f840092471d643ba8520924307fc193491f80ce06e406d415d80ce057248bc0d503bd24162b88590916b18fc34748b38bf61a3a458c34d034a055a435c37b01b51bae16381bd0dd521660de884e90ab04c409c8109066511060dc806708811f4624687d0909f0b5484c484d89121002424c3af09120fea423d04b08f24122407c30f06a1202623e87d28fb311f41fd47d58e521f223e9c3af07f51f4616a862a8f9b00bc11947c7875602aa3e2c1ff23c11efe33d83468f6f193438a47b585aa0e123d8d09f0b211ebe017810f066a08ca3d6d0bb0b311e8e078846501551e861d783e48f37434c3914795938601ba3c9c73f071d0ed61da83b30cd91e4639087148dff0a8434746ef84221bbc37f478f8e6a156a3c5c0e300860a2c3c0478988a61e0e38386d68f0301e48aa444d80f211323bdc06117091de603090a88edf012c09a469d80c61a723b6c2b3241102ce0d780b28ecb1a1c858471380d61c4a3adc2b7230d01be02f806e8b2319cc2c8415780f6055a04bc079012d09ae03e826a82b301ec0ac43f380c60fca049c079012510ee03f843a812b01e404a43278cee0c9a192c67706490ca633b832889bb19d426e44db8cea136a26cc67509b1135e33a84d68b2719cc2c9458d8ce616322c7c6730b1d1d663df87b48ea71efc3c747518f7e1db2392c7bf0e491b563df86d48e971efc3c446df8f9a1b7a351c7b70d451bbe3db86ee8e8b1f148d3469b8f8a1a6a3a0c7c50ea11cfe3a0873e8e671d04399471f8e821c7a384c7410e111b8e3a086e28e6b1e0c3c047278f061de2386c7830ec91c1e3c1875a8dc31e0c37047038f5a1e6a380c7ad0eb11bf63d6878a8c9b1f6432646f78fb21e5237ac7350f451bc639a87928ddb1dec3c846e98f421ba234fc7c70d3d1b763e387448db31f1c37646898faa1a2236bc7d30d111a9e3e886888c9b1ec432640158d4e0052351c6a300291a7e34f80148d371a6c00a41738cee05ca368d1c522491b3604290be8d97021485c4279810a09e2364c0f9212102be04080ae81570204055459b8cf2166a19bc67b066d11260438448848301a41204281810a0a0213dc08504f509f6042827c8d8b0214839427f810a09fa1b0c68706c114c634285308a671a1429945358d0a14d2297c6850a5d0ff603583fc80eb019403a40a9810202a2053c081014d02b604080ac827b019c09e45998cf216622d0c6790b41167633c859c8b3f19e42cf43358cf60cd219cc67b06710cce33d833286cf1a1c1b343638d0e0d8a1afc68706bd0456041811482e3020c0b8416f810605ba0bac08302e914de342853687ff01ac1ff440180d610020fac08503e91b0e33d90a28d7b0edc84e46ab80d24152354c00717a91a960038bcc8d43001c5e44659800e2f1230cc0071781185e0038bbc8c1f001c5d845ef800e2ea22d7c0071749159e0038ba08a8f001c5cb451f800e2e7228dc0071771112e0038bd088830b548dc443f8bfe1a3a21cc1ad086f019c8964403820a04fe033813e875b1eb438343ab88ce1a3a09dc06702750e0e30182a487030acc074838b05c1050603381ad02810d2e83c905285ff06c42b381e085cb01ac20140b783621552007c7c50dad000e001910d18ba003c001910d016e31b211dc07901c60a2c0218092816f4434345807f0526093412980b7035644bc89982ab02f2062c8e68381017a314c62c8c75189e2f6c6088cc903da038c02080930d8e1b143db87c70dde1bd438682130476173c17140b7829e1dbc1cf910d017a01fc0a780b70d7a10fc21b910d1896316462781a101d20e2c8858283050a473462a4293a21a111a134c03107cd05de04181b70dd5003e0018007001e112c04186850d0e06ac0bb802f03ea053c05b910d0022422c28d86c883eb1a1c8f24151800e2ed2007c0070896000c33280830ca21a14343800f02a20954128833303ea0b941618281005e05d409a819a83eb000c008800f04aa)) (q (ReplayFast.packedGroup 6 0x2141c38fd69b6715d483b4daf908a049c4024dab8cea369e1888da586ee33ba473c0770196032418188e69b43046426c48e7870e0e6a457c8e70a7222bc681c087010614ca473c0771a2a033406580c9070e155404280831f1240141a68f20915f151429f88ae91a7439c2ae48a58d5e31f2445c5db2281214e8308694907f1c3426b483b8bf21a3a40fc43520a5201e0e0819686e7416c67a87ba85ff3b2475e817d1c8d01de03b82ff06e6207c1a2880706222034282812510670c9438f87c320b5207e17a8d9d0102021415382a30c061804104881f11a6239c4458573068a20fc8f1871b0dfa16441e588a4903f08241a2905f0f761e1c38b91e31076340c419480b8dfa1c6a1b9c2ff00ee0204042880b1b3a217c1b987bb0d02176c17a88530fe3088c151437385fe202c03b83730fe21c5c40f4d9d8102021417e8d4c903f0d1440f8d89861a214608f83248fdf0c3419243738ce234b41b988510412212c08c8331103e0c343f7832690970204041819885ff01dc17f884a9a5b02040418d8890970d1440f830d1a5a1fc408f83250e3a1c34694884a9a5b207c18686710102020c04581db10a241fc3dd87171053357419242ff85fe0d143fbc019010200a404187f5826a06623f7d0ed20fd0bfe1a280771a2a34b41cc82ff005200640978081010a020c3fa882885ff020404280830fde0c4417f8da106ae39947be872d05160c1c8f142ff89f2368405f8087010a020c78f8f1d05fe14cc790851d0fed34b61a28d151a5a36746d0c2630ffd36760148019025e02143fa8ea69a5b00a400c8345025e345404080831a8a34b46ce8da11cb134b61a28029003204bc6a282631a5a021c04188a38a6a14cc25d85391aa6228a696c029003204bc6a282631a593686143828903023dc41278f6c9b3b02040418e3b050e0a2475d824f1d69366674b82891f71316662c86889b2b0a241428e889b2307fc8f14d8d9cf20a1c7d54d45810a35146c6817d02fe3b1a6c6cd4501020214721817b1cdd34b669687fe9b13076c0cb4d858ce235fe27e90809af710d42f84d75886a14826b8c4ff1ad312fc26c4d5d82320662414cd5d1aca0e5475547f58fea048408f88288feb1fbc09287f49acb3a8471c817d1d453576753834d1d4135661888721067d34a625e84ed09b101de43180771a5220140a988bf010e020c29985350a7212ec4558d5389da048427190c709b134a6188808101060d1442286770332046486c47e7886a17da218c32506eb1c7c3b3408b8102020c0cb40778102020c03b880506ea0dcc40e808b01020214041843111da098c732828b1ef910c604080850106398c7bc82871ef50dd61a288450622082412790a723c60da438a839f0e52076c1ab8375103a098c47643758102021415385fd1a510dce040808501060a8c045c399032d01de03b808b02f202040148019010a020c1a2812f108a047c71d8eb505123ae2045c179010200a400c80850106093c1a2812f108a047c71d8ebb050e3ae203bc311103a35641b98375103a02040428d53103a05e43f38389010e020403b802900320214041824f043e0a9c09788450c06047c47688911c763b0c75d808b0862442a6acc081010a0d4c396830705ea0a8c10491e3068a21126a9c2f5054535460a98f829a53033405f8d290c0612d2694c081010a34a26a6c5fd054d3526381872e9a8b020404280831cca3dbc0c08eb89a831c0c2f94d3d807228e62378a389a7343a42f94d358d4e34c635886369a5b054c45b4d2985ea0a9a681c5730bb6163a67eccfd1f0533fe6818cff1d9605fc7394d258e561c8a691d0c90fb9340e6818f749a3f0cfc82d86b50f85347633d868e9a330c3c86c47918f220cfa68ac029019204f2689c7590fb9343e35886a69a171abc26b4d078ce21f2a681cebf030239a267fc17b02fa392267ece8f02fa3e4267cc055015533d633b90d299e7185487c4cef84c61f24394835099db080c102866c99d319b4102836499cb414c278853b19b71dcc3bf855c99ab01440778295015533460da835d02dd333607b8cc9835e036a662c1b101b51cee528873a9987013403a4af38bbe176c5794cc18baa17642e88aee997b15cc2c84cb7993e036c041836499670b6c8414caf90ae148a655c28523e1329e02b8134994747dc0494c9f810a0b3406d4c9d88ce02ac2fe84b4993707bc14491f084d70abc0f7828504d5326623b85a707e5325e0d9810d0279324e1ae8278992317cc647c36904c20d7a645c7270fc232263058692853f0a7c07780aa990b098c3058fe49907418c34b4c81814a066a63fc5710b1d31f625e84e709b131e625e8c7898f7477c2ae87350fc131e627391df09b243443ee4c77843e0cca09cc10702dd04ce09c801b026531d6305869498e30da48ef46df8dbe1dfa636c6770f9131a63ba875109c531963818bea98c30b341c24a738e0629ca62ec0f109693166371818698ab19d43534c538cea313e35784d898971abc26e43e98cee1a9a1efc3df003e0fa2623c6610d1d310e07880aa98770ec41f04c31861a1c7c8f04c2b8d5a1eec5c947838f06115a611c31306c9307e1b78354983708b419b4c17814a304e0b4819898231f2437b85f4981b0c0c32047578eae2faa604c4fd20b53016113833898030c341b8833e97fb1a9c5fcc7030bed) (q (ReplayFast.packedGroup 6 0x361a225d0a905ba050c07043e380fa07c434f42dd80ca01ac0338dea81c3101403580651c5237640708fd71eaa38ac81840e19bb238a4225806b00ca038416e856b1bed0b7603282dd0ad637d216ec065081215ac6fd40e19bb238a4035806501c2385470b40e19c06376471483e300d601947aa8ee11c3e38b403580650c3210140708dd51dda1a3a070c06500d618640d1840501c2011434780d100d601940128dfd0c7e17f431d908f1c2209ec7178e270562383423c85a905b937f606980d1018201ac032805d004a12cc227860308ba09ec7138e0d08e20adc2268287051238441278dfc9ddb034c06084671dda12ca7bac06700ca111a7aac0650046005c33d813517293b867148dd91c57019c0328de9081237ca701cdd91c5201ac03480651c0a380c2048e089bb33b8420b8e2b1bb1025e14580969e8715ac7eb4ee180d638a471580671e853ace2fc8e629c5710442058e2900ce3d2a714ce29080a009c01180171c563bcc1f281350662166c3308fb89c57019471580671bae10447594e3386e21a52715c4051c363bcc8204e299c523dd23b3c7670e3e0ca2714c06500ce3794202806502a23ee4770444b880a112c0038e21081610442079043207d3886225806b00ce3d4420c8f54889701ac032844b1c522f1c35084051c6610248148e20889710140328e2b1c363bcc827840d08961a3a827c4051c56386c820c06b00ca40c630c868ea05710342098e1ea0533bcc3474eeb9dd640a420c902a9dd710547754e2389de368c20a8d8689df102c208840f20610f8e1f18e2309de4102825c1f10ef5164e10783291016164a820c4050816103c82090439c36363a820c40f0822102c0038405207f1a3c77990309c4713bc03580671c463d42712c2b722f9388e1f184191bb3019c0358f549907320c34043e389de3764035806700ca388c1f18e25081a37aa712c06700ca37ca66fce2d080e38921f1c0c1080a034c2598cdf00ca2f1c0358e29080a1a3c71983e308123882776c017188638c62fe868e9c4713bc03580651c4638c471ace291c4210247194e319c4638ae03580651c56387c2098e2c9c570194203840d1c49388e2778dd919be10142318e1b0d1d337e06980cf19bd386e01380170cf20f926ecc06b00ca38c4715840d1c6913be2778dd9080a01ac0328027002e386c2b286a51c5638d42048eed1c453ee6779904e9deb008c00b867b0269386e2778e1b0816105c03585652085386e70d84ee9de7009c00b83e50bfe0f82776c3e507c217fc8274e1b800e101401380171c360f941f0843f8cf210fa70dc0670aca3d22277d0a309dd385670d84091c2913be2778eed0822412a776c0d3019e15547dc4eeb882e4102277c4ef118a101444c850121613ba63dd87170fdd3766779806500d6376477580d3019e3bb420c8ee90aca1552779c0650a8e101481f840b0822103c8558ef31dea15947f2503f80ca019c6eb44ef8ab213bc81f8405213214542028065178e3f9285cc57b0b35413e01180171a3a04d23c7c78f0d2540fe85c90a3209613bc81f504b881e412c82750b9880a106420890b18a2a40fe06980cf00d6155481f45cb8e2e0ca22e3c5cb0cb6171a855c027002e19e41f28c2c9dc3104477050a980d6019c77f4f6d83da3db2851c4050a1d0f8e01380170bf617e41f147498e9210ea847c0d3004e423a84ec3a90875426606980cf00ca1a142a986a4a1272064420820f11a942463dd871723c1423e2fd84488203004c0028100a11717e42cc43cf879e1b7435d50878ae21632842c6010d1d41fe09284dca0eb12f426b5073a4360b8a82ac06900ce3c52825c0d3019e155225cc6110971401677d81431d513f963478fd781a6030425b85fb09613ee603380651be13eae22e868e9f231a5c3c7c78f0fc13e261b886971f070e347bec73f0fc53dee00b80250bfe180c11947698ed242f243bc877039a21927bcc37502e53dd603580671e5d3dc62bd85c88ed31da43be4f6f897a3dbc86390bc9edf049463e4f6d85621dea34ec69d04dd1cde39b838e9e4307b4765c2bf04dd3b1e02480eb00e93b0e06b80c703cd3afe06380c50c59056607f817f02b11d6e1ca835e8deb0efc336461d858a0a54100827a85bb01fc2f681f10ef609bc3ad86f905ba1bd430e4ebd832e066c08390f29d77121c1df84489d731c0c3bb4eb58dee1c52757ceaf023e04944a84eaf922a04845024ea79d4e1fb409287f29d4f048408f88249d431a1c3474e9787923a3e2b9858c9d130f1c2ef858c9ce706bc64f4e6f8a7a39bc32385f1223a1a4a737c53d1916372a269c64709a61642734c197032a01440554e638af6166261dc59b0b32016c61d4e598122373e35384598e0211626e5c53d0a41372630180a5054d37161ea83db006909a600d82689b7b0dc41c74db98cee36426dac717064d259645b87ea845b02040428601045a0aa245bc081010a0bd4457c21f0545217e10f83388fd71fac47380771a2a217c06680cb10ba18a43058f389147259403748118ce21ffe28390808fd734544578d2d0ffe1fac04380290032020c098880d097a04846a98ea11d5e14e428e853310211ffe03b8d2d1a2a228c3ff8263010a3c5a451c077019a032404188a30a32054c2ab85451f11228e03b83771b6a098c0438083114622da6dac0cb0192) (ReplayFast.packedGroup 6 0x42a63388675141529963088694906f06ac06d466f885a0984342868f106e19e4337814f06ae1f54854483788861a141308087085a1a3c41b84a321f920de33c882f106e210441285730bee13ac76547f98cee428c3e78bfd1662257c183864921e907960f286850ff22e1c53250f5824e0c92533c6070c8129962168261029e43fc532867716ba299a532c67721462d7453247f983ca1a14130842d0d1e19bc33c87f91662428c59a47f984ea0d740b681e508be110c2228087089e0a0c22d910d029e005c02e806500d201ac41687f921ea444c0939104a21f19d409390e8a2030dbc85343578d121a9c399870306ad43a60ff8328a09f088c2d04c65a1461a9c6328b3e928725142ed89429f3b13ec27e8af09d2f19d427d84fd21462bc260fc4fb09fa2be2538c94103062a124f1d0a30d4e319446749af935e17dc3cc87bd0e9619fc2c78a22935f287c8378a2a92570f2465e492784460aaa3fecb5d124d1fee3fd90a30ff91d9e3b384dc90eb038443a489d904a228444e89098cee428a36fc5dd1d2d158e41790a3106d14b684c85c683cb117c22191010a5a079488b84b705f20aac0fd86de83cb021c221911719a2127484c9117029e0984216911b03ca43a4504890f140e2764305853f03923e72296d1012232116c88984430a5a158a0c1c1270305158e3428b87222e12dc88c9113010e334434285631212139c342868f0a1e049461a4909885a0984836892b0d1e41b433a844b0392242448a890b06de0f246b7492b93aa277c4f285df14e11b7e1408585859e19022b1c2fd209d14b60438443222e334429684450d0a127488d81e5135e16120c1c1c90ac61b7c0c14585970e426451d814f04c210b44f184e70b0a447c4959123221d161688c8087029e098421685851256443c09381c91829161667682810b0a03443368113006928ee10082cb0501278e33a84ff183e278a495c675147624ac36b81270e1a31f251dcb5d14753b2609381c91d91448e09381c91da1447e20f85c6a237445c17a904ea233007400d828101aa05ba88bc0c501860a04017816ea227041c09b511183922af2887c677125624a20f2c1ab03c9440622f8443088a1a14043828302da0d7413a868f2202443687e803501f60884155510788f21132880c44f002e04dc22d806b00d2019402e91011d4e441661c8c29185a30746178b950352011415e847501be1132880c06717b143fe50b90ab143143f6139816b01b543d641687f918b22262876d1db0d2943a686390e78cee1f245ae86f717d6295a668c2cd19a206d401180daa18f19dc85fcb5d14a942c65028a07215719cc85150a9a3822742495cb5d0f9224ac37b8bea92532d7449450a38ae62ff262cc675024e316284cc2cf0c51413e827839e983f1f2439486f7183e0d5e2fb86490ae60d5c4e74c1f983e27424f1c9e513be29c42ed89e2a0db13ec27e89f294e327944f089df0cfe15cc53885f6a09f06ac0f04eeb8392112a6cacf750d1d0ae60d282b88f5f04143d7478181c61e026c6cd951b19213e3348360812f020442740438086025a1f1c06107c513be2778eea9cdf182c7374c9d81e23272579c5d115e533361638ccc9aa712f46a9476d81d21db2059c0f90165410e1b886968f6b06f43da4c05868a3012820c31306bd04560db81148d8b0b2c362503f94e63f94055503180a608ca814d223089200cc1de8bd504fd3f9600e801f1faf09ec06c84489f7316c40804f558c8e149a7a1c1690a653bce00f8eed88f61122770c169172f14c43358364956b01ec03e8b5a94e70314063827b00661122468c48d059e036a411c6a70e022ad240ac823102a01fc03c88cd88aa1c041f44889841e0a42359c8270d66417a443c7bd0d0122165f5867721d1205633b807f00fa20542fc85ff110e222441ed0e917d520e6836828e902b205433b88850bf6234446690e91dc120c653b820f172e1e7a40ac677107220543018830907301f403c820f05221c2433b8688902b19dc40a4827824a34a240ac827102920c641388869047208c5398830904f43a453b482380fe01e42ff88391046209c3ce870708a9209e413883d1dc301fc03e8bea904f20e42fc883114ee1e74383807f00f217ec411882708ad29ce41c8a7314ed209e1e588269d9729c482d4e2b8cd21722714c0e70201389e18983609c4303c40564e1f850a0e0270dc4870d3b0b3c313410182021a7270bc3cb197938562ee85d70bc22dd24f6c9ed159e049c49f4e11824e31e2660c5cf0bba176c57a4aeb95e23304575484f80ca03ac4274e0d91f223fc1e588fa936f26dc1e589a4827306dc09c4e038b0600d26fec365070d1b2e10086ca9bf7043488a462583f20902311c62301b218926fbc4ed09e613e459c4df589d613c444c4447861a41da16ec5b11d95038603382dd01c2111c20784111ec5111e03380651bde10346f940e181c20b742028df5081637ec0338065088e3f92070c2dd01c237dc6fa4dfb80ce386c6314df7882215ac03381431e0537d60338065088e0b745cc868f080a3bcc715418d831a02a26ecc4bf09ad1a7e29891888c331bcc137444ba1ce158a16ece21080a0b7470d844b00d6019430c8dd888d311a434742dd88960b7403580650c32101434f8eeb1bb33d0c3474dd5849e166a34fc40500d6386c6d4863f882e)))) (q (q (ReplayFast.packedGroup 6 0x2ec22b1c42d04c219d41ab856304e6029404387c90ee2292c4a0814f1432065c23d8ba48c87021c24984a5199a058406d43579422428c507418383ca060c130842d06ae190c3988a5513a219dc851883d167e25a43228a6c94ab19dc130842d13a22576851883d16ad1cc60c18357085a25743988955097e19dc570473184c210b4398867717de2952398c15316b61cc43938a4b218d25760f2818306ae297c4ae8b2b024e3462708d0db101d346633b8d188c8b054c52590cf16b5190e3218641058611ec6724643890e0b3c67245279c22190c32285f71d72149a708c7c917fa1dc47aa435783ca060c1ab89d1939e0a0406c91890ecf0efc3b34585858616124e7c20521cd0d5e130842d216219d43e4877113a2428c1ab89cf141e054c48a49d193a2284448c81531495339614080332311336e27e8ee4982f0c2c5de4be589fa1404572466f8e060da43374183910a060a5e0c3d91cc5256e07c84b6910b1a1c5c347198e321fba3b3c3b10b31060e0c181e504c210b43b3895b110a42a446d495b92b619dc7088c6492b742a45e0476792b6336c33b8be5182e39d43b38ce49ceb19dc4454ce58d062d5260bc677182d336e8548a2b1116287a4adca29168e2d844ad86831705320e2438628982f2d8c5f7c4bf15c12f967748b48910f221c3cc4bcd97f225025e2c6772146434c4b587bb18112f068518a20977b053c1b04ae18f921dc4556c5450a412a5635784da93c741e44a049e18f2e26be3d38632924f0bd4493496f8c221a4a4adc96f024e2d1a0c1c4930305172e2e587ba928312fc6e549338a8a3e22485c4bf1216292a497d06123bd242e86684d683070be40c147f9977a2dba3b3c12712cd060e0f2918907620efc2cc81e503062f043b39189004e1a1c2528bee8ecf0a642509189003e08240188137076216cc130842d093a242c33b87670ff2428c4978b31169a257c5b58ae1097e049c2808bc4925f10b4130867721464624018801f026e24bc4a88b27039214f473a8f7702fe3b4a497c42d04c219dc8519189076242bc74b892f06d224cc4ad8ee512d524ce0e481271daa2ea47678ecd08122bc2497c361061626bc54a47f98cee09843fc8a7104c23a5c4f0836913c624cc49c893517ca24ba3b3caad12822cd44b08b6716de2b9409383c90a021d9a4a0c9e106d225045a48b2b167a2f945684941983e2f344ae897112ce25045f2c53d0bbe320a5e6c1c9024e2ea47698bbd8a7a2d8a4f0c68717c926be1a38ec8921712842d9842d13c210b413085b3216242a4250849d182e43fc8548261085a41b466d891d122a242c2b985df135d2786130891913c228640e48bbc9783117c1554bbda1522ef45e68bc113b633944f24ee5897e416c8658dca99b7098489149e38cee049c85189e31561305e85189de97df1a3c7398c16979b244c89189dc9783448c4888ce512392ef65088a1919ca28aa54ac96b06e2347a0c1c2f9030529c654a8a96830707940a785b308be0aac88b8a710446060a52dc4bd17dd060e33b84a104c210b45e090a3093a060c5988b41164e2b3c2838bcc8307060c5a68b6b15c2257c52584bf0a02049c5de41839f3a060c4ad896b14b6292a5e0c677094246241d88261085a12743fc8bc1152b428c54a4bc19d2e2f044998939125e24d429e85df079240d25e0c677024e428c5e08a9e94e3445c155814f0b66088c2508209231200c400f8137076210b424e8aad14e22cac4aa8b3516922b440e4853d1792141c66d477d8ee21df2538caad14e225845a7812714960ca4183877494e3307c0c18a7112e2259c2ef9118955b24dc5548aad152e2a8454281270a7a0f247725117894246240a783b1077e16cc130842d223612742cc90a9222e448c4888913123a2454485853d0bbe40d41e4890ea247428c5078a17144607246725117a22e276288dc4a1085a281c508891913c2286452587730efe072484b511992ba25c452590cb0d01445e4ed89df14962fe62b98bf90eed43fe8518a168b6709cc04382fd0926462401380310b663336343868f0cae12944358360982f195c1b045b386ba05c40d5839e83cb07940438445014a16cc60b81990a62133466682ab03f6015c87f4ccd85860a0400e8134982f16cc221844502ce058c0528c17199a0aaa60bc087182d333666682f7244d333601280d10501305e0fd8c1685f70bec1554c17844243fa2d9c0a508861114043816904ea305c0cb8531021619ac1b085b3002e04d22d9c035199a015c15543ed87da16ca889c1fb0b3d236e85188db182141ae1e490b483cb07948358530a21b19d436b91058e1a209a87fc28101a200d25f7c12717dd43d633a88a4a1cf07ec2cd50e18a62195485fc6850d1d3ba64458b3c9c2319dc5c790a3107a2dea668c53f21dd310659a8955152e2d24870873b89e21cea61cce1112d5278e774905a925338444b848e58fbe477a46dc60b14411ff65f5860b0ff71c0c337c7df0d2907960f2866f0ff644648898685085a09840a784430942021c88b8cd121321ff4347489d92e6049c5a547fd8cf219dc46d90a30ffa227409390e691b719dc494889d024e42fa44ecc3918521a4462047fb8d0a1a3c337844304c2021c21684a321fa005c88984a1213219e444e80690ca6193c03585cd0cf219dc4f187fb11ca236c09386111881) (ReplayFast.packedGroup 6 0x31640a7853109762b0e27584d8933719d4344871f024e266c1b983290a02083c2538ac2933b083c194499b824e3614194820f161d265633a90d30f761b5c38686890e3e049c4cd899d0cea1b5c38686890e3e0dcc19285010c96136c25383cb132926764ce89b78d020ca4192858b16cd266e4db8d85133526de33a86d70e1a1a2438f81271b0a0c944db8b668ddf1bbc769c7671dd93b362ba86150be1326e4ef90d7142d023e33a808f21451bbe5f781e5069210b47668ea10dde194c327808f19353b263038c0c993719d44f691210c0e170a377c6751d910aee0488bac811f0f2c33a86d70f9e4484383874b0576115c70b8091011e07bc3778c9a9d9b19d48518ec98dae27dc4bc87071ceb024422a497b92f63f9481f81690fe930c661886889cc7267c672c20f21d127ee0f2847b089200cc2c2c58504f51e0e33a878292f700bc0188fd68f0725ec50f89fb079602443c14ccd80a602a2608c37121a92ea616c82a4958f140484041e583062d6c0f28ac68e330dc438c41ff8dae07fc192870d16cf192c26d4ac785f227e615282a7044203c405449ed93ee27e43e1c615224107960c181e504ea11ec224802700620efc3e18c3a92131c8419e47c3810e37142cc85a1077e08bc01a435d899a05b429841e5885a060c1ae81e5175219dc3e18b4916061e2434490d30e3e1eec18686810b1647823e1c67704c210b4851435d83ca2ea433b826103062d6c216890914ce25245908127061a0c9438f87c320b614041ae84a7158d07965d48b5b03ca2cf44b38b79024e1fbc38f87c320b6140427e8aed094e2d9a0f2c1e51752098433b82fd085a27b2533c3cb0f1127b65338c1086bb2c8427e8b1083cb2ea41308b5b085a07941ae90ab13da31965a48c3989ea13c456884a7166927b61b98b4886bb19dc59e868917fa1c7c3248b4106e60c9427a84f113da129c59841e5975219dc130818316b610b40f290ab06ba13ac4b88b21024e2a561e588a5897a2a521aed0ab0cee0d74093837316420f2c625435d8cee42044b841e5975209845ad8087085a22941ae8c3909ca15b407c847b094e079487e4c398cee2f5c093908112d52f5e33b8929897a313a452c929114a13ac5e2c4e716d524a65bc8a5b12cd229633b8261178a049c49488a5154d24a6130837306e224a21aec35d17ad2f165e2895e975310b40c1826121622fbc5d48ea10c9e194c61c4c418bbe1f2a61cc6751872287c4fd84eb097a0f2c6854c398cea428c60886070c2a170c50e4bef876e120c2244bd78a622f36335836086bb060c1ae8bb18a620ef4776492992522d048558c4092532ec44948b6e976319dc8518c3916d52ea651190ab14552d6e0b490e08f271e4c3f14b5784460a925aac4c520ed1f5e50089d91406282c29e83710fad2d1e1b8895c94e30d9452ac6571d4105c634382fd054a0a9c24986ff2312195c018836506be06d40b841838306117c17c82a6942315cc8c649f180f601e462c45cb8b96416a4e8c5db0bbe27c24aec54521dd23a623d918891b7071c49a488b81ae0e12341c1c50d0521fe2ed85dd15f121f63388673144521e6070887e90cb0384432468386e22ea20f2c1e506ae428c070887886af038443e41e58ce219dc420418383ca060c05283570d0620a48798199194e04d4155801d05860a02414c02f00620a0406c91888d07035406b8ce48c8b1dcc5eb455d829e2d6a1abc18303ca0984216868706ae15743228683170e19dc63246838d0e2e1c3228357014a09842168683142219dc2fb86490a4e1f3c0a7830710511a0e33b895c8c8b0d5c34386450d06222c5c38b3c911739d45a346838d0e2e1c1ab86450d060d5c322867716aa222c5b0449f893e036a450c02711b519161ab8b63169209cc33b80a5085a191455d90d30f921ce43b88a4b029e065c1b881c1071d201e33b834a8c8b12fc052842d11d22954666455d83ca060c1ab8261085a2214450864514e227445ab855d09422cc22aec0a5085a14f4278905b0f761f043b98735179215740a7880696af19dc54fc26121452746052842d09d612fc4e84683824a1a0a538c677085a29c48518b4094e310b45088a4d085a29c42508b6a94e312fc5f7464584e6190c442867704c210b4538864521462c9a322c4a10cee0294130842d21462a7c5a684fd1762416c10487bb0f86191415587170e7e192c16c8325179a0e42321c6430926009c8c44a718cee10b48518b58914307940c18273014a22141ab8261085a2d5c73188a10c8619dc5388ec909422cd2764c53d1d922f246e5814f0c9606640cb811903820c9438e8735212d3b2639387e12085398e2508e629d2f053c5254e63897e02942168e6309d62742731c4bf085a33365b78bef8a7a372c3ba877321a21dfc273855d09b22f360e0811919012d5e052835716562d8c5ab8bb109422d3a5d8c4fd20b61eec32287170c9647825abc20914bf0be41554a11814a10b43ce87271496053c23d8a1094ab021c0ed84a3032e05848a74a1994462f3450d4a11a3120664507c031003e04d21abc687170e0d5a4e8d05b0f760c8c3b984d9149625a608c814f0331236e06991888e63079c0cb46458f761f0419187351761158e07c819686af0294130842d216219d41ab85632146236c51186450942285a322c4bf12821dd43b990d10efe)) (q (ReplayFast.packedGroup 6 0x23c3c185f912a217f445288fa8f071e0c2c8809b0bfa17ec0f2808f0bf21e243e188a5841e1fd618686770f891f0e2fe89ac8f1319dc47247838b22023c04d85fb0bf21e0c2168afe8f0717f484785f90bf61e0c2b9867717de10b44cc87cf22421f0c3a586071d121fd44c84783885a2bfc4d34591813617f42fd81e5011e25dc4fa890f012217e450286730bf623344fa42bb84c22932047c09b0bf617e42fe842d03ca023c15d89671232240c2c88948857717ec2fc85fd0cea0aec3c1812719ca049c4cf42bb8cea2c5c15d89bc811f10b43c488a50dea026c2fc85fd0bf60794047867511cb1f3c183830d1d5e0c92466c42d175922963c4808f013617f42fd81e5114a17e42fd8e0d128d22960478789013617ec2fc89fb13362c6a3c4c789114a10b453341ff8cea07fa452c09b0bfa17ec0f2808f136e23e23c4c09b0bfa17ec0f2808f0bf223fc52d89be8ddf049c33a88a4811f026c2fe85fb03ca2fbc2fc842d011e1e2437a86ee8feb171c36587f502d62e5a377c42d0dde17ec84789ff0cea10b446691212146279c3038261172e171c0b587f5810e08fc23d90e28f1327dc48a809113ee315438084548ddf1e2437a86ee8f1319d42fd85f913d91bbe33a85f9133a2872047c09b0bfa17ec0f2809b0bfa10b41a485f90bf623d44bc808f12e907f629f869283cb25ec770409b910a1bbc250878903fa026c4aa8b35169205a4298866b18720d8482d8369125e1ee204dc42d03ca1e240fe86ef11ca1fd41ae8443127605a477085310cd60d84166827b003a009404d8e7308be065a49dc95112b2083c2b9906f0bbe127449d47f5934e26ac4d688fb134a3b8413084f10fe92396503890f140a280c0b48ee10a6209843358a4d06c21c0c1b488e483fb25fc3c4808703ca1bbc1ae849d10ea19e422286871312116c2cc86670cd2196c11481fc931316842cd83dd17a125fe37784a112fd1f0e4d387c3135125fe0f286ef0f1231944bf86770886021c2168989176239d44ef8b489ceb19dc344871f161e398e2788b30976319dc5d88b3d16921f2c685c5df093a2b425d8c6770886021c216837313bf2d0445389df153526264d389ab176226224bfc42d03ca1bbc3c48c650886021c41289d91d4242c432a865704c214c41af816b06f225fa632cc651a15202e405832898cb398c63286771cc639d435386fd1d962d041078a11197a104c24e8ad49d9719dc3e787bd0d0212742788ec99662177c5664e75935a13c44d24e638cee0dcc7758b389a17280c50590a9039213c42254c9b9f0638ca62cc1cd08952a7e29f855a943f0d7422181691dc214c4333866b0eca0d842cf82cd08c20f7413d81970136009473949298cd21d92489c67512511e2644286ef09421e2247bc6751a151e2661587890dde23dc4898b5b12e1244e4898675085a287c54f8ee0943f244c2218675010e10b4400893913bf3a8432a91210a62181c4ef491396b625aa47bcc2b0f1219d447b897102d214c464d8b6e91ef30ac3c486ef03ca10b462c8a1f085a244c47b8e0d841e23f633a86890e3e049419448f78cea23f436b870d11ee0f2427d907e922719d448991210d12181c39f864105b207341c84c598cea31640b4853116d6326e335853f06c20da48774c598cea257c3e4906106e2477a5b3c30d2122416a47bc49d11ed287e770826121551fd67658a4c8137026c3fa49fb841e443a38ed1050e391e2637789b70f1127be09387ee936f049c33a87cf060e1fba498c7cf060e1ef486889b68f131e2450f8a2b119a12744f748cd8cea14046204789885a23343c4893092a70b3c1af47898cea110c043842d0f12428c89087cf04c2181c868849d12a62e5c42089df82d60bcc3204953a0d627523c4c6750f9e1ef482d84fd09421e22498c42d119a19d42218087105e277c75086550cae14c40b590d30d4e0bcc3ed87030c82181c2fa8c8f0d2923364668675126244824a5c66b06cd24c633a86070c820b64486c371210523361c4867506e2128464d442f860a10ba3c4c7890bbe12744f547898cea13ac3e546ef93f63b843778789121e23347698950919b10b44aa86770d4e1c0c76689530d121ad45f791210c0e171c11a8c0d121a24c23c4c1e50dde1e244d58b030122281c21688cc8f133b4c37781e50f1102be02980ae8f1310b45f7878916ce252a5d8cec922412d9e33b842d135a1b5c3838e75160d252e4bb89f5140a02443398bac8f131e244a58aff8ce21b5c38386890e3e39d45878afe929719c435387031d9a1a2435a89a71352448430385c7129630344c4494b846a243618690b68f1319c44bb82bb13e91bbe4fd8ee103ca1bbc48687891292240c2c88ed312cd164610783cb12e219d436b87cf0e1a1d2c2c8864709d6135a3c4ced303ca27ec77086ef18561e24216894b0dea25aa3c4c675085a23e47068788961f083c54ac30d23c1243647a8ed3085a246448689150deb0f2c33a86d70f9e428c383874b08ae0a2470b46ef9da607943778b0f024e19d4216899f0576398c58b43bd877a1bd24cfc675133e2a544de4b0f885a3b4c3c146ef9da61bba4cec6a70e063b324cac20921711bbe37781e5132a2c3c093899d012231640a78bb0933b19d4344871f133a2c6a587c42d134226fc533c67514cd26564ca81270cea1b5c386899b0122) (q (ReplayFast.packedGroup 6 0x30e2020c7ff008219dc48186d70d121f24383870d0e6a1c7c37b815715be2d8c45c88bd136a2c3427d83c5061a23dc26e8dcf0ab6114c32384c1098604a404684710a86478410582890d4617cc30d917082af19dc3e490610dae1c9c7f2811d0f06250457c411d8cee2c842fb853d061a0bb42f5869280831ffc0bc867706921b5c383870d0e4e0dcc5898ae9118e230c7c48b5316de424418683c520f641dc21a845713d6069c2bc85770082047400ac157136600521b9c6770f921bdc83086890e3e1b5c39383730a022f945608ad7086a2c9c186899d15ce478457185f913291ffe33b90c7206a2b2c3ff8b2ea06b19dc81a8b49177a2c1a81ac6772069431e33b8afd16722b345928b35086a420436b91410e0e104c2294941886a2502858c4bf1fca13640a7811912fe00748385097878a0c82848cb131f122d4c8338b6ea11f2a4c3b2897f003a00cc1f0859ca0e306540cc80ed015541be25f906686970d2c13d906b803a00cc1f05035a102141c55f8acb177a2b427f2c4bf23e53f5e11485a09f3b15fc2be8d0a96132c241e28ada814317fc00f80a107ba23a2769c4ff1da52a4e334857f12fd29f653e8a929f132d4c25f8b3893d7136c59c49e993d227cc50d84fb141527a64f5906d0a0e27a24f5c9eb0a02280a53ec50714f93dde0648afe9eab02fc06684b69dd712f447b4ee9810600847394eaf9d5e342a772c3fb0b8d3b56041802b12fd3b4e2748ae8939f25fc4e783649d9b19c45de4ecb8aea18242f9477d8ab61df42924aad890a1552514c5c90b8608fc3144a13886a2ab24fec9fd14262ef45144ec989f2341a757c0d104f53a5e1ce824f073d3a260d781949ceb02ac0cd4e7386c20d8c0428c909abb020c04283629a17324401a816512fd339618689a899230c6418d80348ec3434c39c876098cb2e0c16d89c8988314ec83d4c39940a2a52474c8e908d52f6e16d838c97a30b0c13d483b8cf220ea5e0c3b108912ef621a85f6976310d47374bad8a1231625d0c1cd0abd2dde2ba861519221a5259ec68710752cce875869296632ef42914b298c161f248308a66964f182c21a907118ea17c413083690c8e0d8c0a790669253166449485a0907b10d441e87c904c241841af836918e922162fc8884962f17242e28b0389160fea57fc0d5037a4312570c2db15c12bde2ff8bc095c338cc1b88f8283fb182c0fe45f78f921dc435387030a7a2f246e5814f0c8e17dc877897784c225da556c4c50a8a322c2904a9f848e171a533c5450d2529562628aac875b19dc3e786a7060e0eb41938a550521296e1d6873d071929560448d5c943f04640e08194942f199c2e247cb8a0e17843e54a0d8cf217fc7504a05841216724fbc6770dae1cd42738a9e93db15ec2ce497b9dc225ec2ff8a1e93cf0a2c19449e38ea21dd24efc9df0bb6178457649df96ee177c57b49bd8bfe16624dbc5fd1d4126ae08f89a98cee43624d3c673128d1c6608f81c50e31267e58789b493370dc4552499980ea097a498c93112ff0d941b082cd04f525e62728a6092ef0da41b149758bf63a8249dc57f0432166a466c5f91da522862bf821b0b351f5e35e85c68ecf19c45d087ce82e33b345b6408f811e026c0b841838d2e053c5ed4171830605c459e8a071692233433b87cf0f7a342c34046438bf21d9a2d9c6150ff63b320b8c08f013605c21a5c93b04f505c63eb8183011e10b446689750cee24641a5808f0bf605c445080870c86121c8c4803312ee129452a85b292ef0de41678a5506bd201e32f85c88c87023c2fd8171030622848578087085a11ec25291891d4200cc1df86570c9e16cc1bc835f06c20984365814f0b9a149c40345b381b609ec1bd835e82e317ec32185b302e1190e17e85fb0c8525d64668183011e42a45058a051232280c24e89e90a0e3102403cb27100e2ca23ebc08f01361f5a497c4f116651f5e49787d6910f0e141af48078ba2221c76647d783061f5c04789750f1219dc216880706972cbc1a58b38900f15cc2fd842d12ee127422f88071d9241bc104820f14be26924bbc967164925d60c187d716822cc44b3c4f106e51f5e04789190306023c3eb49559d9a447447a483f9d1e1e3641f878c813717e404d49518796242a4a4c67521a5251e84f8e8e8307023c0c185fb0f1124c632f85c2830724bc0c1808f126124ee2bf9112926310b449884bf0cea2b82498c67516c635fc5a74183830624be047891989421e2248ac05b07c9060e047809b030523d630a86928f070f1427d8321897e23da0c1c183011e10b448a8321097e19d4359878311e923962699076864310b433a8321136a23d4268c20f18610c8633a89190ae623943e7837309a21d2c3ac84d5064232f248cc9031699245648a86751232278c50d4919897e19d466d8a170f0715cc5fe87c920ee09843b8830b0f05245633a8a0d1afe2852321cdc904e6190a487c49d1511240e27e83728307023c0c1878891ff00cc13d48fb84f60d7a47cc9b5128226e247ac67516d6278c5ac48e58cea24c2466c08f0f111f0e32786530b851e2623d92228f073a5c1b2459186160d920f2c65f0cd2170a04dc76711d1023e047809b0bf617e42fe81e50b221e0c58189551356024459e820f0cee1a9c36b83ad0dc20a441308b97029e471c0c347838b22026c2fe85fb03ca) (ReplayFast.packedGroup 6 0x1cc6167827a886300740178928843b04942184171832a031e0cb8051026900560b8801502d20c4c10e80c70029191e2999029207e29cc06b87308a13046487a40c7862605a43b28e2706ca1b0c0638e270626191a10ec97f004a0872063c16906f60e5473480c714e615547a144c38a122b52260c6b10e790d5e088813e86971da42ad404193c6414a00aca0d06ae130400a83130696130c2fc8041139e226444188ad1182053c83787751bea2942261c3570982005418984c3169e2d443c790f715391e3e30586710c8b434c3ed8e3289870d5c26084c318562cd2261c35709820054189867109862bf441e8b36898730ac2604357941a130400a84c306260d5c59584fd0f9643dc5504357862619c429e835721ee2e8454b44c38982005418982311daa0d2c26185f90082273c0128027029e3abc82083690c8a361444946458a7a0d5c34b88810fb610d43b98bc88987130400a84c30f1e19123e5c67118b11e3e18986710c1636144d1899d21ee2a42322cd851659130e260801506ae14f433884c3112e2c12260c64516de19145a4867516c6139c26046458c8a0d2c00a89b5165e22ec3c7804116c91e3e33a83130c16267487b8aa48efb14fc27f878e8c8b2834322834b002a2c4c462804106262ce433a883d16e119163228015062643da322ca0d069600543228b07114e10d473780411695191600a853d069619d425f86450efa010483d888c8c8b19d429e8e6f086a139c322477d897e19d483d8b2280830c4c76a82311f3a17e4020908b0efa166a3dec48524451df60b291f88e87089c2ce434b802a0c4c87b8a0d0695087618985ff139e05941188ed51f3a16642cd83d704390d5e29e84fd14a21dd43ee8fe50d2e053c1b48e268697005418983570e862ce459a8b2515fa19c421a883d0f922cdc3b885f90696053c5c4474386ae1df43a18b6f16222b945f290968efb19d456b8ac716a51d0e00a831306ae1d0c33a908f029e1df45638b128efb10d41e28df712151d0e33a8ac113d617e43e4834b0ee2053c837464591a62a3a1abc0150626423c0a783570e86191429e8ad1169219c428390f08e872cbc54886710e851916322877d10222c1a3bec53d086a37dc3be4645957e3b3456a4357802a0c4c847814f0c8a17e43de8c1f06ae2b6c584896686af12fc1ab889b0eb90d5e18982311daa135c1e1859906ae3e723dec7bd0cea1f2c27d897b21022c324bdc7bd12f61f2e33a8d7f15bd1ef600a8313211e19140a785f90a7a3f943ba87270ee61ef43f0877f11ea1f2c27d855a8f971f2c6048ac88f9714f421a87cb0af630ec273854f0a1e41223e5ccdb15e9191633a8313211e053c4c9864516c62b6c3e58b608c8b307c32249938626423c0a7820b0cea264c4d98b0d0f962c2a4d9c6750626423c0a7820b12f6264e4c98a7f13662b724f5cae5158220f457349b38c16267616d8d34932b1f24830904291a7073446946458a7a19147f2420b8cea082a118c12d04620cda4bdc3c512cf13ec29f90e521692506224801f125304d48384903878a13ec8728dd8918743446ec489b8ee23f9244bcbbd1659207e83887ff80aa066229dc4c50a7642f23a1cbad15951c1e3058ae08e03182c71946a3848a172234dc3610c8f164406181af1cd116461b28c6106c115e61ed859c8aef151483d455f8a72410a264c6110c69083633b86d70e4e0832190c2c306bd083625f837282e3283400a81712152083450584c9143508360b890a9239205c450190a9171d05c650680150642083429c81710abe19dc7b78b4909862d2a2afc67716de130c5b84171802a083429c817102d219dc18685770abd05c635980150cee28341908b35166e05c410644c989ce13222bbca1f13511326869877f02d2112c2ad81c10a72065c5cb903f0a650c860b485f9064208341a5866b0a6a190c263c48508910d2e1b28361059a0d2a1eac11903290c8654985f92116273c1ed83d50cd60c6418d90a1089214d2106c16912f614ca0b8c60b0a722cca0abc5391e85047613085f2802b0054854811d142a2e3c500411d802a04745058a0d13fe286c85484bf188228aa08eca0d002a42a408e815702e213f410686690a7a0c841e1908b13fa130e3058b32841b283400a90a902e21b5c38687272161082e83c8fe482e32ef44fa41579afe281a08ecb8f140502360928d70808317e44e7892906320c6c6e24015941a010400a8b2f16a6139c00a8b63165e12f418686770f9e0c1c47b8db3078602345af401582ae04742738157023a05c425f86770f9e0c1c36b872702f20d2458988c7118626e454a830d041a082c00a89a882e3139c5b7411d82ae19dc36b832107861f2437b90610e4e13040b88fe5103e04720b8cb13086a2c9c0b88eb316e1130636b873516de14f42ad41578cee1b5c3938b391692207c58340418082259c33b8b8f1649010650680410d66055a229c2610b210f462fc90b886e7151429141a78bf216820abc9670cee10140bc85870692226c44b89a5166a2bf421a86d70f9e1c1c3938307061a0c948f0820d0416005432384c709922ff434d82890e860f4422b4015a0f61d6483381a70aee03fc00a4041941a01044f4837313fe27cc5058a15145612fc21a815686e701044f490a921010106506804082af0f1426b845302531c043b1408d8af6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10ce339869b08662cba34dc1690d35191e25e820f0f19081600a84a104090eb60b08f76840b08143238673075a10cc5b143ad840a1a641d645eb8ae619cc5a589b314150eb63238b650c16191c59784bd002a076c1d685390ada126c28943ad875a1a4a13bc4bd10a6138c0a7876b032a0c8c6d042058ce6081455d843316c61d7463289c9002a05a41b0897f06ca0da413b82610bd6074c0cb808914b60a3a102c015094208123aec5fb002a05a43ae802512fd0816339820508662d944da8aa51336182c3b0c2db1935081600a816906c225fc1b2836904c21b2c16682050bd6035c2a6862917aa3d0c32e842d0b66293438187df0d2a182c2e28b808ebb05a45ad836106ca43042a5854d193d1c267be86948df70dc43c98e328d6f151454846998ce610ca323c16906c20de41bd85ea8c730dc430dd0eb14c917de1b88cb28bd73b5400a816912fe430401280db0886152c7a143198ce60c622a1c3c91591148e33989fd133d0a362e7860914210116251849101b50056022828d002a148c27c8b6a8a470114146801514c22daa219c545086514262c08e028867131436b895d0e4e0da459843d382d20d820c1c545030501161e984f900890f4e5508044875b1bec27141838f761ee43b990610306148a18cc20f061a1eda176c217044a00d2146ca6b0089082e10490ac82af0e14046c2d505a2171a022c015008a2dac5a08b790cea0234335830b0cae19a418c90d30fb6055c5ac84bf0bee10cc4c9415796f205a45ea85350a7223d4644869316ea2dec303897517de24c2046c045002a2dac5a0867516f2434c3ed808d16b217dc1768992811b05a41464045811a26e402288a51435023602286990ce6055c4be89c90ae602343358657112e26d425f89f50eea1f7447c897b086a272c4ba89a0811b082c4da84bf0a7a0eb40a78fe50eea434404643ad86c20da418682919a261a5a105c169112e12ec29f85ea82af1a6402281570cae0c2c33586730f8a19cc5158573112e285425f853d0eb21dd43ee852112f610d4516897513fd055e34c80450ce6055c1058b630a7a434c3e487db0ee2060c7f2420b8ae619cc105820f0d121a9c38f86fd061a2394193420b802a2854148814f04150a4629e857306c20d941b482610d2e286456b87db086a28b419189ff093a41b431c89f282af19cc0b4836106d2055c515820f0759055e0b4836504c20d841b4867321a6428c3ed842d02ae1a5a146cc7106c10116189867b0d3201145b78291051a3e2455182090eca053c1e98b7112ea2c4c84887691c2d0f4e1898765029e0a345a98b6f0ae626e44628ed50c5e182c41f888114222ba421684350b9e085c1128b1316da342c2c083f507a60f04247865d14510a46022867315560a445a38b5285230c4c0b48765066e389c90083651daa1a642c88aff035e14cc323819709da14442308f471e1a162c7b140458d3201141898509068a0cd2146c31315950116189869911a601144da898f0a7a0dc4821875d0fb6053c191876513d60cda022c6990ce6011455d8371158d011646983130ce605e43b08e272082053c130890f06e2434c34486a7214643bc35b875d0fb61c2437e807f0a86150410488b91c660a441468cbd1c2e186c022490f8ae62a9429e8fe515ae1dd43bb8abd0e9643443818a4d086a2a3c4f58337041232f41e4890e808b038c022917893d704646b847618ce60da4668475d8a7a3f9442b86968d6f0c4c19b81190ec22a946b8853d0d6e1d72469c3131daa05a471383650b220da41308aff0a6610b433990ab158d1a664d68699114a282a1d6c169061a0eb487782610a722e5a34ccb3913d62cbc29e867b169215cc34c814f11a60da4820826115ae2d2c4ba8b07086a2fe45e44ad78c16322488e85f291a714f446946998a7a0c4c33d8b491c4e0d941b482610d2e1a643ed860b0f2e2d2c5268975086a2c1a4f5c31313d62b2e0b48765215927ae59c89eb09a12b061078673161e0c3448587150c9a14e425d8bd493d72d242b98673158227ac5974ac18ce605a4713836915812ace3938ab2942319cc86987c914221e9c37b8635050a22b2563c76115752b063b08a9a8417082c50a43d5829e0f52268c673135a1344505473d96c61cf45864abf90222c32556c673171d2a863399080953b18143474a9786ea136a549c76919792a46262885398d2148a3c6c78d1c2d1e9642987a494ff0da45284373829e13141b9493385b624ca539c435110120fe2ee83c90a0620fa528c4c50a8a32bc34b4a1f886a2952503c2db1f051ede3db8a94891312242e349fd861a1eda4d1c60b0ff517ae86987db0d2e41dc1b489a285db17ac17649f5861a1d624f5c2ed0bed273e29c90ee93670c346898c888f9b015c3e64699915a447434c42ed8f921dc486987db23be47d41768369182d268e1858360933b10d437a49938a7a19d4599497b8a7a32224b3c79323bd24a630588ac9217410c86e8a9491a719cc87748c18ce6434a45dcec704b11fee3fd88ad8ae617ca44dc68719d225fa44bc16917aa14d47bb8aac8c730f246ec44c185b618e4260838c91271a9c2b98d4091071c5c369449f891e127a440ca4b107b3ae42f847c5841e1f1215dc435079637644858763029e1c0c15d836490230f2c775478f841e1cf23b4c7710f091cf633a909f1c2d) (ReplayFast.packedGroup 6 0x17e42cd820902ee22e405984c3117217e449d827f021a166c0bb83dd01660f5c42980fd0a2e05e427d85a30a9e0d1c1bf8f871fb6405480188b10db646647128fc70486091c04d8ff51c32404c02f80e7057113ee45c85f9127605dc1ee80b307ae214c28b867909f605dc45c80b3127913ee088810f119904362fc859b041205dc45c80b3021a130e4f484fb0986243c3b4886b09f9043645c85f9127605dc1ee80b307ae214c086893d8a2e23e61a38f32919b0d1c33e8d610cd9214e01a8af50106020405f80c910a50ae623882b887bb17e41ee8fd6816717e433c8c0d21761a3c2cc846508b628d400187f7016522e60bb867912e9225e06480cb070a3ba20bbc5f90cf205dc1118885988e166a075c0eb01551eb60ed8bb88f070dbc877475d81be34f2321c34700ea096a18ec4f90eb905de2fc81770f590866064855482ef08642fc81770f46126432088850c8642cc5fa867915ea07cc258837f068e000c12e825f03f20b4c2ca831d0c5a16f433644b183b6066a0bbc30519f20bc410c90b3110a17e445c82290b2a0944121824f07c230ec0168027075e12c42728af502ee12645d241778ada05dc0c944b199f229f42899017201e3f6c7498e1920263f1c23784110b56037c15b8100843317e45fa88850cf22c24258837f127a0824114859507c230ec1d78df70432143c47c88cd0f06181c2e3824513ad08662fc8b09110a24f42ca8c3b17ea19e4258837f000642cc10c831d112d24f633c85f90962166c33086690cb624f4027834704bd12c625880c303ae03c453a4b09a166221433c88b9045208641288243049e0f8418e8151075e0ed433e863d0b8d22e618182f10bf219e485c859b0cc219a432d857f127a09040278b088f070f0c4f1878320b630c445c4b09868e096a582c1ab21e52bfe0cd8197020e329a57ac05902692b9e0d7859095cb098c5ae4acb8336065c0958aca95c740146f24ae19d6a17ca56dc78900052b5e142838c95a30a144074acb810600d2563c083010a0d92560c5f90b352afe6c68fd11d020a2c7d14507810e141a551c1bd06c1190e04d8643098e23362fc8bf5119a14ba550caa11fa63a2c1448fac95432a84142828b1d092a8673d82871f492a4e817869120652a0632e8b168f6f059c3db4a7d858609f253ac68f23de065a52dc5550a6529160fd827e94870c4c19a4a41836a43ca51acf75032e066c0418a11020e440c02c80030a0f0ec401a44fd89fa29142808a5289fb13f42834a339d6228966f781431e0128661668280942300cc017868521e644c406b89fda32a000a4f5c5450a7e2d4a4f1c677215127762508c4293b70b54316415f82be06540d6811693b30dbc1c749d7a006275680a8691203126ce26681671366131c29a49b38a5e14c42248167214126be26284bd165d267e0b18530896312c4320486b84c621aa47ac37111e9240e29f8a6891a7240c1b788d293270ebc49845078a0e29024c8cff71f6e0a147f0497b9bb22a924a3c9d304c628aa4a0c59b0cd215f42bf8337126704ac01a4931862a0c5c01a47a380aa1e8a487c4f5098512c624084b0920714fc54048f98a9e14d40b1898a8f071eec3dc87170646418471986950f0622048f18dd9146923d61bb8a3e89873b4c2618b3891cb29e430a8a748f1b13e43c648b993fe286c5058a1513e622e448148d38a8a290a27dc8d315122a6c27d8aaa91a729f428084fd150122e62a28a14912f19f4336488186ee28ca084c109021619b2435d1e306de3842429c1e703251e0e4ee89d513b6275c3c189d8907f02640cb47c5974a036c04c8ebc8f6f13342984793837a0e123c7c37910d51e362768a9a8f0b005c013806500d60f9c21547738ce645023b8c4ed16951b7e36f84f9040913d627584f513211da627584f515a11d8e1e489468dbf081436f875d89da13dc56a46df8936005235bc4ed13591a6e26284350a8a08344f185208d3317442ed8a248c8f05a429a418b83a6062c2c845eb9526419a2a1c0c501860e12291c499095a32da271ca2d0bba27ca268c5730be110ce12e8cc304ad0c662e98b80841b1514106420595420812106c4c509c50816102831904190fb61e585428633195c4ba83130ce610cc268831907da15cc29184bf088d148e4da878f16190fb64e48b2116c60f2c1f6420d840a195c343820d15390c664ff8a2b12fa267450a420d86260c2c00a820d0632443400a81db06262d242918b2f098a15142f5452386260c6c26bc16902e10c663398a0b145628b42b984bd0c9a1e1436f849b13e50836189830b0632083429184d70ae627245b18b8312662aea26bc67316aa135a291c313063619ac00a816917aa15a40b8420d935a2d2454d820d0ae62b0218cc67313ca282c5158a2d0ae6182c25e831889af12f4291420d935a2d241068b2e88670c4c18d866b002a05a45ea85350a962502218c019026a212a1f6cb0f06ea376218ccd131c650aee30483ec841b15cc262831884171e1c4d74205802a081421981db0d3210c4105869b16c5082e105875d029e083415d83cb136a191c50a420d961a08344ff420b802a076c35b83cb097a135c3b186fd0416385a35bcb0d0d37151413b4431840a10cc0b484308d3308142198431029e05a435b8b2e88631d944bf90ad086110ce219869b0d322afa3aec43112fd)) (q (ReplayFast.packedGroup 6 0x2d542d58e250bce1bc437c48dd9c7e162c7254755885201d221dc43b0c5b336c31685ab11c51d261bb90ee8c5b032c066862d019600ac12080871c0e02143a48e0b0b4e23723a4cdff0bda382a21dcd1f0b46336c06680c9010e02040168019010610ec68a8dd31bda33e428c85550a6a197433385c30e9237a41f284a7169d1d261d4846f081211443a483f2887734542d18cdb010e00b400c80831bb637c46f6851d08ea0ea46a0843b0eaa45b41f9840508120f946f44d41810e37b40408dd3005a0064227845107ce37a210cc0cd0431347e6a08d1e91cf35744734d419a1634d643983711a2a379a68fcd1314ba21ca689c3711c2529766ae8a5d0fd5342e042808306c601da611c0850106308a67cc0cd0192155a674c02d00320f9a66dc0c9005204f46f549898bfe262252fc53514be14ba077c2a901de02a2668c21f05491c261b7870913b132f665e8a0a944345147124a1d8cf219ec34cc699143a17545104cbd879627fa65bd17b0b8932be32491e09937117c078847b096531c60ed856c8b1b44a42c64c69882a365a632c1ed056209ba230c46107cd31862158a3d81e2119451e4c5d8836365a62cc1271289313e3468640989719e43d04c418cf23102623cacf0bb62b4a620cb411696177456a4c3b8cf2307a61cc5050cf22d0c253892f0ba2398a618c959024a247260fcb411696173c5a24b438cf22d0c2ea85db16752d0e33c8b3f0ba22d0a60bc1190cf6212c6d788aa97530dac82c838d04c22ea209cc535027214ba606c27506c93026111860105552ff611186010b352a8e1a38256857706dc55140eb8bae0aea024c04901d52fe60298c4297eb0ddc188835097cb13146ba4bbd8c1617ca321c6010c852d3e2468b3682ff2ef40bf8b4e979b17fc2d04bc988be0144621410b820e042c29844b98b9e12e25e0c085059e130a5dec181169d2ee680085ab1f892eb62768b4483d707ac13d4ba188ee3ee21e7c03f074e11441e78b9781be01ba5c7c2cf0501100623e840096db3df46de4b6181f215b25afcb5d1f9a40ec2d8904c96bb2d747e585a71f9d2d762d585a920792d565aa8e4c96a32d447204b5b80621f625aacecf02fa3b025a8ceb702fa3b125a7ce7102f6399a0bfc17f1ee52d1e46c881d041e21123c0c0390f012cde16a8628966b129c3024711839e1ba43884b2b96563792598cde302923c9a596cddf02923c32595c1491e652c9e168825894eb116c53a4b258d1e118c45a80fb096504062d581009623106c4044b0b875211bc1f94b098186035c2594a7588f62f02535c5fd0bf6265c0488ac886a70c441a94a5f836e05ba51ad14b0ed9186615b86188ef706b40f3474d81e6079a241c483076e0b92009c5a91e421be437885e2801b1d341f9800d00261dea1a0c061068118661f18618942317f415249e981ce41cc037462585a618924f3c5db1a0d27864d684ff13712696285850513491ade27c86b693af0984407497592c641f44ba499986060f4432085a1090218b475f82d304b2013c2138074929f13ac4a74975a0be258a49ec5bf0855243e17e839e91f31a1468e48e993c217c2462c45f18b9224e339889291430ac4714489986c2195c1b180851d42180c86248678356020c07c914e905b017c90b47e581ce01ba372ca6b10dd0fc637283f110811b9e0b48bcc8dcb29ac00246d3861e0d4a1f8c0050a7e034c06785551142229c0118017026a14440928ef087df053c8e0433b87de0fc489d40058a22001216ec6290b8d0016462806b00ce001427c8f50800b23e407088e9118a019c03284f91bde0cec7808a3301ca00141a2833110ce3c3482f81ed007a1ee403790610d72451416e8e32800b23e41a388c509f2019403388e911f20cec5198017004604bc0bc882d1bde3c0407280e10fca01741c486d303420af40e786e70dca46448cc874500de0fc400246d3861a347c462433b80ce033c06081e7072a07841c4834507323cfc4168f2706760af43698eb1024a2262369c179038204640c8814b1cc21b4c3c58db491f3231403384f91e6523a60338069118a13e42888f1491a70c441b5833c919b17f417e8640917302a415548b180d601a42e348a19bea229c27388c48a53029429448858c02413a04bc1bd012d010e071804290fb1804450486b8cee21f2429c687142120ce8578002888f19dc2234005800a09ba1c8d0d30f9e1ce418389e70721209e33a8c4a843b209c187821c8ed3048462746db80b242cc0984643844642e22cac5131abd13f6025807489f7166449d8dc487c301641f044c381f246e21eec27306c50c1608f883285f714f434b417781320bea086c0d501ae18a204dc6790bf2026c1138884813717e40bb809b014a088c52f409b82ee128404d40b38102021c235409b82ee22e405983dd0a2e026c011806500ce0304067813503ce21d443c84eb1465026e28b8177117202cc1ee85f91276026c2cc86670afa04346fb82b9006a1edc23f8555037623e215cc083010e14d2086c5f902ee026c2cc857d1172145c05988e91d8e37dc086416789de38d2086c54f068e0dfc80590172006386480a841711a5026e0bb88b901660f742fc893b013615ec2ca8347021a03141788998821b0d1c1208643060a095a04dc8b9013605dc2fc893b07ba02cc1eb8853099a059c22d85348137) (q (ReplayFast.packedGroup 6 0x2b0e31882e685830b0455fce4914b706e471c48a385a6122c313400b8016004e1268e4680173954009802101e6228c06a800a9147120455f401383e639547208e571c96296c5618e510826228c0094ac39cae296c72a8e411586004c2028acb8ad61452561c04d2135296e72a863114b5004e71f88dd00252afe0ae8e3894bb0684159874494b7391451bc2551c8d27862d5826e85c70a14171485d80fa412a000c5a900022172451c2531c8d002e8b08e388003000400588a28e230e041c581a10e2126962828e6292cb296427f8a68924f0c4467742ff8bfa0be4668417f82fe0bfa471c37106ee28da46cc14702923a8a464c9a513c122de1d28c98915737346d485b11a09225e02d83e688c3015433c846090e7016409b4461876211820aac679003a055242ec2bf243107860f082a8907b20f42d485ab1b5920f668485a719f5201e22f8bee8fe3015462547eb82d6389a3c8c365036a0d7a2a9c5530116036a089c11302dd1e0607a84fc8ebb071437d46f18aea35ea356c4bd1585136625f812109b118b613180870102021404180911d06399421a815310b910c611383d083c30064015862c804307843dd905f0041078635680208327032c06483870de101de5b690428043032405f802900ee23242888791004207841be8430804322ac27f8081010600840c9875d038e2012010c021010200b4014801900561e023c8c8c9115613fc0648021017e02040168029003200ac43981e7039a1d743c0c131159604d23aec0810106064c7688121100918b617c82328a4310d441e85208117033406480870106296a03bc08b00ee00b425387d88c3700b400c8896842319cc89040778422186c45f807706d235741bb886280ef34b440280cb019201dc1c38c23108a19dc4ae40778106357443180771aa1186e06580c9010a020c15c866b1bfa1bc2108c8ed11e6033406586290c1608422cdc6751965084606580c910e60e141b88e331b0243aa045c08b1846218c045837d042221ca1becc2312c9084610880cb005609040458c231a2a03241c4837d0c360dac2cd8f108c37084447142dd8ce62572108c5a30116308c16e8081010a218c10885c703ca186c3f5881d16aa21cc1b588ed04c63a0401c80df010e02147ef8a391fb9186e0408085043e31dc133c2490545084616e808b1846218c2d1831f019603240438081010a181c30d8283116e087c116887306fa0a8c15488d906d60be430188f311da1774316821104ce224a316c8d9010239e4674858b1d29084606f8039172e1aec36c82111f6628e47da461b90c61fac40e88730c0e23b41318bf523b638ca045c2dd108a01b40648029003204f40458805025e047c30d86f10c5a0e54754462d8102020c6b2461b803200a409780c9027a02fc1a381df15c5022e045834710e60324014813d0c3600840168019010639cc67c461b908a0c341b4884b02321e44192408b82f20b740648029027a01b40658081010a00ac1c486f101160e541cb825d0482168c30d8fd91fe63a4415782870f01186e16e808701023cc43ae8e5a8b3716ac79d443b8bfe3d541ec80b286cf16ac71742dd8876033406587f106ce166c128824b07a20b722cdc57b17fa186c31680cb017e0c242cd83d10486201a316c57b019a032c0648085010635746fe865f060628a230dc57b0c362ff43f5461b8af6032c064837d17fa166e06580bf06120f441278d1310e50d9e21d87f10c5a0204042808306ce18044938bfd04aa19a41b28abe86cf032c015824104a209541b38c2310c6238c5aa87eb14ba21ca1b3c0cb017e186c18485f90b3619a41b38abf819603241be802b048221cc43188e314bb0dac5dc4367819603240428083070a0d9a473c6772105186e52e830306d2211447188f30cee186a3f8c43b0fe20da44738abf184623b442288e30cee33ca55fc08118122d52473c7f1087619e406680cb01920214041857b11ce2d546fe865f167a28a2403c0cb01920214041884f1bf91fc621d87f1100e34d2551c24d0b911fc604080851aba1fc43f5480791da032c010802d0032021401580830de221cc473881d100e090412383d111e639cc16d886306d6098c7e8480791ce2074378887311da021455188e3100e3454431836b04c63c62473c081010a1fc2378cd0b14b910ee06580bf003200ac21d88d900ea2d4447182410b9e23cc5a386f111ce2a8e4398aa306d635744314aa3810202145dc8253157d1bc647980cb01921bc41be8d9d16a91bc64798081003202140158c230de2353411946f19846211420280290032095c551839501162014097811f0de12d1e46c8b5111c6173c47980cb005609040648029027a094418182f904aa21cc66d8bb906fa308c5a38fb10b563e7a66dc36b10c6308c5a38f0696a30324014813d010a020c66d8b51049609544278a5d06ce21cc67cc86306d63caa5a8c8d919b62d4447986730102021467c8d5d0546218c104821f1b22211267cc081010a20746ae88630fd621cc1b582db1fa23fc41298d8c99b7032c0648081010a020c6fe8387109e308c126824b048e0a8c40e8b471f423ea41438e7696ab032c06487eb06f92d46042808111ce21cc1b88b510496091c55fc2a3157e20725a8c6730b8e181c322484f8cbe38aa403c08501060d9c42788068de302040418d4516a2) (ReplayFast.packedGroup 6 0x38431581cd09e601ac03290551bf23e5c7cd8f8f08de22823e5c62b11c2142c3e548cb81a2033c1c2862b00d601a403383711e223cec2d58f4086d70dac56b90588bab17544654e2b8bb6173c4704e298c022ea2504c0a514113866113825a90df18ac06880cf00ce0e144374e1786260f4a458c06700ca144c595486f86e23caa436c30d067d21a62fe8d1c8dcb019c79b46098c1218ca315c6e510de18ac43486e50c5e219606980d10c5222c2315c62f01a6034403385a30c2217543158f6a8dcb21b437284a710c91b963728004907f075c41f47ff80b21ffa70acd4d204d384e09086ac93bf409c81085ed1fc521fe4ef8b7910fe2e0a41bc083106d381e6fb8dc09c0717fc85c4dff80f201fc7354951886a25426fac6730cea2d026f7cdef1e9e11c47a94def88ea11bc7ad4b15899a132c01a4b01a0ba2dc42738b4a93c301bc5cb803b000105b62438448822f05b4266811691a30214468435b83da2782089c1b506b6044a562cac516020f2458a4deda0b6418c7194de9841e36e26f3c0011db20a1c76e4de3938a272c2e789be9ad303ec25b45998c02166443e8dc48f5b0d143d64cdb8cbe19a42e24c3199b617321bac3751ad1230e39683c9118525860a9896096c30204151459996c21662014c029025d2d865da822f0b4115261bb8548844308541108034955f2d840ef856c955325ac2ee897294db3de46b449d19862048408f8a0a92c31f548e044e393a2138a39dcaaf0e7629b249bc937155207144b0487781c221da6efcb71222225ca6edc209220105ee0bd89d89bb30dbc3694ced8cd2197c332866b19da28ec5c785c489c313142a284e095030ddc8ef473b839a1cea4ccc5f9133126ce01789b28dbf199c54045878b0e1b7a102c5870409374e237909c9877180c47c48a38b7e228a5a1cb431875374617e8a10972f00e45cb48c588f623126b9c487213120ce6b98685106509de27682769367006c4d94a8189962a024fac67713e936d60738a388f5f006c3d7418d81da06326d9c4210f0122de20488b6926f071c0e689368e771cec4ec4daf86d635fa6d6cd75002901de29f80769b430c040eb83a08e9314fc3a44d9183f62e3a6c6c53d1f2101de0e480769b0b15ec7b885c305a61232515c767145535fe188833e929325243ed448d891a18a2260c5dd098125761b7895c9af725243d34d758c063a82694c67921091da625e86750ed11abe09086af1a5135962868a6096af180417a8b569ac32d842594d519a261aac1af4d4d9a9a2e0430a8b829a9b182c3088b7e888b17fc22283d708d535263398675159d351600f87d89a83144425385128417182c1058e8e8f4b1e943194acd89e613b427b8acc9a6b01641f24d1f82d225fa689c2d1048118660da838483e307c430c4d09823e33922c7c6770d4e1a2437e871f195e163a67dc36f23bd0bce179839e99f30c041d04bcd832e06f416a848d0aae05a41c3499387b22f320bac06b132505be0b78175036e14ba674c059141e0f9266dc3bb07f5334600e802f0261245e0628916999300bc019906b13120f92284c12d02561422653c331194d33163b78107032d330607680ac9917098c7654b738be635241a8488380a202a236cc317027d052e08f814b11061fba18cc6d91c2a0c642ef85d916e50c6670a831916f5267e2a6899e8633161c70a831892af04b44ab4c4b825a183227dc4fb12762ed46e28fd69837167433483368af315ec2bc4c09825a0cda5dcc1c521a9282630182aa92af08ac306491b92ae0484092891a92af255c08f8a08925f14144974b6d810e121466248dd91ba3a3473e82851d0d2d1e7998ea9028e3792572c67715c921762fe86030965149621a8c8b0a490ade15b885c96572cac77d4305861a0c1259ec3170256306a0c1c18320b529fe1b2835f029e29fa0c1c4c503052bce1e1842d0a512bae1318bf4957f06f42aa4a5b81e2029a51bc2d51991237646e8fd505123eba46ec28b050e3e9a379c45f1de6310a36ccaeb15e6330457d460d86260cda000c0011c710db620286bc85c701f402f803d050a07bc03786b90d82466c8a5826b23e20b04170836d0c1a1d12160c2af05c5084e2088c98801703ec00540138b460902000c00122c100362dc85c10cd9002e16491b88003002c7228001146e3742005ce55000237440058e3d002639040ce82b101d2084c20284211c9a16ac006847514b5084e06180131c820ac472a80011ba203540f980751986237400e801f006e38fc0f682c104de1bcc36c821305060a1413d8e428583168c2d590891c99000672a800101ca2d1a000c2c1002639040ce80011c9a16ac208800d057a2afa000cb3d0002395c71c8b03960600c409f4b3d883e2cf25aacced05010b061608e5308ea39342388e4f16a22cf2009c013168f38f40d68e388027004c0ce8001167a039471c8e571c8e06e40d981bb048a09247248e3b1ca6395471f8e45056601ec01e8b471c9a104423a882c968f16fc20f840095870ad45614b3d9ca238e40a481ad1c79000659e80011ca92cf623c8a5b9ca60b060dd8e3880030b047208e39057e06740d68e3d01ca2d1c00042c180be06741608a5b1c7239240d981ad1c7638f403d80e50e8a391c3858b3c96a3107c35e4b47880a104420b8e4d1012392a009c0131ba12cf61248e450716)))) (q (q (ReplayFast.packedGroup 6 0x176c56e88670305054e5418aef063a37b43058aec81d70d4c034c1690626385c03481bd0b2101ae07587670e921eb45248af1128a0c443398ad5060a27cc0358153100224820a9c15315be1a142fe868f0caa0c144f9831106ee27bc38a87292382203c0a782610a6a3744216820905422be2182c15315be1a1433d8d1d116621a453583ed1592265c57c826317ea11643974153862219cc0a984bf23820c1439647ad81d61d9c52487ad15d22bc4437887513e521be56a831106ee21bc56f868510d22be46d5899690df19cc29e84bf10de0a423d6c74901d61d9c578888d14921eb44f98377113e265c5878d590e29227e34281db121e38c432a899f070e0b54466488d8ece2b540758a490e921eb44f98adf113e223425080a6913f1d9c07587490f5a04944f9488d897e2a5c0b947498ece22345748af10ce61d24524488d8ece2bc45448a490ce60ddc44f84e51119227e3b38af101d62b5433987cf21a212841f69074911b43540e0887a8d0724fc3418a8290f7273c2b64879814a065a2c4c6730a8a13141488589121521de131892890eb443456a40eb9a9203ac57d8a4906ee1f248308c7515f121be2b98af890cf1414623485986e20ddc5174841992e389a150d1e10e361c0c15088cc8297071c279814a8e6f071439b42f785d60bdc06d4837965a3bda032c065033120d627c8af0905f1d9c57d482596623e3a410cd251afd1cde39b8d7e900320044f948198cce19ac6184801841e265a3f9c1b51d111fb66688336887b0c0421e4005800a23423f4c005106d1f160028b14844300141104599800a1662217c005085d1e3e0028b6c8f0b00146644509800a1422179c00505e5002e002800a8e9f001451b4721800a2ed22a9c0050aa510f6002843c8e3b00145e044c3800a130a37cc00510cd13ee00284fa8dd700144a04507800a141a373c0050f1d1b960028930808b00140224523800a148a367c0050f89127e002849e85db001417646b3800a3242356c005131118ae0028dc48bab001464f4597800a2e922c7c0050d9d142e002885889b3001437540db800a036a234c00520c900d6002803487e338c41024353863a081219fc43504210cee6ba8586860b2be42b9875881d703ac11c8aad15a50a8630384d081d703ac11ccacf18562bc20c8c67b116504be0a984d917ce0d4a091c20f0b1d046e33d906881d7176c76440e18c06029415440d3950e176c54440d18dce191a060c66b0c8d029e56a83ed15e101ae62c8ad480d3255c033c0051dc22f5413a8b1480cb2c140cd4027832204ca012c005025a24ca00bc57501d500160128017004e00141f38f7500ce3bd44c040238a222caa002c005002e008c0338135068a01a40328e1880cf0014053811b05ea030400b806b1cea01ac0338025014e3dd4234819a80d7019c0708005014e076c0358c050a2208e2035c00500d6029a033c0a7000a19ec033806b83b60fc2012c005014e046c7ba80d30046005c0128345073204d4035819b193a1a3c033c06700ca31246078143173101ae070811b004a005c0118005068a04d405382f50182126c05584b0804b0384202811b000a0bd4068806b00d2019c03280251e5e3c3c6f28f371e5a0e942d5803f04f63c5c71286f9228a1d3c35c83f3016a01ba070c11b000a0c0c0698d69014e21e4070800503b622c2053c0a7024604bc3f686b30fe504be82f87bb064613e41828e131049029e00b8023024604bc060811b000a0bd4053806710322004420811f0002024444682a110f2264c8498ea48543046c00282f51eea005c01282331ef62e1a091c11b000a0c0c0358069068a0a846028335109e048c47788d51c561b92091c11b000a0d14150833900d201ac19a884f02461b92150c023002e04c211ccf7500d6019421589810f09048e1138005060608e409185d5047317442ed88de824700141818227119d046e08d88a70246443442042378e3a0ca208dc00500ca01a412c811b024608e427283f10ad6416c3dc8721054220941868237067d0a8608d849b002e048c011813509ca00147ba80c10a1612c405582a10d1e193c19d450ba0b61eec1918ea70d590cee272811b20b61eec3c384a7024608247ba806b00d21a3c32986790b922d9c4178835143a31fa11cc3f100d60194215806904b2009c00b849b07ce19e42cb8d94846f0da41cf4123800a01a4032834504b9046e43c811b01c300140708875068a1acc410411b80d2019412e40cf89da41d202ed1450d721f92002c00512f218ac002850b11c221bc453812302360174067806900ce08dc8d68ef8846f001428588e1114e21bc315812302360174067806b00ce08dc8d68efe846f001428588e1114e21bc31581230236017406780670b5646b4781405d8fd201ac034806700ca01740a181cb038637ac6f0823704720cea437c8a7000a12f4432c4e518a51abe33a86ae8f970c341b88d231c65142e285886f0f9601a403585c701a6034446a8347086218a23e5c8c100d201ac2e386070fb638cc3154005800a219446587cb01a218ac0678067070a0dc479f47cb89da227a002c8cb01c20014253887910f6142e27c806900d6171c3038ded0c55001606780c100ce00140f387cb10f221dc2858f008f97001446580d300d601a4013849d0f96171c224863d019e03040f380051196) (ReplayFast.packedGroup 6 0x1ebc09f41e981aa030c1844193992e48041b04153a1a61f6c63a90ef022714fc5b7410b8c162de2075c0eb15fa129c5ea40eb868a2f5457e867b01d6301442f83350cca042624d8a9c81d7044c113821f068a2f540a98afd0cf60df4075917f05de09440848bb5161e3a82084c151185503ae089821f01d60d14089810904a20e6c1d081af070e47141138225026219ec50e8bd5068a044c084825107360e840a9837d15d21d3c4a18afc8213044c10f80eb0226089410b8131020e087c1a2832f02120e6c1d08279035e37f4168825c82132f541be834515fa0bbc084862b09b104260898225044e042c33e81310cf61d9c86186231a9a1aa4084410b822608945ea8131068a0cbc0f48193020606f40858afd068a090c16c822709ca447c303820c832715ac74b411397aa2bf41a2867b215a1b0c332865f0cd230c4437807102260d1412f411395fa2f541a286c30326044c46f839709b1237e1778193073a18ae0ea846882270d145ea86c315fa19ec85686690cbe1994618886f00e20bbc16c8c470226040c0de88df068a2a7c36190ad15fa064c315841f09ca19ac0f286070a620836530820c988f0d145ea856b073930c60a9917f05ea30ae5ef917f03b61a3c08181b5032e119c7344c1b83ca12045144be78ece27aa5f0c31116e7098c30a8b7282c7058c63d4bd5868a2bbe6fb851115dd2f061e58b4a976b05841bd8e26961f127c302420d961e083431b47a98c4641446838d4c8ea3272c5c18a7b1b562d2a106c7a70f5223043a8820d16b12eb6661807500960ce2598c9bf0bba272a46fc33304b60c5412044ef8d0e216c30788df23690a4e0cf82930a3d115e4a28ac915aa115c4cb416782ce13bc8158b308a1b140c286895889eb13d45d2c50313592e862ce8c1b0afe15f40124b938d362d625b6c5830b8e081c1678a2e92c32de44b88a7912c22d8a587cb0f1e692d9e2a28b0c92c319cc4b0436786ce38142d38e0a8e271c4c24085c69083458c4204b5580b221ba1b3c5a906cd2d36018801f0261215642a8338967f0c4c306897f00b2034a59ec0a9018a2d5246fc2d511bd2cc62778cde965b11fc2b64b158a8a2d62587c54516c92c1630587a495fb0c741a2851315df2a7c7994aed84c634e2067cc750fb60c8c0674ae981b2467a3b1c6730ec507a6199833500ae07a256ec76916912ab6556833889131a1469443ad875a155c30f848882f737640bd81728553021404082a883c317f4042808103c20a9a278c4f115f9163607f81f088b315cc2c6422180660be411085fd08b12b5e3428868954f127404d44d79366135a49ac67b1d411bae2fc859984621baa116c22d167a16620afc13f22c2043c0af48db926a071446d8aa680cf340c0334ad38cae33b23c2c02b0f092b163338ac48d5b223435649b3806226ca446c57d11192b3e03d8dfe8ce319c46fa41f58d160aac0fa82a8872319dc1c842e3855e0b8a080c41102011e1600e878494bb03a452e471181d21c42562c3bf0d3d257e27c8bac857f0afc5d04935926a07344af494f89e2253a556c05910a92a7e201813f062e0cd254bc0590855055e3c881569033197440c4a87878219742e448878f22221a140c2ab05520bac1404a85971e171a541c05907cd29ae177839311f5055e0ab835e8af308f42bc462b8cd20c5418b862b0e85294e2128c70949b45848b181ad073915e613a8206845308a42bc4a0389e213ac5014a4989d62cfa51bc65d0cce28a2517c4810c512876861867d0211058e29f81629313059401a498197c20d7a4bcc6ab0549250e2108a9e928305ac45c85330cd60aea45cc16b0a69085600e8215117124fe0478532925f008411386ea8ba32fbc53a842a863724bc2e889a4822f0c6c08b4933927e089410b89329253171c5f78928927f0ccc19c812d0dc924ce01286e5066924c61fa8024925314bc32e8a16924337dc519490b838a36f230cc3130d86242c30c876492170c4c3618ab906bd1fb618a87ec91c319ac29748bb8bfa0bfc10f82f90d5622ec155445781222382094c12908ad1eb63d682a491df0f1456240ed81da0a9a1a1c23506852386090800091bf04341c348d5844e380a468c1330001233e3d184b0919741043b281b502ad22c61b887fa914f351403a47e981f21fa2450c0c5047e10ca44fc1db002922361eb89bc90df0424098486780a6015c0cd483585ea45fa26cc39d09b215b2400c9ed084a27b42b6841b1b091eee06280d909691ee62788a528f5b33341534773894a124c06d46838d0e0fc20c8c68703211a0621782588b13120431e84ab0fd20e7a0b1c5451699031e50781331366058c06344e3892e12ac06d445984ea0a921f6c02503350f4e0f9825886a7181c87c4305837a036a150c7b702e107762b6854d08d1054e0ee8cf881d70c4c8568345044a1d9452180d3820e04c2035c06b1506034c764406b80d619c407581531286060e0e28c1082a701ac3b980eb906a1a0a035c0eb02a601ac0c18305188e034c1508b92860b05a434087bb0f2e0a84543830506d203441b1842d04c2293454243058d021ee48308c7515090a863dc90610f761e5c38b8169208614e45ea8ee11e8619ac130842d07a6164452687f302321fbc51541839d92176c27180d315ba0c341b8858881d7054c035861b01d601ac18981531d92)) (q (ReplayFast.packedGroup 6 0x99a1dac767021614b45bd89bf0ec22ac2098c25917a204c41af430981d60c4c3068309066628ba184c37d0b8e0c246d98258870f33444bf80d300e20c2412c437d847e1b2c4434267a1061e3202ecfc91dc63fdc70e8fe10076017471242178ce2083635b878d09f21da20fac4f90ee1064e25d8c53030725640c18a9a8263150c4c1406b81d601ac18c87670c4608346a68313026203ac035820d06261d9c6a686230632064a0efc67d0769064e0c98f6a8263183410f8765192e3daa035c131004601ac7638253049a077c3c0819b066e076432f866900ea007c58b41df81d6008c0358253049a1d9c0fa860d11ea0dfc1be8ec7066e0c5c66d810d138226c40ef813d19fe2aa47a041f58f0201aa0bac371151d01ae011806b042e0e1c10f81f51096183419b865f0cd22b4c13381751835099e00f809f04ce2c5a231c1d305ed07d61c3821f042e01ac33d8d3507be00cc30180a503ea1a3a1c3c21701d619ec3b38387042e19ec3438320870f23d41bf851b0643118c347421781d60c8410f83870c1a0dfc3a48767042d0e1e07587670c5601ac075802302620c843b3832d043e19ec3438c23031601a42848579004a144c1c38ad515be0eee2a28276870f059c23e90af077614a42e08b090a190c86035813101d619ec3b383210c320dfc3a488f50a36130434883868c3303ac3b38671063a1862348c56b0d1e066c2338604864303ac3b383210c570dfc3a4821791ea085a190c06b00460cb407587670262064c0c5862b06120c74348430981f6260c19083088d2308144128b7b15620b6c4df462b8ece19c42728619840a26fc29686a088c7118c302452d86e22ac2286c2f704b113661b88aba87f3036444588fa86fb2bec4a28a8915f2182c3ae406b8ece03ac1fc84d907be28f4231806b043e1e14140406b80d614341be837f0a2619c4296902289b303ac1fc837f0ece136403544c1974a140c5a08b4b09822a6a296c691166114362868503153629645a481c50f821c221fcc7670262008c07583130c32183410f8225048a1d941fc83df0f42124429688ca87f3325c0358513063a18ac0b38a3307f2245c3f446918d221a865bd8cb315611866075876700d62d3430c862a8d231774348451592d62ee455844d986fa085e289831d070d04be53d8973169604bc5b2410b82162dea035c67100d625145dc8a88826304c428a8319159a1ea2098c02301d604c4129824d042e3b1c3c0833719b6066c086874c842f03ac011813104a617840f1874906fe37dc28b837d1f26408c46d84d9042d17863c0860c89b317842ef873b16d1085e2ee8dde826303ac33d8df70a2e12bc35084d906fe1d248348767026223d43a885dd042d136601184af01d619ec1898dad09b20cc410f81e30a2e37dc3b28c97146513660758517095e19ec6d686710c1a2d3430c84d90ece251454486d918211a464b98bb9157919fe2568cc28bb3096c43f85d911dd19966cc8fe2841b188c3b3837f041918665a68d348a931d9c06580cd11c51406018869e86fb152442a81210a01085e28b8df72045083647a867e804703ac33d8aef004608344db8619094e0c4c36182f1018a085c5d6866480472bbc348849b00460df41898c770d8603ac45082270ece353410b8d1f0c4619c480d8b1911be257c3c686390ee1237e1028b9316f11a46450837d06261b0c10b8a430046064c0758c770eca186468f8161018a03645d685571e6a1a4479582c70cc91a4631186911e710df6450862301d61d9c1bf837c91432bbc01180eb041a308c18986c3148624cc63b840303161864062823f0666171c1fa851319862caa199c0d9166e254a106c0eb11be31dc1998b8d041a1d9c47a88a093bf244c5a5494393822202479c0cd01961d9c31488f291ef0b4c51748e38c52238a46fc0eb0ece23d418b88de9117036444548f38042021c042837f11da23d44ef48e3810a0dfc476881d10c623cc47a8c8491bf04fc450c37f1e55209e3b388f48dfb407c2c58fba826329bc4df81311681134e353882711ee1bf426945818b022a1a440c2c90611155615d855490ff17642ef8b3a8f83182c5a540ef81de0a9233fc3191c29140647188f510aa14042ef83c909ba1c343e0867e865f0434005425b84b60cbc5a0485f9f6e40742c590228a0323d4280885586e22202408c7671a9a38cc55b47af96922044590432f878a0f2458d425b878e0f2458341e9903a098c43141319b562de2011c1310046217c075837f0ece23d42018f2a80470cbc01184a701d607a4113825b0ce21d9c86987db066a1adc3c6876999661dc219ac2c518ea2b744b842c596961da44b9425b8ce2152447188f509f2279c19a41e981d60cbc42a80710032008c12f825b03d20b1423440238046087c1138511041a37dc79946d9838e07145554339969631e45b84023865e0ce40118854866b434c3b4872314ae36bc54c402380e203ac0f1840300450cbe19783348d5317b443f4335866a04c61898a430d86089463b8131020e1d92332c25d11423542035c06b06e22a2219ac665066a144c36c8b468ccb144c075837f0cca089c55681a713da1d9c31188f51a9a0c748124665969a34d40758749169a18ae28984d98fb2059a1c3d01d1c3a105c811437d91ea353480343458ce633ba197c0f5175909e6339918c841b) (q (ReplayFast.packedGroup 6 0x89c3068c230ece2aec3058069156e15d40858c4b02561c8454d80171512264c3a18a8f0786033c1b483611c2e053c5398aa4802f03ac54d8c230626140c09083c3002e31d45bb83690f32385c868897a802f1f743a980168243089c5d0410b81d61d9c55d8069156e15d400682270c1a0c4c0858a8902421fb46a883868243182c113860d0626308c300811b09f609840838bbd0cde0d82085c0eb0ece2aec0348ab70aea182c18985d70f4a0da41af826102162ef2034c00d044e190c184400d81d600343b386231a9a01a41bf88f5022b360487c4069801a03ac3b38d4d00d2046c130811517062dec4588abc822b03ac00680690236098418987671a9a0454090812d0ce618e2096c8b116fd04865bc8b750aea1c0488e8bbc8237087c306831301d6221c1b280c505d60e0c151818f110504563b38abb156e2ac42e781150fbe1ac4304411596ee042e3cb87a70c1101a63b38d4d076a19cc0348645157901a61da86730ece01a431c8abb051a263a035d0d30d121ce43998ba880d32adc5c085f71389017664b859103720d82006c0eb001a01ac03488f300ba046c338876711ea042c18a831715a604541a981e4822b0fd41fb8035013e22bc23183ec821703ac006806b00ba087c08d849b066e045408c84e50ce21d9c47a89df052e042a08ac06900ba087c19b812d00d6003407588f30236126c090812f029a0f9c01983b3076204544cf852f0a6a152c0c782f7115d0536090805d043e0cdc01180eb00d6003403488f30ece23d4215824d16da171c01286070b021a5421687db0fba1e5c392813909a235fc53c41399afe29ba097c12101d601ac011800d00d223cc02e821f066e04b408d849b025e0f9c019811503e61d9c201867111e623d41bf84950272092411f82a30b2e1b3c0c789cf037d04e62e3832f04b104be284842b049a12543c48b6d146e0f04012410b8ece23d408590f8824303ac035800d00d223cc02e821f066e142408d849b0ece23d41fa83f7004a08f4103826104e2165c0ee8162823703ac006805d043e1d9c47a837f0a2237dc08d8337062e04fc79f411b9bee14443b388f506fe100c79f411594762a12034c00d01d601ac03481150cbe19a4097811b09ca03ac08a83170cd601ac006806909362fbc52f8120823703ac08a86690cbe01ac0068069023604be24a8a28823703ac3b38115062e04fc335806b001a01a433888f506fe3cfc0fa849b17de297c87c860b12c1045602e821f066e2d34075806b001a01a408a84e50236126c09084951dda28dc09c41218ece099c33888f5052e04ba08dc4e5066e04643b382670ce223d41bf867b07d61074419811b17de04840c9813882430fac4198b4d12c2133c097860b130a1bf4813411581d601ac02e821f001a2d34034876704ce23d41bf81150242217a08ac0eb0ece19c400688f50f1a07d487c90d50c1607144b840698ece19c447a837f03c614446fb8f9302a6377a006c05d043e03ac3b3806b0046308c189860d108204540068069004a0fd40ab814d031609cc1308a2f0b8e0924504846902c20d841b4816382c605d43fd860b16ca2c8c3b8869a82eb2d241dd8b6282c72d045ac8b1504ed05363b385111bee153c4f58f6080e32dac2968ab1039a058a006c02300ba087c3068313184603ac3b3806b0ce2099c006815704e601c40a684e5058a0da426c8361029e126c23481750fd60c840c142c589360b120a6cb4d145e171c126842b0243016424d83e680e30464288812106d20d840698071152d04562c18578801b01ac1fa805d043e183408c802306261a1c07587670cf619c4133814d049208fc45185c10b7200345aa886f0976133c02882ab0c062fbc4a081830b220e1408a832b10ca2aba195c5111bee217c0ba83cb15250c864a8899a858b1d9c1338671058a1d9c14bd0f90c161eba0a6c06b07ee017410f860d1b6601ac02e821f06261834611814d0cf6096414b8ea084cf2d04357896a82431d9c0908338829b0d943c880d305ee1432090c76702a504266088ab080bb03ac3b3806b004604840a6837f11ea03ac20285a30662094c1278245148a042402e420d8ece2aec4c78aeb147d017602e86b70f1a07d416d832d1db505360118121065609141298331041201ac0758c230eca053c64b82170666171c1fa82ed022e059448b911f076a19cc3b3820d0306126c25e814d02ea1cf41e585eb09b1085e55c8886841b078c490414d842e28ca090c0eb00461d9c035830906fe23d41068121049a042628d867b02121442090c0eb0612083427281210ece23d42a4806b0a860cdc133811904b201b421185c70c0e1a543ee86d50299083609080eb00461d9c18488f50a920dfc035820d047a09241268321066e0c5c09f8f3f0d6e1e340fa8eab05b60cb60a38e0e8643146c33d802507ea0c84215420d81d604843b3830911ea15241bf83b50ce601ac2a1826704b208342604267866e142453e8943040e24c42e34121824203ac18483b501d61d9c47a84e50ce61d9c8758334824303ac0118767061223d42a4837f076a19cc0358267065a2b4c2a182490241150e0758cdb109e27041fa88810dca14360388258824308347718991120e04844d6426781d61d9c18488f506fe0cdc2018f3f076a19cc35b82670f1913060f9885e84cf07d416d876711ea) (ReplayFast.packedGroup 6 0x7a447641e390fa00d411786ac81db03b43d641df84c23b2a0eec5751a7107364d68127120d072e1058af311d1071e59c81c712b1070e51685cf144d06fe0298a5a83271af4404846a8323286c27f8a0a823b047401a418b89d613c20c1c057046505d60428081054d058e1e483c7151502ce00c802d07ca02ca0abc08516c1054e38b872b025d05368fb8b96827309242e24131820a05c2097c17307aa1b4a095d2011bf60652090c571041e09e208ec02b0441046e2438ac4822f039c17141158336041c520410b948e065a084c1db1cd102c617a80b081df06dc06d40eb8132158a069cb1309ce2c1a067c96309ce2562057cb3907962c4a053c25b014d01c633987b080d72f04591406991da2014431881d112218b445f405989da2d02012c9ad160e02444ac4023978a2d0200bc5050f71003602c8023044e003456086610862005c01288ba80b303ac00b800d0046089c3b388f5158219a42b785f9127610c41bf827f00b201a4035807106221cdc4b88b7312d901c639b890680d724b4472875c80d31d9c47a898f156e2aec5f08a3e80b3089c2cc8231125e0204332881c804703ac00b882700b203ac00b837f001a008c2fe806a8047003400b876700d218bc03880af0ce643540e181cb0ce60c4484190d30d1243e487782b50e461ccc23c88d306822fd403e82b700464422057cb79137e2bac3968725027101c600680eb002e0dfc02c806b0bf61d9c53782dd14c619cc46090f921de1c8c30388e50a720d0c494406b8cf6347485f8919000501a602c8017001a03ac3b38ab1147e0c4403482ff15ae129c1308aa515361d241a88503118501a60758767002e28fc410820c80b3016407580170ece23d4006806916de29a45b5867300e226e410f85fd00d501c6339892680d3016407580170ece23d40e6896680b303ac00b8767001a2aec5588a3f0ce601a44c782ff04c20162034c8f5147e0c441a28ab080b31f545fa40238ae219cc869868921f21c8c39c873311a60dac2d48278802f005c006868710d1005e1898c23001a008c00b82270dd5005e00680230cf61a1c00a80eb002e01641f8805d894e0c7202cc6710ece2de45ba852d19e5008e0068023044e069c3f68b3e804700340118017062603ac253876700b219cc34486a721a61cfc38187db00ba04c45bb89371b79017655d8b77156d01663b38b7911b62dd455886150df5008e00b83131846003401180eb00b201a411385f912760172034c023001a016400b80eb032201a41048331015e10043b3845707be059c12d84e50ece19c40c184d30a5a1452034c00d002e0c4c61180eb0fda01766a883f900d21a0202cc2530bc1005e343800d0cf638c4006867b1d4218ec0068017002a129c00680eb06260df400b8015004610c43b38059066208944ee831d0ce2066c10281c10211016600a81910b8e2fbc1898c230c1a14240c585c50a2619742b686470759005e0068059002e087c17c85fd0c1a0aac255849d1105005e02c800d062603ac1be80170c42187c4438ab900e1005e02c800d0862129c02c80eb06260df42e383f50ece008c02e8c23019e0cc417681171bee005a067c0eb00b20034189837d0b8e0fdc038c60d0626308c3f6897f00d2034c217850c80b30034343867b00b201c410f82f90bfa0aac3068ec700a209642de85b710dd01c60758313001a0164310888715721fb413d4059801a19ec4db80eb06260df42e3802300ba0164289831d0662094c10b8917146501a606a827b0f210166189860d0fda2d341fc83fa802f27ac0388673132a24e455586d908950036075800d044e1d9c00b8b83157a016453d80691a9a38cc3ed87e30e561cfc5758e29139501a653d864313962bac39687251b5d0166034800d044e183418980eb0ece005c55e8b830c4635345c08e330aea1f6c3cb8059023a046a02cce330fc61cfc3ed879706e22e0c4e585f30df609841c681c506ca0a141438973031e39fa012c227132619ec300822d110a2ff443e83db0cce196c1408b3d01dd005e0758017004a1d9c6a6837f11ea188c08a4025801a03ac3b3801711ea190c01280590ec226b433a90f880b3182c4e4859b169100963b38abb041a182c87640178ece0034113801700b200944c9822d019e3534189876702160dc434a87db0fc61e5c39f8bdb1392268476585b304c210d41b281691369033e0068227045a0c22012c059019e00341138c230c1a0c4c343867b174204840a681df00490486075800d044e308c00b8059019e2e843b38d4d0c4604841b882271896308c306812b06261d9c356878507c21e946a88d1f0a0e0ebc2eb8b5d15f22b2421a8ade82431d9c40889c506e2281a085cb45138a0dc42cd40cf801a089c18980eb11aa27b4321906b002a25fc1fc8d1f02c2144c2ab8d6080b30164067800d002e089c306831301d61fb40858d5107b60482067c00d044e183418980eb0c860df41c34059802e0034113860d062603ac067812f00b2042a0a6c275023504c6485896c82171d9c069836106ca0da4130810b14ca1f6c3f187970e7e3b2c4858970825f033c189800d044e1fb46a88120825b15d433a8d388243003411387ed0c1a0c4c075867b0e864234333865b0c02226c069804b0261042e3b3881112922d12067c00d044e183446a86db13d9005e0758313001a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b843938b9b1496210c47c88bc851f23ac006884308aa0a3c1b4804100fe01f423188d714ee1e7c3998ab510c21a1c1bd83790ffa23c471886570a45118e22a807b00fe01f424485271179115640d88eb051e0da4020807f00fa0034421845511ae06fc3fe88f088ab01e403e8830851f010442d82f51036010442d82d900fe01e403e830311e20a3c38286f717d623aa068cab508d5010646380d1001a115403f804088ab20ac88688948577003440a40d18d0a01fc03e800d108623ac0688861156a1cbc3818beb14ee23c441d88d681a323ac0068463100601ec03f801502d20d1441f80d111e226dc49f8657191a0aec242855281a305a403d807f00f201f4317860b08aa1ff44478369014a03441b18d731cd9115603f807900fa1d5c22a446388c611ae006884288c727c4454445996fa218222bc283002911163b380a68053006401444438c221df201ac0350d66303211cc58b047110ee1518f62886307441cf442385ba10766128c270d1d100e3b389ca86af1b9c1b0410f86ae043c33642a39be60524781410b82160a8a1a5c4c506950fee1518a3b04b10fe600683d087eb00340e181250ece307a1f8c5db05d901c6339868900e21c7c65743ed824a07fa1a5c4f3069503060b480c087c300cc5e841ef855e07bc65543db8cee239c6dc868905b2082439989d705490f6630587ca87670ddc34a42dfa1a61f6c39c87cf0e4a0dc4486838f05be0eca112c80b04490dd61ba87ee87ab19cc22c43bd8caa0ef2051cac70145043e087813e87a31d9c51643c7880a17621e0c3d110010ef633188188047269401143bb880a13d21dacac7131225fa194c6770f9e07fc18383c3140a0ca21d9c30d1c66410c3fa90b708f2068c7b643ad8ece286a1c8c4c50eb10e1e00689cd221a0ce21c1cbcf06ff36a42058d9686fb037c65189e086d725f409289ac86a71d9c176430587220622020c0410a750bc633b86d6845b182c51542038282458c1cf41e983d211c423c903c83d340e42399044837f129c04d8767001a06fc09989d10a8e20ea0f0c00d13e506fe253867f03e6069a0b5c39900ad04763b381e8813b0dec1cf408b813a17ec045811d0d0a05a434786570ec904760b58305013a08b404586850bf634741a1811c82d7022c04e86850bf634741168343011e04762fd849d122a06fc23540a38dce0d7a045c11d0146128404581e105e21dcc249816b06a62afc29941e1813a17ec05181e1023a1284045864104060d4c3b982d304b246dc1e9846a86a705ac4a588b88407129428582d50a6605ac3b941e182d229c208ec0a30d0a17ec68e808f0a561a3c32b8364814717ec051811d0d0a14ac347867b011d0476250809d014617ec87085850886080c2aa40a38bf61a1434786550a5e22e4250898a813b0d4c2fd86850d1e20ec61d81e11282028c08e82f90cae07842fd82a706be0274285864086a7028c182c5fb0d0a14ac221868f0cae0aec1b08365094a175208ec2730ee5028e1a9835d1a0614bc32a84cb060a028c08e4305928217ec34288b5060a1dca1a9c00d011d030606083648397182c0e5415f88060d5c0af435193a2234219ac0f106690d1e76381fa868b09cc1bc8362833302940cc80e0868700cc00f823283871a640e1426b81ce09ac01e879486831e6c60043398ece2ce219bc0c5059232da19ac46710ba310a199c76d14ba1c2a0c8ca030321012e082804b02690cb61968f8d02823c3a197c10515e90cb6787832f1c02100c76b81451f8e0cb409f801b0ea904d60068134865f050c76b84031e1d0cb607a80fb04b90cae61f8c3d0d1d072e2b981ca83330664130855c86432bdc04d4317865e0a4e5048d911b91088e25d8535135d081e149856683c7078c43c80831902041c11186ac83c702943008679001a078c018801f088a1a3c343813500c9078e0f180a50c0219e4248868f0ebe27f20f1caa7040e3b0c18b888d03c50c5e07c831683c72a9c21d81e3040e3b0c8c482071d8602dc3db43178a520f6425b412f8cee1f2486a86890e5207040974315861e26aa188c6770d121ccc6dc820911ce203c16c826114210c261b780a506121ce438b872b02e625a4369430993b247ac0e082d910f228240a78dda825f1c7c097417b82f61a22182c273054d0bce3e783071b110bb617982ec85ff0c44575837721921cb2179d10d16890bb60068a2685d7486c51842e38c16299a16ec76713a10b160068a2a856f11fc18241c38386288a14bc7670bcd025e04b8bcc851b142c0408bcc84f32c7c4b78b22839b07344be41d785e6075c06d404d809a2b0213bc1db10b6324c0cb4271837a1752133ce1102e508fe2628545124508c61318ae102e508be575837721d905ee39f871f0e6605ea10dc22f043600d2116c5f90d0a2e1a067c94f019d005e1bb801712c9040623a810080c7018c03f846f22e107ee662819a809b0134253822c80af00341a3404d845a2914343883b03f6007c02d804d00ae014c43386cb15720364167856b0942304c343883b1dca08c43b38adf15aa2bc44cb8ac9133a2be2118c3ff02cd08b600a8a4483f707ec0068232844f34a43308bfc844b083c48242218cee43a2080c0e70562040210fc03b1471085e51988d9042e05146ee421791b2375a106c3bd1dd9082e5738360840f0bd41118a0883d3) (ReplayFast.packedGroup 6 0x1afc374819f020e063c57a8bd90936318c2c583cf1dda31aa0cfc0e502f231140cf81cf03630e2402b41318cf6325c09840518d1a19ec65f8bcf028631cc1958c9700a106ae5d98ca50d1a19ec62d814303661074028c10500a105ae137815f18b503de652868d1766316c0a184370839036607b816b03561d9c0d880d907ee12043e140d981ee05ac0d58d670ece06c406c84e30cf21a341fa841d0872316a0d8c6530c9e10f421780db066e08e20d5c655036206ac6b1853104de074c5f342bb8d1a19ec5e78cbf02860cac1978c7284ff09fc20b8b9884ff3bf45dd8143185909be346867b0266108a136c67b05ba303a11cc657058e0b0c164835f11ea35346c1422b974e2efc2d88bd2842b08ac60441eb86de0f6a04ad0d30d121f6c04a41e9a21a030a0f0c4bd13e9068e3b381a283bf3b1c27e819a834721d40f040418cee18e40204199861e19dc35389a915ca36e43818119029e082464582ed217227b42ff881e8317190c5ab81df05d905b624280b682b3038c14582e0827f126c059413d841223f208dcdb914f1034e0c580d2822b04540cb4111873e0e74685843c821f0d9c0cc40e98f5a08545c740959c66410c23c8371061a1cfc38f86b5071a0e3c54a90b701d2068c04a40d5885a17d2061c767153502ee104800d0fea282a020c04105bd02e60208332816b0104416409580823db2045c0410e89014e020914c801f0104885400ba21a2cba004c00905120a2c6864009998e0a1c665400788da002400590fb000e003a019c39f0f7d001e23a853908da11c402980070cba325c280813e800f14e4236800708ea11c40298b51050600cc379808b021e11d429c847100a6325c08d408b97f6346c1438d3a80672d4436682cf04da09ec3658033231205b40458e1b01761722029c2a1027e0414773814102863e52028c1710265003e00384710506003c6d88ffd00a63a740288eef02863e6c0088fed050a0562028c28300a63a740788db1000e01443e3405385060a2c1438fc115b23fb2008c1ad0e39003e23a847107de02e40088dc11a86357c14190af0de629d4601828b001e2b64670401188ea11c41f78539090616fc23683b700a619ac008405397de16d42dd90af000e19b408886df093a043409e400b88f211d4004853908e207a414186f30016014c5a88fef1d3e0a241438fc31ffe093c80c40538012002c141853908f211d423881e90de6404474d8feb050e0a2422b8ffa801714e4236847908ea11c40f4800b14ea0a0c24180532312112404a845d016a169413f835d027902d606a8ab90471025623c84750de63a6c01c80b5080a01bc35d9193018611b4224844f093602540bc90951f3205f464b8f8a83d3211c0f4841f08a9002e141800b0177197464b869f00a700cc018827b01aa04f2005c2830d96002c50b8011992e1a7a005c3b7077e1732004c47108ea11e40048f5f1eca2d447ab400988e211b429c800b1e623d646f78283083e00447928c6b01763d7400480c5059e0b5478e8f3d050e397c3d1837500a63d143178a5b066a105c25b885b1d422162004c283083e004479280bb1eba2ae478e82871cbe1e8c1ba8f450c5e002451886271e261ae42d18a208177107c1418f0b05160a1472f8f1d0f460ff2008cc6b000e093c59289c70b6a0eaa005c00708ea0a0c04380111ea2319c79780bb1e46002c31e824f1f563aec58484250d1e167430240bb85060aea008c483016a02ec14185a30b7e004401d8b511e2a0db403786b9228a38940f582cf1e3d07ae712826f03d63c7a008c28316a23ac45e48e6100223c9c143828b1e3e2b647864331994e0cc43e64457849e3efa22acb5b027d08e68168fbf208e168411c43fd8d9a0eae7858f450b3a3d7411cc41704710dd63d18f45083e2fe47ae837507fa00cc446800d20610aee15d8f1b15b21bcc784828b1cb90aee1418287050a39747848053057505667e083ab17f1003e0448aa1050e3f9c51886b9001e05646f38105194d056628c8159192e3dfa1f7c283206e3fe41f78e9905160a1c7de8ad91fd10fbe14186f286eb28c420b86c1105e1bb418fc62f0b460a5a150c41f1605030e06180c50b4a09ea147cb010636008c2e782ec8333382471685b11c6d03be23f80ee82c303541bd8161013a06540cb889919aa0d8a0c2c3f9169604945a5831f18e213940ed818514f605cc536871516ca1ca41f782a0830b2d2c18f8c7109ca076c0c2837516c906160b482a081a3029c6164091814a12c203fc119033101f66988c5480f727fc48e809112f901e609980a515fd01063b380410cee11aa020cb85008221c403e880300f601e40e2818480fb01f438286f7051d01f603f881b08aa0104438807900fa2e7447881bf11ae2224235407f80f601e403e80d10d0e115c0b488eb00fe39945ee8acf1c6223c46b9860b1cd901fe068804108ae23ac03f87030fbe21c404f855f00cd115e45e8b8b0eee1c0c147c8eb00ff115403f807d14ee235c0df8beb11e1034643080d10e520a3c454445588d6115440d867700fe01f447590ab11ae078c411888e88ab01ec03e845708b10aee22f8c42851f19d43e44041851e235c33c82bb00f601fc85f88bd00821c9c5c4404180820a3c46b81bf11e223ac03f807d0f3a2faa147c2bb11d629dc3ce88a9051e200c03d807f00f2)) (q (ReplayFast.packedGroup 6 0xbb40828ca70662041c14180d901d604ca082cc2f0b56307207fc67b0cf2070c1fa85ca81b30e2401080190cae0bb441e848106ae036469d85ab19e1036633c80e714621b048a582e905c2173c15982af04ce29ba03cc0fd012601e401680190cf2107c5e38d431b1e039c51886c1229603fc61a82450662340414182b101b103fe33d82dd02be31ba07ec093005a03f407f8b95028a2e640a08b9e81ff329c0828b9881fb006433c80ff048a329c19881050506315c62882b101f903fe0a48147181e050460a40fd81fa1c3c8c88a3118c503f607380d983620b82049c02d0d1a024c1958ca7020a31ca049c0790126107c6e08147179d024e03c8405005a00643468bcf1a96365c6d4803f074a024c1958c73048a036435d87e481b300646a580e71b5219ec68282bf1b9a036469383e301fa04ec64b817105b903660088143197d024e00c8d4b01ce19e433d8245066204cc6828ca7050605e43f280fd0d760f8c8c98d2701260a6460340b38ca6193c3514079834605ac01681a300f22f3c11c81cf08fa194c32782450166171449240b3854231ca03cc0d908fa00b40d18417082602cc5e382a1034600b433c867b0a2e15ac13f8ca7066204cc03c810701d612ca06cc02d03462eec6cb82390166363c1508c62816719e4329864f063209142e240378cf20ec422d83e6805b00b45d98d5500b600dc6b380511aae02cc2d185a70c4a35aa059cd5500b601446ab80191a5e039c33c868d0cf602cc44b83b11ab6087c507841c8167006469780e71aaa116c1448d3d1ab5014633c841b0f4100de00c825c805b00b400c86790d1a19ec6978bb31ad60ad401f825d1ace07e43188a31082e27a435c81a305061d1c0c188b7083a355c20f81471abd00c607382eb158500b600c825d005a1204169803700a200c431340518786326c462842b0ad6036201bc2d303f200b41e180190cf21a3433d8051016608cc56c8183006e34bc5d98bf31a221074036828703460df4215817909ca29840e640b380321a346b982a680a30904018c5a31ace00646978bb31aae356c01f8db4805b0064451825c8033014400c80b3034603fc018802d09161f4c13d8bba806300c407f802d00a219e4329864f0b9218f418c4031803200c207fc019030100b600c802d0063092c1248bb2805b00c40288401006200b402881a30cf203fc18c883d05f20bb42ef89ba81ff04c43b38031003201441768401045500c6329864f0b8a1f0c3468051003219e4125824317a62f3c5d187670062064c1ef80a7177500c63b3801900a21af45e186790fe218745dd8bab0b1617b45bc401980a2194c327818f0802006409c8051034603fc20a819e803301440d180ff082e063c34686bd03ee064c3f887d9006219541368529003211f417b8657052a1e440b7829d0356007c33d8137074610042d185bf1a0a0cac64a858d1a4d03fe0c780510d1a1af40fb81930fe21f64018865504da14a400c847d05ee195c14a879102de0a740d5801f0cf604dc1d184010b460aa468b8c2d190e16fc07f81f119ed09b60c780510d1a07dc0c9808904d90aa60c780510d1a07dc0c987f10d7a362c04486791b360aa430e8d9704da345c17c86a88553063c02884010ca6193c2e241f78cf201441ef81f6851335542328bf2833f01442ca418f80a2068c0cf8da9081e063a0cfc0510346106420885131b4501b6036811d06fd00b602881a30cf2194c327867b050600b41a18251122a090c58b83ff02d500b6141802d0166067c588826d177601440d18bcf04f7104c137c513178d09b60cf8b1103ed08e620c8c6883ef01440d1831d0a26073e6c781b3882e37020d5c03f007a335a0cfc0b300a2068c07dc0fb0f4605ae1c1811d823a18fc5df411d881210445dd40fb980e2fec2088b908167092c12a80b30c9e194c2e480510cf205ac6b340b381f60144453402d805a0a0c08e81ab00a2068c33c86530c9e067c0598d87082e104c5df8da30496143c2e4831909420f1a0d5c11d1b52067e161805111fe1f620c7c5131b81047602881a3023a104420580b31b2d047608e8181979e04c612a8d66823b01440d1840d08120fac04486790ca6193c33d80fb01662eec66b8d8f0496143c27e856b0b9233dc616819b195a16ac0c0890081670b0c028878504f500b60448051034619e4329864f0d1a04741ef8193005a02cc2088131049617240b5c3190ece0bb431e883c82632eac1448ba2823b022402881a30d1a04c408e8193005a1024059411d80a2033633c84448167339c1448d26805b33641448d1a8033014433c867b0056021400c802d01020f940668233023a02cc0988bf68167014433c868d01661112098ccd70512345a08ec0cd00a219e401081a31026205c3b1880c819b033402886790d1a02cc05f81f680a3047402880211acd047602880850d1a195c5638021049e349c154811c81ef36e41c340d9835603da028c4050cf603640b58249049e0954028813102660b7460c8c1d182a2e5401e80e5029201bc1368c350d72458c8a28c29057a0d6c20f8c2e826305ac12a818f0262325c5cc413182d609540c780d9032a04c45cc418f81b2063c0cf81311891067e0ca8c971891063e06c8143031e065464b8c0e831f03640b5814901ca0954028824f080a19ec507813118de3134288898d0ab2) (q (ReplayFast.packedGroup 6 0x14403c8679010e2f0c1d8846108b600dc54180df01bb1ffc37c819a80f3194c32782d30b8601e2043c0dd005600645d780c900d2106c043802101c603c463087a3096a036c0bc82830ab2165c5cf856d0e2206f45db40e3805a2e8c00c8baf0d1a0aac5c8828b0d6d037e5d18019175e2e44145868d055619e4134867b10e61d9c0e68b9481bb032420d8bbf075201a4043802d174600645d78051080a00ac22784651722010c363916d19322c2c5e985a305a6189a068c413082e2f1a064c02b0cf20c64016801904b208f412f81a300d219ec3df80c9095e0f7c0b3847d096603743b382dd02660342064c02d003200ac33c82590632097c3df81a300d21a3433d80df090216fc08e8ce908ca0324155831d04060b7451288cf12b5037e01586790632068c034802d0032194c327868d0b861d9c62080df0a060aac5e387f1039d037e0d18069005600b400c867918822cc42818ce1178e350c14581cf08ca300a06ec0190cf21a34078817704ee00243b38b3080d301a428940c9985e10445ca40a99746162c5dd406980a223dc0344009803200245f68be3050a2fa2042c2d3138501a620f8051005a0064329864f0d1a170c4bc802d0056107c028864f0ca6170c00c86790ece1b2c03440798cf2006434682cb054a1d9c034cde31a9a353c67582851a5501460168068805701e4202802b179e00b421280470032352c3f286b90e8e014404285650a21021620f8da9084a365c1d284050d1a371c23a83f318e606e421b832b010a0b543b38c1708d21442042c1b90b46195c04982d1192e1aac6fe402b80f21954015847b08fe1254297876713d6371a015cdc1179e01e4016802b010a101400c8d4b19ce10ac6d480e7007a01bc35c8747161629d46db408580562f3c03c840500a200b400c841b1a96339c02380e700de1ae435d91452326319468280851a4e09ac45180a91b9a17b46db408585a2339c00c8d4b0d1a080404280f901e232fc1558c07192608ec0be8c94810b021448f8c72815300646a585d1100e113c0218c0680572f3c03c840500a200b400c868d0b4600ac20d8c5d1a96011c073806f0d761b7424182e51b6e007c1d180c9065613541e6844f08a2301c07880a918861fcc2ea82a4819319ec507402b80f200b42d180510856006412c8d1305a200ac0178155093e44540d782a2810f2efc5e3847f09be2f2a03cc02d0a262f3c6738dc100b60322036c5650a1d01465e7806d00a2168c00c86530c9e037406f8405083e10942e48da90f86365c6a582d3074a039c4c686b90d821d1c8a583f3161611d46db8dc7010e163c03c8cbe81bf01b4016801904be2b2c00c803281bb00b467340cb880a006433d806f0292018c6508147004e3082064c1a3003219e43468415081e361c69d83df08ca0aac5fd828b077502ce3e08b4880db2f3c6e0868d00da051c195406d816610e4639405b88fa068c3e9823880a300b400c805b00a22f3c6a58ce71afa371c07382b3007a06a4065849b034601b46e080c9047215446d4406d893615ac2008cbf179e00b4673803d00d9032e0168051179e339c01e8d7d0032352c065856b073e32fc1c580dd00db0aec03640dd818619e42a8841f1b2e068c1e281631519032e02d802d1b8e35f40d48bcf19ce00f400c8d4b0566039c6e080c91b52154411c8623019503262078475016902fe00c80e709be34ea028c05b005a014425787bb080a270c0654051805a00643468051055603c423280bf034612dc23e8382817f016c311802d01b90146227805b005a194434680bf00a2260434e80c901bb1014065c019179e352c6738d7d1b8e3734073803d056606a423c80b48193016c0168019096e03740788bcf1a96339c6be8dc7180e373402f803d056606a41459106818b053402140638032039c06f8bec80a302fc0168051018a12dc2028063059601a600c825880c7188c016806280a3016c31180bf005a006413e806901ba03e40788bcf1a9635f46e68dc7197e237402f82b3035211e402840bf889e016c016801908da11f424781a301f62f3c6a58ce71afa371c01c80e30516017c15981a9089901a6311802d096e1014031c019179e352c6738d7d1a4e045c6e6405b805a006433c86570d1a19ec32a847f00b602fc06480cb0572055c5638553027e1fdc3b3806880b711fc29c802d0032016c0238d97179e352c6738d7d01ce0acc07580f90d9215a425a8405089e01bc35c86bb23221d048c986dd0086301c4628db7074e0f3407784e5083e36a40318dd3034a2a42077c68d0cf6370426a8027065503ae00c8d4b179e00b467380e71afa016c0238cbf00da03ac360914b00f20962075c06f080a213203cc0191a9635f41c582b30cae387c1c081591a4e0a0c60382cb0d8a03c4077836080db068400c8d4b0566039c6d4806d00de02d4360847708de452c6e68db71c3e386c693404783562eec0238ba280b700b400c8bcf1a96339c073803d05761b242c78569080a1eec037844f08ca1aec6039193008501461c5800e805b00b403c82450c9e194c02d80510b921d9c1768623012502ce0a48cbe812720f44554079805a024c03c80fd0412194c32780b3177e09142e480eb174d02ce0598d870412194c32782450b9233dc075c0ff01b316ac17640b3841219e433d87bf016609141fa81c301fe) (ReplayFast.packedGroup 6 0x9e3b38679007e00ec02180271832162c02c402789ca19ec0998027006615b46fb4043800e1a34195804b18e500fe0f980068077001c616804b18c5000600c8c1918420a2c000402d807e1d9c0098007003219ec1298ec7068e2744016824d07a600ea01fc7670026001c00c868d0cf603cc12990a500ea3b1c00e804f055600ec1b58731001100ee3468019055619e41958c19184230b4000858b051626fa019c013000e006404b80328043371c6e084df1b51004e00985111bee357a009c0070ca6193c00984290842359c6af8d5700420cb42e485ab18720bb2010c0070026359c2138d550852357c33c867b048e333c2c584f9002f2d048868a228027001c00981f31aa9004e00986791ace0c6400380f5034600642048d570b7e10ca009c679094e12840d183df1aaa1d9c12d40118032313a003c0110026129c003847f0032195c4c58555016e2afc0dd839f104e317a008c0110076005c00984a100410046008805b002d00ee6fb8010802f004427281a3002e2eec0688bce802f0044009867907be12846fb401184de001c008803b002e21246c7403b8346004c06684a10a1e06ca008c0110043068c33c83df1c46005e03680068023001c008806d1b45004600984a1034610442878dc0800f004c33c8047000e068c00880171c460f7c2508df71b46104470340178022001c0d18047162208e40e740118a26001e0098d41002600e4008800700261274202804700be18bc00c86790cf636fc6a18d771b46039c15981a908ea022c35c842b1b8209a4080806f0172340401d8cb915ea0b5c6074011802612ac00c868d002e19040088c72802f004c25580190d1a00843208441008631ba003c013000e00e463740078026006434686410836129c25580470c5e00440038d471b26371c6bc80e7056628c4360914b05ce1db41c4877b1975004668a8440800f004c31780470956129c00c868d0c82015420d8497000e35bc6998ca91afa039c51881ad212a008436081e703ae452c1c482ad05cd001e009862f008e014425584a700321a343208055080a06a400b803f0022350c07382b313d2001c05a4011802600643468641094e12ac028865700ba004465f405d808e004c00c868d0c82127425384ab080a014432b805d0022328202ec03f035218bc07382b3146202d436086ed063e19e418d8541015e17a200bc41b0cae363c6568011835a00440f3875b002d015620d80550292363a02ac0190292350c6e08021146211043608a351aed01460098039002635046af40478026010c6a08bc68087004c01cc05d1bed00de3b38cbc800b0014152402b8cf20f7c346802a805b19ec099402b8fe2064a011c7671bc5004e00c8679005a00ac03480c90026008c5d78bc70152096401b893d17a618c45248b7a806f00b400c802b0026008c5d780a904b219e43b38b7b0c6202145e9402380d200ac0648013085600b40238019006e350c6658d370b16032c36086ed04b200e400c8ccb0b1611f420286790d1a120c17280231a7e007c24d84a9079e2fb435582a5015500e620285a300a100de016801904b200dc0648405005a004c02380e7005601bc36086ed00d200e42d1893d008618c46758d9b0b16014627c85e48087168c2028296807300dc0648405005a004c023802b0cf219ec0e18b430ece00e431882b516f627a41078042807300ac0168679168619ec0e18037002600e4021ccd709aa088201ec5cf07e100e60158679168619ec0e1803700d20324009842b007200f44518d9a807b135468c4039805a03242028013008e039c03786b9233607bc35580851a5500de0648405005a004c02380e7005601bc36086ed229601a42158ce11b1e162c0288037007218c44518dc280730b043558d20806f10142d1893d0bc618c46e1401380d2004c53a8db1019210140348013178e00646a1802d19c200f43f286b90e8e106c6d1805100560ea46da82130b4602146e14013805a00ac064841b00a201e40108019010e00dc02181550072004c0728ca10b1e02fc6a3403980321a3401680390f460a9401580c9083603c433c804304d200dc043805100f20084329864f00c600f402a8c67029232c40ae8011092a170c1474063883619ec66c805500762bd460c40398086055401b8087005a00ac064841b00c6004c0628cd917c600e402a40c58d1a0064155867904d2101433d803d0fca1aec8c9805517f60a2c11d817910e61d9c0e68c2e80ab36d42d184ed1685004e016802b00a201e400c8d3b199600f40098a38808700dc043802d0056032420d805100f2101401080190cf2113c24d848f08ca127c031819d008634ec665803d14722c042e780228087018c0218cd917c611bc01c80b51b6a0ad415985a309be33ac66987d119c5010e01e87e50d76464c0218bfb1b6a168c2d38627181500de04380c9080a00b400c8037089e116c2328cdd1a7e03145ff4037810e00b401580c90836014403c840500d2008400c8679006e03c4630846100aa367c66e8d3f07ce00f43f283a30d721d1c1098dbb090212d42cb8149196900de33c8269010e00b401580c90836014403c84050cf600dc439876714ea1a3400c82ab0cf6337469f8bff18660a2c0e6403780c600640bc803719ba34fc5ff898d23ee08ea01bc679076200dc54180dc810f00b401580c90836)))) (q (q (ReplayFast.packedGroup 6 0x272402d8017041e018408d405b8ece018453c800d145601cc03a81db037e2e0c02d830f02a61c8c3b587db067a299434b83b3046a0bb429c860718e2139488f85c70fae0fac3ec83b909c2004a03ac767001a28ac33b80610226016c87740738ece25c40308a79001a0c545154061801a0182038c04b06f213dc23481a280c31d9c0308971113e28ac038800505e21c9c672811906e60652038c76700c225c4036889f09ad01b63b38587141a005a032c5d3034501866848a2a80a70f7406d40318ece0034181802f05ea014c05980311c1a005a029c7671396182c4e440318ece0c0c05980311a9a15ec0068329005d00c6181800d024a00be11683d0804f1edc00240138a5e0012007c0270d160bd415291fb1412003c12b8685072a2b6a007c0270d160bd4007800d054a1a1c1cf8a190da200bc3b787f2801f009c34582f5054a47ec155809f14120a0c1c4860f02a216bc2f78061056207b40098207073e468c8da800f0ef2056a009c68507120e540c680030a3e488c3de91a9069e004a013c68b004e09440ba825307420e6c6d080b109021d3a013c151004e000c17a86850f121a1434380a51b9220a46538064804f1a14343828307120e5408a8393048a04ac1038099014a0a6430780bd236646d48d1828d0d4a009c317878900a611c432c4027817a0e2459b801388da003a005c22703b60bd442d800d0016009c00983df068e029c30b80470062042c04c84b303b6144c596402783b6003425382f500e213bc018885b0216026401381bd1a5a01b42a5806f964e036a036c1db001a129c17a807109de00c442d810b0132009c696806d092a1b9a036c1bd15d2155a013c1db001a129c17a807109de00c4005885b025634b46388a5309ca12a424a8b370dce0fec12c808905a211a48e887f3018e046400280270ece005c0c28b6700e60f2c0368f810a3a01ba039ca591a32282a013c2f510b6129c24a8b370712294c03881db0256009a038c071085231c2038c835049a129c0ed82f510b604ac0058b4f037a07cc0068d2d08d210840468071141e1dbc77689b3000a1d9c00b82ed1a9a2d7c7b5803d163a10d45c140718ece005c6a68f6b007a0fd40358eac80df04a426e406d9e9618c47a6406989d2068a031c1c5023e0c1200bc00d002d017e5688db880bb17f4027405b86ee29e202cd00d201214747c2403180622bfa02ac20f044901468f18173041201fa000c0010419013e00090be809700043414047800238c2021c001116500fe0009068807700044db403980023a82019c001116900c600086fe805b0004347402b800236b2013cdf11ed23d9c7a480311e5100868f5828520ad004e6b281a2801700040ed86030022024483480a510f2214c8818e970501001e1b78310800b1d9c0028b59001600840028b59000e2c3400983cb165d00862c5800d142a0fb45974013800a004c5ac400b801a1fd450a4009841e01c2002c227000a003450a89b50016298c0048b6503322d8a005c00916ca002c5b18c750fba1c94006886d1429002e010831300162852010c00506d2266c00a889f17be216c535801d0002001442d80070d0e1a3c14f819b06c2059409a4009800217e4750802c800f00140038b650042298c0048b5903c60c845b189b5165e0bb41318615025900260108a63000a00ac5528009136a0c24013402b8042298c0038b65000a2d8c01589b515d61cb43a5849d03462bf450a820f12562cba015c2fd05262332004c0210012298a003c8bf000a001c5ac81e30bfe028401583d7005a1acc49d83b4805b2d8c4da8a63165e19d40068a15061e3692015cb630c1600140038b590142078c4da802b0ade19a42be857f076a2cbc531867515d900ae00389bd16b1001e01680070f2e18bc45f800506922d8c43b85730c162ef44da85f104c2029430181cb062e10b415380e1007a177429482430346106c2e34007800e17740d187db005600b60108a6280572a0424d8b52800f001400381cb16c5009e0068a1480430004002833b141a2d6200cc3c90345004e4d38b62802300046ba4009801a37a450a4007801a285409189b4800b001433b800705e62532003d10d000b003448886af140100060048007000210843e180190d1a190400281f512be024c1268d6b1a5e18c46b340098002001c33c80110012004c02787a10f8609343b3809305d9004e0088001000e19e4329864f0042004c18c40218022001c0d180050002194c3278d97080e36a42008013849a1712008c1a3000a00446ab840d1acd00460d18005005635542098d66800b000400c868d0c82001400080070cf2194c3278011002637040258d5f186a09342e283f4802710a400340118a26000400386790ca6193c6e083190b8a09346af400980020042002c00718de10a42894001800e004c129802d000e10a40168007084200040138009005a1d9c00380190cf21a3433d89d11bee05142768a0b168201cc6738021197e083c0e9800506d5009e6e080098ece004c00380090066093401340338012004c00386530c9e2a8c000867900720fd2004c02d0842001a000c02d0ece004c0038001049a002421080279a023704329864f1b46172406c4009800e10a40164001800e0064346867b004e0aac000813303f637dc35b81d30e3a0022000c68d0032009c15580010d6d) (q (ReplayFast.packedGroup 6 0x34001851318e200f2009c30300260bbc12483931a16012406b8629002609241cc83931a16012406b8255049e00cc18082f50606003400185c700aa06ec0db80a10aca2c444f6843b106e005c2c5811e80ab15b488f84b280930bbc389843c808b006400b40338066004c01681d501ae0c0417a830306f60e7408682490b8e336c051849b07c21f62016c2f50606000c016403d8266144c18e8ede805b0034016403385ea00cc01e806d020500f60198393072e0bbc00680450053020c04080df005205fa019c2ef001a008c022402d99ca02bc03c4023800603846ae8d19010d004e00980230606188c072802c802700341a982f506060b64001805b01ca15d40098033015e08c4044807d011500ce0548079043a0232009c353001a008c4f1803d002602dc02d85750169004e1a9805b0aea0c0c07285ff001a278c00187ef061a1c6c38a864d0e06418425d85f1085a00cc00984bf0de20342019c68b0a7200ca01ec00d0606000c67283d0805b00b43308dd51ad900ce1a9805b0aea0c0c0728677000610fc07987ef061a1c6c38a864d0e0617c4378842d020a040407880830879008e17a830305b2003400b8353000601240198023038600f402a849b00d500ce43580651a1e00ca032c017024202a420186111af618d2024c353002e01940248019016e04840544049802e421c3c387a70066164c2648402806713241e840038006006e00682dc8007046425881db032a006c89591650005006e08c84b103b600cc005802d08ce2fe40248195192e006c0da8ae3006331c469683930a262c9c234401b8232002c258804903b6065464b803318e22f7c1cf82490a26076c019849518e2107c177801b0c52447c1a9810f028600c478240338232076c0ca81b7006611fc08840338232076c0ca9165192e002c2588369006601242b2821680df01243d591d101560b44433825880670464006800b01f2006c0ed8195029e10fc0368017015e083c09290a70111006e08c81db032a002c25889dd0de6006c03780332262000a037c1db023212c400584a100922fe424c84ad032a34b442d81b500dd04ae30580c68253182c02d4123829e294208fc0170ce6023c67280791cb201d2032c35300ca005a08ec6af016d046e027811b00f6388407a411b89421f24830802f0d29045e60881c500e904562ee81a2822714642ab410b8a32488a002c531000904262998004820f14d400241058a960012080c54d000903b60b4800481d3132c00240e7899a001206dc685000902fe0e881608143002c084404f81420f4401d80a107a202e42fe80bf009e001205fc0a107a2003c113886b12ba02f2050c62f005e089c00b805b042210b42b9886b0d4e1c0c86987db017e32241d985390172238405040d38d5e01d205fc05b044e21ac86987db05c6001205ac4bd21a6315483b87db0e0602c618580a0815f00bc02d822f017102865de8c8f18e9027606381fd00b5025617886e100c5024e00680ca811f032c10780cc80bb4354064400f8bfa003c0058d9d05fa233425089f9093212b416780db03aa0274074400f8bfa003c02e8afd1bee145c2fe82dd026630dc016405d80b61274466805d05fa17f424b89db121e003c30980ec801f003c016405d844e005c2b98d9d05fa129c466849d0956125c303862101b6023c02e843106d200145f380e70a4203140698d8c811f17f425588cd0c42367424b80db0c0e0bf424e84a7044e005c2b989f901d20984373809d0be616240e0858f126a1e741ab808f0e4e1cd4335853717ce001404984f30ac1024e5f280c480cf14fc3c1405f8c0200e202dc0b10cea016c05f86890e3e040202dc0b10cea0254050805b00be024a02dc095002a016c05a8371012a019c162405f80b602d43e4872906de420c006805f1455025602d8095000a00345158685016a011c02080ae80cf016c05a80b10cea028486a8cb3038202bc0df8017041e36e40338093040a139443d4095816212fc33a805b016a0dc40068a2b088e0254636830d21f216b4484410193de0b12059c7670165005e3b3801681771d9c05d40ff8ece062a03dc76700f503f63b3818481f71d9c48140258ece009207cc76706d503d63b3835081e71d9c13c40f18ece088a077c767038d03ae3b3889c80d71d9c03540e78ece26ba072c7671a99038e3b3894681c31d9c42240df8ece201206ec767147d03663b38abc81a31d9c58340cd8ece2682065c76713fd03263b38a8e818f1d9c59140c58ece2c4a060c76712e502fe3b38970817b1d9c4f240b98ece274a05bc767141502d63b38aba81631d9c5a440af8ece2e0a054c7671359029e3b389b8814b1d9c4c740a18ece272204bc76716e1024e3b38a7881231d9c527408d8ece261a045c76714f502263b38a58810f1d9c43140858ece24e203fc767125901e63b3897c80eb1d9c48e40738ece2562030c7671695016e3b38061000a016c039800b16de1fe41a540738ece00340398a2a80c30b143b3806100e734244b840678ece2d24887897080c31d9c030805b00162dbc0338957145627dc5a440678ece018402d88ed00ce030432382750f89019e3b3805b00c205a41a2805d00ce123429c883f170601cc00b88ed090a1e3c1ab887917de12e40f282ec80e7122402d40618ece2d2453c821d0589016e3b3800d1456) (ReplayFast.packedGroup 6 0x12c02481bf01ed012600b804901ed012e4fb83c30412069c00b83cb041e033425080a6805700ac025804f078600344f1804d13ee045a027c04b037e005c1e580190056003416e804f037e005c11084a1011d013e24e80ca809b00341d68975014e27ec88780170412069a025c02b001a278c0548073016e1a243718062805700344f18039009e00ac044817b00e500ae01c800d13c6013c02587cf21a201340158c7c809b0034003804e809700e4006804f0bfa07ac1c381bf002e01262538018808f1a1c41d8014807f443419c814b00e500f644986330c6e09942c5878b1b9d00ee030891b046d00e601d8029801a013c00086770f9e0c1c3e486f721a61f6c01e805b005200e4428403d8182010404240398c9202c200fc261003d00d66f48016803f007c1a9402981b21c640604005809e01e43e48729037e00d400b811b000a02e402d80e3133a1bd41aa842d005100d60df8035004602f201ac11706de001405c403393c61f24830870100b500ae03f81270111007e02d80e503b900560008005002900761d68191089500160138001005603b401c8605003a19ac1898005020e131c00f8a0f20e10076076836106ca25fc166801d1886065c0e98522805700ac0498013114a005a016c00d017900ae02d8435002e15cc339823f14aa0c2c3bb87030fce098453f40138002003403c86770026016c262802b002e161c2bb80cc8057004c000805b001a01e433b8011037e2ca42014013800203b400680790cee016c00983530c2a07744bb90f88027016c0008039004e00ac00980170c0a012c03480a88027000401c8013001a01e405285f907b2100a015c001004e03b40068079005615ec114907101520464194402b8072009c00880011669009e000806c8027004c008c015000300441b48001024603b2008c00101da1314015800b000203b40a78687008e017c00b802d06be0c2c008805b0ce615cc3ac87750fba419c013402d800203b40a78687008e017c00b826100b615cc00880350f3a1c0c39387df20ce0b8c0634027825638cc06440018d0e011c02f80170ce60004013836306c20984185805b0ae600fc01a83910f31009e015800b004e06f4000888b0225009e343803f06d200ac005805f002e19cc01981c1004e00b486a80c2805b00ac02f800b002e19cc1e5805c804f00ac005803303b200b41b480010c361a1c023805f002e1644445838500ae0c2c32f86690e9e0b4402d810b00b21ffc1f383af098a17341ea83f5004d00d62f987e7025500ce0ca811906d2009a016c3690056074c3f9811910f2009e00084c500be005c339805b0ae6009c18583130c9a013c38a8324804f017c00b805b0d0e011c1b28261001a013c01387fb03fe02ca013c9a300d500063438011004e00b4002865d0cd60002013c02b0016186c0138197006a0764019403586c60d84139866b0b2e041400240278056002c30d809f0132009c08280350202014a01ac02b0016186c04f8027013200ca013c027000a03a401a40338056002c008810504e200ca015c02b0076017c00b805b0ae60124076867300aa0da401e802d020e14e410c84bb0cd603a40738291006a0854186804e807b01541b4804901da01341a2805b085a2fbc64185b306a600f432e86670b850156026805b009203b41b0866b020e001401e842d0a7225541a9404d809203b401c804d06c60d8414d866b032e041c0b68004809b0124076803305360d64105819680670da402d80ed06ca19ac32f8669020e00142168bef00661ed42d982d10b9a0d4a024c03b00b600ac02a8049012e031c21a805f002e15cc339804d0c960c2c6e583610e4e0da43f082fa80ab00ac024805f002e016c3058055067e031202ac05b00be005c2b98673176218bc262809d0fb61e5c3d98453177901260a7803b0092025c01580c500b61514292404d818e10d411f404980be005c5598049143e016a024c53d0076053c015809d10ae437a01ec345020e00145f78c83090a07942aa40338f260d8a018c8ad002e17cc2ba83530bea10b42b780ed0062041c33580e901ce2b1c0198601006a086c3ff859e806703b4335836506c20b34563865d002a1d9402686cb020a165c31483c1077900c606a802d81da0422014c14f0211008e0098033001a00a408e40138026216c1b4802303b6016c01e80fd005a128c24d81df09de10fc00b8115160900b6011801310b631c4696802d017e0de42348512805b00f40118c71002645fc42d81db005a00343d58ae9014212cc0da8429006201bc57f403d8026216c69681db005a003425084a7095a12640ef80a10dce4744168825917f22bfa019c00d005201d2016c00d0059008e0068023005b00a4027402380063394011800d00b601e407081bf002e004c016885b037a0bfc03880b8805b003429c80751aa602da011c00d13c6003429c8029005e2cca009c00d00060b6417a830105de00cc0098023005201e401680ad00ea01ec5f888390d1209843718189030e07040a7803d19fa0d8c1a680b8807b038415b402d801a038418080a117be053c0db8369087a2944082402980063392011c013004600a4016839d06f60bbc234803c805300346968028807b004c01e402380262934177800d03aa0e5c01180491e56130c2b5831d13a901260ea800d072e008c1778468807b))) (q (ReplayFast.packedGroup 5 0x41fc191877f0011004e00780010022022400282f5027a2822008c00f0cee1f2434487290e3e014400783e90e0600440bc805b002e000c3178cf50f4e19dc0028389043a36e4059803d01a10046002800301fe016a007c005004619dc007805b0022369c0544011843a003e33b80110dae1cd4044838709ce002607d855a80070014001800f000e00240088015002602a40448db90412083c4cc8016802700540928012802b001c0048011001a02e405b80050006003c03c8dab00b5004e00689e30006001c67286d70e1a0eb405b81911ae2137406d883b008600dc00b4009801a04cc00682dd0012000c00385111bee30dc0214009800e002400d85111bee3b4448980ee80130014001800f19820704006800713c6007400680050006003c00382dd01ea37dc5eb8024800f008c00240038006001c01380c10d5e0182003c0610116003410e83d0800700340308003002e01ac1f683d08007016c0308675000a00340018b570c86007a001c3d100c219d436b870d0d121ccc38f87cf000a100c0048353000e0824575830d064e00ec0458003002100262ba81e0800f018400289ed078612f483a84db00062c02002c00500120fe40098007000a00240758d190052022a009c005000e002406083f90806025406c4009802a0024009801580b6001400c8029002a02a200cc089001a030c003807313c605ec05b401380b6182c33a86448013001c3578084800f0014003867700120d0406c40098012016c0098007002a016c00986770c16006416d807c8033016c30580270192315450990f90e0603b44bb8030802b1c1c0614009904e001400386770012036409490f88013209c004812f000d002600380050116010406e4007805a0014006803307a1001600689e3006a001400383ad21a61f6c004804719f602e2004c3ad13c601d40e4801c800f00d400680050012001c00c89e30f921ca467a8739061e36e400a8021015100566dc89e30dae1c343e4872919ea1ce4187907500422322004c0190012011c1f680888013001401a801900121bbc0678eea80130ce403b8072800f00641f68039000e00d2002c035001a001405b8009015200e4003c00701110026002800d016e06fc00b80190011001601a800d13c600ac00a80b906de001425080ca800b273c0024015837e00540694035801a02f4061802b87da0066006801903d202f200cc3c3001a00ac0238019011202dc00380a9011200d42fc80bb0b41006601580450032003402380b913c6019c25383ac8033006404d8016808b00ac02380490bfa011402583cb044e005a022c1e3093a0112025c1eb0121012601589f7008e) (q (ReplayFast.packedGroup 1 0x14fc3ed802f0d250006003803f00060014007800b000200441c380890012190c22183528013005c007800100220224009809107960014005838709fe) (ReplayFast.packedGroup 0 0xa00340118001000618bc4f183ad21a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35974 : (runProg 6 (evenMask 217) (s35974,get4 s35974 0) p35974).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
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
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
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
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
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
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h27 h28 h30 h43 h46 h54 h61 h63 h64 h76 h84 h91 h94 h104 h106 h107 h110 h116 h117 h124 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u43 (R u27 (R u12 Z503 12) 27) 43)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s35974 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4114 u124 124),(R Z7734 u28 28),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R Z5374 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1816 u107 107),Z6080,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u126 Z2816 126),(R Z6808 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4514 u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1075 u117 117),Z5591,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6252,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R (R (R Z3093 u28 28) u59 59) u64 64),Z6973,(R (R (R Z3093 u28 28) u59 59) u64 64),(R (R (R Z3093 u28 28) u59 59) u64 64)⟩⟩,⟨⟨(R u1 Z404 1),Z4932,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u84 Z1225 84),(R Z5712 u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2256,Z6434,Z2256,Z2256⟩,⟨Z3522,(R Z7198 u11 11),Z3522,Z3522⟩⟩,⟨⟨Z663,Z5223,Z663,Z663⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5866 u124 124),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u121 Z2547 121),Z6597,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3762,Z7345,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4266,(R Z7785 u116 116),(R u65 Z24 65)⟩,⟨(R u84 Z902 84),Z5405,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u104 Z1851 104),Z6126,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2858,Z6859,Z2858,Z2858⟩⟩,⟨⟨Z291,(R (R Z4574 u106 106) u117 117),Z291,Z291⟩,⟨Z1121,(R Z5628 u117 117),Z1121,Z1121⟩,⟨(R u104 Z2070 104),Z6306,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3320,(R Z7037 u11 11),Z3320,Z3320⟩⟩,⟨⟨(R u12 Z453 12),Z4967,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1296,(R (R Z5748 u117 117) u124 124),Z1296,Z1296⟩,⟨(R (R Z2316 u46 46) u61 61),Z6478,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3572,(R Z7235 u11 11),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z713 7),(R Z5266 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5972,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R Z2612 u116 116),Z6632,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3823,(R Z7502 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4306 u124 124),(R Z7828 u116 116),(R u1 Z40 1)⟩,⟨(R Z969 u91 91),(R Z5522 u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1897,Z6166,Z1897,Z1897⟩,⟨(R (R Z2926 u116 116) u128 128),Z6888,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4658 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),Z5656,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2091 57),(R Z6344 u116 116),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3357,Z7061,Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z4998 u117 117),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),(R (R Z5777 u106 106) u124 124),(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59)⟩,⟨(R u63 Z2409 63),Z6512,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3620,(R (R Z7263 u11 11) u116 116),Z3620,Z3620⟩⟩,⟨⟨Z758,(R Z5303 u117 117),Z758,Z758⟩,⟨Z1706,Z6004,Z1706,Z1706⟩,⟨Z2659,(R Z6694 u116 116),Z2659,Z2659⟩,⟨Z3863,Z7553,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4415 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,Z5563,Z1023,Z1023⟩,⟨Z1957,(R Z6200 u11 11),Z1957,Z1957⟩,⟨(R u121 Z2958 121),(R Z6913 u11 11),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4702 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1203 u20 20),Z5687,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R u43 Z2210 43) u59 59),Z6386,(R (R u43 Z2210 43) u59 59),(R (R u43 Z2210 43) u59 59)⟩,⟨Z3456,(R (R Z7135 u28 28) u116 116),Z3456,Z3456⟩⟩,⟨⟨Z628,(R Z5038 u117 117),Z628,Z628⟩,⟨(R Z1496 u94 94),(R Z5832 u117 117),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z6556 u28 28),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3710,(R Z7287 u11 11),Z3710,Z3710⟩⟩,⟨⟨(R Z806 u76 76),(R Z5348 u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1760 u106 106),Z6044,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2683,(R Z6751 u11 11),Z2683,Z2683⟩,⟨Z3885,Z7656,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4197,(R Z7742 u28 28),(R u1 Z10 1)⟩,⟨Z864,(R Z5379 u106 106),Z864,Z864⟩,⟨Z1821,(R Z6096 u116 116),Z1821,Z1821⟩,⟨Z2826,(R Z6816 u116 116),Z2826,Z2826⟩⟩,⟨⟨Z247,Z4543,Z247,Z247⟩,⟨Z1082,(R Z5596 u124 124),Z1082,Z1082⟩,⟨(R u71 Z2021 71),Z6264,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z6983,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4938,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1232,(R Z5728 u117 117),Z1232,Z1232⟩,⟨(R u12 Z2260 12),Z6446,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3534,(R Z7208 u11 11),Z3534,Z3534⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5237 u106 106),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1606,Z5918,Z1606,Z1606⟩,⟨Z2564,Z6604,Z2564,Z2564⟩,⟨Z3778,(R Z7359 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4276 u106 106),Z7799,(R u65 Z28 65)⟩,⟨(R u84 Z906 84),(R Z5412 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u104 Z1862 104),Z6134,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6865,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z295,(R (R Z4583 u106 106) u124 124),Z295,Z295⟩,⟨(R Z1127 u94 94),(R Z5634 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u104 Z2074 104),Z6314,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3324,(R (R Z7043 u11 11) u28 28),Z3324,Z3324⟩⟩,⟨⟨Z460,(R Z4975 u117 117),Z460,Z460⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5763 u106 106),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2334,(R Z6488 u116 116),Z2334,Z2334⟩,⟨Z3589,(R Z7245 u11 11),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z725 7),(R Z5272 u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),Z5980,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2620,(R Z6646 u116 116),Z2620,Z2620⟩,⟨Z3828,(R Z7512 u28 28),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4371,Z7837,(R u65 Z62 65)⟩,⟨(R u84 Z1001 84),(R Z5530 u124 124),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1920 u117 117),(R Z6174 u11 11),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2946 57),Z6892,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4668 u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1165 71),(R Z5661 u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2102 57),Z6356,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3378,(R Z7072 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u12 Z564 12),(R Z5008 u117 117),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1447,(R (R (R Z5784 u106 106) u117 117) u124 124),Z1447,Z1447⟩,⟨(R u63 (R u43 Z2418 43) 63),Z6524,(R u63 (R u43 Z2418 43) 63),(R u63 (R u43 Z2418 43) 63)⟩,⟨Z3644,(R Z7269 u11 11),Z3644,Z3644⟩⟩,⟨⟨Z774,(R (R Z5308 u117 117) u124 124),Z774,Z774⟩,⟨Z1726,Z6016,Z1726,Z1726⟩,⟨(R Z2663 u116 116),(R Z6704 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3873,Z7601,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4450,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,(R Z5570 u124 124),Z1044,Z1044⟩,⟨Z1969,(R Z6208 u11 11),Z1969,Z1969⟩,⟨(R u121 Z2962 121),Z6923,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4714 u117 117) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1208 u20 20),(R Z5691 u124 124),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u43 Z2244 43),(R Z6396 u116 116),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3472,Z7154,Z3472,Z3472⟩⟩,⟨⟨Z635,Z5044,Z635,Z635⟩,⟨Z1553,Z5840,Z1553,Z1553⟩,⟨(R u104 Z2489 104),(R (R Z6564 u28 28) u116 116),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3716,(R Z7291 u11 11),Z3716,Z3716⟩⟩,⟨⟨(R Z810 u76 76),(R Z5353 u106 106),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1764 u106 106),Z6054,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2692 u20 20),(R Z6756 u11 11),(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨(R Z3967 u124 124),Z7669,(R Z3967 u124 124),(R Z3967 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4224,(R Z7753 u28 28),(R u1 Z16 1)⟩,⟨(R Z885 u20 20),(R Z5393 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1828,(R Z6104 u11 11),Z1828,Z1828⟩,⟨(R u63 Z2830 63),Z6832,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z267,(R Z4548 u124 124),Z267,Z267⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5609 u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u104 Z2058 104),Z6280,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u63 Z3231 63),(R Z6994 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u65 Z428 65),Z4944,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5734 u117 117),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R (R (R (R Z2291 u76 76) u106 106) u107 107) u124 124),(R Z6454 u28 28),(R (R (R (R Z2291 u76 76) u106 106) u107 107) u124 124),(R (R (R (R Z2291 u76 76) u106 106) u107 107) u124 124)⟩,⟨Z3548,(R Z7218 u11 11),Z3548,Z3548⟩⟩,⟨⟨Z689,(R Z5248 u106 106),Z689,Z689⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5954,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2585 u54 54),Z6616,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3799,(R Z7444 u28 28),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4291,(R Z7813 u116 116),(R u65 Z32 65)⟩,⟨Z910,Z5510,Z910,Z910⟩,⟨Z1874,Z6144,Z1874,Z1874⟩,⟨Z2885,Z6878,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z303 7),Z4630,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1135 7),(R Z5641 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z2078 104),Z6322,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3335,(R Z7049 u11 11),Z3335,Z3335⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4981 u106 106),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1328,(R Z5768 u106 106),Z1328,Z1328⟩,⟨(R Z2344 u110 110),(R Z6496 u28 28),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3595,(R (R Z7251 u11 11) u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u71 Z740 71),Z5287,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1692 65),Z5988,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2632,Z6658,Z2632,Z2632⟩,⟨Z3833,(R Z7524 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4396,(R Z7851 u116 116),(R u65 Z66 65)⟩,⟨(R u84 Z1008 84),(R Z5543 u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1931,(R Z6182 u11 11),Z1931,Z1931⟩,⟨(R u121 Z2950 121),Z6897,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4683,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),(R (R Z5668 u106 106) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2140,(R Z6364 u28 28),Z2140,Z2140⟩,⟨Z3388,Z7078,Z3388,Z3388⟩⟩,⟨⟨Z606,(R Z5015 u106 106),Z606,Z606⟩,⟨(R (R Z1469 u30 30) u61 61),Z5820,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6532,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3661,(R Z7274 u11 11),Z3661,Z3661⟩⟩,⟨⟨Z787,(R Z5336 u117 117),Z787,Z787⟩,⟨Z1736,(R Z6024 u116 116),Z1736,Z1736⟩,⟨Z2668,Z6713,Z2668,Z2668⟩,⟨Z3877,Z7634,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4463 u124 124),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1050,(R Z5577 u117 117),Z1050,Z1050⟩,⟨(R u7 Z1992 7),(R Z6224 u11 11),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6936 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4723 u124 124),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u84 Z1215 84),(R Z5696 u124 124),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u43 Z2248 43),Z6406,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3498,Z7167,Z3498,Z3498⟩⟩,⟨⟨Z647,(R (R Z5052 u117 117) u124 124),Z647,Z647⟩,⟨(R u63 (R u27 Z1560 27) 63),(R Z5850 u124 124),(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨(R u57 Z2509 57),Z6572,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3733,Z7296,Z3733,Z3733⟩⟩,⟨⟨(R u1 Z823 1),Z5360,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u43 Z1782 43),(R Z6061 u28 28),(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6761 u11 11),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z4068,(R Z7688 u28 28),Z4068,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4246 u124 124),(R Z7765 u28 28),(R u65 Z20 65)⟩,⟨(R u84 Z894 84),(R Z5399 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1838,Z6114,Z1838,Z1838⟩,⟨(R u63 Z2839 63),(R Z6844 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z287,(R Z4562 u106 106),Z287,Z287⟩,⟨Z1108,(R Z5614 u106 106),Z1108,Z1108⟩,⟨(R u104 Z2064 104),Z6292,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7018,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z440,(R Z4948 u117 117),Z440,Z440⟩,⟨(R u121 Z1279 121),Z5740,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2295,Z6464,Z2295,Z2295⟩,⟨Z3566,(R Z7229 u11 11),Z3566,Z3566⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5258 u106 106),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1649,(R Z5962 u11 11),Z1649,Z1649⟩,⟨(R Z2607 u116 116),(R Z6624 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3805,Z7473,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4299 u117 117),Z7820,(R u1 Z36 1)⟩,⟨(R u27 Z935 27),Z5516,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1888,Z6158,Z1888,Z1888⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),(R Z6884 u11 11),(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4641 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),(R Z5647 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 Z2082 104),Z6334,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z3351,Z7056,Z3351,Z3351⟩⟩,⟨⟨(R (R Z492 u76 76) u106 106),(R Z4989 u124 124),(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨(R Z1340 u94 94),(R (R Z5772 u106 106) u124 124),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2401,Z6504,Z2401,Z2401⟩,⟨Z3615,(R (R Z7256 u11 11) u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z748 71),(R Z5296 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1700 65),Z5996,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2655,(R Z6668 u116 116),Z2655,Z2655⟩,⟨Z3858,(R Z7537 u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4406 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5549 u106 106) u124 124),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z6192 u11 11),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2954 121),(R Z6901 u11 11),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4688 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1182,Z5682,Z1182,Z1182⟩,⟨(R Z2159 u46 46),Z6374,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3443,Z7114,Z3443,Z3443⟩⟩,⟨⟨Z621,(R (R Z5019 u106 106) u124 124),Z621,Z621⟩,⟨Z1484,(R Z5826 u124 124),Z1484,Z1484⟩,⟨Z2454,(R Z6544 u28 28),Z2454,Z2454⟩,⟨Z3675,(R Z7279 u11 11),Z3675,Z3675⟩⟩,⟨⟨Z799,(R Z5342 u106 106),Z799,Z799⟩,⟨Z1750,(R Z6034 u11 11),Z1750,Z1750⟩,⟨Z2674,Z6741,Z2674,Z2674⟩,⟨Z3881,(R Z7645 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4490,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1070,(R (R Z5582 u117 117) u124 124),Z1070,Z1070⟩,⟨(R u7 Z1997 7),Z6236,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6950,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4926,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u84 Z1221 84),(R (R Z5703 u117 117) u124 124),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u43 (R u12 Z2252 12) 43),Z6420,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z3506,(R Z7189 u11 11),Z3506,Z3506⟩⟩,⟨⟨Z652,Z5202,Z652,Z652⟩,⟨Z1581,(R (R Z5858 u117 117) u124 124),Z1581,Z1581⟩,⟨(R u57 Z2525 57),Z6590,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3739,Z7308,Z3739,Z3739⟩⟩,⟨⟨(R u65 Z840 65),Z5368,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1803,Z6072,Z1803,Z1803⟩,⟨(R u126 Z2809 126),Z6789,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z4094,Z7714,Z4094,Z4094⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4115 u124 124),(R Z7737 u28 28),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),(R Z5375 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1817 u107 107),Z6086,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 Z2818 126),Z6810,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4526,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,Z5592,Z1076,Z1076⟩,⟨(R u71 Z2016 71),(R Z6256 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3094 u28 28) u59 59) u64 64),Z6976,(R (R (R Z3094 u28 28) u59 59) u64 64),(R (R (R Z3094 u28 28) u59 59) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4933 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u84 Z1226 84),(R (R Z5713 u106 106) u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u12 Z2257 12),Z6440,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3524,(R (R Z7200 u11 11) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5227,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1603 u127 127),(R (R Z5869 u117 117) u124 124),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 Z2548 121),Z6598,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3763,(R Z7353 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4271,(R Z7792 u116 116),(R u65 Z25 65)⟩,⟨(R u84 Z903 84),(R Z5406 u124 124),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1853,Z6128,Z1853,Z1853⟩,⟨(R (R Z2872 u117 117) u127 127),Z6860,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z292,(R (R Z4576 u106 106) u117 117),Z292,Z292⟩,⟨(R Z1123 u94 94),Z5629,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u104 Z2071 104),Z6308,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3321,(R Z7038 u11 11),Z3321,Z3321⟩⟩,⟨⟨(R u12 Z455 12),Z4968,(R u12 Z455 12),(R u12 Z455 12)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5750 u124 124),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6480,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3574,(R Z7241 u11 11),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z714 7),(R Z5269 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,Z5974,Z1659,Z1659⟩,⟨Z2613,Z6638,Z2613,Z2613⟩,⟨Z3825,Z7503,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4307 u124 124),(R Z7830 u116 116),(R u1 Z41 1)⟩,⟨(R u84 Z997 84),Z5524,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1899,Z6168,Z1899,Z1899⟩,⟨(R u57 Z2935 57),Z6889,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4665 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),Z5657,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2093 57),Z6348,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3372,Z7062,Z3372,Z3372⟩⟩,⟨⟨(R u12 Z557 12),Z4999,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),(R Z5780 u106 106),(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59)⟩,⟨(R u63 Z2411 63),Z6518,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3632,(R Z7265 u11 11),Z3632,Z3632⟩⟩,⟨⟨(R u12 Z764 12),Z5304,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1712,Z6006,Z1712,Z1712⟩,⟨(R Z2660 u116 116),Z6698,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3864,Z7563,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4416 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,(R Z5564 u124 124),Z1032,Z1032⟩,⟨(R u104 Z1962 104),(R Z6202 u11 11),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z2959 121),Z6918,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4704 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1205 u20 20),Z5688,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R u43 (R Z2212 u11 11) 43) u59 59),Z6390,(R (R u43 (R Z2212 u11 11) 43) u59 59),(R (R u43 (R Z2212 u11 11) 43) u59 59)⟩,⟨Z3458,Z7141,Z3458,Z3458⟩⟩,⟨⟨Z629,(R Z5040 u124 124),Z629,Z629⟩,⟨(R Z1497 u94 94),(R (R Z5833 u117 117) u124 124),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z6558 u28 28),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3712,(R (R Z7288 u11 11) u116 116),Z3712,Z3712⟩⟩,⟨⟨(R Z807 u76 76),Z5349,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1761,Z6046,Z1761,Z1761⟩,⟨(R Z2689 u20 20),(R Z6753 u11 11),(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3886,(R Z7658 u116 116),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4200,(R Z7744 u28 28),(R u1 Z13 1)⟩,⟨Z869,(R (R Z5380 u106 106) u124 124),Z869,Z869⟩,⟨Z1822,Z6098,Z1822,Z1822⟩,⟨(R u63 Z2827 63),Z6817,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z262,Z4544,Z262,Z262⟩,⟨Z1088,(R Z5598 u106 106),Z1088,Z1088⟩,⟨(R u71 Z2022 71),Z6268,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3197 126),Z6988,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4940,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,Z5729,Z1235,Z1235⟩,⟨(R u12 Z2261 12),Z6448,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3545,(R Z7209 u11 11),Z3545,Z3545⟩⟩,⟨⟨Z679,Z5241,Z679,Z679⟩,⟨Z1614,Z5930,Z1614,Z1614⟩,⟨Z2576,Z6606,Z2576,Z2576⟩,⟨Z3780,Z7382,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4283,(R Z7801 u116 116),(R u65 Z29 65)⟩,⟨Z907,(R (R Z5413 u117 117) u124 124),Z907,Z907⟩,⟨(R Z1868 u116 116),Z6136,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R Z2876 u127 127),Z6866,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z296,(R (R Z4584 u106 106) u124 124),Z296,Z296⟩,⟨(R Z1128 u94 94),(R Z5636 u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u104 Z2075 104),Z6316,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3326,(R Z7044 u11 11),Z3326,Z3326⟩⟩,⟨⟨Z472,Z4976,Z472,Z472⟩,⟨Z1316,(R (R Z5764 u106 106) u117 117),Z1316,Z1316⟩,⟨Z2336,Z6490,Z2336,Z2336⟩,⟨Z3591,(R (R Z7248 u11 11) u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5273 u106 106) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1677 1),Z5982,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2623,(R Z6648 u116 116),Z2623,Z2623⟩,⟨Z3829,Z7513,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4384 u106 106),Z7839,(R u65 Z63 65)⟩,⟨(R u84 Z1002 84),Z5534,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1921 u117 117),(R Z6176 u11 11),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2947 57),Z6893,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4674,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),(R Z5664 u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),Z6358,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3382,Z7073,Z3382,Z3382⟩⟩,⟨⟨(R (R u12 (R Z569 u11 11) 12) u28 28),(R Z5010 u124 124),(R (R u12 (R Z569 u11 11) 12) u28 28),(R (R u12 (R Z569 u11 11) 12) u28 28)⟩,⟨Z1459,(R (R Z5786 u106 106) u124 124),Z1459,Z1459⟩,⟨Z2429,(R Z6526 u116 116),Z2429,Z2429⟩,⟨Z3645,(R (R Z7270 u11 11) u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u12 Z775 12),(R Z5310 u124 124),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1729,Z6018,Z1729,Z1729⟩,⟨(R Z2664 u116 116),Z6708,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3874,Z7612,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4457,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1046,(R Z5573 u117 117),Z1046,Z1046⟩,⟨(R Z1975 u110 110),(R Z6210 u11 11),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2963 121),Z6926,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4715 u117 117) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1209 84),Z5693,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u43 Z2245 43),Z6398,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3488,Z7155,Z3488,Z3488⟩⟩,⟨⟨Z641,(R Z5045 u124 124),Z641,Z641⟩,⟨(R u27 Z1554 27),(R Z5841 u124 124),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u104 Z2498 104),(R Z6566 u28 28),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3718,(R (R Z7292 u11 11) u116 116),Z3718,Z3718⟩⟩,⟨⟨Z811,Z5356,Z811,Z811⟩,⟨Z1765,Z6056,Z1765,Z1765⟩,⟨Z2731,(R Z6757 u11 11),Z2731,Z2731⟩,⟨Z4056,Z7672,Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4232,(R Z7755 u28 28),(R u1 Z17 1)⟩,⟨(R Z887 u20 20),Z5394,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1832,Z6108,Z1832,Z1832⟩,⟨(R u63 Z2833 63),(R Z6839 u28 28),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z268,(R Z4558 u106 106),Z268,Z268⟩,⟨Z1103,(R Z5610 u106 106),Z1103,Z1103⟩,⟨(R u104 Z2059 104),Z6284,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R Z6997 u28 28),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4945,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1268 121),(R Z5736 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R (R Z2292 u76 76) u106 106) u107 107) u124 124),(R Z6456 u28 28),(R (R (R (R Z2292 u76 76) u106 106) u107 107) u124 124),(R (R (R (R Z2292 u76 76) u106 106) u107 107) u124 124)⟩,⟨Z3550,(R Z7221 u11 11),Z3550,Z3550⟩⟩,⟨⟨(R Z700 u110 110),Z5250,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1637,Z5956,Z1637,Z1637⟩,⟨(R Z2586 u54 54),Z6618,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3800,Z7457,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4292,Z7814,(R u65 Z33 65)⟩,⟨Z915,(R Z5511 u106 106),Z915,Z915⟩,⟨Z1876,Z6146,Z1876,Z1876⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),(R Z6879 u116 116),(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z4632,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1137 7),(R Z5643 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z2079 104),Z6324,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z3337,(R (R Z7051 u11 11) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R (R Z489 u76 76) u106 106),Z4983,(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨(R Z1336 u94 94),(R Z5769 u106 106),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2345 u110 110),Z6498,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3596,(R (R Z7253 u11 11) u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z742 71),(R Z5288 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1694 65),(R Z5990 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2634 u59 59),Z6660,(R Z2634 u59 59),(R Z2634 u59 59)⟩,⟨Z3835,Z7532,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4400,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1010 84),(R Z5544 u106 106),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z6184 u11 11),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2951 121),Z6898,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4684,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),(R Z5669 u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2145,Z6366,Z2145,Z2145⟩,⟨Z3433,Z7079,Z3433,Z3433⟩⟩,⟨⟨Z609,(R Z5016 u106 106),Z609,Z609⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5821 u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2451 u127 127),(R Z6536 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3663,(R Z7275 u11 11),Z3663,Z3663⟩⟩,⟨⟨Z788,(R Z5338 u124 124),Z788,Z788⟩,⟨Z1739,Z6026,Z1739,Z1739⟩,⟨Z2669,(R Z6714 u11 11),Z2669,Z2669⟩,⟨Z3878,Z7639,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4464 u124 124),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1051,Z5578,Z1051,Z1051⟩,⟨(R u7 Z1993 7),(R (R Z6226 u11 11) u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6937,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4724 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1217,Z5699,Z1217,Z1217⟩,⟨(R u43 (R u12 Z2249 12) 43),Z6408,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z3500,(R Z7168 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z649,(R Z5054 u124 124),Z649,Z649⟩,⟨(R u27 Z1564 27),Z5854,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u57 Z2512 57),Z6576,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3735,(R Z7297 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u1 Z825 1),(R Z5361 u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1788,(R Z6062 u28 28),Z1788,Z1788⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6762 u11 11) u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z4082 u106 106),(R Z7690 u28 28),(R Z4082 u106 106),(R Z4082 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4247 u124 124),(R (R Z7768 u28 28) u116 116),(R u65 Z21 65)⟩,⟨Z897,(R Z5401 u124 124),Z897,Z897⟩,⟨(R u104 Z1845 104),Z6116,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u63 Z2840 63),(R (R Z6846 u28 28) u116 116),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z288,(R Z4563 u106 106),Z288,Z288⟩,⟨Z1112,(R (R Z5615 u106 106) u124 124),Z1112,Z1112⟩,⟨(R u104 Z2067 104),Z6296,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z3317,Z7021,Z3317,Z3317⟩⟩,⟨⟨(R u12 Z444 12),Z4949,(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R u121 Z1280 121),(R Z5741 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2308,Z6466,Z2308,Z2308⟩,⟨Z3568,(R Z7231 u11 11),Z3568,Z3568⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5261,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5964 u11 11),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2608 u116 116),Z6626,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3806,Z7475,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4300 u117 117),(R Z7821 u116 116),(R u1 Z37 1)⟩,⟨(R Z940 u20 20),(R Z5517 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1893,Z6160,Z1893,Z1893⟩,⟨(R u104 Z2907 104),Z6885,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4642 u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),(R (R Z5648 u117 117) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,Z6338,Z2083,Z2083⟩,⟨Z3352,Z7057,Z3352,Z3352⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4992 u106 106),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u27 Z1352 27),(R Z5774 u106 106),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R u43 Z2402 43),Z6506,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3616,(R Z7258 u11 11),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z749 71),Z5298,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1701 65),Z5998,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2656,Z6670,Z2656,Z2656⟩,⟨Z3859,Z7538,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4407 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5560,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u104 Z1951 104),(R (R Z6194 u11 11) u28 28),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2955 121),(R (R Z6907 u11 11) u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4694 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1197,(R Z5683 u117 117),Z1197,Z1197⟩,⟨(R Z2161 u46 46),Z6376,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3445,Z7119,Z3445,Z3445⟩⟩,⟨⟨Z623,Z5030,Z623,Z623⟩,⟨Z1485,(R Z5828 u117 117),Z1485,Z1485⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z6546 u28 28),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3677,(R Z7280 u11 11),Z3677,Z3677⟩⟩,⟨⟨Z800,Z5344,Z800,Z800⟩,⟨Z1754,(R Z6036 u11 11),Z1754,Z1754⟩,⟨Z2677,(R Z6748 u11 11),Z2677,Z2677⟩,⟨Z3882,(R Z7648 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4494,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1072 u117 117),(R Z5584 u124 124),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6240,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6955,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4927 u106 106),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1222,(R Z5705 u124 124),Z1222,Z1222⟩,⟨Z2253,Z6422,Z2253,Z2253⟩,⟨Z3517,(R (R Z7192 u11 11) u28 28),Z3517,Z3517⟩⟩,⟨⟨Z653,(R Z5204 u117 117),Z653,Z653⟩,⟨Z1582,(R Z5860 u124 124),Z1582,Z1582⟩,⟨(R u121 Z2535 121),Z6592,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3756,Z7309,Z3756,Z3756⟩⟩,⟨⟨(R u65 Z843 65),(R Z5369 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1813 u107 107),Z6074,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u126 Z2812 126),(R Z6791 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z4098,Z7717,Z4098,Z4098⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4116 u124 124),(R Z7738 u28 28),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),(R Z5376 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1818,Z6092,Z1818,Z1818⟩,⟨(R Z2821 u117 117),Z6811,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4531,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,(R Z5594 u117 117),Z1077,Z1077⟩,⟨(R u71 Z2018 71),Z6260,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6978,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4934,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1227 84),(R Z5714 u106 106),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u12 Z2258 12),(R Z6442 u116 116),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3527,(R Z7201 u11 11),Z3527,Z3527⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5231 u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5886 u11 11),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R Z2556 u117 117),Z6600,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3775,(R Z7354 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4274 u106 106),Z7793,(R u65 Z26 65)⟩,⟨(R u84 Z904 84),Z5409,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u104 Z1855 104),(R Z6130 u28 28),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6861 u116 116),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z293,(R Z4580 u106 106),Z293,Z293⟩,⟨(R Z1124 u94 94),(R Z5630 u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u104 Z2072 104),(R Z6310 u28 28),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3322,(R Z7039 u11 11),Z3322,Z3322⟩⟩,⟨⟨(R u12 Z456 12),Z4971,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5761 u106 106),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6484,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3575,(R Z7242 u11 11),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z719 7),(R Z5270 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1663 1),Z5976,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2617,Z6640,Z2617,Z2617⟩,⟨Z3826,Z7508,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4308 u124 124),Z7831,(R u1 Z42 1)⟩,⟨(R u84 Z998 84),Z5525,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1902,(R Z6170 u11 11),Z1902,Z1902⟩,⟨(R u57 Z2936 57),Z6890,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4666 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),Z5658,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6352,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3373,Z7069,Z3373,Z3373⟩⟩,⟨⟨(R u12 Z559 12),(R Z5000 u124 124),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u84 Z1431 84),(R (R Z5781 u106 106) u124 124),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u63 (R u43 Z2413 43) 63),Z6520,(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,⟨Z3633,(R Z7266 u11 11),Z3633,Z3633⟩⟩,⟨⟨(R u12 Z770 12),(R Z5305 u124 124),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1723,Z6008,Z1723,Z1723⟩,⟨(R Z2661 u116 116),Z6700,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3866,(R Z7588 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4422,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1038,Z5566,Z1038,Z1038⟩,⟨(R u104 Z1963 104),(R Z6204 u11 11),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2960 121),Z6920,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4710 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1206,(R Z5689 u117 117),Z1206,Z1206⟩,⟨Z2242,Z6392,Z2242,Z2242⟩,⟨Z3469,Z7149,Z3469,Z3469⟩⟩,⟨⟨Z631,Z5042,Z631,Z631⟩,⟨(R Z1498 u94 94),(R Z5835 u124 124),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u104 Z2485 104),(R Z6560 u28 28),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3713,(R Z7289 u11 11),Z3713,Z3713⟩⟩,⟨⟨Z808,(R Z5350 u124 124),Z808,Z808⟩,⟨(R Z1762 u106 106),Z6048,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2690 u20 20),(R (R Z6754 u11 11) u28 28),(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3947,Z7659,Z3947,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4216 u106 106),(R Z7745 u28 28),(R u1 Z14 1)⟩,⟨Z881,Z5390,Z881,Z881⟩,⟨Z1826,Z6100,Z1826,Z1826⟩,⟨Z2828,Z6822,Z2828,Z2828⟩⟩,⟨⟨Z263,(R Z4546 u124 124),Z263,Z263⟩,⟨(R (R Z1098 u30 30) u54 54),Z5602,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2023 71),Z6270,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3204 126),(R Z6990 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4941,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5730 u124 124),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u12 Z2262 12),Z6450,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3546,(R Z7211 u11 11),Z3546,Z3546⟩⟩,⟨⟨Z680,(R Z5243 u117 117),Z680,Z680⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5942,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2581 u54 54),Z6608,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3782,(R Z7413 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4286,Z7802,(R u65 Z30 65)⟩,⟨Z908,(R Z5415 u124 124),Z908,Z908⟩,⟨Z1871,Z6138,Z1871,Z1871⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6867 u116 116),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z297,Z4622,Z297,Z297⟩,⟨Z1129,(R Z5639 u117 117),Z1129,Z1129⟩,⟨(R u104 Z2076 104),Z6318,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3331,(R Z7045 u11 11),Z3331,Z3331⟩⟩,⟨⟨Z483,(R Z4977 u124 124),Z483,Z483⟩,⟨Z1317,(R Z5765 u106 106),Z1317,Z1317⟩,⟨Z2339,Z6492,Z2339,Z2339⟩,⟨Z3593,(R (R Z7249 u11 11) u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5275 u106 106) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1678 1),Z5984,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2626,Z6650,Z2626,Z2626⟩,⟨Z3830,Z7518,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4390,(R Z7842 u116 116),(R u65 Z64 65)⟩,⟨(R u84 Z1004 84),(R Z5538 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1923 u117 117),(R Z6178 u11 11),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),Z6894,(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4679 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),(R Z5665 u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2128 121),Z6360,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3384,Z7074,Z3384,Z3384⟩⟩,⟨⟨(R (R u12 (R Z570 u11 11) 12) u28 28),(R Z5013 u106 106),(R (R u12 (R Z570 u11 11) 12) u28 28),(R (R u12 (R Z570 u11 11) 12) u28 28)⟩,⟨Z1461,Z5817,Z1461,Z1461⟩,⟨Z2431,(R Z6528 u116 116),Z2431,Z2431⟩,⟨Z3649,(R Z7271 u11 11),Z3649,Z3649⟩⟩,⟨⟨(R u12 Z777 12),Z5333,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1734,Z6020,Z1734,Z1734⟩,⟨Z2665,(R Z6710 u116 116),Z2665,Z2665⟩,⟨Z3875,(R Z7621 u116 116),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z141,Z4458,Z141,Z141⟩,⟨Z1047,Z5574,Z1047,Z1047⟩,⟨Z1977,(R Z6212 u11 11),Z1977,Z1977⟩,⟨(R u121 Z2964 121),Z6931,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4716 u117 117) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1212,(R Z5694 u117 117),Z1212,Z1212⟩,⟨(R u43 (R u12 Z2246 12) 43),Z6400,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z3489,(R Z7156 u116 116),Z3489,Z3489⟩⟩,⟨⟨Z644,(R Z5049 u124 124),Z644,Z644⟩,⟨Z1556,(R Z5845 u124 124),Z1556,Z1556⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z6568 u28 28),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3719,Z7293,Z3719,Z3719⟩⟩,⟨⟨(R u1 Z814 1),Z5357,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u43 Z1773 43),Z6058,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2735,(R Z6758 u11 11),Z2735,Z2735⟩,⟨Z4058,Z7674,Z4058,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4239 u117 117),(R Z7763 u28 28),(R u1 Z18 1)⟩,⟨(R u84 Z891 84),(R Z5395 u124 124),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1833,Z6110,Z1833,Z1833⟩,⟨(R u63 Z2836 63),(R Z6840 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z269,(R Z4559 u106 106),Z269,Z269⟩,⟨Z1105,(R Z5611 u106 106),Z1105,Z1105⟩,⟨(R u104 Z2061 104),(R Z6286 u116 116),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z7001,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4946,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),Z5738,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u124 124),Z6460,(R (R (R Z2293 u76 76) u107 107) u124 124),(R (R (R Z2293 u76 76) u107 107) u124 124)⟩,⟨Z3563,(R Z7223 u11 11),Z3563,Z3563⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5252,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1638,Z5958,Z1638,Z1638⟩,⟨Z2596,Z6620,Z2596,Z2596⟩,⟨Z3801,Z7468,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4294,(R Z7815 u116 116),(R u65 Z34 65)⟩,⟨Z917,Z5513,Z917,Z917⟩,⟨Z1879,Z6154,Z1879,Z1879⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6881 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4634 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),Z5644,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z2080 104),Z6326,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z3339,Z7054,Z3339,Z3339⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),Z4985,(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨(R Z1337 u94 94),(R (R Z5770 u106 106) u117 117),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2346 u110 110),Z6500,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3613,(R (R Z7254 u11 11) u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z745 71),(R Z5290 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1695 65),(R Z5992 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2651,Z6664,Z2651,Z2651⟩,⟨Z3837,Z7533,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4402,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1013 84),(R (R Z5547 u106 106) u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z6188 u11 11),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2952 121),(R Z6899 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4686 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),(R (R Z5670 u106 106) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2151,Z6368,Z2151,Z2151⟩,⟨Z3434,(R Z7080 u116 116),Z3434,Z3434⟩⟩,⟨⟨Z615,(R (R Z5017 u106 106) u117 117),Z615,Z615⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5824 u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6538 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3665,(R (R Z7276 u11 11) u116 116),Z3665,Z3665⟩⟩,⟨⟨Z794,Z5340,Z794,Z794⟩,⟨Z1741,Z6028,Z1741,Z1741⟩,⟨Z2671,Z6724,Z2671,Z2671⟩,⟨Z3879,(R Z7641 u116 116),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4474 u106 106),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1054,(R Z5579 u124 124),Z1054,Z1054⟩,⟨(R u7 Z1995 7),(R (R Z6228 u11 11) u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6943,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4921,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u84 Z1219 84),(R Z5700 u124 124),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u43 Z2250 43),Z6416,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3501,(R Z7170 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z650,Z5197,Z650,Z650⟩,⟨(R u27 Z1565 27),(R Z5855 u124 124),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u57 Z2518 57),Z6580,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3737,Z7298,Z3737,Z3737⟩⟩,⟨⟨(R u1 Z828 1),(R Z5363 u106 106),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1794,Z6068,Z1794,Z1794⟩,⟨(R (R Z2743 u54 54) u61 61),Z6785,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R Z4084 u106 106),(R Z7693 u28 28),(R Z4084 u106 106),(R Z4084 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4248 u124 124),Z7772,(R u65 Z22 65)⟩,⟨Z899,Z5403,Z899,Z899⟩,⟨Z1846,Z6118,Z1846,Z1846⟩,⟨Z2848,Z6852,Z2848,Z2848⟩⟩,⟨⟨Z289,(R Z4566 u106 106),Z289,Z289⟩,⟨Z1114,Z5625,Z1114,Z1114⟩,⟨(R u104 Z2068 104),Z6300,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z3318,Z7023,Z3318,Z3318⟩⟩,⟨⟨Z450,(R Z4950 u124 124),Z450,Z450⟩,⟨(R Z1282 u91 91),Z5744,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2310,Z6468,Z2310,Z2310⟩,⟨Z3569,(R Z7232 u11 11),Z3569,Z3569⟩⟩,⟨⟨Z705,Z5262,Z705,Z705⟩,⟨(R (R Z1655 u94 94) u128 128),Z5968,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2610 u116 116),Z6628,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3808,Z7487,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4303,Z7822,(R u1 Z38 1)⟩,⟨(R u84 Z947 84),Z5518,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1894,(R Z6162 u116 116),Z1894,Z1894⟩,⟨(R u104 Z2914 104),Z6886,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4643 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),(R Z5650 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6340,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3353,(R Z7058 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4994,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R Z5775 u106 106) u117 117),(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,⟨(R u63 Z2404 63),Z6508,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3617,(R Z7259 u11 11),Z3617,Z3617⟩⟩,⟨⟨(R u71 Z751 71),(R Z5299 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1703 65),Z6000,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2657,Z6672,Z2657,Z2657⟩,⟨Z3860,Z7548,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z88,(R Z4408 u117 117),Z88,Z88⟩,⟨(R (R u84 Z1021 84) u116 116),Z5561,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u104 Z1953 104),(R (R Z6196 u11 11) u28 28),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u121 Z2956 121),(R Z6910 u11 11),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z334,(R Z4696 u117 117),Z334,Z334⟩,⟨Z1198,Z5684,Z1198,Z1198⟩,⟨(R Z2162 u46 46),Z6378,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3446,Z7124,Z3446,Z3446⟩⟩,⟨⟨Z625,(R Z5032 u117 117),Z625,Z625⟩,⟨Z1487,Z5829,Z1487,Z1487⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6548 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3707,(R (R Z7281 u11 11) u116 116),Z3707,Z3707⟩⟩,⟨⟨Z804,Z5345,Z804,Z804⟩,⟨Z1757,Z6038,Z1757,Z1757⟩,⟨Z2678,(R Z6749 u11 11),Z2678,Z2678⟩,⟨Z3883,Z7653,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4498 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1073 u117 117),(R Z5588 u106 106),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6244,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R (R (R (R Z3069 u91 91) u107 107) u124 124) u127 127),(R Z6957 u116 116),(R (R (R (R Z3069 u91 91) u107 107) u124 124) u127 127),(R (R (R (R Z3069 u91 91) u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z387,Z4930,Z387,Z387⟩,⟨Z1223,(R Z5710 u106 106),Z1223,Z1223⟩,⟨Z2254,Z6424,Z2254,Z2254⟩,⟨Z3519,(R Z7194 u11 11),Z3519,Z3519⟩⟩,⟨⟨Z654,(R Z5206 u124 124),Z654,Z654⟩,⟨(R Z1600 u91 91),(R Z5863 u117 117),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u121 Z2541 121),(R Z6594 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3758,Z7332,Z3758,Z3758⟩⟩,⟨⟨(R u65 Z845 65),Z5370,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1814,Z6076,Z1814,Z1814⟩,⟨(R u126 Z2813 126),Z6799,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4106 u117 117),Z7719,(R Z4106 u117 117),(R Z4106 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4192,(R Z7740 u28 28),(R u1 Z7 1)⟩,⟨Z859,(R (R Z5378 u106 106) u117 117),Z859,Z859⟩,⟨Z1820,(R Z6094 u116 116),Z1820,Z1820⟩,⟨Z2825,Z6812,Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4539 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,Z5595,Z1079,Z1079⟩,⟨(R u71 Z2019 71),Z6262,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6980 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4935 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1228,(R (R Z5715 u106 106) u124 124),Z1228,Z1228⟩,⟨Z2259,(R Z6444 u116 116),Z2259,Z2259⟩,⟨Z3531,(R (R Z7205 u11 11) u28 28),Z3531,Z3531⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5233 u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1605 u91 91) u127 127),Z5910,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2560,Z6602,Z2560,Z2560⟩,⟨Z3776,(R Z7358 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4275 u106 106),(R Z7796 u116 116),(R u65 Z27 65)⟩,⟨(R u84 Z905 84),(R Z5410 u124 124),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u104 Z1857 104),(R Z6132 u28 28),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2874 u117 117),Z6863,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z294,(R (R Z4582 u106 106) u124 124),Z294,Z294⟩,⟨(R Z1126 u94 94),Z5632,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u104 Z2073 104),(R Z6312 u28 28),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z3323,(R Z7041 u11 11),Z3323,Z3323⟩⟩,⟨⟨Z459,Z4973,Z459,Z459⟩,⟨(R Z1312 u28 28),(R Z5762 u106 106),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6486 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3579,(R Z7244 u11 11),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z720 7),(R Z5271 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1666 1),Z5978,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2619,Z6644,Z2619,Z2619⟩,⟨Z3827,(R Z7510 u116 116),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4369,(R Z7832 u116 116),(R u1 Z45 1)⟩,⟨(R u84 Z999 84),Z5529,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1919,(R Z6172 u11 11),Z1919,Z1919⟩,⟨(R u57 Z2945 57),(R Z6891 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4667 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),(R Z5659 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2100 57),Z6354,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3375,Z7070,Z3375,Z3375⟩⟩,⟨⟨(R u12 Z561 12),Z5006,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R (R Z1443 u76 76) u91 91) u124 124),(R (R Z5783 u106 106) u117 117),(R (R (R Z1443 u76 76) u91 91) u124 124),(R (R (R Z1443 u76 76) u91 91) u124 124)⟩,⟨(R u63 Z2415 63),Z6522,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3642,(R Z7268 u11 11),Z3642,Z3642⟩⟩,⟨⟨(R u12 Z771 12),(R Z5307 u117 117),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1724,Z6014,Z1724,Z1724⟩,⟨(R Z2662 u116 116),(R Z6702 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3868,(R Z7593 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4442,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1041,(R Z5568 u117 117),Z1041,Z1041⟩,⟨(R u104 Z1966 104),(R Z6206 u11 11),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2961 121),(R Z6922 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4712 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1207 u20 20),Z5690,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u43 Z2243 43),(R Z6394 u116 116),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3471,Z7152,Z3471,Z3471⟩⟩,⟨⟨Z632,(R Z5043 u117 117),Z632,Z632⟩,⟨Z1499,(R Z5839 u117 117),Z1499,Z1499⟩,⟨Z2487,(R (R Z6562 u28 28) u116 116),Z2487,Z2487⟩,⟨Z3715,(R (R Z7290 u11 11) u116 116),Z3715,Z3715⟩⟩,⟨⟨(R Z809 u76 76),Z5352,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1763 u106 106),Z6052,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2691 u20 20),(R Z6755 u11 11),(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨(R Z3966 u124 124),Z7663,(R Z3966 u124 124),(R Z3966 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4221,(R Z7750 u28 28),(R u1 Z15 1)⟩,⟨Z882,Z5391,Z882,Z882⟩,⟨Z1827,(R Z6102 u11 11),Z1827,Z1827⟩,⟨Z2829,Z6830,Z2829,Z2829⟩⟩,⟨⟨Z265,(R Z4547 u124 124),Z265,Z265⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5606 u124 124),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u104 Z2057 104),Z6272,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R Z6992 u28 28),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4942 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),Z5732,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2289 u106 106) u107 107) u124 124),Z6452,(R (R (R Z2289 u106 106) u107 107) u124 124),(R (R (R Z2289 u106 106) u107 107) u124 124)⟩,⟨Z3547,(R (R Z7217 u11 11) u28 28),Z3547,Z3547⟩⟩,⟨⟨Z683,(R Z5245 u124 124),Z683,Z683⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5950,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2582 u54 54),Z6614,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3787,Z7440,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4290,Z7812,(R u65 Z31 65)⟩,⟨Z909,Z5509,Z909,Z909⟩,⟨Z1873,Z6142,Z1873,Z1873⟩,⟨Z2878,Z6868,Z2878,Z2878⟩⟩,⟨⟨Z298,Z4624,Z298,Z298⟩,⟨(R u7 Z1132 7),Z5640,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z2077 104),Z6320,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z3333,(R Z7047 u11 11),Z3333,Z3333⟩⟩,⟨⟨(R Z487 u76 76),Z4979,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1322,(R (R Z5766 u106 106) u124 124),Z1322,Z1322⟩,⟨(R Z2342 u110 110),(R Z6494 u28 28),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3594,(R (R Z7250 u11 11) u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u71 Z739 71),Z5286,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1689 65),Z5986,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2629,Z6652,Z2629,Z2629⟩,⟨Z3832,(R Z7520 u116 116),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4392,(R Z7849 u116 116),(R u65 Z65 65)⟩,⟨(R u84 Z1007 84),(R Z5540 u124 124),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1924,(R Z6180 u11 11),Z1924,Z1924⟩,⟨(R u121 Z2949 121),Z6895,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4682,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),(R Z5666 u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6362 u28 28),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3385,Z7075,Z3385,Z3385⟩⟩,⟨⟨Z599,(R Z5014 u106 106),Z599,Z599⟩,⟨Z1464,(R Z5819 u117 117),Z1464,Z1464⟩,⟨(R (R Z2448 u107 107) u127 127),Z6530,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3651,(R Z7272 u11 11),Z3651,Z3651⟩⟩,⟨⟨Z782,Z5334,Z782,Z782⟩,⟨Z1735,(R Z6022 u116 116),Z1735,Z1735⟩,⟨Z2667,(R Z6712 u116 116),Z2667,Z2667⟩,⟨Z3876,Z7622,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4462 u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1049,(R Z5575 u124 124),Z1049,Z1049⟩,⟨(R u7 Z1990 7),(R Z6218 u11 11),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2965,Z6934,Z2965,Z2965⟩⟩,⟨⟨(R u71 Z363 71),(R Z4722 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1213 84),Z5695,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u43 Z2247 43),Z6404,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3491,Z7159,Z3491,Z3491⟩⟩,⟨⟨Z646,(R Z5051 u117 117),Z646,Z646⟩,⟨(R u63 Z1557 63),(R (R Z5848 u117 117) u124 124),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2507,Z6570,Z2507,Z2507⟩,⟨Z3722,Z7295,Z3722,Z3722⟩⟩,⟨⟨(R u1 Z817 1),(R Z5359 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u43 Z1779 43),Z6060,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨Z2738,(R Z6760 u11 11),Z2738,Z2738⟩,⟨Z4060,Z7684,Z4060,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4240 u117 117),(R (R Z7764 u28 28) u116 116),(R u65 Z19 65)⟩,⟨(R u84 Z892 84),Z5397,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1834,Z6112,Z1834,Z1834⟩,⟨Z2837,(R Z6841 u28 28),Z2837,Z2837⟩⟩,⟨⟨Z270,(R Z4561 u106 106),Z270,Z270⟩,⟨Z1106,(R (R Z5613 u106 106) u117 117),Z1106,Z1106⟩,⟨(R u104 Z2062 104),(R Z6288 u116 116),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R Z7007 u116 116),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z436,Z4947,Z436,Z436⟩,⟨(R u121 Z1271 121),(R Z5739 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z6462,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨Z3564,(R (R Z7228 u11 11) u28 28),Z3564,Z3564⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5256 u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1640,Z5960,Z1640,Z1640⟩,⟨Z2605,(R Z6622 u116 116),Z2605,Z2605⟩,⟨Z3803,Z7470,Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z35,(R Z4298 u117 117),Z7819,Z35⟩,⟨(R u27 Z932 27),Z5515,(R u27 Z932 27),(R u27 Z932 27)⟩,⟨Z1885,Z6156,Z1885,Z1885⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),(R Z6883 u116 116),(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z313 7),(R Z4636 u117 117),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u7 Z1141 7),(R Z5645 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z2081 104),Z6328,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z3341,Z7055,Z3341,Z3341⟩⟩,⟨⟨(R Z491 u106 106),(R Z4987 u117 117),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R Z1339 u94 94),(R Z5771 u106 106),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2347,Z6502,Z2347,Z2347⟩,⟨Z3614,(R (R (R Z7255 u11 11) u28 28) u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z746 71),Z5292,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1698 65),Z5994,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2652,(R Z6666 u116 116),Z2652,Z2652⟩,⟨Z3854,Z7535,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4405 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5548 u106 106),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6190 u11 11),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2953 121),Z6900,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4687 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1177,Z5680,Z1177,Z1177⟩,⟨(R Z2157 u46 46),Z6370,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3441,(R Z7097 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z620,(R Z5018 u106 106),Z620,Z620⟩,⟨(R (R Z1472 u30 30) u61 61),Z5825,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6542 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3671,(R Z7277 u11 11),Z3671,Z3671⟩⟩,⟨⟨Z798,Z5341,Z798,Z798⟩,⟨Z1744,Z6032,Z1744,Z1744⟩,⟨Z2672,(R Z6731 u11 11),Z2672,Z2672⟩,⟨Z3880,(R Z7643 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z194,Z4486,Z194,Z194⟩,⟨Z1060,(R Z5581 u117 117),Z1060,Z1060⟩,⟨(R u7 Z1996 7),(R Z6232 u11 11),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6949 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z368 71),Z4925,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1220 84),(R Z5702 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6418,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z3505,(R Z7188 u11 11),Z3505,Z3505⟩⟩,⟨⟨Z651,(R Z5198 u106 106),Z651,Z651⟩,⟨(R u63 (R u27 Z1566 27) 63),(R Z5857 u117 117),(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨(R u57 Z2524 57),Z6586,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3738,Z7304,Z3738,Z3738⟩⟩,⟨⟨(R u1 Z830 1),Z5367,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1797,Z6070,Z1797,Z1797⟩,⟨(R (R Z2744 u54 54) u61 61),Z6786,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z4092,Z7701,Z4092,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4260,Z7775,(R u65 Z23 65)⟩,⟨(R u84 Z901 84),(R Z5404 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u104 Z1849 104),Z6120,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2857,Z6856,Z2857,Z2857⟩⟩,⟨⟨Z290,(R Z4570 u106 106),Z290,Z290⟩,⟨Z1118,Z5626,Z1118,Z1118⟩,⟨(R u104 Z2069 104),Z6304,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z3319,Z7033,Z3319,Z3319⟩⟩,⟨⟨(R u12 Z452 12),Z4966,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1288,(R Z5745 u124 124),Z1288,Z1288⟩,⟨Z2313,Z6472,Z2313,Z2313⟩,⟨Z3570,(R Z7234 u11 11),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z707 7),(R Z5264 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5970,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2611,Z6630,Z2611,Z2611⟩,⟨Z3809,(R Z7491 u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4304,Z7827,(R u1 Z39 1)⟩,⟨(R u84 Z950 84),(R Z5519 u124 124),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1895,(R Z6164 u116 116),Z1895,Z1895⟩,⟨(R u104 Z2920 104),Z6887,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4644 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),(R Z5653 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),(R Z6342 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3355,Z7059,Z3355,Z3355⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4996,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),(R Z5776 u106 106),(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59)⟩,⟨(R u63 (R u43 Z2407 43) 63),Z6510,(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,⟨Z3619,(R Z7261 u11 11),Z3619,Z3619⟩⟩,⟨⟨Z754,(R Z5301 u124 124),Z754,Z754⟩,⟨(R u65 Z1704 65),Z6002,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2658,Z6690,Z2658,Z2658⟩,⟨Z3861,Z7551,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4412,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5562 u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u104 Z1954 104),(R Z6198 u11 11),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2957 121),(R Z6911 u11 11),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4698,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1202,(R Z5685 u124 124),Z1202,Z1202⟩,⟨(R u43 Z2194 43),Z6380,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3452,(R Z7133 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z626,Z5036,Z626,Z626⟩,⟨(R Z1495 u94 94),(R Z5830 u124 124),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z6554 u28 28),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3708,(R Z7282 u11 11),Z3708,Z3708⟩⟩,⟨⟨(R Z805 u76 76),Z5346,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1759 u106 106),Z6040,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2680,(R Z6750 u11 11),Z2680,Z2680⟩,⟨Z3884,Z7654,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4506 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1074 u117 117),Z5590,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6248,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R Z3092 u59 59) u64 64),Z6958,(R (R Z3092 u59 59) u64 64),(R (R Z3092 u59 59) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4931,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1224,(R Z5711 u106 106),Z1224,Z1224⟩,⟨(R u12 Z2255 12),Z6428,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3521,(R Z7195 u11 11),Z3521,Z3521⟩⟩,⟨⟨Z657,Z5222,Z657,Z657⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R Z5864 u117 117) u124 124),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u121 Z2542 121),(R Z6596 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3759,Z7339,Z3759,Z3759⟩⟩,⟨⟨(R u65 Z847 65),(R Z5371 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1815 u107 107),Z6078,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u126 Z2815 126),Z6806,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4108 u117 117),Z7729,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35974 ok35974)
