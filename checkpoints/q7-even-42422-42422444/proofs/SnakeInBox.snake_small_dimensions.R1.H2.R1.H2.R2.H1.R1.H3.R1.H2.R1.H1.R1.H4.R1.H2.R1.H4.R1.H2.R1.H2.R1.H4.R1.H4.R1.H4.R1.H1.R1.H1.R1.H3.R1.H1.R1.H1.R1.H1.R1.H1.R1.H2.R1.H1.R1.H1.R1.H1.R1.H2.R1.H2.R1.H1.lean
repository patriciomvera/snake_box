import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s36637 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900822189384204346) (lf 999910180299456586) (lf 57349)) (node (lf 125906229502117) (lf 8486529189186280128556) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745161) (lf 1080990361923174502) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040902830) (lf 891789696731136012) (lf 16040902830) (lf 16040902830))) (node (node (lf 1188989884648439812) (lf 131950724382826) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 7449468967) (lf 102261695397942) (lf 7449468967) (lf 7449468967)) (node (lf 696403) (lf 137999715434522) (lf 696403) (lf 696403)) (node (lf 3260675) (lf 720657311219318804) (lf 3260675) (lf 3260675))) (node (node (lf 792721505079361672) (lf 131953878499386) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 16711622837) (lf 8412634134196832010298) (lf 16711622837) (lf 16711622837)) (node (lf 51683154083866) (lf 138003206307928) (lf 51683154083866) (lf 51683154083866)) (node (lf 3350935) (lf 891795196571336726) (lf 3350935) (lf 3350935))) (node (node (lf 2214846487) (lf 837755296490635292) (lf 2214846487) (lf 2214846487)) (node (lf 14161633475) (lf 1035937872572366920) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 7305658325498614562824) (lf 1892455) (lf 1892455)) (node (lf 868363) (lf 855785095410728998) (lf 868363) (lf 868363)))) (node (node (node (lf 1204357) (lf 1116998270033264704) (lf 7969903271426765963326) (lf 1204357)) (node (lf 12416589991) (lf 1116991671687888948) (lf 12416589991) (lf 12416589991)) (node (lf 99740291179273090748661770) (lf 1103490769484300296) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 6577340466) (lf 792710503452721164) (lf 6577340466) (lf 6577340466))) (node (node (lf 80999653353768227677749252) (lf 98967589650476) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11216124826914795126800) (lf 109958276907062) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48384216547396) (lf 138001058627616) (lf 48384216547396) (lf 48384216547396)) (node (lf 3326221) (lf 909808493555695636) (lf 3326221) (lf 3326221))) (node (node (lf 10182836931262867980292) (lf 125357748158536) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35738356244527) (lf 9150620990736868098106) (lf 35738356244527) (lf 35738356244527)) (node (lf 778319) (lf 1130525565549002822) (lf 778319) (lf 778319)) (node (lf 3178833) (lf 111055640805402) (lf 3178833) (lf 3178833))) (node (node (lf 1318945) (lf 8486529180390187106332) (lf 1318945) (lf 1318945)) (node (lf 125907571876035) (lf 8855464088253328293964) (lf 125907571876035) (lf 125907571876035)) (node (lf 1071983720075411622) (lf 101164197412872) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 85771235967004) (lf 999890383721447462) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 1409359877) (lf 1080976068271767563) (lf 909835983359918150) (lf 1409359877)) (node (lf 32438747488291) (lf 8855337974269622157364) (lf 32438747488291) (lf 32438747488291)) (node (lf 112713566560397) (lf 1130500272888872972) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224480056518695862450) (lf 7305766414088694906892) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 647175) (lf 105565196386356) (lf 647175) (lf 647175)) (node (lf 3691421747) (lf 119853881704502) (lf 3691421747) (lf 3691421747)) (node (lf 6376022039) (lf 137999715991588) (lf 6376022039) (lf 6376022039)) (node (lf 3162395) (lf 882786897804951572) (lf 3162395) (lf 3162395))) (node (node (lf 3691241495) (lf 14227947604) (lf 3691241495) (lf 3691241495)) (node (lf 864796144299262110) (lf 9150539929242110165056) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15101313184) (lf 5534689829625983565832) (lf 15101313184) (lf 15101313184)) (node (lf 3187075) (lf 8191210140623480274976) (lf 3187075) (lf 3187075))) (node (node (lf 1008911880453079196) (lf 94565113970732) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8412634141899923931268) (lf 8855473099850629562452) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61030076801099) (lf 891787499989942280) (lf 61030076801099) (lf 61030076801099)) (node (lf 98959670804491) (lf 1071961172301299754) (lf 98959670804491) (lf 98959670804491)))) (node (node (node (lf 13221666949) (lf 1026943869671735392) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577741) (lf 8486511179185817124916) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 1130534358286712852) (lf 7449731143) (lf 7449731143)) (node (lf 136905573990584) (lf 720657306387431444) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1140957193) (lf 14630469686) (lf 1140957193) (lf 1140957193)) (node (lf 3557064724) (lf 7379562422871689527354) (lf 3557064724) (lf 3557064724)) (node (lf 12691900407449987481672) (lf 138001863180330) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3260711) (lf 8781397859094644441110) (lf 3260711) (lf 3260711))) (node (node (lf 18143888236565) (lf 131956697071716) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115624206496) (lf 918844282260521032) (lf 106115624206496) (lf 106115624206496)) (node (lf 1876069) (lf 675614717875765256) (lf 1876069) (lf 1876069)) (node (lf 12886040640) (lf 882806693040783396) (lf 12886040640) (lf 12886040640))) (node (node (lf 29140078338083) (lf 8412634126500250615852) (lf 29140078338083) (lf 29140078338083)) (node (lf 48933166964805) (lf 1117012562409242714) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856929895) (lf 7231790286609372577804) (lf 62129856929895) (lf 62129856929895)) (node (lf 1116991672963498036) (lf 891817192172601406) (lf 1116991672963498036) (lf 1116991672963498036))))) (node (node (node (node (lf 548869) (lf 1026922978950807610) (lf 122058139566174) (lf 548869)) (node (lf 56628540203047) (lf 1035922479409578028) (lf 56628540203047) (lf 56628540203047)) (node (lf 119310502109321) (lf 1130480481410842632) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584210993) (lf 7305631306099873546252) (lf 7584210993) (lf 7584210993))) (node (node (lf 13490069641) (lf 98966515908636) (lf 13490069641) (lf 13490069641)) (node (lf 16040468655) (lf 918839882200645686) (lf 16040468655) (lf 16040468655)) (node (lf 6107586627) (lf 16845832218) (lf 6107586627) (lf 6107586627)) (node (lf 3326211) (lf 828752501322055700) (lf 3326211) (lf 3326211))) (node (node (lf 1812127763) (lf 116561118134336) (lf 1812127763) (lf 1812127763)) (node (lf 34638576115739) (lf 9150539925943575281722) (lf 34638576115739) (lf 34638576115739)) (node (lf 137453853434058) (lf 1130511271360757822) (lf 137453853434058) (lf 137453853434058)) (node (lf 3260741) (lf 855771894291628058) (lf 3260741) (lf 3260741))) (node (node (lf 4228112411) (lf 954848888547098652) (lf 4228112411) (lf 4228112411)) (node (lf 55530505150531) (lf 1117002666804592712) (lf 55530505150531) (lf 55530505150531)) (node (lf 61029808365607) (lf 882780298319052808) (lf 61029808365607) (lf 61029808365607)) (node (lf 16644104312) (lf 972878685722574886) (lf 16644104312) (lf 16644104312)))) (node (node (node (lf 1204359) (lf 981894679258415176) (lf 972881980096708670) (lf 1204359)) (node (lf 11879620745) (lf 8043618184630142189620) (lf 11879620745) (lf 11879620745)) (node (lf 981896882577490058) (lf 1130525561388253192) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007251) (lf 76972793610252) (lf 2007251) (lf 2007251))) (node (node (lf 95118293082253) (lf 109962706092076) (lf 95118293082253) (lf 95118293082253)) (node (lf 12953460911) (lf 1008918473160097846) (lf 12953460911) (lf 12953460911)) (node (lf 48384216432660) (lf 1130514567882424352) (lf 48384216432660) (lf 48384216432660)) (node (lf 3260687) (lf 7453277320681902964756) (lf 3260687) (lf 3260687))) (node (node (lf 117110136283283) (lf 136352864600136) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362592311) (lf 7822320312737077985344) (lf 4362592311) (lf 4362592311)) (node (lf 123160269373598) (lf 138002266128458) (lf 123160269373598) (lf 123160269373598)) (node (lf 3293521) (lf 122058139484186) (lf 3293521) (lf 3293521))) (node (node (lf 87046201075363972919820304) (lf 7084360466799689891884) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 117111747322053) (lf 9150621000632472748108) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129454243941) (lf 7453340364479616499720) (lf 62129454243941) (lf 62129454243941)) (node (lf 954857688331354156) (lf 909823886718533674) (lf 954857688331354156) (lf 954857688331354156)))) (node (node (node (lf 2483134469) (lf 1008922871206674439) (lf 999907975907491910) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 918833287144243252) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713499443340) (lf 1130512367516958732) (lf 112713499443340) (lf 112713499443340)) (node (lf 2007221) (lf 8191246158425383026700) (lf 2007221) (lf 2007221))) (node (node (lf 81605370723245044590002182) (lf 119858847760436) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959873587) (lf 123152416636982) (lf 3959873587) (lf 3959873587)) (node (lf 51682952757270) (lf 134702523793446) (lf 51682952757270) (lf 51682952757270)) (node (lf 3293467) (lf 747680004065935382) (lf 3293467) (lf 3293467))) (node (node (lf 10134634630) (lf 125358956118106) (lf 10134634630) (lf 10134634630)) (node (lf 35738356162593) (lf 8855419045659984740416) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913040483) (lf 7305577260705321746440) (lf 6913040483) (lf 6913040483)) (node (lf 10470088732) (lf 999887085186564128) (lf 10470088732) (lf 10470088732))) (node (node (lf 2885984291) (lf 7379535393577343860780) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 8412724223781565628506) (lf 1630279) (lf 1630279)) (node (lf 60480320979018) (lf 8191327221019652587528) (lf 60480320979018) (lf 60480320979018)) (node (lf 900818890580885556) (lf 972878686393663536) (lf 900818890580885556) (lf 900818890580885556)))) (node (node (node (lf 73735) (lf 1117015861950873696) (lf 73735) (lf 73735)) (node (lf 129754184654988) (lf 8855473082258443518004) (lf 129754184654988) (lf 129754184654988)) (node (lf 7583948873) (lf 1130494776001740822) (lf 7583948873) (lf 7583948873)) (node (lf 2007277) (lf 792714901499101204) (lf 2007277) (lf 2007277))) (node (node (lf 2214731785) (lf 868406) (lf 2214731785) (lf 2214731785)) (node (lf 1098979476296319140) (lf 8412580091001303466042) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 136904298930377) (lf 16845176874) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195179) (lf 855785094336987158) (lf 3195179) (lf 3195179))) (node (node (lf 17594132414484) (lf 136354877866086) (lf 17594132414484) (lf 17594132414484)) (node (lf 4765294659) (lf 8855392028460266979400) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 882780298318921736) (lf 57731139018789) (lf 57731139018789)) (node (lf 13691314252) (lf 7453340379872779288612) (lf 13691314252) (lf 13691314252))) (node (node (lf 10773132750418740527108) (lf 954857686116761644) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7047028807) (lf 1035951066711900256) (lf 7047028807) (lf 7047028807)) (node (lf 62129856897071) (lf 8191020978444014092300) (lf 62129856897071) (lf 62129856897071)) (node (lf 112159514787894) (lf 104465953521726) (lf 112159514787894) (lf 112159514787894))))) (node (node (node (node (lf 286731) (lf 1116994971498381370) (lf 7969876249829001691198) (lf 286731)) (node (lf 10847144912193109417990) (lf 1116987273641803820) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 118760746303624) (lf 1130491476527284232) (lf 118760746303624) (lf 118760746303624)) (node (lf 16175186156) (lf 7010501415318493364236) (lf 16175186156) (lf 16175186156))) (node (node (lf 221195) (lf 116558702215196) (lf 221195) (lf 221195)) (node (lf 1071961176731410598) (lf 1026926274868150326) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14295916691) (lf 138002265882650) (lf 14295916691) (lf 14295916691)) (node (lf 3260681) (lf 747678904822841364) (lf 3260681) (lf 3260681))) (node (node (lf 12013723795) (lf 126456722931776) (lf 12013723795) (lf 12013723795)) (node (lf 34088820293658) (lf 8855419042361449857082) (lf 34088820293658) (lf 34088820293658)) (node (lf 6510338139) (lf 138001460822078) (lf 6510338139) (lf 6510338139)) (node (lf 3227975) (lf 792723697592205338) (lf 3227975) (lf 3227975))) (node (node (lf 6375858207) (lf 85769020948508) (lf 6375858207) (lf 6375858207)) (node (lf 55531042086981) (lf 981896876067078220) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526567) (lf 7010555456314998652936) (lf 131407143526567) (lf 131407143526567)) (node (lf 810733704162213916) (lf 7231979452087373643814) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 1335435) (lf 1117002667811340360) (lf 1071961172301643838) (lf 1335435)) (node (lf 101166882275492) (lf 8043645206227906461748) (lf 101166882275492) (lf 101166882275492)) (node (lf 119860392116362) (lf 1103463281961631756) (lf 119860392116362) (lf 119860392116362)) (node (lf 2023635) (lf 792710507210866700) (lf 2023635) (lf 2023635))) (node (node (lf 6346382602072256233604) (lf 123156845821996) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16174686381) (lf 1026937269984591926) (lf 16174686381) (lf 16174686381)) (node (lf 119311307415701) (lf 1130494776941264932) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195157) (lf 882806691967041556) (lf 3195157) (lf 3195157))) (node (node (lf 117110136283269) (lf 125358016593996) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228341807) (lf 7822338327135587500096) (lf 4228341807) (lf 4228341807)) (node (lf 6510338137) (lf 138004682096744) (lf 6510338137) (lf 6510338137)) (node (lf 3178857) (lf 108858631045146) (lf 3178857) (lf 3178857))) (node (node (lf 123705863954589) (lf 8264952087519248678956) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111478853765) (lf 8486484175180238897236) (lf 117111478853765) (lf 117111478853765)) (node (lf 62129454243913) (lf 7305793433487435923464) (lf 62129454243913) (lf 62129454243913)) (node (lf 1035922481624170540) (lf 118759604551722) (lf 1035922481624170540) (lf 1035922481624170540)))) (node (node (node (lf 9463472261) (lf 1008926172627337306) (lf 8781650089261079969866) (lf 9463472261)) (node (lf 26941055131685) (lf 8265096207105371308084) (lf 26941055131685) (lf 26941055131685)) (node (lf 647243) (lf 1130534357749841932) (lf 647243) (lf 647243)) (node (lf 8121024600) (lf 1071933684510949388) (lf 8121024600) (lf 8121024600))) (node (node (lf 1433745) (lf 12080463924) (lf 1433745) (lf 1433745)) (node (lf 12148170899) (lf 125351439925302) (lf 12148170899) (lf 12148170899)) (node (lf 8120901717) (lf 1130512369261789222) (lf 8120901717) (lf 8120901717)) (node (lf 3244321) (lf 6125039690877872898070) (lf 3244321) (lf 3244321))) (node (node (lf 50031738724379) (lf 136354072559706) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738289045536) (lf 9150593972437638709312) (lf 35738289045536) (lf 35738289045536)) (node (lf 7181492323) (lf 675614712641273864) (lf 7181492323) (lf 7181492323)) (node (lf 12080701492) (lf 855774093314965540) (lf 12080701492) (lf 12080701492))) (node (node (lf 6644129827) (lf 7822284272944942678060) (lf 6644129827) (lf 6644129827)) (node (lf 127007083520195) (lf 9150593986731289870426) (lf 127007083520195) (lf 127007083520195)) (node (lf 16175177957) (lf 666609712409772044) (lf 16175177957) (lf 16175177957)) (node (lf 1008905281637974068) (lf 855780693203468336) (lf 1008905281637974068) (lf 1008905281637974068)))) (node (node (node (lf 1122439) (lf 1080989262411497483) (lf 1122439) (lf 1122439)) (node (lf 3288719403) (lf 864793387331960886) (lf 3288719403) (lf 3288719403)) (node (lf 7584096333) (lf 1130507970141470742) (lf 7584096333) (lf 7584096333)) (node (lf 901182) (lf 909808493555564564) (lf 901182) (lf 901182))) (node (node (lf 270353) (lf 109963645616186) (lf 270353) (lf 270353)) (node (lf 34638307680295) (lf 9150449853951027707962) (lf 34638307680295) (lf 34638307680295)) (node (lf 136354006204616) (lf 1130512369932877872) (lf 136354006204616) (lf 136354006204616)) (node (lf 3211569) (lf 101165136936982) (lf 3211569) (lf 3211569))) (node (node (lf 88521223348365) (lf 6641602571436743295004) (lf 88521223348365) (lf 88521223348365)) (node (lf 6644392003) (lf 8486511190180933402696) (lf 6644392003) (lf 6644392003)) (node (lf 57181383196708) (lf 74773770223624) (lf 57181383196708) (lf 57181383196708)) (node (lf 14630871130) (lf 7305793448880598712356) (lf 14630871130) (lf 14630871130))) (node (node (lf 99517413499043) (lf 8486484153190006341676) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047028805) (lf 1117015860944126048) (lf 7047028805) (lf 7047028805)) (node (lf 7449960495) (lf 6493929530858903093260) (lf 7449960495) (lf 7449960495)) (node (lf 125351036895243) (lf 107764488405060) (lf 125351036895243) (lf 125351036895243))))) (node (node (node (node (lf 548899) (lf 1026926277485690944) (lf 7453376422963449479230) (lf 548899)) (node (lf 1035923583015338118) (lf 981883680853508148) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979623499) (lf 1130500272620437512) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175169712) (lf 828753600296828940) (lf 16175169712) (lf 16175169712))) (node (node (lf 1663115) (lf 126454307012636) (lf 1663115) (lf 1663115)) (node (lf 35737416605713) (lf 918844280247222326) (lf 35737416605713) (lf 35737416605713)) (node (lf 1744981) (lf 1130493677161185312) (lf 1744981) (lf 1744981)) (node (lf 3195149) (lf 8781397857995132813332) (lf 3195149) (lf 3195149))) (node (node (lf 29139004465171) (lf 112163608428616) (lf 29139004465171) (lf 29139004465171)) (node (lf 16778772667) (lf 8855464078357723643962) (lf 16778772667) (lf 16778772667)) (node (lf 6510338079) (lf 1130514570298343492) (lf 6510338079) (lf 6510338079)) (node (lf 3195211) (lf 96760244813850) (lf 3195211) (lf 3195211))) (node (node (lf 12819095703) (lf 8043618171436002656284) (lf 12819095703) (lf 12819095703)) (node (lf 97926681115941660810297348) (lf 8855446073854818779212) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407143297191) (lf 891813890416492552) (lf 131407143297191) (lf 131407143297191)) (node (lf 900805696709787676) (lf 8191246172719034187814) (lf 900805696709787676) (lf 900805696709787676)))) (node (node (node (lf 1597603) (lf 1026932874555457612) (lf 909834883848290372) (lf 1597603)) (node (lf 101166882259080) (lf 7822320306140008218676) (lf 101166882259080) (lf 101166882259080)) (node (lf 42336231399437) (lf 1130491476795719692) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056371) (lf 972878683977744396) (lf 2056371) (lf 2056371))) (node (node (lf 7527046286980775231620) (lf 131952938975276) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16174686353) (lf 1117009263874179126) (lf 16174686353) (lf 16174686353)) (node (lf 1098997070629994644) (lf 1130507971080994852) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3227927) (lf 101165002719252) (lf 3227927) (lf 3227927))) (node (node (lf 954862087049461892) (lf 119860995244116) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106115691405471) (lf 8265096213702441074752) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332622901280) (lf 630578717441228808) (lf 53332622901280) (lf 53332622901280)) (node (lf 3244399) (lf 891813892027105312) (lf 3244399) (lf 3244399))) (node (node (lf 123708011454621) (lf 900814488306368556) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907840311429) (lf 1008922871877861460) (lf 125907840311429) (lf 125907840311429)) (node (lf 66527500738633) (lf 882780300735184904) (lf 66527500738633) (lf 66527500738633)) (node (lf 1116987273641295879) (lf 909831583300042794) (lf 1116987273641295879) (lf 1116987273641295879)))) (node (node (node (lf 10000375941) (lf 1080983766665396314) (lf 1071975465952804952) (lf 10000375941)) (node (lf 26391299309580) (lf 9150539922645040398388) (lf 26391299309580) (lf 26391299309580)) (node (lf 5302214727) (lf 1130500273425743892) (lf 5302214727) (lf 5302214727)) (node (lf 136905708437720) (lf 7010438369321756573716) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1433735) (lf 12885426230) (lf 1433735) (lf 1433735)) (node (lf 1482805) (lf 1080990361923141686) (lf 1482805) (lf 1482805)) (node (lf 53332287332425) (lf 1130534359494672422) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195173) (lf 6494001593950499291158) (lf 3195173) (lf 3195173))) (node (node (lf 85232590831888008332066826) (lf 131956428636256) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691323553) (lf 1080969471202246720) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789635) (lf 7305586267904576503816) (lf 15369789635) (lf 15369789635)) (node (lf 1138742) (lf 7010555471708161441828) (lf 1138742) (lf 1138742))) (node (node (lf 12013854883) (lf 7527172396562072010796) (lf 12013854883) (lf 12013854883)) (node (lf 126457260597382) (lf 1035947768177016922) (lf 126457260597382) (lf 126457260597382)) (node (lf 15906676909) (lf 666609713483513868) (lf 15906676909) (lf 15906676909)) (node (lf 98965375500340) (lf 972874283515314224) (lf 98965375500340) (lf 98965375500340)))) (node (node (node (lf 1122313) (lf 126453166194790) (lf 1122313) (lf 1122313)) (node (lf 3154468903) (lf 981886979388424246) (lf 3154468903) (lf 3154468903)) (node (lf 12396716473472877428752) (lf 1130525562327777302) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 3195139) (lf 7010483405318030360596) (lf 3195139) (lf 3195139))) (node (node (lf 11879456909) (lf 123157785346106) (lf 11879456909) (lf 11879456909)) (node (lf 34088551858198) (lf 8265042167208377647162) (lf 34088551858198) (lf 34088551858198)) (node (lf 52232909905947) (lf 1130534360165761072) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326257) (lf 8191210135125922136086) (lf 3326257) (lf 3326257))) (node (node (lf 10537304204) (lf 810733698457960476) (lf 10537304204) (lf 10537304204)) (node (lf 15235326147) (lf 8486529204579442917448) (lf 15235326147) (lf 15235326147)) (node (lf 1099008066820260004) (lf 8191093033839028895752) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 15301640203) (lf 101166210170918) (lf 15301640203) (lf 15301640203))) (node (node (lf 12148056197) (lf 8412724198492798189612) (lf 12148056197) (lf 12148056197)) (node (lf 57729259970569) (lf 9150621013826612281444) (lf 57729259970569) (lf 57729259970569)) (node (lf 131957436235950) (lf 747674506507796492) (lf 131957436235950) (lf 131957436235950)) (node (lf 131950724382774) (lf 999907981276201030) (lf 131950724382774) (lf 131950724382774)))))) (node (node (node (node (node (lf 90117) (lf 918836587893719098) (lf 999917876880851032) (lf 90117)) (node (lf 125906229436549) (lf 1026915280154820652) (lf 125906229436549) (lf 125906229436549)) (node (lf 119310502125765) (lf 1117019159479009382) (lf 119310502125765) (lf 119310502125765)) (node (lf 1974385) (lf 909804095509053452) (lf 1974385) (lf 1974385))) (node (node (lf 1188989885118226438) (lf 136348770959466) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 7449600047) (lf 1080966172666970166) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 137999849668634) (lf 6107603027) (lf 6107603027)) (node (lf 3285391) (lf 8781370836397368541204) (lf 3285391) (lf 3285391))) (node (node (lf 1204243) (lf 136351925076026) (lf 1204243) (lf 1204243)) (node (lf 16711688377) (lf 8265096210403906191418) (lf 16711688377) (lf 16711688377)) (node (lf 50033282596890) (lf 138003608961118) (lf 50033282596890) (lf 50033282596890)) (node (lf 3178821) (lf 8781541974282720559126) (lf 3178821) (lf 3178821))) (node (node (lf 4228128799) (lf 864776894657511452) (lf 4228128799) (lf 4228128799)) (node (lf 15235375299) (lf 8855473093253559795784) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616135) (lf 7453232278088559411208) (lf 61029942616135) (lf 61029942616135)) (node (lf 1138794) (lf 882806693175001126) (lf 1138794) (lf 1138794)))) (node (node (node (lf 1335429) (lf 918844284206678088) (lf 8191264200311683235902) (lf 1335429)) (node (lf 11879637129) (lf 7084387492795500675124) (lf 11879637129) (lf 11879637129)) (node (lf 99740291233317385855918090) (lf 1130512367248523272) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023669) (lf 101164465340428) (lf 2023669) (lf 2023669))) (node (node (lf 81000833945388945089052676) (lf 11543167020) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 91882494649641645491191824) (lf 1117002666804314166) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 48384216547348) (lf 1130507970812559392) (lf 48384216547348) (lf 48384216547348)) (node (lf 3162383) (lf 828759098391920660) (lf 3162383) (lf 3162383))) (node (node (lf 10182981046450943836164) (lf 126457259802696) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4362592315) (lf 1080966172667363386) (lf 4362592315) (lf 4362592315)) (node (lf 123710025195679) (lf 138001997692998) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211601) (lf 104465953177626) (lf 3211601) (lf 3211601))) (node (node (lf 53330676293661) (lf 8855473069064303984668) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111747289283) (lf 9150611993433217990732) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108012517094375590) (lf 1071957875511640072) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 1080949681804935196) (lf 8781650069469870669862) (lf 1080949681804935196) (lf 1080949681804935196)))) (node (node (node (lf 2483101701) (lf 1080976070084001868) (lf 8781560015069509140550) (lf 2483101701)) (node (lf 58827831894059) (lf 9150485879449511854132) (lf 58827831894059) (lf 58827831894059)) (node (lf 130305886871693) (lf 138001058463756) (lf 130305886871693) (lf 130305886871693)) (node (lf 2040053) (lf 7453340366678639755276) (lf 2040053) (lf 2040053))) (node (node (lf 385055) (lf 109963242962996) (lf 385055) (lf 385055)) (node (lf 3959857203) (lf 1080983764853276726) (lf 3959857203) (lf 3959857203)) (node (lf 5570617367) (lf 1130534359360454692) (lf 5570617367) (lf 5570617367)) (node (lf 3195163) (lf 891794097059708948) (lf 3195163) (lf 3195163))) (node (node (lf 10256632915856606773254) (lf 131955623329876) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105565935485086) (lf 8265123235300205346880) (lf 105565935485086) (lf 105565935485086)) (node (lf 123709958062240) (lf 666607513386516488) (lf 123709958062240) (lf 123709958062240)) (node (lf 3219847) (lf 7305793446681575456800) (lf 3219847) (lf 3219847))) (node (node (lf 1008911880453079184) (lf 1080958476085542956) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8412670170696942895236) (lf 9150621005030519259220) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61030076801067) (lf 8781541966586139164680) (lf 61030076801067) (lf 61030076801067)) (node (lf 98965375074356) (lf 1071965570347876394) (lf 98965375074356) (lf 98965375074356)))) (node (node (node (lf 13221798021) (lf 1035951068926492768) (lf 13221798021) (lf 13221798021)) (node (lf 130303739076749) (lf 1008905279691817012) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449862223) (lf 137998775828502) (lf 7449862223) (lf 7449862223)) (node (lf 2056411) (lf 738671705165348884) (lf 2056411) (lf 2056411))) (node (node (lf 2214731789) (lf 15033172022) (lf 2214731789) (lf 2214731789)) (node (lf 101716973740197) (lf 7822284280641524072506) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709622493385) (lf 138001997414442) (lf 123709622493385) (lf 123709622493385)) (node (lf 3309863) (lf 7305703369191469744150) (lf 3309863) (lf 3309863))) (node (node (lf 18143888236557) (lf 136354743648356) (lf 18143888236557) (lf 18143888236557)) (node (lf 869299194036617376) (lf 8043735289215570313288) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 57731139264581) (lf 74769609474056) (lf 57731139264581) (lf 57731139264581)) (node (lf 13422878792) (lf 972878685588357156) (lf 13422878792) (lf 13422878792))) (node (node (lf 55528894275619) (lf 9150503889449974857772) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729259987013) (lf 8486529217773582450784) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584211051) (lf 7305577262904345001996) (lf 7584211051) (lf 7584211051)) (node (lf 102263909990454) (lf 909831590682116158) (lf 102263909990454) (lf 102263909990454))))) (node (node (node (node (lf 155655) (lf 1035930178205564986) (lf 1071978769453793374) (lf 155655)) (node (lf 10846928735012479320070) (lf 8855473077860397006892) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 118760746303684) (lf 1130484879457419272) (lf 118760746303684) (lf 118760746303684)) (node (lf 7584161841) (lf 7453205258689818394636) (lf 7584161841) (lf 7584161841))) (node (node (lf 900799099506311300) (lf 10469425180) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819226791) (lf 954868679756480566) (lf 12819226791) (lf 12819226791)) (node (lf 6107586579) (lf 138001460477978) (lf 6107586579) (lf 6107586579)) (node (lf 3178761) (lf 7305649324896429572116) (lf 3178761) (lf 3178761))) (node (node (lf 10134659219) (lf 119859653066816) (lf 10134659219) (lf 10134659219)) (node (lf 34638576050203) (lf 8265123232001670463546) (lf 34638576050203) (lf 34638576050203)) (node (lf 137453652033738) (lf 1130512370872401982) (lf 137453652033738) (lf 137453652033738)) (node (lf 3342661) (lf 891800691847462938) (lf 3342661) (lf 3342661))) (node (node (lf 6375596059) (lf 981870486713974812) (lf 6375596059) (lf 6375596059)) (node (lf 46734412161093) (lf 9150666034429723279432) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029808136231) (lf 891787497708011528) (lf 61029808136231) (lf 61029808136231)) (node (lf 16643981323) (lf 999900283486847014) (lf 16643981323) (lf 16643981323)))) (node (node (node (lf 1335431) (lf 1008916276754251848) (lf 8781623061066245931070) (lf 1335431)) (node (lf 12416491657) (lf 8264979113515059462196) (lf 12416491657) (lf 12416491657)) (node (lf 112163810721930) (lf 134699302060040) (lf 112163810721930) (lf 112163810721930)) (node (lf 2007219) (lf 828759097855049740) (lf 2007219) (lf 2007219))) (node (node (lf 112710479126669) (lf 112161729380396) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686383) (lf 1026932871938015286) (lf 16174686383) (lf 16174686383)) (node (lf 119311307530437) (lf 1130525562998865952) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293455) (lf 792714905257377812) (lf 3293455) (lf 3293455))) (node (node (lf 99516339626117) (lf 116561923440716) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362592287) (lf 8265042170506912530496) (lf 4362592287) (lf 4362592287)) (node (lf 15034212510) (lf 1130534361910591562) (lf 15034212510) (lf 15034212510)) (node (lf 3342673) (lf 891817184522125338) (lf 3342673) (lf 3342673))) (node (node (lf 10625756967207516225552) (lf 7379508371979579588652) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125907840344261) (lf 1117004865827848268) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500755045) (lf 8191210127429340741640) (lf 66527500755045) (lf 66527500755045)) (node (lf 981879282806915079) (lf 96764002959402) (lf 981879282806915079) (lf 981879282806915079)))) (node (node (node (lf 4630618117) (lf 1008922873824018516) (lf 8781650087062056714310) (lf 4630618117)) (node (lf 90068884532267570048622602) (lf 8855355988668131672116) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129756131049612) (lf 1130514566540247052) (lf 129756131049612) (lf 129756131049612)) (node (lf 16712130791) (lf 891789699013197836) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187979) (lf 123157382692916) (lf 1187979) (lf 1187979)) (node (lf 3959840787) (lf 1080987063388209206) (lf 3959840787) (lf 3959840787)) (node (lf 1777753) (lf 138001058676774) (lf 1777753) (lf 1777753)) (node (lf 3326235) (lf 82466190868502) (lf 3326235) (lf 3326235))) (node (node (lf 10604437638) (lf 126458467762266) (lf 10604437638) (lf 10604437638)) (node (lf 4362584112) (lf 8412724209487914467392) (lf 4362584112) (lf 4362584112)) (node (lf 7181475939) (lf 8191020976244990836744) (lf 7181475939) (lf 7181475939)) (node (lf 10470121500) (lf 828753601907441700) (lf 10470121500) (lf 10470121500))) (node (node (lf 2886000675) (lf 7527109346167288709164) (lf 2886000675) (lf 2886000675)) (node (lf 5302198343) (lf 8486511200076538052698) (lf 5302198343) (lf 5302198343)) (node (lf 60480320978986) (lf 972852293282758664) (lf 60480320978986) (lf 60480320978986)) (node (lf 900818890849321012) (lf 101166881767472) (lf 900818890849321012) (lf 900818890849321012)))) (node (node (node (lf 188423) (lf 1117015860944044043) (lf 188423) (lf 188423)) (node (lf 129753983254668) (lf 9150620987438333214772) (lf 129753983254668) (lf 129753983254668)) (node (lf 7584096335) (lf 137998775959574) (lf 7584096335) (lf 7584096335)) (node (lf 16779215084) (lf 101165002080276) (lf 16779215084) (lf 16779215084))) (node (node (lf 3288473609) (lf 16107044918) (lf 3288473609) (lf 3288473609)) (node (lf 1098979476296319124) (lf 8486367067296275890234) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1117015867454554312) (lf 138004682096682) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3244331) (lf 891813891356016662) (lf 3244331) (lf 3244331))) (node (node (lf 17594132414476) (lf 16107044970) (lf 17594132414476) (lf 17594132414476)) (node (lf 5033730115) (lf 8265123239698251857992) (lf 5033730115) (lf 5033730115)) (node (lf 57181383442500) (lf 891787497707880456) (lf 57181383442500) (lf 57181383442500)) (node (lf 13691347020) (lf 7969849213937586257956) (lf 13691347020) (lf 13691347020))) (node (node (lf 10773348923200854310916) (lf 8855392013067104190508) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4899528713) (lf 8855473106447699329120) (lf 4899528713) (lf 4899528713)) (node (lf 7584211023) (lf 666609717644263436) (lf 7584211023) (lf 7584211023)) (node (lf 116557561364534) (lf 1071961177267748926) (lf 116557561364534) (lf 116557561364534))))) (node (node (node (node (lf 548875) (lf 900825487650652224) (lf 8191237178713918963774) (lf 548875)) (node (lf 88859811120685952352403462) (lf 9150666019036560490540) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 118760746287240) (lf 1130493675550572552) (lf 118760746287240) (lf 118760746287240)) (node (lf 132507124990128) (lf 7453223273088327909388) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 352267) (lf 119857237147676) (lf 352267) (lf 352267)) (node (lf 1450033) (lf 1035933474257109046) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 138003608223770) (lf 14698569923) (lf 14698569923)) (node (lf 3293449) (lf 6494001592850987663380) (lf 3293449) (lf 3293449))) (node (node (lf 14161207443) (lf 12885770304) (lf 14161207443) (lf 14161207443)) (node (lf 34088820228122) (lf 8412724206189379584058) (lf 34088820228122) (lf 34088820228122)) (node (lf 6510338139) (lf 1130534361105285182) (lf 6510338139) (lf 6510338139)) (node (lf 3293511) (lf 91262283989018) (lf 3293511) (lf 3293511))) (node (node (lf 10805829783) (lf 1080949679992520732) (lf 10805829783) (lf 10805829783)) (node (lf 46734412128261) (lf 8855419052257054507084) (lf 46734412128261) (lf 46734412128261)) (node (lf 127008828350631) (lf 7305703361494888349704) (lf 127008828350631) (lf 127008828350631)) (node (lf 85771235541020) (lf 8191210143922015158310) (lf 85771235541020) (lf 85771235541020)))) (node (node (node (lf 1597579) (lf 954875280517398604) (lf 7969885260326791331908) (lf 1597579)) (node (lf 96768164659336) (lf 8265006135112823734324) (lf 96768164659336) (lf 96768164659336)) (node (lf 1679437) (lf 1130484879725854732) (lf 1679437) (lf 1679437)) (node (lf 2023603) (lf 8781442889593360089100) (lf 2023603) (lf 2023603))) (node (node (lf 7526974222789667537028) (lf 125355869110316) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 132504104607917) (lf 1035944469373550646) (lf 132504104607917) (lf 132504104607917)) (node (lf 1098997070630109380) (lf 137999715483684) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3227925) (lf 891813891221798932) (lf 3227925) (lf 3227925))) (node (node (lf 810733704834072708) (lf 126457528238156) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4228341791) (lf 8265060184905422045248) (lf 4228341791) (lf 4228341791)) (node (lf 53332690018337) (lf 5460866824533992112136) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211625) (lf 122052770775066) (lf 3211625) (lf 3211625))) (node (node (lf 123708011454623) (lf 9150395803058917769260) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907571875973) (lf 981901274113589332) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500755017) (lf 7453367386077380771848) (lf 66527500755017) (lf 66527500755017)) (node (lf 94565113888779) (lf 122058139484202) (lf 94565113888779) (lf 94565113888779)))) (node (node (node (lf 10000343173) (lf 1026940571136852058) (lf 1071967769371410506) (lf 10000343173)) (node (lf 26941055131661) (lf 8486457135990288580660) (lf 26941055131661) (lf 26941055131661)) (node (lf 647239) (lf 1130485979774369812) (lf 647239) (lf 647239)) (node (lf 991336) (lf 675621309711040532) (lf 991336) (lf 991336))) (node (node (lf 1302667) (lf 131953475846196) (lf 1302667) (lf 1302667)) (node (lf 12550824099) (lf 1080989262411497526) (lf 12550824099) (lf 12550824099)) (node (lf 6510288969) (lf 1130514568285077542) (lf 6510288969) (lf 6510288969)) (node (lf 3277089) (lf 6493992586751244533782) (lf 3277089) (lf 3277089))) (node (node (lf 50031738740763) (lf 125359358771296) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362469408) (lf 1026926275271098432) (lf 4362469408) (lf 4362469408)) (node (lf 7181459523) (lf 675614713715015688) (lf 7181459523) (lf 7181459523)) (node (lf 12080021515) (lf 909817289648717860) (lf 12080021515) (lf 12080021515))) (node (node (lf 11208532131) (lf 8043645201829859950636) (lf 11208532131) (lf 11208532131)) (node (lf 109964519030918) (lf 8486529214475047567450) (lf 109964519030918) (lf 109964519030918)) (node (lf 16175177933) (lf 5903624713299868942348) (lf 16175177933) (lf 16175177933)) (node (lf 1008905281906409524) (lf 8781505959779352690736) (lf 1008905281906409524) (lf 1008905281906409524)))) (node (node (node (lf 1237127) (lf 1080989264223535204) (lf 1237127) (lf 1237127)) (node (lf 3288719399) (lf 900822184887795766) (lf 3288719399) (lf 3288719399)) (node (lf 7584096329) (lf 1130511268676403222) (lf 7584096329) (lf 7584096329)) (node (lf 770110) (lf 1071938082556821524) (lf 770110) (lf 770110))) (node (node (lf 401425) (lf 112162668904506) (lf 401425) (lf 401425)) (node (lf 34638307680279) (lf 7527172404258653405242) (lf 34638307680279) (lf 34638307680279)) (node (lf 136354476007624) (lf 1130514568956166192) (lf 136354476007624) (lf 136354476007624)) (node (lf 3244337) (lf 1071957876451164182) (lf 3244337) (lf 3244337))) (node (node (lf 87971467526284) (lf 774704901438930972) (lf 87971467526284) (lf 87971467526284)) (node (lf 13356277955) (lf 1008916274808094792) (lf 13356277955) (lf 13356277955)) (node (lf 125909316706469) (lf 7305631303900850290696) (lf 125909316706469) (lf 125909316706469)) (node (lf 15033491552) (lf 8191246171619522560036) (lf 15033491552) (lf 15033491552))) (node (node (lf 125906229436579) (lf 981879283881033772) (lf 125906229436579) (lf 125906229436579)) (node (lf 4899512329) (lf 9150666047623862812768) (lf 4899512329) (lf 4899512329)) (node (lf 110620845065368920025317422) (lf 675616916899020812) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 126452897726518) (lf 1071964475802632260) (lf 126452897726518) (lf 126452897726518))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035933476740448320) (lf 7969885257028256448574) (lf 77978150488493595035746308)) (node (lf 11879637157) (lf 1008905279020384308) (lf 11879637157) (lf 11879637157)) (node (lf 58829979639883) (lf 138001058430984) (lf 58829979639883) (lf 58829979639883)) (node (lf 811091) (lf 7305658327697637818380) (lf 811091) (lf 811091))) (node (node (lf 1155085) (lf 10469851164) (lf 1155085) (lf 1155085)) (node (lf 62126769446957) (lf 954873077803057206) (lf 62126769446957) (lf 62126769446957)) (node (lf 48933972369429) (lf 1130494776672829472) (lf 48933972369429) (lf 48933972369429)) (node (lf 3244301) (lf 792714901499232276) (lf 3244301) (lf 3244301))) (node (node (lf 46732801122323) (lf 116561655005256) (lf 46732801122323) (lf 46732801122323)) (node (lf 16778748082) (lf 9150611983537613340730) (lf 16778748082) (lf 16778748082)) (node (lf 6376087631) (lf 1130525565414785092) (lf 6376087631) (lf 6376087631)) (node (lf 3244363) (lf 104457765732378) (lf 3244363) (lf 3244363))) (node (node (lf 14966579351) (lf 8412580074508629049372) (lf 14966579351) (lf 14966579351)) (node (lf 97926681115943860034904068) (lf 9150593979034708475980) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 135805189808295) (lf 909828288926007304) (lf 135805189808295) (lf 135805189808295)) (node (lf 954848892238331932) (lf 891803992664358950) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 7158066364012550996100) (lf 1035940073810214988) (lf 972885278631592004) (lf 7158066364012550996100)) (node (lf 32438747504683) (lf 8043681235024925491252) (lf 32438747504683) (lf 32438747504683)) (node (lf 5167947789) (lf 1130493675819008012) (lf 5167947789) (lf 5167947789)) (node (lf 1859795) (lf 999900281742016524) (lf 1859795) (lf 1859795))) (node (node (lf 139275) (lf 136350985551916) (lf 139275) (lf 139275)) (node (lf 132504104607889) (lf 1008926169741606966) (lf 132504104607889) (lf 132504104607889)) (node (lf 6376071239) (lf 1130512369127571492) (lf 6376071239) (lf 6376071239)) (node (lf 3277079) (lf 8191210134026410508308) (lf 3277079) (lf 3277079))) (node (node (lf 7822230220957683957892) (lf 123159530176596) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 864796144299262110) (lf 8412670166292385923136) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123710025179297) (lf 7010393326728413020168) (lf 123710025179297) (lf 123710025179297)) (node (lf 3285391) (lf 999900283084193824) (lf 3285391) (lf 3285391))) (node (node (lf 123708011454609) (lf 954857684640120876) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377182341) (lf 9150593983432754987092) (lf 125908377182341) (lf 125908377182341)) (node (lf 66528037642313) (lf 7453376393276635529224) (lf 66528037642313) (lf 66528037642313)) (node (lf 1116987274648551468) (lf 972881979022753834) (lf 1116987274648551468) (lf 1116987274648551468)))) (node (node (node (lf 11074117765) (lf 1117012563415990362) (lf 1071978764487688286) (lf 11074117765)) (node (lf 24741830492172) (lf 8265123228703135580212) (lf 24741830492172) (lf 24741830492172)) (node (lf 6375989323) (lf 1130507970007253012) (lf 6375989323) (lf 6375989323)) (node (lf 136905708437688) (lf 7305586274501646270484) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1433759) (lf 13422362678) (lf 1433759) (lf 1433759)) (node (lf 3557179428) (lf 1117019159478976566) (lf 3557179428) (lf 3557179428)) (node (lf 66526963769429) (lf 138000520839210) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162407) (lf 828753600967917590) (lf 3162407) (lf 3162407))) (node (node (lf 85232590957989897477251082) (lf 136354475212896) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115288670369) (lf 1116998268758081600) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789603) (lf 7453160220494521352200) (lf 15369789603) (lf 15369789603)) (node (lf 12482723851) (lf 7453277329477995986980) (lf 12482723851) (lf 12482723851))) (node (node (lf 15235080355) (lf 8043681230626878980140) (lf 15235080355) (lf 15235080355)) (node (lf 126457193447558) (lf 8855473103149164445786) (lf 126457193447558) (lf 126457193447558)) (node (lf 15906480301) (lf 6493920523659648335884) (lf 15906480301) (lf 15906480301)) (node (lf 1080962875676033076) (lf 8781623053369664536624) (lf 1080962875676033076) (lf 1080962875676033076)))) (node (node (node (lf 1188959098322862084) (lf 1080990363735162982) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 4228243499) (lf 1008908577555300406) (lf 4228243499) (lf 4228243499)) (node (lf 12396716473472877395984) (lf 137998776467478) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 3219847) (lf 7305631310497920057364) (lf 3219847) (lf 3219847))) (node (node (lf 10805715081) (lf 125356808634426) (lf 10805715081) (lf 10805715081)) (node (lf 30239925518358) (lf 8486403096093294919738) (lf 30239925518358) (lf 30239925518358)) (node (lf 52232909840411) (lf 138001461477438) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244351) (lf 855766399552307222) (lf 3244351) (lf 3244351))) (node (node (lf 87971467526284) (lf 6862999529118679597084) (lf 87971467526284) (lf 87971467526284)) (node (lf 13624729795) (lf 1026930673317609544) (lf 13624729795) (lf 13624729795)) (node (lf 1099004218327990436) (lf 747672307753074696) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 15301959780) (lf 891803990382428198) (lf 15301959780) (lf 15301959780))) (node (node (lf 15369412773) (lf 1008900881645305900) (lf 15369412773) (lf 15369412773)) (node (lf 7047159881) (lf 1080989262411546724) (lf 7047159881) (lf 7047159881)) (node (lf 131957436235950) (lf 76968632729612) (lf 131957436235950) (lf 131957436235950)) (node (lf 136348770959414) (lf 108864000032838) (lf 136348770959414) (lf 136348770959414)))))) (node (node (node (node (node (lf 155653) (lf 981886982677020730) (lf 118759604682840) (lf 155653)) (node (lf 8412526040113556504708) (lf 8855464070661142249516) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 110514274869385) (lf 9150666050922397696102) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584211049) (lf 720652909012058124) (lf 7584211049) (lf 7584211049))) (node (node (lf 9731907717) (lf 1117024658312331376) (lf 9731907717) (lf 9731907717)) (node (lf 11879702695) (lf 1116994970222805046) (lf 11879702695) (lf 11879702695)) (node (lf 5704933395) (lf 16844668954) (lf 5704933395) (lf 5704933395)) (node (lf 3293443) (lf 738671705568083988) (lf 3293443) (lf 3293443))) (node (node (lf 1543675923) (lf 109964048269376) (lf 1543675923) (lf 1543675923)) (node (lf 136352328261812) (lf 8412670162993851039802) (lf 136352328261812) (lf 136352328261812)) (node (lf 122610245066955) (lf 16845832296) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195205) (lf 747685501624123418) (lf 3195205) (lf 3195205))) (node (node (lf 6375612447) (lf 900805692213346332) (lf 6375612447) (lf 6375612447)) (node (lf 8338874188302428700867) (lf 9150620998433449492552) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029942616103) (lf 8781397851398063046664) (lf 61029942616103) (lf 61029942616103)) (node (lf 16107233392) (lf 891813892429758502) (lf 16107233392) (lf 16107233392)))) (node (node (node (lf 1597573) (lf 918844284475113544) (lf 909831585313407038) (lf 1597573)) (node (lf 12416508041) (lf 7379535397975390371892) (lf 12416508041) (lf 12416508041)) (node (lf 99740291233317385788735498) (lf 1130514566271811592) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056437) (lf 855760899175432204) (lf 2056437) (lf 2056437))) (node (node (lf 81000834017446539126980612) (lf 102266124582956) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11216124835161333678096) (lf 954875276826345526) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 396363501956268052) (lf 1130511269347491872) (lf 396363501956268052) (lf 396363501956268052)) (node (lf 3211535) (lf 7010555462912068419604) (lf 3211535) (lf 3211535))) (node (node (lf 99516339626131) (lf 13422641224) (lf 99516339626131) (lf 99516339626131)) (node (lf 35738356211759) (lf 1116994970223198266) (lf 35738356211759) (lf 35738356211759)) (node (lf 15034212570) (lf 1130534361642156102) (lf 15034212570) (lf 15034212570)) (node (lf 3244369) (lf 108863999754266) (lf 3244369) (lf 3244369))) (node (node (lf 10625612834976808796176) (lf 1116978477548781596) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 125907840311491) (lf 1035940071595622476) (lf 125907840311491) (lf 125907840311491)) (node (lf 1108016365720617126) (lf 7231979435594699227144) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 810742500255236140) (lf 101166881308714) (lf 810742500255236140) (lf 810742500255236140)))) (node (node (node (lf 4630585349) (lf 1117004867103031372) (lf 8191327255104513048646) (lf 4630585349)) (node (lf 58827831861283) (lf 7822338320538517733428) (lf 58827831861283) (lf 58827831861283)) (node (lf 130305886822541) (lf 1130507969470382092) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007269) (lf 8191210129628363997196) (lf 2007269) (lf 2007269))) (node (node (lf 647199) (lf 112162266251316) (lf 647199) (lf 647199)) (node (lf 3557187619) (lf 1117012562409111606) (lf 3557187619) (lf 3557187619)) (node (lf 6375923735) (lf 137999849701414) (lf 6375923735) (lf 6375923735)) (node (lf 3244315) (lf 8781541973183208931348) (lf 3244315) (lf 3244315))) (node (node (lf 86871553228934) (lf 136353669906516) (lf 86871553228934) (lf 86871553228934)) (node (lf 105015844126878) (lf 8412697187890150195264) (lf 105015844126878) (lf 105015844126878)) (node (lf 15101264032) (lf 7010429355525432049672) (lf 15101264032) (lf 15101264032)) (node (lf 1105931) (lf 7453367399271520305184) (lf 1105931) (lf 1105931))) (node (node (lf 1008911880453062800) (lf 1116987273641377836) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8412670172895966150788) (lf 1080980466318524500) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61030076604459) (lf 8191264170624869285896) (lf 61030076604459) (lf 61030076604459)) (node (lf 837768496066019380) (lf 999917870841004074) (lf 837768496066019380) (lf 837768496066019380)))) (node (node (node (lf 7231862348606289805445) (lf 1080987065200279648) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 96768634421388) (lf 8855446060660679245876) (lf 96768634421388) (lf 96768634421388)) (node (lf 5302231113) (lf 1130491477466808342) (lf 5302231113) (lf 5302231113)) (node (lf 2056379) (lf 747678904554307604) (lf 2056379) (lf 2056379))) (node (node (lf 3288473613) (lf 15301640246) (lf 3288473613) (lf 3288473613)) (node (lf 99517816152213) (lf 8043645209526441345082) (lf 99517816152213) (lf 99517816152213)) (node (lf 136904298930389) (lf 138002265882666) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326247) (lf 792716004769005590) (lf 3326247) (lf 3326247))) (node (node (lf 15944730714125) (lf 15435907174) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115221553312) (lf 8265096218100487585864) (lf 106115221553312) (lf 106115221553312)) (node (lf 57731139264549) (lf 101164196773896) (lf 57731139264549) (lf 57731139264549)) (node (lf 13422911560) (lf 7231979450987862016036) (lf 13422911560) (lf 13422911560))) (node (node (lf 29140078338053) (lf 8265096202707324796972) (lf 29140078338053) (lf 29140078338053)) (node (lf 40136939708425) (lf 1026943867457142880) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584211047) (lf 7453151215494289850380) (lf 7584211047) (lf 7584211047)) (node (lf 105562444922934) (lf 972881985465417790) (lf 105562444922934) (lf 105562444922934))))) (node (node (node (node (lf 286727) (lf 102263910383674) (lf 130854232637544) (lf 286727)) (node (lf 10847144907794593103878) (lf 9150620983040286703660) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 110514207752328) (lf 1130485978969063432) (lf 110514207752328) (lf 110514207752328)) (node (lf 62129789796400) (lf 738667307521572876) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 1138699) (lf 105563585773596) (lf 1138699) (lf 1138699)) (node (lf 16040452263) (lf 981890277923356726) (lf 16040452263) (lf 16040452263)) (node (lf 14698586323) (lf 138001863180314) (lf 14698586323) (lf 14698586323)) (node (lf 3211529) (lf 7453223277486374420500) (lf 3211529) (lf 3211529))) (node (node (lf 12013707411) (lf 123158187999296) (lf 12013707411) (lf 12013707411)) (node (lf 32439015923739) (lf 8486484160886587736122) (lf 32439015923739) (lf 32439015923739)) (node (lf 1126021967331868874) (lf 1130514569895690302) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3162439) (lf 909815090625380378) (lf 3162439) (lf 3162439))) (node (node (lf 4228112407) (lf 1008892084880850972) (lf 4228112407) (lf 4228112407)) (node (lf 55530505183301) (lf 8265096220299510841420) (lf 55530505183301) (lf 55530505183301)) (node (lf 495453140528414790) (lf 909801896485928968) (lf 495453140528414790) (lf 495453140528414790)) (node (lf 16644137080) (lf 101166210678822) (lf 16644137080) (lf 16644137080)))) (node (node (node (lf 1597575) (lf 1035937874518523976) (lf 999903577860980798) (lf 1597575)) (node (lf 12416589961) (lf 7527136372163099492404) (lf 12416589961) (lf 12416589961)) (node (lf 119860459298954) (lf 137997836943368) (lf 119860459298954) (lf 119860459298954)) (node (lf 2056439) (lf 7010555458514021908492) (lf 2056439) (lf 2056439))) (node (node (lf 112710479093893) (lf 116559775957036) (lf 112710479093893) (lf 112710479093893)) (node (lf 132504104607919) (lf 1117004865827602486) (lf 132504104607919) (lf 132504104607919)) (node (lf 119311307530389) (lf 137999447556128) (lf 119311307530389) (lf 119311307530389)) (node (lf 3326223) (lf 8781442893991406600212) (lf 3326223) (lf 3326223))) (node (node (lf 117108525670533) (lf 119860458373196) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638576148527) (lf 8412616123096857378880) (lf 34638576148527) (lf 34638576148527)) (node (lf 14967062686) (lf 138003608305758) (lf 14967062686) (lf 14967062686)) (node (lf 3277145) (lf 999903577189629978) (lf 3277145) (lf 3277145))) (node (node (lf 10625756967207516209168) (lf 7822230229749414133804) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 112713432342661) (lf 9150666036628746534988) (lf 112713432342661) (lf 112713432342661)) (node (lf 57731273498697) (lf 855758702970912776) (lf 57731273498697) (lf 57731273498697)) (node (lf 981879286095626284) (lf 104465953177642) (lf 981879286095626284) (lf 981879286095626284)))) (node (node (node (lf 4630683653) (lf 1008922871206674443) (lf 1071965570348154950) (lf 4630683653)) (node (lf 90068884532267569981440010) (lf 9150503893848021368884) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1062962225558880396) (lf 1130525561656688652) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16645021926) (lf 8781541968785162420236) (lf 16645021926) (lf 16645021926))) (node (node (lf 1187975) (lf 125356405981236) (lf 1187975) (lf 1187975)) (node (lf 12550840499) (lf 1117015860944044086) (lf 12550840499) (lf 12550840499)) (node (lf 6510288981) (lf 1130507971215212582) (lf 6510288981) (lf 6510288981)) (node (lf 3178785) (lf 855766396733440022) (lf 3178785) (lf 3178785))) (node (node (lf 32437539397651) (lf 14630600794) (lf 32437539397651) (lf 32437539397651)) (node (lf 4362584096) (lf 8486511185782886891584) (lf 4362584096) (lf 4362584096)) (node (lf 6778806339) (lf 666607518621007880) (lf 6778806339) (lf 6778806339)) (node (lf 11543830572) (lf 7010510435711887654948) (lf 11543830572) (lf 11543830572))) (node (node (lf 3422871587) (lf 8043618180232095678508) (lf 3422871587) (lf 3422871587)) (node (lf 6912811079) (lf 1008926170412744794) (lf 6912811079) (lf 6912811079)) (node (lf 60480320782378) (lf 999873891047030792) (lf 60480320782378) (lf 60480320782378)) (node (lf 918833289358835764) (lf 1071957878195994672) (lf 918833289358835764) (lf 918833289358835764)))) (node (node (node (lf 319495) (lf 125351439925259) (lf 319495) (lf 319495)) (node (lf 1062946280693858444) (lf 1116991671688314932) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6510190665) (lf 1130500273559961622) (lf 6510190665) (lf 6510190665)) (node (lf 7449862207) (lf 855765297221812244) (lf 7449862207) (lf 7449862207))) (node (node (lf 139273) (lf 16643981366) (lf 139273) (lf 139273)) (node (lf 1098977826827436180) (lf 864793390150582330) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123159866671304) (lf 138001058758704) (lf 123159866671304) (lf 123159866671304)) (node (lf 3309867) (lf 909828289865531414) (lf 3309867) (lf 3309867))) (node (node (lf 15944663597068) (lf 16643981418) (lf 15944663597068) (lf 15944663597068)) (node (lf 5033746499) (lf 8855419050058031251528) (lf 5033746499) (lf 5033746499)) (node (lf 57181383442468) (lf 909801896485797896) (lf 57181383442468) (lf 57181383442468)) (node (lf 14228185172) (lf 855774096133701668) (lf 14228185172) (lf 14228185172))) (node (node (lf 12148056227) (lf 9150539918246993887276) (lf 12148056227) (lf 12148056227)) (node (lf 57729259986953) (lf 9150621011627589025888) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449960551) (lf 8781316788803793485836) (lf 7449960551) (lf 7449960551)) (node (lf 119856096297014) (lf 891820490707484740) (lf 119856096297014) (lf 119856096297014))))) (node (node (node (node (lf 286739) (lf 918839886428602432) (lf 882809987549134910) (lf 286739)) (node (lf 15503515811) (lf 918833285130797108) (lf 15503515811) (lf 15503515811)) (node (lf 1663051) (lf 1130494775062216712) (lf 1663051) (lf 1663051)) (node (lf 132507124990128) (lf 738667311682322444) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 614411) (lf 123155772080156) (lf 614411) (lf 614411)) (node (lf 35737416622125) (lf 105560230330422) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698569875) (lf 16845176858) (lf 14698569875) (lf 14698569875)) (node (lf 3326217) (lf 828753600833699860) (lf 3326217) (lf 3326217))) (node (node (lf 945853788350218387) (lf 131954281152576) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 32438948806682) (lf 8855446063959214129210) (lf 32438948806682) (lf 32438948806682)) (node (lf 53332690034719) (lf 1103490773510832196) (lf 53332690034719) (lf 53332690034719)) (node (lf 3342663) (lf 101166210138138) (lf 3342663) (lf 3342663))) (node (node (lf 12819112095) (lf 7084387479601361141788) (lf 12819112095) (lf 12819112095)) (node (lf 97926090784102505085681668) (lf 9150566957436944203852) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805726941383) (lf 855785093397463048) (lf 135805726941383) (lf 135805726941383)) (node (lf 837755301926486044) (lf 855775195645329446) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 1335443) (lf 981896878281670732) (lf 8191246189211708604484) (lf 1335443)) (node (lf 101166211170440) (lf 9150449850652492824628) (lf 101166211170440) (lf 101166211170440)) (node (lf 5167996997) (lf 1130485979237498892) (lf 5167996997) (lf 5167996997)) (node (lf 2056419) (lf 855785093665898508) (lf 2056419) (lf 2056419))) (node (node (lf 7527046280383705464964) (lf 126455380754476) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953460881) (lf 116555346772022) (lf 12953460881) (lf 12953460881)) (node (lf 1098997070630109332) (lf 1130500274499485732) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3277077) (lf 909828289731313684) (lf 3277077) (lf 3277077))) (node (node (lf 954848892909928580) (lf 131955086458956) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 96111964126363120197550110) (lf 8486421113790339317824) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510338081) (lf 5534653800828964536328) (lf 6510338081) (lf 6510338081)) (node (lf 3309929) (lf 828753601639006240) (lf 3309929) (lf 3309929))) (node (node (lf 106113677893777) (lf 837764092583657516) (lf 106113677893777) (lf 106113677893777)) (node (lf 125908377247941) (lf 9150566961834990714964) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642341) (lf 7969876220142187741192) (lf 66528037642341) (lf 66528037642341)) (node (lf 94567328989228) (lf 882809985133166634) (lf 94567328989228) (lf 94567328989228)))) (node (node (node (lf 11074084997) (lf 1035947770391609434) (lf 999917871512141912) (lf 11074084997)) (node (lf 24741897609229) (lf 954862084163272756) (lf 24741897609229) (lf 24741897609229)) (node (lf 778319) (lf 1130493676355878932) (lf 778319) (lf 778319)) (node (lf 991320) (lf 5903633724897170210836) (lf 991320) (lf 991320))) (node (node (lf 1433739) (lf 136351522422836) (lf 1433739) (lf 1433739)) (node (lf 12550824083) (lf 1117018059967332406) (lf 12550824083) (lf 12550824083)) (node (lf 8120967257) (lf 1130525563401519142) (lf 8120967257) (lf 8120967257)) (node (lf 3326241) (lf 7305649325995941199894) (lf 3326241) (lf 3326241))) (node (node (lf 50031738707987) (lf 126458870415456) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115691389105) (lf 1035933474525855808) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181459491) (lf 7010438362724686807048) (lf 7181459491) (lf 7181459491)) (node (lf 12080734260) (lf 90166933143588) (lf 12080734260) (lf 12080734260))) (node (node (lf 12013838499) (lf 8412580083304722071596) (lf 12013838499) (lf 12013838499)) (node (lf 1035937878814244998) (lf 1026940568922259546) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16175177901) (lf 6051198665889813790732) (lf 16175177901) (lf 16175177901)) (node (lf 1026919680415924276) (lf 8191246178216592326704) (lf 1026919680415924276) (lf 1026919680415924276)))) (node (node (node (lf 1368199) (lf 1117018060974129252) (lf 1368199) (lf 1368199)) (node (lf 4228259887) (lf 918836583665713206) (lf 4228259887) (lf 4228259887)) (node (lf 12396644405983100600336) (lf 1130512368188047382) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 3162371) (lf 6125039689778361270292) (lf 3162371) (lf 3162371))) (node (node (lf 9731940489) (lf 116560715481146) (lf 9731940489) (lf 9731940489)) (node (lf 34638307581975) (lf 7822320309438543102010) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117015867454554312) (lf 1130525564072607792) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3260721) (lf 7305766419586253045782) (lf 3260721) (lf 3260721))) (node (node (lf 10738704532) (lf 7084324429206577840156) (lf 10738704532) (lf 10738704532)) (node (lf 13624713411) (lf 8855446071655795523656) (lf 13624713411) (lf 13624713411)) (node (lf 130307497435301) (lf 7231862342004387381256) (lf 130307497435301) (lf 130307497435301)) (node (lf 15033524320) (lf 8191264186018032074788) (lf 15033524320) (lf 15033524320))) (node (node (lf 12148121765) (lf 8855419034664868462636) (lf 12148121765) (lf 12148121765)) (node (lf 57730333745221) (lf 1035953265735155812) (lf 57730333745221) (lf 57730333745221)) (node (lf 132507192058031) (lf 8781325796003048243212) (lf 132507192058031) (lf 132507192058031)) (node (lf 126453166161974) (lf 909835988728627270) (lf 126453166161974) (lf 126453166161974))))) (node (node (node (node (lf 1106053) (lf 105562445267008) (lf 8191246185913173721150) (lf 1106053)) (node (lf 12416508069) (lf 98963160481844) (lf 12416508069) (lf 12416508069)) (node (lf 58829979607107) (lf 1130507969201946632) (lf 58829979607107) (lf 58829979607107)) (node (lf 811059) (lf 747674510937079820) (lf 811059) (lf 811059))) (node (node (lf 42333143932933) (lf 131951865233436) (lf 42333143932933) (lf 42333143932933)) (node (lf 62126769446929) (lf 1008916274136809526) (lf 62126769446929) (lf 62126769446929)) (node (lf 46734814781461) (lf 137999447048224) (lf 46734814781461) (lf 46734814781461)) (node (lf 3260685) (lf 101165002211348) (lf 3260685) (lf 3260685))) (node (node (lf 29139004465157) (lf 119860189937736) (lf 29139004465157) (lf 29139004465157)) (node (lf 1564735) (lf 1035930175990972474) (lf 1564735) (lf 1564735)) (node (lf 778331) (lf 1130534361507938372) (lf 778331) (lf 778331)) (node (lf 3260747) (lf 107756703268890) (lf 3260747) (lf 3260747))) (node (node (lf 14966841503) (lf 8855392004271011168284) (lf 14966841503) (lf 14966841503)) (node (lf 112713432342723) (lf 8486529206778466173004) (lf 112713432342723) (lf 112713432342723)) (node (lf 1108016365720846534) (lf 972878683709308936) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 1026906486276390940) (lf 909818391173873702) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 1089541) (lf 112157300195339) (lf 999906876395864132) (lf 1089541)) (node (lf 58827026571307) (lf 8265042163909842763828) (lf 58827026571307) (lf 58827026571307)) (node (lf 42336164282380) (lf 1130494775330652172) (lf 42336164282380) (lf 42336164282380)) (node (lf 1859763) (lf 101164465848332) (lf 1859763) (lf 1859763))) (node (node (lf 647185) (lf 12080037940) (lf 647185) (lf 647185)) (node (lf 8855301943827497320592) (lf 1026940568519524406) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6376071191) (lf 1130514568150859812) (lf 6376071191) (lf 6376071191)) (node (lf 3293463) (lf 855765300040679444) (lf 3293463) (lf 3293463))) (node (node (lf 954862087519248516) (lf 125358553464916) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105565935583406) (lf 8486457142587358347328) (lf 105565935583406) (lf 105565935583406)) (node (lf 15101313240) (lf 7305541231908302716936) (lf 15101313240) (lf 15101313240)) (node (lf 3309935) (lf 101165808025632) (lf 3309935) (lf 3309935))) (node (node (lf 864779649745649808) (lf 1008900880973873196) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8412670172896167502018) (lf 1026937270387376212) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13282160193960349040712) (lf 7969885227341442498568) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 1116987274916986924) (lf 999903577189629994) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 13221601413) (lf 1117012563684425818) (lf 13221601413) (lf 13221601413)) (node (lf 26391299260428) (lf 8855419039062914973748) (lf 26391299260428) (lf 26391299260428)) (node (lf 7449731147) (lf 1130512368053829652) (lf 7449731147) (lf 7449731147)) (node (lf 1121531563521802424) (lf 675621314945531924) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 783713206245867654) (lf 13690830902) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 3557179412) (lf 136347495776310) (lf 3557179412) (lf 3557179412)) (node (lf 66526426865737) (lf 16845832234) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211559) (lf 7305658333195195957270) (lf 3211559) (lf 3211559))) (node (node (lf 85232590957989897410068490) (lf 126459138850916) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115624272048) (lf 8043699260418551283784) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504007363) (lf 7969669054559328321544) (lf 15504007363) (lf 15504007363)) (node (lf 12483387450) (lf 8191147092427720228900) (lf 12483387450) (lf 12483387450))) (node (node (lf 1017911383462019235) (lf 8265042159511796252716) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1646665) (lf 9150621008329054142554) (lf 1646665) (lf 1646665)) (node (lf 1080994217999302828) (lf 828743704692031500) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 1080962875944468532) (lf 999895881279586352) (lf 1080962875944468532) (lf 1080962875944468532)))) (node (node (node (lf 9740205138888510980100) (lf 1117019160754192486) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449468971) (lf 1026922976333217846) (lf 7449468971) (lf 7449468971)) (node (lf 12396716473472743178256) (lf 1130534358420930582) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 3227907) (lf 7453205263087864905748) (lf 3227907) (lf 3227907))) (node (node (lf 11879456905) (lf 126456320278586) (lf 11879456905) (lf 11879456905)) (node (lf 12953526453) (lf 7822338323837052616762) (lf 12953526453) (lf 12953526453)) (node (lf 50033349713947) (lf 138001998348358) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277119) (lf 7305793441184017317910) (lf 3277119) (lf 3277119))) (node (node (lf 1302559) (lf 7084360458003596869660) (lf 1302559) (lf 1302559)) (node (lf 14161600707) (lf 8855464086054305038408) (lf 14161600707) (lf 14161600707)) (node (lf 9003074083391570215076) (lf 828753600028393480) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 15436144742) (lf 1071947978161602598) (lf 15436144742) (lf 15436144742))) (node (node (lf 15369281669) (lf 8855446056262632734764) (lf 15369281669) (lf 15369281669)) (node (lf 5973286921) (lf 1117018059967381604) (lf 5973286921) (lf 5973286921)) (node (lf 16108085422) (lf 792710503452590092) (lf 16108085422) (lf 16108085422)) (node (lf 864793392365174842) (lf 1071965575314260038) (lf 864793392365174842) (lf 864793392365174842)))))) (node (node (node (node (node (lf 286725) (lf 1008908580441292858) (lf 1071975470918910040) (lf 286725)) (node (lf 1368103) (lf 9150611975841031946284) (lf 1368103) (lf 1368103)) (node (lf 119310502125705) (lf 1117024657037197418) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129856913457) (lf 7010483400919983849484) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13490004101) (lf 94568469331996) (lf 13490004101) (lf 13490004101)) (node (lf 12819243183) (lf 900825483422728246) (lf 12819243183) (lf 12819243183)) (node (lf 745555) (lf 138000520839194) (lf 745555) (lf 745555)) (node (lf 3318163) (lf 6493992585651732906004) (lf 3318163) (lf 3318163))) (node (node (lf 1812111379) (lf 112163071557696) (lf 1812111379) (lf 1812111379)) (node (lf 1531963) (lf 8855392020763685584954) (lf 1531963) (lf 1531963)) (node (lf 137453853434066) (lf 138004682702958) (lf 137453853434066) (lf 137453853434066)) (node (lf 3227973) (lf 87963749056538) (lf 3227973) (lf 3227973))) (node (node (lf 2080595991) (lf 918820090991263772) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 1080973869248757832) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 855758700152176648) (lf 57731273252903) (lf 57731273252903)) (node (lf 16107266160) (lf 909828290939273254) (lf 16107266160) (lf 16107266160)))) (node (node (node (lf 1138823) (lf 981894678989979720) (lf 8191327250706466537534) (lf 1138823)) (node (lf 12416589989) (lf 7822257255745224917044) (lf 12416589989) (lf 12416589989)) (node (lf 120410282221763) (lf 1130522262853320712) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007267) (lf 909804095509184524) (lf 2007267) (lf 2007267))) (node (node (lf 81000834017453136398098442) (lf 105564659515436) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11879702701) (lf 981896874993221686) (lf 11879702701) (lf 11879702701)) (node (lf 46734747664404) (lf 1130512368859136032) (lf 46734747664404) (lf 46734747664404)) (node (lf 3244303) (lf 7305703368091958116372) (lf 3244303) (lf 3244303))) (node (node (lf 117108525670547) (lf 131954818023496) (lf 117108525670547) (lf 117108525670547)) (node (lf 35738356211743) (lf 9150666026733141884986) (lf 35738356211743) (lf 35738356211743)) (node (lf 123160269373598) (lf 1130525565817438282) (lf 123160269373598) (lf 123160269373598)) (node (lf 3260753) (lf 118759604551706) (lf 3260753) (lf 3260753))) (node (node (lf 10625756950164884652048) (lf 810742494550982700) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125908377182403) (lf 8855473095452583051340) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870067985174806694) (lf 7305766411889671651336) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 864785695783780396) (lf 855780690384781354) (lf 864785695783780396) (lf 864785695783780396)))) (node (node (node (lf 1409392645) (lf 981901276328181844) (lf 972886378143219782) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 8265060178308352278580) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129756131049668) (lf 1130511268005314572) (lf 129756131049668) (lf 129756131049668)) (node (lf 2007253) (lf 855760901994168332) (lf 2007253) (lf 2007253))) (node (node (lf 647215) (lf 116560312827956) (lf 647215) (lf 647215)) (node (lf 3557187603) (lf 1026943867054456886) (lf 3557187603) (lf 3557187603)) (node (lf 51682952757318) (lf 1130500274633703462) (lf 51682952757318) (lf 51682952757318)) (node (lf 3277083) (lf 7969903248337021779988) (lf 3277083) (lf 3277083))) (node (node (lf 86871553228934) (lf 123159932829786) (lf 86871553228934) (lf 86871553228934)) (node (lf 1581121) (lf 981890278997311552) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 7231790284410349322248) (lf 1859683) (lf 1859683)) (node (lf 136348770959367) (lf 891800694129475616) (lf 136348770959367) (lf 136348770959367))) (node (node (lf 2617548835) (lf 7084387488397454164012) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172896167501956) (lf 1117009263874359380) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 58830516477995) (lf 909801898499457032) (lf 58830516477995) (lf 58830516477995)) (node (lf 864790093830291508) (lf 855785096081817648) (lf 864790093830291508) (lf 864790093830291508)))) (node (node (node (lf 1105927) (lf 1117015860944044039) (lf 1105927) (lf 1105927)) (node (lf 129754184655012) (lf 9150593965840568942644) (lf 129754184655012) (lf 129754184655012)) (node (lf 6510207049) (lf 1130493676490096662) (lf 6510207049) (lf 6510207049)) (node (lf 2056429) (lf 81366679240724) (lf 2056429) (lf 2056429))) (node (node (lf 139277) (lf 15435874358) (lf 139277) (lf 139277)) (node (lf 101716973625493) (lf 8265006138411358617658) (lf 101716973625493) (lf 101716973625493)) (node (lf 136903762026697) (lf 138003608223786) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162411) (lf 8781442895090918227990) (lf 3162411) (lf 3162411))) (node (node (lf 18143888187405) (lf 131956831289446) (lf 18143888187405) (lf 18143888187405)) (node (lf 1597507) (lf 8486457146985404858440) (lf 1597507) (lf 1597507)) (node (lf 55531981545509) (lf 855758700152045576) (lf 55531981545509) (lf 55531981545509)) (node (lf 13690830855) (lf 7305766427282834440228) (lf 13690830855) (lf 13690830855))) (node (node (lf 55528894341157) (lf 8412670155297269645356) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286983) (lf 9150612004428334268512) (lf 5973286983) (lf 5973286983)) (node (lf 62129856897103) (lf 7969660049559096819724) (lf 62129856897103) (lf 62129856897103)) (node (lf 109960223064118) (lf 999903583229689918) (lf 109960223064118) (lf 109960223064118))))) (node (node (node (node (lf 548871) (lf 1080966174479351866) (lf 7305793463174249873470) (lf 548871)) (node (lf 10847144912192639614982) (lf 1080958476085968940) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 972888033719779464) (lf 137997836304392) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507192107185) (lf 828752500785184780) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 106507) (lf 109961632350236) (lf 106507) (lf 106507)) (node (lf 16040583343) (lf 1008911876090232886) (lf 16040583343) (lf 16040583343)) (node (lf 14295916739) (lf 138001997414426) (lf 14295916739) (lf 14295916739)) (node (lf 3227913) (lf 8781388850795878055956) (lf 3227913) (lf 3227913))) (node (node (lf 14161191059) (lf 125357211287616) (lf 14161191059) (lf 14161191059)) (node (lf 34088820293674) (lf 981886980462428218) (lf 34088820293674) (lf 34088820293674)) (node (lf 1826911) (lf 1130525565012131902) (lf 1826911) (lf 1826911)) (node (lf 3211591) (lf 90162772344858) (lf 3211591) (lf 3211591))) (node (node (lf 6375596055) (lf 1026906483658768412) (lf 6375596055) (lf 6375596055)) (node (lf 55531042054213) (lf 9150539935839179931724) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526599) (lf 999873890375516168) (lf 131407143526599) (lf 131407143526599)) (node (lf 774704907143184412) (lf 1071957877524906022) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 1204363) (lf 109960223342664) (lf 8781650082664010203198) (lf 1204363)) (node (lf 828759099600830600) (lf 7822284277342989189172) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 981896882577490058) (lf 1130534357481406472) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2023651) (lf 7305703363693911605260) (lf 2023651) (lf 2023651))) (node (node (lf 112711552966797) (lf 119858310889516) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953460909) (lf 1008922871206674486) (lf 12953460909) (lf 12953460909)) (node (lf 117112149942421) (lf 1130534359092019232) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178773) (lf 855785094202769428) (lf 3178773) (lf 3178773))) (node (node (lf 117110136348821) (lf 123158993305676) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228341815) (lf 9150485886046581620800) (lf 4228341815) (lf 4228341815)) (node (lf 1843297) (lf 1130534363252768862) (lf 1843297) (lf 1843297)) (node (lf 3318163) (lf 107759119400986) (lf 3318163) (lf 3318163))) (node (node (lf 106113677910173) (lf 8043591158634331406380) (lf 106113677910173) (lf 106113677910173)) (node (lf 125908377215173) (lf 8265123246295321624660) (lf 125908377215173) (lf 125908377215173)) (node (lf 66528037642343) (lf 8781505937789120135176) (lf 66528037642343) (lf 66528037642343)) (node (lf 1026915282369413164) (lf 108863999754282) (lf 1026915282369413164) (lf 1026915282369413164)))) (node (node (node (lf 4630814725) (lf 116557561544788) (lf 8191327257303536304202) (lf 4630814725)) (node (lf 1417261) (lf 8043735278220454035508) (lf 1417261) (lf 1417261)) (node (lf 129756131000460) (lf 137998105378828) (lf 129756131000460) (lf 129756131000460)) (node (lf 2039929) (lf 999876090070286348) (lf 2039929) (lf 2039929))) (node (node (lf 1302673) (lf 126455917625396) (lf 1302673) (lf 1302673)) (node (lf 12148170915) (lf 1035953265466703926) (lf 12148170915) (lf 12148170915)) (node (lf 5973385289) (lf 1130511269750145062) (lf 5973385289) (lf 5973385289)) (node (lf 3211553) (lf 999881586956779542) (lf 3211553) (lf 3211553))) (node (node (lf 50029725442067) (lf 131956025983066) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738289045536) (lf 8855446067257749012544) (lf 35738289045536) (lf 35738289045536)) (node (lf 6778806307) (lf 8781316786604770230280) (lf 6778806307) (lf 6778806307)) (node (lf 11543863340) (lf 101166075953188) (lf 11543863340) (lf 11543863340))) (node (node (lf 3422904355) (lf 837764095804915756) (lf 3422904355) (lf 3422904355)) (node (lf 98531217785703672605851654) (lf 8855446081551400173658) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 58830449360938) (lf 5534689831825006821388) (lf 58830449360938) (lf 58830449360938)) (node (lf 981883684142137396) (lf 7969849220534656024624) (lf 981883684142137396) (lf 981883684142137396)))) (node (node (node (lf 581639) (lf 125353654567012) (lf 581639) (lf 581639)) (node (lf 1433647) (lf 9150666023434607001652) (lf 1433647) (lf 1433647)) (node (lf 7583932489) (lf 138001058545686) (lf 7583932489) (lf 7583932489)) (node (lf 901214) (lf 891794094777647124) (lf 901214) (lf 901214))) (node (node (lf 3288604689) (lf 105565599039546) (lf 3288604689) (lf 3288604689)) (node (lf 1098979476296204436) (lf 8855301948771138011194) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 136354476007636) (lf 1130507971886301232) (lf 136354476007636) (lf 136354476007636)) (node (lf 3178801) (lf 972878684648833046) (lf 3178801) (lf 3178801))) (node (node (lf 17594132365324) (lf 136355548954736) (lf 17594132365324) (lf 17594132365324)) (node (lf 5570650179) (lf 9150566955237920948296) (lf 5570650179) (lf 5570650179)) (node (lf 55531914428452) (lf 999873890375385096) (lf 55531914428452) (lf 55531914428452)) (node (lf 14228217940) (lf 8781505953182282924068) (lf 14228217940) (lf 14228217940))) (node (node (lf 15369281699) (lf 8265123224305089069100) (lf 15369281699) (lf 15369281699)) (node (lf 5973286981) (lf 1080987063388291168) (lf 5973286981) (lf 5973286981)) (node (lf 7449960527) (lf 675616911664529420) (lf 7449960527) (lf 7449960527)) (node (lf 125351036895239) (lf 972885284000301124) (lf 125351036895239) (lf 125351036895239))))) (node (node (node (node (lf 548883) (lf 981890281211904064) (lf 8781532989073698357310) (lf 548883)) (node (lf 15503581351) (lf 954862082686631988) (lf 15503581351) (lf 15503581351)) (node (lf 58829040083011) (lf 137997836435464) (lf 58829040083011) (lf 58829040083011)) (node (lf 16175186096) (lf 6494001588452941152268) (lf 16175186096) (lf 16175186096))) (node (node (lf 1155211) (lf 125354795368476) (lf 1155211) (lf 1155211)) (node (lf 62126769446959) (lf 1116998268757737526) (lf 62126769446959) (lf 62126769446959)) (node (lf 981901281160872082) (lf 138004682096666) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3178765) (lf 7305658332095684329492) (lf 3178765) (lf 3178765))) (node (node (lf 1220629) (lf 136352327729216) (lf 1220629) (lf 1220629)) (node (lf 137451705688242) (lf 8486529196882861523002) (lf 137451705688242) (lf 137451705688242)) (node (lf 794719) (lf 1130512371275055172) (lf 794719) (lf 794719)) (node (lf 3162443) (lf 855775192826560538) (lf 3162443) (lf 3162443))) (node (node (lf 14966595743) (lf 7527109337371195686940) (lf 14966595743) (lf 14966595743)) (node (lf 97926681079912863791333380) (lf 8486511192379956658252) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805726941351) (lf 882806691161735176) (lf 135805726941351) (lf 135805726941351)) (node (lf 864776899690758172) (lf 7453376409769309945894) (lf 864776899690758172) (lf 864776899690758172)))) (node (node (node (lf 1597587) (lf 1026932871938015243) (lf 891820485338775620) (lf 1597587)) (node (lf 101166882275464) (lf 7527172400960118521908) (lf 101166882275464) (lf 101166882275464)) (node (lf 5167996941) (lf 137998104739852) (lf 5167996941) (lf 5167996941)) (node (lf 2056403) (lf 891813890684928012) (lf 2056403) (lf 2056403))) (node (node (lf 7527046286980976582794) (lf 11543593004) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16174817457) (lf 1080980466318344246) (lf 16174817457) (lf 16174817457)) (node (lf 1098995421161226388) (lf 138001058660388) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3162391) (lf 999900282278887444) (lf 3162391) (lf 3162391))) (node (node (lf 954862087519248530) (lf 136353133035596) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 106115691405487) (lf 9150503900445091135552) (lf 106115691405487) (lf 106115691405487)) (node (lf 6510288929) (lf 630578716367486984) (lf 6510288929) (lf 6510288929)) (node (lf 3342697) (lf 855785095008075808) (lf 3342697) (lf 3342697))) (node (node (lf 123705863938193) (lf 864785690750533676) (lf 123705863938193) (lf 123705863938193)) (node (lf 117111747289221) (lf 8486511196778003169364) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129454227529) (lf 8191237149027105013768) (lf 62129454227529) (lf 62129454227529)) (node (lf 1080958477897957420) (lf 891817184522125354) (lf 1080958477897957420) (lf 1080958477897957420)))) (node (node (node (lf 13221568645) (lf 119856096428122) (lf 8781650096957661364312) (lf 13221568645)) (node (lf 26941055082509) (lf 8855392017465150701620) (lf 26941055082509) (lf 26941055082509)) (node (lf 909391) (lf 1130494775867523092) (lf 909391) (lf 909391)) (node (lf 136905775325369) (lf 675621310784782356) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1302663) (lf 12482723894) (lf 1302663) (lf 1302663)) (node (lf 837768498751226002) (lf 126450951569462) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 8120901705) (lf 137999850209318) (lf 8120901705) (lf 8120901705)) (node (lf 3178789) (lf 8781388851895389683734) (lf 3178789) (lf 3178789))) (node (node (lf 85231410240267290920763402) (lf 15033253984) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691389089) (lf 8855473088855513284672) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504023779) (lf 7231799291609604079624) (lf 15504023779) (lf 15504023779)) (node (lf 1105974) (lf 828759099465662500) (lf 1105974) (lf 1105974))) (node (node (lf 15235063971) (lf 864785693569187884) (lf 15235063971) (lf 15235063971)) (node (lf 1035937878814244998) (lf 9150612001129799385178) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676941) (lf 6124985642184786214924) (lf 15906676941) (lf 15906676941)) (node (lf 1035926879670681652) (lf 891809490222497840) (lf 1035926879670681652) (lf 1035926879670681652)))) (node (node (node (lf 1630343) (lf 1117018061242564708) (lf 1630343) (lf 1630343)) (node (lf 7449485359) (lf 954865381221548086) (lf 7449485359) (lf 7449485359)) (node (lf 12396716463577138528272) (lf 1130514567211335702) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 3187075) (lf 720657307058569236) (lf 3187075) (lf 3187075))) (node (node (lf 10805715085) (lf 119859250413626) (lf 10805715085) (lf 10805715085)) (node (lf 34088551858214) (lf 8043681238323460374586) (lf 34088551858214) (lf 34088551858214)) (node (lf 1794139) (lf 138000521297968) (lf 1794139) (lf 1794139)) (node (lf 3309873) (lf 7969849206241004863510) (lf 3309873) (lf 3309873))) (node (node (lf 10738704524) (lf 8264916049926136627228) (lf 10738704524) (lf 10738704524)) (node (lf 14161584323) (lf 9150593976835685220424) (lf 14161584323) (lf 14161584323)) (node (lf 1099008066820260036) (lf 7305649318299359805448) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 15301927012) (lf 999889284209819684) (lf 15301927012) (lf 15301927012))) (node (node (lf 15369347237) (lf 9150566939844758159404) (lf 15369347237) (lf 15369347237)) (node (lf 48933166948361) (lf 8855473108646722584676) (lf 48933166948361) (lf 48933166948361)) (node (lf 16108085478) (lf 738667307118837772) (lf 16108085478) (lf 16108085478)) (node (lf 9329000502) (lf 972886383511928902) (lf 9329000502) (lf 9329000502))))) (node (node (node (node (lf 1138821) (lf 1080969471201902599) (lf 891817186803892286) (lf 1138821)) (node (lf 11208532105) (lf 1080962874132054068) (lf 11208532105) (lf 11208532105)) (node (lf 99739700883462732043010058) (lf 1130511267736879112) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 679987) (lf 8781397853597086302220) (lf 679987) (lf 679987))) (node (node (lf 42334217805837) (lf 136349911810076) (lf 42334217805837) (lf 42334217805837)) (node (lf 11215908654132681342992) (lf 1026930672914726966) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48933972254741) (lf 1130500274231050272) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293453) (lf 855765297221943316) (lf 3293453) (lf 3293453))) (node (node (lf 46732801187861) (lf 123158724870216) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738356244535) (lf 8855473085556978401338) (lf 35738356244535) (lf 35738356244535)) (node (lf 6376087631) (lf 1130514570432561222) (lf 6376087631) (lf 6376087631)) (node (lf 3342667) (lf 108856349114394) (lf 3342667) (lf 3342667))) (node (node (lf 999903581619609750) (lf 8412724189696705167388) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 117111478853827) (lf 1026932872340865100) (lf 117111478853827) (lf 117111478853827)) (node (lf 1108016365720846502) (lf 999900281473581064) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 1035913685531148316) (lf 8781559997477323096102) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 872488965) (lf 112159515033676) (lf 8191264204709729747014) (lf 872488965)) (node (lf 58827831877675) (lf 900818888634728500) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886871749) (lf 137998104870924) (lf 130305886871749) (lf 130305886871749)) (node (lf 1728691) (lf 7231979437793722482700) (lf 1728691) (lf 1728691))) (node (node (lf 647179) (lf 102266661453876) (lf 647179) (lf 647179)) (node (lf 1466419) (lf 1035947767908483126) (lf 1466419) (lf 1466419)) (node (lf 5973270551) (lf 1130525563267301412) (lf 5973270551) (lf 5973270551)) (node (lf 3326231) (lf 8781505944386189901844) (lf 3326231) (lf 3326231))) (node (node (lf 1237015) (lf 126458065109076) (lf 1237015) (lf 1237015)) (node (lf 105565935583390) (lf 8855392024062220468288) (lf 105565935583390) (lf 105565935583390)) (node (lf 123709958062240) (lf 8190984947447971807240) (lf 123709958062240) (lf 123709958062240)) (node (lf 3252619) (lf 7969849211738563002400) (lf 3252619) (lf 3252619))) (node (node (lf 1008894837821505680) (lf 1026915279751790636) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 7822338331541218279556) (lf 1035944469642133588) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13282196226605860044872) (lf 8191246156226359771144) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 98959670804487) (lf 104460584468522) (lf 98959670804487) (lf 98959670804487)))) (node (node (node (lf 11074183301) (lf 1026943869403299936) (lf 11074183301) (lf 11074183301)) (node (lf 97318390243469) (lf 9150566944242804670516) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989319) (lf 1130525562193559572) (lf 6375989319) (lf 6375989319)) (node (lf 1121531563521802424) (lf 8781325800401094754324) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1187857) (lf 14227767350) (lf 1187857) (lf 1187857)) (node (lf 29140413874196) (lf 1117024657037197366) (lf 29140413874196) (lf 29140413874196)) (node (lf 66526963769417) (lf 138001460477994) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227943) (lf 747680008495218710) (lf 3227943) (lf 3227943))) (node (node (lf 1286173) (lf 15301689444) (lf 1286173) (lf 1286173)) (node (lf 106115624272032) (lf 8265060189303468556360) (lf 106115624272032) (lf 106115624272032)) (node (lf 15504007331) (lf 8191029983444245594120) (lf 15504007331) (lf 15504007331)) (node (lf 12886007872) (lf 792723701350400036) (lf 12886007872) (lf 12886007872))) (node (node (lf 1351717) (lf 900814490588217388) (lf 1351717) (lf 1351717)) (node (lf 4899528773) (lf 1080983764853407834) (lf 4899528773) (lf 4899528773)) (node (lf 1957999) (lf 7010429357724455305228) (lf 1957999) (lf 1957999)) (node (lf 1116991672695062580) (lf 882809992917844030) (lf 1116991672695062580) (lf 1116991672695062580)))) (node (node (node (lf 9740205138888510980100) (lf 131948912394251) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228243495) (lf 1035930175722176566) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 137999446966298) (lf 1728595) (lf 1728595)) (node (lf 3252619) (lf 7969714097152671875092) (lf 3252619) (lf 3252619))) (node (node (lf 11879587985) (lf 12483117114) (lf 11879587985) (lf 11879587985)) (node (lf 136902151184565) (lf 8043699252721969889338) (lf 136902151184565) (lf 136902151184565)) (node (lf 51683154083914) (lf 138002266783818) (lf 51683154083914) (lf 51683154083914)) (node (lf 3309887) (lf 882787997316579350) (lf 3309887) (lf 3309887))) (node (node (lf 2214846491) (lf 8264952078723155656732) (lf 2214846491) (lf 2214846491)) (node (lf 15235342531) (lf 9150611991234194735176) (lf 15235342531) (lf 15235342531)) (node (lf 1099008066820014244) (lf 7010510420318724866056) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 15436177510) (lf 828759099599880230) (lf 15436177510) (lf 15436177510))) (node (node (lf 99517413499013) (lf 9150593961442522431532) (lf 99517413499013) (lf 99517413499013)) (node (lf 7047028745) (lf 9150666049822886068324) (lf 7047028745) (lf 7047028745)) (node (lf 131957436235950) (lf 855760899175301132) (lf 131957436235950) (lf 131957436235950)) (node (lf 900822189115768890) (lf 972888582535184458) (lf 900822189115768890) (lf 900822189115768890)))))))
set_option maxRecDepth 524288 in
private def p36637 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bc33b8c6b18ea1b9c84e82492243171463b511f8122024c642400f851619940078344a23b025c0b890caa2371d0435b400f8cce099c3d580cf02fa06740cc81950d8e024c13e800f196a319c6408c99197e03bc23190fd2233025c0af81610162016462a400f8f561b1c13e8093032a06640ce817d001e327c6368cf508c6445c88c8c18a1fb01ac87e5119844a33b288bc06b008603a4880c07b21a70324861d0d30d15003e3d5828b001e1b1c0e4827d012606540cc819d02fa01d433286630c6a18b412880f3067a08641a3829f0b3a1bbc84e86770dce09242e28c7700d643ca363c195033206740be8cdb190a31ac6738c9d04ee0244035846301de032435186770dde09dc332833d068e0a943038ce8847b1cec363400f8072008c333828b012e099c3d586650cc6085419e90c3068a0d1c05a80b102fa06740cc81950866057c2188365044a184c007823d18da319c6318c7718f209442e284fb13e508f603590f30b8a08f450785e5141108f62e2845d0cc608f41288c81197e330427d860717bd08f664f8c87183233d4074823c801f003c63550f384fa024c6798cbd1952349c12880ef08c64362007cc9d19b632146738ce501de09dc048810908c613ec00750dd8cca44023d5c7ab19f21994879833c8f5743743d5866722230a4c13350dda1ba05f488887ab19d6024c12f8cf904e2067469790c9033231f40358195195e03bc06486a30cee1bbc127829f0cca43861a3833ca1bb199486e828b06894376870815f2186341c86e8caf06ae06f286ed1110f56097c67c8ceb19b201b41388093049e199486e833d068e434288ac187028543868709117222a30ba88bd1110f5633ac878828b19b2097c67c82710126199419e834708d144561158d06a2271d0436d511198a21eac8869105195e038c047866719d609ac888819d033234bc63e8c9702c601ac86490dd21f6032413c821b19b144463d5910d050e19948798340a21f1d0c361510d8cce09a2885c7410e194426229806f0316032435186770e42144423a510781921a0e361867b8e861a92007c1590d861b1c33d86830d4a1c74064800f083d44160ca8665050e0d641a047ab8f56341a11ec10900d6024c332866321f6032411d823d02ae2c3c36085130cee440e36681a6a1f7042487d4c6198c2058c04b8c50a1f30d1414383648f57199487c90ff0f5633e4880c355067943fe332819506ae0d023d5cceb0f560944661825318a2016c04b90f9195e08ac61790ff02be430c05850ff80d203bc86e8271012643c40ce81991a5e31f464b90c921fb042406490fb8d461a9433b867b0d9a1b0c0d3851102b143e63d58ceb0126199406880d504de0a2c1438cd919f209441298cc318a2016c058815f067a0d1c1ab8caf08d208ac61750f582160512234c0ef21ba01b40d286cd0da21b4c33b867f0d061a8c34786f50192020c23482a4a1d31aec39d86e0a1c7050c03d90cf8d6e1d0434550cd8d9e1ac63a186b08f57199487487ab219e0cf23d5c6630f5a1eac8718ceb019e06740cc81951a5e31f464b8109219a43d2867c665068a0d1c67586630cca43a44e689f304861eb43d590e30126433a874d0e919d5433e068828719f2433c65783571a0d43de27d90f59a5642742628d24a1e70d5468350e9812643941a390e921c619941a2826f05160a1c66c8cf900da4342878c665068943be04c8430a1db1a1c37150eb8a961722874c19d0a3a34ba873c6e301921a1c35550e58cca0cf2871d0dd21c332bc68390df8cca0d5c19e50dd82fe325a86dc1cb0415436614f90d78192435637790d38e821a8a868c66301e60a7c37786770d4603242288453218d433e33180ef053e1bbc37a86770d061a8c36980c9219234bc294852f0352318464b50cd992e32bc63090c90122199433184fb13e6273412181590d8619ec35280f1019131860af816102c6318462890cb80b202c2864c66308be116c863cd25213a34aa862c66501ae03641a250c38cca033c860c0d1068942fe26b88a8867f07ec84d433d867e036c19e50bd8b76194285dc647075212ca0edc1d903b61902781cf031dba1614780465b8c860c0c32d46598c86139c32c50b98902128a85bc3cd098d42d6321865aa167075401d50b183460d32857c6430cb142b60dc85448633199418c42ad85760ab406e40ab815606dc0bb50ab8c6a189c33550a98bae0ed422350a786520bda852c4cf2147120425050a1804200dc1df509f86f610a284ec09906f610c284dc64905fa0ba25d0cba1213616a42da8ba8a1372eb42d58ba697432e8c5d085af1739426684883e91b79425e36d90958e821bba18dc6650635424e0678526a1230fec1f38dc0a11f01c407d808aa11b1cec35d41d7859a0ba20eac1d503ae1902845c07707a542261738132a10f184430c908585120372841c1970a4d197e325865e88f3114423c508181f601c4204808a838b042c09a41c1838a033c0e0466189d2198283fc6430cc141f607f82bca0f71c3483cc7410e4141de14485fe885302642145075984a13ec61450738c9207ec2bf5071840607cc01d506f8c6e18a4335506d883213fa835c6370c5241a62ed866a8a0710642815067891e124401d506585920c7c1874f93a05e40742c58f92a0c71444830c48709fd417e26a84d71539417623784731735) (ReplayFast.packedGroup 6 0x273e64586671382099c10e8c88938319944e089ce96ab01b486d8c84941f275c5764a03854e45fc64342a784760a9c332833d06aa3222153d199054e275c15789c1865e27024ebc32f06462a52153d1a5052634441a586350c4a089c33385791406088431689d716a60ac41538b590b52468c5aa4a03855e0c0c15b8a0f140616d450851a5a332469415791a7138146968cc91a5152a469e1978cfaa34b46641918cfaa34717f42cf51a195da467e1948a80a33b06e41b0423b847646628cdc2a50c0617da8ccc66511fd465e28b8672943b33ec10e82211972094467742cb9a1a1174689423b859608ea189c04500fd0b2e19788e884770c4418982cb05920b0c11d8a1d181e3224116822b190e09446404a1d991601a40498665232628741a0817d033206740ca8c63192631fc07481430d761cec354919588aa032250ecc8905fa28728c9c28f050e03028c8c28f0689463e164832f0621447607b911ca31b0b0c188518b990a171464851898906188283ad075181d461e333917aa30b18d431691838b4618028c0c27104e633128bfc2930cce03048bec28f22f718642fe517988be116c0a9517781ea4552865c0cf01a6432a8b9c073033205128b6c293018145a61ab80fb0379459e3a086e6998333048b68c3ea2c3198c672909d19c5451639f86de9983095c1298cb294d31b44504c73f0d1d1ce603691688cff198c22e846102a7334c84e8cd081830304007815319a61eac39c913d0cc64274668846118d201ac07982770cca0cf41a39167198a024c33bc0c90d4619dc30486ef0549030633f81530f561ce400786670c6a18b406086130b3e28248ba8d289413077c3328663213a45846608a0903ea182458f8a6919c30b0c16d4cc18cc642748b089670c0e454c11f8ce8818319fc0a98739001e1eac33386350c5a184c2cf80c11982181c2c282671966451450440c18c6a18943338579046645dc8b982670182181c2f08ce904a22822060c0990182094412b8ce3187e33a42c580f500a22fdc05a8569088233828b9c66722c645cc1338a08a2ef01c4331909d1a5245cc303858501822fdc886856901ea014468c8405011545ce1288ce48cff199419e867f02a6003c3d586630c6a18b4672909d0b4e3314331909d19c6162c4b25171898a339a33fc1530cfe33fc007867f0f561ce4665862d0c6a198c84e85a70cce185467e858b0c12300233fc09302a644f439c800f0f56199c33186350c5a0d5c309859f22e645c48b79179030234a4077867f213a118469151738cc6334c66b909d0c0e33442c18c00a2cb03bc0758c1082a71ce400787ab22ca054c8bb85c522e603bc872835722f145ce3d591770b8a45cc0a9916508ba025439c8277001e19fc0c0818722f645e41ab86670c6a18b4309859f22fa0a6c6008585192945f65aa85e516ad45ee0e5866504921b9c33b86ef21c20a7a8bcc6670c6a18b4309859f22de32b233fc06d04ee199406486a30d4e19dc33f86ef0dbe451c19e83470bca0a928bbc7ab0e72459400786670c6a18b4309859f19d245d6303858512cd45ce8b287ab227a1ce40078c6b0b8a45c633386350c5a184c2cf8c7b22df181c2c28c0082a732243d58cdd0b8a459422e80950e7209dc333861501e618240a9516d84a230ea8b5c053211d45a6020807aa2cf061c64151658f56003c39c8cc50b8a199c3098cd70c0e25aa65ac6651969458e669858b1a3d1a663a18698a1af435c15051618b1616146914153839601b4332866317be054c33b86ef21c20a928afc663190632442c5909d191d054e35186e70192054c126515d80b602c28adc7430dd144ae89586dea2b306e41b2515780da451a8a2c665228a3002504ca090bc603028aac09700a202c28a9c6650bc62c72891c05100a605e2343c6db0dc619dc343868b0e26448a8a8c6a70191453e06486a30d4e19dc33f868b0e22448e891807ea29b03241e786a722971cfc38851498dc61cbc38950df9956437c68151478396083289ec199227701cc0a54739a27a1ce460c80e92276327a39cc00f0f5633b46638cdb039644e4140806d0cce199431a862d0456184c2cf8cf704ce161410686df0cfe1ce43028a0b0be6451611f8b1ea28703c464f513f898a33c289ec7ab2272003c663828100da44f40be8c8701220324353867f0dbe33dc2c2820d0396336a89ec00f198e1eac89f8cdb03960a04036913d190e44e4140806d0dbe19fc35380c903161b1c67a51418b160f3a89fc091190d44ee332913b067944f6106858519ed44ee1ab8ceca273198c22e846119e64274678512f81ba00bc0a350f38b8a0db427d84248d8f198c296400f8cca0a2c007817d0689030650585ed141d003e3d586c7001e0a2c33280c1196b06541a240c18cca44bc13e80930516199410e8225067a0d141a3819d0332030465a800d187230d461d9117181132d664f8cb51832445c636400d8126094c072800c8183198c060845d08c611848799137a13a3482363c28b0f5619943638344a26b01ec002814285470a8c064513381420a7c898c699224f1d0c378400f801e08743329127032a44be1b2833ca25344a4064512d8e7e1ae25abcb590bda2d5a895c73f0d4d44a6354908d0285449e14590f085471aac15191258d0e1bda891c009079d003613b8663053e4364377800d00d6)) (q (ReplayFast.packedGroup 6 0x17b43008d2e98a301a4546c6bd235d1bee1858ce68d770bd413f817d00d2065c35d91ae8dc3093c12346bb8d761cec37091348def324c0cb8c7e8deb0bd428e91ce8797083c06d86631906326c65a8197199a33541e585e709f6334c84e84c519a1179e19491ce87970f2c66244678cc61994546832f15c90f2e1078c9b032e335406d8cb5199a320c331866506160f2c28e8ae48797036c1078c9b196a333413d83cb19b217f4301819719aa45e40d78467198e11a61ad8cca88cf320c048817d019e034c03480eb0546093c1298251187a457465843cb841e326c0cb8cd501b632d43368ccc841f083c1e5846708d2437466544698796036c333917b0181119e0ce80e900d21bec23386d10da61cfc39d868f0dbe1aa437a807b01d2035c034808307ba11a466d8cf504f2451c262858107b233c2234c03f000e000c01e80e902fa036c03482730dee0a94064820d02be180c2f385fd08d11bde0be80cf01b6034c139829f054a0324106824f0c06179c05885fd18a1119e0be80e9034a06ac37d819d00d243ec0488c570de61bdc28b873f0e5e33d434786ab04e6020c23380c8a1f7145c649508980be422262bc15f033a05840b1851719ea313462f8273053e310e12790ca8df70674074817d21ba340c37d8cb70d6e1a3c39f86d10a6a06aa37dcc89012203a40be80691886337487d827923291ade03491f68797083c074817d00d20f2c37d91f118ae322c6778109235e469c35b815f02c61d049018c450d1601f48d180431971315e0be83cb0df603a48e946fb8796083c0be8069190633348d786b90e7e1bec662827b0cff0c2c19a43cb834204fc0cf820f01d201a433283cb19063334179920b187a47fc0af816118ae432c662830b241e19fc477520f99063334662830b18ae332c333866506c2099c17382dd1445483650486f2a3ff320c074817d23fd482e64180e902fa058c8ffcccf0616331233fc09102fa036c8d18cc5196209ec18581c9199e058462b90cb049e0acc12385fd0dd233643a1867f2375333e084809123f2055a1e5c1a101d205f406b806905ea322c67d920501220424667815f23fe06941b086d10da61cfc39d8cdf0cfa1a3c35482790192482c03e801b07ba0f2c1b383d31a15482e02182271971333e17a8c8b01224814074813f02fa033c06980692406481c01e803f008601146228cb91a1202c405991a3049e11048e48d0d04e6114486c420f81d204fc0be80cf01a601a43328347041e0cf466782f5191602448ff9203240a481c01e803f008601146228cb91a1202cc8d184412392343413984512413434c04152079916042404881a1027e067c07480d701a601a4331807d0d161d0433a801b06ce10c42928d0d0a8a0dac1b68d091a16100c1e952058396337a8ffc665067a0bd4074817d02be47fc0d386d10e7e1a3c8fe920387ba035c1f583f31a163424900c37307a547fe0d08665067a04fc0cf866323e547f607491fb80d2020a8fcc6630d861d0c36791f5834e47ce2978524999f0d1c332820f067a0ca4666420f81d205f40348ccf041e320c04891af0d6e1aec3a0873b0d161aa48f980c923ea32c48fbc04300f547d6074806900f600fc61e91a32302331a8f9c0db0cc618d4316867f22f2336466a8601033a33348e782a70836334c84e85a2a3e303a413990e2a3df180467c4ccf999e083e034817d23de46bc35b87410d161aec39d86e101d205f406d806921c601ec13c8281000e083c2c0860119d547be074817d21c609e46424ccf834205dc0af80e902fa034c03486631906024408491af0d6e1aec35c87410e761cfc34586a90d8a055c0ac91ef19a64274216844119a2333c189c3eb062547be048817d09f633540ce8ccd054e0c8420d80c8a3db01a488051eb84f609c467751e981b6116422e8d211a5e479e2cc8600a3cb171469351798cc645e28f1c28319d547861a482a4997b198c65e909d098a32ea8efc4c522c147763318d0d138342744e051dba22e32ca8ecccc3043a341a8ebc3e5079d475629a847aa3a709fc8715135a1b63272871c069226a1cbc371820b002a001c871513580d21a4c35e9134a1d343a40a151d188c64322895d12b0421473e3318665064629e28e6cca9213a329a8e5c66308b6117c63b909d18e9472667782f518d919ee00d80c90cf619e28e3c10b238547161448600a383470464b51c380e6066c0a351c1861633aa8dfc43119e51b260c480910d911c1e39f8706a37b042c8b947158e021c52364c33502ae1bfc39786c8a3771a940644683861603243418156a0f3032423d90790d4546e61448610a36f336c1858cee9887057c0b191a3188546d653481a4a3670cbc56c4c598616055a62ac03f0082315461991a318b146c6504869aa35f04240a151ad8616091a5cecbd308322e728d5c093048d46a6191834aa34f01a40748181034a050c8d2d12d0da11bb639587010d411a7e376872f0d3d468e04b80f904be45728cfc8d11282047c44d50c398f219b463e50958192430c03e4a038d5603224ebc2c305b9273e2188d0c9383131468546e78c12344a153c3470cca0a9a11dca030cca322c11d8347054f275c8cf423b8476280c64589c1054e321c13a8667141e0d74642911f139e099c641822b0396303c12480eb0dce425414f4a0f8cca283a8ccc6091645) (q (ReplayFast.packedGroup 6 0x447c06980690cc6010c0e4801b04920d9c2e289ce82ab003406d8c9f0bfa003c0aa85eb06921b9a2f5cc9f001a036c2fe800f03420d840aa8a1d1382447c0be806921a2447c0be80690bd6436250ec0db0bfa1b9c14d8a0f01b617f400685e319d609448ec41558342003406d8c9f0bfa003c1b086630cca450450e8b4915de2d6411f8ceb190a337c336815502a20cbc673819b234e31aa50ec349143a337a8a0c00d01b6327c2fe800f138206841b0817d00d2450488f866505462bbc5ac85ef2382344a8a0c3491a26115c88f817d00d2435a89bcd0f033631c287dc6a30191271e4e3832f136d34761a4830b138d327e3338618938347ac13a8cde8423032486b86a30e821bbc8f08cdf04a232e2006c00d0326347464d80e91906024464f817d00d2084466a917901921a8c3a0872101b627042fe860319ae439629a83ff08f5347664f80db138218042c0800d032608440348d1d192632ac04880e921ca439e06d86010cc618d431685a3213a114469350e582fa0324353873f0dbe451c6734d1d993e036c4e086010b0200340c9817d00d2347463f80e908aa435688f8c85212f072c1e54d1d993e036c4e086010b0200340c9817d00d2198c0488d1d212e03b41e5845b08be473284bc1cb193934760488c9f01b62704300858102fa01a431a862d01d2168c1e48d1d000e072c8b0845b2201347622a83ca996b03241a490d5054932c61858b0a993f00340cc8c9f04fe32c264fc00d0332333413d8cc4938300340cc89c118af315c14082831999315e66c827f1a252706076800d0326066410889c119b232bc6898d2f19d6325c048817d00d2432406486a50e861ba436180cf01a6198c18581cb048e093c630815b09f634ac84e842d0862349421983751a3a0f9488449c181da00340cc82110cc6270466a8d0f1926339c1858c5708ba1184639d1371a4d315e67381cb192602440be80d300d2198c06486a50d4e1d0c39f86e90e2209342e28d27213a10c4690836706ea162c5aad1d71a35270623180ed02fa034c0348663138208ec88f8c85231603242e2909d08621a9c8af8c8f06ce0dd439f8c8d0e22475a4e0c9c1001a06643368cde938303b40698663001a06640c9846302fa01a404880c90d4a1d0c38c89c108620d9c84e86a70e7e1c445aa8c9b194e0fac8a04b55801a034c331819908c605f4034809101921a943a18719138210b4219909d0d461d04390866d1a1614d41f584749383024423186630cca19b468684fb0b8a2c3c21286f7861a1aea178c2f10c41083e3318665041e328a37ac5c5161d083e654830b0b8a13ec587400d801a083c63543cba1ce0832107c00d042231e48e58c69041e318c048817d01b601a413c83cb18fa18042c0820d0dc61cbc35580ed01910f2e0068c6904f2084463c91cb18c602440be80db00d2198c33283cb18ee13ec2e28b0f0cda0c346388cb518ca03a406486a50e861c6421286bb86de0dc431043cb841e318c048817d01a601a4331909d085a10c463a8433006e00941b383750b1631cc02283e5079e1c3438787110e821d0c39f87030cf21a9c1ca801b0192126408380e901c2314c6328c3502e204d2108c00d033631a41078c6301220674638827f032e3194074862d02fa036c03486630c6a084463e86010b0208342d186e3213a1cbc63b86ab08a20322108c20f18c6024413f80e902fa01a410886e30e5e1aac22b80c8842309fc106858518f5083e0e58c6a801b083c1e586f5001a0bd437b82110d760bd418e813f033e270417a8b5498a319b46754b558cc6145c28e846703662aea5a3c2f523a52a36331845d08c247324e0c31d0cca067c6818cf506b61bec5384211841e0f2c37a800d05ea1bdc03480eb0422270435dc2f50d761bda4e0c09104fe198c3328ce7061629e462b8a80842301a413f82f501d608444e089d38cda4702108c0db0c0217f42c08603212e084237bc27f0dee2d54371872f0d561a4c0be8069192a03b422a83ff0192000c03f49c18cc6199428e8a78801b327c645820f19460f2c902813f01b6473c62886f500d22a3467d800d1382344c4e991c901d643924e9c0db0bfa180433186350c5a19942d1909d1a1a13ec5728b470562274c11f8cde9383322c33189c11a1a13ec5a385c519bd00366458091240a05f406780d300d206bc1ad91c901d609cc8728d1308c643641278cdf001a0944622915d1971439613980db0c0217f42c08603041a425e84b82a4993f036c10786f5079632d48728c9f04f2327264fc0db00d232841aa8c9f01d643ec65786010bfa160430182a50de61cfc36f9147193943ee2ef80c08deb083c06d86f5239e43ec6458cb518fd473e0cb819d194543ee06d820f0dea31441a383cb21ca32c49028109012205f406d80d700d2198c076845501921a8c35286a70e821d0c39f868b0cf21b0c38c86df041a16043008d130b16342c84e8d0d09f605640af90fb06ce00241ea913587ba01fa87dc0cf01a601a400d841f007a00fc21980b31889270633189c0951b48140be806919622a341054cb184f2337a546c6e30e5e2a32628cd0f196a32aa37ac3cb041e0a9c37a86f70d76314262bc17d01b6198c62b82110dc61cbc35580c9083617bc6938d2f213a461262bc0db18ad314617a827f02fa036c0348c510e5e1b8c1088c578b02) (ReplayFast.packedGroup 6 0x34220a6c715029a17ac0d08193139f065463d89ce8bd717ac0ce8c3a988f09f467b4c3b8bd606640aa90dd18de131468145eb82be1c54229837102aa447c0be806919be344c651827d02c2058c0648c5b188a1a948d190cb0e8632e412786790dd217aa38ac45306e20554006911f02fa01a454680c90d4a1d0c36186e918aa30ec0c9819719661c54623815719ee00540838109048e314c127821b223a319c12a8c34988f065c0c98c469967447c623815d0212430a623c30b19ed1c560af800d223e114c0be806906e22a340648c551876065c0c986a50e861ba4361815502a233dc38a8c47043632cc65f824f048e32f40e48c66997f033c06986630cce02c405b802500ba10c42234cb3a27e131461a4c478136059489f84c518a51c560be800d223e05542298371151a01a40648c551876064c0cb8cf70e2a1a943a186e901a6198c333821b196645748b8915f197a093c8658c47229e112a65ed11f048e092c0e48cc3197e171465e4cb3807e45e262ac37101a6198c89c843106260dd46464c3ba23e114c0be806906e22a3406486a70e7e1ae435187410d9a30ec62a8ceb193a432464cc66d19cd315661d800d223e114c0be806906e22a3406486a50e861ba436181550616055c00a8247049e3412621c433085930ee61d911f08a605f40348371151a032435287430dd21b0c621830b02ba0054123824f07d64462621c15f223e114c0be806906e22a3406486a30e821a2c0aa8c9d07d6058c61f91a31966010c03e4c3b82be447c229817d00d20dc454680c90d4a1d0c3748155052605448a08c9922f2001c0218c55196630ec6218246a2f3447c229817d00d20dc454680c90d461d0434583eb00f945c66358c3518ce432c370c1c90dc132660b18c9d1932072412a8246a2bf033c0698663085a02cc62584fb189945761b88a8d08a6447c0be806100b21c54623514f86ea10c28a0c21b0019341688c83ed0442341288cc00d223e114c0be806906e22a3406486a50e861b0c35187410d160554067821b00fe001401f804302ae326488c8c3a8e2b01a438a513f98f2317c626810902ca055a89cc23b2316325a212c5c5084943de1848620a19332140be80692191434664e8c8502fa01a461f81630cda339c864c19b18d646bc667831f034933de8b88c6a951b09ec8f1471581920c4e35187410d1601a4189437188a6036c2fe86030c02160488f817d01a601a433183710e2a33a413d83eb0192329435384770e7e10cc388842d079e0db4694471586e2036c300858101a601a433183ed19ee1c5454683cf098a0d9c1b6843118ee064c6544a8da23e05f4388873f0d4e032413d8c9d03261314635471580d2034c0be911f01b618042c0837107da32942fe8603151a065c38a8ce6951b33dc03480d302fa447c06d86010b020dc41f68ca50bfa180c64e871584f611ec064852f0d5a1c545464cf780d2034c0be911f01b618042c0837107da32942fe86030cc633dc23d852f151a1c4439f86a7019209ec2928ce6951b01a433183cf06da14945464cf780d2034c0be911f01b618042c0837107da32942fe860323a9329633187250e561cfc38087110d5a0f3c064836706da09ec5aac43119c91c3629a907886e31c346888199033a0dc2386c70d139e2d54651819318f713146384b5582aa43740ca8ca0939f473c687819519551c361f680db0bfa180c300858100d2198c4e7850f033a44dc5aa83cf0e1a31b63a0872123e611ea5aac0090032481a4e7c155139e343c5a4d0dd1a05273e1f680db0bfa180c300858100d2273c0cc84c51691273e06986630a6a11ec392873f0e220f3c1b3836d139d2d260d08155033e437463741d194121c920aac00d01b605540e88cef033206740078c6d19ea479c89f41d182aa036c33381d1227245ec67c41d1801a055466d827b190e0c2c88f817d01b601a4331866501921a943a186e9169233c484e8cf323ce33e42e28b0f039f093427e81d1039e188220ec27b0616005c00c815d083a09325a4d11f02aa336c13d817d00d20324353873f0e22034c3318cf707da2d241e7836706da46fa5a4c0db0b02160c8f7415581b6199c8bd815486e334b42628c7a86df0fb4034914e82ab0554006911f02fa01a400789c106de0dc4006800f1382055488f817d00d219946528a1d01922d243538c7f193a0d8439f830b15da1c442e28b54943b117450e4b49832e0554006800f13820dc4652911f02fa01a406486a30e821bbc3368ce71a0608745a48cbe994b003488f817d00d232bc67581971a5e432406486a30e821bbc8ec8b4984a20a7a1b8c00d001e27040aa911f02fa01a433183711692325c65791c10326065c63e8d2f0212432406486a50e861b0c87b815c969301a40068155001e27041b8911f02fa0a9c5a485c5143a0324353873f0e222d5650e80d300d2198c33685ed151a065c654909d0862329c1b38375079e0f946524a8d81a601a43318d27213a10c4690836706ea2d5250ec663151a118c50e42f385e618825a4d11f02fa327464284570326065c0648c6b19ce1a943a186c323be042427d85c102ba0c242608620943b11840cb8c728dcf42746934371a23e05f41b7d1cf1946322c6898cdf1a1e064c22a8c710192042435287430d861c648ee85c509f610941b7815d06e20c3431045eb99be)))) (q (q (ReplayFast.packedGroup 6 0x1c6417991e70cc60bcc84e871502aa3144084815d06160c3468686bb0849055663e81551a250bce63a8ce31a160556084830b02b9020e125813f001a447c0be80db00d2198c3328371033a066c546808302aa273c84e82f30b861b0c3a186a501923154165830b161e333c2f78cae8b8705640ad8109061631c2179c0db001a04fc0ce8a8d223e05f403482f3188e03220aac08306e20674125813f0cc619940af8c3b02aa1b8484e82cb06162c3c2f785c28dc3115c692415582be30ec04180db001a04fc1b8819d151a066c1258155223e05f406780690cc6032435186a50e821d0c34586c30dd21c6450e86e1213a3144084815d06163434901842518b7002403e4c5198e231dc20e84248dc3342c18586e09877020c06d800d027e0dc40ce8a8d03360bcc61d408381b6003409f8371033a2a348f38ce3139e342c185808286e30034628837101b604fc54687ab04fa055486e8cdc98a30dc40068155027e1b9c125911f02fa01a40648c5121ba1eac62d8cdd0cc6427488f817d00d2032435287430e321a8c3a0868b049631742128cfe98bb035c0348367001244d41e94c5b827e33f2628c6a50e861c6437486c3223e05f43318c5102b6056400b87150616342c689909d084a3432628c17d019e034c331815f0e2a28746288d0b194642740b081631a1a316c62285c500b2108c21980b298a3198c332830b0dc22c3c84e866d23c928766578d1318c20c2c127815d002a091a38accdf0d1f31446734371801a04fc373911f02fa036c03483710d1e1cac0cc8701151a1ab635680c8849704fc0aa800d223e05f406d80690cc6092c0ca8197029e2a340a686e701921a943a186e90e2a287484e8c49039e31663368d26839f0c2c2e281ce98a731e427d8c76989334bc27d85ea943b088467e4715801a447c06d813f04960654546817d00d2065c37380c90d461d0439080d30cc617f48f386031a4634841ff84fb08ee310c68f424b827e00340be80db0cc61c540ce819b04962a346248c53139e42748f382cb061631546678a1c98ab31f422e8c76939f066c0ce813f223e05f465391f9139d314e67191e705e52a36546827b04fa342c8f38d12951b337c67191e71519312612587150336067409f800d223e05f406d80690cc6032435287430d861ba44e7909d23ce311c6248157002a0424126912118f9312638a824b188e1a8c3a086cd033a05f4331830b23ea328a623c6a70e7e1ae435187410d9a067466f90c91939273e63a8ce31a16042462c424b82a2092c0638083139d287650e8cae939f04fc22b85c388a217aa179d16108ba33aa041c13f02aa003488f80db00d2479c6918ce307fe1b84375873f0105092e38a819b033a273c12582a7951a32f2125c715033a066c4e7815102be04fc0aa911f02fa033c06980690cc6032435186a50d4e1d043a1873f0d161b3436186e90e321ae461d86e1213a0a9c65791cf195210742e28421049610cc04f824f016e30e2153c15102be066c0ce813f02aa447c0be80690cc605840b18c47235e121c292852f0356312415385c30b8a0bcc68642a7a23e01a412682a7000e480c03e4c499a2617ac15385c705e5311e6298c35234645c2370c15f194e05840b18c5d1892468c86586e1197530ee88f817d00d20324353873f0d721a8c3a086cd02aa337c64e8c6b19d643448d191da939f057c09f8155001a447c0be80db23ce329c63a8ce31a16058c13d8c492346445c65d4715827e003488f817d00d219940a686e70e2a067c34787ab04fa032435187410d9a273c61d8c67195530ee4e7800d027e053438a819f0d1e1eac13e86e7223e05f433184fb1876427465490fd18ed30ee09f911f02fa329c87e8c74939f003488f813f0dce05f4034814d0e2a067c34787ab04fa032435287430dd2198c0af81510a3a30ec690468f82aa00340cf90dd027e036c8f38cfc81071a3c0414715801a04fc373814d223e05f403486630332053c185827b0192273c35186a50e821d0c39086c30dd20dc40ab8015049a1c546908d2f213a479238ac13f0e291b9e06d8663188e474469091e90dcd311e8f384551a41273e0af813f029a06640a7827b0616447c0be80690cc6032435186a50e821d0c39086e906e2273c6908d2f187732ac84e816102c6349c62f8c4d0b8a432c127824a939f053c38ac4fb0cda17ae33190c686e304fc00680db0bfa479c3018d21194e4394691414f8cc6342c687909d09f634320a6d16109f6339a09fd11f02fa01a41b88453027e325c6428c5504fa032209fc71506e2198c33289cf029a053c587813f033a337c6898c3b0b8a343209fc663139e0534332814f161e04fc1b883c90c6a18b40cf87ab0bda1674586414f939e053409f871502fa053c2f5819d239e333c63845eb939e04fc2298371223e05f403485eb188e03222f5c14f139e31ea0a7c9cf029e17aa4e7c13f0e2a06844e7414d829a04fc38a845306e2447c0be806919420324623819d197b337c13e8d12988f067c62387aa99431c540be86630d461d043668c7b23ea473a63dc6a30e821b3409f815502fa19940cf90dd1942319e87081a4827f1c542298371223e05f4034813f033244dc66f8d1304fa032435287430e3230ec8798d0c9877447c229817d00d21c541b88d1319be09f406480d30cc60c4e218831306ea) (ReplayFast.packedGroup 6 0x33f46864c73a25603220aac155001a0a1c8784c478e1e1b9e3a1871882ab073c0aa4371813210b20aac027012201a433186e7189e05546878ccd1a16062c03b909d1a1a31cc62b85c701921a8c35287410e861a2c38c909706ce006462383dd06e131ce14486010b02344466f83ff04f24312627c66308aa114463941558dce313c62b8cb302aa346a1eac0ff01b90556331909d0122062403480c90d4a1d0c38c80271a0a0f54347907b0312024401386a50e861b0c185815d020601dc006814702a90f561ee807701220624034836700320dc61b883d49a0b198c84e86a50e861c643618189004e024468b868f0616056c0af907b001a32c468380ff1a11313e0c4809100d2198c5a482890bfa180403b909d0c0616048618c4f19aa335c66283ff04f6032468286a2989f06240138091001a01a4331866504fe032435287430e3243141ff8d2919d2107c21b830b189e201407c80dca18b01a406486a30e821a2c03f80070795430e0c4809100d2005c8618cd519ae0ffc66290c504f60322862c0270122003435186a50e821d0c39086c308f647540ac852f1936057c07f81bea18700640c4809100d209fc1e55097884a337a83dc42518b1346e66a866d19b1345e35187410d16311a684c35b037932ce690866d1a491b9e013809100d2198c31a862d0792114c1f58b4918ae169c3738d0f199a171c0c58d088dcf0f245a48c5708a6009c048800d00d2198c0c480c90d4a1d0c36186e7013210c40168037028e32ca373c6a70e7e1c4435287430e320f2422980270122345c2e186e722c6162c2128cc48dcf1a9c39f871108a6345c2e186e719b1345e1b68d138106349a658c541004e198c3328d2f195e33ac29a8cb09a13162c0648bd90d46178c682c7410e42145c23d4cfd8312009c048801706da057467bc30b19c9333e332817f068a328a65ec66321dd32ee2878672964732842f28b22994319948a98b1e98f70bd463cc5c5150131c603a828501b92d2631a862d1691319e1f984748e2b0264331843106ea00b42168667050a1c5406e4c61851a479a62ec34915d93156331800d0a5214bc1468c5498b70a1462ad1e70bfa180c23d83ff1a4531460348370988f01a462d4c3b8a5e11ea5aac28d22f52d261449182804f073c0134b1d85ea438a4e7c27504fe331a0e7c663001a14b2013c663004e14740e7909d1a422d24076842f1a1e273c0bf90de939f34bc4e7827d08c2024403481cb0b160f2a217c0ed012206241858663213a2c746978d2108c209f403480c90d461d04353873f0e221a943a186e90e4210bc2e185831a5910be13e80990cc60d9c00c842f049a10cc2f18476969314746734b1d8cc642741f58d20839f03b40e74a1d8b062c72125c58b1639073e28e8d27039e092c68749cf99aa2d24007424b804e1474060800d0cca0a1c1258340839f009c28e8d2f08ba024403481890506032435287430dd2073c67348078b82188238ac0f9089d1b9e2c38d308b8f1eac68942f1807e0292041c66d1a55009e3318083004e026484e842d08623484219836706ea346c02283e5012201a4076845305e209bc1478d0f03124252178c45301da17f430086030b0211dc83d85c2827f03ac22c836e804f020c69384fd004e024403480ed08a204fc137828d051e33546878ce70396062406486a50d4e1d0c39f86e90dbe093486d85c705e104fe041800d0cca339c3738189027d1b9e0418d27001a199435d813e89f31144034836d09f11aee300858108a203b4048806904f6032435286a70e861cfc36186e90e221b7c20e85c31a42479c8a38cd48b8701a427cc3eb079d092e1aa8d028107170c147826f01aa13ec3318083029e343421684330495020e2e1828d04de035427c84fb0316009c048866301061aec84e842d086210cc1ba86e70b0217dc301818b012201a407684550496032468b86a307e61d0437dc72108ed1b9e0c5809100d203b422a824b212e334235dc06919a603b422a81cb01920f2c35286a70e861cfc37486df049a082c2a882f08107170c06c80828b87003433186670b8617f401386bb09f600343328d0d0682327c88286e70a8232a429a88068dcf431415646bb801a198c33386bb0b8702642168431005a170a35dc6e704f61aec27d818b012201a462980ed08aa032435186a70e821cfc39086df0bfa1804301858105e6347c8f38cd305ea072c10946e789f6198c67280830dc3026401684308d7701cc00686630cce020c13d86bb013210b421885c381ba0dd42e1844e8d7713ec0c5809100d203b422a80c90d461a9c3a0873f0e421b7c2fe86010c0616041798d1f23ce451c66942f388aa03b41f5851108f5020e27d808322c1009e01382f3051e1bec68742f3801a199437d813f868a343a013c0270122198c1798099085a10cc35d826f051e04fc0a746bb8cce0bcc04c8663085a10c41ba844f005a003406e85c381f2461a179c02709f6003433291911a19009e27d866306160bcc013802d16a90bce18582f302990dc62c083ca85e70c2c041c4fb001a198c3338ce5013210b4218843306ea113c041824b812204fe07683eb2211020e137827501ba03e466d400d81da003406d8663027e020c647909d23ce44e2041c13f001a447c0be80db00d2092c0418193032a065c54686e701921a943a186c30dd2)) (q (ReplayFast.packedGroup 6 0x343318667182e337c6728cc518d601c407e82f501ba025c3fb87ed0dbf112c20c87e88db70aac06e46bb8b8a2c8a35ac0f107951a9e0788ca88bd700340788c1086670ccc13d827919990cce1998cde85e700341539075045a33fc0e7c4fb1a0501fe27d82a6801f1cec35a400d801e464c332800d068a003a013c2870689003e0078c8b004e01fc03a8663213a003c64781cf05e5119e304847685e7003c006866318c613142968c92839f003465e8037028d01fe0e78027139e198c84e800f00d232f41ba8c8d190e323c6418c85008a0f94075807f0d161d0436d82f3228d009e01384668bcf0d240d24431886231f22e1ccf319b6171467c4027839e1bdc0e789cf001e00343318c91190614b40078c850396025464380eb0662324c22a8026883b47ac4e08cda839f003c645800d0cc614b40e7841c88cf003c89c44318b8a31aa217cceb0b16331220ec00f192e19b464941cf801e322c0e7800f084610bc144841d0bf910be14485fd039e00345a48077055a0a9a211c6630cce025c04c8c37089613e4648441d801a0ae4638433384fe3312179c5871929073e0078c8b001e073c1798c61191d0bce14480ed0c02160420e827b001e08ec03486630cce19945a4909d05e6025c6418c910896114420c880306664352179c66301da2d2484e8077039e0a242fe86010b02107413d8093001e003403486c701ba0cc462780ff01921a8c3a0872105e6334c69483ff21890bce30180ed001e08ec20c847908ee0ffc69685351959073e14480ed0bfa180c20e827b0126003c0348453039e0cc406486a30e821c841798c92883b003c64243d5a2161a2a198c1911925003e076800e854f179c23341558692119a0a9c66d19a9009e03480c90d4e1cfc36f86a30e821bbc86d8c510652466a007c00f08a6073c627401586160bd453c400f82aa005406081550cce005430a800f004e0034331815307aa0a9c336842e854f0054153809100d2009c00781550cce18540a983d50312032435287430e321ba436186a30e821a2c331866506610f5633185c71a16337c304909d0b850cc62f58ceb238210742188b1108de107a0a9c155002a33bc67c81cf0e21005600686652322055437b800d0cc60cc400783d5004e02440348663002a342c666909d04e6343466f80c903961a9462887430c0217dc361871901aa034430190d7049e094c1288c451972016c05a80b10866057c211823f02b500560aa86670c320244034800f07aa09d406486a50e861c6436186a30e821a2c01386630cca17dc35d830b086205745888017002a11bc628841f02a51aee00783d50dea0ffc67443d582aa02443338cef19e206246308cdb198e273c0e58c510c3217da007c155004e198c31a862d0cce0f2435d861507aa003c3d585a7106a0c4c663858b0bc62f621eac00d0cc60cc435d82a7004e0554333861507aa0fac04880690cc6032435186a50e821d0c390871910a2171c66f86091a12216423b8c431a19214635d82a7012201a406486a50e861b0c35187410e421a2c01381550cce18541ea83eb001a2144185843090a3198c675860908f619b4297852919cd20d630483128e2b33e4388c66d19e91aee0aa866722fa055437b800d0cc60cc435d46f78cce2d5235dc3eb02aa024403486bb23d6482235dc1550d761bdc4e7827319991bde35d83eb0deb024403480c90d4e1cfc36f86a50e861b0c35187410dde1a2c0138cc519be431403f8581000a001c2fb815d0416180c18f82a48d77055466d45c39a1a17145ef4431804e02440348cfc87ab198c33291b719f22c3c2f18b108627198c5ef85ed17b5055600681550626114c22b84510bd6318438a8d1e86270554142800d0cc60c4c0c48ccf220a0cc62968cb286270c4c0aa800d050a43c2189c155050a0244006806906262a3406486a30e821c8419883d508621b1c6874431804e0034331842f8a5a10b633186651a42339c697909d06161bd469343d598c231546904331812201a40aa828506262a3406486a50e861c6435187410e42009c3318665066210c437b433182aa0a1403a8027001a198c3328c6118b6342c67185350616329c40283d4862705540138091001a01a41898331054e032435287430e3210b466f85c71a121c54686442d8d4a1d0c38c800d0cc614b401380911a5e339c2178d091a4d0cc61f583c902aa0a140e78d0f004e01e4331866519ce1aec185842d1a4d0c4e013809100d2198c19882a701921a943a187190862337c2e38d091a1a0264189443182aa0a1403a8027001a198c332843101fe03744e988048863143c3368cb086630fac0aa828500ea009c048800d00d2198c33385fd0c060cc42188ca301fe037404b8099188a112c68684f9886e20d2218c50f0b861c32198c155050a18042c085fd0c0601d40138091001a01a43318665086203fc06e8099100a13e419880c88863143c1f583c9004e024403480790cc619942a088510e223274064830b09f210b64028af7085a10c41ce840c90a3198c29a91d510a2329268bd1a5035534261b684249a0b198c332851716151bde66f8d0b0b8e427468685c5212e1bdc5874cfd82ba001403f4cb38312062c68745c3834214d42a085c28e23328c13d8c9c8b87198c3328b0b179a090c1988cde89f31a9c39f87110d4a1d0c36184f90b86) (q (ReplayFast.packedGroup 6 0x19946178c17182217141858c5c829b053406d85fd002a327a0cfc01506c2067a0a6c015139e0624048800d0cce05346128cd319ca01b40e5830b0612091c1798267045633fa199c0f32329091e6728cf3001a3094333866504d2312c12980e5048e1ba43a186a50192112c22989cb1a3e119421d89c9080a3462184cce5061633cc331836119520d2429686630cca2b9428e8d26829f1aa4064414d802a199c0a6814f198a0c2c125830905e6099c1158cca8613331c66286670cca09a42258c3d086e094c4e5424b829e33141858015198e198c332836119360d2457284fb0a5a33520a7c015029a053c363824a85e7014404b80fb00e218d43168667016a111c04584050c32168c2fb424b80da273c0c4824b05e60c2c0e5830908a20cca184c24b00a2025c07d866709f60c241158267016a111c840853d1a090cce07d809119ea03cc06486a50e861b0c3748247049e455488e815f18be041c0ab42f380a2025c07d8071139e0624048866719b6339c079845b09f6032418486a304561d0404582670e420f7405a8ce90866182c23b424b8cce09a4225824b06160bcc33382690cc619946208c4d09f62734660822b06130d7415342f38cc6199421b89cb15fe094c27d8cf48497198c3328c3f19ce13ec184414f802a05344e7866306c2053c29680f500da0624048819f0616072c17986a50e861b0c3748247049e4554125815f02b6055c0848c5285e7114406480f32285092e07a807122aa43d40ba419f8a82198c66d8c9d19ce0d2427d85351685053e00a83610cc6199c22581770a5a199c13486630cca15040a7830b130213ec4cc8aff16162b944e6809f034630e20a7c54119b630fc64e8ce7086e0d2429a8b32829b273c0c48091001a305460b8c1900da03cc228830b0396032435287430d861ba4123824f04a609446048c13012e016c0a6911d01ee302c058810702be055a0a6c30b0cc614b441a4015802a053464591391922114406d86010b022d24641800d181e05f406780d701a618e431a86370496039c0788c3718fe01440a78193033d092e13f806d21a905360a6824a833f05c40458229022a0f440ee803a829f036c35585fc829b05340068c25045a33fa0a6c015033e0bcc0a68c570666053a1e9c5c523410cce21186350c5a199c33286110b3e0ccc18586bb0c6a18b42cf86670c22199466c8c7d1a620bd453f84f91506111c2d8840514e50cce6758cc50dea1614674419f85e605340a783c9002a067c347830b085a198c3328a8114f2171462442f3802a066c0c9814d0fd208b41af82f2829b053c048801502fa036c30085fd0b02180c0a68cd31a5201b413f833318ee042417a8ce5039643a41094333879205f406b8193033632a43538d27189e032435187410e4247541ee83f1240234620a6c6b5002a036c30085810bfa053c048817d066605340cb84690dea0c2c1e98c69193601ac084845101e2032435287430d86055c0af86ab856232fa1e9c197001a0f4c17a871118190f4e0e5806d01b618042c0817d01ae198c333866509f22a0453c8213088e106c37183730e5e1aac06485eb080a0f4a37ac197012205f464e8cc518d6114407886df80da0bd463944698cce1994225817708d20c2c27c86df05ea326c4288c3c8dbf19946328851186911a664e8cc5187e31ac21b816305ea261a0a6c6b5029e0f2400a80d7001a199c0cf84690dbe0a9c83a814d0dea0c2c27c8447080a480236fc0db0bfa06bc1598cbe88d3199c36f844b132a0c2c27c86f505ea11a24cac663198a30fc0a6843705ea2a9a35ac0150336064c0a783c901220ccc4ca830b106a265c66a81cb0d69265e0c984fb054e08b41af46b580da066c0c980db0c0216040be90e70d6a32aa4cac5410cc6199464e814d19ce14d455d832f161526063328c4d195621460b18437132d20d62a0800d0cc6199483a8c29182214d458544f98cc619945408a79083229d20a7c14f0497003427c414f8c5a00545a486350b4e19940a78cd31a56458c41a8b491a56066c62c414f969221444c0862d0c6a169c332814f049633446628cd70616171450e49818c5a18d42d3866519b231f469282f51a62161c8e08a7e90a300545a4819303361fa4116835f039e0a9a41acc7705ea33dc53f424b85ea092c1858c6a829f19940a78807861631e2211c00d182e0c2c211446988d20a9a3f6c48720d91fa60068c2f0cda30a236fc6670896198c3328c53186a0c2621b8aff065e2a9a00ac00d2276005489c830909f2198c36f87199a5619b42968d268dbf0c2c33186650dbe1c6458784310b8a0bd466c47198dbe198c29686f48e2308b4637442d8dea10b4153866d06b6341a37ac4fb18a60bd466a46df8616198c3328a79150213ec2e2852d1a5d13e63888c1c885f260419489948497199417a8c7518fa10c41254423801a199460a8c0d18f630ba184c0150cc6337c675852d1931053e67586630c6a18b43328ce30b4e10bc53f8abf15ae0c2427e8806802b44ec00686670512005411d8c8b1922303c6418c6300e203f417a80dd012e1b7c2114015a2761bd45a4807707921b1c14486630cce005407e80dd012e112c38c8d0d029e13e462247198cc6199418587e3100a20344018c5308320bd46694711845a33ea00ac00d0cc6199460a8c0d183a41d400a46f58512) (ReplayFast.packedGroup 6 0x1ace39f86b28e031d0487d46758e8219d237fc7410e2d1bf638087368deb1c0439546ef8e021c2a375c72f0e791ba639787348dc71cec39646d38e761b4a33cc7430cf11b663a187048d131d0c36c401b8d12006a342c68500351a06340801a8cfb19f400d46798cf2006a33ac675003501ee074806900f51b1e185818904f60cd2361c10900d64452232c17f08c91b060ca91688d77192c32c46b98a76420a32fc6430cbd02e604b80b8816b025c05a45798c8a15e2176c64905d910ae04c842a843301d410c44b58c8e12d2283c6630a0d142633185088a17198c285408b80e2022a059c097016502c604b80b0816f025c05b414780e6051a2bbc6450aed15fe322857e8af719142bd457d8c8a15f225cc647097112ce32384b2896f191c25b42eb8c920baa177c64905dd0ba632482e88cbb190c32e43178cca0c5a286c6630a190f5e03b83d687b301dc1ec41cf882a073a35ac64b215d075e32481d68d570dec84546a980ae4202353c00d185d1a960068c288d470034613468f801a309233fc00d184518960068c1e8c2b003460c45f9801a305a2f5c00d1821171e0068c088b87003460745c1801a307227ec00d185913e62eb866a80f746d403d4479832611a603990f488cb0244083816102ad10c6085814980e60522216c0eb0e71108e33585d705fa08120a2c073028910762ed82668837106c0b181611bc9106e70581651cf9052e039819302950f4e89386e8849b0244185827f03960934375873f0d720f4a1edc5db088d0f4e0c4806d05ea46ba199c06900f50cc60cb853b037d0c4e29d81c0861301dc1ed42f3832e14b2165c53b054f065c295423b8e5e1bfa108cf8705ea3bb20e7c015050e199419e86630c6a18b410881cf056e17f45ef859f054e1eaa0e7c211039e08ea108c01521ba322400a82870cca0cf431a862d039e0adc2fe8210839f00541438665068a067486e81ce854f17945ec42478e021c7a108c59f0f56178c189420f8d2e05363a086c08193023c072825700920282041c00d183501fe035806d18d10056006801500fe303c1128c8880ff0054006808300fe005433380c9041e0534112821f04ce33fc179830b0cc619946768d0309f627341288cb6829b032400a86f7029905160c98144829b003460c8c250cce30bc30a814c841f00540068c17044a3372064c015044603220aac19301b903260068221183501fe03f8015001a020e60e822519f501fe03f8361002a199c332808319e632a4672834906162bb437b83091a55020e03f8361002a199c33280830192055410f8267041e0a9c6578cc304a234720aac18906c2107488f866719b633ac64e845d01de0d2410f861319d2181c40f82108193005403f86f68107003460c86f7048d01fe00a800d02aa0054006808300fe0054111800d185e003460b822106be0a9a03fc015001a055400a828500fe17f43018c61223e198c0c482cb19ca1a9c68f8d2904f601bc22983e9019231b435142cb8312005414286010b02318488f8223001a305c2f58c23185a09ec228806f06da067e1f4914c80ff0054006807f02ab088c60e40838446309203fc0150446003460b830b106900560aa82f302aa01fc6488095002a322c64980830cda325a041cc9308aa322c1988c8300da273c643800d181e199c07983330d461d04390819f191208ac6408619192a071c30583cb010607362c080db0bf1067e6458331190e01b464983330d461d0437780f3068e067c152415580fe324400a8c8b139e321c1b08c7f039a44e46458c8304760b2c20d8154859702541e980ef030601b465a41cd802a01fc64583611906273c6438c7f01de324404a818300da324c22a80c90d461d043908349192631fc0778c910476198c2a085351686106423c819f8c16325203fc01500fe34340cf82f3199a02446598d0f08b633ec677800d183a08ac139806d19de03cc65c8cdf04a2435c3058d10833f01fc00a8d0d1946067c16585c719de03bc0bf8ccd04e601b404886350c5a199c309859f1a22108c2c2916f09fa0f2c2e081cd0c41108e2e38cef0c6a18b433386130b3e3444303831287a7198c30185fd01b614b20cfc5df0ce1020e07d8071037a070c891852f033d01fe041807f05e7065c36342a78cca0c2c1e9419f81160f7423d415389fa18820a6c00d0cca305c18585c5233101fe0a68d1302a6053400a807f0e2a19b466a86350c5a199c309859f1a5a181c2c28b570646328203fc07f1a5d054e0a68d13002a0d74041814d033e054c0cf87150c6a18b433386130b3e19b469686070b0a46cc650424b84ae039486c419f801a189433186350c5a199c6178cd91a5e08ac27d86130b3e15e4698824b05ea31f40c9819e84972afc56185a91579067e0068c2f00e2052a041c14d002a19941b0824b033e334c6798ca90692020c693819b18ee0bd467b8a70833f092c00a814d033e066c1b089cf0cca083c1538c9b193a32bc63282f5100d0a9e15384fd03120244332834901de283c20d843100d60324354873b0dfa108c2e285c1198a0bd417944238312336467582f50cfd083e33285c3236e46820cfc01506c205340cf830b084610b4657820f195510b61a487148847198c3328ae515da13ec2e28d2e84970534331824b0e310c262f1861515dd0bce87b8a70841b01b41064247801a))))) (q (q (q (ReplayFast.packedGroup 6 0x108c3ae47c3812e399a211c2fd084620fc3e18e5713ad20fe696835b06ae37fc41f832f012e3e9c12b8e24907f0bf4670875488470bf41278e6d1a1e025c017801f006204cc731835b06ae1d2c705823f1c4239a46fc8dfd1caa34ac323821d084637bc04f883e9cd300bc00f8133012e05441858e851bbe094c7524e21847e1fda705c35706b61d64017801f0266025c73481511c423a146ec82571c153a1672a8e530ee1382e7058e9f1d0a0bd410e8e909cd337ec7658f191e360bd412b8f13043a3c3a731c74b05fa00bc00f81331a4237fe11f87829bf3025c6e8825304aa39a41138e629bdf37bc6fc82f51bfd388604b8e2102ca3a6a716c25504a238b26fec09704aa09446fe4ecd9c22094c7ac4e7d8132025c2254e778a9615b2702c23f1a433484702816302ca39da702cd21012e37640b08e049cdb03540698099068a0052733c1b902ed395e04b811702f1394e04c8d289c17382c72983571cb139563a58755023e1dba729ce531b9e058c72a4e0b9cae0c2c7294e07847e10647a94df782f234c608b82dc9a5f152c11f84190b9d34b604b81769a57025c6fb8f0f04a63c42694c48d0a15349e0a88f229a4b17541344d21812e37ec78381671ccd347e01f8c5988b2316268ec1f504d5340e6818f229a0f025c682cd071a0a39e40b28e069a0f341c7844d1b84520d9268cc6490cd50bc601f807d23620bc2689c31f0699343e01780d3028d343626d86549a13120c2514d079cda059c6ff4d0582c2058c6ef4d039c6a058c79b4cff80ba02d267ec5ed0ce10c3e11f830e99f309fc0c8915099ef03fc67ac19501b910fe21f866a99e703fc0cb80dc99e301540454cef8b7216d45c14ced8b5e16cc2d58b7c99d7152c2b74ce9886e10d46f04ce785360d2a672c03f086e028a34fc2530d3d338e02f81388d3f028434f91aa99bf166410c4cdd8c0a2e0a66dc1870212055a66cc1d108ed274e02689d299af04140848dd099ab19e43464cd380c600ea668c1c904aa46aa1e9c271053e0f4c8d54ccf88c2160c1e74ccda2620a82663c609054909861308cc581f202d22f7c23f0bc63f0228fc51f0bde19ba661c0af02f531a618e8c689983120426684a2997f15242b64cb9855e0d9265bc30320fd04f60fa82e8826f04f40108136996b178c3384cb38c7615da658c48d217532be24684b2995b13946504cab86f60f5a1e3c5d10c310ef61de8025078d32a631a866a994f01742208ca586ea0efa651c63d0af9328624684b4993f0b3418d4c9d891a12da64dc20105d932660578178992f0adc3094c95875e12e2649c1fb05dd3246160832905f1323e1da857c991b13442514c8b8bc61732644c1b906bd321e18e8316990b156c01d4c83856e0d92640c12d096d31fe2ad8559007531f6246850c98f706dc0d880dc98f3132c32a4c77825e0bb263ac4d10ca931ce0fd82e898df0ebc259431585860c52636c0950126319a635c2af06b931a60d0835e98cf152c2e74c6580da1c4c8a590ed22a200441064c63812e03dc06e4c6186e6100c8454c5f80ba02ca62ec37121de0dd42274c5b98ba061c62d4c5d98ba3b340c78f2c98bb06340c481911d9d316e0c581891df131661b683ed07a9315e02280eb07f201f219ac2750692280c11d833487ab0f3c1ea807c98ab382c21d8f4498a701440594c518bb61132627c0d10bf9313630285830be52d5e0508b57034d312e0c682f50285188e311866a989306540e14c45808601f2621c4f70a4d310622a8453207d30fe01b810d021e0c242c7c58f0b2a190261ec6470cd530e61bf837d0c811a0e049827b0d0508461088fe2986f1d041df4c358c5e42d2617c407011530b63458c2988aa1c02613c03f07e610ec612c07d2362028a0aac07302a9308e06d81bc983f15242b74c1d8ba619aa60dc30b0312055a60cc1950379305e2ea826a982b0ce406e4c13833a2cca608c135027a04341744c0f8a6e11d2606c58107ad302e0a38037211530260d380a316af1a643674b55807e058c03d4b49841a00641e74b33851e0372591d1fb03a211d2587c3fd0a6e47ec585ca69034d2bfe21d80a295df0f0c576c5d708952b9629b81a695af142c2964abd86e6422a553c03907810c461648310951b190c3354a798e02440a37dc7010df529d614785fe943b00d41024a0f824a07b401d49d3893e048a4e7c3730611273629d90ae93971604184426384c619aa0eac1d504092726504807c9383161c39591569333161c4cbc369079d26561d4844693030a3c1a14851806a04441758204906b0eac2eb881fa15615da403ca0923f51fa61b983c28f571a6c3a1ca0906651d061bc83770c811cfe02d8263088a02d239ec18b0e011cee19990cf0d851ce616082da8e6f09cc39ac0e50092095c38f472f89060e2c250472d87ba13ca395d149079d1c7e04791328497023c12543cb80da0f2a09fc095027d1a1e03786868e33060488b4717812646b238ac0ed18cd1c4622a91d48e1709d48f04425812a1092178c08f05e11c161fe90908cc3190c330408180d2020203ec06900f9055e0488156841701b410540a5811e0292124c09304910566048815882bb02440ae43cf80de0f3a050c08f0141108604a842082b702440ad421380da084a0a1c06b0285107e04a841e8147023c05140a7811e029a33ec73f0cf9) (ReplayFast.packedGroup 6 0x16960388077184219fc1ee85a5208a19aa6b9c16718112c2e1da8cb3096d212e03880771b3201c403b83dd01ae03348a68dbd09e61d248c58fa11ae5169603b8071161601c41ef83e91b71003642585a500ee01c40068b0b9b620fc46e0400d801a169442584c500e601c46ab83e31ac10cce58583329cbb1a2c199484b87e6212a704c2570149212e42585a500ee3bf26a4c5d121b5212e1f683e5001a169403984c51dfd16967d1884b07ba00b4014801d1a9212c470483c302720b9c2bc86350b4935260388d49001a01cc2628d4107da39726a4c07700e2352403b80710cfe212c1ee85a4a0cb08fc83251958bca16328c9c5e523230ca43384fa3a3220fac7d1519180e201dc2938d98a31714d43b94f4380ee01c433f866a9a2b0fcc68a484b80ee01c4382884b07d645ba425c07700e2212a006cf4307d600328c3c1cb079545f613c8cd0a2f3079c170400d801a45bc7a1515784f2455a8b7c077230540d60c68b1c9e87003403b80712132370403b807121320f9c6e546f18d121bc26e4c5d50cd530ae19d8da690d300b400e86470c8a0f0a2d2c4b10b4900366e4800d10d20fa41ee83df1855169670485a4985701c46158db91c1312c48224c2b80e213f40388c2b0cd521d60e7868e90d300346e483dd00ee01c4016801d0cfe21a41f888751b6121a6006807100ee3702006c3f30019149e1ff8ffa801b372400683dd00ee00b400e852710ea3822293cdc90a4e45f481a853b1e8621a4258807707d63bf61ff903690d303a400683dd00ee01cc014801d027204d432482e702be19ac82283eb1dfa3dc40c08868a08b00b400e83c30bae0efa7a1c00d07ba01dc016801d10ea0fac7a15035801a0f741f58077005a007481a887589620f0c1df85d70b4921a658586b690bf191427c4527a2f2149c1f5917d0e9221a403b807109ae212e84c8dca8a4f45f43a4886900ee01c442f8527109613748b78dbd20660fe48234527a2f2217c06b80772322411429384b290bf45f43a488691b9201dc8c3885f0e9221a403b80711096137443a918a90bf12c41da885f0b72411c8c8d17d0e92135c4345187a30e0f74016801d077e12c403b80712317460c6de518780ee01c4382518387fa0ffc8234dc980ee01c46e48d499a920ffc7614dc987d637228bec52f0e5945ee2ab85788b4b00a400e8d19027116862d2862f0b413c2e06b80cd03853c160c08f049c133fb41f68ff09c03380478581651c1138060b381611c011cb68bd83ff07fa1cb41ee874900ee13cc823517b89a601dc39680711b7a45e61ee91788a4f123429351798e9213ca8b8c1c7226145be1ee874909d51cb63a4872ca2d300b400e85d30ba20f02396c07107d20fac1f3872d1b95311e623841ea27f00b489f487587ba13aa3efc36d083d1eee3dd87df03ce21d28aac1e70ae144fe2e9842a9f4701dc0388d9907d236826e4c07700e21df66a683e91a910f5600c800707a91d3603b807300e235841f48d588e9337243be913f22aa0f747d184cb01ae03343b981c30ebe13b4293848d08da1da418087510eae0b0429c81a30e9a1d228a0c2c11e2544fe6e484cb00ee01c43b184e7081a1db41c390a29f470c0c3bed0b50c963e8c3be913f00ea45047c551638ba215da8b0c04500fa0e5c8afc6d90d1945760d08538a2ab01dc038915520920ffc6df515587d60fa46e651538bb219aa6e4d15322aa3e8c03b80711b920fac8225155a29e1d8a8a9d14d229f01dc0388410a29b1dcc2698762a2931b641ca51478bfa16928a1c5e50cdd45062c390089f47035c2954fa18606070a7ccd1411f423e642c18fa2a28345048248585209545062c3858b20b544fe03b8ff8a2730ca4339474d85ba0b6c08b84b7076a1ddc0f38cc30e9944de3be83cd0ec5328e2ec820119460ba289ac07700ea44ce2ab85a2a26309cc1e546878d0e08320eec63b0c7e0772897c1c722570a04106512788ea27264e48724a247014407a808aa243114421a841f072a1c1c38d511d86ea10a288cc10702ca056288bc4fb02b91a7e138869ea22b0e0c320421384f2084a884c06107820f14882c4b10821440e1c1842aa1fb10542e450fb919a225c08f893ca1ef01cc89750f59146027c44550f391ce16ac47250f182a21402874c6650cd5439e27390baa1cb187416f50e3871e43862a5856aa1bf431c30d85c8893b186c24e856ea1bb05dc0ba80590169436e2ab8576a1ab16b4868c5490ad532962bc857700c63292864c2d102520bb2863c51309fd430e2ed80af04d142ae1d083b300753fce194834c9b473fcc6d183e51ff9425e7bc8f870b8a3e3a848d07b1e59420604b85d9040209aa83dc097055e41d60fa82649eb307d41774f4589be1952796c75d0eb23cb43a74aef8132025c019801f15de1122796c423065e37fc06a80d3068a3eb278ccf1111053c4e2a886209e230b24787c32f061d388e12b8e229e1302642844b5582fe2d52783c64b21693bb62da86529d9f0cbc2f74ecb872215aa74fc39109413a6e2e8866a9d23079c6704e858832418a736c2b70c3139a614982589ccf135432a4e0b83f615e2211c3030f1a108c705874e9cc7174c73e4e0b855e37bc04b82690bb2382c3c34e2189c612ca705c6531bfb16d43bd4df983ee09926f7c09705663492695c2c105b920fe04b81788847)) (q (ReplayFast.packedGroup 6 0x498604f92608f670b0487d82dc8c5318a42e987b2a50b1ba438952838722490a940c2b70c2d49fe28b866ea4fb177c30b4c858afe15e41dc8c84956b079c39c8ab4a4f70adc1ae51b9a3721862263c4d9098d49e630891c5a38a1862263c4810a2e131a93bc57724eb18f418d52738c7e49c628b8317063a19ca937c329232d49b615b8efca4d70ae430b526985c20b7430f84a70ad2194a314d0e90c52141a36dc2b90db5126e24d82dca4cf13a4857526580b602e2931c2c1214d4986875825d0bbe0a4c30b525f89961ad292ec5df2321496e0f38738a4b318cc32d52578722319c21e8255225544561c09114a4ab077c8bd5253a40210aa928c5510bda1722927c2930c31493604f825aa497027c21e524980b602ca923c2c11d0549162d58650a487047c920c2dd0c3e129a91fc5df0c2146d68da857c9d07077c16d4e739ce63a0c0b18deca47b1254283523b87221204253523989023a7a91bc5170a7147861bd842a94d729ac8f08a42a46b07dc1335233858248c62438620a45f0c7418c522d863618ac874522b8c560c6a914c2b30c31489e0d18952a44b026483384b3096a0dd4911c1270075488632390e8a43f1474339489b8346226a90ec5b50b6e2e22640c3b71901486e26b8654a433198c61e4831801a20c2409c00d1025485e1d48133096d485601b90eea427045c4eb521183420d328fbca6f23ee299a907c037004a04e2905d0ef24030e0c900520989b613745b952078b5e1942902c3ab21b5480e2888538a4030dd42bb51ffa18e2f828fcd0c717bd47de78f8a5ea3eb0eac8d751f38aae47928f8c51d09fd47be0d1816ea34f0abc8d351eb8a921cb28f1d1e3178947a632190e8a3cf13b483f51e58c9616728f1c5e5177d47862f68da2a3bf178c2f68bc0a18f120c86344c789420f7c26351dd8a3a44e27d0c2b10c2d1c167d08704a3b7047c4464c8d890232328ecc0db038516361e6858ca3af178c33751d5871e42928e9c4cf12494746274853c991b047c64651cf8cc619aa8e6c11f0945472e08f8d2aa393132c85151c18bca19c28dfc3b9089d46de0ef82e0a36b151c2e751b3823e0b828d8c00d0f9146be0fb857ea35b0e3c67551a783ee09b28d2c5b721c539fe08f81a31cfd4686322866aa3370ac430c512789b2136c521512181da449a5abc0e316ad283e0fc8a0e8d0706243414b0f81da2c3a428c10b10a11c7e072871e9f3703b47cd433381c60cca766c36b22411a7e072869e9c5b38b47665117871a4352663c0f3198d33e60368cf8a1bf03a40d34c4d88c23132790c63d062d2cce04b8b328ed3041c3b44e098092382278fc5e321bd3c760c5911699df16ac6774aff81ce2bfa67bc28719ed3bf62e98618984f039c613471784f61c5a388c0f10e211c2e077870a884b11742124d6388a23bf23c2c0470f09337e2d48cbe99270a3466f4981833a260243fc2fd192521c61b8842b091a21b61ba84b6906f08b430b47b388560e042834781804a10aa3a9c5070c7e0c6a05dc7810ea6023c04980bb10fe1ecc2e8918b10d902ee05d8091012a024c79040bb8ea61e0441b8871086602ec0098003017e024404a808f012610ac012837506f637ec78e8f1f016a03d46b183df00fa1a2c88583cf230715442e748718bb2175463688708f6721fc2ea87b28f03460c3c05199872210f28b7c11705c12106271853c907b06e42a04837812a024c41b85d10bae20f46458840906f45bc41b85d310e221b48c1c0950126322a8b7d1992306176c8b751998126023c8c5c1e704b5460e63687b2a2df31b441e51698c96196a8a6c4e7096618c48574c2581c2309289fc63d0b451a1e166831687ab0f5434342138396084a73cc31f034639e289bc5b50b5e2fd2895c39119d542f63c684d10edd426665f856d0a962e9283cc51d0fd941162db85b10b762fe281ac0f904be0af2800c3eb18413f5e2f285e317013e8e49485af12453e8667690988e0b33b43828dca99db0fac8c14ba997860e445d44b858b5216dc2da8b8496ff2dfc6768b78966701c407a8b329f370ff429b847a98a703d46294f4780a607127a1c48d0a0d3bfe2af803a9dfb0dac21a841e9b7b0c6c1a24d73809e0fc42b483969a2b074c10c4c2d84ea03cc3a6c60b20f11d1602e80b08e5b0b04310442d8b1644aa006c42d0e9a0fac00645a589061282293c50721dd10b600683dd00ee01d489b84c50b42177c3374333808e35ca117c7490f11019e102822e803b402c80085c51f6500362d280770a4e00348b785a4801b00342d28333003a1cb43a28d1506ae3c2c29d83ff00ee01d40338f9b1fae412413980ed085a063c6164d158e5a01dc03a83ff1f363f5c80f827301da40d2396c07700e61cb2434c29b06a5007600e88691e8500761ad83dd00ee0074610c3f31df9007606c80cd005a00748b482bd0bb617641e0486987ba01dc4348d1486671694199807707fe3d1a396c3ff1e010cce39685a507fe308400680e900820ccc6de472d8a5e1cb26dec07700e63c02610c00d0b4a0ffc0b080771e610cce0c083329097060407483328e871d0c368472d8a6a1cb23c2c16701c6028a2d2c07100ee16943828dbc8ed3011c0b281228b4b132c42585a509ca01c403b8c210cfe0f743358eff0ed211bc3c29169227e36c421a8dba9dff1e242e990bd0f09) (q (ReplayFast.packedGroup 6 0x195208dd2f302351a061c590a48aab155c975411b8a522d8c08d8d0d25da2dbc2368b94823714a45b1815f060e2d7c5668b9b16ee21ac4338bb317a22fc495c82c1071641b43108419087a2e440c585550aa6011c08d815782ae08f43404b5f8caa137490489dd16be2dac20c8bd5058249445ba82db16e2174492a4b6396ca4bb45b18f4517692d965dd921b16c94ae65cd8bb317a2140c5f851f782ea05e407b80b4a37f07f42bf514d8aee156495c5127a4ea175c2bb83a52571431e2eb80ad237d3c2e56684d915453a0e16082f69497292c59c4bb397a2120c5dd4b91894e2eea5b9cb731486299c26c8a5896e72dcc89384df14712dce51e84dd14a1292e26f8b2893bb2abc26e8a9c905f256c49484d9128920ae0068762904f488c18b47db8fb6133426a89448fb7209c26887da904f2eec26b8b649047034c06a92908fb7133c5bb46e18dc2111a294c7db14960eec1d783a7076a14a4097883f25720034411882f10563a1441345298fb60ed41d7866514963a6c29489dc949712345c8850a949315442f085ca8fb73a0c3ed4a378b46167410b85fc8fb71f6c8638a37059a04bc17584b7107e0bb417f848f0922080c83880cd1e164bba51bc7db229a1f6c2948665172e431c4eed2e5149627742398a3693bb27745244a4b949611b45204a37946e3a1451d47db8a522ecc5b987db025e47dc9038654a5cb296c523907914c5481e26a88caa26b0d7c11383608fb712e427984b70922123c31d883f16e62ecc294857b0fb641c4038807708191f6e8fb863109961f6c89a81ef25c91f6e3ed9207119d4b960fe90668fb707f43ed92e4a3ef29b452f8a4d083247da828c5130bda106482852ef816a05ea960c0cb01a6070c69652b9a4460c6a939c4d7123d488e16982d5007546de0ba817901ee070a78fc51120d93a6e3228e9a8a5314a4741cf43172748142954b91876a2e1e1ba842a96db106478f486d843a42d2294c52910da42a49768b87075e11c42368b6c970f0ebc1da8b9308e62d724eec47108da2e1a42dc5ed190e19c2294d1b71d0621b4854852910b627cc2388b9090b72f7c28b929517b6155c2bd9247158514a629485d7089a025c056851710b61d244ee485b812e216c4ee51b7a5da21b2854c64520bf199474d4e839cce21b25e6c4cb09712ece2e8927697330afc16d4b978ba22a32436c86d128d27762bb863b0ab6156491184b690db2e5c5e689dd10da322c1da8b9917662fcc20c925122d22faa5cbcbcd10da2dcc5cb8c8b8bc63a0a5cbd07917312dce2eb927693bb21b45b98387076a0ebc8548b970832417c6458653057e16ec16d843d04aa27725cbcb9716bd42a690d8b74a0bf0c5c18e8cb4979b2f3428e9272972f16ec26b865096e7195495c84cb0c7612e42bd8117236d21b633285d1151a21b45e88b73075e2dac9778bcb22f6077c39c8aba96e719942e88a8d25822f42436c529215221b433285d1151a417c20c8b9b16e60ebc5af92ef172e45ec0ef873915514bbe2d98652a0bf19942e88a8d20be2b3439c925517d9417e2e88b73075e4bbc8bd81df0caa0b6c160905ea5df494497752f5a116168a977d21b16e12dce2e892c090db19942e88a8d17e2195496083af16e514a64368529240b067418c51f98bae48124f9c5e324fd21b631489f310da3d0c20a925125da4bbc2f190c70b9210a42a3861d07020dd425b811723f20b7a977cac317b60b04863855705b610a40ef83750af54bb62899273a45e19ca436c6291e8621b44f94e838a3a19ba436d273058221b416085d7076a49d4741857ca4e72f5456550c7a4ea4b825ead22f196921b616e8429022e0e044364bb3979e2d3c8ee8aca9593175c86d4ac18bae0ed486d49f38ea6105497790c715922ecc4f98bd503ce1ce45604bb3976649cc2834ac99592431e863837525da4bce32285d721d14bb63a98428a5d71ce48fcc1df0af52ece20a9063176547c62ab857aa18f1d4c31492ef06e247c42eb841521b647e497690c725d54bb65d992ed177d47e68fc8bc4a5df3d0c97752f184ae0b82977d1f1082a418c4a652ed8a26450a975cbd925d3179493f51f1882a2f3424391f0a5cf4b9c2da85bb16f54b9e5fd85b9170d4b960f79066a5c7016405852e1876a4b7e2eb8576a5bb144c3394b7389ae2dca564cbe513f727ec0f3873915914b6e2ea90e8a5b3284496bd25b15b94b5614083caa5a7180430b52d189ca14f2967c1e719d54b360f392aca597496c56652c9958a496c4fb52c780b24b1607c80b0a587022c11c5299a5320c6a960ccb325714afe8bb844ea57b191c95dc5d321d14ab616f92ad0add4ae663c84b2a56f0e3487052b5891a12cc650837500c20f02959c1171a554ac62ad81ef0af1494e2e89252a55f0e1c67552ad870e045c25b4beda4a22fb255ac06300be12da4f4cab513d148062e89200a5570ca41a552a98ba21842953c6330b454a9626a8bb6a547174c308520b8ba2482a950c5d315194a7e2e9922c8c5318a491685d306e14a7631082c115514a6e2a5872d13794a66319859ca52f0e441c78b60a47f48fc3374a61a4a2298294ac5ed0cdd4a4e26c85a4a5230d0c18c4ac1a18e2b024f9c9f3218e27ea5eacbd5218e2f92947c16508794a361c884a6a517079c73b52898c6618f42ce5287898a37a23d9c7b31561) (ReplayFast.packedGroup 6 0x46c3328a8d0bba2abc2f08665151a177416682d510d6046c0d892910556185c147831893d30b3416a863f1722142a4e6c01f027220fa2f0c5e102360b34319926713d2120451f45e18c56046c95d82cd057e17844e68bbb14ba298c51d4bbb8906152c3104a5d94ca238251dca5d234a28ea2f0c62b02364aec1668633177622b22c6c5e10b192eee85784e9118e46245dd8c5ca313496c54d4c5da4b62ada4e6c665151a18cc31f85070a16110c4e68176947f12841c78a3e97db143c29e4aaf83722dc2554cc5d0895299e17f835e94c7474417989fa94b3192c9334a558b6e0f342a4919493f713a42a249ef871e16b487045f18b521784554411b823617c24f2c2c124ae1952280cbed096d131e643834a8237046c18d82cd098e27ec53144c782360c6c31f84c713ca132c25983870a024b3c45849e58caa299a280c31b059a046c46544c78a0249c408d84c714aa27944f784832535295652c8aae8a03152c08d831b059a0afc52884c72312296a08dc5012466046c26a896c8237195452a92330a02284408d831b0c7e2f5a52ad23306360b34280865514d9046e919831b059a046c93884db13d327a452a5257899634c425a52339cce299e2808a670a960c6c93a89c524ae48cc4fb527594ce046c2a5831b057e18fc9664a6786360b345334eff8aba3bfa4cac5d3132929660f38a5883cb157c0f252718caa046a92fc4d11275431e1d184b697cf045c5c94bd783ce0b8416d81170c3a453425b4b93870e12e2533c50111a929860f681f9007527fe1a1828f0516168208dc501023627fc5f38a610c7e18ac31e8a6725da2f5a533cbfd0a0e142c287929523ae19bc5fc8bff0bbe4aec8f0929894c327fc280811b24e22f9a4ffc50114c227fc64f92cb14cd29865308501117529868638c9f24e20afc31f8a610a0229b42a58b932312297a92bc63f172549562e9844ea18f14044a24b4f8dda11d25a1d2d714d92aee92d8aac955339dc306825117692996240854b0e592966675849f05c1291e4f68a5903ce1ce455c46c98bba19aa280c5010be3431c08d89528a03140486389568a03131c8638501193e2aa42a584870a3a41b494e8a468a03431c2638a65193e19949508aa9060e057c1a3854b090e147490f862124ae19bc28082c7058217c43644aa98a96296c4f78abb03ce0b04310925509022eba532d0c7193e131c2a5927714ca27bc8ee89bc94cb431c2638c9f14ca152c93b8b4303ce49d439c907915512d0e5a78a5a94cb431c64f84c70cca4a845a1925f14ca322c93a4b4fa3ba286a5a1cb4319162d3a93bcb43146648cc547527594b6496c55d525f937a2d944fe4a659596496c5325259899642ba557d25b155d495e8eb8a649bef110c6fb525585821cb423f92aca4a7133491c523f8832495a904c12f05d547fe289866ea2bb0c0432e514d870e15ba893c32915a1431e91791969e8b109c9114b939726141a78fc44302ed3436181835e97db32041d1922297bb1ce446d4bbb8b6e4a2a5dcc5b721c12ed62a585ca9767143c8ae886a96df13348514b5d80ee0372550c41921d529860f382da949f16b465f4a3f9542277c92d8a3e9487079c4574a3983ce44aa516c61904521032435c17502ee016409c47c989a6246a3a9c4cf123d046e08d84c797261d4a0abc52b0a11046e0ab811b16de1f244644157a5da046c2638b6f0f92055a3e8c419126d1f26166830118e51b860fd857a8a530c7434344c7898e046e64f811a898f2dbc2638c9f0a521f4443545298cca2e5c64f8b6f0a521b8451c847314ad1b8626385d70cca2e5c73e86e1193e0e1c5b787c914ba11cc51d47c9a5262dbc3e4886a898f293c5b784c7193e291a263c529149e24ac5278a2d098e2d72516ca4f14862dbc64f8a2d0a2644e450a4a4f8a522dbc64f8a4f147a298c5288a5b071610642d2925f14c1293e9768a4f098e28ea5cdc023006a04e25c8c42b004a2e3609c91f696ef18cc18d4b758a2e48fa5b7d2f316dd2dc61818c8296df49d418d82bf05ba0b6c08b81df0af647dc02e817896cb178c8c846e1a18e175c370914c96c718cc85a4b5f85361832566c38709412b161d9857a9487496418d486b8bae49dc1dc8e7d224d219e929850a909b045c0ba448b8856142a08dc11b0916297c2948c75149d122e294811b091629649798a4d14ce120c78f8a6c89174bcc08d848b0a5221346868e85148921362948d0d14a9122e2948c7514a1055e53187d10fa62f5453285d1063649dc16982d52155046e29492f30236055c5da8bd1099a122a24dc49b1e25122e294815717c22ed456284810582128478983870aaa2f720abc48b109a13340ab41e5842a168a0abc48b109a290c241815f060e2e6c435886713fe2b3439c82c103ca07840ab82dc948713345f8484d891616941c3884d25da2e6c20c8bd517da35245f9484d8b4a2fc45d5843523fd122e2948bbb178e3a145c7411b8236122c68685291271122e2948c75175d046e979811b18ea122a424c5d122f51cbe2ef87038a1e19ba2a9c5d10afd122e733852907ba057c2b08307109a21244f28bb9171a106455782c105ba0b6c0f281e102ae186c244848b0b9e19d412a8703073210f20abd06d0c42140c0c58553020e055a08dd2f3023614a45b98b5f149a290c52c872f14bd2d7e08d852916e6)))) (q (q (ReplayFast.packedGroup 6 0x3f9460d86c5228a455c7c4821b043e482c7e48d9d1ffe01a40759194905f1744958802d077239b41d291a109ea1914417802d074a0f5c2928e6d09ea0c144f4482f82260444680424d860a0cf410c8f271f623f94777824d1f1113765b9882f19c21372680c3050c9a340432051a180763d4c4fbc0970196034c4fb45f5855617d430b519588b61a0a08ac6310c6604521dcc5d1077246fa736c5d11cd946260168645257500b62e88645005a45fe0fb8ca9995215e285fc0f5016942862ac83a70aed421e0dc8c82805b174401686189f4b17441dd91be805b1744016917b0452089c04191a0805b1744322802d0452089c041866a805b0aac15c82b7005a17442bf85790776156c10c8f5b860a022c11a481f89961512016c5d1005a207a68fc0d30a5500b62e8802d0c3132962cb8640986f06e40bd402d8572347c2e88c3703fa15cc114821b044e0efc6528033005a0dcc7ad84cb1ec715140d890869eb733fc2788f5a9ec30c8c46b4f5ba00a3fdc7d88e391b3a3ffc7c4845907da161c070827907a9347e1e390a10ba242a432282b919fe30dc0ef81fd0ae607bc11482271ec20efc65282d701060dcc3a0864d0b0213ac71c90051ffe3fdc6ce80e71a3d30de15b82ab0ba219148bd85790c6a18f4317855b186e086402b8f5a9ec32dcc39c84de9eb70c1411a4a4ba362003439c87e689bf137c5254a8b87762a2a7abc0d123b13d4e0308138975f080c5d74f4fa19a048a7a2d17f0c293c7e1b880149e170ed42274e2d874e123c25b4e139c263d6c1298f529c4717442bc4df79f4a388c7a74d3195e2185a65ece2d1f4e389412b8f5095f3026457c4bd1833a0c5a4dac329064626d257fc04b15fd2d6e16682ea960708fc18a4af986ea00ea26ecb5b15f213745814b5b89b62d6a124c5c504912a7665e801493bb147428b8bd089bf277426f8a9c98bb033c2964c15851e18025ddc32306992a8e2138446891712542454a9d95362a7426d8aa2975f41c45958bae952f293454b4baf824a0baa539c32314e52ae6020807c94d72ae41918a6a972b0dcc5954b9189aa49ca5adc4df15e92d46089864096870c8c67e4b4187d20ffc6cc4b2f824a00ea595c2cf05a200ea545c3a715152bc60688600957735842628dc09573145c5954aaf851a0862545c12f1515288651091b6952f2bc41978a9694c7145c5314a8ba1920bb4167803a950b2c942f68b2094df04bc177462b8c56245a536c0af089529ae28e8af694973c2c55c44d994962cbc5a084d916a1292e52584dd09b62caa531c51d175d297e28b851d128d1f2626687c894bb2b8c1978a8a949b0ca41918a84948f043408786409443065c0ba49f7838605ca3ddc32323810cde19b8c148c57134448440ab80ce132c3dd80aa89af474c4a040aba53e019c265811b0c5627dc05590bf00ce18ac4fb8c9f0236132c05584d693ef18ac4fb806689af135c49389251442230a51fc02f139928e626888ac93ef13444fb4a218b6a4a2a4fbceed128520c626884d7123518ae0338c9f1062132c08d853d240a14b4332831b0c7e0afc315850b144237dc335483180ce2ddc92c40ab996202aa34fc63f096514064a284cf1251083e296853c80cf1954033811b041e1a7c28081b90a8a046c27184e512da24a445d81e719d60e3449b450182361eec27284e310620c6c15f8d310a011a7e03387bb0236083c64f869e8f7742b408d469f89ca2352033c65500cd0b4e0d0854481570ea485d84b9091e15140b890ef0891019e64f820f0c8e019c05592bb063618fc31982d3096a12cc0968387215e08141828f630f7628e49128fff0a161a7c50881e714d91a7e20c8a5f259e27da055c665041e191c03380ab0d3e1b224f4ceef200613147fb469f863618fc25990bb19020e8c4188823244502ae033820f0c8e046c3328a8d0bba0c6c31f84b3087e14f49028ad680cf0c6418d82d30c7e327c107811b09ca0c1432380ab2576138c2d390dd03620d0c143828b0d3e04b48b580668157083c32386650d9227a4107811b09ca138c05588310a0127a664f811b041e139405582bf022e0b7446a40ab862e083c08d84e509c60c6c31f88310b4e02ac280869f948e05e2055c20f0c8e199405586c88b4f034406783428157327c18d82d3041e04b4102811b09ca138c41883070156022c52685a70a82481429645a78962139451f83050c7a18cc271815f036205c44f48343082a4274143828f0516169c34f925114d6079c5064a4d8c7e394c7a2850a948f33fc25b4a3f9686284251dc1b10a8128e64f181e7149928d61b983d68d3f3d2c7ab8e0f1e9e3d840e5804b0d3d140631f883f0a0127a625881710891271611b8cf1046126ce2d68c048bc30bf4641420f8caa083a16aca6105d1083e18d85e1041e18ac95d82cd13d2291c16a92d90a9628d424189b30e5a271251ac9f714722e524d9c5a507222aea107c31b0bc218ac332820f0d910b565268a6d136648fc52f420f8c560afc31f811b0cca083c0dc866b05aa25b42a5923112a10b5678f850a841f0b3415f8a21041e0b542a58be115ba47745ad42d5a4624b22107c2cd05aa18ac31f811b02be199418385070a16148c04c8427028e4a4406c9223060a21ac01e80ad0a7638e421f8eef1e4e3fbc57f820f19b5288651a8a6d14de2d9451045e18bc2) (ReplayFast.packedGroup 6 0x3e3477882f51fd139ee17e927a9ceb0c0c6354e6f863e44441a54381870214148774aa780462a9a732c1f70bb215e272fc3b5096516362d8858c9cb7191433584450bb233fa728c3c509c60f026acc06900d601bc6ac4e4d8a6a06a2725c039006200ac01188269be337c435b4ca780a242fa409ca9d06ea00522a6c5d910250e2612b801900121b7434c8689194e07ac2a683890ad538ce2eb857e95ef043c2834aeb9fc2161c7c04a9395d60cbc5494af3847e2bcc20c8af69c5f038403e4e1f89ca42ba70ece1b1f3a41042c590529c37386c7cb85831f3d386e2c385852085385e70b8de29c27384c6eb4e179cf6058c7374e139cca058c73a4df390ee1ef40f387e093470a3c2fe407b834201ec25885448efb10647094769806a04ca3a1c3a70bb91cd601983c0849704240ac41ad9b7e13ec6dd407b81c6092c4d1807b008e126429783471e9e1cd40d081ad0da21acc0918769020615048e18d508e6b14bc1a380e300f6011c4d18743035901ee0d080e30496268c2a284e31be61df40d0854518c200fc03d817f0e6937d627b911c80f70d1c03d477d81c6092c4d181a10a8a138c6f98c610ef937ce04d8c37111d37c6906829e9a870bfc83f4cdd807e01f24d1c1a10a8a138c27289a31252038c12581a10a8a12c4630816702c61cd25dcc96312de2ee44b64b83813e22ea4d1c1a1105d1cde01091848e6b39bc1f58d428cef066c89d443fa24a1c2a125c1a10a8a138c8d081a123a6151427180f5096230dc63080fd068e14bc24c9205044a08ac21f88370b422e0c12586770e6a06047728ee31db2161c1f48cdc8e6b023c39a8e871d563a4c7538453038e161c96a473582ce3d3c0d48ee51dc63b4c76c86d10b0e451489746779dce3d3c756424b8e6a268c03682730cee1cdc1258ec48e6f059c7a787371dad092e7478453049519de036808f0cee09cc0368df102ce3d3c39b8ed49be33a2c22b824a9347268c6f88e971e9e3b726f8c08f00de19de230867693473b847a78e988cef09dc33b47358b4203140c08735198e182437c89a30dea385c23d83e91dbd268e2d08e5b1e06059c4d147358302030c76b8e5f02ce1cd25c1c5a11be2386c1398e331c5e06046fa8df30c120fa42c58b829c37387470d8e1f0c120fa44934e2f88a638ba719ce4b22ea3932717cc651ca2385e304858b12cd31962c383e918c937c66f88e2f1c6638c470b818108a60fa42c1828118c90f4e0e4825107a53d3e0828f4ea30b00dc1e0443f8342474c2a29205044a03442a08c61230a12c4255864718ba142c21f8870a3bb00e401b91dca40b06848e980fd06c93d3e0c08167008e3d3c0d551dd85ae1d0268bc1811a2e050a86cc09304e2094486c51d38342474a8eccf8505ea3f828e9c057011610242a24f918dde1a827a6cf4d0b0e3d9c2b4900e9e9b3d342b48f90a37f145c4654ae581e22b928dbd1b7032605d28d8c053027146ae07d81c2a34344ec0a480cf0042022a8cac37b061146262c2912f0dca1bf42de4c6598ca0f3c00980190795303e1f38c0ea12b42542858b870af5325e2e88c9685f701ac03682faa29f1754133512988a211da883c0630409440e18081fb21b72d8c17450958c76440c2854fff8cc62a327fbc1951fdf03ec0df4d9d996a0c746ce4fc98b1616147fd4fb186da11640378095030e1ab48dd824722b61a6420f91ab02a2029a233c0f308cd3d8e03490949eb710d46b947778a66061486f43e186d20f843b1c49f0729159e00685670ec51d467c482f51fc9159e8a787571eb6132c00687510ec60b04273876d09020b6c2508621070e077c2a385670af61dda7adc4cb0caa1e22793c0eb00f908be793822e8e93145c3a4422f8ee6145c1174f279cce1dca395c461038e1caa71cc0e9034a29a403e4e0b875e458a704c2c30c41335666a807c9b3b0a4c1ae4d018ba20ebc86d4cc784ee331a628c0af18a132a62ec91ae991f175c6474b33833a2cca653c0e51c112dce84e801495f701ac894433583060cd2395c58b0e5610b2535c3f3008a01f202ac0552165292e978835293d30ac40fa8238905f31e42a2481383ee45ea3ffc0530115137603083be869f0a6c1a744d9851233ca1dcc5571c15093606d85fc805b19142e8802d03f632a2016c02d0ba219148748e6d0c22177c1dc84d9076a093226cc813001a1ffc1918670877317448dc86111a921802126c5d1005a09347318619057213c47b1424d805a0ee42e892b1049a0ed4850857f0aee077c31d84b7024e0aac525803a8557025c04c844c849b20ac27a802d231239b41dc85d125620aac6a485770c76156426c84dd0fb6137c01d923d0a56036c0cd8601060a0cf47f790051f623fdc7f283e31e4e0c2c1268afb0bda401a26fc0990a1513762e8802d0556462427a8e6d089e448c3ed8525060a0cf47f790051fca367480183f914d513666558446855700b473683b90ba24ac426c85570ae60c1426e80d105564b0a26ec30504323d6c15c823089b3462426e802d0ba24ac41dc8e6d074a468424a850b194e48f4287810302be1aac27a8305067a20bc26c913909bd20be7938fb11c723fdc7f284530122062460d827b01ce01bc88344dd8ba215e40ef918909ba46242e892b10af200b41dc8e6d074a468408184f502be20bc2c08525060a0cf47938fb12006)) (q (ReplayFast.packedGroup 6 0x90c11f824501ca11641b6818702123ec40a7867b083208f404e815890df067c0a9883b10de08443fc881a90df067c0a980d5042218043fc88650ba2184a3fcc0d50c0200c410c87f91b85219606a860110f61fd443c85e3065236ba108c0d523e608442e885fc8e371c6c3fc887890c7362c69e8d6a8ff3161c68f42118aae192c2d1886d22f5054e3fc886310ca343c04c832310de21cc1649103110208ac10f9247216a08443ec864b084608fc3e787d71e3615440a94881812e32f2439c0970fee08fc7128fa704ae3d441158fac90df214c3a7486586321d72431c31910761ff441d881d0fca0b244298f0f0f4d218611285a29077025c18c8df91e591fe644187fb01aa00c40d6882110a61ef43fc8219043e212444283190536204418f823f1f4d1fe642987bd035a208444187fb107621f43fc9065102120ee410883b063e0c644084853812e37e20d6cc2b1b25067e0d6819e9077025c575822b107506b60d6878c908703540698f2d067520ee1328cbd0f7920e6319913e8ff30c5c79092a6835b06b406a87f9060242d4319864b0c02185c11482e88ff306b400f80cb01160f7430180d501a600c441c90b520fe198432584e70432180494092c1235639543fc4839803e032c04581ad005e20ec41f8839236120ee1818225035a007c065808b07ba180c06981bd0ff2395441cc4e71de220da3fcc01f005e04cc3a580971a42384c70b858722ae16fc37e86e48f6f09446ed479d9baa15a46f04423813218c428541ad813220e431881ad0a1636020d6c0d3107203543198dbd062e032c04b801f107641fc116822b08460c04132808b23a2007c065808b013218c428680d501a618cc6de83170c9617dc04b802f035a46ac87391b102e639543ce880b0fea218c40d8e790f3d1e763ce88730ff21f7492d87b68f3b025c0b985a90bca39cc3ce483b813218c428680d50062192c10c80d30c6636f4065801f0cae364c41d8661011520ee06a80cb005e007c01881ad1cfa176c15e8231040a0bac04592c109ce04d20d6c5f7035920e685a90af0cb6035406980cb012e00bc00f8301044a022c4ff85fd24ce139c20491ab236205cc72a877f0132025c2248e1d19d220e20d6c1ad107620e641c85a9108520ee04c883b10ca22048288858907716a4430886f16da214a0d6c87b10c621e442a8b6d1075067e0cf81ad01aa034c6238d1f0b0e21f443c8d370632196c1a14d3781aa034c1a2871a9a6b0cbc3394d1f81aa180406a8031043202646c18d1f1b0a160c43c4c478c660354018821901a636f418b871b0fee21e44068587065e35fa38dcd0f01aa00c410c86010e36311c68f85870fea0cbc4054d1f9af617146c24c479b0e17146d7471b81aa00c410c80991b52356c6c18e1b05ea1fd20cfc0d501a6067c38d88258c6636f238dc19f01aa034c38d88250b391c6e38d80d50bf927fe06a9146904b18f46de471b904a360438d819f035a0354069801f006227fc1a28def193e45a46f98205098a35e2412c19f01aa034c04c850b0c7e36f238dc19f0b0206b40698099012e00cc00f871b1a1e34d46ad8d8109ee394c295850b0c6218ec2ce88251aae0f0c72889a2904b0db422c83e30872311c1e7471d82c6069a38dcd0f0b0206b404c80970066007c6a88d351abe356c27d845f03160db4412841f0e361c748a5823d079e446425d83dd07c635046ae8d5719a312c41e148259abe02646ad8d5109f62094784885c904b192c04c8d5b012e34d4019801f086610e46ab83c10cb20f120cfc581035a026404b808d0f1a343c781882518b6334469a8d531abe356c13d845f06da01bc073819e904b343c78180d31b02394c69f8d1f0a5602646c680971a7200cc00f8a59078620946c44d1f9b02394c04c80970066007c1858d371ada347c52c83c31ad2209622483e9104934fe6c080d30a56026452c850b0c7e0fa418b880099a33c1c6878f030b02025c01784c51a7e35bc6c7830b04f63714387915b221e334466d8d7902be05948448d4a9b8b02646e2836d08b20fa41e74f039e0635542628daa9e0702646d480971a76192c019801f1a3e296470f83c307d236942248825887220926d3c3291b29364e18c8c6b1e5930ae18c84228e2f1edc440823f101d06b67818717035a30ac26f8d8181a614b269ec30b1b4d30ae06a80d30c7e36f46b58d8b1b4e0c5c61541ad9ad602640d64c2b8616204238bc64b216a192c6c5809722d20c0438b8221043a364c1328d7704a21d3a38bc5811ad6362c06a80d3003e00c46c085a30396455c31e86dd22b634f46bb8205049e0c6c38b8c2a9a7b362c0e58d6b012e34f406a80d304aa45f438b830718553c0e781877e9e9f00cc00f8845078a1064729885c9ca300cc00f8e630822394420641ad8a1206b442e4f0381aa00c430082191b87370c2c28d809de3035435a86009dcf362c04c8dbb1b86171444191f310f132162eb8c849dcb00e401b82d69dc717545464ee18926142a76fc1f504cd0b1e163811905b93b764ad8471126d3b662f18e8a9daf03ec6784ed5917a237c08f888a9da737bc79646698cd21862762c61d05b53ab60dc853e9d5709cc1064a6b81da29aa753c43722413a6649385b512413a5e2d789609d2723540f389629d1f136c4aa461189b218421f0c04d07c13a2e19786709d0f) (q (ReplayFast.packedGroup 6 0x469a1e9c0d3019606fc08d80d301963cb40e1419f81a6032c0cf81c3037e37bc7968def02350d461a987c6833f02741e9877d1cc6034c06581bd0ede067c3bf8293048a068400f91f7022e0d4418c87af0fa61f143d247d381320d4c40b88190f4e1ff440e81e71c0d0d461e9831d0efa0a4c0d083510ec11dfe04b8c16833f007c018819e8efb1dbc04e801f00621df43bf82048efb0f4c04e808d0c9e0c143be47c58fa61f1c5dd87c48fa70b7416182e103ce20223d7c7cd13ae200a3bece630ede0f4c3e98117013a09140d086170bbe1ebc04b82650132205c40c8815103a1e9c3e381e70ef91ebe3d787d50fb21f3c55087cc8f5f025c13287e10f6a1eb44558aa10f5d1f866fb87e104a2095471547e19496383a3e9c0d301960f4c41f81bc87a71dbc04e80cb005e007c01883471bde06e41028133056e3b4c183831b063218fc1ab823901160f4c72a87a989c612d21e9ce891d463a7407983d28edf19142e8876f1bde43a4796476f8ba2068430c829306a61d8204ec0d501a600cc3248c9f08461f4c04e85d106822a74335409d848a034c0658423037a20fc09787d31cc61dbc3bd87e1108e20cc427809d1a5e1ea23f0c2450846034c06581bd107e045c3e98e630ee21dac241928c8fa702343e9877b0b6a1e1a3e9c4230ec2091421180cb0ede420406a82bd0132025c57680990e9e1e1c3c187710ed60a6c11f84191f511dbe64f875c848b034c065876f048a06f20d6c0d501a60d140d647bd86ae30aa3b7c08d0ede06e4784850f1ca61ef489c87608f7b31d43f5476f81a600bc72980cb0386108c4e6471b9ca6025c017801f0cf705dc09a408d811a1e32186cc9f1e59067e158820482af034c04c8156811b02340198309011a00cc84591690ff21aec411819f0ec2034c06581c3003e00bc09c809702e6395433d875d05861f4c3c881a31a420c34730467b8eaa034c06581c3012e007c017813902e6395416e419f811a00cc0cf908b14b20c220cfc19f0cf61ef438d92811046208473188451106204411f876f10ba1064408882101aa034c04c834106463ee23b7c0990a12143c19186728e37067c2ef8e63108a220c38d907910b91c6e04c876e8cf7067c7318845110602646f7871b0bbe19ec3b7c7030a1119ee410885d083219ec41188108cf70c8c33d471b9f42067a33dc5df0cf643ac43b467ba1021f820cfc7fb033e091442e921f063a0c64197881086230544188424581aa034c26f863f1b7a06b20cfc883110a178c3fd919110410276158877e811b091433d8c9f01aa034c018821908460cec04688110ffa202c180876f15d5023633d8423048a023403c819f1042027440d4423993e42420cfc2450cf6023403c83470fc61e3404ec0d501a6327c19d80310432026418082350fca07d438d90b5084614b43008e1d013a3e4c27d819f0f591f8e06a80d30cf6327c1a3833b048a00c410c808d00f221f43fa8301063e08d43f181f50f6208fc43c42458cf609143fcc3011e0d1f963b7832f0fc91f8e04b87f8848b160433d8c9f011a025c40887fb048a168494487e31e5a1ef44218821063e220c11f87f99c4a00fc07080991f7231647db47e3812e07d409e822104c90916046867b0ff6327c408858105b203540698099012e177c3f1824f20f607d48408821067609941358877063e0ac42ed8885110616dc41287f9048a2ed2412c8770132025c7218e111e9e15a471f47f981c200fc717868d0d1207a47b38c591ed11f8e3fd88111e321ef23f0c7e1012e0d2c670829303be09923bfc0971a4919ee046867b0f191dbe19183290fc51c6e79585871e2d19ee33d8d2d0e361dbc857864b10461d843ae877f16861e0a3b7c033003e034c06581c309ca13a457783bf0eca1d1e1f68c208cf71c6c06980cb037a19ea38dc0d501a6196c41281ac8cf7007c01781330cf6395404b874709ce1d2c38d87648cf7007c01781330cf61d1e06a80d3012e1d2c65b875906861d841948d048cf7007c0178133012e1d2c33d83ed0eca139c274876f19821dd238dc3ed0cf5090e2eb8e7c84230eac155419f900a08fc42b4153847e201420c8802813b02742c285831ef502767e185871ef902360cf80d5011a054c04e8229044621242bc409d8aae3994121871b01aa032c15e82111092086c04e471b8aae035406983191b7a18cc15b8a368487155c1218e651e5915e62fe85a08487155c06a80d306763994108c0d501960af4424822704221fec6d3882082a715e41218843033e02340a980d50c021fe438d8ee68487067c32280cb01aa15e4046824320be0af2121c19f011a15e40a98f2d04860c6a2bcc19f0bb202340a980d501a6025c8d38e65056218f418d833b0ff2219440d4153812e054c2ec91a71cca08b43a34153845208b406a80cb02a60af42e885790e8f18f43178747216a0354069833b006208643fd8821102221f418f8aea8e8f03540698343062d054e6c982b71e5a0c7418d8b6310fa4704442408d81aa034c046831d02a61d1c6de86330cb6220c67e887c8e8f035406983428cf7380470b42438ff218cc32d887c82a702340cf864501aa034c2ab8853108636f4319905f146d027606a80d3107236f2046c19f0132025c046883b02a621bc3a387fb1106208418c8d0f1022218c18f8d671b0e34ec6d48d911aaa) (ReplayFast.packedGroup 6 0x3f406e47cf812609ec8a843cb817a0314229845108aa115c6f18de51bd237b404c919509b20f2c6ed47418e82334a3e6c07101f61aa40cb853b1bc246ac3e68de306d2114c1ef8deb011a119c06e826f051a37644e08dd68f9b101c1ec916909e51f1e0bf8dd08f7b161c6f547b588ae37b23d6cc13250d119e0098de70d5237841b48ded08ce18146ed82290f59004e04680fb0f6a01c4229806f0f7a004c00c87c70f9a161c6eb828d01ba05f40cb81951bd2377c2988c2d0f951f3607d807108a612fc25d8dcf1bd2064c87b84d9182637441468ddb1bbe06246eb80f322611ef63de87c79bda119c3e547bd81f61ed422987bd079e161c25f8dd71b9e0a340c990f68f7b023407d87b500e2114c389914b21da1c943e38ddb0f7a1f123e5cddb0f8f08b46ee47c581e6182c23d47bd8a6237a40cb80dd04de0a346ec8dd70396161c10647b587d60f9c1ef8d331bce1aa46f047b184a20a823d6c5831bc21e741f18ccf250a16f23d3c093230d1e960468dea8f4302446e846e5845637721e5cdeb0b32375c13985811bb2024c0e5915707961b9437a87a10f4711443558de48f43065c1ee852b0a5e182c228847d1bca1e7e21991e08f372c746e74519828e373a233c467198e160c1f482770c1203cc229806f0f360f3c389914b0dd21bac39285bd189a11ec636851922a11e6e009860904ee03cc1f4845300de1e6c392915108f6146628c832b0ce51e6e00c80090c1209dc07984670542160c1f48a09228a01f41068d331bae087c6ea86f384a23762233c3e908a61bcc37c914b0dea333c233836706da10cc2158de48f3308746ee47978ba643723cac5d505623b7a3c9c79315220cbc574479386520c8c53e479195260ca41918a7e8f1f26d44e347879a2a08e23c1ca8f065e2b9a3bfd0f311d91df64568887023e22823bdc43b086a37923b7c0ed13921c5a3b5cba917f11d96229853707ce11ea3b0c10515f51d3e0b8813a85e30384178413b80b204ea210c4350e2e171439186e708411c5e21a91288cf703b41fe89c908f5187e376847688373d8446c43b986460ca453d42ab865229ca122c0fd033f015c045416d87d60f7c6dc4153856e08e204ec12f107d02360468097013a067c30f876f02a605b412287cf0fba1f6438d85af02e61f5c3c885571a42399411f87a4848b054c3b7861f013a023404b802f003e091438d876b10b216ec2d7882910aa47c40bb83af026909163b7815303f60bb431f84df0ee105b60a9809d0eca327c4028d2d08461e543bf87fc82a70274017801f09ee054c1228d2d0265054e0a9876f0c3e02740468097005e007c64f880f101a16ec2d78801101607ec8fc91f1100605dc1d784190f2a04d4155415389ee05b40a98245813a025c0b9861f033e091420d4153813a025c0b681730ede420421181530f421e3c3cb90650f25054e06a816d0846034c183876f013a4204046861f0e2e16bc33d83b90676175c27b8d210556341c3b08153063e1fda33dc09702e61e7c43c8e050f6105b630f809d012e05b433d81770f4519ee0b6876f033e02740468097005e007c2dd85af0e9e19ea3b5c1fb0edd1d3e04b874f02ee1e423a7c12f0f321e7c0fd83af23e105b608b876f005e007c0af8151026604d4840821102da1dac04f874e8423175c108476f8c3e1dba38bc09702e61e8c38b8d208c3f0274696861f0ecb067c3aa461f813a187c38d8c9f08461d943be877a8eff027464f84230efb1d7438d80d501a60cec683831f0eb11dee30f8e530f3631d4046476588461e5c6908c9f0ffa1df43b2823f10391d962f087a68c3f398c30f8765193e1df43a7876b0ef61dc43c18d2f0eb91df604b85d51a391d96731819f013a00bc00f87648c3f398c0cf809d005e007c30f87658266106a30fce6321021dc43a5874f193e187c6ff875c8c3f327c3b58099012e027c7138dfb083205444064153993e054c3bf441b8f9e1e443e687d908320aaa1a8c1fb1091067e0cf82d9013a023404c802f003e0d44729861f02be04cc155841b0ba608444ca877b0b721d9220dc7710ed610643c142ab8132025c20d82ab1e1a059c701461f813a34b43a543d389c615121a8c2d9003e00bc09c8351013a025c0b98e55011a1dec16e82c124d21faa1a8c09d033e0b6400f802f0272025c0b98e550ba20b7430f82c105c2077c2bf8387094e1faa155c099012e106c738419f811a1954046864f217a02343c385bb0b6a0b64017801f033e04cc3bd84cb192a1d92108c3b50555067e696809d833e1e1c04e808d0b6a16ec3bd87650bae0842122c08d0fba16d42dd85af0faa1f2c8fc87d6813b067c04e82450342023404c8097005e007c1e9877d0fba1f3c3e685b50b7616bc3ea87cb0fae155c3ec8e6508321e941a881b902661e443d7809f1caa37921a8c7c705360d423bec0d301961df40de8e57033e1df412281a10ec21e1c3b8876b0f06106416e83530c3a181c2e4477d87a606e43be87ad003e00bc04e8133033e023472a87af0f0e16ec3b247af89c632523d6c01f005e02741e981b90266091404c87bd1cd63a7475a87ad06b20c64757830b100a200c20c880c8f5b025c6ee80991d6a3a74751885304a61ed43d6877f883222aa3bec19f0edf1e1c6fe808c87a702341e98dfd033e1e1a1e9c0d30196070c1e980970bb2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19dc6f446df87ba14dc13a8deb0c161e7c23e427d84ea37943bd845108e9092600982890f4a1f4a104c407041216041ec420984e6071c10686dd0db21aac630908b1bca37841b38f5b1bd50736074807c835709f4124402b9bd6422c1bd83731bc211243bd83f11231004e0158d3300260f740e681ab1bc500ae00981cd1bc60ff41f987ac802709d400984551bd200ac3798d328057004c2288de5039a378c0158de70333101c355402b8056375c00984551bd206746ef819b1b9e0bd40cb8dd319ae09d429b87e31a2d004e0098ddf033206746e78de9041212f46f342098f3234cc0e68de3080e06ae06787fa802709d410487991a661e840098dd30056375c036817d04fe053c36986df1b9e066c6f485350fc606aa3fec4070ff7422c012808a8fc70d243e546df8056375c13a87a102fa09fc36f47998f42004c6e98275041200ac6eb817d0de643146f4827f04e614d48fd86910da60d2c0d543258dea11d2009c275041200ac6eb817d002606546998dd11bbe024413f90c484eb03b40788274841316040e68de3041234cc3788dd30f3210142038de11bce14dc19281cd1bc646540158dd700da05f43bd84750e421c043dbc2791bb11e660e687f4841316040e68de302fa08243cc83d719560dcc6f28de1012a1fea104c02b1bae09fc1048ddf0fc61ff23ccc5811006379c6f587b700061e62401c1cd1bc605f42018de1008a3d8c192c09506491fee0228f62839b00ac6eb87fb1b9e06646ef827f0326374c07888031a660fac22983d50b1637b43fd8dcf0326374c0788dd1012205f40158dd700da06646ef827f033637a44018d3307d61c3430181cc90071fec6e791a108a61fec6e78dd1012205f40158dd700da064c6e980f10332377c13f91512296066c6f488030976379a3fdc4530056375c0be87fb1ba603c42628de9033a377c6e88cd704fe0bd40488afa90070f742048deb133237823fdc197250d1fd61ec8de28fc7433c8fd47b78056375c3798de9080247ec5048cf91bbe066425e8dce8f3300ac6eb806d02fa1e8488046f38056375c0be819b033a373c28dcb471bbd0c968ca8de480571f94015829f81de03ac13acdd30de234ca015cddd044a00ac6ef82751a66200c34991250fc637a45048069043a37543fd814d22361e646e983250de60a7a015c199100a373c6f187b71bda00ac649432582fa064c0ca87f51b9e374466b8ddf064a0c7c048815d0a364542402c199033a4a1c6e747fb8d16200c3fd42a584ee0a92401cdeb0fca03ac62b91fb1bc210041f688019bce31846f147f583261fd23fec1990feb1fd46e747f787fe03b422a8f628fc706740cb87f68f6f1edc0ca87e31ba51fee22f8d328f6f117c3d087b68fef1e646e947b79a66377c14187991ba6065c6e88de908c61fdc0218dd504361edc0758dda8fef065c6f48463050601ac0be910101d61f963f58dda8fc7117c0ce8de908c637440be8d3301d21f943f147998fd61e623fac6c31ba11e666ed8d331bbe0d2413a80e90f3237543798df08fd708846ee42a58c0e0a923dbc09102fa1edc8f647e3898a1f8c6f147e584fa37623f1c09123da12f402287ad9bce31846f047198e02001c72e403181da3d8a015cdd903a63754018802b0e32166415087ad1bc51c666ec81d31baa00e4018802b0612378c26284bf1bd2379c6098719059604023e6c59906111ede02187d68f6311c40d5832506951e7607f81548de3004c22fc2251bb9004e6f580fb1bae004c6f386a908be378c203908f19e23764012803d1baa1e740e587b688bf004c6f387cd1bd21aa46f08dd71bd6161c1f1836908be0f3c38990ed08cf455c6ec4013802637ac04680fb00e2376423380dd02aa065c6e784bd1bd1119e2338dd71bd60a246ed80f30c161b940e582791bc237543ce804f04a21ec437881ea8f6f0f5c2c091570dba1a246ee81eb045a1eda233c46700271aa46f380571bd603ec04584050026378a233cdeb1bae37b46f087e508ce379c1fa86e50fc5119e6f687e51bc237ac6eb846707e21f8a233cdeb01f633c420384671bc51f966f586070f951f8e6ea879d23111f8694285be8f8f0f741fc83d706e637822cbcdd901260a146ed828d1bda01ac13780db01e6115c8dd910f0cda37a429684f71ba2335c185815c8543024c2cc8de300de37ac06f80cf01a2032c1508d3301f61f4c6e98ddb08a6182c13882510f8e435a150c5991bc637ac06f804307da01f434586930b2e44946ed827104a2182c15045978b2e114c22b8de30b3237b22cbc0ff1ba6037c0678043012630cc61887e11bc60fac04086910da61f8c061827b04fa377c6f685910b2e1f946e784c51bd2260429583470a5e06aa3f2c14702222d423f1c0690f8e1c023f0c0ff1ba6010c6f583ff010216040ef868b0d261a5488986e90dea1f846eb85991bda37ac1ff86050b7a3e6c3ce8c611bcd1f860e4827904191c663f080df01fa34cc07f8dd30e32375c06887e51bc61f8c10c47e581fe374c07e8d330302024c03480df019e0fac2628c451bd21a2c34a8a090e021bd43e7827d1bbe37b453a8603187614aa3f1c03906111f8622884531bca46546f147198126060413c8719168e115422b8ddd1bbe37a46f687dd86aa2602386c4550e191f668fd8d328faf377410e8dd48fab1b946ea47d380e2) (ReplayFast.packedGroup 6 0x14d4388873b0f62448205ec00704e6089c6ed402f802603fc014cddb000e09c46ec40078026033400383cb002200a408080128053001c06287b71b9e004c06f80111a66115c6f68455005237a46eb8ddd0fba146a014c4531bc6004469984571bda16640e54007805e001c6eb87a1017a376c00980df002234cc0349101007a011402180291bc1001e3d0802f0026037c0088d3300d21c048a891010d16451400391fb041a0f741e685810fe902f63db8dcf002603fc6e9818101be004469980690e024404345804523f602f46f083eb100100a66ea81d30026034406680cb002234cc01482190b0200ec57c83731bca378c09f8dea817b0ff48fd4013802600be3db87fb1b9d004e0098dd880330f743554013805e051c6f180190026375c13980111a660a7c03480930f4e45442c08a0914d637841b983d7002234cc00c83dd017900be22a8de90032004c6eb8273053e004469987b7005e377c0a38de300ee115c2288ded1bca026460941478032004c6eb8273002234cc14f83eb08a61ef41ea401384760a2c6ef80290026051c6e7818d0b2d08ee03a80131bd6023406e4209808a0fcc3b740199bb637ac3eb8019011a004c2c285871bda378c05fc28916b900660088d33017e01cc03a80771b9e09d46eb8de307da08243f982f51bbe37741138dd5008601f43458019047637b2104cddd017e082403b80750b42378c0398dcf04771f749434209802234cc03a8dd700e609d46ef827f005d02fe05f80111a66082411d8dd70b42376413a915722261a2c8fd80111a660fe420087ac847702340098c7084131f5c05f8ded002234cc1408dd904ea455c889868b0476378c23082088477004469987c700221f62104c3ed07a902fe0468013210900463e5845f0052004c0088518805709cc22983e90b0e1f14392914b228a2d22008c273053e37ac3788dd3030200446f1845318c9004611d80111bce377411582091ba9004600886f11ba60604139806d1bd6182c14f808d00e20fec3868de90056022405f845708a237b46f28c130dbe377c21f8728817f09cc036874c802309cc6f58095017e00446f2837b050a379c1fd87c50e4a45144e5820c850b02540cc8de484771e843788dd303021b943788dd30a6e379c297829f1bd637540e3823b1bc63184203908b09da09261be84b68477114c2c391308417114c1ef899683971fac6ed830906e63784022837b1bca072c6f383fd0ede182c6f541cb98c21f8c6f09195008a37946f587eb1bb6182c3b74019a226442c2168019199d02f614f8806805f373c0c6879a8053374405e8de30f6e373c94380bd1bc6114c1058ddf005e09246ed81cb0052004c14f80dd0f6e373c0c3809100d60a8408191bb221e0d14183815d09ee3172105c2491bb6082c6eb87b71b9e0bd411d4249849237b41058dd70f6e373c0c38091017a378c150810304ea114c6ee84c515f637a417a87dd1bbd08ee14f828504763762142c0bd08a6378a0e5c29f049237b41058dd70f6e373c0c380bd1bc60a840818037051e377c6ec82f50616072c11d815d08b213dc8778de4849309d405e8de308c2082c6eb87b71b9e061c048806b0542280c87682491bb61f5421687191a6509263db8dcf0416375c6ee80bd1bc611840c382a1012201ac50190ed0b16089c8978dd4841700d41058249053e376c13ec2850431092610582490f6e373c0c38091017a378c150827d1bda37741128deb1a66160c1b7427d841600d45574249817a378c01a8461155e37b2105c20b1bd508ee05e8de30f6e373c048818702060a8425f8de7098a37a40358a03047646ec8878c1b06161b1c0af8335068e0c4c6e9420b817a378c22982750b021edc6e78187012202f46f182a11bba08941b78d32817b1edc6e7806b0542082c12480bd04fa375c2cc8ded1bd63744048818704ea280c89284671bbe1fac6ed83290549119e3db8dcf00d602f46188c33049209f46eb8dd1030e0a8404882752376443c10b8103006e0084014802f00260d1418392230f4a125484e852d0bf509f63db8dcf0ff60a841248581017a09d43d38dd8817b02f4699820b0f6e373c13e8ddf05ea117e22f8dd684fb02f46998029005e004c13e80dd051e1ed213ec0890f4502f613e80bd006e1f3213ec68b222609f46eb82490b02119a124c0370611084e34891fa841700dc84583dd0fca423434882491a66082c6eb82131bb60a7c8fd4213842609f622b87988417092469987e5211a1a4435e90ed07ba0a84401820b1bb602f410942498fca1afc37a83dd0de210142038dd31bc2379c29b827d0de6376c10982490f69082e1ee82a1041601f2401cf270417001c10547e58f6e373c3f287fb830e37423f2c7b71b9e040c0a142138f6e373c08187e505120a141438ded1bae377c6ec8deb0b0a084c87686bd18951f963db8dcf0542040c014802f002603743e980df01fe34cc6e9818102862bec84680030d2201f43f1c3ff1bd51f5e3f58dd68f331e646f641cb8d8a45140e582f504151f5614f858b22e21f523e6d1fb07ba422a3dbc01322751e962c9859b0c811e6601b87cc85431e641508ded04ee1f922fdcde91e3a3792150c79904de00a4017801301ba37641388ddb0bf60a843eb45fb857217ea2c8c59119491e663db8dd68ef7061438646f38dbe378c25f8dcf0976)) (q (ReplayFast.packedGroup 6 0x2b160068b2a951700345454a61801a298255dc00d24452abe0068c84954300348554a93801a33ca547c00d19ed29f60068c6294e7003463d4a0f801a283a536c00d1825296e006907081bb003406e403b801a00ea525c00d20cd292608f88c294631e9c0554a23847e172a501c4cb247127fe3248c1c939f190c83449cd855e01ca416c2fd055e07d441649cb8c9241a243dc5db015e09aa416cf59047245ac1b2482ba07a40e427d8f2e85ab003416a478989a22bd209dc00d012e04ec01d9067045f0e8c2594071801a04ac597400d801a01c4181882b045e01c427487888fcf132c65b458d8aa216323c4d07f00e11dce27784108edb0da41ca45678ace0baa3afc5d3187901de09780768eaf04bc63b85678c7e12d2150c10909ee056203bcc770c7e12da006c00d0ace0c04038c78918f201dc03884111055036609784b881af21ec77c4073815e0a82006c82b01ae1db400684e300e61d5a006c773001a399c3c440d7801a31d43c440738ebe036406b8329068601ca3a8c7511ddd1d260978075896e18fc175407380e601d477484bf1fc901d603b807500e61f9a006c00d0cc21d243b9400d81b2035c1a1800d0ebd1f9e8ec8ef4801b01dc03a800d0fce0ca44e590b50c962bac41649cb80ea01cc74349c990f63bda0b6d00102da37024e3c5d7161527061d592de936b18c42738c6e936740c481285c51f7d2666302860b1fb50f6e62983db22ed265e9738bfd243a301a4c1c5170a3a296a4c0d07913b1226e2eb917a910f0dcc202908a910b40ec1ef90468ddb3cec71d81631e510d060698c9f06810296228843708ea1bb4052488189c612e243ed067096d21ee43d84c5097a406a43dd01d097e409a43cc3d1251121de331864110e71254249803a90df178c815486d88ae182423d48658a8a065c29e48639576373242ec85d02fe061c768485d9e0a3b2242cc4d112851cf6048873c81d703ac034827708c2440242bd00d1f923e3242ac89d023e234a429c8df09a223b2049c09304e24542428cb9112511d1630c844b01f21d12427c2fd210d211e31f848f0922298463b4843897612f477a483f8c6618f42cf474588961d14223483b89c6388425c8491026520ce26984870a2242da414ca3112fa05445114735803e1cd20f5c6750dae07aa412c50f2271208e0a8918e90430ac41e3442f885e0c8c41041db83b60b5c3d24821865e260a40ec939023e232240dc945113e047c46a427f9f8e18247f5427b84fe09ec7bc47d98fb2255a40cc1df19c1205e0b08bba902b0c8c8c64811822245ca38ec17f0e39119e02284668ecb03c43b2416d87d205b2407c4271dc11f7e07591fa8157158405540678ac2019a313c4590fbd0ede31383b6901b176c8fa480b8ba6111a404c2b3229d201601f8e2e87db05c41f648039a16198c5b9405580e20152400c0eb18b11fee01088508a0320c4280424986e609223fac51716d51fce355844a8f0f1e1c11b47eb81ee317a3f2c05f21651c76071871c81cb01741ba8441078102860728ccd01410ede317863d0c6a0eda3f1c12d024e3bfa3eec4d121451f6644d89128faf16ac5c047d58baa30f23e6c7a702351f2e87386310cb11f2615a81b506c90aee15d83c68f8f145c69a47bd8c9645ec10e91328f6f104c4e784108227042c08984b48f6b213468447b18d560f6a3d6c64b0aae45ec43692f48f4f176c87447a38c8a454a3d0c4e5196d1e6e1da8d488dbb0e1c6a44689879a40da33cc5d9055e48d21c4c3bd0786017422540c9819230142f68c068193178c2f28c0280db071c03682570092023c36e83890d321a2433c80c9058e07a212ec09f04b9184630886188ea71f243a9893a8f3312c435e479780c233423b7c0ff03851d3614582188e770bfc38cc2e90c661972388c50f1e851c36272907e8de7114c23b436180960e547c880a2855b0ab41b046f188120ef2372c2b506c91b7e0c081a68c1f183c33546c7875638ca35fc07717291af6030920f07851ade61c908a8bf7034461142e785ce338a2cbca590c96448c8b590b51c3e0c040bb81368b17226449f811f119d146e07b80b68a3315a4040915f0731119e1fb877714d2073222fcae5219a274a21fc23f149110b660a8316883f175490c440198fe08040e543ed81ee0f5602c80b287972d8c17543b798720f5a171c649216a0b8c3204011802241141db85b90b662fda1dbd04517fe158482289b286df17543cb433598fe15ea189c5d524510bb62bd863d05d90c2e1db84b685eb155c56242df81f208da150c5db04d90a7e01b802502650a1674792a4805300a47188e1504a238a213cc517179509d628b8bce848f091c4ad84cd1289091e26a925e847708fc1e68fae841b09e43d341ff8586079c581823f2316059416f41d3875212e20e5c5d90af9064617c84bd0ce5051e2838bd10a5504fe0ce852a819b07fc09882ec818f176c53640c588aa064438040c3851e33d205ec41b06520cbc477402f80a630ba004c45501ce10dc27d81590d9608f4123869d083e0024051402980523eac12a8f5e8053095c1298f54802703c4614401196fe33bc5c28b8a800f001c6eb87eb0051001e6ee800704fe377c1408ded002609cc6ed87b71b9e0044699802f1ba6031c06180df017a375402186b70d221a5436986f51bd60ffc3ee8de91ba2) (q (ReplayFast.packedGroup 6 0x16f4374865505ba132c08b8119023a0b6c65082f305f6071c0f08e8306522752179cca107a60bcc42042fb85820bec195435383221ecc0dd816b05821f5c2c0860307ba0b1c2de86550dd20b7426581170232047417d82db19420cac0f088b2865724c44af89530ef225242898685091241b2163c2c105b6159414cca990c4105ae41887b30fae1604301819107ba18742de8aab137e2b443f887ef15221ccc37e82c7013e443c397835317760d340b5829505320cac0ae851f0d591cbe0d081a307a62b1a30ec8310f66064430e89b713020d4c1498e67137a21043978616930306840d183d3137918763d981e70caa0b8416d84cb022e18745c9856e906306443d981bb0fae20c47338ac68377023427183d310ca17d40dd80dc9063228c15b81e71302338416d8a81057e20c418b498183ce0adc1708655022e132c65088dd24fa43ac20c88e08f6731d43d989ad11a2285c7888a27148228bc32a832909962db44c04a41856e0c64418c31d0fbb49f433847b398ea1ecc63a87dd0e72237a3eec1e70fba26ea3ebc1910fae174c1d489950a52113c2719177081a427464e848d2196016490b852b15ed1f5e93687d711be19542658c05106226065178ccd14a120c63eb88df0e721f5c46f87dd858220c23ebc7dd0fad20c65d482dc8faf064492a91770caa132c20945b38caa1344522924f04b914a61d489951962311a0c8c9810a52064458545298b7606442d9898112cd06460468a410322174495881fb1c4618ec2ac8831101630c20c8cb7b1302290432781910fae248c2948cfc96f70fec32a4a41a43629044c08b0b8c9e31ba520ca412436230a3ebc9810fae2dea520ca411062334c4f2863b16071ce40ef8e22948329042d5921b10622dec54f8ac185823c4c54cc47f13c9290690d8981124528f61da8bf8944b17541da91ae93b7177c64b498193021534418921b1302193c54385d5244206424c0d21b1302331c46d86550996276a4efc1f3149526ae0978e2d0eae12d42488a5a930b132c85649819062486c4c08a871956486c4c089ab1062334c5438655099630ec90d8981130a234452089b997da475a4c2c8312436260454383a70776155c4c249ab99a619544d5921b03be26e24d5d21b10622604543855723e20eec1d38b0b130b2c0c4f24981930221240fd8981243620c4560884903be174432390e9130a1ce446889ab1e2228924c2c64f005a26124dcc739147926164dc89851532097414983c693b7325448249819302486c3278c9f0321260690d89212436334c418864f03224af4461925b13b626044ef4cd3a436236a668c1a1022e05ba666d139065214cc1a64cc797221952659c5db18792c0e0468631160532ae0468c4d10fe0cfc652c3a7059e202a3a3c74707d20fc46d84c9586522db2642ca91131e42c456347dd870e1f72126c24d0689226e0fd889a98ff04dc00348319062195258ccf11163131ee0dc811a98ef2bd42cf4c7181121eda637cfa3124d31b6144823698cb0e9496f4c63948e04d20bdc05b00be05ea62cc55722660dcc97a4c57875e138c61d4c4d83f6156a61dc08d187631342594bf98bae271c719812717f13136247849103dd312e157915883df07f40f7803a988f42742054c4599c63d4c2bd4c3b8af618ec259455b811a15ec17685590ab6202a619c5230a8130c663c84b497f34284322808d0aee18ec31a862f17f130be52f9002967313542688b38985b22640d18954982f0ed46598e5e8e8b4a8c2e98c170e8930ae04684e310ca1b6c1e986170bf61802614c8971262027c4594c23926644ac4b24c2189a224fa60dd2a30ba6471260bc5df21f92e765ce8bf489b7254c26d893c982b19cc8cb8bc98a3a2f22609c1af21b92ea687d81e70ef92d2e067852a968b0ec42098053097119a633486168def2d2c8ff8b448cd31bdc3348590901704c45d443898ba60e244054c05811a174c29e86118c2215125fcc7e5096d2fde296854097a313444634a7394e615125e7c41518f92f3614480dc979746542064bb589aa25625d7c39f1c412ea6094803a972b134449e4b85890e14748784b8183761b92413c337104d2dfe16682fd02790cbe19792dc923b064449447d59cf617843c4c195218206fa0c8c8db03221e244788ae1104624723c4c7d5111d064646d86550f120b24197819096db0d340d0853e8fab1f5432a84d5123d1f563ea882f837220ba3fac51d0fe91f5646d8b4705562db419e89210caa132c5b9830519f61f54461925b11512dce097809d108d14fe65d853e96db140432a4b6b815e05da570c32f0e2219ca543ce990ca5211e42384b485570aac54382ab065e2b825aec5d52335276e4d589db091a27925a8c7d5023528f67338a3c96930e1c08b8bcc968f249c4908eed12512d0e1388f78965f06e40ba4b2b837204bc0ba4b1da56a34a2585c4d514792c0e525821525e92bee11a8afb0461091611a824504612bee07e808a95f33b9435b47d384621f4c11a4a499492223a43ec0f9016d0036006887c90ef003443b4873801a21ca3f2c00d0fc9211e00688468fc700343f14611801a184236dc00d0db50cd60068334880300342004af5801a3bfa156c00d05591d060068740818700340614aed801a31fa413c00d104d136600684d895d7003457c4ae9801a2eba19bc00d066d) (ReplayFast.packedGroup 6 0x138c14c8c9512290a6604f889d000e134404f8191011a0d44182834505322a0c5c28ac28533027c0468191000e13441a8830505310d162718caf196234a41cf842a85330a64480430589c60bf432490e916fe075c2ee81ed03f2292c85d429995c2208c4a74267976a19520b5c2af04cd001e0c8848902d6001c62b848282d7001c0b585b5119905ae003809f11a5001e14c816b0b6a16bc00384890322138c5a2809f0c9e315c41d913713422b3c1c383a91a5627945d0847f091a2f4c5ce928f0a050a660b585b5000e12240c884e3168a193c0468c57107623944f28739068a292c0ef8405042a08d4119830506b615120b5c09f091206440038c570532106a003c00702d616bc2128ab30b1634aa212c5af11ce472c44c416b813e250c04f80070836259c0b5896a8837027c475416b8582126c32a40078caa109409b841b0a9a06448fc81fd0172001c46f8d2b09a2195426584891372467a003c11f000e34ac0b544d1813e0bd642c865483fb07f417a441b8caa106c2da8b94891312240c881b509730ebc63c8c3a8913195417d83508733175c60b401b80361bbc1cc448398ea231a212c4d11121106e04f841b084a31d452b44258caa1094268899c884b472c4a1441b943e2adc64689928833234c14cc2c112d625842a5829886a3195404f8bb485e7027c1794345811a18c40f28a4a85f716d426a895285e72e542da885885b70ebc2a940099fc63f9c79180091c69027e5ae809e8577298c3394285960a2ac45de89e720ca2cea04fc2850ba2027c93c42798a3a09e2142c2bb050a027c0c8808d05e621042718b45215a143c16d82fa85e70aec142809f03221954265852921e60cac1a2812f05e50d1620c8351068910662d588b524b6233a20bc2fd05590a1615d809f050a20bc32a84cb0a7a143c87984170b562e5220bd13912210f4e241906c85f70bec3394285813e0a1432a43538ba60e742238aa3213a103217dc7930b561e4215dc09f05760b1e2e8927885771954265809f05760b1c17d83530b56243c5b6879306520b3442d8ad086a7132c8798c9512210bee163809f0576064461587b2858f0aec32a84cb056e185c2ef87030a790aee0c881b50caa132c15d83af18750aee32a809f036a0aec87982c70b560bec92892950bda1054287919118fa1bda163c911065230b41a642bb813e19540c890f3057606d416385ab06a32334560895e858f43cc163834589aa2f8a163c2bb058e233a195caf124d50a1614285ab09b50bee17d912716a50bee6428be5199a2d4a15dc5e105fa39ec0ca825d011206fa12ec2b704b308e411b8d1505160d7204fc191013e097404682bb09c6096216dc31b0c7e2ebc55d42bb813e0974046865509960aec09788468577064412e8655013e340415d811b0996481c16d89d719c2045c65084b508fe38242b2879318290b6e47d82db24b6229215dc19104ba19542658529013e046c04680c505e6045c90389d705750bce25c8cff02f10aee9038d0111f60aec23f82db0e72159439642db89aa29ea15dc9e517ae228a156c12f0e920bac138c3b1073e2b120ddc1e103f207b40dd425d813e06d40468655099609662fa8a7283c30ba4177812b158906ee0388ac505d506d632782470ca905a615b927b06ca06542fa8344818b034406781b5068a0ab205bc39d07a2103204fc0c506a202dc04f81e1111502de0b4888d013f03140b480b7013e19542658b6d193e0ca420d409f818a327c0b481bb14e22a4454a89b70a9608fc3a285cb1512177c04f8e690c2d05ae87a88dc816f031464f80b702d60786955829324fa46420b5c0b702d202f485888e2816f05a40c880b7017a1f7205bc1e105260ae40b58655099614a405b8259044202f433986710a1e177c2d091e118fa297a12cc33d038202f43398e351e6e14cc0b1918f15cd078659c86548377244c4538f1111dd05ae54889b714e22a542a5823f0b9e096420a809f132a2a220b4c0c50bc239ec0ca85f50233327c1a240c5832204648fc8d49070e21240ef83dd0b02180c2b085bd0e621ccc373816b11a203140b481bb12fa19547f98ccd0652132c0d0853f12fd06ee046897111a235241d083b30576209c788897a82d3064408c8d0123f235241c3884903be0f742c086030ac216f439887330dce05ac46880c50ba205a430c82930b664aac4d440c5942a25e43e087bf134e492c12e924d01e6106420b842504e219bc062867082d7064408c884903be34040b5873918ea26220b5c191023221240ef91f91a02174439c81df0c320a4c8d989bb04ba2a920b4ce6d023306ec08c816912fa25e432a84cb0f6632540f0416983221f5c3d98119037605ac32a84cb03c20f4c43282f30bea2d140d08117068620ec0b4839f095e10ac18c850b1fe620a20f0c65503c226a466689b083c323447338a331e2244e4515850f0c5231f44c1416b942a269c04f8655099605ac1e98cd105e506ee08c81910f6619540dd920682d7399c50d411da55e32ba08cc1190f6604740b582c1032207844cd865505ba045c26582f3199a267a0f0d25b12ea195466684cb192a25da0b5c11903221ecc0dd8e671129047608c87b30fae06444c3898f132225cc0f38655099633ac1708387022e32bc440898b1d0a263208cc16b0f661f5c1a982c10b02180c0c883dd058e)))) (q (q (ReplayFast.packedGroup 6 0x193c248834704761ab24c7c85b06c52636355816c92e721442fb882720b11fd665787f5131625ca3fac8510fea149482a455b958a156a49ac46d08e624d24c5cb9109a5262652f9008930f08a476b83648b0f18c41c24585930e16142c38ffc930f3e142c18f8e9303249c49185e51301260e82e8bad08da2fca4c0c8f11d16236a4bec3eb1f09166617f8364892312442cc897d0bc20bf44bfd16b05dd25f62cc849105fa054a4bdd03b07fe36d24bcc2ff21b5257e03083c28b3312442cc822b1dae320a2ccc2fd12be350c24882b703f6327c11b86170b3225de382891c8b3316641ec495f892213c417f89419e0e0972399c921123648ec48c44d7978e0e2c5d5449189220bf426b894109e21cca4a0c49105fa42d478391030c660ba40ef87c08e671ccc802468589ae2504342895e8f8325ac3e089648e67001c3994975889e0dc2248c4910c9e1404278800705fa40124b9d03b12e30fcc6e54881877e21b61b9870490cb00dc012813490c33044177485b81a2036c0df48598d6e168a42acd7707be35d2126c28f04991d1e11b874d06b917c62f8892682db1d1c0b6478986ca1e241ae48538b6216dc5678a011e222c5a423c2f5171520ee2ee92c5089119fe31283df0cfd20c641883ff07e2365a418cda107e63fc2417ccf1011604c417747ef96821fba414c4b10c570e8c31544d389a6256a16ac203096612d41d18129038f0cfc16a406d838e01b475548158bae30f23f3c99920b218247ec423b8fce08ec40a48279fae249a40ac7e722d217dc4938fd705fe120c779882714ce0a9c40a4827827e205680583d9098a3ff23f3c4e51a8508ee17f907f0fce08ea3f7cda107d63fea3f3d1690bee45a417f83d9216a18cc17482eb03f212c440a908f1a3508ee416916905fe1f9c53382a707b21a1c7a1823a8fcf20b48b482ff216a2ddc09f8f4307b208ee11d895912020cbc4a747d78c7a0e122afc63d0aba157c2adc80b05d508ee5418ad90476270a248c4910996350c28044918fae24a417e87e70fae13c42ad8491193e1fba40bc5b712c51fbe3f789448fcf25bc3ebc7d70fce0bfc7839103105a17c649188a90be224823f3c7e70fad20562f18da28fdf1fbc8d288e48fdf469476c88fa8fcf0bfc8b491030fce1fba3f8c5b112b91fbe2fb893d0b6e178c80647e7a34a0eea3eecb05047e279a3ebc927128645a4881896713de25823dfc23f13d909d628e82748d5b244c356896d0fce1efa3e0ccdf12bd1efe17f8f070f7e25ac2fb90070bca25923dfc96b05fe3c1c27391030cb618cc17482eb03be045c85c8bbf19be2ef23ddcffd1f1e161c80647b3899a2ef23d7c4cd0f5347045df455b8192156a3bcd19717dd1ab648986ad12da132c6a146ad92261ab44b647339712301c4cb85b119561244601473180c21e5c01b81348d5b25ac35689248e5f0f641c246f79682126a356c6ad08e6255a0e5cca30962072a244c48905dd1bbe1c7856b0c361282356c2ff20fe13944a082ff0cb618cc175811721711a1624084a1071e2492334c5a90a923b2a2c6c6630f450eee4b0858d12b90c9e24682f988360dd42854201902a205c4eb4141864e050417c41cba10208040e58c9b1c5a0eec562462b867e0baa213c4270a1518a68ed89088c3b04b40938aec8c1b2adc55987bb14ed16f65fd919317e916ce42a8942887f274459f8b3d087e2b8a2adc5f7200d15662e89072880344ec33b81930a8101de0fd80768397432420081cb0c7a033229fc897244e243a19fc63f067d105e04e84168a6719945a8452981e621b226ac0f109a9134607884d0884b14645574077884a027403b42ad813a0ab228fc09d1355122e01b848a8a3315646324513891e431a135c66704d5108622884208a0701a466a404380861462009c1850025136e07b8e5a89ab114c60744d1830a3932200d081080112e657481e089373fc41ef8ffa89230bf42ab81fb0dc221fc244c0611821120e218814905a20baa212c09d15150f9680f8dad07ca405220dc42b1a5110660c88e20875306fc07d8669046d02b61c7838d15f90196056806484cf099c55b437793fa2fbc5658f1116290d0606a834086b707e403082ee868b202c53082ee867f0b3c405830b15890c162658545048d0bee1bb840c85eb178c6ce860c85e72184206420385fa18fc24881b5891e0b520c8c3b1073e202c52587a8813f194c003c191000e027c2448c570caa193c429409f840616d447280078caa080c0da82fb03220bcc0da84e3040616d404f800712be475c65a850f06523ab4487409f840606d42da82f5040616d40da819105e6027c1ad808d060a0d1447d88971046252217ac95f16ca243a179c1b505e619520dac1b50972064214cc0cf182506d60da81910532001c17a820318ae1954265854d0c9e28e4856862b05a621a217ac19118ae0ea214cc1910532023417a833f0c9e19542658c950c550ea610185af1842195214cc08d075e1ebc710855b0252123c52d4267978a27ac7888b068407027c14c826680ef04bc03b84b70406277a14cc09f11d6064404f84d107520a641ad84188753064462b84d086b7138c5b94351833a009a17ac63d059e0b4455086e082f705ec12fc25f19890a6604f82990322001c17a83af18990a6604f829911d5044e0898148853306442688351013e) (ReplayFast.packedGroup 6 0x105e1b182a7096a141c20b440f8452103c1cf82470ea21dfc80245998c7a18cc1e88a36884f0bf400e862b03ea01ec1758633216a0c3431f84ef04e212da1d4c2a9131d01c61a3822906b2149452f8e4f1b9a3d245aa8f32803b18ac0fa82fd061a007415b8c8324f601c408d80c5818a030c30b407185fa007493d8c83032a0adc31581f5061a0b940fc81ed00f619243ea80710cca18c431d8a4b18c501c60df885b075202243c3401d8c5607d418681ed084e01c40fc801d053221cc326401d85fa109c097801d196e105e12386e4803b0bf4213812f082e007426584ef0b320d740d0831d0eae09d429c89588eaf19cc249d1c104f1105e3158423084e283c0fa841709260a64326c52b0a0d105e03d8427082e0bf4783824709de1b92213c62b003a0b9417e831b0f110f0611b859b081d085e5db92dd1761007631581f5042e046c211862b042e283c03d8417043607ec0fa82fd0906007465b8247200a1b9414c80270ea223b447585b511c90a66249842705310076211821700f6105c15a82a905fa13bc85a8631003a03740d78507033a299a00ec62b042e0aa42118a0f056a0f0406e82fd0c5601ec20b84ef0a4a07ec78381df035e41dc533831d0ebe1f0c3e0864d06f60072326c2fd216a1494317862d0c6201ec326839d1a3205dc351c443070919361b8801c87830bf42928988842f0ad42118217066e1a1a10bc7570c9a0bf410b8f070611085e31587570846193453082fd03ea07ec3fd81ed03f2156c10d82b5055208a432484ef048e1a8c8028c3f042e037457b8007033a1d444764217848e13bc84e8525000e085c4ee83c086730ce434347578c5608a403d84110c561d5c153813f22691f0e28b82790b522f223afd19712b11d5e17e862b03da07e4211864d0ab613bc7838a61021e07ec83b85270a1a077c52f801d0f811936315822908460b940fc807b0c9200dc09a8203073e1d5c65b864d081d1d5e31581f9006e04d403d84e70846080c1cf864905ca08a4206864d87a246541bf864d039e19023a3c0830c811d0e1ba919508151b962928c2e8d5b284c6038b271e222b7a315c2fd05d218cc85a82fd0b8f075c04f890311da1f1c4ad457991462294458832f115d147e678808b00a60bba212cb0115562e7c78889e0866b0cd450243c3958e2c4c5f28ecf13f10cd619a8ad2874b2ef41c58b9e866b2c645fd42ff8cc6199c00a881312e9073e00a868f1e8a086c0e74243812e02642244217842e2b7211dc17f0b85078627d8dc682a7054c1fd857882f7198c78f41538af20fbc1fe8db8824b00dc1e1409d9dae25fa03dc07b05fa02744c382ee80f70bf404e807b025645ac372808a813b0494881809c81b3067451d409d80f60cd406c812502a60bfc04e84ed02f6077c78383d90fde08ea0bdc2ff0f8606e40f082e90c7e18e431e8a8d02ee111422191690e5d027604e88290e91054e03d812505fe054c121915903720bbc0bd8c36848701ec095812502a60bfc8ac81b90486097c0bb424385fe45640dc82e90c722a34130817682a701ec09282ff01b213b40a98748824b171c06ccd4300f6036428f82fd024a0e9412184b8824b0364092806300f6147c17e835b07860dcc19a898a86b70274097862a824b01ec28f82fd05de04941ad824308490d6e06c82fd06b601ec3ab81d7078621b448e451f81b201ec39d851f0a020bf41ad88810d591cee5b983bc81b301ec06c85010af21ab632a89288af325ec1f88970866b15e403d83350b8e1ab417f8152866b350c2bc807b005a1cec0978757066a12d239dc07b005a15e428083bd0d4627fa2bcc57900f6171c17f87490d5b213c27645c780f613c459584f28af301ec6a182fd062642b408d802d092320c448e43c1a09e415c2e28fc480f70bf403d43358c6e123c031875f07810bb6493891908e2247a16ac2ed02620cd203dc49100f620bc15a80fb06c908ee493892319be24820b4c93512b211bc4974153a16a41fc31984b105d501ee248882d00f60ba4177830d0c720b3c0988d190ab605a41d18ca502a6177210bc9a5164a208c5f04169892208ec03d82e90c7e12cc27286391a320bbc098863d03ae20b411c82b70af6263448e407b892220b403d830d1cf60adc1018f4502d208da0f9c97d1af905a615b8e7b03da19243a68169059a1d342c8861680f720b4248821700c60c340f9882d061a124411d821700c615e40f68b8105aa156c05985dd06ea34642e3801500f63d141ac85ea8af312c4175830d0c722b1441487431a31085e248882d042e12cc1868202842f20b411d849100ea04c427281fb03da085c008874709fa3464356883a842f124411d8075026207ec4168217046e0aa42bc86ab107621d468c421785ca086c10b836506ba06cc6de46ad8d5605b454388471711178640b896e874f14744a8423b905a124411d82e903ae0bbc1678f2d0262156c1d3823b05d2124431f84b312f213ca1d3c4b106e6329439d89768477124411d83a709e6178473d82b710b606540df80cb0406185c25a860105ca0ea21d3c9410477124442886ad04760e9c0fd80110fea372c4b98a3519d926364c6883a8be317c4492485189221ab432f81fb03f207b442884230ab60dcc4c5c705168d214624886ad0846080c25943a7931621420f9c1f3074e156a356c4f30477)) (q (ReplayFast.packedGroup 6 0x3044012848913d213c43fc83d70dee2602098c1b505de0bac31f86390c6618f41718130836b01d409891030e6204c43fc81b5183604c43fc91030be204c43fc910300ea1a141dd81cb03be436a0e5ca4f235a24fa0e3c01d017906d609887f9220600742658075216a18cc17481df03f2499409a803707ae06d448d8921247224620dac33d017a0f940da895d18520f3472041b58b5a308c49f40ad8f261e4418685490ad6445c1c780ad154a0c7c59841b3952e055e0648fea826301d427841298b7616e44b0407580ea07d4094871900ea1e540948f59027a18fc25982d5070e247404f8bb8825301d400684e5039624743ca84e51eb204f4167880b013e227c481896f170a11bc4a8880f126d01d603a856700ea04a40d984b3026206d458e907f02ad06d66528c72836718fc0da41318746071a03ac00d09ca04c417782eb00ea07b40fd81f90c7e0b4457588290a16055e04f81568263003425884e5026207ec8f8809f075224a20d6c3710e5d04c600684b109ca1242006c01d0382003464f8341018a1c6c3ac87750eba0cbc3b840c5812e02f4682874a801b007404f800d027a18cc16680c5035a197409841ad89da0316006813d03ea18cc19b89e9059e3d6440580c505aa197431f8202818b00347ac813d059e202c0fa82cd066e007419e84b106b21bdc1bd8d290a4a297c05e901307e636aa006cc9f001a031400e809f20fe04c63ed833d152e3f92062c4ed001b327c00e800d20fe02c604f8029920623b416480b0801b003401482ea8163027c05e88bb12060c3c4b6400d818a07b40fc855b006e003400e84b1026245dc05c80b10ba6111c1ac909d0ded04c606282e503da07e42ad8a4b003a0cf400686490262147c114821f0c2e0bfc578855f069e2162098c4b105ca007432483590dee0dec1bf81cf0c820d3c1ec40c585d200a631990b509e5003664f801d0052077c0f681fb03f2292c2ad800d045e04c483f80c48263197c098400d835a147c067802903da07e42ad8c4f043e448c52581fb03be007419e81b305d620fc5a5864d001a0e1c13f879305560c342b840c5813e2474008905d018906ce0678c4f03be192417284b103660d3c5a583d90c9a0cf413f828f055506ce01b833d05fe445463b8d290a5606cc13fcfe9004e3f9a0d9c345055506b601481ed03f2156c0d681ed03f2292c0fd801d0262197c0d985f0835b00a40f681f90ab6007413f8513017206b213fc01d06b212c413f834f07530f6437b434f8c9613ca13fc4b100520b9400e81fb03da07e41ac855b1496077c19e864904fe0d142e08c390ded0d163c98791061a32fa13fc6490abe1d1a014c01d05d218cc014827e85ab18fc65284b284ff1974098c0bd013e22ec44f896f12b6245c0d1834e80530ba486482ef096204c428f82d5189e448c067801d067a03f431f8b4b0c9a00a413f82751fcd00a60e0842f005209d4376413185de12c417482cf21920d1416a82ef003a0d6409892c704710d6648288db24de247a098c2ef047204c425886f706f620ec2268168866f147c89180fd04c90c461558fe4861b1e442d6879285fb1fec0a442a9851e0a667f4829187d23f82147c7910f2616b424d420389e62d1c0d9c22f02d106be06d80cf057906b605e833d038234140b4888e832330b448840298f260aac3c785b70051055e4b689511206258c49b8d2f1175046665a86730a2e2fc2062cc071cee2ffa058c80f02ae00ea038ce770ae2426465f8391177d009e3e18274803b0bf400e927b1906065415b8617051e046200ec2fd003a2e0403d8649004e21fc7ac82ef05d62d6c21181f90c7218cc5628071216a02c4364839d101e11241bd840b018a132c18e8655036503165c0835d226a0aa4062402785fa00745c08423004e322419b8070804f327c00e82fd035a009c114835d084607b40c8807b0cc20c740fc8135021e00dc04f81b30a1632ec2934027993e06b417e82e5004e0d741b281951b7a0a2c11b4027835a0074013842305fa0aa45c080c52269064603d8191040638820d6c01d00f60bf4324909b03ae18fc31c86330c7a0b3c0d6841900e2318c04381af05fa08e20d7c2fd03ae06bc013c359004e06742a0801c8367227c4a888ed0622240a0d7c2fd003a075c0d682a917020d7c062c1b301b901c664491590372009c0ce8540803b0bf431581f5003a2d6c1868071056e320c93d80c50fa901c603d82fd003a0bac31990b50c5607d418681f9158a18f431c863f16b619240d7813f0b3229d403882ad09de091c14c829106f61f9c28686ad04ea001c82a436386ea102a148d1f702f219ac1ce86a280e306bc17e801d16b601ec31581f505d60c340fc8ac50b3204fc31990b50c7e0a441bd850d0f12468c038800714be25bc8a1896885230bf400e8b5b0f120bf403d862b003a0bac0fa830d0c6642d4114877304e210320d7c2fd003a120c03d82eb0c6642d431581f5061a07e4562863f03f607b41d482ad09de091c20b829106f60a641b181af0a561434617429985520ad406e82990dc90a46277840f0bee109c148821f0f6d109e2fb824709de08643a887e715b22b4c9228ade881f086c207441787a220e410f841087530bf400e848300f60bac31990b50c5607d418681f9158a18fc0fd81ed0752109c2cc8219082e08a420786bf0825) (q (ReplayFast.packedGroup 6 0xcc5508387055a09f400e833d0576457431982e903be02f416c841104520b8c19a83c30f6626cc2f1860b1fa50b8e2b78ceb0a921de43d78be885b340a481582032036160c4b242bb806e00e403b8033042e2a842ee800d02320a141c382ad003a192426586f104e2077c16c8b6305d6045c8e784a905750b663c98c1f0f210a1600e828e823301dc10b8379003a027c00891e510f22a5c09e81190d59085e0068077055a09f400882d105d207ec1648337042e0d048ae4217801a09f416882e9003a01dc09e801105920ab40fd833705d6045c0ef84cb05b2085c61a8384842f00e4012803308fe21cc2518217050a337c13342c98aba161c2ce4077803a0cf413e8015001a027c00883a3059201dc8818a9701920b8a164c00d003a0cf413e8015059219241de812f1eb21b221ddc0d10f0d0e8e324928918e604f436442c984fa0044006874905a20ba40fd82c9066e13b432e83418c6218bc1c242c98aba47941644337803a027c0648a97067a0b4480b813d0ed6470435642d18c7e1f5a154c33d104e0e8c80b8fc105520b4494b843515e62762171c4f50fb640aa13ec01107060d048f2827d0e860b8c19b43a9a02e15a47b74359a062407c7b6872b1f290cde1ba801107060d048f2827d081a440c2ee8037029200343a486490996473c1ac427d80220e0c1a091e5220600341ba8749003a09f2186c33704e109f620a833d074604c43c9827d0f220c341c7868887470aac19e882705520b44875901707222d821a0c00d06ea0e0c00e801106820a3c1b1c3750e920e0c2d088790b3a0ba4277821f04360f021acc525003a0cf40af8ca702f2045c16c8359004e4074809902f1c8a160c302843b174d0d662929031203e4054723902d1df601bc230808f01ce2bfc13c8275031e1a5c2f48700826304c41f483f1201d04c6098901e868b391c21d901486831d2437082c989d60b22008c00d003a00440e7d2c1037500460068011063e00e464981cf20fe42d4319864b05d62bc4300802f18d9073e00e809f06fa2a5c28581ce865f0dcc3a484ed0cbd0c7e04c837b037502c658d8ad50162281a094c4a9093a1282008c5df003a0034094801120fe42d426586310c6618bc32582eb022e04bc1888385070e19c413e848109490c460dd80d50c010b9608b82d885931cec1644011803a004215ec28905790b8e5b1813c8253003404c81bb06ea1d2400e812905d6045c171907f04ff177c13f42e38bbe132c33882d9a17209f2164c40b0592247213fc09f04fd0b560128039013221dc1b8412982520b54006809906c606ea16ac00d013206ec09483750e9200743a982c9067a0c42094c633001a02640dd83750e9204a2164c2c907f60fbc1f3903685a32de45be8a9f23262cb2164c88507e20fa481942a996ce2da45949193153507a604f808f152e0cf416c82e91eca0afc2b2804904aa072403a87b903d21b5c31084850ce90a663d48bc4851f027c064827f952e19c213eca5d06460ca453b4271847209f411a40ad815a0aaa0e7c9dd0ce5072e8088fbb09ae072c3ee838b071e2e8a0e5c38d071e2e3a058cf1117f901d60e589ec801b327c00680750cc20074058813d0c7e02f404f890311da227c411867312a2143c28340b1803a02c2015cfc71fd23e040158fe08367027c0abc5f702ad02164b6890312de17bc45d4075993e02141e5801d036602f40fa81f900ea04d40e7810f04e232ec2834271817a0cf40e0852514be15e47a08fbd047e1f620dac56d004e19ca042cc9f036a007403a80bd067a02120f6d19717e5075e2d4896e836701d417484890365073e8cb88f8836b01d427741b38c7a1b8400e81d7067a18cc0e081b322ba02f41238f6b20223cfc81485690a7d06ce3198129a16a13ba042c2471fc901d664f800d00ea06cc00e81ed03f241fc0da82eb025202340424129949604a2042c33d010906d631f82e5096906ce64f800d00ea139c00e81f5016104a6405839f096502764ad81a3122d01d600682e900ea075c00e863322ba0cf434f8271011a02167f48653152d01d600684e309ce171a008c09f152e465c4ad400d801a01d404e854500ea147c00e80850022327c43081fb0b4e034407e84f10ff242d431982eb10ca1e5c698812882630f7c80a412987b217fc15482ab104e3faa008c0750a3e00742d386870021034e09485e0802301d428f912301fa41d403a851f001a139400e85a722460bfc06880cb01fa0274324801105d20bac0f681fb101612b448e81310c2e4b4c04f858f152e0a62008c0750a3e0034272801d0b4e448c17f80fd013a192431f8011078e30742a0891d013e317454b850b23c20a62008c0750a3e00742d380cb010a2b1400684e5099606cc17782491c5a087c41c801101a63fa20d9c0750a3e00742d391230c92032c0428ac5001a139404e84b105ca04c48f8809f189e06ca098c0cf0262169c17f86c88263203c5fb40d38ca22a5a062c0db035e1e1a03acc9f00ea007406980cb037a0cf4062871b017a1d743a58d270ee101d609881b505d618cc32e813100ea007419e81ce836b04c403a801d067a06d488181fb0912154c8f8809f0bee2a5c0648501205506d603a88650262257c83f81b4840740847dd85c52055073e05e85011fc9072e5e3830f161106d648e8153026301d40988f5903ea) (ReplayFast.packedGroup 6 0xaac1e68790819b09e42f2827481931f444a8405b80b6097a062c0cd05d207c42ad40b18b6e1bba038c24700e102b636d8618813b468c30c4071a1722512014c02912b500e649b895100533a144b6401d82d20bb2006cc9f007200341808071013e00740fa85d5120639bc476401d801a0c0404f8c9f003a00a2042c09f120501de1dc878280eb1c0c2a04071803a003404f8301122d00e600e800d0602027c64f8a97005619c2019cdad07e64052015c96d0bc625ba013c09d113d00462048270801b327c00e86490056027c19e8027001a307431690b5152e17041148efc801b009c0fd8011001a077c04f80330cc20ab44b6893712c644ac4a240338022003401381fb03ea07e400e8071006641fc85a80390c6201d40bb853b0a0d01d600e8011001a009c0fd81f503f201c4019870d216a18cc1758117017a0ef43178631067a01d41eb81310e6501d61de81ac80670cf404f803280e3009c0fd81f5001a07e400e833d013e1fe4019ca9700e204bc8fb4027803a0cf400680110c9200ac04f82ef05d229bc31f86390c660b3c6e48c1d1d3642d454b807100660cac138802700ea4374285850706f60dd429d840a80eb027c54b82bf00ee01d40d884810109009e006801100560074324809f067a0bbc1748639183a3a6c31990b5152e29bc6e48071006606ec1888026810b045c04280ad070e129a056c37105a10216017820e8067192431c8dc90c7e29bc2fa80330a8201dc29184df01ba1b6c0448238806717d431990b5025605c40d881b7006606ec1e2808d068a2112019c03301b901de2a08c5d21b901c61de891d09e214040e5402b993e007404f801100e2198454b833d0056055a038c02b07b2007419e80bd0bee3fa47f58291104d002662d8ee91e460424004403984be02d465383ba8057327c00e87f9001a02b4006807705d604bc09e82e918e60bf400e833d0ff2192404f8a9700560f241be83d110061404278858f0f4a1d4401c402b803a01dc09e800d05d202c400887f905d631cc097809f152e01c419e852f0c92021410f802a810b170411b808505f61642058c21b0b42313c15e40778ff2003400e8077015b06ec06a809f0bfa009a03bc7f9003a01dc17781fb015a0f441248070815b4a2441c828d0bf901de31e87f9001a0074097807706e60f443708071923a1404278807080ef4a243fc801d04fd01c619e80bd01a640a201cc33d013e2a5c56e886f15bd00460068011059a04f408d4011801a007400881ce804f023404c833d11062a5c4d94011804e1e54013803900e2003415680ad002241fc85a84cb0c6218cc1758117217219cc287850714c501c61d085588023003400e833d002200e401380ad018a027c93580b100e20e1c1ba8373073a33fc3388a8500ee15242b5856f0b0640647db8e410b8a09545084071801a007400880270072027c15680b1067a02b4062926b07ba0d9c01280710ba60d4c30b84470452088c1bd835907523d3403b8a8480e30cf405880b50ce22a1403880770a9203241c8856b1f6a15bc71f81df03d1032659b8aad13c641945d540c5813e0ab41e88363048e13bc06240ad801a00e400e809f055a2a5c83f90b5099618cc17282ea8073009c3ca801d001a009c056802d123a004404f8a97067a00e41c3837506e60de406480b102322a1486a8076823340c42d68077164103262ce834f09a60316101896c815b42d48f38633241100e600e809f067a1d242ac91e7123a2a5c05887db09d6404401c8fba80ef28346018f1115b501c65e385ed178500e61c78118804f004400e800d007201c40568519004e0e1c1ad839d00ee06cc0648827018a16dc2d68c0114162c7c7888ad880ef1e443c980770b5a0aaa013c01100720034056851900e200740e38027036a03260648334836b007401c833d038e01c428c880f0a4a07b481690130ad2158c0da41ed892609d2013c519067a40c440780270a4a40ba0d9c33d1fd5031641380c50ea61bba08ccbc70f7e2c22064c5e316a616f456840c5a3be478a056c1f510f501de3c990d10f2101c601c8011001a1574038839d07a20b248f2836280e3004401c889b001a007404f833d0ff2247454b8071063e0dcc62887490fb613ac35680b10b6e40a2038c5a125120ba410d84d309e63f3c81590290c0e07b201cc039003a0cf403b8119015a071c03881f5019206ca038c07706e60dfc370801d00220cf40388335078611c42124071803a0cf403b837f06e61b8401c8119015a0034008831f038e1d241be8071051e03240ef80c522ba18cc1758117042e0b8c133839104fa16a465a8ba484fb33041bb4267853210fc1338b650c19085e10187790b522592062c407018a14ac2868027204640bc6d590130c0a0822064c21705d101c600e809f0e920c7c19e9015204a40c4064827d22ba18cc17481df00e109f6203827103be10d484c42178c6609c4203915c815b046403b837f06e61b840068749003a0c7c1be8039002202b410b81f50619085e19e82170a160aa210bc21704fa0cd42d8885317e909f62db85ad174e11b45f54217a02a40c44d983a5252e478a056c01d0159046603b837f06e61b8400683d1013e04644c1891c82330f441974077807201dc10b8119050a09f409e81f50c6609c4204915c84fb01dc0068011042e046414280370072))))) (q (q (q (ReplayFast.packedGroup 6 0x59412782571d2a3d2c086805f0fca06c41b3856122c1058e6be80a5874647f2002c00d021a0bf2001c0890782032c00180d1000a3cd45498f7f014a35f40adc3a306ed053e2288f86800b02946be803f000a3e241d18537039a03de34886d30641029607a80fb1c323cd41bc80f51c3202947c1843b000a3e2407d8f350a6e03f47bf83a301be2bfc35086f506c611f2052c0a5110e3e12052c0f51c32023c07d8f3501fa3dfc0028f890006037c0528f8301ee10cc21b8f87223a13dc78a816302fe053c0ac81030212470c76d414f88a601bc29b86cb047a053437a814f0d9a1d9414b81a881ef03ec79a80f51c3200147c480cf09aa1c8c34c87851d2a12fc2348eda814b03ec79a80f51c320e8c06f843b0096135439287230e0e1a6425f876d07c2028c76d84991d2a057c7a3400581ee38641e080a501ee38640d68f85000603ec79a84530746037c5a58c5d0a5e13dc23a8723221e1a641048785000a3a541bc91c71e2a21740ac40a581ee38640d68f8508a6000c06880cb1afa040479a8a931efe029421980f707763862080ce191afa0e8c0d083a902021b143688293100a1a2c0ad83218e3a3c520adc08f08a601bc06f852f212613dc78a816302fe06940ad870106420d2a104c0df06f2028a07bc3a301ea03dc6be8f3523fa000c0d68f8501ee3cd407c8f7f08a60e8c06f86930d2a449437a820908f614bc385813f1f01082607c83c2835b06b4044c0891c3106b67c68c611f060e8c06f843b035a3dfc07e8d7d07560b947c78209232a3e1c38b860320ed0b9622b82e484133e0c21d80030746037c6648ccb0b1e0e047c3845108ea14bc5a541ad800631847c1843b0136332c6648f8d07460a4c30581ad080e35f408080a50a76420c10484571f0e3e3c8ca85050b1d06b61ec86b7124e165430b40a58746037c7c688050c163362001c0031f1614d479a80fb01fe08da001cf8b00063e140448e19035a3cd407d83b7014a3e1a1dbc0fb1afa00fc22a83a3076e44820d6c08f00de11541d180df030a0ee40d69151075235f407e83c386c63dfa1dcc3c307710ede219843b076d0f0e22a83a301be0ea43928475078310cc1ddc43708763e1c1dbcb871f050eae39283a987460eda1b1c60b1f19022607c80f5046d000e7c5845501123e1c1bd80031c3203d407c8d7d1efe0eac392842b141211041d440039f16000c1b183b99afa03f45a18f7e86c711541dc8f7f01fe0d8a1dcc3a307561c941dbca0910090d8e22a83a301be3cd41b186910d2a1b4c37a847508763e0c6308f8906f21dda1b1c3a31009022622a83a301121c943918a090dce0edc7bf80f901fa0d8c70c43b787460edc70c83b91f0620144438d7c8773358c27d8f14876f0e8c07a87df1af90ea65358f8281130e8c06f8475086e386407c83a91efd000e7c584550746022470c80f501f203dc7bf83a91afa3cd41d180df00d21c943908a090026000c03e43ab87460ea2044cf8b08aa0e8c06f808f01123b6c035818f0e021c8423a843b1f0612f46308f8881133e2c22a83a301be034406580891e6a03ec3ce8d7d1efe00fc03e86950dea0ea63e28f8c814b35f401f845507463a9a044c08f1f1611541d183a9002601a40008d7d01fa3dfc0448f8704a60292044c0691afa022435543a98746037c345872108ea10ec21b8f831f0e1aac2028cdd1af90e8e1ee83a31f120fbc1d2c3e71f062af47c243a387463e341f88c611f050e8e7c283e91f190e768dd838582fe3c521bcc1631e290dde178825384a63de21b1c8051af90d6e2fb900c86b345a41898e750bee03021a9d1f900590d3e32584f0868b19142ec917e8013340c004423b847617aa135c1f7015e191413584f886830cd41a64337a426484466143358342073a197cf1f0cd50cae04f881a863f240c5dd89168623292448d40d781ae2722186c00d11a10c0647188dd08e223aa17ec4b11ea507660ec831a85f7133446542f999ce2282177c0230ed10bb637e809f0b7d0bae3028ccf0b061c4c04f86e90b7d0ba66968a6c85cb181423b42e38d9e443c084815905b313dc29242d19eee3dcc6bc8f7510023d72167c6311c3e05e40e042c98b520e5a15fc7e3096d0af66cd8d9f09f6359215dc30908190ab61d5802c855718d473242a9867a005214ccaf9211508fe45d823f12050a4622884350e290a3e1ef86f2851b03cc86b86fb049e10cc65340d79086035a019c03307fe0fc46d2412580420492117c22f07ad0a1674988ba840b00d4010820484ff16cc2f2858a84fb132c856824684eb3b744b7426d875e04c42bb4269876e28d42bb42678fe2248212fcaeb0895092628b923718d219ca117c29f0491088e14f8512842f0e3c851420f9dfa0ef40b642039ee20fac42a41dd83ba12ca0fdc8bf11122e1446441e983ce45545f381e883f3025c13441f581b618020f8c1d123f507b65e5844681c7038c60441e9a1ca15b20edd0f906bd07563168622839f21344eb41cba37a05d20e3c05f143a04ca040c68d010105460a885c28377123c11741b5936a19620d9c00d03b506c600681d48277016409d41ad81e21dea0b4c36b0841010e1fc80428233123417c811882af3b9488a413d826215ea052c0e7014904c631d861d096d04be0dc90dc8233046464e40c1855e0302095c0fd04d9046614f841a81ab) (ReplayFast.packedGroup 6 0x1bd400d847482bb084c0ae423d800210cc21d83d51c31084e07c8f8314d61a5437a86910da61a2c0a680791e6a03c412983dd00aa0004665815f184e386478a809102fe069c29a8f8b238e13bc76d82ed04960a5c38b906281f33cd40ae82131db6003407c421384a6100c7c284091afa03c41ee84c51f16084c29284f70302057c11e824b1e290b2605e8f8082bb0154009410384a60f7402a800102ba3e0c030840908063e140818331038a05160a28f8a82073e340468d7d01da057c0b88e191e2a00fc402868b0d1a053434c80a319ca10cc7c38375221212e417e80f902063b6c0c38df502b1057612983dd00aa00040ae8d7d005e3e147c6800d06d2114c09b815f02e23864025843b15fe03d4147869b04161c1c164415d80aa000403480ed14d61a2c88d814d05e20cc409b81c1037e3e2c0be8193032a115476d8f1506723e0408486c30e7a0cb447c851102b90bc60af8171184e386214bc0f11afa01a40228a6b1c721a2c34883470da6069c235870104de0a5c7bf903504690bb61b78a8c84a7094c02a87531f11094e02a84ec83af1744783927880ab094c7c2805506e6075c845405585da35f402a8f8903ae094c7c28f83195e0a2453586950dea0a4415242ed83ae00043ff429587f63e32129c055041308247c441d780aa3e240eb829504a6101417682f10a6e14c479a8321854e3e2a178c09f12b50bb632f87b684a7015412942dfa38e3b6a14acf891f0632bc205909f1f0e10d449782898a6e14c479a90831f15075e02a8cb10511015624c80011992332c25884ad1f060a54273805508660b7c6be802f1f0a3e34176828f041616140eb82f10c1e08c2178c001093212b42588f83052a015421982df1afa00bc7c68f85051e082c27382ed03ae174c516428f86d21c3c8a586d90e4a35cc7a582291efe03cc305828e83af075c74b896285db175c51e8ca9257d075e2d581d685bf0a846648ccb01da0114535868d0d2a1b6437a876d072a0e6c7c2836706d63e1c7c68099232a0b942b48f8f1e9630fc2ca87e4852b0b7c219829485bf12c47c182a1093200043ff8d7d008a29ac34686d90eda0e547c2836b054b1aac7c342a180020f7c1f98f85005e35f202ac29500aa139c49b80071f1901562588f8300aa3e141b4845300de0f74000843b086a38641f6805907aa3cd40af8f15012205fc1508d7d003604242188eda854305fc0788a6b0d161a440a686d3034e14d47c591c71db6130c27f824a80ab139c2588f830002101c6be8f8d14d61a2c0a682a1087610d470c8f8707da0f5484f8f3502be049c27b8f151e86470c0bf80548543001c49b429589623e0c24c8001052a3e1401786ab1afa3e1c1f9804514d610d41b582a0852b12c47c183df05290a868a4868c852b0004665891909e6007421d8e1900b23b8c05a428d89763e22144c52514be3e2a129cf891f0a082625f84bb1db6471c7c541eb897e3b6a0d6c4bd1db506a602d823482e70d1c6be80ed1992332c335805d00021cfc2228f4b04c23dfc86c8f7882c73e341a38f8508a601bc7bf80f30c16058c7c78585054a0bb437c41639e2a0d745998f8b0316032a0adc27b0fed05565478236828b131476d4101897a3e2207ec28902a903e608582fc81eb039c30f80a281bf0fc47c640a7828a3b6a027c45708aa3e3c26c8f8a80373e340008433016a093c053822900363d2c7bc8391072607240f5401b84523d2c7bc804f0ad2072400d40cb8122029e7c68f7f0c162d0c146409388760d82044cf851f1e161466786050fc1008600081490042022c2038f8500de114c0788f151d2a041c0b0805f227a3e0202fc6831ef100c6204805715f608a44e24013801a04da001c00d0271000604480031f1600c479a853508aa0e8c06f808f078211d439187210e4e1a64369805f09a2028c0008049007e004c7a58d7d04523dfc14a80a680bf03d4018c0031f163c540c580cf01a229f470c808f01f635f401f80ff1efe000c7c5845507462d0c018400588762d3c57f400380060e8c06f805f1e6a04040028f83012635f453580450d161a34348814d0d321b4c78a80fd15fe38e40d38e190a5e03e48498f7f09ee0d240ac8f810212032a07ec08900be03d61bc8f348127017c79a80f51c320de40028f8301ea3864001805f1e6a040457f8697029a024c4088c5d1db60a8478a409381ea38640028f8315fe1a7436980fd1efe000c02f8f350202037c2f38f8080ab05640848eda800b000c02f80931afa03d402a8f8902b600140b9415b80be3cd40498d7d01ea386402a8f8906f210241d1888e80ab024c6be80f51c32017c79a8379012635f407a8e190006017c79a810115ca1b5437a815b00aa0dcc1ba8f851f0e10dc26a415b80be3cd400181010a6e024c6be80f51c3203f47bf825316ad04060c181811f02032e4088eda80ab03d470c80030c6618fc0658cc9199601240238f4b1d2a043402a409380be3cd403c815b1db606040498f890a6e058c34886d321be0de416f8e18812701e402f8f3518c23e1408080f91efe01a40ad8edb0302114c06f80a51412024c7bc415b800604448e1405f80be3e0c06580d115263dfc0678a7d1c3203ec6be815b086610dc5c38f8680bf032c0688a931efe033c53e8e1901f635f400186330c7e0e8c06f8cc9199610ec78a8c2705e2)) (q (ReplayFast.packedGroup 6 0x39c05186a10dea114405fc4cd08e9023e07380031d2a011c0478d7d017e3e1c3d58ce4817f023c6be801700063a5402380bf03e630942198b86811f031400bcf8301be3e0c57f869b0d66309c6be80031d2a011c0818f89002e12640848121011e3e14203800509d9023e57f869b0e0e452c34b843b011e01bc07a836904160e5c33a81e319bd04260018e950127041c78a401795fe1a6c35980e7008e024c00b812282072bfc34d86b301ce127c4e980170125040620286aa81eb114c07a40f78a223e2a07ac43b07be03d2062c001006102fe20186aa80ab11141de40058002001402a806b80ae040202ac00506e6422c6be80ed00063a54020852f00020f74201807d1f1a1a4434a808d0da61bd402a806b08ae03746368f8e80d70234000847b0f8a18147bf80bf1f1d01567c4852f00aa3e2c2a184bd03263b6a02ac0031d2a066c0cb8edb00d63cd2002c52f00063a547c1800500aa05f40528d7d14d603b434886d3018a11547c5853b1e6a038678a8161034d03167c68d7d14d61a5437a852f07e61c543e2843308763dfc0d48e18814b00043fe4055800a3e0c29780550a763e2c22a80a51afa101c2788f0707b1029653580530d2a3e1c37a879f0e2901560028f830a5e000c74a8f3501e201546be8a6b0d221b4c89d8edb00d7004c36f4055880e1aac03580551db501ae7c18f87086a114404a80f10a5e000c74a800100d606041998e19012e0f6c0af8a79011309bc06e4061a246386202cc6771db501562038c0a80a729ac0e882908027058478a40059f063e240018e95093e3e3483f80071289000e001800500c2043c2598012800701847c180051f12000c022c3f51f19000e0018f15011201140298d7c808b3cd40308f83000a000c02a852f0002011434886d30e3a386404b805925c60f5409a813303760cfc062408980c23e0c002800300023324665823d00a635f40708e1925c60f544e582630e9e077409d405380a600340994045808a0732030c0611f0a0014104406180c2000407b80a51c3203842198437011103860028f8907fa201434a86f50d221b4c07080550a5e11d42288f8701320ddc78a8f7f0e3a013c79a40a5800a3e240818d7d01da0ff40f880a4820701840008100814b000c00083d5000a3e2402a852f01da0ff401f402f87ba10146be80ed034900160818109014a00147c1806109620dcc3f484dd0bae1fca002c0a50206000402a8003000a35f401784510549042602a800100060f5497181030212138c25887b08213000400183d525c6332c4e581368207000402a8003000a35f42978f85014a07cc22980ed005e3e0c2588103086611d407c8724820700bc7c180ed00060154297800118be137470c8375100a3e1c34a84370649029602a84e30027000c009402f80060154297823d14d6074438a40058ffe138c009400380aa14bc000815f000a386402c81711e6a3c54048817f014a3e0c07881a70da228245358d7d02063e2401782a100063e1476d806f06d2114c0848212820701540028e1902e2207a052c0051c3205c479a8f1502fe057c02a852f01e2069c3688a09014a040c6be81f323f9040e0528f85000a38640b88055000200c47c48543097e0b7a052c0051c32016400080a501ef04046be40a5800a38640b88f351e2a05fc02a852f02be03c40d386d11412029201fc4330882053c23a400580aa14bc0028f83020635f401f8f3501ee151463081f2807f040c0028f8302be3c540d68d7d007e3e32086c1872236053438086c319b609bc196830706763e0201fc187007e0ffc6128805086610dc3458f87029a37d41254103800a3e0c00080311f12040c79a916b080a3e1423c81ea820701540028f83000200c41694101880a022a002c0e702be0154297800102023e24081802f0ffe3e141ee84530009040e0af8c271af9000e3ff84e30005040626581011db6040c6be81130005040e78a80550a5e0fdc40286910da61c7423c8f348203132c25f8f8500960e1c04d815f1e2a061c08481010866028c34b814d02b213dc84e844882033c5402a90ad0096057c297810101461a6c34b869d225a053436986c319b61b7c6898906820310e4044d1e11f0d015602a80891f1214dc79a8101064101560808f8b054e04047c580551e6a043400181031db5043679a810d1f06094c1ee8d7d02ba06fc0a38e18837f03c400083d5034b10cc2208f8708a22c8a0aec15d1e6903de07b880482bb057c6be80891f123c540bf8b0e820302247c4805502ba057c0808edb000635f40df81a51e6906fe08081ad88f23b6a0d2c185161d0406044810082bb02247c4810d1f06018402a81c50359051e1bc8894821b02247c48055021a3e2c2988455028e3cd425e8edb000635f453584670d2a057c37a823d0e29051e0868f8b01123e240d680550002064c0018146821b02247c480550002043479a819702ba3fbc0e18cb704f90576000810d1e6a065c0a3cd7d05e206fa086c3870112094c02a81031db6104c001c10b00a6000a081c18101123e2402a800d026e057c57282e31e2903e64038d7c8113094c1ee80550002040c79a80f101f23e0c0ae8d7d005e3e147c6800d06d2023409b91b102be0434087810b1e2a217476d84c51f160b8c0d2834709de193c044852514da051c164421381e21b7c00286d51c32) (q (ReplayFast.packedGroup 6 0x6c7c380031d2a3e0c026836b07de10d424f83951d9a1c2427b86e31f1a001c270852f0511003e052800b800a3cd40a5801b1f0e3e141b680051e6a000476d800b098a12fc7c58f89032e14ec19881c302be003c04b912307ba3e340b182eb09b23e3a007c0171c31002e6be800b1db63e1426284bf1f163e241f580051e6a14ec0cb80031d2a010400d8f871f0a03b403e868b0dfe310c313400b9db610cc00d8f871f0a001479a8437086a38647c187eb02be3c5400580ed1afa1aa425f8f888017061c0018e9500363e1c7c2845900de001479a8095098a12fc7c58f89032e1aa46be81f3008201f40b9810d0d1500160098f830016001455e800b014238647c2800f224607ca007ca0901e2000c74a800f157235f2002c0050a6a03c40c280031d2a1b44070401381423864002853500363e1c22d8185086a014c6be80df070e03c423a87270da6069c0af83da8017001429a80f100363e1c22d80031d2a0f740098f8500163e0c026836b086a014c23a8d7d0e4a101c38387631f11002e0098f8507ba028470c80050a6a06140018e95000210146be800b005e0082009c00500263e0c018828c8027006c7c380050a6a014c009403187ba028470c80050a6a03c40c28001081203e43688725007e069a010c15f18bd004e6be800f800a000c25d84c500423e22005c041039a29a486f400580363e1c22880051f12002c1ee83a5000a3e24022800b80623e040c1801b1f0e02540018e95001635f402080e904f60142005c0311f0203c4005827b0025002e0028f8900363e1c0018e95001601bc7c288871f06127c007401380623e040028f8900063a54009818300363e1c04a87010d9a2b92028c06921a6073201fc15f007e317a007c43500363e1c1b580031d2a01341ca8709001e004c0914031800a3e247c5801b1f0e000c74a8001014203c429b8e19012e29b47c780311afa010402983fd039a19ec7c1868b0d2a182402e91670dea3dfc01f80b500b6093c7bc8f4b039206aa018c0051f1200047c580a11c32025c5368f8f00a203c429b80311f0a006c7c3836d1f1a1814667914b0e4a1d92018c001012e29b47c7819d00363e1c01880dd04de0a1c7bc8f7f0a52182439481690dd63e0c2f98373080a3032028c2951f1100c600d8b33212d001602880051f0a00c40628f828063000402880051f0a00c41f58d7c80a3000c74a8f8b00a235f402080e900fa1a2c0a6911b00363e1c0028f8508b201bc04a80a11c32022476d81050302050c3808061033a3c547c0832d08c902267c580a11c3200147c280031d2a01446be804101d201f4345819b070a018604b801b1f0e11640378095000202243804051800200c400d8f87000a3e1422c836d1f060144047872301220f3c037809501e21c5c1ce86030b0209bc2f485ff1f1d01467c1805100363e1c0028f8508b2000c74a852f01e210d402984751afa1c8c34c878500c1024600d8f87000a3e1422c870f22961c94047852f01e210d423a408f80363e1c02cc6e705b2358a028c05907ba006c7c380051f0a0db422c806f00063a5400084091afa3e34078804100fa023407c868b22160f3c2c28a6d1f02060c0284059800a3e0c1ee8f851f1a016478a405f811a000430586051efe2f347c74059811a006c7c3843501e2000c74a845900de0004083816100b20b947c78a6d00be3e0202cc16102fe041c21a804d06da01bc04a87250e461acc383867d221e04841cb82c50a9e48c40ac400580363e1c04a80031d2a31847c1804d06d603c4228800507ba101c6be8a6b0d16053478a810702fe11948f6850304823de2002c00318c2422c1be8059096e001202cc3d91e0e13ca00dc0031d2a006c79a8059011e386202cc0b30036000c02c8d7d02ea314a02cc0a31f060164287801b1e6a000c74a841514d61a2c0a68f15020e05fc0b0906102b1016600d8f3501e2000c74a8f8b030a14d407080a31f06029c3688a0914d635f402c81991f0901660518f830da228245358d7d1f16006c79a80a700061314010c0211db5013e27b90ee8037026400d814b1db6028c7c18d7d14d628246be80ed00d205547c0818d046e013c028c7cf1ef1006e05f8e1901463e0c05380990002014404583dd080e3e147c6806f06d2114c00d828f079e16140618f8100b23c540c480ca80b3026400080fd09b2051200dc0a7000202fc70c80510116101c7c2845301463e0c1b4806f07ba000c74a8f150122041c00d818b030e01647c540c587c63e32051c0031d2a03140518e18818b11045c340a7814e02fc70c80b388863324665866a814f1e045c38f8300063a5478a8107017e38647c480010166057c4e986af029a031479a8371091613dc0ac8187014d03160018e951f123c54083817f08bd02fe0018e9501473c540b280168143000c74a808f82ce005a00cc25704ee181c050401780063a54049801700063a54023808f1f1203141ba8019014635f4612880508661a343588123093202fc11a806308220efa05fc0031d2a011c0478f89018a00640518d7d0f3e3092051c017018a04040518433002e2e1c06240a39f0a114c0478f89018a006407380031d2a011c051869b0d421acc37a80bf024500661f380191f0903160478f8901ce000c74a80471f0e10dc051869b0d66048c14a80031d2a011c7c48f87086e) (ReplayFast.packedGroup 6 0x2742ed80a3014a0d6454640a58c861e9c19e40a3813a39d432187a70bb600fc2db866b017a344204ec03f013222e404e88ad234a22da04ec03f013222e40098a551169026601f8b5d0132174c4558681115a004c88b88b4813300fc5ae8099116a0f642d683cd1a462a3204ccb5d007e192c35a8e1f0996085c456403f924a027448288db007e2d94493403f807e026446d809d120a17448c885df0bda184c4918227109100fe04c800d000e236c04e8905007e2d9449390b50c5e2c0a04ec03f01320034003865b060645a433c8633124622a446d85510bda0b0451188f1215217dc04e83d900bd02761038c8705ed026601f89210132027418191690626248c49385a905e90276482809d124e2d9446d409d920a02647d0925d11b50266490800d000e22a40f38bdc812f0aac40a408f86524aac1a6829d011d024e9378050806300c421540918b3606ca047c2c1232244e439c90a708c606148b840898cde143c5e785c880d70fcc76040178c9642d435a85d1002e352201fc09f1251002e0358b5d09ce31e44b684e718f20034005828512c6138c4ad854b007e4534044403f89ce31e4006800b12c600fc035899504461054018823f18cd0226003803922de3272005c06b05b634041d7800a807f139c63c84e312b601ac01f82b124fa49fa01fc4e309ce31e4035800d0f1a00fc003828519c214cc481406b98f2139c271895b12de27cc4b6403f8ba209b2018c05b21dd0086010811b005f23f48a088d6804322648a0888a801f0034003c00f118600fc469800708e6232a009c64b1c3d001e0038013007e023c469400f8026001c01f88d30112024a003c03f00d62314003809f11aa008404c8661060600c2003c0070996003c65b8012801f230401f88d3117a0ca417c88c1117a00fc469854d2326233a003c06b118a00fc4698007001d008601f88d300d62314007c46f1185001e003800f007e234c0108a5909d2499c4678cb70c5e17944608e65005d003e003803f11a6024400788c31cca18bc93380208123001c01f88d31142024446185b10139024601f88d30122230414d92ab1179024604a802080d700fc469809111aa01ac5e88650812300fc46980210112230c04888cd118e133c0584091804202244618091119e0f3401f88d30b6217942eb82690bee4132044ca5923a2233c287803f2286234a01fc03f0112231c00980a3119a008401891d5118602562748cb68113029c4628089002606d427380a5012a025a053c0ad00261f2c05340ad8026174c95092190cca07ea053c0a7237e174c00992a11ffe18dc2928c810d4a423c02140a78ba61d5404f88d509ca1844968408988660224465802d013e235427280a5996e00c2051c02d0043231c46582fb0902008405088cd09420e4446285d316e902862e88b74813b02444674021813e235446588d3004245a497488ce8043232c4608021232d026646984711195025e8df8672812b027c46a88bd065232dc4604093813e23548df91430d76233a044c46d118500c646088cd118a0224467809309d20254463866911a619843db88370bbe00c204ac841104a22f2049c089119e2334462911711850226466864b14b2230c04488c5071a4292048c8c30c96024446280931c3e1a0446340938aae192c04988d31c46352462c821d1e0d024e465927f0bc62342048c5190bae1eb2047c4e5011e2fb48a1408f8d6a233a044ce1f118d003e2d885b7001d01ae2dd85af0b6a230c46791f9119900b6016806b0ba2151430c9279011221246a484df043631843189132811300b42e8806b186602b2040c08108b6118c8214081a07e1174825407d86220f342c5406f819225b2016c02d00d61502016c02d0ba21914296819d065d00b603585450ba200b495481d72372006c300402d80de00b4156835300161b1a037c06f0ba2212493c406f8ba219148e7809d155101ae2e8861900d6089c11480831d3501ae0358e230c6a2e5a035c5d11cda068432290e9013e0c7a034c9371706227a030c1970a4d017e2c2885680b7198c2e9922b0cd501660ca885b1fde1e1a029d2e1076a084409840518a2e12042669237217219bc339818301e2115c14187610991013640d8c7e808b0fc46a34043a24605da01fc8bd1dfa4a8c2ef9191056e2302018d191117900be5af88a080430ca445e401b8aae15dc00bcc610f79004e04f88d4801f23342a688ce80170f1c11485d122c628b41bf82ba800f195446a40058aa217b45114003800e3f243dd4001800a3cd4009843300023e0c005800f00363e1c21b8e190fd6332c1b9805d000e35f41ee80031d2a0104076807d0d1a1ac40af8f15020e048c24c84db0789004e0038d7d001e0f740018e95008203b403e86950dea006c7c384511f1a004c7c480051e6a11d423b85311f16065c02f4001801e0f740018e95000e35f4020808100063a540098f89093e001c6be801b1f0e0dac007804107ba3e340218f4b00021b643588395086610e470c924902be024c4e94013801e0f740018e95000e35f4020800b000a3cd400d8f87012a00042018f8d1f0603b45358053086a023434586950dfe1bd46b182e509ee3e3c35c80c31f163e0428a815a801f006c7c3800f1f06001c6be8a6b00a61a2c346852f0dfe016407b8d62801f2af4005400780160004035800f1f12)))) (q (q (ReplayFast.packedGroup 6 0x9c18989168053009c48b8029006200ac0ef8809055e107413a402b805200ac0138679122d00ae01389170052258c157896d128a0034003912b126e0b84861881a805300c44b6800d000e22ec014804d047e0954015404d92da0034018894500b6013414285cf0c3615444b491f1048e2b32026c00d000e0134052405b801a001c01881df0056077c06f4029917625b401481df00b608fc12d405b83be01360068007006200ae08d881b05c100a6018896d0052046c11f804d00b600ac2e6405b801a001c4b688bb0062046c11f918b12c6174c1568075117501364b680310052046c11f894512b624dc0268ca70bf211c44b78e9b2332258a026c03112da046c11f800d1c1a0a140188027122e39b413a40299176003440d8137009a016c01480b910fa00942158e8d04a23aa2014c00d103601a422080291c660a1202dc00d009a22ec02d80690886110403ac25b12da00348da828480d3003409b881b00623a3414286c709ea1f6c763405b801a04dc40d80b9004a10ac750403180b60324006806912de00b40188b5d050900c6034896f005a258c006803100b624dc4b6912b02322512034c66300b624dc018889f001a001c4b685e300d21e8c4b1854b250602244a2406992da178c02d8031001a01a403a851b009a1c44337407592da178c03a403180b600c401389170372021404d848b014e123484a40a7801a21aa04dc9510136251402d8027122e24dc4b6883d0a1e0f4a04dc05b010a00b44b7893701360ebc237803e81370214018878d02790216013891700b624dc4b180a7010a0e34494800b2159021604d8027122e029c90c848d010a04b40dc805b006225b4006817708360c9c285826106f638848ce803f22460c7405a8cb5050a107c4b7409b804e245c0dc805b126e01bc0bb809b0879029e4b1805b126e25141c88945004e245c0dc8481060a1282042c027165e245a02dc031004e245c006800700b6273445d808512c602ac0704085804e245c018805b0c8a217c2eb91cf0c6a2544647857d128a0e1c4c285a480b70034003805b1a5623b202dc89f0062003400381171036271c065896300b6004c74888bb0bb641ac659921906162544059815080b725b408b800d1036271c4b1854b0196191c3d392bd050a029c2b64031801a03740034029801a0b84003402780b625444b6802712c6152c0068007090e1cb44764027804e02144b7800d000e0d1c016895b005224dc135889f038228944a28137101a13d43ed8e7e8053016c4a8808512de00b40144027810a25bc4b6805b001a0d1c45d80ed126e01bc07380f5113e01a4925838701ee00b4018895b004e070462a91ef01723e9440d40f7917600344b1828524c103d6073805b01da24dc4b688bb010a25bc4a8800d000e046c0168963050a152c91f806705c215bc5a4894481cf016c076806f12da02144b7800d000e004c11f80e719c2460c4b181df109225a2076c96d117602144b7800d000e174c07689630c8a43a400982c3149a0c3a050c117014103b64b6808512de152c07380ab0e89039e45d800d000e0386748801281bb077c06e40df8026003405640d3822e326202dc05b12de02164b68b6511d9016e0698085001a0d1c02d80df005a0384073889f00d2009c0b7881b091a219a073c02d0235038641080df81a6021406f88bb24564b6a06fc963001a001c0f380dd8e7223b2069c00d000e034c100889e81a70c8c0068341000d032e00581d2819325b449b8951074e1fb204ec09d007d031622281768063480401840bb813e1e2c88f800d01762a3205fc665055102d610183f310a902ce891812b011502c601d92c1026502b66708006814f034c01f408d826e023472a8eb8814b338400940a1800e275c009409d8e0a28d40a94099a2d612da02bc08b00ae12da049cec50add00be239803e804300345294013805e23ec009800d000e0084452928b11fd0086042809d001a001c8b488ef0042240446b82b10e72077c8a740218132008447c875b012623d4239800b007d00be04e8021005d027647e809d0bda23fa04ec02124fe23e204cc085013232dc477409991ae008493788f88043021401084e9196e23bc042802109d214f441288d6804302143218021013a02642eb91ce81330034003802111fe027404c88f5007e004c87188fa813302142728caf195a0ed408b88fb22f2026204ec8f711fe00fc009809d11ea438c47d802d1916240204ec00d000e0084042801309ca0e6447d81e90133021404c809d1201008601f88f311fe008447d802d08de2402010d2b700270214010801311f606d401f80a111fa16c4480802d0ba223e4419921911ed028600988fb004202143258e1f005f23e401780a1120100be0428581001a001c3ad916911ae023c477401380420214017803f0b5a23f4009916911f2145c05e8672805f0214010800d000e002c83f88d7060602f490f88f725663282010c00d000e23fc47a8481010a008447c80a5070e428c26590af0c9600ba052c8ff11ea120404280a5007e296401740a5814e240405288fb11ea16c434088fd159223ca010c8f5014a23ec2408007099a4734566852f000e23fc65488d70aaa0082053c8f50902029447d88ff005a23e4266800d1042001c25091cd0dba0082052c8ff11ea00340038a6511ad028e00584f2813b) (q (ReplayFast.packedGroup 6 0x2e409b81179d72048c7588a35025e3aca016c0950f4245a4181800d017200b415b9087026e3bf475c83bd07b23ac40908eb28173050408b800d1daa02e4016831321f6001c92d877c8173045c0068141065645a42c58303028a09fc2d980b906b505160068117028202541954117822e2cba0a1cdcd03c235c20a0c7a1007104f600680c082770c0c12e413991ca0134473413589e20d3c85a4133832e310a098c0ad013d00fe1ef803e825f0fa401f412d87d600fa095c3f3007d04a61ff803e82470fc401f412187c600fa08ec3cd007d04662db803e822713dc296410d89ee125a084c4f7085100ae283802a820f142401541058a1600aa024c6630055006602480188207009c0974101841e00fa076c38301d901d61948075069903f63ff84b681f342d401c40df8e6e037a074c7ff096e13b200fc01f1e5a04e44fb40c39e0e00e2060c0a5000d02be91e802a815b123401540a9857e032a04fc50d005502067a1802a806732dc01f8667037202b4021803280ff0e2c01f405b988211640404015802a199c0b540158cce005411481f904560d941ae87c90186030200ac0830cc607dc02d8015213a01fc01f809f01ca19fa04fc2af221901fe33183710cc60324057921505ce05e202dc663049e0d1c1ab817706aa08740e5823b015202bc30a807f230245b48b282e90d4a268c301837100b6116c3474027813e312c1818026808b133c01f40338a8213941ee883102da003432b86ab21160df49078045000e03f407480ef01f23b54080803306520c0c3144101833a2b5a07ec4fd07e2189207cc2cd241e05d207bc233000e206400940f59ad213ec6d94063877a018c09285db04bd01ae0b6803e808b01ac1ff804480d701ac6a640a7814e055a077c0a7053103b605382d481d7029c6e44091814e0242074c0a70d6d039e0538c1c81bf029c3a040dd814e477206cc0a720d1035e0538a46819b029c33540cb814e1902064c7cb0071031e19e80d700ee1e442888f98818b029c3e640b3814e2ad40d840ad814e19ac0dc80c480a702b4009402b8166242c01580530072031c01f91691296445c065894880a700e465b84e50056031c01f8681127100ae029892d014e00e401580c914624bcc4a440c983720c0c64480d903b502ee37b803e8117217c316865a80a700e40298cb7018e13b2029c0a70056014c3e6892c80a700e4015892d00a645a418187c90192022c4e7894901762c445ef8bdb000a27d205dc0c700f602ec0669143157e27c45ec8b0d05823c3a066c2791486337a045c0c7005618dc64085250bee022c35280cd0d4d032632d862d254102ee05d8a18818f00e406480c7196e13a4065c039002e251c4a789f3129903260598039019213a465b890a8193238401c80c7196e139c4a48947007232dc265893901921f1c00940c9814e12040158a311d3e24b2063c0b3121502ee4d788d11e2228a2059c0b3001d02e62d8803e816702cc45780b903ce1ce447040b9929a00e44a488e1002e2d944a740b3816606841a6832911c102ce059802b0072073c8f480128167175405c4093814e28c2018c1e7012500ae006802b000e242c04f80b3006202ec4a48017017302e44a740bb801a001c470925b0176253c5ae88ae817700340158007121602e604b88e0816b0e3c01f40b391c202cc52f9138814b029403740b38056242a055c0a70f4d00ae04f8027196e00ac2728939090232dc265800f239a224a015c9470a4a32dc01584ed0056145c01f800d22d20c0c4a583cd045e3fe2015ccb709ce13a4292800d005604dc18189470a2e3ada038c0e900e1029e321803880eb0ca48538141069644e48c8828101de148403a40a58a921cb464880a3898244e204dd1690071025e8c98084802f005c163408f9a9e35143368d4a80df464489c846306520b041a5834d0e72429c077818500dd02262eb8f0a810b02ec04740518176014203ac0bb14f101ce05d80ea80e302ec8f6406f817645c2034c0bb21ad016e05d82a28097079c0944039813e009a015c81d112500a6654811a800732e40148039055e09941578cb701f600ac783831319e2087c20385f70006259c302860b1f9900e685a86330c5a31ac1578038805700a465c90b50c6618b465b83470d523fc463582af007238f4025802a80730654321826304620a2c6de402b9f96093c71e802b043e0992015c0fb0002271413986610e3e057c7fb40299e0e0abc12c40278062256c02d8937004e11c44b74027804e258c014803112da003401582850072028c08e40398062256c02d8038804f016c49b80290062256c01385471c1611b401f402780b625b42e88027122e00a490c806f13b6172202dc02912da016c95e806912c61e6c4b485510bda025c11f85ca80d300340038029004e245c02d92bd00260b0c2e9896d0a9601a483792cd255a22ec0ef82b300e501a64b6800d000e00a4013891700b64af4009889f03fe22ec67082b303be107202dc96d12de00c44f9895a80530034014881b006201c2026c5ad007d00a6018800d005210544a2895b00b6254402681a1048e1ed2026c00d000e00c44b6804d0236004c11f895b062a00a420a805b12a213ec123853880b7142c2848247092a2eca026c029009a09ac2c6806e809b01340148415018d01364b1893700622514929895a8057) (ReplayFast.packedGroup 6 0x70c02f4039807e00e403cc8e5009b051c93789528073053c00580c3007e00e409c804d0206055489c403980f2053c00580c3007e00e44aa811d01f900e679e814f001602ec1ec813f01723fec7f480390a66035205dc517201102e60a7800b07b204747fd40798186053c005803f07b2058c0c881bd017604d403c86a90172071400e80c5017904d60a7800b007e030c1ec80bb037a04d409d8152826b053c00583d902b602e205dc14f001600343cc916b017502e60a7800b07b203e49698631057212dc1c3819f0172070208bc05111bd021608b847102c2001c0428300822f001c180806f026101fe00680070226238c03ec09712b1011e0a7800b003900fe09a814f03060f640a7809b001a00fc08b8177030614bc023807f000e01f46cc8fe1008206640df8f391096038e08f801480ff045c01f814f0136060c006807d1dd5011e0a7809b001a00fc08b8177030601f401f814f0136060c2978eeb224601e47f08e370332011c0df81c11e72059c0c0889100fe038a08bc00d029e026c01f81370306045a0bbc00d029e026c01f81370306045c0aeced5065206cc003403f807e057401f814f026a060c1ec806a807f053c0c19123007e1aa40bb403f829e060c09a83d9224605dc0db803f038d04d60a7809b030604d201fc03f02463fea0e3c079029e060c0e0812f1fe107167ef803f1fc105760a7809b030604d40ae402182de2acc01080971781070e0b581d90e9905160a285fe83833fb40cf8d988323066404a40c782ea0792001c003018d035600180d48073000c0c84017802e00e20dfc003183106f60018f568163000c05840bf800602fa00dc01b007106ee01c8003059d06e6001876e836b000c4fb41af800606ba03bc00300ed06ce00186288363000c83e41ada5a200e20d5c597007106a600185fa834f000c3c840bd800602f20d2ce1f0071067600191aa8337000c8db41998006169a0c9c9fb0071062e0018a208313499c01c418794b200e20c2d1d10071060e274803882ff42bc01c41758c9600e20b9c003169905c60018b5282df000c484416d80062cd20b5c003067905a6001834282cb000c0de4163800607020b0c003120d051e001890e8287000c446413180062452089c0031219043e00189128217000c5ac410380062442078c00311b1033e00188a68137139401c40998d6a00e204ac003189101ee22280cc80b700e408591b109ce11a406787fe809302d4920402f832e044a013c03909d229646384015800600e44848015002e003c46f80a51279005600680071286237c00180971211001655e86ab211600941be908f02c2027a001c039060600540138003001e001444a91cb11c5001601c80150136000c65b84cb001a00bc002858b217100169748004802b00140178027013624ec974893e800b01ec0178943004e000c006802f0b6633044ac40038072000c0028c7b0029001601c8003002a06e4024801300b61f1c458800512ad016e01c8015037232dc265824911c5012601c8f07002a06e400989550f8e239a021c143025e040c6df4015997200543e490dc802b00e4017800d013228fc1af8365050e005404a80c5106a3c1c03d8cb702ee05d4435920f0086043c102874d04e204fc3e9824d080e0124293817d00b6000402f851d1e763ecc078820c809301240668443020d040e6dd84fb1ad501ee01c807b007202549368103028e04c401c802f196e132c124893a828f00e400b8cb7099609244a941318072280c65b4103807200bc7838017001e24ac499893111ba12048f54015802a036207ec0391e0e0f647fd4099807201ee0178cb7004e13b2021c00d173600be01c8303007232dc2738043018628d425887a1005e01ec6598cb90d520a9c4388103026101ee1ac8038805f01ec017803922d2010c65b84e711720adc30b80fd15e2067a017c07b007232dc27387a1005e22c203dc09924da00e40218099076a32dc273807b000e45a41c387a10276051c8aa895325d225720a3d15512c104ee09d8961009a259a09dc11904cd042601a820504e1026601c8cb709ce010c3d080990d52007407ec03922d204ea04cc039196e139c3d08b710039016644c889d25d22252021c039060602641b280390cb618c465b84e7056a03f401c865b0c6212dc01c81630cb618cc02c862d060645a40218cb709ce01ec14f82ef04e2071c40a831b028e04241a880f482c700e468680998072196c318830322d232dc27383d9013202ea02cc03922d20c0c02187a1055e32e402c8c6a82c31aac07a404380720c0c021412b89fa048c31240f582560584094812301e9058609481231b6d04ae0a1812b1055010e01c8161216a18c425b8cb709ce010c78383d90175058601c8303007232dc2738f070f92067c0aeca3502b305640adc0b902523fea0acc0b91b31055e45181e711c9055628b895482a702e47fd4151825a3c020a7d07f0071053602480ea828f02b4045414581b614aa0a0c4810c41048619a8bba815349bc0284091896e02a40939289012220fa081c2bd025a3fe479284fb1fe902e6097812d1b41022e215810480871f243ff403380fe1282016c29b098d009e01c80950f4245a4181800d0172009c08b81370f92022c0814027805a025418181210372009c0218083019a00cc2ee4121812a1e848b48303001a))) (q (ReplayFast.packedGroup 6 0x22740a1800d000e025c4454019802219c2005c0150007000c010800b0632008a005c13f01020c7490f40038052001401680190006026c00583d900d612c4012818b00550096001800b013600b400283d90266147401240038052000a00cc029005e000e25984b500060062017c09b02c500b6014802d0016000c259402d81f600a48b58056805318fc18d8022804b009409781291b7d00966e6812d2091008e05e8cbb243e0202010c09b0a89007e5cc802c8037060c00087b6802300442f688e8802300442f6830c8023006c00885ed0bca177c0858fa1019d004692d85ed003605c400d85e50bda004200dc2c124c6162464880a30c41004600b810a8007000c25a863102fd000e1cf800506120e7c23c84af0762001400d801f01f600340108011024e00bc0d6819d0162025472581f500050086064808a800320dc000401f844a000200ec22d0001006e8828019800a45ac04e401182c600bc0d64005813200440d48163003e05d40d28189003600641de8aef024a1aa429d8005018e10040108101146e007402e8af4803b003400e8063220d00860008175013200440b181a50036062400c83bd0a7600140d4822101fe16842d181650bfa18ec2ae80610711007600681010bfa09946ac8137003a05740478129025a3b0a00fc19502d1007609b8cbd0efa3afc75d8ea51cb23af4231860504ee063c0798068803300040ba80990022058c0c4853b000a160401a806b044a08b411586c110720c5c05e801c802305d400c8189002206ac8918178803b0074091812f201d00767ca8e471eda01b47e84011813205d400c81890a76007403586ab002100760ba8019034a006c0c4800d0d7a007402a8178803b03340bc80e5017d006600f809909da00641658035004245ac00e4021837612da00cc099003e008c2768b87095600640cb8c430209006604c801f004613b42558b870042057c04f8001013206f4354803918c2006c39b8b870e6a2a9c0a581750b0206442fe8a372512168457a80df044200f402e851d05a20064014905b10c640b47ee9049031a01ca00cc12f1c923f5400c904a8043026400f802309da14cc0c882a7004a1aa45c38c610956008404f4025813213b40068175006a0bfc077806b22d603ec0dd80e88047007c04c80230ba60a9c0128035089d009601181911026039a011c01f0132031427681bd02ea06442fe82a70046090c01a82ff004a02b40484035a246007600e806a804b003417f8449014e013a011c099037a064400f80c509da006c0ba81a1102612ac06c807b016606c4020401f803e008c0c8802502f603aa012c191003e008c2c08025001a001c01a831911f100d60908112804700dc06c401f8046007c01b80e6803f000404c800d00160314153803f037a132c0ba81a1036217f401a85390086007c0238a370b3e100c203821d042a00ec0508064808f003457a83ad010e10342c980f680871444057403f800200dc00681750aba03741e882f2806f00040de81750c6a02fc87f8a9d06f6168c11280b6804700040de8175004618e405f90ff01da2a72011c0230132132c0d08191054e0c640579203006d008e04c84cb0342008c31d855d023610ac15380372406027a01bc077006d008e01f8099001605d40114035801a00d2012c00d0109008e0128023001a046c21582d701960a9c0868106807f0264006800b1719006e000809902ea155c006854d007e061c00589c103fa058c00d8667008631148fb404381ae47da01fc0170132155c0ba803f0a76001451b404182d602f465e834d019d00fe000854d001a155c00b809902ea058c00d8667023603bc51b4039800204ac87f8812806f0d3408940358226001c03e8acb10d226f2014c1511ac100260c1800b127500060a780010306030c01481550052002489e867701863f9c18c81a6805300240a48035018644ec06d8219006e0c24300805e800300040618017001200348d0913b0292042406d82b10f0d0086021812d0252410482484fb1e6100763558c61002303d40834001801205240888037006a44ec0be80db029644f4218801101f205d410c85ff06120c5c000805f034e3fac6ca8eaf1fc23cdc2308281008201c2008c009029e003402d91a10306066c061814f00124684005800d0306052401a913b01b6101c10c85ff00be00842c58cc100fd002601c801d001a00fc00480170022030c0ef80470052014a023c14f0016077c006800700b2038c170401d807e00e4004814f0022002c2b983a1003a10240418575008e075406b4047822a03e200ec00d03de31140da808c8023030c00883d902b100460a7803f09da00e400b91230112011a004c0390186002400892b10afe09c402682448023002401c803f002e175c00e40098072030c00b803f029e1b1c00885d901f218bc2bd83b30742102411a823904e2070c0d7826103720764295842b017a0022008c0390186053c95880110afd013610c80d1033d00e601f80390186013408b88e2809b053c26580b9009a04f4089816f21460e445ba85d302c102e605c80d50176013206ac13124de256205dc00d000e16a42f28097201a044c0a280ba81730034003806f020500e601c80c3007e035405c88eb11ce4ba447140d5820604c49748112817300fc01c814f0016030c09d832922723fa40aa8a7507b2) (q (ReplayFast.packedGroup 5 0x400b80048003004c00080030132005400440038022004c0018183003206243198bed003615140d0842d177644e453f400392aa000600c800324fe177c00040038016005c0078003001a0014003801d0131003e00b80030132005400f40038046005c0088955020625740018021001d008e0098183002602643db40158026005c00a8183001a001c03c801d803a00860528050803b004c0c180a511c5005600b800d0009004600680108027003400b8019000a005494f8efd052646a40094015802a00740128930803b00645ae8005004e02642658015016a001c0258007002201bc4514015804e005400c817502fe132c00380050022008c5ae8067004201bc0f38ce100390086003801100de0082011c005000e00440378022804f00444ae801111ce03040024003800624fa011c0031561008600189ba803f000c49e401d800629da00ac003003a001c00f8015016a490a00fc01d000a001c052888a803b225c0018015000e047c00890b9099602644ae4005800a001c00181b305ba0b040784005803e001400e814701262dac00380e1019d007e0088102803b000c00e8147003e05bc0088021004605b492981728047000c0b791c901310086001814702de0e440b0401f8022061c081401d8032051c5ae800302de02d40138006802300442a48007003a0b040a080190022007400380030a921ce439681e7090e05344564011803a005c0a380112321007600b88e5003a000c46f401d8b02007c1c380b50722007446e401f80322d7400380311145007600c8efd003a174c0f64017802e006600680190042007c0038023002602f4161809711460c3c474402397aa008a012c481008a00ca011c09711d1007e1a2801e80430064006800711d60ca44b58cfd00dd006600f80210bb248b405e854d0032040a010c13101e2033c0878f11196a48bc009401f801a001c00f81470042033c0f3873901e1008600f80250042003400380f101a634aa00fc01f004a008400680070046004c05e83368047007c0558024803f008c00680070052004c015809702ae007a015c8b3014a228a014c00719c2025c0ab4025804600840068007004a00a4015809711c900ae297815f005623743b382c100e900ae001809711be19a491c88e7030e0112014c003001a001c0118025012e237c05488e2804b000c0b7814702c20e440128b6f0225009e01880ce804b000c0b783910cd2040c0c3811921c2043a011c00d000e23ac4b080a50261008600680210006002c003811f026e008c69588e48047002c08f80492486008c0b191b31a5615a407888e303463a02011c193030a009c0cb81648043) (ReplayFast.packedGroup 0 0x1a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36637 : (runProg 6 (evenMask 217) (s36637,get4 s36637 0) p36637).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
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
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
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
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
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
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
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
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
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
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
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
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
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
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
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
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h40 h43 h46 h54 h58 h61 h63 h64 h76 h77 h84 h85 h91 h94 h103 h104 h107 h110 h116 h117 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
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
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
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
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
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
  have good : Claims4 f s36637 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4376,(R Z7756 u28 28),(R u1 Z3 1)⟩,⟨Z908,Z5298,Z908,Z908⟩,⟨Z1838,(R Z5863 u117 117),Z1838,Z1838⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),(R Z6925 u77 77),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R Z4712 u117 117),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u7 Z1148 7),(R (R Z5427 u91 91) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z6240 u77 77),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3323,(R Z7080 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4823 u12 12) u76 76),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u84 Z1435 84),Z5536,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6556 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3613,(R Z7276 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z710 7),(R Z4952 u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1703 65),(R Z5698 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,Z6811,Z2613,Z2613⟩,⟨(R (R (R Z4035 u12 12) u76 76) u117 117),(R Z7588 u28 28),(R (R (R Z4035 u12 12) u76 76) u117 117),(R (R (R Z4035 u12 12) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z4464,Z7783,(R u65 Z21 65)⟩,⟨(R u84 Z1001 84),(R Z5325 u91 91),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1894,Z6002,Z1894,Z1894⟩,⟨(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R Z6971 u85 85),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨Z268,(R (R Z4768 u12 12) u76 76),Z268,Z268⟩,⟨(R Z1205 u20 20),(R (R Z5450 u91 91) u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6312 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3380,(R Z7112 u85 85),Z3380,Z3380⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4843 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1555,Z5579,Z1555,Z1555⟩,⟨(R u63 (R u43 Z2418 43) 63),Z6644,(R u63 (R u43 Z2418 43) 63),(R u63 (R u43 Z2418 43) 63)⟩,⟨Z3689,(R (R Z7337 u77 77) u85 85),Z3689,Z3689⟩⟩,⟨⟨Z758,Z5042,Z758,Z758⟩,⟨Z1741,Z5740,Z1741,Z1741⟩,⟨(R Z2662 u116 116),(R (R Z6846 u28 28) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨(R Z4108 u117 117),(R Z7630 u116 116),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4543,(R Z7821 u116 116),(R u1 Z37 1)⟩,⟨Z1034,Z5360,Z1034,Z1034⟩,⟨Z1957,Z6060,Z1957,Z1957⟩,⟨(R u121 Z2964 121),Z7002,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z313 7),(R (R Z4786 u12 12) u76 76),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u57 Z1239 57),(R (R Z5484 u91 91) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u43 Z2202 43),(R Z6396 u116 116),(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3441,(R Z7150 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u43 Z512 43),(R (R (R Z4864 u12 12) u76 76) u117 117),(R u43 Z512 43),(R u43 Z512 43)⟩,⟨(R Z1603 u127 127),Z5615,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z6731,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3866,Z7458,Z3866,Z3866⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z5218 u91 91) u117 117),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1761,Z5780,Z1761,Z1761⟩,⟨Z2731,(R Z6867 u116 116),Z2731,Z2731⟩,⟨(R Z4255 u91 91),(R Z7659 u85 85),(R Z4255 u91 91),(R Z4255 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4652,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1118,Z5398,Z1118,Z1118⟩,⟨(R u7 Z1996 7),Z6168,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7053 u77 77),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4805 u12 12) u76 76) u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5509,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2268 u12 12),(R Z6464 u85 85),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3503,Z7226,Z3503,Z3503⟩⟩,⟨⟨Z653,(R (R Z4891 u12 12) u76 76),Z653,Z653⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5659 u117 117),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2560,(R Z6762 u116 116),Z2560,Z2560⟩,⟨(R (R Z4000 u12 12) u76 76),(R Z7523 u28 28),(R (R Z4000 u12 12) u76 76),(R (R Z4000 u12 12) u76 76)⟩⟩,⟨⟨Z869,Z5262,Z869,Z869⟩,⟨Z1820,(R Z5833 u117 117),Z1820,Z1820⟩,⟨Z2826,Z6893,Z2826,Z2826⟩,⟨Z4308,(R Z7734 u28 28),Z4308,Z4308⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4400,(R (R Z7766 u28 28) u116 116),(R u1 Z7 1)⟩,⟨Z935,(R Z5303 u117 117),Z935,Z935⟩,⟨Z1859,Z5956,Z1859,Z1859⟩,⟨(R u40 Z2888 40),Z6939,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z4735 u12 12) u76 76),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u71 Z1165 71),(R Z5432 u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2100 57),(R (R Z6256 u28 28) u77 77),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3327,(R Z7085 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4828 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1459,Z5549,Z1459,Z1459⟩,⟨(R (R Z2345 u77 77) u110 110),Z6572,(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,⟨Z3637,(R Z7298 u77 77),Z3637,Z3637⟩⟩,⟨⟨(R u7 Z719 7),(R Z4956 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1718,(R Z5703 u117 117),Z1718,Z1718⟩,⟨Z2626,(R Z6821 u85 85),Z2626,Z2626⟩,⟨(R (R Z4042 u12 12) u76 76),(R Z7593 u28 28),(R (R Z4042 u12 12) u76 76),(R (R Z4042 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4484,(R Z7792 u116 116),(R u65 Z25 65)⟩,⟨(R u84 Z1008 84),Z5332,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1919 u103 103),Z6020,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u121 Z2952 121),(R (R Z6980 u85 85) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z287,(R (R Z4772 u12 12) u76 76),Z287,Z287⟩,⟨(R u84 Z1213 84),(R Z5457 u91 91),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6328,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3386,Z7122,Z3386,Z3386⟩⟩,⟨⟨Z476,(R (R Z4847 u12 12) u76 76),Z476,Z476⟩,⟨(R u63 Z1560 63),Z5588,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2451 u103 103) u127 127),(R Z6668 u116 116),(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3694,(R (R Z7359 u28 28) u77 77),Z3694,Z3694⟩⟩,⟨⟨Z782,Z5195,Z782,Z782⟩,⟨Z1749,Z5745,Z1749,Z1749⟩,⟨Z2667,Z6850,Z2667,Z2667⟩,⟨Z4216,(R Z7637 u85 85),Z4216,Z4216⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4561,(R Z7830 u116 116),(R u1 Z41 1)⟩,⟨Z1046,(R Z5369 u117 117),Z1046,Z1046⟩,⟨(R (R Z1972 u104 104) u110 110),Z6076,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7019,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4791 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1248 57),(R (R Z5490 u91 91) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R u43 Z2212 43) u59 59) u171 171),(R Z6410 u28 28),(R (R (R u43 Z2212 43) u59 59) u171 171),(R (R (R u43 Z2212 43) u59 59) u171 171)⟩,⟨Z3447,(R Z7175 u77 77),Z3447,Z3447⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R Z4877 u12 12) u76 76),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1614,Z5629,Z1614,Z1614⟩,⟨(R u57 Z2509 57),Z6741,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨(R (R Z3974 u12 12) u76 76),(R Z7486 u116 116),(R (R Z3974 u12 12) u76 76),(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨(R u1 Z817 1),Z5223,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,Z5817,Z1765,Z1765⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6878,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨Z4266,(R Z7693 u28 28),Z4266,Z4266⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4666,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1126 u85 85) u94 94),Z5409,(R (R Z1126 u85 85) u94 94),(R (R Z1126 u85 85) u94 94)⟩,⟨(R u40 Z2036 40),Z6184,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u126 Z3204 126),(R Z7057 u77 77),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R (R Z4809 u12 12) u76 76) u91 91) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1336 u94 94),Z5515,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2285,(R (R Z6488 u85 85) u116 116),Z2285,Z2285⟩,⟨Z3519,(R Z7248 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z4896 u12 12) u76 76),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1663 1),Z5669,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,(R Z6771 u77 77),Z2576,Z2576⟩,⟨(R (R Z4006 u12 12) u76 76),Z7533,(R (R Z4006 u12 12) u76 76),(R (R Z4006 u12 12) u76 76)⟩⟩,⟨⟨(R Z885 u20 20),(R Z5273 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u40 Z1824 40),(R Z5843 u117 117),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2832,Z6898,Z2832,Z2832⟩,⟨(R Z4328 u91 91),(R (R Z7739 u28 28) u116 116),(R Z4328 u91 91),(R Z4328 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4416,Z7772,(R u1 Z13 1)⟩,⟨(R Z942 u20 20),(R Z5308 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5972,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z6950,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4741 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1177 u85 85),(R Z5437 u91 91),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨(R u121 Z2119 121),(R Z6272 u77 77),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3355,(R Z7095 u85 85),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4833 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5563,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u43 Z2402 43),(R Z6596 u116 116),(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3645,(R Z7309 u77 77),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4962 u91 91) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1729,(R Z5728 u117 117),Z1729,Z1729⟩,⟨Z2652,Z6830,Z2652,Z2652⟩,⟨Z4060,Z7597,Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4506,(R Z7796 u116 116),(R u65 Z29 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5344,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R Z1923 u103 103) u117 117),Z6030,(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R u121 Z2956 121),(R Z6990 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z294,(R (R Z4777 u12 12) u76 76),Z294,Z294⟩,⟨(R u84 Z1221 84),(R Z5467 u91 91),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2177,Z6352,Z2177,Z2177⟩,⟨Z3413,(R Z7129 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z486,(R (R Z4853 u12 12) u76 76),Z486,Z486⟩,⟨(R u63 Z1568 63),Z5598,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u40 Z2459 40),(R Z6712 u116 116),(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3793,(R (R Z7381 u77 77) u116 116),Z3793,Z3793⟩⟩,⟨⟨Z788,Z5201,Z788,Z788⟩,⟨Z1753,Z5763,Z1753,Z1753⟩,⟨Z2672,Z6856,Z2672,Z2672⟩,⟨Z4236,(R (R Z7648 u28 28) u85 85),Z4236,Z4236⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4624,Z7841,(R u65 Z62 65)⟩,⟨Z1077,Z5375,Z1077,Z1077⟩,⟨(R u40 (R u7 Z1981 7) 40),Z6100,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188),(R Z7036 u116 116),(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188),(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4795 u12 12) u76 76) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1271 121),(R (R Z5495 u91 91) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u43 Z2245 43),Z6424,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3471,Z7189,Z3471,Z3471⟩⟩,⟨⟨Z609,(R (R Z4881 u12 12) u76 76),Z609,Z609⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),Z5636,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩,⟨(R u57 Z2518 57),(R Z6748 u77 77),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨(R (R Z3986 u12 12) u76 76),(R Z7503 u85 85),(R (R Z3986 u12 12) u76 76),(R (R Z3986 u12 12) u76 76)⟩⟩,⟨⟨(R u1 Z830 1),Z5237,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1794,Z5821,Z1794,Z1794⟩,⟨(R u126 Z2809 126),(R Z6885 u77 77),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z4286,(R Z7703 u116 116),Z4286,Z4286⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4683,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5418 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u40 Z2044 40),Z6200,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R Z7062 u77 77),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R Z4814 u12 12) u76 76),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1352,Z5519,Z1352,Z1352⟩,⟨(R (R Z2292 u76 76) u107 107),Z6508,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3546,(R (R Z7255 u28 28) u116 116),Z3546,Z3546⟩⟩,⟨⟨Z689,Z4921,Z689,Z689⟩,⟨(R u1 Z1678 1),Z5688,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R Z6777 u77 77) u116 116),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨(R (R Z4020 u12 12) u76 76),Z7539,(R (R Z4020 u12 12) u76 76),(R (R Z4020 u12 12) u76 76)⟩⟩,⟨⟨Z895,Z5287,Z895,Z895⟩,⟨(R u40 Z1830 40),(R Z5848 u117 117),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u63 Z2840 63),Z6906,(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨(R Z4347 u91 91),(R (R Z7746 u28 28) u116 116),(R Z4347 u91 91),(R Z4347 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4448,Z7776,(R u1 Z17 1)⟩,⟨(R Z969 u91 91),(R Z5319 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1879,Z5988,Z1879,Z1879⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z6961 u28 28),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4746 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1196,(R Z5443 u91 91),Z1196,Z1196⟩,⟨Z2136,Z6296,Z2136,Z2136⟩,⟨Z3373,Z7106,Z3373,Z3373⟩⟩,⟨⟨Z446,(R (R Z4838 u12 12) u76 76),Z446,Z446⟩,⟨(R (R (R Z1497 u77 77) u85 85) u94 94),Z5574,(R (R (R Z1497 u77 77) u85 85) u94 94),(R (R (R Z1497 u77 77) u85 85) u94 94)⟩,⟨(R u43 Z2408 43),Z6608,(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3663,(R (R Z7332 u77 77) u85 85),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z748 71),Z4971,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1736,Z5735,Z1736,Z1736⟩,⟨Z2658,(R Z6841 u28 28),Z2658,Z2658⟩,⟨Z4076,Z7615,Z4076,Z4076⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4532,(R Z7806 u116 116),(R u65 Z33 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5353,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1931,Z6044,Z1931,Z1931⟩,⟨(R u121 Z2960 121),(R Z6997 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z298,(R (R Z4781 u12 12) u76 76),Z298,Z298⟩,⟨(R u84 Z1227 84),(R Z5471 u91 91),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2188 u110 110),Z6368,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3425,(R (R Z7135 u28 28) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4860 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1582,Z5610,Z1582,Z1582⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z6719 u85 85),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3821,(R Z7446 u28 28),Z3821,Z3821⟩⟩,⟨⟨Z800,(R Z5210 u91 91),Z800,Z800⟩,⟨Z1757,(R Z5770 u117 117),Z1757,Z1757⟩,⟨Z2680,(R Z6861 u116 116),Z2680,Z2680⟩,⟨Z4245,(R Z7654 u85 85),Z4245,Z4245⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4640,(R Z7851 u116 116),(R u65 Z66 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5380,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1990 7),Z6128,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7044,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4800 u12 12) u76 76) u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1288,(R Z5500 u91 91),Z1288,Z1288⟩,⟨Z2253,Z6448,Z2253,Z2253⟩,⟨Z3489,Z7216,Z3489,Z3489⟩⟩,⟨⟨Z621,(R (R Z4886 u12 12) u76 76),Z621,Z621⟩,⟨Z1640,(R Z5647 u117 117),Z1640,Z1640⟩,⟨(R u121 Z2541 121),Z6757,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨(R (R (R Z3992 u12 12) u76 76) u91 91),Z7513,(R (R (R Z3992 u12 12) u76 76) u91 91),(R (R (R Z3992 u12 12) u76 76) u91 91)⟩⟩,⟨⟨(R u65 Z851 65),Z5247,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1816 u103 103) u107 107),(R Z5828 u117 117),(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨(R u126 Z2816 126),(R Z6889 u85 85),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4300 u117 117),(R Z7728 u116 116),(R Z4300 u117 117),(R Z4300 u117 117)⟩⟩⟩,⟨⟨⟨Z141,(R Z4696 u117 117),Z141,Z141⟩,⟨(R u7 Z1141 7),(R Z5423 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u40 Z2054 40),Z6224,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨Z3319,Z7073,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4819 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z5525,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨Z2308,Z6532,Z2308,Z2308⟩,⟨Z3551,Z7262,Z3551,Z3551⟩⟩,⟨⟨(R (R (R Z703 u77 77) u94 94) u110 110),(R Z4937 u91 91),(R (R (R Z703 u77 77) u94 94) u110 110),(R (R (R Z703 u77 77) u94 94) u110 110)⟩,⟨(R u65 Z1695 65),Z5693,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2608 u116 116),Z6803,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨(R (R Z4027 u12 12) u76 76),(R (R Z7568 u28 28) u85 85),(R (R Z4027 u12 12) u76 76),(R (R Z4027 u12 12) u76 76)⟩⟩,⟨⟨(R u84 Z904 84),Z5292,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1834,Z5855,Z1834,Z1834⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6919 u77 77),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨(R Z4360 u91 91),(R Z7751 u28 28),(R Z4360 u91 91),(R Z4360 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4380,(R Z7763 u28 28),(R u1 Z4 1)⟩,⟨Z910,(R Z5299 u117 117),Z910,Z910⟩,⟨Z1846,(R Z5864 u117 117),Z1846,Z1846⟩,⟨Z2878,(R Z6926 u77 77),Z2878,Z2878⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),(R Z4716 u117 117),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u7 Z1149 7),(R Z5428 u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),(R Z6244 u77 77),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3324,Z7081,Z3324,Z3324⟩⟩,⟨⟨Z387,(R (R Z4824 u12 12) u76 76),Z387,Z387⟩,⟨(R u84 Z1438 84),Z5544,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6560 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3632,Z7277,Z3632,Z3632⟩⟩,⟨⟨(R u7 Z713 7),(R Z4953 u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1704 65),Z5699,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2619,Z6812,Z2619,Z2619⟩,⟨(R (R (R Z4036 u12 12) u76 76) u117 117),(R Z7589 u28 28),(R (R (R Z4036 u12 12) u76 76) u117 117),(R (R (R Z4036 u12 12) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4470,Z7784,(R u65 Z22 65)⟩,⟨(R u84 Z1002 84),Z5327,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1895,Z6004,Z1895,Z1895⟩,⟨(R u121 Z2949 121),(R (R Z6972 u28 28) u85 85),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z269,(R (R (R Z4769 u12 12) u76 76) u91 91),Z269,Z269⟩,⟨Z1206,(R Z5452 u91 91),Z1206,Z1206⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6316,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3382,(R Z7118 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4844 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u63 Z1557 63),(R Z5581 u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2431,(R Z6648 u116 116),Z2431,Z2431⟩,⟨Z3690,(R (R Z7353 u28 28) u77 77),Z3690,Z3690⟩⟩,⟨⟨Z774,Z5048,Z774,Z774⟩,⟨Z1743,Z5741,Z1743,Z1743⟩,⟨(R Z2663 u116 116),(R Z6847 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z4112,Z7631,Z4112,Z4112⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4544,Z7822,(R u1 Z38 1)⟩,⟨Z1038,Z5361,Z1038,Z1038⟩,⟨Z1960,(R Z6064 u28 28),Z1960,Z1960⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7003,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4787 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1242 57),(R Z5485 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u43 Z2204 43),Z6400,(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨Z3443,(R Z7156 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4865 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1604 u91 91) u127 127),Z5625,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z6732 u77 77),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3868,Z7461,Z3868,Z3868⟩⟩,⟨⟨(R Z809 u76 76),(R Z5219 u91 91),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1762,Z5781,Z1762,Z1762⟩,⟨Z2732,Z6868,Z2732,Z2732⟩,⟨(R Z4256 u91 91),(R Z7672 u85 85),(R Z4256 u91 91),(R Z4256 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4656,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1121,(R Z5399 u117 117),Z1121,Z1121⟩,⟨(R u7 Z1997 7),(R Z6172 u77 77),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7054 u77 77),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4806 u12 12) u76 76) u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1316,Z5511,Z1316,Z1316⟩,⟨Z2279,(R Z6468 u85 85),Z2279,Z2279⟩,⟨Z3505,Z7241,Z3505,Z3505⟩⟩,⟨⟨Z654,(R (R Z4892 u12 12) u76 76),Z654,Z654⟩,⟨(R Z1657 u128 128),Z5664,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2563,(R (R Z6767 u77 77) u85 85),Z2563,Z2563⟩,⟨(R (R Z4002 u12 12) u76 76),(R Z7527 u28 28),(R (R Z4002 u12 12) u76 76),(R (R Z4002 u12 12) u76 76)⟩⟩,⟨⟨Z873,Z5266,Z873,Z873⟩,⟨Z1821,Z5838,Z1821,Z1821⟩,⟨(R u63 Z2827 63),Z6894,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨(R Z4316 u91 91),(R Z7735 u28 28),(R Z4316 u91 91),(R Z4316 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4404,(R Z7767 u28 28),(R u1 Z9 1)⟩,⟨(R Z938 u20 20),Z5304,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5960,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u40 Z2897 40),Z6940,(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨(R Z189 u76 76),(R (R (R Z4736 u12 12) u76 76) u91 91),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1172 71),(R Z5433 u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2102 57),(R Z6260 u77 77),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3351,Z7088,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4830 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1461,Z5559,Z1461,Z1461⟩,⟨(R (R Z2346 u77 77) u110 110),Z6576,(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,⟨Z3641,(R Z7300 u77 77),Z3641,Z3641⟩⟩,⟨⟨(R u7 Z720 7),(R Z4958 u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1723,Z5705,Z1723,Z1723⟩,⟨Z2632,(R Z6822 u85 85),Z2632,Z2632⟩,⟨(R (R Z4043 u12 12) u76 76),(R Z7594 u28 28),(R (R Z4043 u12 12) u76 76),(R (R Z4043 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4486,Z7793,(R u65 Z26 65)⟩,⟨(R u84 Z1010 84),Z5333,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1920 u103 103) u117 117),(R Z6022 u116 116),(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R u121 Z2953 121),(R Z6982 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z288,(R (R Z4773 u12 12) u76 76),Z288,Z288⟩,⟨(R u84 Z1215 84),(R Z5458 u91 91),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2164,Z6340,Z2164,Z2164⟩,⟨Z3388,(R Z7126 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z483,(R (R Z4849 u12 12) u76 76),Z483,Z483⟩,⟨(R u63 Z1563 63),Z5591,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R (R Z2452 u103 103) u107 107) u127 127),Z6672,(R (R (R Z2452 u103 103) u107 107) u127 127),(R (R (R Z2452 u103 103) u107 107) u127 127)⟩,⟨Z3696,(R Z7363 u77 77),Z3696,Z3696⟩⟩,⟨⟨(R Z783 u12 12),Z5196,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1750,(R Z5748 u117 117),Z1750,Z1750⟩,⟨Z2668,Z6853,Z2668,Z2668⟩,⟨Z4221,(R (R Z7641 u85 85) u116 116),Z4221,Z4221⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4562,Z7831,(R u1 Z42 1)⟩,⟨Z1047,Z5370,Z1047,Z1047⟩,⟨(R (R Z1974 u104 104) u110 110),Z6080,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u121 Z3046 121),(R Z7020 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4792 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1254 57),(R Z5491 u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2242,(R Z6412 u28 28),Z2242,Z2242⟩,⟨Z3449,(R (R Z7176 u77 77) u85 85),Z3449,Z3449⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z4878 u12 12) u76 76),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5632,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2512 57),Z6745,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R (R Z3976 u12 12) u76 76),(R Z7491 u28 28),(R (R Z3976 u12 12) u76 76),(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨(R u1 Z823 1),Z5224,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u43 Z1770 43),Z5818,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6879 u116 116),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨Z4268,(R (R Z7695 u28 28) u116 116),Z4268,Z4268⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4667,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1127 u85 85) u94 94),Z5410,(R (R Z1127 u85 85) u94 94),(R (R Z1127 u85 85) u94 94)⟩,⟨(R u40 Z2038 40),(R Z6188 u85 85),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R Z7058 u28 28) u77 77),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4810 u12 12) u76 76) u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1337 u94 94),Z5516,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2289 u107 107),(R Z6492 u85 85),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3521,(R Z7250 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z4898 u12 12) u76 76) u117 117),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1666 1),Z5680,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z6772 u77 77),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨(R (R Z4008 u12 12) u76 76),Z7535,(R (R Z4008 u12 12) u76 76),(R (R Z4008 u12 12) u76 76)⟩⟩,⟨⟨(R Z887 u20 20),Z5274,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u40 Z1825 40),Z5844,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u63 Z2833 63),(R Z6899 u116 116),(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨(R Z4332 u91 91),(R Z7740 u28 28),(R Z4332 u91 91),(R Z4332 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4422,Z7773,(R u1 Z14 1)⟩,⟨Z943,Z5310,Z943,Z943⟩,⟨(R (R Z1870 u104 104) u116 116),Z5976,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6953,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4743 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1182,(R Z5438 u91 91),Z1182,Z1182⟩,⟨(R u121 Z2126 121),(R Z6284 u77 77),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3357,Z7096,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4834 u12 12) u76 76) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5566,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u63 Z2404 63),Z6600,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3649,(R (R Z7320 u77 77) u85 85),Z3649,Z3649⟩⟩,⟨⟨(R u71 Z736 71),(R Z4963 u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1730,Z5729,Z1730,Z1730⟩,⟨Z2655,Z6832,Z2655,Z2655⟩,⟨(R Z4064 u91 91),Z7602,(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4516,Z7799,(R u65 Z30 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5345,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1924,Z6032,Z1924,Z1924⟩,⟨(R u121 Z2957 121),Z6991,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z295,(R (R Z4778 u12 12) u76 76),Z295,Z295⟩,⟨Z1223,(R Z5468 u91 91),Z1223,Z1223⟩,⟨(R Z2183 u110 110),(R Z6356 u85 85),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3415,(R Z7130 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4854 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u63 Z1569 63),Z5601,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2461,Z6713,Z2461,Z2461⟩,⟨Z3794,(R (R Z7395 u77 77) u116 116),Z3794,Z3794⟩⟩,⟨⟨Z794,Z5206,Z794,Z794⟩,⟨Z1754,(R Z5764 u117 117),Z1754,Z1754⟩,⟨Z2674,Z6857,Z2674,Z2674⟩,⟨(R Z4239 u117 117),(R (R Z7649 u28 28) u85 85),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4628,(R Z7842 u116 116),(R u65 Z63 65)⟩,⟨Z1079,Z5377,Z1079,Z1079⟩,⟨(R u40 (R u7 Z1984 7) 40),Z6104,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188),(R Z7037 u77 77),(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4796 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1279 121),(R Z5496 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u43 Z2247 43),Z6428,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3472,Z7204,Z3472,Z3472⟩⟩,⟨⟨Z615,(R (R Z4883 u12 12) u76 76),Z615,Z615⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5639 u117 117),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2524 57),(R Z6752 u85 85),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨(R (R Z3987 u12 12) u76 76),(R Z7506 u85 85),(R (R Z3987 u12 12) u76 76),(R (R Z3987 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z840 65),Z5239,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1813 u103 103) u107 107),Z5823,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u126 Z2812 126),Z6886,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z4288,Z7704,Z4288,Z4288⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4684,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5419 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u40 Z2047 40),Z6204,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R Z7067 u77 77),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R Z4815 u12 12) u76 76),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1353,Z5521,Z1353,Z1353⟩,⟨(R (R Z2293 u76 76) u107 107),Z6512,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3547,(R Z7256 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R (R Z700 u77 77) u110 110),(R Z4922 u91 91),(R (R Z700 u77 77) u110 110),(R (R Z700 u77 77) u110 110)⟩,⟨(R u65 Z1689 65),(R Z5689 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2596,Z6786,Z2596,Z2596⟩,⟨(R (R Z4022 u12 12) u76 76),Z7549,(R (R Z4022 u12 12) u76 76),(R (R Z4022 u12 12) u76 76)⟩⟩,⟨⟨Z899,(R Z5288 u117 117),Z899,Z899⟩,⟨(R u40 Z1831 40),Z5850,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2848,(R Z6915 u116 116),Z2848,Z2848⟩,⟨(R Z4350 u91 91),(R Z7747 u28 28),(R Z4350 u91 91),(R Z4350 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4452,Z7778,(R u1 Z18 1)⟩,⟨(R u84 Z997 84),(R Z5320 u91 91),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1885,(R Z5992 u28 28),Z1885,Z1885⟩,⟨(R u57 Z2945 57),Z6964,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z247,(R (R (R Z4747 u12 12) u76 76) u117 117),Z247,Z247⟩,⟨Z1197,(R Z5444 u91 91),Z1197,Z1197⟩,⟨Z2140,Z6300,Z2140,Z2140⟩,⟨Z3375,(R Z7107 u85 85),Z3375,Z3375⟩⟩,⟨⟨Z450,(R (R Z4839 u12 12) u76 76),Z450,Z450⟩,⟨(R (R (R Z1498 u77 77) u85 85) u94 94),Z5575,(R (R (R Z1498 u77 77) u85 85) u94 94),(R (R (R Z1498 u77 77) u85 85) u94 94)⟩,⟨(R u43 Z2412 43),Z6620,(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3665,(R (R Z7334 u77 77) u85 85),Z3665,Z3665⟩⟩,⟨⟨(R u71 Z749 71),Z4985,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1738,Z5736,Z1738,Z1738⟩,⟨Z2659,(R Z6842 u28 28),Z2659,Z2659⟩,⟨Z4084,(R Z7616 u116 116),Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4536,(R Z7813 u116 116),(R u65 Z34 65)⟩,⟨Z1025,Z5355,Z1025,Z1025⟩,⟨(R u40 Z1937 40),Z6048,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u121 Z2961 121),(R Z6998 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4782 u12 12) u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1228,(R Z5481 u91 91),Z1228,Z1228⟩,⟨(R u43 Z2194 43),Z6376,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3427,Z7142,Z3427,Z3427⟩⟩,⟨⟨Z491,(R (R Z4861 u12 12) u76 76),Z491,Z491⟩,⟨(R Z1600 u91 91),Z5611,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2487,Z6722,Z2487,Z2487⟩,⟨Z3823,(R Z7450 u28 28),Z3823,Z3823⟩⟩,⟨⟨Z804,(R Z5212 u91 91),Z804,Z804⟩,⟨Z1758,Z5772,Z1758,Z1758⟩,⟨Z2683,Z6863,Z2683,Z2683⟩,⟨Z4246,(R Z7656 u85 85),Z4246,Z4246⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4642,(R Z7852 u116 116),(R u65 Z67 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5390,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1992 7),Z6136,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7046,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4801 u12 12) u76 76) u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5501 u91 91),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2254,(R Z6452 u85 85),Z2254,Z2254⟩,⟨Z3498,(R Z7217 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z623,(R (R Z4887 u12 12) u76 76),Z623,Z623⟩,⟨Z1649,(R Z5648 u117 117),Z1649,Z1649⟩,⟨(R u121 Z2542 121),Z6758,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R (R Z3995 u12 12) u76 76),Z7516,(R (R Z3995 u12 12) u76 76),(R (R Z3995 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z853 65),Z5250,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1817 u103 103) u107 107),Z5829,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u126 Z2818 126),Z6890,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4302,Z7729,Z4302,Z4302⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4700,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u7 Z1143 7),(R Z5424 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u40 Z2055 40),(R Z6228 u116 116),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨Z3320,Z7075,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4820 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z5527,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩,⟨Z2310,(R Z6536 u28 28),Z2310,Z2310⟩,⟨Z3609,(R Z7263 u116 116),Z3609,Z3609⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4938,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u65 Z1698 65),(R Z5694 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2610 u116 116),(R Z6806 u85 85),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨(R (R Z4028 u12 12) u76 76),(R Z7571 u85 85),(R (R Z4028 u12 12) u76 76),(R (R Z4028 u12 12) u76 76)⟩⟩,⟨⟨(R u84 Z905 84),(R Z5294 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u40 Z1835 40),(R Z5857 u117 117),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R (R Z2874 u103 103) u117 117),(R (R Z6920 u77 77) u85 85),(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩,⟨(R Z4364 u91 91),(R (R Z7752 u28 28) u116 116),(R Z4364 u91 91),(R Z4364 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4392,(R (R Z7764 u28 28) u116 116),(R u1 Z5 1)⟩,⟨Z915,Z5300,Z915,Z915⟩,⟨Z1848,Z5866,Z1848,Z1848⟩,⟨(R u40 Z2884 40),(R Z6934 u85 85),(R u40 Z2884 40),(R u40 Z2884 40)⟩⟩,⟨⟨(R u84 Z179 84),Z4724,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u71 Z1161 71),(R Z5429 u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2093 57),(R (R Z6248 u77 77) u85 85),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3325,(R Z7083 u85 85),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4826 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1443 u76 76) u91 91),Z5545,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨Z2332,(R (R Z6564 u28 28) u116 116),Z2332,Z2332⟩,⟨Z3633,(R Z7294 u77 77),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z714 7),(R Z4954 u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1706,Z5700,Z1706,Z1706⟩,⟨Z2620,Z6817,Z2620,Z2620⟩,⟨(R (R Z4038 u12 12) u76 76),(R Z7590 u28 28),(R (R Z4038 u12 12) u76 76),(R (R Z4038 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4472,(R Z7785 u116 116),(R u65 Z23 65)⟩,⟨(R u84 Z1004 84),Z5328,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1897,Z6008,Z1897,Z1897⟩,⟨(R u121 Z2950 121),(R Z6973 u85 85),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z270,(R (R Z4770 u12 12) u76 76),Z270,Z270⟩,⟨(R Z1207 u20 20),(R Z5454 u91 91),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2160 u58 58) u170 170),Z6320,(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,⟨Z3384,Z7119,Z3384,Z3384⟩⟩,⟨⟨Z472,(R (R (R Z4845 u12 12) u76 76) u117 117),Z472,Z472⟩,⟨Z1558,(R Z5582 u117 117),Z1558,Z1558⟩,⟨(R (R (R Z2448 u103 103) u107 107) u127 127),Z6652,(R (R (R Z2448 u103 103) u107 107) u127 127),(R (R (R Z2448 u103 103) u107 107) u127 127)⟩,⟨Z3691,(R (R Z7355 u28 28) u77 77),Z3691,Z3691⟩⟩,⟨⟨(R Z779 u12 12),(R Z5052 u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1744,(R Z5743 u117 117),Z1744,Z1744⟩,⟨(R Z2664 u116 116),Z6848,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z4192,(R (R Z7633 u28 28) u85 85),Z4192,Z4192⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4548,Z7827,(R u1 Z39 1)⟩,⟨Z1041,Z5363,Z1041,Z1041⟩,⟨Z1969,Z6068,Z1969,Z1969⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7006,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4788 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1244 57),(R Z5486 u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u43 Z2207 43),(R Z6404 u85 85),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3445,Z7157,Z3445,Z3445⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z4866 u12 12) u76 76),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R Z1605 u91 91) u127 127),Z5626,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z6739,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨(R (R Z3895 u12 12) u76 76),Z7462,(R (R Z3895 u12 12) u76 76),(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨(R Z810 u76 76),(R Z5220 u91 91),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1763,(R Z5783 u117 117),Z1763,Z1763⟩,⟨Z2735,Z6871,Z2735,Z2735⟩,⟨Z4260,(R Z7682 u85 85),Z4260,Z4260⟩⟩⟩,⟨⟨⟨Z87,Z4664,Z87,Z87⟩,⟨(R (R Z1123 u85 85) u94 94),Z5400,(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,⟨(R u40 Z2031 40),Z6176,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7055 u77 77),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4807 u12 12) u76 76) u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1322,Z5513,Z1322,Z1322⟩,⟨Z2280,(R Z6472 u85 85),Z2280,Z2280⟩,⟨Z3506,(R Z7246 u116 116),Z3506,Z3506⟩⟩,⟨⟨Z657,(R (R (R Z4894 u12 12) u76 76) u117 117),Z657,Z657⟩,⟨(R (R Z1658 u94 94) u128 128),Z5665,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2564,(R (R Z6769 u28 28) u77 77),Z2564,Z2564⟩,⟨(R (R Z4004 u12 12) u76 76),Z7531,(R (R Z4004 u12 12) u76 76),(R (R Z4004 u12 12) u76 76)⟩⟩,⟨⟨Z881,Z5270,Z881,Z881⟩,⟨Z1822,(R Z5839 u117 117),Z1822,Z1822⟩,⟨(R u63 Z2830 63),Z6895,(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨(R Z4320 u91 91),(R Z7737 u28 28),(R Z4320 u91 91),(R Z4320 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4408 u117 117),(R (R Z7768 u28 28) u116 116),(R u1 Z10 1)⟩,⟨(R Z940 u20 20),Z5305,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5964,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z6947 u85 85),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z194,(R (R Z4738 u12 12) u76 76),Z194,Z194⟩,⟨(R u71 Z1174 71),(R Z5435 u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2115 121),(R Z6264 u77 77),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3352,Z7089,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4831 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1464,Z5561,Z1464,Z1464⟩,⟨(R Z2347 u77 77),Z6580,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3642,(R Z7301 u77 77),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z722 7),(R Z4959 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1724,Z5710,Z1724,Z1724⟩,⟨(R (R Z2634 u59 59) u179 179),(R Z6823 u85 85),(R (R Z2634 u59 59) u179 179),(R (R Z2634 u59 59) u179 179)⟩,⟨(R (R Z4044 u12 12) u76 76),(R (R Z7595 u28 28) u116 116),(R (R Z4044 u12 12) u76 76),(R (R Z4044 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4494,(R Z7794 u116 116),(R u65 Z27 65)⟩,⟨(R u84 Z1013 84),Z5341,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1921 u103 103) u117 117),(R Z6024 u116 116),(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨(R u121 Z2954 121),Z6983,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z291,(R (R Z4774 u12 12) u76 76),Z291,Z291⟩,⟨Z1217,(R Z5462 u91 91),Z1217,Z1217⟩,⟨Z2166,(R Z6344 u116 116),Z2166,Z2166⟩,⟨Z3390,Z7127,Z3390,Z3390⟩⟩,⟨⟨Z484,(R (R Z4851 u12 12) u76 76),Z484,Z484⟩,⟨Z1564,Z5592,Z1564,Z1564⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),(R Z6704 u116 116),(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,⟨Z3729,(R Z7367 u77 77),Z3729,Z3729⟩⟩,⟨⟨(R Z784 u12 12),Z5198,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1751,Z5750,Z1751,Z1751⟩,⟨Z2669,(R Z6854 u116 116),Z2669,Z2669⟩,⟨Z4224,(R (R Z7643 u28 28) u85 85),Z4224,Z4224⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4563,(R Z7832 u116 116),(R u1 Z44 1)⟩,⟨Z1049,Z5371,Z1049,Z1049⟩,⟨(R Z1975 u110 110),Z6092,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z7021,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4793 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1268 121),(R Z5492 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u43 Z2243 43),Z6416,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3469,(R Z7179 u77 77),Z3469,Z3469⟩⟩,⟨⟨Z605,(R (R (R Z4879 u12 12) u76 76) u117 117),Z605,Z605⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5633,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2515 57),(R Z6746 u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨(R (R Z3982 u12 12) u76 76),Z7492,(R (R Z3982 u12 12) u76 76),(R (R Z3982 u12 12) u76 76)⟩⟩,⟨⟨(R u1 Z825 1),Z5227,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u43 Z1773 43),(R Z5819 u117 117),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6881 u116 116),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨Z4272,(R Z7696 u28 28),Z4272,Z4272⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4679 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5413 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u40 Z2041 40),Z6192,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u63 Z3231 63),(R Z7059 u77 77),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R (R Z4811 u12 12) u76 76) u91 91),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R Z1339 u94 94),(R Z5517 u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6496 u28 28),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3524,(R Z7251 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z4899 u12 12) u76 76) u117 117),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1672 1),Z5684,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6773 u77 77),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨(R (R Z4010 u12 12) u76 76),(R Z7537 u116 116),(R (R Z4010 u12 12) u76 76),(R (R Z4010 u12 12) u76 76)⟩⟩,⟨⟨(R u84 Z892 84),Z5275,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1828,Z5845,Z1828,Z1828⟩,⟨(R u63 Z2836 63),Z6900,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨(R Z4340 u91 91),(R Z7741 u28 28),(R Z4340 u91 91),(R Z4340 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4428,(R Z7774 u116 116),(R u1 Z15 1)⟩,⟨(R u84 Z947 84),(R Z5316 u91 91),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1871,Z5980,Z1871,Z1871⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6957 u116 116),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4744 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1184,(R (R Z5439 u91 91) u117 117),Z1184,Z1184⟩,⟨(R u121 Z2128 121),(R (R Z6288 u77 77) u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3359,(R Z7097 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R Z436 u77 77),(R (R Z4835 u12 12) u76 76),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5569,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2405,Z6602,Z2405,Z2405⟩,⟨Z3651,(R (R Z7322 u28 28) u77 77),Z3651,Z3651⟩⟩,⟨⟨(R u71 Z739 71),Z4966,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1734,Z5730,Z1734,Z1734⟩,⟨Z2656,(R Z6839 u28 28),Z2656,Z2656⟩,⟨Z4068,(R Z7603 u116 116),Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4524,Z7800,(R u65 Z31 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5350,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u40 Z1925 40),Z6036,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u121 Z2958 121),(R Z6992 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z296,(R (R Z4779 u12 12) u76 76),Z296,Z296⟩,⟨(R u84 Z1225 84),(R (R Z5469 u91 91) u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2185 u110 110),Z6360,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3417,(R Z7131 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4856 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1574,Z5603,Z1574,Z1574⟩,⟨(R u40 Z2463 40),Z6714,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3799,(R Z7413 u28 28),Z3799,Z3799⟩⟩,⟨⟨Z798,(R Z5208 u91 91),Z798,Z798⟩,⟨Z1755,Z5766,Z1755,Z1755⟩,⟨Z2677,Z6859,Z2677,Z2677⟩,⟨(R Z4240 u117 117),(R Z7652 u85 85),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4632,(R Z7849 u116 116),(R u65 Z64 65)⟩,⟨Z1082,(R Z5378 u117 117),Z1082,Z1082⟩,⟨(R u40 (R u7 Z1986 7) 40),Z6116,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188),Z7038,(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188),(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4797 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1280 121),(R Z5497 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u43 Z2248 43),Z6440,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3475,Z7208,Z3475,Z3475⟩⟩,⟨⟨Z618,(R (R Z4884 u12 12) u76 76),Z618,Z618⟩,⟨Z1637,(R Z5643 u117 117),Z1637,Z1637⟩,⟨(R u57 Z2525 57),Z6755,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨(R (R Z3988 u12 12) u76 76),(R (R Z7510 u85 85) u116 116),(R (R Z3988 u12 12) u76 76),(R (R Z3988 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z845 65),Z5241,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1814 u103 103),(R Z5824 u117 117),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u126 Z2813 126),Z6887,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4292,Z7715,Z4292,Z4292⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4686,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5420 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u40 Z2052 40),Z6208,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z3317,Z7069,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4816 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1358,Z5522,Z1358,Z1358⟩,⟨(R Z2294 u76 76),Z6524,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3548,Z7258,Z3548,Z3548⟩⟩,⟨⟨(R (R (R Z701 u77 77) u94 94) u110 110),Z4924,(R (R (R Z701 u77 77) u94 94) u110 110),(R (R (R Z701 u77 77) u94 94) u110 110)⟩,⟨(R u65 Z1692 65),Z5690,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2605,Z6798,Z2605,Z2605⟩,⟨(R (R Z4024 u12 12) u76 76),Z7554,(R (R Z4024 u12 12) u76 76),(R (R Z4024 u12 12) u76 76)⟩⟩,⟨⟨(R u84 Z901 84),Z5289,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1832,(R Z5853 u117 117),Z1832,Z1832⟩,⟨Z2858,Z6916,Z2858,Z2858⟩,⟨(R Z4352 u91 91),(R Z7748 u28 28),(R Z4352 u91 91),(R Z4352 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4456 u117 117),Z7779,(R u65 Z19 65)⟩,⟨(R u84 Z998 84),(R (R Z5323 u91 91) u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1888,Z5996,Z1888,Z1888⟩,⟨(R u57 Z2946 57),(R Z6969 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z265,(R (R Z4748 u12 12) u76 76),Z265,Z265⟩,⟨Z1202,(R Z5447 u91 91),Z1202,Z1202⟩,⟨Z2145,(R Z6304 u85 85),Z2145,Z2145⟩,⟨Z3376,(R (R Z7108 u28 28) u85 85),Z3376,Z3376⟩⟩,⟨⟨Z457,(R (R Z4841 u12 12) u76 76),Z457,Z457⟩,⟨Z1553,(R Z5577 u117 117),Z1553,Z1553⟩,⟨(R u63 (R u43 Z2413 43) 63),Z6628,(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,⟨Z3666,(R (R Z7335 u77 77) u85 85),Z3666,Z3666⟩⟩,⟨⟨(R u71 Z751 71),Z5018,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1739,Z5738,Z1739,Z1739⟩,⟨(R Z2660 u116 116),(R Z6844 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z4100,(R Z7621 u116 116),Z4100,Z4100⟩⟩⟩,⟨⟨⟨Z35,(R Z4539 u117 117),(R Z7815 u116 116),Z35⟩,⟨Z1027,Z5356,Z1027,Z1027⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6052,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2962 121),(R (R Z6999 u28 28) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4784 u12 12) u76 76) u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1232,(R Z5482 u91 91),Z1232,Z1232⟩,⟨(R u43 Z2196 43),Z6380,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3428,(R Z7143 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4862 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1601 u91 91) u127 127),Z5612,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6724,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3824,(R (R Z7451 u28 28) u116 116),Z3824,Z3824⟩⟩,⟨⟨(R Z805 u76 76),(R Z5215 u91 91),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1759,(R Z5775 u117 117),Z1759,Z1759⟩,⟨(R Z2689 u20 20),Z6865,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z4248,(R Z7657 u85 85),Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4644,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5394,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1993 7),Z6144,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3120 u128 128),(R Z7051 u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R (R (R Z4802 u12 12) u76 76) u91 91),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z5504 u91 91) u117 117),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2256,(R (R Z6456 u28 28) u85 85),Z2256,Z2256⟩,⟨Z3500,Z7220,Z3500,Z3500⟩⟩,⟨⟨Z625,(R (R Z4889 u12 12) u76 76),Z625,Z625⟩,⟨(R (R Z1654 u94 94) u128 128),Z5655,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2547 121),Z6760,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨(R (R Z3996 u12 12) u76 76),Z7519,(R (R Z3996 u12 12) u76 76),(R (R Z3996 u12 12) u76 76)⟩⟩,⟨⟨(R Z859 u85 85),Z5251,(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1818,Z5830,Z1818,Z1818⟩,⟨(R Z2821 u117 117),(R Z6891 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z4304,(R Z7730 u116 116),Z4304,Z4304⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4704,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1145 7),(R Z5425 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u40 Z2056 40),Z6232,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨Z3321,Z7076,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4821 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1431 84),Z5532,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2313,(R Z6544 u28 28),Z2313,Z2313⟩,⟨Z3610,Z7265,Z3610,Z3610⟩⟩,⟨⟨Z705,Z4939,Z705,Z705⟩,⟨(R u65 Z1700 65),Z5695,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2611,(R Z6808 u28 28),Z2611,Z2611⟩,⟨(R (R Z4030 u12 12) u76 76),(R Z7577 u85 85),(R (R Z4030 u12 12) u76 76),(R (R Z4030 u12 12) u76 76)⟩⟩,⟨⟨(R u84 Z906 84),Z5295,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u40 Z1836 40),(R Z5858 u117 117),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),(R Z6921 u77 77),(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩,⟨Z4372,(R Z7753 u28 28),Z4372,Z4372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4396,(R Z7765 u28 28),(R u1 Z6 1)⟩,⟨Z917,Z5301,Z917,Z917⟩,⟨Z1853,(R Z5869 u117 117),Z1853,Z1853⟩,⟨Z2885,Z6937,Z2885,Z2885⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z4734 u12 12) u76 76),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u71 Z1163 71),(R Z5431 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z6252 u77 77),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3326,Z7084,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4827 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1447,Z5548,Z1447,Z1447⟩,⟨(R (R Z2344 u77 77) u110 110),(R Z6568 u28 28),(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,⟨Z3635,(R (R Z7295 u77 77) u85 85),Z3635,Z3635⟩⟩,⟨⟨(R u7 Z716 7),(R Z4955 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,(R Z5702 u117 117),Z1712,Z1712⟩,⟨Z2623,(R Z6820 u85 85),Z2623,Z2623⟩,⟨(R (R Z4040 u12 12) u76 76),(R Z7591 u28 28),(R (R Z4040 u12 12) u76 76),(R (R Z4040 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4482,Z7791,(R u65 Z24 65)⟩,⟨(R u84 Z1007 84),Z5330,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1902,Z6016,Z1902,Z1902⟩,⟨(R u121 Z2951 121),(R Z6976 u85 85),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z271,(R (R Z4771 u12 12) u76 76),Z271,Z271⟩,⟨(R u84 Z1209 84),(R Z5456 u91 91),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6324,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3385,Z7121,Z3385,Z3385⟩⟩,⟨⟨Z473,(R (R Z4846 u12 12) u76 76),Z473,Z473⟩,⟨Z1559,Z5584,Z1559,Z1559⟩,⟨(R (R Z2449 u103 103) u107 107),Z6664,(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,⟨Z3692,(R (R Z7358 u28 28) u77 77),Z3692,Z3692⟩⟩,⟨⟨(R Z780 u12 12),(R Z5193 u91 91),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1746,Z5744,Z1746,Z1746⟩,⟨Z2665,Z6849,Z2665,Z2665⟩,⟨Z4204,(R Z7634 u85 85),Z4204,Z4204⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4560,(R Z7828 u116 116),(R u1 Z40 1)⟩,⟨Z1044,Z5366,Z1044,Z1044⟩,⟨(R (R Z1971 u104 104) u110 110),Z6072,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7007 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4789 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1245 57),(R Z5488 u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R u43 Z2210 43) u59 59) u171 171),Z6408,(R (R (R u43 Z2210 43) u59 59) u171 171),(R (R (R u43 Z2210 43) u59 59) u171 171)⟩,⟨Z3446,Z7159,Z3446,Z3446⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4876 u12 12) u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1606,(R Z5628 u117 117),Z1606,Z1606⟩,⟨Z2507,Z6740,Z2507,Z2507⟩,⟨Z3966,(R Z7472 u116 116),Z3966,Z3966⟩⟩,⟨⟨(R u1 Z814 1),Z5222,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1764,(R Z5784 u117 117),Z1764,Z1764⟩,⟨Z2738,(R Z6872 u116 116),Z2738,Z2738⟩,⟨Z4264,(R Z7688 u28 28),Z4264,Z4264⟩⟩⟩,⟨⟨⟨Z88,Z4665,Z88,Z88⟩,⟨(R (R Z1124 u85 85) u94 94),Z5401,(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨(R u40 Z2035 40),Z6180,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u126 Z3197 126),(R (R Z7056 u77 77) u85 85),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R (R Z4808 u12 12) u76 76) u91 91),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1328,Z5514,Z1328,Z1328⟩,⟨Z2282,(R Z6484 u85 85),Z2282,Z2282⟩,⟨Z3517,Z7247,Z3517,Z3517⟩⟩,⟨⟨Z663,(R (R Z4895 u12 12) u76 76),Z663,Z663⟩,⟨Z1659,Z5667,Z1659,Z1659⟩,⟨Z2570,(R Z6770 u77 77),Z2570,Z2570⟩,⟨(R (R Z4005 u12 12) u76 76),Z7532,(R (R Z4005 u12 12) u76 76),(R (R Z4005 u12 12) u76 76)⟩⟩,⟨⟨Z882,Z5271,Z882,Z882⟩,⟨(R u40 Z1823 40),Z5841,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2831,Z6897,Z2831,Z2831⟩,⟨(R Z4322 u91 91),(R Z7738 u28 28),(R Z4322 u91 91),(R Z4322 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4412,Z7769,(R u1 Z11 1)⟩,⟨(R Z941 u20 20),(R Z5307 u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1868 u116 116),(R Z5968 u77 77),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2908,(R Z6949 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4739 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5436 u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2117 121),(R Z6268 u77 77),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3353,Z7094,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4832 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5562 u117 117),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2401,Z6592,Z2401,Z2401⟩,⟨Z3644,(R (R Z7308 u77 77) u85 85),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z723 7),(R Z4960 u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1726,Z5715,Z1726,Z1726⟩,⟨Z2651,(R Z6826 u85 85),Z2651,Z2651⟩,⟨Z4056,(R Z7596 u28 28),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4498 u117 117),Z7795,(R u65 Z28 65)⟩,⟨(R u84 Z1017 84),Z5342,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1922 u117 117),Z6028,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2955 121),Z6985,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z293,(R (R Z4776 u12 12) u76 76),Z293,Z293⟩,⟨(R u84 Z1219 84),(R Z5466 u91 91),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2171,Z6348,Z2171,Z2171⟩,⟨Z3412,(R Z7128 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z485,(R (R Z4852 u12 12) u76 76),Z485,Z485⟩,⟨(R u63 Z1566 63),Z5596,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2454,Z6708,Z2454,Z2454⟩,⟨Z3756,(R (R Z7375 u77 77) u116 116),Z3756,Z3756⟩⟩,⟨⟨Z787,Z5200,Z787,Z787⟩,⟨Z1752,Z5761,Z1752,Z1752⟩,⟨Z2671,Z6855,Z2671,Z2671⟩,⟨Z4232,(R (R Z7645 u28 28) u85 85),Z4232,Z4232⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4576 u117 117),Z7837,(R u1 Z45 1)⟩,⟨Z1076,Z5374,Z1076,Z1076⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6096 u116 116),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3071,(R Z7034 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4794 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1270 121),(R Z5494 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u43 Z2244 43),Z6420,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3470,(R Z7185 u77 77),Z3470,Z3470⟩⟩,⟨⟨Z606,(R (R Z4880 u12 12) u76 76),Z606,Z606⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5635,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2516 57),Z6747,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨(R (R Z3984 u12 12) u76 76),(R (R Z7502 u28 28) u85 85),(R (R Z3984 u12 12) u76 76),(R (R Z3984 u12 12) u76 76)⟩⟩,⟨⟨(R u1 Z828 1),(R Z5231 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1788,Z5820,Z1788,Z1788⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6884,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨Z4284,Z7701,Z4284,Z4284⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4680 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1129,Z5415,Z1129,Z1129⟩,⟨(R u40 Z2042 40),(R Z6196 u28 28),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R Z7061 u77 77),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4813 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1340 u94 94),Z5518,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6500,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3545,(R Z7253 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z4901 u12 12) u76 76),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1677 1),Z5685,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6776 u77 77),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨(R (R Z4012 u12 12) u76 76),Z7538,(R (R Z4012 u12 12) u76 76),(R (R Z4012 u12 12) u76 76)⟩⟩,⟨⟨(R u84 Z894 84),Z5285,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u40 Z1829 40),(R Z5847 u117 117),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u63 Z2839 63),(R Z6901 u77 77),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨(R Z4345 u91 91),(R Z7744 u28 28),(R Z4345 u91 91),(R Z4345 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4440,Z7775,(R u1 Z16 1)⟩,⟨(R u84 Z950 84),(R Z5317 u91 91),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1877,(R Z5984 u85 85),Z1877,Z1877⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6960,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4745 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1191,(R Z5441 u91 91),Z1191,Z1191⟩,⟨(R Z2131 u107 107),(R Z6292 u77 77),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3372,Z7100,Z3372,Z3372⟩⟩,⟨⟨Z440,(R (R Z4836 u12 12) u76 76),Z440,Z440⟩,⟨(R (R Z1495 u85 85) u94 94),Z5572,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u63 (R u43 Z2407 43) 63),Z6604,(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,⟨Z3661,(R Z7323 u77 77),Z3661,Z3661⟩⟩,⟨⟨(R u71 Z740 71),Z4968,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1735,Z5733,Z1735,Z1735⟩,⟨Z2657,(R Z6840 u28 28),Z2657,Z2657⟩,⟨Z4072,Z7612,Z4072,Z4072⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4531,(R Z7801 u116 116),(R u65 Z32 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5352,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u40 Z1928 40),(R Z6040 u77 77),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u121 Z2959 121),(R Z6994 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z297,(R (R (R Z4780 u12 12) u76 76) u117 117),Z297,Z297⟩,⟨(R u84 Z1226 84),(R Z5470 u91 91),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2187 u110 110),(R Z6364 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3422,(R Z7134 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4857 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1581,Z5606,Z1581,Z1581⟩,⟨(R u40 Z2472 40),(R Z6715 u77 77),(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3800,(R Z7444 u28 28),Z3800,Z3800⟩⟩,⟨⟨Z799,(R Z5209 u91 91),Z799,Z799⟩,⟨Z1756,Z5769,Z1756,Z1756⟩,⟨Z2678,Z6860,Z2678,Z2678⟩,⟨Z4244,(R Z7653 u85 85),Z4244,Z4244⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4636 u117 117),Z7850,(R u65 Z65 65)⟩,⟨Z1088,Z5379,Z1088,Z1088⟩,⟨(R u40 (R u7 Z1987 7) 40),Z6120,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨Z3107,(R Z7041 u85 85),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4799 u12 12) u76 76) u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1282 u91 91),(R (R Z5499 u91 91) u117 117),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u43 Z2250 43),(R Z6444 u116 116),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3488,Z7214,Z3488,Z3488⟩⟩,⟨⟨Z620,(R (R (R Z4885 u12 12) u76 76) u117 117),Z620,Z620⟩,⟨Z1638,Z5644,Z1638,Z1638⟩,⟨(R u121 Z2535 121),Z6756,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨(R (R (R Z3990 u12 12) u76 76) u91 91),(R Z7512 u28 28),(R (R (R Z3990 u12 12) u76 76) u91 91),(R (R (R Z3990 u12 12) u76 76) u91 91)⟩⟩,⟨⟨(R u65 Z847 65),(R Z5243 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1815 u107 107),Z5826,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u126 Z2815 126),Z6888,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4296,(R Z7716 u116 116),Z4296,Z4296⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4688,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5421 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u40 Z2053 40),Z6212,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z3318,(R Z7070 u85 85),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4818 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z5524,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨Z2295,(R Z6528 u116 116),Z2295,Z2295⟩,⟨Z3550,Z7261,Z3550,Z3550⟩⟩,⟨⟨(R (R (R Z702 u77 77) u94 94) u110 110),Z4930,(R (R (R Z702 u77 77) u94 94) u110 110),(R (R (R Z702 u77 77) u94 94) u110 110)⟩,⟨(R u65 Z1694 65),Z5691,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2607 u116 116),Z6799,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨(R (R Z4026 u12 12) u76 76),(R Z7564 u116 116),(R (R Z4026 u12 12) u76 76),(R (R Z4026 u12 12) u76 76)⟩⟩,⟨⟨(R u84 Z903 84),Z5290,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1833,Z5854,Z1833,Z1833⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z6918 u77 77),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,⟨(R (R Z4356 u91 91) u117 117),(R Z7750 u28 28),(R (R Z4356 u91 91) u117 117),(R (R Z4356 u91 91) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4457,(R Z7780 u116 116),(R u65 Z20 65)⟩,⟨(R u84 Z999 84),(R Z5324 u91 91),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1893,Z6000,Z1893,Z1893⟩,⟨(R u57 Z2947 57),Z6970,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z267,(R (R Z4749 u12 12) u76 76),Z267,Z267⟩,⟨(R Z1203 u20 20),(R Z5448 u91 91),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2151,Z6308,Z2151,Z2151⟩,⟨Z3378,(R Z7109 u85 85),Z3378,Z3378⟩⟩,⟨⟨Z459,(R (R Z4842 u12 12) u76 76),Z459,Z459⟩,⟨Z1554,Z5578,Z1554,Z1554⟩,⟨(R u63 Z2415 63),Z6632,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3670,(R (R Z7336 u77 77) u85 85),Z3670,Z3670⟩⟩,⟨⟨(R Z754 u77 77),Z5036,(R Z754 u77 77),(R Z754 u77 77)⟩,⟨Z1740,(R Z5739 u117 117),Z1740,Z1740⟩,⟨(R Z2661 u116 116),(R Z6845 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4104,Z7622,Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4540 u117 117),Z7820,(R u1 Z36 1)⟩,⟨Z1032,(R Z5359 u117 117),Z1032,Z1032⟩,⟨Z1956,(R Z6056 u85 85),Z1956,Z1956⟩,⟨(R u121 Z2963 121),Z7001,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4785 u12 12) u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1235,(R Z5483 u91 91),Z1235,Z1235⟩,⟨(R u43 Z2198 43),Z6392,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3430,Z7144,Z3430,Z3430⟩⟩,⟨⟨Z493,(R (R Z4863 u12 12) u76 76),Z493,Z493⟩,⟨(R (R Z1602 u91 91) u127 127),Z5614,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6728,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3854,Z7457,Z3854,Z3854⟩⟩,⟨⟨(R Z806 u76 76),(R Z5216 u91 91),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1760,(R Z5779 u117 117),Z1760,Z1760⟩,⟨(R Z2691 u20 20),Z6866,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨(R Z4253 u91 91),(R (R Z7658 u85 85) u116 116),(R Z4253 u91 91),(R Z4253 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4650,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,Z5395,Z1114,Z1114⟩,⟨(R u7 Z1995 7),Z6160,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3121 u116 116),Z7052,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z334,(R (R (R Z4803 u12 12) u76 76) u91 91),Z334,Z334⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5506 u91 91),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2259,(R Z6460 u85 85),Z2259,Z2259⟩,⟨Z3501,(R Z7225 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z652,(R (R (R Z4890 u12 12) u76 76) u117 117),Z652,Z652⟩,⟨(R (R Z1655 u94 94) u128 128),Z5656,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u121 Z2548 121),Z6761,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨(R (R Z3998 u12 12) u76 76),(R Z7520 u116 116),(R (R Z3998 u12 12) u76 76),(R (R Z3998 u12 12) u76 76)⟩⟩,⟨⟨Z864,(R Z5254 u117 117),Z864,Z864⟩,⟨(R u40 Z1819 40),(R Z5832 u117 117),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2825,Z6892,Z2825,Z2825⟩,⟨Z4306,(R Z7733 u28 28),Z4306,Z4306⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4711 u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1146 7),(R Z5426 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,(R Z6236 u77 77),Z2083,Z2083⟩,⟨Z3322,Z7078,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4822 u12 12) u76 76) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1433,Z5534,Z1433,Z1433⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6548 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3611,(R Z7270 u116 116),Z3611,Z3611⟩⟩,⟨⟨(R u7 Z707 7),Z4945,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1701 65),Z5696,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2612 u116 116),Z6809,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨(R (R Z4032 u12 12) u76 76),(R Z7578 u28 28),(R (R Z4032 u12 12) u76 76),(R (R Z4032 u12 12) u76 76)⟩⟩,⟨⟨Z907,Z5296,Z907,Z907⟩,⟨(R u40 Z1837 40),Z5860,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R (R Z2876 u103 103) u127 127),(R Z6923 u77 77),(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩,⟨Z4374,(R Z7755 u28 28),Z4374,Z4374⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36637 ok36637)
