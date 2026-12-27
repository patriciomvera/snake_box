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
private def s29140 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136353669906516) (lf 57349) (lf 57349)) (node (lf 11879637129) (lf 8855446071655795523656) (lf 11879637129) (lf 11879637129)) (node (lf 130305886822541) (lf 7231844329804901122060) (lf 130305886822541) (lf 130305886822541)) (lf 136905775325369)) (node (node (lf 221195) (lf 8043645201829859950636) (lf 221195) (lf 221195)) (node (lf 12953460911) (lf 9150621008329054142554) (lf 12953460911) (lf 12953460911)) (node (lf 6510288981) (lf 855785095008075808) (lf 6510288981) (lf 6510288981)) (lf 3211559)) (node (node (lf 46732801187861) (lf 8855446060660679245876) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228341815) (lf 137999849668634) (lf 4228341815) (lf 4228341815)) (node (lf 7181492323) (lf 7969876249829001691198) (lf 7181492323) (lf 7181492323)) (lf 1116987274648551468)) (node (node (lf 10625612834976808796176) (lf 7822284280641524072506) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 125908377182341) (lf 5534689829625983565832) (lf 125908377182341) (lf 125908377182341)) (lf 15906676909) (lf 112162266251316))) (node (node (node (lf 1204359) (lf 15435907174) (lf 1204359) (lf 1204359)) (node (lf 11678351522) (lf 9150539935839179931724) (lf 11678351522) (lf 11678351522)) (node (lf 6510207049) (lf 882786895388688404) (lf 6510207049) (lf 6510207049)) (lf 3187075)) (node (node (lf 918828891648401540) (lf 1116987273641803820) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3557187603) (lf 1080989262411546724) (lf 3557187603) (lf 3557187603)) (node (lf 123159866671304) (lf 7969849213937586257956) (lf 123159866671304) (lf 123159866671304)) (lf 3260741)) (node (node (lf 1237015) (lf 900825483422728246) (lf 1237015) (lf 1237015)) (node (lf 4362469408) (lf 1130525562998865952) (lf 4362469408) (lf 4362469408)) (node (lf 125909316706469) (lf 909834883848290372) (lf 125909316706469) (lf 125909316706469)) (lf 1080976068271767563)) (node (node (lf 1335331) (lf 8855419042361449857082) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 738665112659066888) (lf 1646665) (lf 1646665)) (lf 16108085478) (lf 15301640246))) (node (node (node (lf 4630814725) (lf 954848888547098652) (lf 4630814725) (lf 4630814725)) (node (lf 97318390243469) (lf 1117004865827848268) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107586627) (lf 6125039690877872898070) (lf 6107586627) (lf 6107586627)) (lf 3244301)) (node (node (lf 95668115996806) (lf 8043645206227906461748) (lf 95668115996806) (lf 95668115996806)) (node (lf 1098979476296319140) (lf 1130512367248523272) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1826911) (lf 8191246172719034187814) (lf 1826911) (lf 1826911)) (lf 3318163)) (node (node (lf 15944730714125) (lf 1026932871938015286) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235326147) (lf 1130514568285077542) (lf 15235326147) (lf 15235326147)) (lf 127008828350631) (lf 131948912394251)) (node (node (lf 55528894341157) (lf 8265096213702441074752) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286921) (lf 882780300735184904) (lf 5973286921) (lf 5973286921)) (lf 16175186096) (lf 109964048269376))) (node (node (node (lf 581639) (lf 1026906484061798428) (lf 581639) (lf 581639)) (node (lf 1564847) (lf 8855473099850629562452) (lf 1564847) (lf 1564847)) (node (lf 119311307530437) (lf 855771894291628058) (lf 119311307530437) (lf 119311307530437)) (lf 3293463)) (node (node (lf 11879456905) (lf 9150503893848021368884) (lf 11879456905) (lf 11879456905)) (node (lf 34638576115739) (lf 1130534357749841932) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510338137) (lf 104465953521726) (lf 6510338137) (lf 6510338137)) (lf 12886007872)) (node (node (lf 2080595991) (lf 1117012562409111606) (lf 2080595991) (lf 2080595991)) (node (lf 97926681115943860034904068) (lf 1130514569895690302) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 66527500755017) (lf 102266124582956)) (node (node (lf 125906229502117) (lf 8855473088855513284672) (lf 125906229502117) (lf 125906229502117)) (node (lf 99739700883462732043010058) (lf 7010429357724455305228) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2056403) (lf 13422641224)))) (node (node (node (node (lf 548869) (lf 14630600794) (lf 548869) (lf 548869)) (node (lf 12416491657) (lf 8855464086054305038408) (lf 12416491657) (lf 12416491657)) (node (lf 1062962225558880396) (lf 855785093665898508) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1121531563521802424)) (node (node (lf 80999653353768227677749252) (lf 8043681230626878980140) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16174686381) (lf 8486529217773582450784) (lf 16174686381) (lf 16174686381)) (node (lf 8120967257) (lf 7305793446681575456800) (lf 8120967257) (lf 8120967257)) (lf 3326247)) (node (node (lf 117108525670547) (lf 1116991671688314932) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115691405471) (lf 138001863180314) (lf 106115691405471) (lf 106115691405471)) (node (lf 15369789603) (lf 7969885257028256448574) (lf 15369789603) (lf 15369789603)) (lf 109960223064118)) (node (node (lf 106113677910173) (lf 8486367067296275890234) (lf 106113677910173) (lf 106113677910173)) (node (lf 8412670170696942895236) (lf 7231799291609604079624) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 62129856929895) (lf 125356405981236))) (node (node (node (lf 1597587) (lf 16643981418) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 9150566957436944203852) (lf 1417261) (lf 1417261)) (node (lf 7583932489) (lf 7231844334202947633172) (lf 7583932489) (lf 7583932489)) (lf 3260675)) (node (node (lf 647185) (lf 1008905279020384308) (lf 647185) (lf 647185)) (node (lf 12148170899) (lf 1117019159479009382) (lf 12148170899) (lf 12148170899)) (node (lf 1117015867454554312) (lf 8191264186018032074788) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3227975)) (node (node (lf 86871553228934) (lf 1008911876090232886) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115288670369) (lf 1130500274499485732) (lf 106115288670369) (lf 106115288670369)) (node (lf 1099004218327990436) (lf 8191327255104513048646) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 1008922871206674443)) (node (node (lf 1351843) (lf 8855473085556978401338) (lf 1351843) (lf 1351843)) (node (lf 40136939708425) (lf 882806691161735176) (lf 40136939708425) (lf 40136939708425)) (lf 131957436235950) (lf 16643981366))) (node (node (node (lf 13221568645) (lf 1035913683047727132) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 981901274113589332) (lf 1433647) (lf 1433647)) (node (lf 14698569923) (lf 891813891356016662) (lf 14698569923) (lf 14698569923)) (lf 3211535)) (node (node (lf 3288473613) (lf 9150449850652492824628) (lf 3288473613) (lf 3288473613)) (node (lf 34638307680295) (lf 134699302060040) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510338079) (lf 8781650069469870669862) (lf 6510338079) (lf 6510338079)) (lf 3285391)) (node (node (lf 17594132365324) (lf 981901273039798326) (lf 17594132365324) (lf 17594132365324)) (node (lf 14161633475) (lf 1130507971886301232) (lf 14161633475) (lf 14161633475)) (lf 135805189808295) (lf 105563585773596)) (node (node (lf 12148056227) (lf 8412697187890150195264) (lf 12148056227) (lf 12148056227)) (node (lf 110514274869385) (lf 891787499989942280) (lf 110514274869385) (lf 110514274869385)) (lf 679987) (lf 123158187999296))) (node (node (node (lf 1630343) (lf 1080949679992946716) (lf 1630343) (lf 1630343)) (node (lf 16040583343) (lf 9150666041026793046100) (lf 16040583343) (lf 16040583343)) (node (lf 1098997070630109380) (lf 101166210138138) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3244315)) (node (node (lf 1543675923) (lf 8486457135990288580660) (lf 1543675923) (lf 1543675923)) (node (lf 3959832602) (lf 137998775828502) (lf 3959832602) (lf 3959832602)) (node (lf 53332622901280) (lf 107764488405060) (lf 53332622901280) (lf 53332622901280)) (lf 14228185172)) (node (node (lf 6375596055) (lf 1117015860944044086) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289283) (lf 1103490773510832196) (lf 117111747289283) (lf 117111747289283)) (lf 66528037642313) (lf 116559775957036)) (node (node (lf 56628540203047) (lf 8043699260418551283784) (lf 56628540203047) (lf 56628540203047)) (node (lf 13691871426) (lf 7969660049559096819724) (lf 13691871426) (lf 13691871426)) (lf 1728691) (lf 119860458373196)))) (node (node (node (node (lf 286739) (lf 126458870415456) (lf 286739) (lf 286739)) (node (lf 96768164659336) (lf 9150620998433449492552) (lf 96768164659336) (lf 96768164659336)) (node (lf 778319) (lf 7305766414088694906892) (lf 778319) (lf 778319)) (lf 2056429)) (node (node (lf 112710479126669) (lf 954857686116761644) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174817457) (lf 8855473106447699329120) (lf 16174817457) (lf 16174817457)) (node (lf 66526426865737) (lf 891800694129475616) (lf 66526426865737) (lf 66526426865737)) (lf 3260721)) (node (node (lf 117110136348821) (lf 954865381221548086) (lf 117110136348821) (lf 117110136348821)) (node (lf 864796144299262110) (lf 16845176858) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 57731139264581) (lf 972881980096708670) (lf 57731139264581) (lf 57731139264581)) (lf 918844284206678088)) (node (node (lf 123705863938193) (lf 8043699252721969889338) (lf 123705863938193) (lf 123705863938193)) (node (lf 6912811079) (lf 882780298318921736) (lf 6912811079) (lf 6912811079)) (lf 7584211047) (lf 136351522422836))) (node (node (node (lf 872488965) (lf 8264916049926136627228) (lf 872488965) (lf 872488965)) (node (lf 3020193804) (lf 9150593979034708475980) (lf 3020193804) (lf 3020193804)) (node (lf 12396716463577138528272) (lf 855785094202769428) (lf 12396716463577138528272) (lf 12396716463577138528272)) (lf 3178761)) (node (node (lf 647215) (lf 7084387492795500675124) (lf 647215) (lf 647215)) (node (lf 1482805) (lf 137997836304392) (lf 1482805) (lf 1482805)) (node (lf 51683154083914) (lf 855785095410728998) (lf 51683154083914) (lf 51683154083914)) (lf 3244363)) (node (node (lf 50031738724379) (lf 1116998268757737526) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115221553312) (lf 1130525563267301412) (lf 106115221553312) (lf 106115221553312)) (node (lf 61029942616135) (lf 1071965570348154950) (lf 61029942616135) (lf 61029942616135)) (lf 1026943869403299936)) (node (node (lf 12013854883) (lf 8412616123096857378880) (lf 12013854883) (lf 12013854883)) (node (lf 57729259986953) (lf 101164197412872) (lf 57729259986953) (lf 57729259986953)) (lf 62129856913457) (lf 116560715481146))) (node (node (node (lf 11074183301) (lf 8412580074508629049372) (lf 11074183301) (lf 11074183301)) (node (lf 4228243495) (lf 8486511196778003169364) (lf 4228243495) (lf 4228243495)) (node (lf 48933972369429) (lf 7969849206241004863510) (lf 48933972369429) (lf 48933972369429)) (lf 3326223)) (node (node (lf 139273) (lf 8486403092794760036404) (lf 139273) (lf 139273)) (node (lf 34088551858198) (lf 1130484879725854732) (lf 34088551858198) (lf 34088551858198)) (node (lf 778319) (lf 8191246178216592326704) (lf 778319) (lf 778319)) (lf 3219847)) (node (node (lf 10738704524) (lf 116555346772022) (lf 10738704524) (lf 10738704524)) (node (lf 55530505150531) (lf 138000521297968) (lf 55530505150531) (lf 55530505150531)) (lf 1108012517094375590) (lf 123155772080156)) (node (node (lf 125906229436579) (lf 9150566950839874437184) (lf 125906229436579) (lf 125906229436579)) (node (lf 110514207752328) (lf 999873891047030792) (lf 110514207752328) (lf 110514207752328)) (lf 2007267) (lf 131954281152576))) (node (node (node (lf 9740205138888510980100) (lf 864785690750533676) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 35737416605713) (lf 8855446081551400173658) (lf 35737416605713) (lf 35737416605713)) (node (lf 6376071239) (lf 108858631045146) (lf 6376071239) (lf 6376071239)) (lf 3178785)) (node (node (lf 12013707411) (lf 8265123228703135580212) (lf 12013707411) (lf 12013707411)) (node (lf 35738356244535) (lf 1130507970141470742) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101313184) (lf 1071965575314260038) (lf 15101313184) (lf 15101313184)) (lf 15436144742)) (node (node (lf 14966595743) (lf 1117018059967332406) (lf 14966595743) (lf 14966595743)) (node (lf 125907840344261) (lf 138001997692998) (lf 125907840344261) (lf 125907840344261)) (lf 60480320979018) (lf 126455380754476)) (node (node (lf 10847144912193109417990) (lf 8265096218100487585864) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5167996997) (lf 747674506507796492) (lf 5167996997) (lf 5167996997)) (lf 2007253) (lf 131955086458956)))) (node (node (node (node (lf 1106053) (lf 126459138850916) (lf 1106053) (lf 1106053)) (node (lf 12550791341) (lf 8043735291414593568844) (lf 12550791341) (lf 12550791341)) (node (lf 7449731147) (lf 891789699013197836) (lf 7449731147) (lf 7449731147)) (lf 901214)) (node (node (lf 112711552835717) (lf 8855419034664868462636) (lf 112711552835717) (lf 112711552835717)) (node (lf 1466419) (lf 9150666047623862812768) (lf 1466419) (lf 1466419)) (node (lf 136904298930389) (lf 828753601907441700) (lf 136904298930389) (lf 136904298930389)) (lf 3350935)) (node (node (lf 954862087519248530) (lf 1035930175722176566) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 35738356162593) (lf 138001058627616) (lf 35738356162593) (lf 35738356162593)) (node (lf 57181383442500) (lf 1071961172301643838) (lf 57181383442500) (lf 57181383442500)) (lf 109960223342664)) (node (node (lf 1008894837821505680) (lf 954865382698156090) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1035937878814244998) (lf 720650714149552136) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 7449960527) (lf 13690830902))) (node (node (node (lf 1409392645) (lf 8264952078723155656732) (lf 1409392645) (lf 1409392645)) (node (lf 15906250925) (lf 1035940071595622476) (lf 15906250925) (lf 15906250925)) (node (lf 1728595) (lf 101165002719252) (lf 1728595) (lf 1728595)) (lf 3293449)) (node (node (lf 1433745) (lf 837768493851426868) (lf 1433745) (lf 1433745)) (node (lf 3557064724) (lf 138001058430984) (lf 3557064724) (lf 3557064724)) (node (lf 137453853434066) (lf 972878685722574886) (lf 137453853434066) (lf 137453853434066)) (lf 3260753)) (node (node (lf 85232590957989897410068490) (lf 109958276907062) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033746499) (lf 138001058676774) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 1071975465952804952) (lf 61029808136231) (lf 61029808136231)) (lf 1117015860944044043)) (node (node (lf 1351717) (lf 8486421113790339317824) (lf 1351717) (lf 1351717)) (node (lf 57730333745221) (lf 7305793433487435923464) (lf 57730333745221) (lf 57730333745221)) (lf 132507192107185) (lf 126456320278586))) (node (node (node (lf 1105927) (lf 981870487788011548) (lf 1105927) (lf 1105927)) (node (lf 11879702695) (lf 1026937270387376212) (lf 11879702695) (lf 11879702695)) (node (lf 48384216547348) (lf 882787997316579350) (lf 48384216547348) (lf 48384216547348)) (lf 3277077)) (node (node (lf 9731940489) (lf 8043699249423435006004) (lf 9731940489) (lf 9731940489)) (node (lf 16711622837) (lf 1130500272888872972) (lf 16711622837) (lf 16711622837)) (node (lf 123160269373598) (lf 882809992917844030) (lf 123160269373598) (lf 123160269373598)) (lf 12080701492)) (node (node (lf 2214846491) (lf 1026940568519524406) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 138003608961118) (lf 55531042086981) (lf 55531042086981)) (lf 66527500755045) (lf 131951865233436)) (node (node (lf 12148056197) (lf 8855446067257749012544) (lf 12148056197) (lf 12148056197)) (node (lf 1663051) (lf 6051198665889813790732) (lf 1663051) (lf 1663051)) (lf 2023651) (lf 119860189937736))) (node (node (node (lf 13490004101) (lf 1026915279751790636) (lf 13490004101) (lf 13490004101)) (node (lf 11216124826914795126800) (lf 8855464095949909688410) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6375923735) (lf 7305658338692754096160) (lf 6375923735) (lf 6375923735)) (lf 3326241)) (node (node (lf 945853788350218387) (lf 8855419039062914973748) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 35738356211743) (lf 137998776467478) (lf 35738356211743) (lf 35738356211743)) (node (lf 6913040483) (lf 1071975470918910040) (lf 6913040483) (lf 6913040483)) (lf 16644104312)) (node (node (lf 999903581619609750) (lf 131948912394294) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 125907571875973) (lf 138003608305758) (lf 125907571875973) (lf 125907571875973)) (lf 16175177957) (lf 12080037940)) (node (node (lf 11879637157) (lf 8265123239698251857992) (lf 11879637157) (lf 11879637157)) (node (lf 42336164282380) (lf 909804095509053452) (lf 42336164282380) (lf 42336164282380)) (lf 2039929) (lf 125358553464916))))) (node (node (node (node (node (lf 90117) (lf 123159932829786) (lf 90117) (lf 90117)) (node (lf 12416508041) (lf 9150593976835685220424) (lf 12416508041) (lf 12416508041)) (node (lf 129756131049668) (lf 7305631306099873546252) (lf 129756131049668) (lf 129756131049668)) (lf 136905708437720)) (node (node (lf 614411) (lf 8412580083304722071596) (lf 614411) (lf 614411)) (node (lf 16174686383) (lf 1080983764853407834) (lf 16174686383) (lf 16174686383)) (node (lf 5973385289) (lf 891813892027105312) (lf 5973385289) (lf 5973385289)) (lf 3227943)) (node (node (lf 10182836931262867980292) (lf 9150593965840568942644) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4228341791) (lf 138000520839194) (lf 4228341791) (lf 4228341791)) (node (lf 7181459523) (lf 8191237178713918963774) (lf 7181459523) (lf 7181459523)) (lf 1008905281637974068)) (node (node (lf 10625756950164884652048) (lf 8043645209526441345082) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8412670172896167502018) (lf 7231790284410349322248) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15906480301) (lf 116560312827956))) (node (node (node (lf 1335431) (lf 131956831289446) (lf 1335431) (lf 1335431)) (node (lf 12483674284) (lf 8265123241897275113548) (lf 12483674284) (lf 12483674284)) (node (lf 7583948873) (lf 891794094777647124) (lf 7583948873) (lf 7583948873)) (lf 3195139)) (node (node (lf 918828892453732493) (lf 918833285130797108) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3959873587) (lf 1117018059967381604) (lf 3959873587) (lf 3959873587)) (node (lf 136354476007636) (lf 7305793448880598712356) (lf 136354476007636) (lf 136354476007636)) (lf 3342661)) (node (node (lf 3691241495) (lf 918839882200645686) (lf 3691241495) (lf 3691241495)) (node (lf 106115691389105) (lf 137999447556128) (lf 106115691389105) (lf 106115691389105)) (node (lf 130307497435301) (lf 972885278631592004) (lf 130307497435301) (lf 130307497435301)) (lf 1117004866834595916)) (node (node (lf 2617548835) (lf 8855464078357723643962) (lf 2617548835) (lf 2617548835)) (node (lf 4899528773) (lf 828753600028393480) (lf 4899528773) (lf 4899528773)) (lf 131957436235950) (lf 15435874358))) (node (node (node (lf 9463472261) (lf 981870486713974812) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577741) (lf 9150666036628746534988) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698586323) (lf 8191075027137100775446) (lf 14698586323) (lf 14698586323)) (lf 3260685)) (node (node (lf 1187857) (lf 8265006135112823734324) (lf 1187857) (lf 1187857)) (node (lf 1098979476296319124) (lf 1130514566271811592) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6510338139) (lf 891803992664358950) (lf 6510338139) (lf 6510338139)) (lf 3211625)) (node (node (lf 18143888187405) (lf 1035940071326974006) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624729795) (lf 1130525563401519142) (lf 13624729795) (lf 13624729795)) (lf 135805726941383) (lf 94568469331996)) (node (node (lf 55528894275589) (lf 8412670166292385923136) (lf 55528894275589) (lf 55528894275589)) (node (lf 7047028745) (lf 7453376393276635529224) (lf 7047028745) (lf 7047028745)) (lf 16175169712) (lf 112163071557696))) (node (node (node (lf 1122439) (lf 8855464061865049227292) (lf 1122439) (lf 1122439)) (node (lf 1958063) (lf 9150621005030519259220) (lf 1958063) (lf 1958063)) (node (lf 119311307530389) (lf 882793492458504218) (lf 119311307530389) (lf 119311307530389)) (lf 3326231)) (node (node (lf 11879587985) (lf 8043735278220454035508) (lf 11879587985) (lf 11879587985)) (node (lf 4161232946) (lf 137998641610772) (lf 4161232946) (lf 4161232946)) (node (lf 53332690018337) (lf 1071961177267748926) (lf 53332690018337) (lf 53332690018337)) (lf 13422878792)) (node (node (lf 4228112411) (lf 1026943867054456886) (lf 4228112411) (lf 4228112411)) (node (lf 112713432342723) (lf 1130525565012131902) (lf 112713432342723) (lf 112713432342723)) (lf 66528037642341) (lf 105564659515436)) (node (node (lf 125905692565637) (lf 9150620994035402981440) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291233317385788735498) (lf 7231790286609372577804) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2056371) (lf 131954818023496)))) (node (node (node (node (lf 155655) (lf 131956025983066) (lf 155655) (lf 155655)) (node (lf 12416589961) (lf 9150611991234194735176) (lf 12416589961) (lf 12416589961)) (node (lf 129756131000460) (lf 891813890684928012) (lf 129756131000460) (lf 129756131000460)) (lf 136905573990584)) (node (node (lf 81000833945388945089052676) (lf 900814490588217388) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 132504104607917) (lf 1026943867457142880) (lf 132504104607917) (lf 132504104607917)) (node (lf 8120901705) (lf 882793494874718240) (lf 8120901705) (lf 8120901705)) (lf 3178801)) (node (node (lf 117110136283283) (lf 9150666023434607001652) (lf 117110136283283) (lf 117110136283283)) (node (lf 864796144299262110) (lf 138001997414426) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15504007363) (lf 8191246185913173721150) (lf 15504007363) (lf 15504007363)) (lf 125351036895239)) (node (node (lf 123705863954589) (lf 864793390150582330) (lf 123705863954589) (lf 123705863954589)) (node (lf 8412670172895966150788) (lf 7305586267904576503816) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7584211051) (lf 126455917625396))) (node (node (node (lf 1597603) (lf 136355548954736) (lf 1597603) (lf 1597603)) (node (lf 26941055082509) (lf 8486511192379956658252) (lf 26941055082509) (lf 26941055082509)) (node (lf 7584096333) (lf 7305631310497920057364) (lf 7584096333) (lf 7584096333)) (lf 3285391)) (node (node (lf 647179) (lf 98963160481844) (lf 647179) (lf 647179)) (node (lf 12550824099) (lf 9150666050922397696102) (lf 12550824099) (lf 12550824099)) (node (lf 1794139) (lf 8191327236412815376420) (lf 1794139) (lf 1794139)) (lf 3293511)) (node (node (lf 10134634630) (lf 1026926274868150326) (lf 10134634630) (lf 10134634630)) (node (lf 106115624272048) (lf 138001058660388) (lf 106115624272048) (lf 106115624272048)) (node (lf 9003074083391570215076) (lf 972886378143219782) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1117009264881107028)) (node (node (lf 12013838499) (lf 9150666026733141884986) (lf 12013838499) (lf 12013838499)) (node (lf 5973286983) (lf 891813890416492552) (lf 5973286983) (lf 5973286983)) (lf 16040902830) (lf 105565599039546))) (node (node (node (lf 10000375941) (lf 85769020948508) (lf 10000375941) (lf 10000375941)) (node (lf 3288719399) (lf 8855419056655101018196) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 972878684648833046) (lf 14698569875) (lf 14698569875)) (lf 3244303)) (node (node (lf 139277) (lf 7527172400960118521908) (lf 139277) (lf 139277)) (node (lf 34638307680279) (lf 137997836943368) (lf 34638307680279) (lf 34638307680279)) (node (lf 6510338079) (lf 101166881767472) (lf 6510338079) (lf 6510338079)) (lf 3309935)) (node (node (lf 88521223348365) (lf 1008922871206674486) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235375299) (lf 1130512369932877872) (lf 15235375299) (lf 15235375299)) (lf 1108016365720846534) (lf 109961632350236)) (node (node (lf 15369281699) (lf 8486484164185122619456) (lf 15369281699) (lf 15369281699)) (node (lf 119310502125705) (lf 909801898499457032) (lf 119310502125705) (lf 119310502125705)) (lf 6577340466) (lf 125357211287616))) (node (node (node (lf 1122313) (lf 810742494550982700) (lf 1122313) (lf 1122313)) (node (lf 1450033) (lf 8412724223781565628506) (lf 1450033) (lf 1450033)) (node (lf 1098997070630109332) (lf 108863999754266) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3277083)) (node (node (lf 1812111379) (lf 954862084163272756) (lf 1812111379) (lf 1812111379)) (node (lf 12819325107) (lf 1130491477466808342) (lf 12819325107) (lf 12819325107)) (node (lf 123710025179297) (lf 909835988728627270) (lf 123710025179297) (lf 123710025179297)) (lf 15033491552)) (node (node (lf 6375858207) (lf 1035953265466703926) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311491) (lf 1130534361507938372) (lf 125907840311491) (lf 125907840311491)) (lf 13282160193960349040712) (lf 119858310889516)) (node (node (lf 10846928735012479320070) (lf 8265060189303468556360) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14631403723) (lf 8191020978444014092300) (lf 14631403723) (lf 14631403723)) (lf 9224480056518695862450) (lf 123158993305676)))) (node (node (node (node (lf 548883) (lf 15033253984) (lf 548883) (lf 548883)) (node (lf 101166211170440) (lf 1080973869248757832) (lf 101166211170440) (lf 101166211170440)) (node (lf 909391) (lf 8191210129628363997196) (lf 909391) (lf 909391)) (lf 2007277)) (node (node (lf 112711552868493) (lf 9150539918246993887276) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686353) (lf 9150621011627589025888) (lf 16174686353) (lf 16174686353)) (node (lf 66526963769417) (lf 8781541979780278698016) (lf 66526963769417) (lf 66526963769417)) (lf 3309873)) (node (node (lf 117110136283269) (lf 981886979388424246) (lf 117110136283269) (lf 117110136283269)) (node (lf 105565935485086) (lf 138004682096666) (lf 105565935485086) (lf 105565935485086)) (node (lf 57731139264549) (lf 8781623061066245931070) (lf 57731139264549) (lf 57731139264549)) (lf 981894678989979720)) (node (node (lf 123708011454621) (lf 8486421110491804434490) (lf 123708011454621) (lf 123708011454621)) (node (lf 98531217785703672605851654) (lf 891787497707880456) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 62129856897103) (lf 12482723894))) (node (node (node (lf 1409359877) (lf 774704904928591900) (lf 1409359877) (lf 1409359877)) (node (lf 26391299260428) (lf 8486529206778466173004) (lf 26391299260428) (lf 26391299260428)) (node (lf 12396716473472877428752) (lf 882806691967041556) (lf 12396716473472877428752) (lf 12396716473472877428752)) (lf 3211529)) (node (node (lf 81605370723245044590002182) (lf 8043618184630142189620) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3557179428) (lf 1130493675550572552) (lf 3557179428) (lf 3557179428)) (node (lf 51683154083866) (lf 882806693175001126) (lf 51683154083866) (lf 51683154083866)) (lf 3178833)) (node (node (lf 85231410240267290920763402) (lf 954873077803057206) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1597507) (lf 1130534359360454692) (lf 1597507) (lf 1597507)) (node (lf 61029942616103) (lf 8191327257303536304202) (lf 61029942616103) (lf 61029942616103)) (lf 123154362876000)) (node (node (lf 15235080355) (lf 8043699256020504772672) (lf 15235080355) (lf 15235080355)) (node (lf 5973286981) (lf 7231979435594699227144) (lf 5973286981) (lf 5973286981)) (lf 7584210993) (lf 119859250413626))) (node (node (node (lf 13221666949) (lf 918820093004709916) (lf 13221666949) (lf 13221666949)) (node (lf 7449468967) (lf 1008922871877861460) (lf 7449468967) (lf 7449468967)) (node (lf 46734814781461) (lf 8191210135125922136086) (lf 46734814781461) (lf 46734814781461)) (lf 3178773)) (node (node (lf 3288604689) (lf 900818888634728500) (lf 3288604689) (lf 3288604689)) (node (lf 30239925518358) (lf 1130485979237498892) (lf 30239925518358) (lf 30239925518358)) (node (lf 123710025195679) (lf 891809490222497840) (lf 123710025195679) (lf 123710025195679)) (lf 1105931)) (node (node (lf 10537304204) (lf 1080980466318344246) (lf 10537304204) (lf 10537304204)) (node (lf 46734412161093) (lf 1130534360165761072) (lf 46734412161093) (lf 46734412161093)) (lf 1108016365720617126) (lf 125354795368476)) (node (node (lf 12148121765) (lf 8412724209487914467392) (lf 12148121765) (lf 12148121765)) (node (lf 972888033719779464) (lf 5534689831825006821388) (lf 972888033719779464) (lf 972888033719779464)) (lf 2007251) (lf 136352327729216))) (node (node (node (lf 1188989884648439812) (lf 954857684640120876) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 62126769446957) (lf 9150593986731289870426) (lf 62126769446957) (lf 62126769446957)) (node (lf 6376071191) (lf 7305649331493499338784) (lf 6376071191) (lf 6376071191)) (lf 3211553)) (node (node (lf 14161191059) (lf 8412697181293080428596) (lf 14161191059) (lf 14161191059)) (node (lf 35738356244527) (lf 1130512368188047382) (lf 35738356244527) (lf 35738356244527)) (node (lf 123709958062240) (lf 972888582535184458) (lf 123709958062240) (lf 123709958062240)) (lf 15435874315)) (node (node (lf 12819095703) (lf 126450951569462) (lf 12819095703) (lf 12819095703)) (node (lf 112713432342661) (lf 1130534361642156102) (lf 112713432342661) (lf 112713432342661)) (lf 7382851682) (lf 11543593004)) (node (node (lf 15503515811) (lf 8486457146985404858440) (lf 15503515811) (lf 15503515811)) (node (lf 5167996941) (lf 855760899175301132) (lf 5167996941) (lf 5167996941)) (lf 2007221) (lf 136353133035596)))) (node (node (node (node (lf 1204357) (lf 15301689444) (lf 1204357) (lf 1204357)) (node (lf 12550774947) (lf 8265096220299510841420) (lf 12550774947) (lf 12550774947)) (node (lf 6375989319) (lf 8781541968785162420236) (lf 6375989319) (lf 6375989319)) (lf 901182)) (node (node (lf 112711552966797) (lf 9150566939844758159404) (lf 112711552966797) (lf 112711552966797)) (node (lf 3691421747) (lf 1035953265735155812) (lf 3691421747) (lf 3691421747)) (node (lf 136903762026697) (lf 8191147092427720228900) (lf 136903762026697) (lf 136903762026697)) (lf 3178821)) (node (node (lf 954862087049461892) (lf 102261695397942) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362584112) (lf 1130507970812559392) (lf 4362584112) (lf 4362584112)) (node (lf 57181383442468) (lf 7969885260326791331908) (lf 57181383442468) (lf 57181383442468)) (lf 1117002667811340360)) (node (node (lf 1008911880453079196) (lf 8855392020763685584954) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1035937878814244998) (lf 7231862342004387381256) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 7449960495) (lf 14227767350))) (node (node (node (lf 2483134469) (lf 8412526031313100505116) (lf 2483134469) (lf 2483134469)) (node (lf 11611185293) (lf 8855473095452583051340) (lf 11611185293) (lf 11611185293)) (node (lf 696403) (lf 882786897804951572) (lf 696403) (lf 696403)) (lf 3326217)) (node (node (lf 1302663) (lf 7379562419573154644020) (lf 1302663) (lf 1302663)) (node (lf 101716973740197) (lf 1130507969201946632) (lf 101716973740197) (lf 101716973740197)) (node (lf 137453853434058) (lf 999900283486847014) (lf 137453853434058) (lf 137453853434058)) (lf 3293521)) (node (node (lf 1286173) (lf 954875276826345526) (lf 1286173) (lf 1286173)) (node (lf 13356277955) (lf 1130507971215212582) (lf 13356277955) (lf 13356277955)) (node (lf 495453140528414790) (lf 1071978764487688286) (lf 495453140528414790) (lf 495453140528414790)) (lf 125351439925259)) (node (node (lf 29140078338083) (lf 918839884214009920) (lf 29140078338083) (lf 29140078338083)) (node (lf 48933166948361) (lf 7453367386077380771848) (lf 48933166948361) (lf 48933166948361)) (lf 16175186156) (lf 12483117114))) (node (node (node (lf 73735) (lf 8412724189696705167388) (lf 73735) (lf 73735)) (node (lf 12819243183) (lf 8855464092651374805076) (lf 12819243183) (lf 12819243183)) (node (lf 396363501956268052) (lf 891795196571336726) (lf 396363501956268052) (lf 396363501956268052)) (lf 3162391)) (node (node (lf 10805715085) (lf 8265060178308352278580) (lf 10805715085) (lf 10805715085)) (node (lf 16711688377) (lf 1130507969470382092) (lf 16711688377) (lf 16711688377)) (node (lf 15034212510) (lf 891817192172601406) (lf 15034212510) (lf 15034212510)) (lf 12080021515)) (node (node (lf 2214846487) (lf 1035947767908483126) (lf 2214846487) (lf 2214846487)) (node (lf 97926090784102505085681668) (lf 138004682702958) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 57731273498697) (lf 136349911810076)) (node (node (lf 15369412773) (lf 1026926275271098432) (lf 15369412773) (lf 15369412773)) (node (lf 50032947060803) (lf 6124985642184786214924) (lf 50032947060803) (lf 50032947060803)) (lf 2023635) (lf 123158724870216))) (node (node (node (lf 13490069641) (lf 1116987273641377836) (lf 13490069641) (lf 13490069641)) (node (lf 91882494649641645491191824) (lf 9150612001129799385178) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 51682952757318) (lf 747685506053357600) (lf 51682952757318) (lf 51682952757318)) (lf 3178789)) (node (node (lf 1220629) (lf 9150566944242804670516) (lf 1220629) (lf 1220629)) (node (lf 4362592311) (lf 1130534358420930582) (lf 4362592311) (lf 4362592311)) (node (lf 7181475939) (lf 122058139566174) (lf 7181475939) (lf 7181475939)) (lf 16643981323)) (node (node (lf 1318945) (lf 136347495776310) (lf 1318945) (lf 1318945)) (node (lf 125908377247941) (lf 1130534363252768862) (lf 125908377247941) (lf 125908377247941)) (lf 16175177933) (lf 102266661453876)) (node (node (lf 12416508069) (lf 8855419050058031251528) (lf 12416508069) (lf 12416508069)) (node (lf 130305886871749) (lf 76972793479180) (lf 130305886871749) (lf 130305886871749)) (lf 8121024600) (lf 126458065109076))))) (node (node (node (node (node (lf 155653) (lf 125358956118106) (lf 155653) (lf 155653)) (node (lf 12416589989) (lf 8486529204579442917448) (lf 12416589989) (lf 12416589989)) (node (lf 112713499443340) (lf 720652913172807692) (lf 112713499443340) (lf 112713499443340)) (lf 136905708437688)) (node (node (lf 1155085) (lf 864785693569187884) (lf 1155085) (lf 1155085)) (node (lf 132504104607919) (lf 1117012562409242714) (lf 132504104607919) (lf 132504104607919)) (node (lf 8120901717) (lf 101165808025632) (lf 8120901717) (lf 8120901717)) (lf 3260711)) (node (node (lf 10182981046450943836164) (lf 1026919678201331764) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 96111964126363120197550110) (lf 16845832218) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504023779) (lf 882809987549134910) (lf 15504023779) (lf 15504023779)) (lf 1080962875676033076)) (node (node (lf 87046201075363972919820304) (lf 8265006138411358617658) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 7822338331541218279556) (lf 7305577260705321746440) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1080994217999302828) (lf 119858847760436))) (node (node (node (lf 1597575) (lf 136354877866086) (lf 1597575) (lf 1597575)) (node (lf 12483657890) (lf 981896876067078220) (lf 12483657890) (lf 12483657890)) (node (lf 7584096335) (lf 81370839990292) (lf 7584096335) (lf 7584096335)) (lf 3227907)) (node (node (lf 918828892453707908) (lf 954862082686631988) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12550840499) (lf 9150666049822886068324) (lf 12550840499) (lf 12550840499)) (node (lf 136354006204616) (lf 8191246171619522560036) (lf 136354006204616) (lf 136354006204616)) (lf 3162439)) (node (node (lf 10256632915856606773254) (lf 954868679756480566) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115691389089) (lf 1130534359092019232) (lf 106115691389089) (lf 106115691389089)) (node (lf 1099008066820260036) (lf 999906876395864132) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 1008922871206674439)) (node (node (lf 3422871587) (lf 9150611983537613340730) (lf 3422871587) (lf 3422871587)) (node (lf 48933166964805) (lf 792708308187611144) (lf 48933166964805) (lf 48933166964805)) (lf 131957436235950) (lf 868406))) (node (node (node (lf 10000343173) (lf 1008892084880850972) (lf 10000343173) (lf 10000343173)) (node (lf 130303739076749) (lf 8265123246295321624660) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916739) (lf 828753600967917590) (lf 14295916739) (lf 14295916739)) (lf 3326221)) (node (node (lf 1140957193) (lf 864790091615698996) (lf 1140957193) (lf 1140957193)) (node (lf 1098977826827436180) (lf 1130522262853320712) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510338139) (lf 8191327237512327004198) (lf 6510338139) (lf 6510338139)) (lf 3309929)) (node (node (lf 17594132414484) (lf 112157300195382) (lf 17594132414484) (lf 17594132414484)) (node (lf 14161600707) (lf 137999850209318) (lf 14161600707) (lf 14161600707)) (lf 135805726941351) (lf 98966515908636)) (node (node (lf 10773132750418740527108) (lf 954868681233039424) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57730333745161) (lf 7969885227341442498568) (lf 57730333745161) (lf 57730333745161)) (lf 811091) (lf 116561118134336))) (node (node (node (lf 1237127) (lf 1035913683316555804) (lf 1237127) (lf 1237127)) (node (lf 12819226791) (lf 1080980466318524500) (lf 12819226791) (lf 12819226791)) (node (lf 117112149942421) (lf 891800691847462938) (lf 117112149942421) (lf 117112149942421)) (lf 3162395)) (node (node (lf 792721505079361672) (lf 8265096207105371308084) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 34088820293658) (lf 1130494775867523092) (lf 34088820293658) (lf 34088820293658)) (node (lf 6510338081) (lf 891820490707484740) (lf 6510338081) (lf 6510338081)) (lf 13690830855)) (node (node (lf 6375596059) (lf 123152416636982) (lf 6375596059) (lf 6375596059)) (node (lf 117111478853827) (lf 138001460822078) (lf 117111478853827) (lf 117111478853827)) (lf 62129454227529) (lf 109962706092076)) (node (node (lf 125906229436549) (lf 1080969471202246720) (lf 125906229436549) (lf 125906229436549)) (node (lf 120410282221763) (lf 7305577262904345001996) (lf 120410282221763) (lf 120410282221763)) (lf 1859795) (lf 136352864600136)))) (node (node (node (node (lf 286731) (lf 136354072559706) (lf 286731) (lf 286731)) (node (lf 828759099600830600) (lf 1035937872572366920) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 647243) (lf 972878683977744396) (lf 647243) (lf 647243)) (lf 2056411)) (node (node (lf 81000834017446539126980612) (lf 9150503889449974857772) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 132503030833297) (lf 9150612004428334268512) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332287332425) (lf 7453376406470775062560) (lf 53332287332425) (lf 53332287332425)) (lf 3211569)) (node (node (lf 99516339626117) (lf 864793387331960886) (lf 99516339626117) (lf 99516339626117)) (node (lf 105565935583406) (lf 138002265882650) (lf 105565935583406) (lf 105565935583406)) (node (lf 15504007331) (lf 891817186803892286) (lf 15504007331) (lf 15504007331)) (lf 125351036895243)) (node (node (lf 123708011454623) (lf 9150449853951027707962) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412670172896167501956) (lf 675614717875765256) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 62129856929871) (lf 12080463924))) (node (node (node (lf 873787397950718084) (lf 774704901438930972) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3221594148) (lf 1008918473831350348) (lf 3221594148) (lf 3221594148)) (node (lf 7584096329) (lf 720657311219318804) (lf 7584096329) (lf 7584096329)) (lf 3293443)) (node (node (lf 385055) (lf 1080962874132054068) (lf 385055) (lf 385055)) (node (lf 12550824083) (lf 1117024657037197418) (lf 12550824083) (lf 12550824083)) (node (lf 52232909840411) (lf 999889284209819684) (lf 52232909840411) (lf 52232909840411)) (lf 3162443)) (node (node (lf 10604437638) (lf 1035933474257109046) (lf 10604437638) (lf 10604437638)) (node (lf 106115624272032) (lf 1130507971080994852) (lf 106115624272032) (lf 106115624272032)) (node (lf 1099008066820014244) (lf 999907975907491910) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 1080983764853276683)) (node (node (lf 15235063971) (lf 7822320312737077985344) (lf 15235063971) (lf 15235063971)) (node (lf 7047028807) (lf 909828288926007304) (lf 7047028807) (lf 7047028807)) (lf 1974385) (lf 109963645616186))) (node (node (node (lf 11074117765) (lf 1080949679992520732) (lf 11074117765) (lf 11074117765)) (node (lf 4228259887) (lf 9150566961834990714964) (lf 4228259887) (lf 4228259887)) (node (lf 981901281160872082) (lf 101165136936982) (lf 981901281160872082) (lf 981901281160872082)) (lf 3260687)) (node (node (lf 2214731785) (lf 8043681235024925491252) (lf 2214731785) (lf 2214731785)) (node (lf 34638307581975) (lf 1130534357481406472) (lf 34638307581975) (lf 34638307581975)) (node (lf 778331) (lf 1071957878195994672) (lf 778331) (lf 778331)) (lf 3252619)) (node (node (lf 87971467526284) (lf 1026937269984591926) (lf 87971467526284) (lf 87971467526284)) (node (lf 8338874188302428700867) (lf 1130514568956166192) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1108016365720846502) (lf 116558702215196)) (node (node (lf 99517413499043) (lf 981890278997311552) (lf 99517413499043) (lf 99517413499043)) (node (lf 119310502109321) (lf 8191327221019652587528) (lf 119310502109321) (lf 119310502109321)) (lf 2023669) (lf 126456722931776))) (node (node (node (lf 1188959098322862084) (lf 7084360466799689891884) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 35737416622125) (lf 8486511200076538052698) (lf 35737416622125) (lf 35737416622125)) (node (lf 1098995421161226388) (lf 118759604551706) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3293467)) (node (node (lf 1812127763) (lf 8855392017465150701620) (lf 1812127763) (lf 1812127763)) (node (lf 137451705688242) (lf 1130494776001740822) (lf 137451705688242) (lf 137451705688242)) (node (lf 15101313240) (lf 999907981276201030) (lf 15101313240) (lf 15101313240)) (lf 15301927012)) (node (node (lf 10805829783) (lf 125351439925302) (lf 10805829783) (lf 10805829783)) (node (lf 125908377182403) (lf 1130514570432561222) (lf 125908377182403) (lf 125908377182403)) (lf 13282196226605860044872) (lf 123156845821996)) (node (node (lf 10847144907794593103878) (lf 918844282260521032) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14631395522) (lf 666609717644263436) (lf 14631395522) (lf 14631395522)) (lf 2040053) (lf 125358016593996)))) (node (node (node (node (lf 548899) (lf 131956428636256) (lf 548899) (lf 548899)) (node (lf 101166882275464) (lf 1117002666804592712) (lf 101166882275464) (lf 101166882275464)) (node (lf 5302214727) (lf 855760901994168332) (lf 5302214727) (lf 5302214727)) (lf 16779215084)) (node (node (lf 95118293049477) (lf 8265123224305089069100) (lf 95118293049477) (lf 95118293049477)) (node (lf 132504104607889) (lf 1080987063388291168) (lf 132504104607889) (lf 132504104607889)) (node (lf 12691900407449987481672) (lf 8191327234213792120864) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3326257)) (node (node (lf 810733704834072708) (lf 1008908577555300406) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015844126878) (lf 1130494776672829472) (lf 105015844126878) (lf 105015844126878)) (node (lf 55531981545509) (lf 999903577860980798) (lf 55531981545509) (lf 55531981545509)) (lf 1008916276754251848)) (node (node (lf 123708011454609) (lf 918836585679126586) (lf 123708011454609) (lf 123708011454609)) (node (lf 127007083520195) (lf 74773770223624) (lf 127007083520195) (lf 127007083520195)) (lf 62129856897071) (lf 12885426230))) (node (node (node (lf 2483101701) (lf 810733698457960476) (lf 2483101701) (lf 2483101701)) (node (lf 11879686309) (lf 8855464088253328293964) (lf 11879686309) (lf 11879686309)) (node (lf 12396716473472877395984) (lf 891813891221798932) (lf 12396716473472877395984) (lf 12396716473472877395984)) (lf 3227913)) (node (node (lf 1187975) (lf 8264979113515059462196) (lf 1187975) (lf 1187975)) (node (lf 3557179412) (lf 1130494775062216712) (lf 3557179412) (lf 3557179412)) (node (lf 50033282596890) (lf 891813892429758502) (lf 50033282596890) (lf 50033282596890)) (lf 3211601)) (node (node (lf 85232590831888008332066826) (lf 1008916274136809526) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4765294659) (lf 1130500274633703462) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 999917871512141912) (lf 57731273252903) (lf 57731273252903)) (lf 1117015860944044039)) (node (node (lf 1466531) (lf 8265060184905422045248) (lf 1466531) (lf 1466531)) (node (lf 7047028805) (lf 8191210127429340741640) (lf 7047028805) (lf 7047028805)) (lf 7584161841) (lf 123157785346106))) (node (node (node (lf 13221798021) (lf 954848890023739420) (lf 13221798021) (lf 13221798021)) (node (lf 7449600047) (lf 8855446078252865290324) (lf 7449600047) (lf 7449600047)) (node (lf 48933972254741) (lf 855766399552307222) (lf 48933972254741) (lf 48933972254741)) (lf 3195157)) (node (node (lf 270353) (lf 8855337974269622157364) (lf 270353) (lf 270353)) (node (lf 12953526453) (lf 137998104739852) (lf 12953526453) (lf 12953526453)) (node (lf 15034212570) (lf 999895881279586352) (lf 15034212570) (lf 15034212570)) (lf 10470088732)) (node (node (lf 87971467526284) (lf 1117009263874179126) (lf 87971467526284) (lf 87971467526284)) (node (lf 55530505183301) (lf 138001461477438) (lf 55530505183301) (lf 55530505183301)) (lf 9076870067985174806694) (lf 126454307012636)) (node (node (lf 11611185285) (lf 8486511185782886891584) (lf 11611185285) (lf 11611185285)) (node (lf 118760746303624) (lf 666609712409772044) (lf 118760746303624) (lf 118760746303624)) (lf 2007219) (lf 112163608428616))) (node (node (node (lf 1188989885118226438) (lf 981879282806997036) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 62126769446929) (lf 8486529214475047567450) (lf 62126769446929) (lf 62126769446929)) (node (lf 5973270551) (lf 738678306798600224) (lf 5973270551) (lf 5973270551)) (lf 3244321)) (node (node (lf 12013723795) (lf 8486484157588052852788) (lf 12013723795) (lf 12013723795)) (node (lf 4362592315) (lf 1130514567211335702) (lf 4362592315) (lf 4362592315)) (node (lf 15101264032) (lf 999917876880851032) (lf 15101264032) (lf 15101264032)) (lf 868363)) (node (node (lf 14966579351) (lf 1080990361923141686) (lf 14966579351) (lf 14966579351)) (node (lf 125908377215173) (lf 1130525565817438282) (lf 125908377215173) (lf 125908377215173)) (lf 7382851658) (lf 131952938975276)) (node (node (lf 15503581351) (lf 954873079279550536) (lf 15503581351) (lf 15503581351)) (node (lf 42336231399437) (lf 882782497342177292) (lf 42336231399437) (lf 42336231399437)) (lf 16712130791) (lf 119860995244116)))) (node (node (node (node (lf 1335429) (lf 131956697071716) (lf 1335429) (lf 1335429)) (node (lf 12550791331) (lf 954875278302806092) (lf 12550791331) (lf 12550791331)) (node (lf 7449731143) (lf 675621314945531924) (lf 7449731143) (lf 7449731143)) (lf 770110)) (node (node (lf 774704907479523460) (lf 1008900881645305900) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3959857203) (lf 8855473108646722584676) (lf 3959857203) (lf 3959857203)) (node (lf 136904298930377) (lf 792723701350400036) (lf 136904298930377) (lf 136904298930377)) (lf 3195205)) (node (node (lf 7822230220957683957892) (lf 1080966172666970166) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362584096) (lf 1130512368859136032) (lf 4362584096) (lf 4362584096)) (node (lf 55531914428452) (lf 8191246189211708604484) (lf 55531914428452) (lf 55531914428452)) (lf 1026932871938015243)) (node (node (lf 1008911880453079184) (lf 8486484160886587736122) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 126457260597382) (lf 7305649318299359805448) (lf 126457260597382) (lf 126457260597382)) (lf 110620845065368920025317422) (lf 14630469686))) (node (node (node (lf 4630618117) (lf 810733701947621404) (lf 4630618117) (lf 4630618117)) (node (lf 15906218149) (lf 9150621000632472748108) (lf 15906218149) (lf 15906218149)) (node (lf 6107603027) (lf 891794097059708948) (lf 6107603027) (lf 6107603027)) (lf 3178765)) (node (node (lf 1433735) (lf 7527136372163099492404) (lf 1433735) (lf 1433735)) (node (lf 99517816152213) (lf 1130511267736879112) (lf 99517816152213) (lf 99517816152213)) (node (lf 137453652033738) (lf 101166210678822) (lf 137453652033738) (lf 137453652033738)) (lf 3342673)) (node (node (lf 18143888236565) (lf 981896874993221686) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624713411) (lf 1130511269750145062) (lf 13624713411) (lf 13624713411)) (lf 131407143526599) (lf 1080989262411497483)) (node (node (lf 55528894275619) (lf 9150503900445091135552) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729259970569) (lf 7969876220142187741192) (lf 57729259970569) (lf 57729259970569)) (lf 132507124990128) (lf 131953878499386))) (node (node (node (lf 188423) (lf 1008892085552283676) (lf 188423) (lf 188423)) (node (lf 16040468655) (lf 9150611997831264501844) (lf 16040468655) (lf 16040468655)) (node (lf 46734747664404) (lf 8191327228716233981974) (lf 46734747664404) (lf 46734747664404)) (lf 3227927)) (node (node (lf 11879456909) (lf 918833287144243252) (lf 11879456909) (lf 11879456909)) (node (lf 136352328261812) (lf 1130512367516958732) (lf 136352328261812) (lf 136352328261812)) (node (lf 14967062686) (lf 972881985465417790) (lf 14967062686) (lf 14967062686)) (lf 1105974)) (node (node (lf 4228128799) (lf 119853881704502) (lf 4228128799) (lf 4228128799)) (node (lf 97926681079912863791333380) (lf 1130511271360757822) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 66528037642343) (lf 98967589650476)) (node (node (lf 15369281669) (lf 9150611986836148224064) (lf 15369281669) (lf 15369281669)) (node (lf 58829979623499) (lf 6493920523659648335884) (lf 58829979623499) (lf 58829979623499)) (lf 2023603) (lf 125357748158536))) (node (node (node (lf 900799099506311300) (lf 9150422824656682041388) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11216124835161333678096) (lf 1035947768177016922) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 51682952757270) (lf 7305703374689027883040) (lf 51682952757270) (lf 51682952757270)) (lf 3195173)) (node (node (lf 29139004465171) (lf 8486511179185817124916) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362592287) (lf 137999446966298) (lf 4362592287) (lf 4362592287)) (node (lf 6778806339) (lf 130854232637544) (lf 6778806339) (lf 6778806339)) (lf 94565113888779)) (node (node (lf 53330676293661) (lf 1117024657037197366) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111747289221) (lf 138004682096744) (lf 117111747289221) (lf 117111747289221)) (lf 16175177901) (lf 105565196386356)) (node (node (lf 11208532105) (lf 8486511190180933402696) (lf 11208532105) (lf 11208532105)) (node (lf 112713566560397) (lf 1071933684510310412) (lf 112713566560397) (lf 112713566560397)) (lf 991336) (lf 14227947604))))) (node (node (node (node (node (lf 286725) (lf 126458467762266) (lf 286725) (lf 286725)) (node (lf 11879620745) (lf 1026930673317609544) (lf 11879620745) (lf 11879620745)) (node (lf 129756131049612) (lf 828753600296828940) (lf 129756131049612) (lf 129756131049612)) (lf 1121531563521802424)) (node (node (lf 42334217805837) (lf 7527172396562072010796) (lf 42334217805837) (lf 42334217805837)) (node (lf 12953460909) (lf 9150666044325327929434) (lf 12953460909) (lf 12953460909)) (node (lf 6510288969) (lf 7969849211738563002400) (lf 6510288969) (lf 6510288969)) (lf 3309863)) (node (node (lf 99516339626131) (lf 1080962874132480052) (lf 99516339626131) (lf 99516339626131)) (node (lf 106115691405487) (lf 138001460477978) (lf 106115691405487) (lf 106115691405487)) (node (lf 15369789635) (lf 8781532989073698357310) (lf 15369789635) (lf 15369789635)) (lf 1116991672695062580)) (node (node (lf 10625756967207516225552) (lf 8412580091001303466042) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8412634141899923931268) (lf 666607518621007880) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1957999) (lf 123157382692916))) (node (node (node (lf 1335443) (lf 16107044970) (lf 1335443) (lf 1335443)) (node (lf 12483674274) (lf 8855419052257054507084) (lf 12483674274) (lf 12483674274)) (node (lf 6510190665) (lf 7010483405318030360596) (lf 6510190665) (lf 6510190665)) (lf 3252619)) (node (node (lf 385041) (lf 981883680853508148) (lf 385041) (lf 385041)) (node (lf 12148170915) (lf 1080990361923174502) (lf 12148170915) (lf 12148170915)) (node (lf 136354476007624) (lf 891802893152731172) (lf 136354476007624) (lf 136354476007624)) (lf 3211591)) (node (node (lf 86871553228934) (lf 981890277923356726) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115691323553) (lf 1130494776941264932) (lf 106115691323553) (lf 106115691323553)) (node (lf 1099008066820260004) (lf 909835983359918150) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 1008922873824018516)) (node (node (lf 11208532131) (lf 1035930175990972474) (lf 11208532131) (lf 11208532131)) (node (lf 57729259987013) (lf 855785093397463048) (lf 57729259987013) (lf 57729259987013)) (lf 16108085422) (lf 16107044918))) (node (node (node (lf 11074084997) (lf 1026906483658768412) (lf 11074084997) (lf 11074084997)) (node (lf 1062946280693858444) (lf 8486484175180238897236) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14295916691) (lf 855785094336987158) (lf 14295916691) (lf 14295916691)) (lf 3162383)) (node (node (lf 2214731789) (lf 8855301945472603127860) (lf 2214731789) (lf 2214731789)) (node (lf 1098979476296204436) (lf 1130525561388253192) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 794719) (lf 999890383721447462) (lf 794719) (lf 794719)) (lf 3342697)) (node (node (lf 17594132414476) (lf 1117004865827602486) (lf 17594132414476) (lf 17594132414476)) (node (lf 15235342531) (lf 1130534359494672422) (lf 15235342531) (lf 15235342531)) (lf 131407143297191) (lf 10469425180)) (node (node (lf 10773348923200854310916) (lf 8265123235300205346880) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 119310502125765) (lf 8191246156226359771144) (lf 119310502125765) (lf 119310502125765)) (lf 811059) (lf 119859653066816))) (node (node (node (lf 1368199) (lf 8855473069064303984668) (lf 1368199) (lf 1368199)) (node (lf 16040452263) (lf 1117009263874359380) (lf 16040452263) (lf 16040452263)) (node (lf 119311307415701) (lf 87967909806106) (lf 119311307415701) (lf 119311307415701)) (lf 3195163)) (node (node (lf 1204243) (lf 8412670159695316156468) (lf 1204243) (lf 1204243)) (node (lf 4161232922) (lf 1130525562193559572) (lf 4161232922) (lf 4161232922)) (node (lf 6510288929) (lf 972885284000301124) (lf 6510288929) (lf 6510288929)) (lf 13691314252)) (node (node (lf 4228112407) (lf 1080987063388209206) (lf 4228112407) (lf 4228112407)) (node (lf 125907571876035) (lf 1130534361105285182) (lf 125907571876035) (lf 125907571876035)) (lf 66527500738633) (lf 112161729380396)) (node (node (lf 8412526040113556504708) (lf 1116998268758081600) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119860459299010) (lf 7453151215494289850380) (lf 119860459299010) (lf 119860459299010)) (lf 1859763) (lf 116561923440716)))) (node (node (node (node (lf 548875) (lf 125359358771296) (lf 548875) (lf 548875)) (node (lf 101166882275492) (lf 8855473093253559795784) (lf 101166882275492) (lf 101166882275492)) (node (lf 647239) (lf 101164465848332) (lf 647239) (lf 647239)) (lf 2056379)) (node (node (lf 81000834017453136398098442) (lf 8265096202707324796972) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12953460881) (lf 1035951066711900256) (lf 12953460881) (lf 12953460881)) (node (lf 66526963769429) (lf 7969885240535582031904) (lf 66526963769429) (lf 66526963769429)) (lf 3244337)) (node (node (lf 117108525670533) (lf 900822184887795766) (lf 117108525670533) (lf 117108525670533)) (node (lf 105565935583390) (lf 138003608223770) (lf 105565935583390) (lf 105565935583390)) (node (lf 1876069) (lf 8191327250706466537534) (lf 1876069) (lf 1876069)) (lf 126452897726518)) (node (node (lf 106113677893777) (lf 7822320309438543102010) (lf 106113677893777) (lf 106113677893777)) (node (lf 1630279) (lf 101164196773896) (lf 1630279) (lf 1630279)) (lf 62129856929839) (lf 131953475846196))) (node (node (node (lf 1089541) (lf 7084324429206577840156) (lf 1089541) (lf 1089541)) (node (lf 3221594124) (lf 8855446073854818779212) (lf 3221594124) (lf 3221594124)) (node (lf 12396644405983100600336) (lf 828753600833699860) (lf 12396644405983100600336) (lf 12396644405983100600336)) (lf 3318163)) (node (node (lf 647199) (lf 1116991671687888948) (lf 647199) (lf 647199)) (node (lf 837768498751226002) (lf 1130480481410842632) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 50033349713947) (lf 828759099599880230) (lf 50033349713947) (lf 50033349713947)) (lf 3195211)) (node (node (lf 50029725442067) (lf 105560230330422) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115624206496) (lf 1130514568150859812) (lf 106115624206496) (lf 106115624206496)) (node (lf 1892455) (lf 8781650087062056714310) (lf 1892455) (lf 1892455)) (lf 1117012563415990362)) (node (node (lf 1368227) (lf 8043681241621995257920) (lf 1368227) (lf 1368227)) (node (lf 4899528713) (lf 999900281473581064) (lf 4899528713) (lf 4899528713)) (lf 7584211049) (lf 112162668904506))) (node (node (node (lf 13221601413) (lf 7527109337371195686940) (lf 13221601413) (lf 13221601413)) (node (lf 7449485359) (lf 8412724220483030745172) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 7305766419586253045782) (lf 1744981) (lf 1744981)) (lf 3293455)) (node (node (lf 3288473609) (lf 8265042163909842763828) (lf 3288473609) (lf 3288473609)) (node (lf 34088551858214) (lf 1103463281961631756) (lf 34088551858214) (lf 34088551858214)) (node (lf 6376087631) (lf 7969849220534656024624) (lf 6376087631) (lf 6376087631)) (lf 3187075)) (node (node (lf 10738704532) (lf 1035944469373550646) (lf 10738704532) (lf 10738704532)) (node (lf 1613893) (lf 1130525564072607792) (lf 1613893) (lf 1613893)) (lf 1071983720075411622) (lf 119857237147676)) (node (node (lf 125905692565667) (lf 8855419045659984740416) (lf 125905692565667) (lf 125905692565667)) (node (lf 118760746303684) (lf 972852293282758664) (lf 118760746303684) (lf 118760746303684)) (lf 2056437) (lf 12885770304))) (node (node (node (lf 9740205138888510980100) (lf 7379508371979579588652) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 62126769446959) (lf 1008926170412744794) (lf 62126769446959) (lf 62126769446959)) (node (lf 1098997070629994644) (lf 107759119400986) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3326235)) (node (node (lf 10134659219) (lf 9150539922645040398388) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 1130500273559961622) (lf 1564735) (lf 1564735)) (node (lf 123709958062240) (lf 108864000032838) (lf 123709958062240) (lf 123709958062240)) (lf 15301640203)) (node (node (lf 12819112095) (lf 1080989262411497526) (lf 12819112095) (lf 12819112095)) (node (lf 117111747322053) (lf 1130525565549002822) (lf 117111747322053) (lf 117111747322053)) (lf 61030076801099) (lf 125355869110316)) (node (node (lf 10847144912192639614982) (lf 8855355999663247949896) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1679437) (lf 8781316788803793485836) (lf 1679437) (lf 1679437)) (lf 2007269) (lf 126457528238156)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136354475212896) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101166882259080) (lf 9150666034429723279432) (lf 101166882259080) (lf 101166882259080)) (node (lf 6375989323) (lf 8191246158425383026700) (lf 6375989323) (lf 6375989323)) (lf 7449862207)) (node (node (lf 112710479093893) (lf 981879283881033772) (lf 112710479093893) (lf 112710479093893)) (node (lf 8855301943827497320592) (lf 1117015860944126048) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 123709622493385) (lf 972865487422292000) (lf 123709622493385) (lf 123709622493385)) (lf 3309887)) (node (node (lf 954848892909928580) (lf 1026922976333217846) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1581121) (lf 1130500274231050272) (lf 1581121) (lf 1581121)) (node (lf 57731139018789) (lf 8781650082664010203198) (lf 57731139018789) (lf 57731139018789)) (lf 1035937874518523976)) (node (node (lf 864779649745649808) (lf 8412670162993851039802) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 109964519030918) (lf 7305631303900850290696) (lf 109964519030918) (lf 109964519030918)) (lf 7449960551) (lf 13422362678))) (node (node (node (lf 4630585349) (lf 7084360458003596869660) (lf 4630585349) (lf 4630585349)) (node (lf 11879686285) (lf 9150611993433217990732) (lf 11879686285) (lf 11879686285)) (node (lf 12396716473472743178256) (lf 999900282278887444) (lf 12396716473472743178256) (lf 12396716473472743178256)) (lf 3260681)) (node (node (lf 1302673) (lf 8412553066105004310580) (lf 1302673) (lf 1302673)) (node (lf 29140413874196) (lf 1130500272620437512) (lf 29140413874196) (lf 29140413874196)) (node (lf 122610245066955) (lf 909828290939273254) (lf 122610245066955) (lf 122610245066955)) (lf 3244369)) (node (node (lf 85232590957989897477251082) (lf 1026930672914726966) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5033730115) (lf 134702523793446) (lf 5033730115) (lf 5033730115)) (node (lf 61029808365607) (lf 8781650096957661364312) (lf 61029808365607) (lf 61029808365607)) (lf 1117015861950873696)) (node (node (lf 1859747) (lf 8412634137495366893632) (lf 1859747) (lf 1859747)) (node (lf 4899512329) (lf 855758702970912776) (lf 4899512329) (lf 4899512329)) (lf 62129789796400) (lf 125356808634426))) (node (node (node (lf 7231862348606289805445) (lf 8855392004271011168284) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1450159) (lf 9150593983432754987092) (lf 1450159) (lf 1450159)) (node (lf 48384216547396) (lf 7305793441184017317910) (lf 48384216547396) (lf 48384216547396)) (lf 3227925)) (node (node (lf 401425) (lf 7822338320538517733428) (lf 401425) (lf 401425)) (node (lf 136902151184565) (lf 1130494775330652172) (lf 136902151184565) (lf 136902151184565)) (node (lf 123160269373598) (lf 8781650074967428808752) (lf 123160269373598) (lf 123160269373598)) (lf 11543830572)) (node (node (lf 1302559) (lf 1008926169741606966) (lf 1302559) (lf 1302559)) (node (lf 55531042054213) (lf 138002266783818) (lf 55531042054213) (lf 55531042054213)) (lf 62129454243941) (lf 10469851164)) (node (node (lf 15369347237) (lf 1008911876761583680) (lf 15369347237) (lf 15369347237)) (node (lf 118760746287240) (lf 5903624713299868942348) (lf 118760746287240) (lf 118760746287240)) (lf 2056439) (lf 116561655005256))) (node (node (node (lf 9731907717) (lf 1008900880973873196) (lf 9731907717) (lf 9731907717)) (node (lf 11215908654132681342992) (lf 1026940568922259546) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6376022039) (lf 828753601639006240) (lf 6376022039) (lf 6376022039)) (lf 3277089)) (node (node (lf 14161207443) (lf 981883681927544884) (lf 14161207443) (lf 14161207443)) (node (lf 35738356211759) (lf 1130525562327777302) (lf 35738356211759) (lf 35738356211759)) (node (lf 1859683) (lf 118759604682840) (lf 1859683) (lf 1859683)) (lf 16107233392)) (node (node (lf 14966841503) (lf 1117019159478976566) (lf 14966841503) (lf 14966841503)) (node (lf 117111478853765) (lf 1130534361910591562) (lf 117111478853765) (lf 117111478853765)) (lf 7181451338) (lf 136350985551916)) (node (node (lf 1035923583015338118) (lf 8855392028460266979400) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5167947789) (lf 891789696731136012) (lf 5167947789) (lf 5167947789)) (lf 16645021926) (lf 123159530176596)))) (node (node (node (node (lf 1597573) (lf 136354743648356) (lf 1597573) (lf 1597573)) (node (lf 102266259734690) (lf 8855392030659290234956) (lf 102266259734690) (lf 102266259734690)) (node (lf 7449862223) (lf 855765297221812244) (lf 7449862223) (lf 7449862223)) (lf 3162371)) (node (node (lf 918820095555379332) (lf 9150593961442522431532) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3557187619) (lf 9150621013826612281444) (lf 3557187619) (lf 3557187619)) (node (lf 1117015867454554312) (lf 972878685588357156) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3227973)) (node (node (lf 954862087519248516) (lf 1116994970222805046) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 35738289045536) (lf 1130514567882424352) (lf 35738289045536) (lf 35738289045536)) (node (lf 57181383196708) (lf 891820485338775620) (lf 57181383196708) (lf 57181383196708)) (lf 112157300195339)) (node (node (lf 1008911880453062800) (lf 981886980462428218) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 126457193447558) (lf 8191093033839028895752) (lf 126457193447558) (lf 126457193447558)) (lf 132507192058031) (lf 15033172022))) (node (node (node (lf 4630683653) (lf 918820090991263772) (lf 4630683653) (lf 4630683653)) (node (lf 15906218125) (lf 1080976068272013388) (lf 15906218125) (lf 15906218125)) (node (lf 745555) (lf 747680004065935382) (lf 745555) (lf 745555)) (lf 3195149)) (node (node (lf 1433759) (lf 7822284277342989189172) (lf 1433759) (lf 1433759)) (node (lf 101716973625493) (lf 1103490769484300296) (lf 101716973625493) (lf 101716973625493)) (node (lf 1126021967331868874) (lf 1071957877524906022) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3277145)) (node (node (lf 18143888236557) (lf 1008918473160097846) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161584323) (lf 1130512369261789222) (lf 14161584323) (lf 14161584323)) (lf 131407143526567) (lf 1117018060974129252)) (node (node (lf 29140078338053) (lf 8043735284817523802176) (lf 29140078338053) (lf 29140078338053)) (node (lf 7047159881) (lf 8191237149027105013768) (lf 7047159881) (lf 7047159881)) (lf 132507124990128) (lf 136351925076026))) (node (node (node (lf 319495) (lf 8486529180390187106332) (lf 319495) (lf 319495)) (node (lf 1433767) (lf 1035944469642133588) (lf 1433767) (lf 1433767)) (node (lf 48384216432660) (lf 747685501624123418) (lf 48384216432660) (lf 48384216432660)) (lf 3277079)) (node (node (lf 10805715081) (lf 8855355988668131672116) (lf 10805715081) (lf 10805715081)) (node (lf 1531963) (lf 1130525561656688652) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 999903583229689918) (lf 1843297) (lf 1843297)) (lf 12482723851)) (node (node (lf 6375612447) (lf 1080983764853276726) (lf 6375612447) (lf 6375612447)) (node (lf 97926681115941660810297348) (lf 1130512370872401982) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 62129454243913) (lf 11543167020)) (node (node (lf 99517413499013) (lf 1035933474525855808) (lf 99517413499013) (lf 99517413499013)) (node (lf 58829979639883) (lf 828743704692031500) (lf 58829979639883) (lf 58829979639883)) (lf 2056419) (lf 126457259802696))) (node (node (node (lf 106507) (lf 7379562415175108132908) (lf 106507) (lf 106507)) (node (lf 132503030849709) (lf 8855473103149164445786) (lf 132503030849709) (lf 132503030849709)) (node (lf 1777753) (lf 792721502327144480) (lf 1777753) (lf 1777753)) (lf 3162407)) (node (node (lf 29139004465157) (lf 1008905279691817012) (lf 29139004465157) (lf 29139004465157)) (node (lf 34638576148527) (lf 137999715434522) (lf 34638576148527) (lf 34638576148527)) (node (lf 6778806307) (lf 7305793463174249873470) (lf 6778806307) (lf 6778806307)) (lf 1080958476085461003)) (node (node (lf 53330676293649) (lf 7379562422871689527354) (lf 53330676293649) (lf 53330676293649)) (node (lf 125907840311429) (lf 5460866824533992112136) (lf 125907840311429) (lf 125907840311429)) (lf 15906676941) (lf 109963242962996)) (node (node (lf 12416589991) (lf 1008916274808094792) (lf 12416589991) (lf 12416589991)) (node (lf 130305886871693) (lf 7010483400919983849484) (lf 130305886871693) (lf 130305886871693)) (lf 991320) (lf 131955623329876))))))
set_option maxRecDepth 524288 in
private def p29140 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c72741ce7915a53a06306841708362bd46bd8af29bb72d241668aee9653183c6ed8b289cff03bc73d4e7d84ba16aa73ac1a91ce939ee0328175025119b60b180810cd91a7e366869e9cf3183c11b82228cdb0c1409986970d8219b270bce17016539de32480b29abb02cc21a8d5d0c8d39d63078235044939ce18089749ce337943204e6f81da0492736c43f1cd7130c2594a3394ea0f745194e6985ea0c6a733c257044d39963078e5c9cc7016c066815b03020494730cdfb0ce9397e35e86990c89386e06e82411c3539760d7825f044d396e3c687fd02021d5a72cc0b31b6736cc0374e578c9e02ca728c29d0569246e18b860f1ca2246a4c5c60f1315395602f8e538c1e38240f5498b9316394618082f5125d246e17d891a9c9f064c19742e785ce183c3dd4e4d898e1872725cb6108322d9a722c1a104490b9e72282e69c930ef4723c03700e1391618087a49c8710440594e4185460c041724e3f887a172a6accd59156138f62a885aa9c7709ac30888671c7309a471bc5c30b4d2d2e20d8417169537c606c8df09c6b02dc6d84e3380ca05cc0934e3184d6219a717c32501be065a716c03100d9389636686829c4719d46f2c6cd0c69377602f8e2496972d046bd8b3e954f0a74159486790ce3834307860d154e377457a4aa790ce2d2c6ea8de70c1e18345538ddd84c22c8e1f6802b044d2a9e3078b4104c2088c7018229163e034c0ad8b0d062a02040bb8de5083e2dd24efc9df0b222782433cdc91bba08a47168e231bce10640418b4b1baa184430685df0bae09847018e2f1bca034c57e85bd0a9a2c8c2d8853314fe219c55383dd013628ea717c15b02c22bf2716ce231bce10640418e0d1696183c13082231c0608a457580d315d205646f24e2b8b6214cc5534e29808a35b2713c9790b2225ca712c03300d9388e6f38dd516963834576805d0832020c127860f04c2088c1148b0102c2380c58a80d31b6e16c45a24e038c1e380a5b6cb410a722db231fc6d10c7d36de6db82789c432cfc2988b449c3f14e42998b709c3b18345808b0d0a7235ec5854e1b809a02726fbcdf70d0538660c983309c2f191c367863c9c2b032411582789be3010c04e49a78c1e162c4d348678c1e183453f89a90262219a33fc043008a054a317c419083a2db2310c67f0d0e188431786310d5637c2709c64b0165189e05986470c96188431386310d5237c66f880709c231b343544e0f80be018459f4e0d82e62d46032812c969736ac5a5816f01aa2c5a5a5cde71696375459a825300be183c6d580bf02ae2c0c04080b30c96189c3418b510a66382e0f68e098342089a703ce05169d36ae3078daa9697183420c841d169a35ec5a54e058c1a1372701c16f062938066bd8b6e9bff01b4002812484f709ec0594dfd811209dc346c63f0da21a326facdf5016537ee366865c93c327942cb89e09bf318442de4df78d9a192a6fac64d1ad6049213dc64f04f637ce31786929be300241c94def8d9e196a6eac2651ba937b602e8035019a37ae0368de9816636ce6d986308cd71b243354dd58c1e37526f3c60f16b609946eac1af044d372e3078dd496b7183c5ad81571b57098418a4b5b96b62d4c3078dcb06192d6e5a38dc90452098458980811b5637940698b251b762d6a6d5c60f04c2089c0118dab1b5e03040bb8b7a9bcb092c02f860f1b720c5c1864dcf9b9e19fa6f1c16102493786367867e9bbf1b443334ddd8c22183c12382611bb706a411346a58d9e1a926ecc6710305375e18a825b06613756191830c9b77183c0b78325062118ae07781268847034c6dd805f030219c433a86770c42189c31586470c6a1a440598075084609f26e9c12500da374632d8dcf8d9e18c26e6c6730cab1b4432a4dcb86462d6a6e4c60f1b79371e30783149b8b18bc3434dc389f615c26e0c687016618bc3274dbf8c1e0c326dec261044536ee0ac8b129b7309dc6dbc0b31b6b1a2c6d9c6cf0c8d36c6025809c9b5f183420d84171b5b2dcc6bd8b769b57183c05b8da981720c526d3c48b0ec936960ed8d78861f177c2eb854c861b0c3c05f830c9b4715a42fd41b38be20dbc23441b1836206cc2f546058bda0b6c3024da18bda126c3014d9f887611626cec5ed0c09366e0d6802c9b3305f418e4d978bda180a6cac19309e90a5630782ed05560882142c295050a03026c9c091032205426c8c18f012205426c7c261043d363612f82209b1715fc1bd84029b130bec1674d878906361621d84569b07006c01483849b030bb40d48d7f84c208826bec34307cd35ee1a183ec9af317cc16a82c0946b28d46bc85570ac628f26bcca430ab228ea51aca37146a15745194d779ade0eb45e24d7584f235ce33f86cf0d1535c605b84d69adf0efc1d58bc89adb018c06f807c9ad71b2432f4d69854a0b020d6c1ab035a17aa6b3c069072d35960b884d68c1317d43044433881a10ca6b1c0df00c60f3403e419f81de045a0cdc19f016e066a305c49d0c1535862f6860a9abf038c14b4d5d8d9e1aca6adc25d0b51356656184ad158d355e0f281d1005935562f085d30c29354e1ee84b09aa317842e98d4f8b0618526a6c3dd0969352e244848514a9352622284470059351e15182f105c535160d7825f03ed350e2618d41887e12c249ac489091624d269fc273045934f6214842d1461) (ReplayFast.packedGroup 6 0x9440b88aeb019a175c0ab80bf00b618342ef81ef15f616ac29781ed0aa21a1c6bd86c115ea193c20680b283df3a54574808104a203340ab805b03de1a1c360864f082602ca0f7c25103da14cc57c4121859a37fa03ac07503de0484166865b04a202fc31a8e550d0e1b04327863902ae016c58880d108220f0c059800300e104863428b0700ea2c6c0f78e95024202fc349865f0b26016c32e8b5513061a445b38ae71bb6033c4934ae7817e169c3078ae58512088a348cb0701023a540908157017e016c129841f15ca376c34881ed0d0e1b0432780b3018a39e456d4ae584a6016c06780b30c8e192c36786cd0d161a0c13e81ed0b5a162429789de93072c1c0408e9502ae02fc02d860f0652376c067824b124e2d9c20f8ad91b71249e12580bf0b56169c29785ad03da35cc13e4685817e01d42c981ef1c0636fc342824b04a62c5c5928dc90516169a342c0bf00b6183c58c8323162e033c3428b250b56169c29785ad04fa1a3c36686831c151a162c388668b2701d405f85930d261a145838e0315f91a4e0b8817716351a1605f812100ea164c32f831703de183c6df865d0d26092c12986851bb51a4e74a80ed0102055c05f80bb00b6183406884110166191c324864b0d9e1b4436686310c46199c357868303da14bc2d58b670a722d7c6bd8b61095a04d409d869306660024489c399074201c2349c0b700b6005c1f0802f00620fbc04f8ada8d2314cc5b2465d9d2a055c02d86910cba07aa348c0bf0c1e092c1298b490d0b2d9c11182890b4d197634386c10cb9197e5b18e031641164e0f780750b26196c31a465d8cc239ba32dc2cd04a2055c02d8e6f0cbe1b243428dd28c6b2c3c0b88afc8b270b34266891283df01d405f860d16022c54701817116762d0c0f78423095a2d046bd8479167d108e17d891283df01d458a817116862d2c05f8e0316762c04040815700b6183430781ef168e169c2d68227044600ac11483ed168212b4210828b166a033c126827a8843183430789270602260a0f7c075162a05c45a180bf1c0605e630b8b3a80eb07bc0bc80750842372c59c442182f202fc3088e3710cd01d6066805b0cb62b9403a86750cee1b3436486350d061934348806d017e2ca40188007000600bc0668157017e016c125842104fa02cc0f6813b0b5a164c2d384228843055c05b80bf049609dc13e80b303da08a42d68593013a169c570407582ae03340c081870cb605dc02d8ae7010219743478693098e1b343608b4f0c6a193c1258075084202ca573c4c7161d2b96307865b019a055c05f83970c6a1b3433a868f030e060432e8b03049609dc56cc2290445197609d8177027a04fc2638b4f15be2b9c1258277045238d232dc177019a055c6e58b591cea2cac1cb86350d9a19d42728186872f016c59e417983de03340ab805b02f20e5c747865d160e2d240768e6f1cc6196c09d813f0d9e3a4c56d863100de386c01a8b2c8cbb055c0bc8397019a37fa1cbc17903de033405f8b01167603b456c8e6315ca2b5a0bcc17b024205e40f780cd017e0e5c5808b3b15b22b5c32e8ae5827604f45728e350452016c73c823b166a2c9c126803504ee01b45aecde50d1d197656c8ad7160207bc0668157017e183c0c0865d0cee0bfc3648691044639e4114827716692b66580808103de03340ab80bf0c1e04fc0c086770d92190c11182290062022232ec0ed010237dc099439782f602fc1cb815115b239e41974397859a2c1c0408e95019a04840ab80b700b63a4c1cb802f006200d401b8adb165a2d7404e809f1c3608a41fe8ddb16c2092c2068db883df03340908157016e016c307831703de0c3432e82cd160e020456c8e931d2a0e5c0178031006a00dc56d8b2d16ba027c70d83fd1bb62d84125840d1bd201d21cbcb0701da02040bd812102f2033405d805b0c1a01bc31886cf0c3e005c19983ed09aa2d8427a833706722d745af83c7072d3a5605f860f1c112b66307830d059a03340ab813b15b2060c33a86cd0c6a3a34749c3a101760ebc1db8b5f16ba3a4619d839695b305ec307830d024205e43068ad89d1b0334716c05b00e937de30686670da219cc0c18ad989be135232ec3170c1e07bc18682fb167507be066815700b619740f78b011cde196c367863115b22c9c59ec03500d92b6606680b700b601b4017803115ae08ec04e41ef82ae3a3c56c8b0303de39d457f41ef819a055c05f805b034600446fb82530d822c4c34381ee95b3055c7478b3d019a016c737865b0d9e18c47468e2d15b13a3e066824b00213a3602d81571cde197c36486850cb61b3c31880cd017e00440368253000e00d472381ef83de3a2e29785aa9c8f39d4599465d8cba05ec0a88b3d80b6055c59e8e6f0cb61b3c31880cd02ae02fc02d801100da092c01a8e7916512cf60668157017e00441258e79160519760bd8151027603340ab805b0c1a2c0404080ed1cde196c32f865d0d9e1b2436686310c9a19a409981351d162d046bd83eb07fa2cfc59e83af1c8d3a2e0408157095a2d0c0bb8b3b12360bcc1ef80b29d13016c6f54e878a8e16aa724c05b1c912d2e3068b4a9d0b0c6413e4e5389ca10d26ffc2510021374e05f8e528023016c6fb86c10d0e07ac00880071ba537de02d86390cc237fa0f8cdf703e1244e306860f05ea244a58ecb1f1af6)) (q (ReplayFast.packedGroup 6 0x1aa4097838f0bae177c2aa86110b7e01d430684dd1bfe382c33d80651c01382e2d98dc69c0301d4096867a9bff2d246dacb53169f185c5a746a987c6184471c83e31b5a01d43068b2f0d5136b63088db48d530f8c6d686a91656092c59d46a98102016c0598af904c63a2c3544dad87c62d2457c82631b59371e3068a830b2e29fa6d6c3e30102016c3088b2b01661aa42978b318b86168a597c4dd15c90f8e73283e295df39840c34ae582c605945b146a98c961b343548b2f16622b945b041f183e202ca1f1c3e300ea096c6e34adf8516088a4c1c6d10d5d0f8e313812f0102016c30683e316de2b7c5b18b3b16be05940348d7b16c236b431a80b30c8e192436786d10c621abc6ff8333002a260c1d08aee9b5b01d412e8d739c02169a5b7c60d082210343274adf87c6382431a8b6f1ba618346bd808102c6016c0598d7315be0e84034808102c6016c199801515df2bbc1cc4d739ae618346bd8adf8c921b44357812f01022b7c6d64e0980ea36cc12e85a700d23802701c05b0166191c367863100e2001c2c94e018c1e088c146c28d018137fe1f083f315b52b7e30b8b7507c20c441f98ade9ba72d0c30b8b469ae7191c367863113052dbe5b7861716e50f8e097808100b618342ef85d7071e103c1d78db30c6a15541f18b6316762d9c0b28dd287c70e3c6d98635081e020403a805b0c1a058c05983e301c635cc1f680251bef095c0604d738c961b3435486490da21abc1c7840f025e02046fb8b311ae62db429c83e107e62b5e1888ad69ae7192c36686a9081e37dc5988d73168d37de19c8b3d967a2dd21f1c40f075e0e3c6d9864b0d9a1aa432486d10d5e191c36786b30c6218346d683e307d60fb41f783330862164459843e3875e103c1c7812f0102260c5988b6d0a720f8c5a18b150b12394a6e9c539016629f4323858b0d9e1acc263843495b70c4456d4ae582c6020419c8ae4934f130430e49958c1e269c4d449938c2202141f984070c1e26542cb89929b930c445704db38bbe175c6d94dc1876e10ba6dfc2671d0d260e02d89829b6b099c71b4db384ba38f26d7c1a10b2504be313812e9b5b192c36686831cca2d1c177863500ea016c3078e4704ae068c11381eb0046009c166812715f500461668010965709341288b34965318441318e368c4f183403a84dc825f2cac2668b7b0c1a04bc6bd8b6f083a02047328b4304a614e40688dab16c6058c594860d1af6189c5b74b298c1a35ec1d78b6e825f0344097431184ae39e2097c4cd16ea04bc5b18b2b099a219c03a860f04b62ca41884dab80ea36aa097ce65099a2d0c5958b7b083202040b1805b04aa02cc257812f169e0b2616485b116f10f6e2b785ca85930954059864b0d9a1a0c3078db7045208940d0859303d614dc164412f8c921b4431186470d9e18f4266808100b6183c12b8e790446089c56f8229034200c45a5808907b604bc00b4d738a6a2df25b3cde716cd2d2e018808c967b185c5bb4b33819e10543174b2b84c62caa597c40d00b60ce45974b3180b62cbe1d783929657169c03a86110c1e088c113802301820a342e14b2986462d6258ec6b308612c6601283ec962f03742e14af98c1e098c113802b15ef18341f64aef8a5e164a572c05b0c1e399413180d1044e0ebc5a081a904a22cbc05980351b6519ee33d8b7a9307002403746518ca202ca493c61716e9244e57b84ad15e91a4e5bd84ad0d0d1a4636686248d0f18346d646858c1a2d7c5b18d7b095a2d8233dc47915f501d6732807485c30b842e5465f89ca357232dcde50d6d18be1d8862780b6189a165c2cb0b95106e3178b73082a2dda0f7c647016505e630885c280eb01d40b6841b162a033458080810cb6055c02d81ef16862d2c05986470d9e1acc05f81790b4e16b45a284e5078610d220dc65b017e05e42d5852f00ea05b40f7805b08362c3c5908081019a197c05f85ab0c1a177c2eb85511af610345ba465f82ae02fc3078e090b25106e32d80bf02f216ac297807502da055c02d860d0c1e106c57e80cd0822089c01581a107da164c0418b0c8837196c05f81790b5614bc03a816d02ae016c30680810cbe3a540688593082e106c58e465f8102196c05f81790b5614bc0ab805b0c1e033470484110b25197605983191b6a09f232dc0bf02f2169c03a81730c1e196c128824b15ca2d2232dc0bf02f2169c03a81730c1e2cec1268ae5166905e603a817302f218d631a825304aa2cea31acb4704a22d9a0bcc0d103de055c05f805b0c1e05e45a38b1316f636bc04080b30c8e1b3c318867b044e088c0d081a904522ccc01a859300e2071c2ad8b7c82f303440f781790c6a2d0a327ce0116e918d6587808102ae02fc05d805b0c1a183c113802b034206a41f68b3116ea00d420c8593016614bc29c864716de1b3c31a417981a201d40b9864f02f23a5420f815700b602040b985930a72185c29780bf0176183c5af822700560e7a327c07502e6185c58346358c62244a164c2c90b9501d60f7807502ae02fc02d860f15d22bb457b80811d2a3a04113802b0c6a2bec129864f0b26033c0628e8315dd193e05d852f0a720e7c579463580ea2ba40f78af70c1e02fc57682231d023a54040815700b616ac2d3852f01a2164c125828915dd164e6e081ec83df01d40ba8aed1d2a2ba4040817715e2) (ReplayFast.packedGroup 6 0x5e458a8b2515d60b34170891b05ea16f42c5891c82f308a421084af1656058c04081790632034c4c583df0c6a15bc3138aed05960b8231acb470c4f017c6dc41798c1e2cd45a98ddb05c2246c17a858b02f22472170c421095e183c170898a85930c3c20d82c91b69180e20d860d15d20c3c20d860d0c06137416442e18ade0b8448642c9861e106c31382c91ba5189e592861716410b26197860d0632189c16489cd0b1637e44e742c981a6185c257841900be058c04082c88c4f2dec256864e83db017c0f6460396a6185c703441b861e2ca21ccc0d71c850c4632680b2861f183c18780bf02ae0e645838b0d1602020c02f825108362c4c73a83110446106457f8ad504522c2220dcb0104a2017c586808302ae02fc30785ab0a5e1034188822715aa068420d43998732189a20dc0cb0b250e661cc80711586082c5ab43998c1e0c3c05f82270056088c114867b02e20c440a88e750bae1964324841b0102055c05d85cf0bbe184455784070b76153429383990796180c3428ab5060218d4166899315ad1a1630885bb15c22df41f98a348cf71964324841b06220e3c2ef85d70a9a1a4a32cc30f02ea05b43248b5904160cb432c464995ce0c3a0f8c05f059a07c231ac60f15d62b4c09f83f3109d106e20d862780e2268220dc5d7061e36cc2ef8555017e183c20d8b4116ee2db43138db316ee05d4493441b861e36cc31a85d70bbe155420d8e0f0102055c05f860f0c9219ec0b886851cea0c44111822702a208a40d0868710922cfc5768b1515ae2c9c19c80ed027e00ec06380170d220222424c2cd15e62bac5698539018e164a343c6871c42387c343c60d0c1e24644ad813110911a162eb85df0aaa18343078b4715f62dcc1668b7d0a6a24644ad813106220544424467b8c920c3c6d980bf0c1e19ec1114649861e36cc0b6817516b2082c196864b0841189e57a82cd123225cc17a858b125a2b7c4ba430f861e01c4343430f969e18443138b670c920e3c702830f0d0a16ec5b285af1b8d19263138adb1cea2cb401d8b3b00be2d3c7258b61010218d43078257044e06845af833915662bc40768161002e188c3688649019602ca313cb4f062226441c78e0515660c3c3498b770c2e189a349c6110b76101c4898693156a2b8c1668dc70b5e2d1255acb6b0b2e389a349cb47059a18346e4869307e624f2557c071159a106455a805f155d26465a783110c1a177c2eb86110aaa2acc59784c1080e26445a08af516ee2db4166895b12e6250c56ec43f1aa526463088311080e39d412b860f044608a4113808102c62d6c2eb85df0aaa383c0d0899115ba2dbc1058b3896df0b34569830113252b761888b6b15ba2dbc56b4b6b8c1a2dac4ad4add8a722b745b7c3f30b2e25125b5c97307ba250a4c8c08115f637247238b7301da2642597cb4f167a183c12b8223169e2acc33dc67b15c62cba33dc5d70bbe1554306867b168e2cfc5a18b45095a14c44ad467b8c1a2dac4ad8e1f0cf62dca5b5c60f095a12bc5bd8e1f12e624642b782e096b7106c7078071155e2b0a559c60f04ae2acc1134b5980e22b3430b8ac6969f183c12b8227004635ca597c2870841264619c803b07e6032c04680170d231a4432049138c22101c306860f12262b4c1f98991060224f2559c0270046049a557c071156a2acc5578251161300ec1f980cb1c2e0232574cb770c2e13745ba4ae3895a244c1668b4293432aec1058b548d530a0c06046879562082c582465980e210846ac820b16ae192e2568b58860712b4210412f8d921962038cdab00e101d612d831480e301c4583812f0606019c3068d7b00e22c2c32580748d0716cc218407580e201d43068ae908f21374587464b80ea2bdc01481288607183403880750606137421143038c1a04bc6bd807116161a1c0978b2b15f20f64038805b16262c0c5808e1d083a033c57b833d16120ea47018621001a07b2097ce6506061aa4343863500e201d45898b03161a2c2c5808083083204bc7028422825f033c03882e700b6183c05986470c961b3c36686310d06268457482cd03e207ac2c481a1025d26860678071134203bc6ee8ae2934301d403481288607399418146af86320602181c6a90d0e18d41c785d70bbe155420d80710c222c4c5868b010a721abc2df830313291abe29c808300e22c0c067862f16211aa6594868780e22c1c03a860d09ba1a1c0388b130c2e2c3a343ce651c11199e3528630884705ac587407181a201c2210c4230841193e18c84208c4f183432743e38c2e2d0a097c225045236da038c071081e189c5b7407187c62d6c4338e6500ea18345978b5b0c6a2d3c1f186110b7e04bc040805b0c1e01c45b38b3b0b66382c2978db70b2608a4722407196b618d4040805b0166191c367868b169e0f8c30885bf025e183430780710b66268417a827c80e32d6c31a808100b602cc32386cf0c6204bc35483e30c2216fc5a78dff00d21a1c333807107420edc7488b6a8ccf020402d80b30c921b443578667025e00bc004800500620f8409a8e0115c20fbc09d822901493806040805b025e108c6dc4dff8bbe175c5b985551c152d3e1f18b5b16922d4c3138b4e9bab098c2d34b5b87c62ca2354c3e3025e18342ef85d70c220e3c35485bf1bfe37545ad85551c16371c59a85390b1629f26ffce6507c6))) (q (q (ReplayFast.packedGroup 6 0x12d25a1c05f0d5638446e28e13001a07b25a0c083083207ba59fc0db01812cf619d83c71acd2cee027809e966b0fac1f6833d08152cce19c83b10ccd2cc601b80cf077a01ba597c24d0632395c1cc83048ccf0e4c333806e965b010c04f4b2b8172169a2cec5af0a621672573c08915ce060a2e6c5cd0c292c9e0b7819c964b12ac26b4b21805203c4079839f0a7b14f42a185ea963f17c430a4b1d84b60a5a58dc347068a17aa58acdcf03d92c462ec8d9c961f0f2c03e4b098c622c1e20881ee960b00c41db83f7160701bc738808a82f301940bc4aff817e065a57ec57b0c292bee0b7819695eb0c240604af382ee2b92578c117023e03c41604aed89ce10ba575c1290052359a574c18301162b9e31f867295cb09a40604ae39c5a196c2174ae18782139c7168adf9c46060a56dc3f701152b66273818295af12f426e4ad58676359a569c02b070d0b9615182e4959b17b430a4acb849614cc2d88d7503d92b1e0f78dd8958b07bc58e4ac384d216a2560c107039200b255ec45502092aee19d839e957313ac6cb4ab78a5e0e7a55ac2df026509161228614835b06b40f34ab39bca01ba558c535155f0cd41c949e186de100a4d0c269062526566f28e2c93270cec1c449918c823794036433f86820cfc2f5498b82ca07ba4acc06d1ba2213a493c29b0565246e1d084a6922701fc6fe459380be164a486c0831665188603086208da3056c6f646cf81a23702366c4111ca51b2e1268e848d93183c6c046c780fe2d2a362c3c11add182e2f6860a80e7016c039406f80b601ba099c081026507ae02f81ea811b01fc0464135810204d209cc08102710e4e0308392811301fc0444137810204da092c05d02490f8604183e0811701fc045408f80fe023a312c6cd0c49195e366865683df1b3c0f7461f8d9e187a356c6cf0d591a6634c86c68d7b1a6435e46a38d321a8a360c6c10d951afe36086c48d3b1b2435f46778d9219da311c6d10c4519f6368869c8c5b1b4433e40178c5a005a314c629002d189631280168c47188c00b461f8c3e005a427c0ed00ba378a30bc1590c2d21260b78e2e8d2f17d46d046098bda1822293c5ef0a4d0b162f982c483ef019c0fb42ed8c1e0bb2235c5f108d512e630684b88977183425d44bd8c1a12f203ec06300f904a603281288a4b17bc292452d8bde14b2294c5ef0a5114ae2f7852a88df17c423744698be211a2236c5f108d90b0e2f982c2858f17cc16342c18be60b02303c5ed0c0d12fe30684be873701a41cd439d80d20e72173c3d905cd1a4e2fa8d968d2317cc6b4468b8686359a343c0491ac51a160338d448cff01c4566467b80e22b1a332c071158919760388ac28cb301c4560464f80e22af2326c071156d192e0388ab08c9301c455d464780e22b2a31ac57f0c2918ae0b6862780ca18aa30bc08101d604f4099460381de04ae032812a8b9f033c6ee412780ca049a2d1c24d01a60c6413b412d80ca05b409644af8b06100a036c05b00d910ce0b884eb0331108e275819a873f01a41cf442182e2137220dc4eb07bf05c426d43998d821a5a173c0b304b6183c186860d0bbe175c1cc82e70522169c541854d07be379a173c39908360b9a1ccc0b31b962c14059825b0c1e0c342ef85d708360a442d38398883702cc12d860f062a05dc6e5864a87bf164453e43998a9a379c2c58dc6861f18f4181c6cf0cc90b8603f80c9045600ec044427b8c1e399a0d2c0711571049e0b6812682f305b406040b39cca02cc17080b302f22c34041830f160e2c3c0d28617162506965878411160e108c580805f16562c0c0388ab10c22035c1cc86470d9e1acc0d28b0504122bfc2e18b11034616d42c9827b059714bc05f85a2834b2c1c2118b0300be2c3c1cc86470d9e1a2c06b8317034a09f2059c1791602017c5868083061e2c1c5958b0305ce183c1978afd02ba0c6406982cb06062c4c20c80b30c8e1b3c3458db91d0a08a42c48daf04490c0e5838b0105ce0c0c1ef864e8607020c18180d302ba017c32e42cb861e05e4583832f16022cac5818afd01a62c34041815d00be2c3c20880b30c8e1b3c3598319161e2bf40698b0d05ce183427884e5138e0f7421981a58b6a2c420bcc30f02f22d840d282e108420b8459d808115ca2d8c20b8b55169201c455d8209165a068c125805f0c22035c2c9852f04c62cc20d2c179061e2d8458d82cb1c962d9c5a480d302b22cec125805f0102177c2eb86110b7a15345b2841b0a6638ac25785930ade06942e5442196c612b420dcb671692177c2eb86110b7a15345b285b11b8d0f8e13185aa860718342d685a7017e1372165c5870c3509ee06f8063032e067433f84df059505e60bc827b05c305c470242cb80fa0e8421a42c9895e172a13dc41b167a09ec20d830f059236d430b8b430bbe175c30885bd0a9a2de42d8853313c20bd44ca42c986062dea13dc41b167a0c3c1958179083609ec1f1827b1b6a177c2eb86110b7a153430b8b790b6214cc739899484f701c42e7860d0bbe175c3088acd168e2dec10484ad0b7a15342938b7d05920b3457d816d04f50b264ad895f0aae256213dc071159a018c096417988360c3c59581630102183c1978603017e05e45a08b4d16ee2c7c02f831901a6262c2cc858b15b209ea0bcc603017e0c3c197841b0c22183c16481750446) (ReplayFast.packedGroup 6 0x18c39f8bc11593119c780473f80c6191c0318ac90c291cc603886f1074201a403180250032196439883b50e7e2ee2398c07100c601a45e44071876e01c2248c3c319dd01c63788071074201a4012801909221cfc78944918de2124478c8d1d09d634a4398846700d20ebc62bc3c31a3d1cc60668071074201a403280210032046c08b85f3057e04ec30a8f01075e315c651815b0e613c060128019071215fc1c24d2980e20e84034802500321cfc1d78c889a3b01c41d083af00d2009400c8d1d0e7f119c1c483850afe154a398cadf072d1c9e2f7863489233c3c24883af1e321b5439b806900c6122c26bcd77179d124678c86d50e6e01a4031873109ae1c9c2488f01178a346c1de8d2a89af3c3c39880bb00d23c8c69484d708d11cc678c86d50e6e1bc40348f1f0e621b5439b806900c61c9c248873f1e411cc6233837b0e62159c6958f239e321b5424587369e3f3c7c1d0802500320e14233806900c63c8678e8bc49e3f01a403186c49e3b0f041e18d2a8de301a403186f11e372e141e18c3c8de30ebc3784f1989be246a78bc5050a4d05fe0bf85928aa7008400c8e630235153e2a985d90a9d3c5605d80b50339317e0ad8c5e9e2733941d88ce898cb3c4c632814118053c4e0a1813d17ed246e78983c30782246c1d086d500d2129c6954f13890e01a448d8063178a3c3e1d08f0e9e23160c04d840a89af110c26b4f0f8daa129a786c1a31dc93c061d086d5093d246e36a891a9df7009400c857b0af20e1a48dc063075a0ebc1d5891b179d33260128cc88e7f0e8424f470786720f82380c7010e0e070439f4ef18382147a664c57b07d12e2e034806317560eb45d846f180d2018c5c383ad1709199e00a80070ccd1b5e034806500c62e341d68b8a8dab3bec3788ef11e020e84664847f017602d4375819d0dc2128426b8443084e1b9c16c86d90dba0a6c274817d0dae1b52785c29b1d393bc677d847f00d2018c371849b07a21ba4777c34f1b09332616d86f19b3a17d466486f11dde019c7788cba9e1315e42924f07806e01bc1ae8f058cfa18ca781c17b09d13c0603480631dff3bfc69683c3178d3bfe1d783ad17a13bf62c086149df73bec77e8cc900d2018c5e683af1a513bf677c86e29df73bdc77cc06900c60f5277bc6eb090e1b8a77ac67d06b53bce2c886189de314d467d4cc98176136a663c2db033933067788cc7198214c46644ef19de234b42998d2e9de314d429c8d3a9ddf01a46764eed85f6187236bc2b5056603ec236837b0dda07046f186d69dd71bc41c886e29dd301a40338ee78a0a1542772c24b0b25188631081ec9dc7068c770c25303d93b7e2178ab395661ada76ec04301b201f2358c40d07e20f841ad869f0d613b6e1fe8ed9867a0f9a76bc4ad02713b561a585ea9da7014c1c3838b1da3119c1ea4ecf835e0882766c34b07d13b2e1ec85709d931e243a981010ff13b1e03280c09d8b1d7c04387469d871e8c2ac87a09d8304c42594ebf8c1e185275ec49b03653aee2e382b69d730d5c75bc4fb0a313ad60b78e069d673a9c2e2857088a71714229851c9d6305440a7804b01413abe28285249d5b156c755c4f90a313aa6154810b05893a9e26284b09d4b0d9c1bc802c9d470bec18e4ea1809e029274fc1d3058d2c5658a806e9d3b14042e54e9b8af6101a74cc2a31d2f0c041714e958bea3672749c5630bf93a4607d845c9d1f0d6428c4e8b86b2115a743c5790c293a160e08aa69d070f746a14e818522170a73cc26b045d39d624485fe9ce7125c2344e7185360ad2737c4fb0a35399e07d81529cab054c630c0fb0569309e27d83dd0aed2ffe22184bc966710545994bf397e63954613814117fd2fce5f98c609cc717cc30a46c7806201bc73886c685e30bc418e4e61891e17fa60fc43d08b12fce60f814317e5395609e813f17c139267248dd10249394e02780a09c97165c30d4e47836a39160db85ea82d709440b58e129c87037411b80a09c7b05bc06043fb87f6185271cc0e31c6f05c40604e2f84ae08d40d4821e9c57011c03e4a0f8ace158c5074e278aba15842ac8a089c4313ec28e4e1f84e60c6a70ec03107e6022a70dc4ad07c1385e028811a9c1f151c0fb4e0b82c203b40994dfd807637f2704c65b08612af601f8abc9c0f09840604e0581d203b45ea4e0180aa00b26ffc41d0a620e4a6fec3f3045602346fcc68d04f137b62d9827c8487090c6f3c0dd0141133e26785990c31378e04d8154968f0bbc5a34ddd8876120422c4ddb89f2146a6ecc2870661374e16c82c29b9f0b6c6b0411f83a60b0208cc11f003604626e5c58b0c3537262f285249b8f110c0d94dc184c20c4a6dcc44308d136d624c8daa9b670d0c1cd438d8af2170a1c1c383003e0e326d7c5df0c2936ae221846a9b03110c23641e183c20b126bac09b02a535ce14885bc9adf0dd42374d6983b60b1a6b1c29b05f60b426acc37b0a55351623f84ec96fb121422c4b7b8b1615d25bcc19306592dde17782ec96eb0a6415a4b738a1200b25b7c29106612db6087846c96d71424283802c851b110c25f427f84fe0a325b3c4f116c706440c580c096c311fc2ff4b5f82220b125adc4850bfd2d660ed82c096af0dd42344b53853a0ba25a7c263169b06a41104b4b81062d125a4c28706552d1e0bd832c968b13ec2bb44b5887a)) (q (ReplayFast.packedGroup 6 0x3d3c1ec89051e7e3cb2482cf81120a3d047bf8e931eba2df453b490592123a4c4824f81920e29945418869155a2df621e8b7c9eff2a147bec43d09613d067a08a669ef73d945424f799eca2a0a7bbce0f11f53dd62828f6a896313342584f7391da383c4724f7189f21b5a7b4cf6914c93dbe2f68ebe9edb12846b04f6b8bea152a7b4c59114bd21a6434810114c93d9e2c5859714c13d9621e8ea69ec7115c1d1847a9ec313347764c5985121702362cc590d893d7e08087489ebb04044304f4988763d227adc26116cd3d6605f819c9eaf0e4429d4f558b1618627a9c1a90a553d461ab8d869e9f354425c4f4d89061f827a5c49d09d93d260808b7c9e8f06a42934f458972174c7a1c60d0c293d067498a589e7f2d6c5a28b7b15493cf608084589e7704047384f3988fe361279bc5910c353cd61bf840a9e6706e415c4f3182020ae2797c1d70a593cb65a28b7b14b53cae1ab8e209e53159475c4f2784c616f2792c1011bb93c8e2f786149e3b0a242e14f1b91ce2d144754efb8aee171c27d82e9116d3b7e0688ede95cf031c5734ac183b22b02570c0d115c1244e06489129daf15642fe44d7818e135a358c3370d613ab61aa8eac9bdb035c6f6416b80be05aa759c0cd0305167620e859c811b00ec0464e0f8b163aca6b4c1651dad283e2ac8a0e95b7032c56d4b138af6170a582c0cb16091b3606a86cc8d97034c36543e1881a0f822a9c0390aa52c362ab8dda9617099c70749a182ee2682580c2d51ad12be6040860d01062c346bd8b0b1cca2c0457c8b130bbe175c77d4f1387fe08fc37fc6f50dfd2fe61108bf184c6095c2e0474187d60fa4221873d867a11b239dc20b0b811c761f4834909711bfe05086fd803e0fa237ac0b9044200ac1f446db8dea1b6c03f86ff0e821bf42bc8f010e751bfe5f886db0dea1bfc39e8b090e3a02e411081a905260204041807f17f20364108471d8db61bd439e8bf10e3a01fc041808117f12ff613180c08e3b2c2438e83ef01420074021804d0442095c1084bf18db61bd438e873d07de0fa4015801f06960d0c5f84bf78a0215da5f8c08100fe2c2411282210172098413180a105da2ff45fb8bf10bba3bee29c85550de51bfe38e873d07de1bfc2c2808300fe08c41fc857703720d3c27b85288e7b16042be8b4b0e791bf63a0857d0df91bd677d86f49def03ec15c4721892e13b238fc19309e11c76041871d0af215fc38f8b7b0e411c7677b871d0af61cf439d8efb81062dea77bcf131df6160c77b4f1380fe3c060e082309df72d2c37e4ef796961c7a775c5f50c093b8624d84690bb6365a581c0c51605389e2f385508ccf0a9417645a584c61692310c6670c4136362b1855d153535de1ac8e209abb133456e4d298aca157c2b48a9e9a3b0374120829699930ebc0124cc78b22162c5064cc38fca15743ef4c5994c635da62bc2350d911b1653186c5179d298e1d78f1c947b298c1ac8a3c9423155c2b285631421282e5058e2714092b9603180d915c92cb606c8b2c983b01140cf4bc5888612e25c5c5eb067e2da6286802c87c30cdc1f883e0961306bc6c6404180820ed428b835c95bf069c0fb4abf849a035c48dc5b51ab91cfe027809c8daf0a6c2e545cf8a723b8200cc5cf0dae0ebc00c46e7887a115a369c4b907d9173e00c83a100d2019c77584790a9e161c30c44d780722e2a248c0d3174901c636a86f880b3079c106401989ae01a424880191a52135a00cc07109ae1b9c00c873f0da6246c1928f1509d60f0c034806700b2330c6698d2d049603442e781691611246e39f806900ce0f0c6618cd31a1a092c0688d1c8e7f01a4032891a8de309cc190401980321bc45b4401986520e840348019004b0edc62b4019817a02d401280191df60a5c2c18581070d1bc61d080690de21cfa373c4d70dce01a41e18c9092370f0c62d46e78dce135c1e18abf00e20334019891b15bd1b9e26f86e695bf01a40328c5a957f01c426b83c3027a01a4638491b82b62b7a37bc15b019a2b7a373c4e51235154e0a180c70115135e031806909ae1b145e244d788fe154c26b849900c601a455f86590742185460e86e708521bdc77d8cc917720fc45e14c1d8df215ec6d186f689af018c0348abf0cb20e8426b8f010c292e2e0a18ae897130dec6e4846c8aa7018c0348bab00c601a41d080bb016a3bdc5e284a70daa3c4c6638b9689af01a40318b8900c60e8c1d68bc080e3154c26b806900c601c45c4cbb9076a2f22038c07109ae154c23c806500c62e241d38b8c95bf2b7c0364b818c6201b22a9c3b70aa50236115808c8aa7154c26b806918ad2b262bc8eae8aa70ec41d4807109ae019423c8c5889af2e2c26b83a1004a008400c8b8108ce2b241c4811b057e149c2ef85529703018c78d807100ca11e45c083b118393c6e03480631e3601a4031865909ae0e842a94f218b2214ea78fc5911e330bec30d4b8b9e320ebc5c54f1980c601a42488baa9e2713943754b6980d2018c32c86148e7f0edc5b444d780d2018c36284d7075e34a226bc06900c6135a038c73f075e01c2787c1c1057101c6038873f1a5301a478e4d1d82ce004239fc07100d2018c6bb8bc900d2018c6bb83ab179d1cc62be86148de3009400c85f10bde0e222a9c4670aa501c637880710e620eb41d083a30e7d154e56485528e7f) (ReplayFast.packedGroup 6 0x20ce53889d91ec2259a249c57f1d5d02460488493204e3ec442e88611e4a20ca430d027092602447d8885d10c20704792901090c33c94430485d913a21747d98a8a93eb054c59f814e91ef0a6c118c2b7046202147334853856a0c84258c0fb02f6053a048d0271f2e12c4813885311ee3e2425c85e905da35fc00e802301223ad40a780fb1bb923de1ec9027092612c44298fe514ee07044938fe690a73f147de84b88963403c249ca5f09620d3c813820107b2124c429889d10ba3e54516449394be12c41a790270afe0dc481182010926120477744938c1e29944fa88f70926368a811ca531f1e217252fd0271f2e28762f7857f1d7d21a64938865837214a2258c4b1204e0804811886510a728744348f250856214a434c869143b29942158a1c90cb408c10090270962297c2bf88691d5e3774080902110c921a64348ddc94bf15fc5328eaf2042297a811c4b1204e294c42e81011ce225927e2c3d91a8629227bcc5050a5112c681384b11ecb3e5c2bf8fc48963080481383eb096215fc1ec8eaf1ef240a47b29022a05329248128a5e9ef33de45325027978a409a5c5c60f005a0aac5c5502789620f646a18808a04b1314779502394fa40862c88fd089630f64537843f0961407e80f85630ad2281a80fcaa10ace284a80ec5e70a1235fa80dc1cb1a9140661bd90178afe149280ac4c50c39404e24589fea023249c425500f9516403644e81c1124e2592805c57d1d7d40264508fa312f5401e2d585c0a00b0a0c1065003893213b2800c1c11c413ffe0e088f293a3258417d89d09ffb3e8c4b44ffb92c23e8c44d4fcd81ba0272100cfcd04020faa7becf7d1aff35fc1764ff99b923eb27fbcdf1081508061008ff58be23fce2bd8ebe9f9b2f141004fc9853623ce15b88f30a393eb65b084689eb70d5475b4b75888611a46d5833d00a60e1a549c0fb1ce122e62bc88b8839f14240e7852694b30d3c71048f3869e03ec236489197ee2a4a38ec0fb16e9080638e88f31fe615ec7b78200896b3f3444842019eb6080452c84b511d6299c38e8891038235ec15985c71f5a147225ac4b51fe53e7617d831a84033fcc100860f1fdd3d4e17d8e4a9daf3d4c1104d4597ee23a2100c71d11e60802527c48914a1080638e820107d615ec7ce420184023d6c6a28a5c84033d6c38e8a4f07b208045268d4314ad08063fa83d91af63b5c6e185871a8617fc2fe847f1f9217042a7820107a93b5e76b8e7514a1293e7ad8a5d1cea293a7f9c71d07d53fc62bd85ba91e715e44794fef8af62b3225ac57b09693fb61ac86e69eb71c747ad857b07d53f8e2e5829b127d3f7e27d86d710ed3df62ee854a9eb73dbc7ad8f7d1a8a20a27becf5b0e3a3df27a9c5091ea53df61ec8f7d1fbd3e367c686189fbf2a147308a6e9eb73dbc7f18fdf0e3a13c458c83ed166a007c06d8ebf013a17547ad82ec9fbf1c744798fde91fb2fdc47e4feb8b2e1862246c353091a1b9a7efc71d07b22d6c5a28fde9fd30c4c14a4fe79eca25727f2c8971eca22727f1c71d096a0faa53bca771eca2a2a7f0c14107f13f7e5468f6514f53f760e08e6e9fb717742f3854a9fb311e45f54fd7929a0a6c76482b48e3b174c2bd871c9fab1afc3554fd386b23e3a7e8c4c70c313f3e2c385c096e714b4293837f16e53f360e0892712a13f2e148832a9f93293c2b389f09ec712347b14fc78b7639f673e85c29ec710ec2638f629f8b3e2425c85e50bd21b24176852b04c20ff41bf822102a202440118eb49f87149429685e70d913f061a78d869f7f25a47d1889e9f7b17a47ddc4c705da3ee6177861c9f6f0bec7264fb585222c4a42cc2930b81024604888589f67070479848ab915623122e9cebf0ba612e2354c2930d513ec644889511f462962228c45105693ebe24e8d969f5b0d3c2ff8fad0bfa0ee44fa4fad8bfe11fc1e74fab809a02927d4c29b1b113e9e23f86929f4b161c78c4fa38382249a7d0c5dd0c093b561a48ed49f3f06e478b4d459a8a17fa45cc8b907d13e761ec8f8d1b853e5e7cb86ff8dfa1bfc42c4f9b84d6170a45bc8b704413e6604382309f2f00a41f44f95810e0fe27c9c04d013d3e4614d8f8a9f1f040422ec2b50b9211727c6c5870b753e2e0dc82b29f13112c25c4f8788763a2a7c2c4c709d13e0e1a183e89f030a6c7bfc43f0b953dde2628eec9ee70a2c2e14f4f82fa203a7a3c07d04213c9e6a4846908d60cf478dc10900593bee2f88ebe96fb133430e475782fa1d5a5b6c5630aca2852591c37d16d929e624585fe94b7183458f471b80321c6a4cfc36f022a11b24ccc02907d9241607d8e5091ef2b34533483b82f60c7225acf4f107612d2431c90b1eee240a42cc11b02a52156014801f023520ee1f6833d1e2112d67a7890507b223dc41d885511e62d145bd8a5b10c612d44d1485587b223cc5a28b7b14f120ee482883b07b221644cc8f7d10a926661ec899f1efa26624cfc13116a521667a789051076267c42c8a490202394247bc5bb04c62c8a41dcf4f120a20ec479c3ed11730d2c5be48b784ae3c9a41ec1b71e8d20ee1ec8f1b107a2d1477d88b711e604c441d483d917223dc41e84b5826212d27aec8e31ee623aa7a0c55d0bf53c8e17d897a920b3c8c4824f3f86e23aba455c2fb11553c8e3078f229e5b130c2744b7d867a1492482cf6f1e3a)))) (q (q (q (ReplayFast.packedGroup 6 0x287445c8735012239843f38a4d1eaa29966a585fe949b10ac532473596b606fc50e80911172294c52a8735112122e62bc8a4d150217a445c84bc95030bb41308ed694af03ec0a74853853609cc4294a4da03a15e478489fd06ce17a451cc3e9097922467b284ba8e6b162c51641bf837e1cd447d809116b6238a39ac091037e1cd44778a1d11c2240c21e8a3912111cd650e81bf0e6a02444488e610e7125a61a786e69123024473088ea8e733a0c46b473581222d6c472470391fe1c0c46d8a77120218a62bc89fd1f860aac1568ea4837f024450e8629037e293453984810e6911462288e9c8e6b02440df8a85149a258421d829b08ae3a741a78869150106fe52b8891090206fa281c1f30aa106fe52b88911cd610f409d82df14621ce439a889f12d2249c14d81bf0376140c15a4e6b89022a5a448ca570dce0d3c52088911cd63a0c7d6489194620f7453b889115922a62520c6e7152e29041f88f7a94af02447c88a568c5318a47e28e611fc9289e0d48a269fcb02443fa4fc581222d6c5224629943a2d6c3144fbd8af23c5a7d9c587145b130430c4729899a12ca392c5790a5918a673a809102760b7c3948725111e294c50d83dd12960a6c15a82b3037e06ec51685039aa6172c6a681650a0603ac3144fb186a6361a434c50510d13eb6520894714be131414d82c90ade1862314c1330cd618a27c8ca671d06288279ad01d0d9235fc00e802b070a14a2799c14f02a6036c0504ed79dae088478ac01d00560e12774c4c11fd539ae21e8e6a9dc3149428485071e651c561b587149d6b40742bf85250a4e0dac0d48f328e2b3ba438a8526963315fc04b8f34859f0a6c16749f185da0aac4f84a2582363e7a509c0190dc5218e011821d01811c4e389848109122002389c863090a1c4a501c83d13e33eb4799486394ae122c4f847199ace153a38ac1cb1e651c4e2418a028e232c642014705854a136608886c90589024638284d907020dd41b6837b01220a9408882c503a23ccc00c87110e321c54741871281231c141bd83750c1e1364512809110c5136622184d9097927f641e8d7e919714042c485728e0b27ec382485d8aa2152c0fa85a68e0b1c1442e88cb054a0444161846d058a0b5c222844703ca355c05a8f151f21232e3828ee10e0a02443078a0110ba218e7d888cb13fa10b443149fd94262372465c8df084e2352431c8cb1d062332382c0911d6a27f4382811110c63e5c2ff4fb191e2236c6ae88fe920f237c47c8e83120d3eb605e82209f2f12243c34f41865a0814197470588de129c2368447088a17944fe8eb5012214a43828d5700c601a41e8470590c6176c23f87051dd2072c7cb47058e0a3d043c54f9f9d0e0bb40b7814e9f2f07746a4470583ba1c1480d4863921223ec47083dd10c53e4605081549eeb0a943644f3f9d4e0bb2799cea71afd3c6e24587da9d4f0aac156802c9d0f053c0a980db0339362e5568273114128fe4b0894712f628e62618d52944f095c1104a258bde3a1a048c09113f72f144f7c94909b520ce556842b148113661bd847b867a0fa21c7c1fb1b39024604884d91e3620cc792838f08f60dd4215842713f511ee1ba837b144e10b44f4438f898a297c1ee838f1eaa0dd41bd848713dd0e3e2628feb1eaa0dec5218a3b087e186423d8587071e3dd2419cf1b012213644198375144a284e2158427142528961ba837b147e10b44f648338c1e280441444098a02165c2b9409194723c6c26c8f25012210241f3842b1449102654184c71fd629fc28285291f22257a048c0910afe102404b84c71b161b544194d8b8e5e20ca51ccf1b09b2024479284c51b1628e452f8feb07ba3d547538a3a9473209c2628ef3085a10ac4f68a410d2e28e2792c5ef0c1e3a1a78dce7509b13bbe1ee8bf69d6b15e47e14ea78a0a14a40dc86c914570a641594a018af22b3226cc4d9100527ae2ed84611b2d25962ed84631b2d20ce29285e50a12141c78d846c89b328044b289eb09b221841bd8a2f10662a641ee8bf71dd62a42500c96509b227f450088618b1621824dac9b51e3224fa500cd5d145d27f62bf8fc293d713644fe837b06ea280453b8a2b13d5280653c8a0094ef0f745bd496589b22a545378a77152e133421f89650536172c27b8ef30c322a3c2c385f516121532733ceed12c929de54a89fd06ea27fc515c569091617ea4fec5ff1f5a11fc2f2846f0a5203ec79944d98c1e15e456684d914e628ac1ba89f913fa29b478b81b9124e255a515c60f0af22b347fc8a72926b3c644ab44d98122362c26c860f0af22b3449a83dd146229dc1ba89eb13fa28ac78b81b9124e24fa4fec5610bf924d63078579159a24d44b489271f3e224249ac57914ee0dd44fe8f17037217fc159829b126927f65fb89fc9b47359c2a849fd94f227f253bc5791ff113663078579159a2a5c2ff8ff906ea404a048c09109b2252605f817705290246158809090cb3c644a4473d8afe3cfa1f3c58b1fa1024610080910e7a2f141ec8bf714be29dc2c5885d0ae20f9c27b85c706920cf423680fb10ca0ada53bc95f14fe0a6c42e850505660f9c0dc833d0a51297e7538a2d8b8a15da39ec201178a1cf40484861899a186239ec3d910c20a6c39e829b0afe0dec80e8f8b0a5521865bd896690bb407480c473d856a0f9c07d83490e79) (ReplayFast.packedGroup 6 0x131430c48c785b2181a45dc3d904e608cc0428e21069e1012455c34f0a391c7617d896c8463070411846f591561bd438e88bc91571bd415282ad0bd21c0c26a860f1fde131c72682ef052a095c13180b9017e06740df8ebd115622ec17d886b115a162c1398cd69177231c21688ba917b053c74380bf02de0a5237acd7f0c1e3fbc49c89f1043a02dc14b8b09003a1b2437a88bd1d7a3d1a49ccf9f0e0635fc015802712ca113249ac60f1c8a35fa419c94913e11c0e3818907088620ca483c9ef097123f6152866713e225240b784bb11c70ffc0a848df96460da475348dd924e1e5a46cc5651fb9234e27d857291a3130478181be8e070a9438148bd93b235fa45cc4811b09224603480c090ff070415948538ab6376a39ac9af135a22ec43f8921088607047e447339272222c7d188d28e5f07043b5472b838235da391c7ed0f021d9c7d187988e23170c10383d08e071b2437ac2d90d2118a607d847f08b112c600e8027056106fe0a781510096046a0bfc4870fad02460488711037e05fa1bfc4830fb502460bf809113de22420dfc2a50d92199c34881bf0cce0a944ff41bf86120c9475886f509b612ea0bfca1d02fe17e40df82a509620dfc0bf85f9037e0a943148a6f14e21c0c6d289c68e07162c49a462986fe02440bf862916b6294a314c37f012205fc5328a770fd50dfe50e817f01220dfc73087fc86ff05fc2fc81bf054a0dfc258c57913f90dfe048817f06fe12c4730842b143112c67308a4a86ff02440bf8e61098a3d542588a1e82ff0dfc4098a1d06fe05fc0488a67150a1204520417f82fe1ccc3c6437f82fe1c0c1bf88f10e6629ca1bfca1d0e060dfc3918a290e5e10ac3148a868e4705fc39987848e072874391837f0e0628c439b862914ee2a62381c37f02fe1ccc3814723943a1c8c39581bf054a3692395c72302fe1ca4307872b14021e3a395ce0f07ba1e02394c2a505ae1232391ca1d06fe0244394872314421cac1ee8e0f0c5229a2391c729098a0dfc21e88530e6a18a46a9872290a71ca4707873987ba1fca39ac43d1aa6290a394c17f01221ccc39c87290bba179c39a89071b2e3c2423f89688e6b13147aa472989021314274817b0e511cce15282d916b11cb60ed85288e533ac405b89f086ff28741bf4711854a15fc4fe455585de199a246c6c905810dfe048837f0aaa06fa1bfc37f16321c441b5857f14050dfe246817f01220dfc2aa88da86ff024424687e7091a0dfc7b189e886ff12341bf817f0e5222f42628eed11451ca60488554891b0fbc048817f091a15561528f34899704340f282c4891b123446788ff11ca23c41a983dd0dce3e9c47e448d89960fbc246873911d512362468e8311a5132e4718f6311990dfe0bf8091143a0dfc26588cf11b62394478835309061b9a265c4cb11b2237426287351eaa237a265c5550e52123447583dd1eba132c6a2472991a60f747078bf711aa132c468455591c63ec4466437f85ae3db2158c11b1e6505fe158855502fe0dfc80e860505b6373c2ee86c91afe14a40d783cd04251c562638f8c86ff024450e837e8b330b6c5b744cb8af217d45648f1709963672258ce8314950dfe80e8f3505320ad415980fb037214a4799804f02a505fe2aa809102fe224480e84c112921b541bf89f10bd20ab425e83e9003e0cf43998f3282ff1ca42aa809110a6166445c852f0bea1c54258817f0b161cb421589b28e5b3c64215893c82ff257c44c872d139e0a6c0bf892690cb26fc2c588648963297c26283dd09623d5450f48b98b32214c39488b9128625e62048a7f12b6272c4a8c58b1e31250e52f84c507ba3fac4dc8eed12851c4658c857f0e223b822ccc5550c1e2802265c0550a0a0e1419d81fb0aa105fe78c8eed1b123a8c0dd859b0b32132c0bf489d8bba3672429c7290aaa024444e89790bea25442588a83139a225c429895c896310f42628d9708fe116425884e88e2b15542fa85050afe2c6438a852492f322744da897915062734429889692f313144bc48b9963215fc7e1837f06d622e24a8ca49138a3ddc4a84a1b85da27fe4f880b702de3ac24f8cdc105d9277e13985b693b300740138a2492f325e477689df0c3125e64bc8ef312e5275e1a78456936b25744bc902512e50de61bc8528906717a42258d7f003a2892399ce170a511ca604885550e661cd44da88330b161ca453b8803145a2242394c0910aaa1ccc50e8735136a20cc50d8f55098222445118729095a2dea419c5550e66287439a89b51dd620ca4daca950c0a17742fa82ed151e0bbc79b48338122275c5488ee911211cd62bc8fa113f91cce39a80910e662274419889109823d5426089d91dda259a419c89d012227c44ff858b136a29dc41949ff913a29c4517843d099a354a4f8ca1b14aa29dc52249d794e228bc7778a90913b40742bc89fd0a4e0a647c547338122275c399889d11221304733489d913a275c54a82730122294c80e8a6f087a08b411781b9010a14a41a78e9102a51cce0488a530e6615e43148fc31f8227fa45cc0bb017a0c4c4f8437f8afe3f0c1bf8eb48e5310f43944833926a271a39ac5550c1e15fc5664555943a02440df88b91122130439a8a4d203a20cc7aa861d1fd60bbc555861905da161c58485e90bba15547c184bc949b2a5c7aa8a988e6b02440df88910982)) (q (ReplayFast.packedGroup 6 0x1bd601188010ba702443078acd0b0a286c1edc1930b31008e1ed87350ba6279c4818a850046362c45080911afe087437a818b02a2021411745d390fe008c432860f0af6398c481808511363c0447d40238af602442e980231afd21fe43f8903150e27446e5487f81220bb413086f509a612ec43ac3d9168921962bd8b35080d174e2e982ed1b26134c70347379e96108425946298bea3eba1edc9030e6a0f6a2cdc565072213e479044b3893a13d21edc60f1fde2b341ed84b30bea166c4bc895d15063c7c53e459b939e273411689ca8967183c56683db1fde1cdc259889712ba2a0c17d8e1e8967183c7f78acd07b61cdc31484b30b363e8c78c858b1131166e43a895f0382162c2cd44b390ca229c21d84b290cb183c7f787370876183c7f7845901f6374c4a888f88e6f273c4e6858b11a518a63078acd1fde18a237ac0911afe364c37a462987b6292c4328a4887b7259404888fd13e2062c0df42c986ae156c75b422d8b12234a048c22d0c5208b4164809107b62a8c2448091059208b41ed85ff15451ca614d88db0bfd0f6e73a8091045a0b241ed87290bd2241c53d84c51d0628dc7fa8f5515491ca6116887e89b3237c236422d917a08b415284d9201a23fa26cc8bd045a17a439484d908fe11a41a7873720021db226cc5ff09b11cde11682a5117a1e1a394c8eb0e6e22f449e8729111e225421e8fde8e531ca444048eb89f622f411682a50532239449e8e3f11e122f616488bd11d6122441448eb8bfe23aa49fc5c9114123ae49f88bd05922284475822d0bd2172249fc8bd045a0a9416485ff121123ae45e822d054a0f6c39b848f096b12d4475493d927a08b246dc47f18c211aa45ece7509b30b2426c84fb045a22f443d893d1f02226a45ec4d907b613ec11682990bd23ffa26cc22d054a24fa116c4d9045a22f4048900e917b08b43b6894b09b2236c45e85fe92af17942228da292ab142c5b4494b845a0b247df84d8928715ec4f0490396ee2df2394c1c10e51236e39b83db045a23da281c50d0a051cde2ff83da89b3136439b8f9711b5136626c8737045a236c47bc4850fed23d61b4846c91b717fc39bc22d0592240c11682c907b60444162873712ca23da45ec47f03820ae4710866d81f608c2116ce75045917260e082b9056603ec2e388ab08d908c61a7846e845b0b2433688bd127e08c427d822d03823e0443d4231914223d44bd422d927e12ac1ed85f1059213ec7378573045a249c43d422d846208b42e4829b0b6228fc7f988da927f0b243c848bd87b60b2433689fb11362a1447d81c112c213ec45e466d89b219b247bc1d90392227c6a4846d08d60d94253489f83920764016466d9cea0f6e16480910cda2a3452e8aa3113e17a414c85d50bce0aac47b8a7b087a297c1ed893891ef2a8c25c84bd09823fac7aa8619153e2a942c38ff31f063df244fc66d10ff0b240488fbb151919b6164887f113e19b47fe890290ff21fc164877690ff23dc3368fbb053217a443f82c9121213ec4838e3f11f524f62f48906918b15ec205466d8cda2314480c2a512012316164893d127e25ec4628960927f24f43e982fb0c3a1314406493d854a27c44a484bb07b22d1441449018d9235e247bc2c9100123be72f842e91b7242c7d1897c91773e8c4a34893887613ec36b47299c42115415c4703912623bc0e0892712a919b616488168963161430a42c989620b24314c091101d12c625882c91025166e45d8dc289670b6416186290c0d12c625882c909661ca448084fb087e13346a98fe311b512ce16484b111ee1ca43078fef12020b7c09d831709f610fc2668b7d0b961c0c30c84b305420a6c2cd866c920313ec478889512ae070414d85cb117a10ec52247298e5223de1648901096213ec4a188f7112a3d8443b48f7859212c448088f709f6250c4a581c1127a249c6ae893e9297252c4784965804e35fa4a5cf611151250e4e388c31f0224a249ec8f11f46255a480c2a511ee27fc33348f7859212c43078fef0f92234c2c589671ec229c2442c47f1b2d22067d1894a8e073d5448044b18bda024438187291d7e12c448385850bd21cd66c882ed1afe0c2418386f5804603022b7c3ff1ca90b2604886f51036024437a8885098e201452f86190ade0b2237ac6f51102221439a48bd85361b5c21c88f28e6b1cd447b8d430592171c11887728e6b13ec45e84c71eaa1cd444c8fa312bd23de4ae8fa3112d12c648385e91afe110c3078fef096123d60e088f691031bd44408885098e1e344628feb1dd623d2462c4fb117b0b2452f48858dea220448385e90886112c6bf8023003a0bb41838309023627d2440c7290de91cd616d82911f720caa391c4811f0d1bd604887030dea1c8c39a880512ca1fb239ac9db136e3a0c4e4472381221bd445e8735110a1c8c2628e831dda13147268d430c320bbc58482c90b0e13dc27c82ed12e617742a642c99c9a39b444082c8910b24f44628e831109231674188c5038239341778a2b05d924f626289bb09f610fc30e85cb11030bbc14c82ec8e6b22f437a8703127a23044d989cd1102070426384fb1fd635dc4e589bf084e1a5c39a48bd928622f24b2c4c51d063bb43d24943898a155430e48bd917a1c0c49ec4c71dda1e7245ec93d0dea1f0c4a187c5022222f24a1c4811fd924f638187c69273) (ReplayFast.packedGroup 6 0x10c2522c05503cd290616c81db147f22741604a398bca3b3425e4a378c1a2b32518c16f145f037c0cc49fb9b960bbc4fd4a2b9a9211a2514ceeb05b61a141074a2580aa2382511c5390a6633ba510c2ed0baa3afc2c182948d07035c3414a1f80b6396250dc0d704f210c435e86948ddb0fc402046e389c6057c75943a5866a0e9436cc45506b5145600c86e31df21b7450d847f00321b64371829b09361ba421d82b308ae172c1a781b909ee145429486ec943711fc2ff86f89433033c0374071943201c236ac4c70da901c637584c700e1286673a86ea940703340c08e2300dd28061ba8f0893ff0a742e549fd8be217ac23182c493f709ac19549f58af20dd475749ef849e37b24f4c5811e5d27862bf8d5893b305dc572408d819202320e7c581039d273e02e8df4939b057459749cb876e00dc0374047808e366a4e3c28903a6085a4e2cb6109e926fe0298d83022d26ee0eb8f16936f011403e49b580a60e1218fc273063d26ce12e8e38935f02fc2d342838506167c2e049818bb6177407c49798af23a0247dc5790bde23ec4b9c1d71b5e149a4b4c0d901412596283836d0a4925860c98b6e92bb11fc27a48fb8af223ec2e1494b8a8a17aa49fc19302a923ee79288fa927b0bd43c94833870220ca492c0b91eb1247e029811a90cb0794432490f9c761932485c3eb016524261bd840a920f0db4222846c920715e429348ff911e170247ec17705d923ee12b822291f300f456d48eb83520892471c2a50585238619e802c91bf2bdc05948db899a131c53948d9816e1372466c2f5063923262258a3890cb355c44a88c88e031c0443248c9820e0b0a45ec2f5121d22ee019806e915f122478d48a1875a0f0c5d5489b8a4e179c2838509058a2266083802c912b0a9c154802c90670db4419488f817216aa446cb8d08f22f22442c26703ed20ce08888328adf15bc7434865931a0c0449848339d520b14153802c8917122c3e947359a9200b4084846a8e67026c203471b898e1334401417f890205fa382c98106022492380c2fb05ea247a37ac0f101e617aa2b7c171029d0c1e1838af4891712143e24059804611fc3998058843b3d343fe4059804611fc04880591fe613d42ea818a80b3008c23f809100b215bc10e8da7004601642b78705012211fc10e848a8adf01642b780228917122c3f187e10dea1dfa37fc4850ed115be242856e8deb158c7ee456f9d261ffa14cc48509161f5a02cc02300b21bd423f809109da252426e860f13e217a414c85d5097a1bfc2b786148deb008c23f8091110a17740c584f4843b371c10e44d98bd211a202cc02308fe016225ac80109061f9202cc09109ea0a9425a40238bfe016404880230dea13640c984f50122125c24c88290fca1ddc0e08e2106aa1fca26cc0910e66126424b871b0e6a0a6463084d88deb0164399809100461bd438047339b2a0242380c4990f2101662ff8058855705ec27a421d86de06cc237844509ea052c1f6840480b31bd401185f100b208747f9888d0bd21774155846b08d2043c1a78d9703ce0b7464f870110ca3c9c67984bd0e6622840e089088e670f7447d90011135087630780230be2016410e84b10e6620cc44a8091111e13ca419c8331789223e25a87338bd211a40d98b2306d21c6c75344b58122062e0c589f0843b016401185f10122183c5668585111a17a423483fb09da252456b40598122008c24c86f5113217a402c846d069e1e4425a8e21127d016602c889905561bd4011809109320b7424b85f1043a3fcc08781e70e6638a458490050441016644c82ab0bd21bd4011809109320b742f8821d1fe6125c44b8eb103160c4c12d8265111e043c714805891330bb401185f1043a3fcc4ff421d804617c430784b11132008c0488499092e087438d84d88e670544399829491331bd404880230932087414c80fb056a1e42447c88f02a5225e05c80b7062522564a484dc911f394c236488d812227c44a48881831613c210ec60f0122008c2f886150b0a125c04886c91afe364c00e821d16120a5c7a34865911a0704470473786760e6a26cc5e909b11cae10a8e2b041d1c0e2ad8aaa8deb1c1401143db85aa2dba011c5ff00450c3e44f82c08047008c1ed830f0baa3fcc15286f50e061cdc80484fb0e5610f443286d710f51cae44d872b14512196373835911750c3e01183db0baa183c18784b08e6f23844848c2711f51cce05c80a0861f175414c85e90122183c18781930c2a1ccc41484fb1efe2032399c8e309790c3e15282990dfe0c3c39984fb150a25ec7b089e68e673dfc7fd430f854a0ab42ea85e9012204ec30782df097212f426983e502523fa405e8ea705ba06fc017809709d630341fd8c4b18da339c56d830f1c151bfe46489091216254445744b583821dda1edc4b50122183c566858507b612d43078acd0b0a0a9415681bf0122062c5f88fe88deb0a9415685e90dfe12f225ac73301220a942ee8faf096a10ec37a47338baa02447f982a5053221943998895111e1cdc4404895887a13ec2e5488f91261e72440c8f91e522332432c5d501223fcc15285dd10ca1da243fc5891ead21966cb849d0f0621fc46c886490ff3e8c49948659f46254a399c60f159a17742f484b9097a0ffc55c81508deb115c1ab87328ba7130427640238046174c37a8f870fe5))) (q (q (ReplayFast.packedGroup 6 0x2f92767c1731d9e2f4c5f2806d1b7e2fba767c17302ee3f645e9427d849e09f2598cbed014e033c5988e2d17c60f141d88d8397d22cf45f2498782e6261c5e9427782ee05c413b406d9b0605bc0368bd69b0709e43608d8284ef09dc5eb4d8396fe2f8412a827717ae05c45ea8beb083e3b3c01a8bd903f2360c0678bdc9d9f05c45f5841f04aa01740ab8deb019e029e7408bdc80db09e40bb8beb083e2f540ab8b7f019a029c0368bec84ef3a0413b4987909e2f5213bc0bf17ba2dfc5f08319049a03344c38bd904ee3b361148ece9d0307fc5ef427d8b6209f26c1c08102ae3a0474440a788f23b345f2406d817e2dfc0538255049e2f845ee81af02e605dc5e98beb03f22f6401a806d0c721afc0fb84790a5e11cc5f28be9167a2f8c6c183bd0b5e15aa766c0811d1211cc01b8ec797d22cf45f14b8183de001c5c04eb581a2287a748c547073d3a0601a8e8085ef10ac0c382f706351a26007827984062f7a007c2790d1209e406f8263001e05e45e94c578b6a2922007c00f17d2315c7ec400f84f22fb400786899d222f9213cc2790d0e2fa40248bed01be01f41e4800f17c909e65f68bdb17de2f8c75a827917d20ee4347868884f32fbc75a8be317da2f6c13c83b50d1109e65f680df1c560f2c13c8be49d6b2fb42d88e6a8d132f646c186889d5f3f542b64ea9866e1bb2748c0df00c6098c060817902e22f4c5f5847317d20f2c6b6801f1acd3a1e19189a08cbf104432f4e8197be07ec5ec4e6d8d1e2f62733c06301c20302700c15d049a07ba1fdc0a9015e103c206841108262f945f38beb17de29544d983fb17b90cfe19f8e0098af018c06f817109d6297c62b8be517da2ff413c4c5787960e7477584a6969714d45f64b1588262fba13cc00f17d21a1c5f1833517de09e42d78bdd040e2c52007c0df1696018c207806118ae003c00a8e671cda14d45ed82670182055c0b8816f17d62f842708abf1cd539b606f8063081e11d42388bd317d605b476389b315e62f541338bdd17c2058c5ed80d71dc9315e62b8e6797de09e47354c5781be2d2c2078c57072614d423a8bdb17a6099c0bc4c5781be2d2c031840f1c221adc7338bdd18ae3982735cbdd1ccf082c5ef4e6181ae16d421a4c5789c22fac0b88bfc96970ebc1d583a316fe2fa43438be28b4b098c2d283e90056089c8058220962b14c45f18d83074e37fc7ea856a93df0bac62b46c181022f52347c20917bd1a0e001800d16290fee297817100d2151c5ed8bed0496098c06080df16fe0f0c3418be707f61a2a341c083081a380a1fdc0df08360fec1eb459d881a1a2c5f344c987de3e0a1fdc33b07d22b4456783fa802300445e9412982522f4a13cc68313de14c41d6824f0b66035c207806104f20e4c3558e110d7e1b0435b856b0b3a10d45a584c91c2509e600785b3049e035c1d6840f00c209e435b8e13086a132626482fd0c3909e600a85b3049e035c3418279045214c471281ed16122f6a341c3ad081e1a3c34a8e110d7a37fc341833306720fbc1f48be6930f07ec5ef492d8af63ac248bc91712560c044c3491785f60bd448b4919925a0bec17a89189cbf2b7c10b492992520c044c24e598ed21d0c080875c9cab0fdc1f88be6956703445598a48947b28f454f4e45881e139c1d584349c7f03a44e746c7818a1b1a524c3f1149138ee72f8430927b24f43ca4e2785ea0bec48a48bd85f622f2707c0e11beb012403e4ded875e0e8c5e04dd38522085a6e0c1db1f7936be24b84f49adf125c6b74da7892e11aa172c13105c9364e16c8e94804b0ec40124c658b4e153a576cc6515d9364610185509b1717747134d8397b2145c5f14d73860218726acc13f0305352e23383889a8b36841c54b738afe2dca679c02b00520aba673c57d1599335e22484bc85430a8407e82b4993f162c6104c6d81be38aa631c7790f3604043a346138c26170a630c5c7056531360c984ee9897092c0f649cb81a2272a621c3f31dbd30ae3f185630fb930a62ae881c984b1e440e0881e9847123c40845bb936616ea1d2c03f07493086180861a981b32f462682cd19c1300616a8fca97eb0b6c5a44349869212dc1f64ad3803a2b4a293c1d70b02149a5f8c37b08d121fe2af887e96f717bc30a84010b02394a5b4c16102b2059462149bb89ca061213bc277072d25a6021896889fb237c19e80b286a3014c23441c78b0226ea004c22b002a0024340863f0c5a02340e384fd06a214625aec57f0a592d0e07984b89313336c29a8cb0925b2624180892c966b03140374b2f82ba03543284b1984c6089a57bc4991b2d2bd657a8141027a300257acbf50286318a576caed17c92bbe610813f18512bb6615813f18452b966168bed027e309256dc1430282319a56cc02702292ae60768134952b12ac76c4a9182b6280a13bcb5d04ed2a3e16b8d60950f021c3bb4a7d803629f2542c17516a12a066f986ca94a714d41d68a5294fb00a41c34a7b805600a4157833e94ef056c577812494e732d41668cda8d471a8c3224a6f898e1e1a534c0d515b1299e743816d029d2996022811a94bf037c0ce4a5d96a204ac05b801b00f929561a1839e8d1314cc77186890d3215aa529cb430726003c00a8592949b0eac5764a39947212f423d8528949715e46b942d380ba017c1694307860e37dc1954a49881a) (ReplayFast.packedGroup 6 0x39545e98fd900062f94207813317c207d45ee82cb0042003c2d180c11caa2f4c0b0808100ba029c0738e771bbe0c5416f813909562362099c1f517ba07ac5ed8e5517a60b3409941f583ea2fbc0f58bdb1caa2f4c0b0808100062f9405380e703d2103c5ef8479139e2fac1668e8717c104ce16585a3004e0c146d98132860b000c2078be4859707d41318bee83eb07a40018be5083a07ac5ed8e5517a60584040805d014e395c6e281f517ba39b42e78b8116fd07d672a8bd303d62f6c5ef800317ca10740b080a70102017472b8dc50a7208147718bd883d7009c0f581f50b462f7412cc25903ed07d60f581f51caa2f4c0b0808100062f9405382cb17de2f7c1018bed16fe14c431742cb83d6009c44241f580062f94013841d110a2fba0f5c1eb17d904ce0018be51caa2f4c040816101ce029c23a8be908f22fac02e8e57073239dc6ef89cd060a04cc5eb83170276108a0f5c00317ca103c0f4852f1caa2f4c0b0808100062f940538bdf040618bc5bf40039caa2f4c02e80a700060b2c0f5830b17b6151c5f78bed17aa02040b081e91cae37cc0fa8be11d022f7417d827c83eb39545e9805d03d62b3c56882cb06162f6c5ea8161014e02040f48e771bbe07d4073802900360084007831505be3a9c702844b1af613746b4430b9caa2f4c7708e5517a6000c1668be1014e0b2c29781eb04c2003c5ef83c517ba0c8c18581e917aa02042c981a313de2f621e2c3c516fe07ac165852f014e00a42d18d6707421a0c70143c584f20b2c0f58e5517a61a245eb815b03d214bc5ef820b04122f745ec86c11e1907ae0f58b7f000639545e983c517c20b3413cc27917b50f160f58b7f0042003c1e280c104d22c521e2c07b0b3907ae03580031caa2f4c010841308220fec5f78beb03d62f6c16683c517c22f7c74380e4878b000c72a8bd30042003c1668e0717c10b2e014839e815318dc71640038052359c1d08e671ad618dc1658b7f01522f6c0018bdd0b4638b2001c00303d7104c55840a985962dfc7338d6b0c6e19846e283a1014e28640f58bdd0152000a165ce670cc61af41d0868907920f2c5eb8be317d2139c1e28a7717ba000c1658b1483d70e8405381eb00dd286650c81eb800e07aa733ce5517a6399c770c16117a9399e72a8bd301ce0492001c2571caa2f4c05380e70042003c0608e670186038c5bf8bd702b604944e78d6b000618dc0378ed787862fb2766ce8117b52ac65588bee9cdb168c29c8f0d1cd93b1e5f3852f14a93a462998bec9cab003c5a8422785da089a702c5410a9217aa6d9c2df044d2ac60148e90814f2ac46d98bef049e029a6b4cbeb1ad22f9a6d9c249004e089c1248021156200a400d802715a22b3c7538db303ee252e29f894a9b672ac41248027001e03dc2258bd303ee151c5f2847909ba2faa558c2490042009c0078bdb04a6092c5f78bdd044209fc2d34a778dda2f944c3c47517a611c45428bea8ddb0e8427381e917da16d42648436878b07a45f38e55081a10ba165c00f04ba399a0f8c3cb03e214bc1ce41f18496068c0f686810cfa1a2c59e8d6717ce2f8c19986ed17d905ae066806e80db2fb46b3834306762f8c2028e55076a1f52007c06d16fe003c1d082cb02d62f92036c00f05962f941e083b71d8d003e0f4800f08222fac0368ecd16fd01b6007840d17ce0b2c5f2806d17d2061e1e5868a80db01b45ed800f08222fac0bb8be102ea2f4c166817117ae38140f484e7130e29da007c00f17c205cc0bb8bd317d6061c2398be8830f0f145bf82cb17ca0f2c0b5c0b71561003e0f4816b078a2dfc360800f17ae01b45ed805f02ae0944188867703e22f4c0ba8beb09ca261c0c34b3187962ac66b3801f00f9261e18c8e6a83e301b45ed81e90d82055c12881f0878b1b040078bd703d205ac0368bdb02ae3b347018beb04a2092c2728e2d0c6e19dc18d818684ef1af4217400f83d205ac0368bdb02ae003c0b78b7f17aa2f8404082511c0507a606880d504ed05ae29782cb17ca05ac5bf868917ae07a41e483cb17da2f8c5f484e716620b2c5f28a5500da2f6c02f8157017e2f9c72a8337085e1adc359869f03de1bb41258bd917ba06a411a822083d30b2c6e8416b8a5e0b2c5f2815703d205ac1cd8db306762f9c5f18083156107a60368bdb04a207a45f083c5130d05ae2978ee117d22fb40b580031dad3b861658be502ae0f1c5f18037143e2cc60418b30956300dc50f42cb80da2f6c7708bd302e62f84128816d17ae03545588b7f075e103c310853917de3b845e9816d17ae03545ea808102ae01b45ed805f02e62f84128817517d62ac45bf83af0cbe16b41654ab19dc22f4c52e840f1dc22f4c5ea808102ae01b45ed805f02da2f5c06a817317c209447098e1102ea2fac558847117d13b86207806d17b6055c7708bd701aa11e45f5817717c22f547028251059a02044e74ab187420f345f68ab117c53b860b88fd89ba30e745f243c59ba238b20b5c06d17b63b345f583c51c5a37940b58be102e611cc5e94ed780da2f6c02f81570d8237aa767ce47044d3b360368bdb02ae05d40bb8bd3024304845f04b3194aa2f9a036c06d014d168e06980cf04ef2f5c3448b7e80db02fc5ef820316fe2cc431c8df31d9e2f840368bd302da2f5c76685a280db2f7c101827717d601b45f784791b7e)) (q (ReplayFast.packedGroup 6 0x179c2a64aff880e1cfc2014adb84be1d02460c4971ce611bc22381149163230441b813111611a36046868d1c292b4656d8c05027a2fea567c4c11dd92aee0988e4083c7078c292411d8052007c08e41e396d6078c29641b183620abc7024ab78fea04043c24ab390021d6c0808790956303e44aa47578eae204a557c8150fa205f43ac4aab83722a9a54ec5dd0baa178c2f48ece950303d47194a778bce17742f185e91c8e397458c854c939f05644e743fb806e0fea538c0d51c8929b61d68dec94a70f9466b4707819e38b202cc50f00b1008e28780228ba31054383430b8ba20c2a527c57b0805287e0188b3486f3052c1bc404780c6011a50cc0c91bf9285e152848c9423033c59944b5853212d20fac33b03e927e626389f8941f1a2c2034a0d9cbe0852505c0db167527be0288d9a939f031c6ac49cd809e0cf41fe8386811303246fc8088861717642f385df0615261e087810912a925662428d848eaf1d5c3e7492d8ab2283248dc57d163d2436376809091ef3af42ed8da091230a3c0c78330910b131c6b947338bea3c5c0fd8ee68e1f0f5c55d83d481ef03bc07b846a8e07295c60f46f38d1612ba1c7c5f50a0a3c5c1c78da28ddb160c75f46818bde3bf2316c4991b9d188e1bd8ac88b770e4468f41c587060e24027840680bf017c55585971559017e2c58591155100260d1805f045600ec03f8681001218fc316862305c20a840e24233810e08ca1bfc5bb0b8505fe0bf837f0fed1b36233862e8d83014c6a546bb84ca07da351c2d705821774303468f89822f12344c40f08611a0e01e835b0d46022a142c285065d198e14783308cc3056c0c1465f8b721852317c05310aa0e22310cb1b1acd173e00e8027022d168e05c8afe8b3b0afc70b45938c5217d476e8e291b3a2bdc16c8151023114e63aa87fb02021e2a211c0db01450d7e28b80731e0a0d7a1fdc3bb0dc6388c0b543c594d2373455e43b1882e386a1ccc1510096053a1cbc051009a054a1bec57d14b50de606d83238096027a185cb1b07350aee2f98d9d057617aa006c00d1a520c2c2b3856115390c2e6948aa50a1e34a438143058afa24b217bc10d000d0b7e2be8f72859b14a42f382c485970df423642b78a0a0de213cc0dd0429098e2c1824684bf00a400f811484a3308c52741ed898e29b20f5c4c714e107a623684a283c3078440b84811001078624488f683bf0a740e08b531e02050415b41a78552041c0f0412986de11ba090c2d108e6187205ac4b9016323f426d40af82ee136a056c1df02260b12053c5830e6500861348e3c802b24f417d83010f5500460228b0e801f0354583400d9416283c5088a168007000c5ed8e81001a004400a400397be000c1288be104a62fbc007824b17ba39545e9800d16fe00445eb80b1015a030c0108bd9006a0e5c31b863b0cee1af45f683c31d0e2fac5ea84e50d9a256417b8ede8043000c125820517b9004600780e317ba39545e9801117ca261c23c8be908362faa008c003049e2fbc1258dbf17b5000e00780b500060fec0068011002b03940074011800602bc72a8bd3001e030c0068b7f08262fbc208801117d62f6c5ef8e87024100462078be5001a2dfc2098bef0a8e029a003c2a50589000e008800717b61b0400a8bdd001e030c0068b7f00b637ac0178037006a000c5f140078d82004400780c3001a2dfc02d81ef1c2637ac3188e25000e38b40f683a1072214bc6e840159caa2f4c00780e317ae056c061800d16fe016c0f78deb0c6200dc716801517c60ebc6c1400397b2069c00780b9016a00345bf800303ee14bc01688e106762f9c5f2890d17d900561e08e2c801f003c008ce551dc22f4a007c01103d22f9400a812917b6092c0068b7f0b46003c5f18037076e287c34180831d8d003e00881e917ca01a400a812917b6092c0068b7f0b46016c007833b0042384c0418be70182098c5f781eb0a5e1a0c0f8c3a10d1507ae0948bdb1d221bca010c1e917ca359c0068b7f002a0e84010401188222fac00a812917b6092c2d1800d16fe39540088be103d22f94034841315e62fba0f4c01502522f6c125800d16fe168c1d7840f16961882094c25f00ce003c06040ab806e0edc559401597ba2fb47668015001e14cc29a8bef17ca01b612e8890802b00345bf806d00ca019c0348bd303d22f6c5f283b101561c3c1668be117be08145ec803500de18c400a812917dd02ae5ef806d015601a4033854f17ca01945e981299d0e3f62055c00d16fe019c5ed806503d22f84128801080db003c6fb400d9cd609e4001800f0252092c2d18bed0d122f5c0ad800d17ca103c529400d83d600345f48bdf041207c45ec400d801a1a245eb815b0496017c5f685b50b46018c1df865f17d601b403d80ab082610345f78be715e61bb45f08a810d7502ae125805f123500361258bed010602ac0068be706860b2c5f483bf1cc21adc7128ab703d90b2e041818717cd07ae360868917ae056c347868917ae139c5f484df0b462fb45ec81a303d62f9459e83cb1ace12840fac34508d907ae20785351dc904ce20783a3155d029e7408bdd073e0cec5f1803706862f9c0538be907822acc2da8bec814f2cf476b8be314aa00dc5f38bed1d022f742da8ab2802b378435285cf002a37fa010c5a3132900465e981670021000e5ea800317ca) (q (ReplayFast.packedGroup 6 0x44448386dd08d6111c5f6486f88fe36521c0c29914f221bc4908e4507010ba609882e8870329e4437888b0532399c49085ff08fe142453c886f07021e3446a88cf8ba63d521c0c29914f221bc490836d07021414467488b9cce17fc62b8a790372222a62bca79053221bc49085051ef20e041b68c5f119f315c394486f91f621ba445c927119d21be72b85ff08fe21bc53c8797110f38f43e0486f90de29e42fc8901024121be53c87dd14f2399c14c85f902423fd43bf8fa310de221c4454e6794f21e5a0a4c17b01f6052272fceed05f6138c18e4e57915e17fa72ac583163d315e2ed8c569c8b2d745808da517730db41538a4e804b00941d683b5177138f617d8d209c7324ac4238d9912c525661a789589c6f26bc18a4be983b62fa2719c11900050a6614c85fe93473a644d14e258326024270dc9550a99385e03d870e9987330c3f14e1584ba0852707c36b202d381e37a81169c0b013402881549b471414773833b1b45380e1ba84970a112d760ed82cc8a131424701846892cb15fc5c48b5d02122592701c445088e072a6fec2871c31072e0ee81cb005937e66bd83ce9ba3385c48f85288a1314a42f28468859b14a416685070a12293a6cdcb6108d525964b285ef0a4a17942ef85d91b3533d638d8cf49383122424289c09b931d540be881097e30dec6e48bf083c73fc42bd8dd103c537de3a987ed010e1dba6f6c7ef1aee20826f5c4850ff537867f8857b1cf937462c38eca946728cc54d4dcd8d520842247c80f091e1fe239ac3650e69371630e8e4d14d71334535418983123ac26dfcec9038239626d9c0b709b536b62f8860d088617aa4e9c37707ae011423746138c2617024e4ced307a124e64e989391391184e6d68613129534ae2bd81e2949f044c69541c58af60714527435186a211aa6d4c57b09da0dfe1bf84f49b3727bc2364d8389ba13c26b9c4850f0535ae5b184f49ad30f641464d5984ba03026abca5507a1352e24488149a930d947394d2b821600b2694c4850ff1349621f84cd1d812d560ca86628fb30a9416a811e8dd704843f2430182de36a40cc41218f2e048418087ad12fe2aec3ec430196aa1d2a090c7970bfe1bac15183010241348618e817b09dd2d565aa85ff09121f6a5aacb55138b064c4e249f9899a27e25aac79719ae22f4690830d0fba17fc23f889f05ba2d5448d877f1f461d9244fc111113d13be4d384ee9a4312d42ff4c2b813605424bfc3010d1e1872490cc2b0bf9227e44f846a917b22f449088bd060225fa56dcadb07d1343e7238224911315f478e486f90de222422187289a13246c04848cf9cea233a66bc7e30fba3a4c3f240f981f20b2c0164cc98326053a637c1930222053a5bacb7517fd317e24488ce98af2f6c0f98da298a3084c628820e98a7084c707820e98a3038403e4bdd99e61882162c5cf058929ce539874a803300645ee4bfd80322ff25ebc01917ad2f5600c8bd49563006455849ef803227ba44fc019113d073e00c81ce930f00644c3437f80320dfa354c0190d51313e00c8e3696cf00645b3495580322552142c01905090cfe00c833e944b00645124021803200825b5c01916d528ae00c8a2a860f006418349b3803226ca44dc0191135238600c88e090cb0064432473580321cd244ac019112920ce00c8832988f00647534c4180323cfa5c5c01917152dce00c8b72987f00647524c23803237da606c0191c712fee00c8e0684ff006413f4b3f80322cfa5b1c01916c52b0600c8ac095e700645794bed8032355a060c019018100b600c802c97b700646a44b5f8e62008a539c1010efd284e3768058931f11fc7c349898be62bf244cc5ed1a9d21fe14380648e2f17cc6a747099a4a34842568c6e861f006418746eb890a263a038c36908d1018e00c810d1131006600c806305b6284c0388063093a1baa37cc50110fd1bae6b080628dd30cd41ad45158a2a0b0a370c57b163d01a608880688dbb04445af85158bd211aa131c0ed095604d2034cb5f0bd211b200cc0190a2a0b64031c6f916c201a403183d5142502f6088846e81772f6c62940658136098a00cca1301761ba400c849700ca1b7200cc6eb003239d437c40bb80322d6c37c40658dc202f405d82fb0626019236ac11100cf11b42f482c280cb01940338c4708ea3372033c06900ce019438440198032182c36a86ea803302f405d831300321b82384ca73189d0066034806700321c2417d8bed1b3a17d44c4871697df15f47314bed80ce01946064bc997b63142130c261153929b66648a6d17912e262bf8b8886e30dc480b4b578bb6126c5ab4beb965a12be2578df096db407c5518b6d155923c626384cd11e1221e6ae888697d315fc78b4be786760f246b34be59a460e8c6954be381ae035463e4be18afa170a5efc49708dd2f766a4846c97b72f6c23c84731a112f6e68584751a1d2f661ca8fda97af18342f58bd5889611240164ab18bca2ac25e9c4f502e213b25d2c5af0b662e92446c88d17a12e065c0815902c231025c0cc5f187d2dfe24287fe9697035c1da8c56931702044c540cf819e016c127841d1bd52cd667e8a2319792cce3ac81010f1d2c663cd84850f512bfe45787e483c7170c20380dd15fd073e2c081e3039e3a9258ac2d512c1227e2f48445088e227c5af4b0f88e211cc6274b078bba) (ReplayFast.packedGroup 6 0x156469443dd9dda1f32190c43d1aa50b16162861c84a3005c12885fe858b245c2ac891884e3005c13882858af23f1a138c5ff08fe005c1388285058a15643e58d2105f610244b642c588fe3b0c71e87cc850b09c42ff847f052217042c38a2d09d909c6090818f0bfe11fc13883750a1109c62ff8017031e09c476182850ab20b145fb8feb0b2e0f642608f19051a24e2142c7cd05f6372418e4271802e17fc0908ec3050a063c1388559062b1e2462b881a84e33b0c138831389122a22138c28504e21e2a17ec88f10b109461288559091d0b16162871d13b50b1671c8a8b1cbe276a142c3db05aa30040b7826500f60662132c2910467085c10a8adf04ca0caa00bc121002e0a14162849704650b3e4f885e91a92311a162c017050a17fc23f889f02420a142ff801713ea0b14048847f1f2e0b3c7288aa701f636ac235843913fe144c48b8dc4859f1edc1678fa30ec10b1609082850bfe11fc14c80170122051416980fb1f2e394416242d388de394c0a942c59f2e27d43db82c508720b3c49385130dad0b3e2448914858b1ca42e4875e8543044436a82c3052b0ddc1b288948377078c0ec81c903750a1600b818f0bfe11fc119c2831ad5078e16082c7021a22520ddc063112a0b0a0c7c5f903c217fa0a2c0b9016e063c18a828481470d8c1ca83d0810f25542a84017802e3704051808705421d1a051c1450e92021e00b81450146021c09085f90bfe11fc69082fb03c606ec58c41e385f624f2043c0a3028a005c09085f9010e06ec24585fe83770a9439088fd13e1021e0a28233125624bc43884fb03c615cc4918587010e39e42e040a3802e028c152829505422ddc0dd42b39d8a1e6214ac017024205140518a170bfe11fc4e08299052a0bbc30e861b0982161c38d8dab1b720a3439d83651f063b4a14ac667002d028e051829505433e741358fcf1e310a560518145002a06ee6cc879e8147051409080a3002a2562051c29504d60a4c0dd85ff08fe0a6405182a103fe005430e861b0982161c2a78f83051a1c6a150c30d0336005430e8c091902138c09f8e4113090a564e085fe84673a643d541bb925621c449784fb0aee08bc1ec80871286248a0cacb4d0d210526028802c828b051400b4147854e0b120a2c3db180205bc14180ff92020c5200bc121002e1cf47de81b9028a051c07f8149106e17fc7518e5f05f611fc0bd84ef107105267de8a4b0b3e2d3207fc121002e27d439e8fbd037205140a3857901fe170c13585611f3a21b20a3c8a3106a3e6443541458242005c7de81b913ea05144938b5b1081051609080171f7a06e439e89f50af2249c0dc85c304d63cc44398233127503fe4bc8017828e005c07f8837106a17fc23f88a51c7a052207fc12111ae229400b814701fe17fc23f81491b5e2f4c169828313a605ec07d8313118205141b2846507d20a5425e8ea31161052673a88c31d323bb445a84c104020a3447840ff914621ac04385ff08fe03fc6d7814905a5051e00b8121114a17fc0ca8f9681ff39d445440fd94b236e200bc017114a03f407f829b0242051c42885ff056a03ec23f82d31cbe216a0a3cfa3105e17fc72f847f1c7a20c207fc017024222940ca8e750ea103f600b88a511ae048441f8847109620b40e085ff08fe388415c834f01f636e45ef88431d06211200bc147114a235c150829b0a5e16b409083a104e215ac35f85ff056a11fc07d80fd01fe0acc6d582d3002e068c0dd82cf05f6220a169cdab1b5e1084390401785360b4c00b42a1824222940ca81470536235c29785ad074209c42b585ff0d7e0ad423f80fb01fa03fc16982b31b56005c0dd876e802f1fb440d880f0dde201426280170882354a138c29b0566144c118c9650b95051e1ee88a511ae14bc2d68121074208c42b5894110f225b4386870b12561b0c34c82a1010e377c2e38321119a0c740a3826d04e20bf409c84cf0ca1171e0bd817d1b5e258a118c3dd114a048411888710b8e0c841358e7510ee1c847d985c08b8f05ec0be8daf10ed08c645281c10bfe0ae4159847f01f6171c118851c87bb0484452819511ae0f7473a8962832b125c6d78bd30506065406043dd8ebe07041ee8f9912890f760e08291057217fc07d847f1b561e647e78dc307ba1e72452cb5b1242239c3c688a5125a22fc2ff82fb08fe3484472492d89f60a4449649599f9e186a496c5c10b0e15ca490cb5b1fae2d6c49089270f3524860e0892110e5235e09088d70af60dbc4a182990816125c6f883d11af636042218e350096267c26d8b4291af3ed446b879b0bfe11fc6d4892d11cb22fc72f88e4925b235c3cd892711ae1e6c490c29b1241235e4ac88d6924336fc15a48d7824223146f885ff08fe0f5a2b0c5ff090a235c7cd823285330dbc4a18dc71bf1048609085610532281a2b0c569053215840908822853324844968579107a076c48185e50a0e0a645278d9a925b29e4090892d198710243ef4a79877e17fa490ca7912420484503c5f9198524864908a790efd24b6090892d140d248649082991cce1ca42f28c5f924e06e448149219242156453c8299140e24dc62bc29b1d3a259621c8728924329e409087de910f0dec4b243818b0e292a090c381038e0a6453c83810bf224842be8efb02410e0653c83811cae1e5c2ff847f110d23560e88bda9117)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x87425282d70df33a5413242b38056359a10ec2b305aa087438584a50df11c2e15982d51b3a3a5452085dd058206e438546f98df233da309c21d0ffa184c40d470b904e1c2c41046f9802e1be2422c40b07d50ace15985f9096a129400b82d519ed210e6918841876e2f3a41fc38510730cec36248378052007c08b483595e20b1a419c0b9017e0662418c6210aa108d611a8a26905f2e741d18b9a905b09a471b422d845a1f8a012c02514d90c06198830106551f662c28fcd0809196632783a30cb11ca639483c3076a2ea2394cbb1076e33a22dbce2b00fa044c16344479142111a286c4670a130da42db4487890e205a187c2fd061d00260d180091895123666387e2888f2ec41d78cee832b083416b844706560a040ca8222888f083416b8d9d1b7a177424642c98bce0d3215fc5e70a16143415bca4f05850ace159847f151e12d2159c2b30fca0b5415f82b3094a142415b844712020b2238ec565103d0b261648800857f20ac159c2b3057e0b5c74a8a41045b1f7c11687dc857f0afc15942c985923ca43d042c99e52327c3db42bf85ae3bac52082bf05911c362af8818859316843fc85650b1633f215fcf290b8d0ace3f187ff1dd6290441182c9103907ae26681ea83a30dd41598f79057e0742385cb0d10351bfe6788cbf0a6a33f2284c05f0a111be650a8aad16da157c722844715511bbe02986c10052045a361c39d069919464508450887b10f4163451986ae14642e284568c2710ec22b83570fc117f62ab84f91d1d172630686808b8f207437c881885f3110c168c36f067a12f20e8c1d10031048e17c812305a116de17e82c287cb0f9425e45739ebe1f122b5c10f02122daa2b0caa11e3e2a6a289cb330ffd14262d08cf889972f4c0cb41cf8af2132c44d41a7834e073a034c1db00d1141e3a98f4f0f950bf62f482fc89df183c684448b81aa122a242c0d50909138e1758b7280d320cc03444cf80522322175c5071c1d0986175826086bf111447a427b8c2209ec1234035806a0d7a262c0d31c01003e0af800e891f036c5bd448b881e2932242c15f137511be43281e288a333a41d18cee888f0b5428281db0e5a2c0421ec05315e1083616a8e9f02261f641438e5d04190ea66868bb707523412106c11f03a6083403e80b915390dbe1f48bfe831f063c73943298332037c3098214812f025c02b42dd85ba254a189c1d900a60b1a17ec2a7149e0b2c44a42d388fe13d40f042cd8b1627ec2db42319b220f420f2c2d50bd2111c0d9c445061d063e1bb8365149e2f6c6d341218bfa005e0908017031e123c70185ff0bf22c620c7c1e50ac61e8400bc5ff03ca063c17e8121059a063c24b81e50ac6005c118881b1eaa372c26082fb189a1f2a00bc1e5031e158c16981e50ac6063c09082cd002e11440d983290f6e1d4c55d880485a7206c4a887ca859b063c16985fe831f063c2628120831302dc0c4418f831e048416682310626079470185ff08fe071c2fc86ff1b2a122c15586f0862704847018312859b0484166836f1b4a17e42ff847f1c7a122a189c1e50aba37ac2ff42cd86ea35bc73982cd021611145f642dd9d32266a0f2c01706260b72034c11100d211b40f288d48627005c3d38121002e138c237831308a210f2237c1211c06138a228c497113d0dbe2f382a7055230fc39643159c0a09061208de68627005c18981210462133c1ba8b5c8627005c18987a681ef03dc09543138242138c18a8017092e0c4c71e87d08627005c3ac823109c6005c090831503660ca4189891d1a4a257a189c017024208c4271831503660c4a194c4971b72371c5ff836507d10c4e18987bc8367125c16a85f31d7e1f643488585039207645ed81b2862725fc55d880a85bb352c2ff42b785aa17cc3ec8a77023d0ace0f282b68463048424782b30462380c24242b384620acc2b18788856708c400b878e84630b7411885630aba0acc2478121092e274c00b85f91c0623046c6885f12d60d3c1b78e710e5228d421c844314ea28cc7f08d4c85bb08c42b182b3091e048424b89d30bf2380c46087a10e52249c1898bdb03720f240f9821304220b7419484f48463005c24781210566380c11884508883086c5ed42b3856611042ae846f129e14e4738446f8aba1e8c79d87548883005c3ff8017056611444118441104d114600b87a688830a6c22885fe856717fc23781190882071c090873d03ba0294159879b1ce2138c2ff847f091e233c72d42b38202000c73882b289c7005c267cb7f0bfd07760ee82b6888317fc22085631a51123e2478121031e13161ba8b610a11123e2ff82fd062912262bf8bf0890b2d6c3c1446f890a1d32220c017088211bc5ad88ec88df17fc237848510ad11be79d87fe888322b44a98f49109910f63c782318536209c40e84fb04610c562ff80171a950b4e00b82d28627176c2818bda85fb158c244880e85a734a42b18b7e859f0dd439242c586de102a00bc889002d0a6625e84bb0bd223f2138c02900363102128c997129a351c4e1401784a215e400b8fc683db13340f6425184e2094400b812105321c8424b89d317a6365426082cf05890a661388251002e04842ff847f05323b0c17e831302220b4a189c43d062a0c4a21ec5590ee23e8c3c543dd85aa0a82128c271002e09444e285ff08fe13b42608ec307ba) (ReplayFast.packedGroup 6 0x2dc3fe81c903b20adc59581fd1dba2f6c0ed81b900ea0c341ee82c3160e36cc36e8019069e192448b88bd0d86147a0c6c1210dd6003469e818c87bb02dc59581b90be60af423383dd0cca36cc1ce86dd061a192422888bc87bb00a418683151daa386c5ff84db07ba192667080ff19bd0f7641088bc864f1ff40e481d9056e0c9c0e481d917b6076c03a831f0c120f7411643278ffa07240ec82b700ea19241af80a5064d192603a87db08ce19243328839873a1942332c5f5094d192623387fd057a01d40ed81c903b21f6c15b8bdb03720c342f986651042192458d86509043245c48c86c31bb519962f982bf0cc9206e2f48bb908d10c7e00a81210eee1d6c41588170fa605f418f47fd8582178c2f985e90bba343a3edc7c10f2e3edc3ed47f18be60e1c05c8ece8e3b22f466e46c39232156c48b46a388a219766708547875a336a228c919122e156c2284447894e335c1eec071060d0c9e00a830d03362fcc172c3070e950b566e487cc84d320a4406881f184e1fca0c7cdcb0c3a131c54b418d955a39bc552414594a600b207fc6c303d501d616a80751f962dbc0b782910b8209a45f080fe80eb0b540a28b55017a17cc03a8b011d3e0b1c16188e303b2178c2ee889507ba367404e84b106c6294c2028343079e063423f82ef0bfe0b920c6cb5506563d04140818c80eb063c0e98901031e07240e982d500ea363c1954075831e051403a82d505022d540c68f40831f051405e82d50be635e434885e90bc617742f382a7031e0f747038079064e0b5410b432785aa1a442238075864e01d40bb84f102890b963ad880d0f520b943df444785aa05141408b55065a06360c680c087bb2de470c819300ea05dc2784301867a0f3a0a2c2d5028a111c0e988e3031307241124145888e074c16a818905222dbc7e583010122051401085c08313111c0e981c90602018c0ec83dd03122f5436e43dd85aa0c0408883dd1b9e078432e43dd85aa0c0408883dd0d4611fc2518547065605ec177871d03d613a440a471d8c3a1be679b81ec87bb111c1808ac103a60f7422481890dbb136c25c43dd817a0c041ee82d51d2a0784251865c8603111c35182bd03a60b54364830087a708542a483d287cb294480a8a46831311241f2818886130c2433346a3888e074c48086a28d87131c0f6855714d51a8e71784468ccb06942f54663867a29541e7465d89aa33d2284c9ab1d3225f2223c2d5058217746ce82d507131a4409087bf0f52221440b43879c5601f402282c686d7268c4b743158c1a184405984fd10890b9e059865d121e07e41734313895a2f2a106c20d077e199216bc60d1215083633283b307822f020cac02907110436636884a817b043416a80bd10a20b1a086c2d5017a06540868e290cc601f205ec313148202f20f1c177110102f60ca8387017a0c4c10682d7062a12840f181b91d2a0e7422386a283c70b5c0c981e3058217a42f185e7159a054420083ff1dd61b0a18ac50d0da908360ca831305ae08341b58e1903260b1c18a893e86d706540868313041a0b5c70c819306d609040a8436b85ae38640c982c10bc62b341218150841b065418982d7017a128410686d486271c7405eca8f032a02f437c82d506260dac2374313817a0c4c02a81950df20b54271838906760e1c43644e382221422189c1950df20b54163810709c602f416a8313032a1b74348838910721baa37cc0bd032a1f6444584b505aa0c4c41f86f88fb3227c1c140bd832a02f425a86650df317fc3f2466590420ed442043878df206541c3871d0fb20b5c1064387951e1be40ca88fb0cca044436e838708d5199647d86f9096a0e0c33289888df31be40ca871d05ae1b543eccb1509411c760ca84a518de129a37cc195151e0b5416f8d95012223ec2dbc7290dd5065616a8194870f178422280550dc20e1a10ec7e30faa10ac3ed4195843a06542db828f01be0cc2351c7e30fbe2c343ee43078fe2205421487ea841b36746b085dd08ce0b0a0cac21d041a0c1c16082c70bc60a9c0898e63056e06541b48bb91ba616120cac21d032a0c1c16085e908d212642f18e63058e044c2f38691041a085c14885290fb21baa1edc84717450c1e10681c90442089405c80bf060d0ca638e882a83cb13344064195843a06541608691058e0a9c08982b703ca0654160821d0bd211a440d84a683cb119c19d8bb90d461ff20cac21d032a1be425383db18020a44419816f03ca170423585ab057a0ca237cc6f9032b08744358865032a215c0ed800d10862f3c42d873714c51f6642f87d8845b08b43f0486b843a219430481db03b2072443582b7067621b63628cd690d7087443281e508d1215e42b8afe841b083410e4865894e06560ca821c90bf1a2c012485b95fe16842468d38908736e442d88571085216e57f89f909aa34d215bc895056d1fc6213842d0fe1215e457848690a3081c63683308a6b176c1a6453390a214cc29a8cf090a332d42988cbe8f5b1f8c3ef85910f59213669e8a43084e2a623d6c7ad18421e5a423c3af1969151e16b8330843b08742a3884707b60b54425ce29058d211e2a3821d05aa374a410cd2307862ef240dc2d7147d1c2e02983888a8f08742a3820918da2dba2a3c2d503a61c2c547821d0522076c48082150b82151c3fec6c50dd5151e2a3839c8e17)) (q (ReplayFast.packedGroup 6 0x2cc006812100ce0bd4086806914821c0402f8258821b003403a830d02d202cc08685f30706044474f84b085eb17cc7ed8b59023e12c2086c16900ce003436a82bf0582076c08682c90942181c173c5db0bb20d32086c50b1ed60432164c0750242017c380830d1a0e28f479b8508857f17a4164425989521c4c689416980ce0d2c1738f6b04b2198c18f833d00ce0d2c1738f6b04b20f445208585005204ac00686d50be611fc7a1816884b3019c1a582e71ed62904006833d0daa01d412c42a38bba1fc410b425987b20c3415f82a3122e096448c86c306ae16ea15fc8bd061a123415f82f51b86341c1ac89ec85cf003419e834b00ea019c17382bd070f0cf436a834b0a9e2f642a582c1094607f40fc83d282d3135403a830d027625a40a980fb061e05a407f8d0b1a06345c60985310b5e0fdc51d416989aa34646868d05182a345462a8061083a01fc06588f903da07ac0b4863d0b2a07ba151c2a3075a0ed467f42a385463432173c6d50e5a043624f82e680cf00340dd800d00ce0ca40158b0b021a35846ce85dd0bea0b0c44785ab00223852086c07502420d1438084bd02190da619d86d509421822194c34303750c9e4d28e9912e1072622f845308ad019e2c38075001a07240338d611b3a11fc2ed85dd0bb20b0c07d811103760d341a7861b04b210ec22d42e78fb20b9a033c07500cd0a5e12e8296863f227408f41c9801a06ec19e86d500ea072416180fb063e358415dc58705750c7e2c3847f0c360c3e6cf825885cf0f3c17386ea8577048415d4301803e00ac5eb83ea83930724187800d060206ea187c00d0376072419e86d500ea05fc173830d0e3907262ee800d03760cf436a81c885cf0b9c1df83b30756347a17aca05141224dc78f89b085cf2f941da83ad1a350afe4f989f7135a3c7c49942bd8242017c15dc7010c35096638282f505f6244210bc21704b2084a0a2c12100be278c78c8976821b236c30e400d831a0034086860b02890aa626584f4852b04840d9c5a10365043608681d31eea04340c4c1d3031109a628d80ff0c3908b67268a9883b3155c415410d821a0b0421e85e70e5a01d4348830d0bba066c0ec88c7002a07846508d01190e344428b850683b317740e4cd9d09450436006810d04d207240ec829505862f6c11642958bd20af42354269821a074c50b800d0936051603a8144845b293c1b28468821b0034160810d052a1362086c00d092e126c1c4407785123974107406782421c0472688168033141c7c28a8c801b0064033810d09ea019c1c380b700ea01dc006822d106a076c44b80b901c212946c98d9d0bba0b0c41b86c111fe09a2151c3a31a0909a61ce85a90d4622f42468ce2845b0a944f8400d80ce0e1c05c800d054a1a4408f81c90441042e0858328801b019c1c38075112e3b7418a80b90be6003408f85e90bba3b3a006c067070e006424c8075112e3b7418a80b901c204342f9800d05820b0c0e481db149e118c37582a30b82401c090853d0e021972006c067070e006424c8075112e3b7418a80e1021a17cc2f4800d071a2bf427886eb0242236438084bd1f061972006c067070e01d444b8077112a006424c847f04d20b1c0fa890703fa362c006822d19c109a6033838700ea225c76e85f300ee225400c8499021a119c15e82a31ef204845958268854702dc1518897062a12c2151ca531b0508b62fd870080cf019c0c6c2a5023e285a033c18d045a0b0c2ee8607031a019c03a830d054508b60c6806700ea0c341168a4103b610f43928f7902421684380805f096a344a116c067106e06343858d6104590a8e00a84b519b908b6375820d031b019c0c68e9f03a62bc400f843d138e12946c9839b0ca21eb20c6c22d058e0b0c2f485e30bba179c15d818c845b019c0c68a410dde06346c982a31bc206346c98a41045a06346c98a4100ce184c2e382a9037228fa154c8531e561fea153c07500290a8e0c68d93148201d423f80671b3a177416081b903b23eac08b802907360a8c3eb87dd1f0e1f52151c30d002a0ea415188191bee0e4460842a38ab637b43fd42698e0206ce02f8ce2831b019c252410b8ad2159c40e406780ce1454033810b036611a40c682a316ea358413442a397722d620d9c5e9036506361b4830e80cf006424c818d058e0b0c03381c903b607642f482a911c2143425e8269824209a20c6c01908ce12640c681db1ef2048441c87e4831b006423384990b6d006603a81210032047c2ee82a5031a0a9c30382a2854f12840c6c019023e178c2f482a50bba1fc44e382a71d3e293c0c6881b0c0e17a4223418d80323a7c08f82a7149e178c2f482a50bba1fc403a830d08ce1f6c328834317fe135438d80151a060edc5da4019942e00640c6807502423584151c713061a1c0466e418d8942006650b8075003235840a2c121014b1efc3d482a30149006600c818d05850296090801505c61efa00cc31f0392076415b8029003201d423382bf1be202940a2857b08061f6c6bd8650857f0c7c15e81c903b20adc5ed8075061a00642f982e7070e081c0fe85c1062a223c15f866510610b9e23382bd00ea17cc3ed865106860d1c17385eb0cca0e7218fc2c1031b17746ce84a68033285c03a87fd037207240ed81d917b60adc00c8071063e35840c6431f8c120c7a00cc327070e) (ReplayFast.packedGroup 6 0x3942039c63300e504c6098864a80e31114038418f96ae36820c6c007036103e61af80f88317001c0d64035877a00d2088c44305a204420b9ccf31da905a629485e50ad611b20a3cbff08f636e20a2c1931d6104460888d80823f0a1c433411381c2091a088c25f06dd043645e83911231041e0f6859103d503fe39c880c815b0e5c799404d809a0902052c5e71561027605682c1039a0ada03bc5650a3101d60f08d9f1001000e57a8aef000501a63f9880d1d0620a2033c3070439018e3548b12801b351c3d44007801a0b64090800700ea029202fc1210f7d00667138928800f001c02f860f17dd001e152805f000e00640ed81ce803300641f1805f000e17cc307809100ea003416c801900ce2d7c23f85c117a61aa2003c01907c6017c03188590032003416c8075000e01a424b82a880d304840c68825081225ec3ab8ea280cf04845518a9f12e23d4c4ee4007801a017c0d980ff000d018e006805f0e76018c07f805f00320a94307800d05b201d403481470bee019c0db89fc80c7003402f80ff001a0b6403a805f0e7600641528069028e1a140db802b003a018c2fb8dac80c7048403140698d0a01a46e6406797a627c2031c3ed00c50066307805f0be61cc400c805f00ea0244033859f16ce2d3411089a105ee00ac620406780be00640488859050603044a48b668033017c444801900be3704307800d05b201d4584809d0b3e2d3411081bb00561b841f48077163e36bc39084970b7210846dc8067042101de0908077020e0a3414c8db317f9041e0908106813b01d400c805f1b82003442c809d0b820aa410284970375027602f800d013a03fe10285c0813b01d400682d90242006402f82a51612153c03b839510b2001c0dd8a4f0226218c04e88fd01fe0fa4146810791b6048430e811f02d2309c4e840ff8af60b1203bca8d12e23edc4ee401980be0a9430785f300ee00640e982890afa091c0038edd009608442a2894b0a7e1104703401980be01dc2cf85870c1e2c245a68221000e051c00c8b1f0b720844714807b945a13c200cc07500be01dc2cf800d169a3ef42c382d910ae006409088d3023e186a00cc121003101de02f85f320160a9403a8b090a9e27c41598069817e0882031c4a710ae066c0b989f109aa236c05b8cc51a6634dc64a8cab18ba01f4129808308321b445e6405f801a0b64090882b00ea003416c805f00c60484380822480c7017c088800d05b201d40e381210e0201ec0318e1f10fa308443d4063824203fa02fc121001a0b64086806900c6017c2aa861a80c704440ed82f7000e041c5b5872d034e01d40318b0900ed01a603a800d05b207e408680690242062c0a240698222076c03482a517d23de40e38f151afd0436086818f054a003416c80750459063e08881db000e0a9400681c703a2063a116c2ed05de089679b8144821b048400682d9021a07e40c58824821b04440ed8007054a01d45f48f79038e26fc584836d021a1c620fcc075001a048416c87d280ef0f341e38077042106364f3840913c5062e78f87a882e727c40b982ec8223003416c8121022101ee09089311d322632031c075054a02440c58b09031a01ec0318dd50a9d018e00382a5072a018c27988fd10c5063603a8211031a199a0ddc00703670a940c7c5cf1afd063644b8b1c83132edc1db8d0482d3251c17d89bc823f3c8c4f34111905203fc469881e821b26bc4f840ff9052162c415406780f60f34154400d8be6003403382a50d22402c3644067831217cc00682c10bd2178c2ee87311a1d00360c680750242019c07f860b0e020c3400681b281ff00341ce8075061a00542d08ce119c6151c246400d831a003408f88eb058101de2a78b2b052d003600681bb1b2601d407f82c703b604341ca81f500ed04367ed8d8b04ce169a07fc5e71b26003403a811101fe0cec1ca872d00ef1bac25a84a500ed03fe7ed8d9300ea0aea03bc30d002a042c6884067801a019c152811f0121019e00681bb00ce0a840e9807680cf019c03a800d021a05a417580ff069e138c1b1818f045a089424681f90aca156c4d48e9912e9063e48c8917031e156c45e40ff80ce0434175816900ea0a9c07f8251044b08941b5425180ea043418682a702d20bac52984d504a2345468185170a2209a2128c6f903d503fe175830d1a32294c07f84d51a2d08b61868ce283f312340fc817f0a3108962c589db0ac225b20fccf671ed1063e48b8eab123105a60868067001a142c0b48363072a09647b5838682d3019c0868be9001a01d4090830d1b261bac380816906761b54389849f0a120c9c2b28d1082d3153c7ed82c103f2121c2538ccf1a2634442d8822c821b00ac03a830d021a05a40c782a70542074c14a82c10bba085c1e588c6831f05a4086800d00ea0c3419480b3068a00ac112811f03a60a8a0b4c10d068e0cec396800d072a04840b4884d0dd505a61ca8368821b00ac0868169031e0944150811f03a6177410b83cd118d0a86015822484a301d415e418f82d20d0403a812100ce3dac380818f0a1105a6006810d054205a403382bf0582076c12c82c904a20b9c4634251801a05a415f82c100ea043403382590542076c16482c301f606e423f830f04a22c441a642518056007c21c8bd508b20f941288b0d05b9096628585350a95043603a830d02d2))) (q (q (ReplayFast.packedGroup 6 0x5740ad8cb1026f2a04622404781b2301c00285dd0bd22cdc59c803b0072326461780f1008d02360288c7700d60234622815b026e32e427382f30c6e19dc759836b04f2301a09bc137010231a209bc005026e062e1308cb0826f01ac0288c77167a32d409b80dd195e103c02d84c50c620bca046c00501ea39ea028c051196602e46068caf016e2cfc60380df174602341f783f308f632da08ec005017208a41158c9903560154623821e811b0e5c50f86330c7e00c400285dd0bd2030c05c8b3716721b1c046808b0452326409d8c69035601540c5821f0282311c1b682a5023a30ba028c0b9181a32bc05b8b3f180e037c5d180050bba17a41cb80c3166e2ce41fb8c69160a1b1c0a08229045630bc64c80f100a227bc0c583330a1e3c1a179cba302930e5c74640ab800e03c417b4005869210e40a480b9000a31dc6068caf01562e8c1cb83a90d8d06162068cb6800b02ac5d18031000a32e41cb84e702d604fe31b867705e502ae06c80df180e31dc1b580d9180e02ac65983f7000a32e406f8c7709ce03846578397018623e432286bd07a610da055c0ab01b72f9c65a40ab81b2301c03f80df18ee038465780051972052406180ab1966036c1f783f3196e3b642558c69027e05640c2813501ce03b473d8c44830b103c03084e70cde19ac18186bd062219c4538826f0309036e06f8c7701b2301c0028cb9016e122c35a863f0aa630bc23a8627188902ae06f8c7701b2301c1cb80c307ee00f424586b70d6a1a7c31f84750dd20e940458c45089e30bc09d8c1c800b036c60384390762036c60380ab196a052406f8c77081e0e5c0618db311b2137c255842f0d6a377c31f83630aa60014617836b1cfe31a45c081348763036c60380ab196a103c0a480b9174604dc63b8c0d195e0ec41f780db0842301a09bcc0717460e5c0bd83e501ca19a433a826b143e18c409b82f3939e31a209bc07f081e018406184df1ae212ac634813f02b2060409b81ef05e60c6a1b1c0c306d6022a06dc39701b2036c5d18c771d1a05240558cb501b631dc06e8caf081e0e5c06186390c7637cc35e8363086a137c36580af19610d8e06e83dc815702ac1a4c363180d02ae65e8b3d19660e5c06183f7015632bc0708ba308060b2465f834914aa32dc52485ad1ab50b2620982c8869332cc1fb8149072e030c59b8b390a7a0d2465b840d085e137c6d940ab82922cf465983f7010a2ce459b8cbd072e09ac2da83bd07962e8c07283b109d635940558413196e32fc52a84b70a790ef61ce86210fc6150c2e043b1872e030c65e8a1f0b6a38220a4c1491976139463b80df01c608520a4ccbb029232d41b18c07076231dc06f8419077a32da20cc0df174600c4208839708323b7a1eec3d3195d0ec6208843d1746038465783dd0d6a260c31f8441196e0ce41f983b118d1110606180b90832023464c8b4d04520dac047441987de0fdc20c443d88220e5c06183e50d6e10bc21cc3ef08430fcc1fb8cb7083311ec65944038d6e0f961cb841887a716d465e436381ba036410a4149997610441e98cb70686052460380d901ba2e8c65783dd0d6e0fa46f283fd07c9052665d8411072e052432086451bca1af41ee8caf01c20d8a0a4ccbb07a632dc1a184031746038406f8caf18ee0fa41f78d7b011a154c64c8c2f168606a40a444038822108465780e3080510861cb83dd0d6e10666f28a1e880710441cb80c318ee100c31b863b0cee1af421783f719662cf465c836b0dc5100e1cb8a1e87a710441cb83d30d6e1ad46f28983080632bc06e80e106c6301a201c3970806301c20c8cb3143e2f9c5d1441987c212b46344403872e03643838ba287cb272c65943d3872e030c21783f3180e03741e98cae87bb0e5c1e9ce6119790ef65d1803108220e5c62143a9845208ac5a68c98872f0e841cb8cb907660e6e1d58cb315aa32d21cbc397197a0ed459e8cb2872f32d41d68cbc871339dc1c3c15918d10dae09f8c6886d31b1c0468229169e32621b1ca1f17450d7e2d08cfc869b3bac16f8bf50b42047a02bc07900ad0d062fa84a484f717bc2c089728363001c0eb81b1004e026c2f7827b0c6906c604d85811e220dec0d881528653241441d8de2864f05ec0d3431f82422aca187ca730fad02ee05d8bc88617001c3c643078f3e1e6421587a685ef119c48f42f589021e1a173ce1f0eb90b7600e8ad885b31a64090856c85a316bc6ff85310d56048435f856c859316bc21842c78ce6377c0768135058b12ac26a42c3995a32945cf8ca91422326a160c5db15ee054c0cd42bf8aae0d72111c09104450af64c3846c85772eb45d784ad171d0ade1cf83d085670c3405942a997ba359a153c40d07e21b3a151c3a30d11091606b8db7158a08a41f78968815b091405640bb961e02ea0c4c18907860ed45d9419580360652150c1f507350a5e612877683cf009c00d81e6852b144c2c88538850711fc6ca81e084d3168460d426786161cdc29242598e1a1f72128c8e1080d09062638f85168e18720fac25f03e908b612f835e844b0d5c6c2421d96260e0c01241f999460ebc41741eb843600b20edc77b0e8a34943c241b783823bc433681b683a702fc2d541d18e6a28aa0e7c65b1c5907366ab84028377031c57441b79d76146a0d9cdd7065906c648f840a835b175c2e641a794ae) (ReplayFast.packedGroup 6 0x31140028ba304f2067c63b42798332087e3158c44833f057c5704199815205e20c0c0a9197203c465980530142067c10f413786d61d42078c0a9197202840788cbb09c2104409b8c7708e631140028ba313960fec31d813b0d7a0764367413781e232ec0548cb9043e0284000816d000a04da078c0a91972028400080f118ee05c40c08a2f033a373c1414181800203c463b8171026f2e8c13c819881e30d3c054817f014202d462283d7000b03bc0228004816b056c0548cb90142001c08c813b14d20b1c63440ab932a2e8a054c17f0742028400082bf18ee03540548cb3026e2e8c0088cb5197a001c19a811914ca04ec07880f301de31a45c08c4508f232ec1638181062e128c2fc80ab09aa2bcc05a830484df035433080510cf2301c35e80dd085d04de09b82f683b300041f783f70646301a09bc0a91966272c31d86bd0c6e19dc318830300d631dc06a817f074202840008b3902762c146038c69010205640c184e5197639fc2518c4503b22ae41378a491a8502a663b82f7015231140038136815305fc1e38cb5079a2e8c06a83a108f232ec05484d50956056c09d866b157231a2182c01519610bde050800e857f05fc1d080a100020afc6598053079a0f1c65a82f70866067c0c5c18b19750bde5d180d10276052c6038c690062287c3188633060618fc0458e1d07de32dc19e8ed308de0bdc09b80e7188a058454a8134857f05fc1d080a100020c145d18011196a32f40038335081e046409d814b180e00f41fb88f9024e010432081330d3e0afa182c0a10002016c06889cb0c6237bc1818279086604640cd81991976055c0b6816f082231146348309196203b4427898b05fe1ed4261813884f304ec0a58b05180d09be06a8ba300b600dc4e58a030c6218dc18b8677030610940f7824904de32bc68e821283b30c14566417f83b202840bf8cb883b31284050c279196a028419d81d91acd02861888ba3014232e40ec8279196a32cc6dc8263139618ec35e82a705b10c460ec8001136d0bce1df8cbc84f3028412bc25719710986257840483b3028465c81d904f209841e482f30622139c2708c7706330f7c65d43118242205a179c6090e1d09860508260854739fc6224279997232cc6dc83cf1afa32dc1f887eb04c7139c2708c771aca32ea0ecc0a11b8e098a050c44f00022cdc59c846708c632cc050849b04f20fbc1798ba3002232d465e8311008204cc29981d90546197c10742a38002113c23184671966028413c83ef05e62e8c0088cbd196a0104099849b062207642bd871080830cd43538e110cfa1adc0208c99040e32bc06b85b5054507660ec8c29103d0c462bf888713d23fda0ecc55903b10bce13e8b371672034401b89cb0c6618ec33e86bd0dd20d6c1b08cb506660cdc65b8cbd14aa0b2428b8cbf19322c842a189ee81430bcc1f780a085e7119c659827d089e00044db8ba3006e272c319867d0dd20d6c65a833705b31a2c65b427d80020e8c1db8cb500222e8a13cc0a104f2126c3f98017197909e62338cb307ee301c02580dc8143119c659844f0002028465a80110d162e8c65b83b7006e272c1f8833704f102862338cb30746028213ccef50c6502860008b390faa129c03383f7180e012c67380a084db11c465c426389aa1c6c65d4261997232d412bc47508e2311473f8cba848b11d4622421f88e63112026c04d0425059659b8b390c2a0004200823f1ca502b665e8c77062e32d42078061195e035c2da80ad197e14cc13e82d90d2902b60a5820f195e035c6178c6901d604ec59b8b39065602b44ec83ef1976059406c41ab825a31120c5c479188905e62398cb8829b09740bc413781de0bda093c0cb1c76022a08ec3b51979046e0938c4481c3104c2088cbf136632ea06ec00107de0284721823b041d03660408cbd195e083c2da82450862093435a8cb11bbe06a411d8ab51b1d030e1fb8682815732d465f85331bfe16bc757408f800204ac00d807d079632d4030840f01aa32f41d08029004e011c6598c69185e04f40ac8cbb09ca0144603808f1c1a32c2047c08105de2afc6578257046e310410f4047879a012462882070e55003e0038118800b001c08d40018692011c65d800518ee13942088397018601fc21c842f0d6a1acc35c863f0cee02ac242808b000200ec018800f19322e8c1038caf04da023a055c0d9000b011c65d8c6902ca001405b80b9167e301c03f80df174600c40718caf008e32ec20883971d6a09340c5405187ee23bc47c4047800a0e5c061805118ee06ac0238cb301562e8c4e580370c6218cc31b83030c7e19dc63480e111f2280c0c18c0709be03746b88caf09560c6409a8cb101da04da070c34900a203661b58c768157014463b80d9180e0dac0238cb301b2301c002805118ee06ac47c863d060602ac54088d9188a098c63440ab81b2301c0238cb311f2190c33b80e1195e00140288c770356030c3578cb0811b03640a84047800a01440468ba301b2011c65c811d0156053208ec05118ee02345d180d9180e011c65c836b079a0e5c3a54047811a2e8c06c8c0700a231dc1b5808d17460364603800500a231dc0d58a690cf21af408e804706760cf465a8cb707e6122a08ec05118ee00140d58a690ce618fc273808d1746036460380e1195e030c573808b023a0fcc19e8cb68357)) (q (ReplayFast.packedGroup 6 0x62a06ec0e1180e010c06e40f7874e32f2065c005185e03dc0658c0681ef0ff423d409f813e038460380f187fe2cdc59c8614813f1bf423d8cb3000a30bc63480eb01c2301c65c8001013e04ec55e8653060603c463b83eb099e12ac09a8161023503c60028c2f197231a40758159078903860028c2f019731a40a08012816b0014617808b8286004a03fc22b049e16c40444013800a30bc0618013000a30bc01c807f1972038419e80f101162e8c5818a1f07de18cc32a8105089e02d4109805507aa0e1205ac005185e00e403f8cb901c203c40458ba309922c0a045c01301c203dc04583ef002611ec070408b996a103c03f8cb901c203c40658005185e00e404586410c8a195c35e80b5020903c61d581f11969038603f8cb9019600146178039196e0fcc04586410cae04141798005185e00e465c8cb707e6032c04586450d7a103405ac481085d01fe0658005185e00e403f8ba3016a32dc4c88e1c816b01fc5d18013000a30bc01c80b507b62c0c1f7847a80ff0384009ccb3023a32cc47c86410cae2c145d18005185e00e408b8cb90026113c093810300fe32d41e5800f094101fe47c86410d3e384431e83f700fe0184078833502660d7430f81bd1619049e0028c2f018703ac634401391f2190432b80cb0072030c0098104822f23e432086570196115455e8013018503de1e4868a81e3103c07840f3898632ea078c3f70746049a070c001008d02d61e3868a80e3034c357405d88020e0a007c001001e0174036c04901690176007833b1ace2e8c0688005185e00cc26f800107420f1c0378cbd0c6e18ec33b86bd00ba01b420980c11c2a32fa036c001086a39842d78caf00da32fa02eccb909be013465d84f308e605b4622404d800a30bc0ba8171188a01c463b400f89be00146178cb3001e01740ab80a91746272c06886370cee01342088cbb09d631dc062cc69027a060a026ccbd1746272c31d86bd09be0edc3678e6107de0fdc657804d180d02a60008b3080bb003c65984df00ba13ac65d841101522e8c1e584a51d2a0e72054c9cb00a618ec65b86bd09921b3a02ec00f1966137c0028c2f18ee035402e8ba3139618dc33b8b51188a01c6008866080bb0f2c345805d00e2311202eccb3196e0fc4206808301aa137c0028c2f000201740ad84d7180e2fac09d8ac701430924060409d9dba301a038c3cb15d5014e4e5865b054d004609e8c68801f32cc65c8005185e115465e8d61002e2002002c0a100220014622862b09e90016002801100a603cc234800e809700c465c400580a632cc0088cb9000a00c61dc8cbc800b00146348031009603145d1404b98ee014c6598011000a028426f8001006e18dc33b89cf180e012c6d88323022e045403882fd013900c60298cb3000a00040548cbb02e203145d1803108262ff465f40c5808a001c08a40a9802205e201bc03702d5014e0298cb50022095a029c053000203c407b8c07018a0fbc1f980a8818b004465c83c1143e18ec35e86370cee18cc31f80c50142137c2178413197e0da46348caf139e038463b40f7802232e409b8ba301a20f040e780f6826f014c00080b481ef00140008323002232e405084df01a20f0402840ed87420f245d180d1033d004607b813701da0044659805308ce0cec4c989b50afe283a008c0ed01ee0004050800500222e8c018840d05b104de0508001000a0c8c6d880f7026e125c23386f2826f000400283231b622ce438b811881ef0004050800500222e8c26f8cb501da0f6c20780d1006232cc23380f707de10bc05586b681ef00c465980d1000a028426f8001167626d4603833d143e32dc31d83f304ed03b60508497001f00140074031800a028426f81d91396196c3674011936e125c00740058142137c000813b0062301c025814b18ee31a40ac80ed196603540c186751bca272c5d180f71972004413e8005196a3114207826e81ef02840188c0702962572076c031180e052c63b8c6902b204ec05084df01aa060c33a8de501da03dc5d183db1d1903de0768cb50062301c0a580a10002011c65c84f308ea0a8a076c031180e012c00080ed01e302d45d140ed8062301c0a58c7718d2056405084df027603540c186751bca0522028c3ef07fa061421740318142137c0288cb301da2e8c0188c77027e13d459e83da806303b40288cb3027631a410f8ba3197a058401883c31606287c1f783f30c6232dc1818a95157103b60288cb30002011c65c80ed18ee38a41e48cb50c560912076c0a100a232cc0008047055502d61e4807c80a3032c09d80a109be000405a8cb901da00444db8cb50742103c02840ed82762c145d14005936e125c00240b588fe02d462280ed174603dc00240ed98d2028426f83bb143e18dc33b89cf0c5631da05ac47f08ea32d401e834f010a04ec634816101da02d41f7808b0c7a0c0c09a84ab1af6101205acc690142365401e813b09be02d404586410c7a190c6fd83030cee213c705866105e21f0a05ac3f501533e0c65b40a1814202a465c84e718ee060418c40a1830232ec1ef81811976028463b80f1000a02d462240f198ee03c4659817f07422e8c0cc8279026e301a13cc0d500020c8c0cfc3ef07fa32dc2068ae28333066463b413f827e287a0ccc13b174602a465c8c6902b22b820c0c0a9197202840c0813b0332) (ReplayFast.packedGroup 6 0x4843c840118f12071c3c5400f871a081c2bc8f090e220d1c15b400b8bfe1e42002c01114461bfa000c00b18ee005c1f780011966003c0098041196e0fcc6038a0b16720cec027801117460e840028c2f0066034403786330caa04ec63480eb020a113c247838a802f00445d1801307420014617803301a201bc31d86bd008232dc2068cbd002e32e40058c77085e10c42708cbb02e2032a000c013074200146178011174600cc0398005185e005c65c845500222e8c0208cb7066e004c01983a1197a00d464c80010cfa19541ad83ef07ea301c7c9813b01862af200bc013074200445d1800f008232dc1e38cbd196603444e583f1066e023a009c041196e004c65980111746272c02986310c66137c35680d901e60f82009cad5001d0046007800100da004465c8041196e00146178cb3007e0cdc1d983f108aa0d6c35886a109561a7465e8017092a137c13140118152003e0058c77025a010465b8cb50672002c63b8001188a003c23c8475197632e40b884eb0866067409d80111dba0e8465e80ad05a226cc65f40118026301a007cba3001e311465a847908ea32ec65c83af001631dc2758171000a30bc0198041196e32d4068806f0c621ab459285d0801f010465b83f307e2301c0b28cb280170044659800f00162b5400780b5180e32d40188edd07b500c66f280d5000a30bc01888bb1745002e00584e501aa057c0028c2f0cea0312008c0b5180e002c2728041196e105c0af83f100a62e8c08e834f01aa10bc35c8677030604ec5f5400f8016139406a8041196e105c0028c2f0742004465a800f196600fc19b83f100a610bc5d186b707961a7c36c8cb8801f004465a83a1016a301c00584e502be0014617800107922e8c00780ed008500460058037196600441364037808232dc00584e500a600da008c3a1016a301c00584e501aa057c00083cd015619d435b80110305010e09d8b3a806f2e8c018c00b098200142388479010232e2007c03302d6388c759400b808232dc206800f1972002c1d0839b001e32e4018800b801632fc0078cb9197600146178001006e2e8c01980cd02d618dc33b8bfd09ce013201bc005185e32ec0058cbf0002011c6588bfd18d204f40758175188a05740078cb9078a11d406d8cb28017002c05a8c068017003c04e8047196209540ae8041196e020c0028c2f00162e8c02d8033019a37a40b5400b801632cc0238cb104aa003c65c8be7196a01840ae8041196e020c00080d509ce2cbc56386bd002304ec0288b3a8017003c65c8041196e00146178455006e002c02183f1008232dc19b8005185e00fc1ad86a1025e00440824043801e012a01bc00f197200c40078cb9008e32c406a8041196e020c0ae8255006e2e8c19b8005185e115401f8e1316821a7c338835b07de0fd46038043165a04ec0388e43195d00de02d83bb019a37a401b4047808e32ea04ec2f31971011e000817717f5003e04e800f196a011c07b8cb2808f000404e800f196a011c1d78ba2813b00146178cbb013a2e8c01980cd00de18c41818def008232dc0078cb5082a018404180a1188a03a40ad812503de027c0bb8c6919620bfc30b40a19976003c65a8005185e02745d18033019a01bc3188175070e027e0208cb7082a01840418001014207ba04ec001008e010465b800f196a105419c8cb3013a037435a80e70726018404180d514920e242d6852f049216542d48cbe813b32cc04f8041196e003c65a8415000a30bc26f80d507e2014c2178ba30d6a18fc2a9809c81cf010465b800f196a10543538e110d6e037426f80d507e210ba06ec041196e03664c182c507c1027e04f83a1008232dc0078cb5067210540028c2f00020f345d18cbd01aa00cc03780ab0c6219a43528def072614cc5798cb102ba2ff40ba8c69188a03ac09e86171522351c092409f801e32cc1d08cb5197a0f4404f8c68819700042da85af195e356465f409f808232dc1f880d5000a30bc01f833900c2020c075813d0026301c0658b4b0592027c6578cbf19320974754869b0c3e068411b8220819704f40ac80eb07e200fc19c806101061adc35a86570d3e18946ef810306ba0a7c27f8f7f0269027e0208cb71696081c657400f808232dc59e8cb3066e03541f8800f07420f2c5d18cbd1396023e783863b0a2e1af464c8b4b046a32ba007c005167a359c1a2808f08da003a047c39d1d2a129a045c4bd09a901060028c2f008231dc047808b180d023e0788041000a023c5d1814f1659023e0658cb3011e13040208c77000a30bc1ec89cb0c620c0c63480eb02b204f46a08134811f010463b80d5000a30bc65d815f09ca03140658cb3013e19d46f289cb1746023c0c38cb4811f032c65986751bca272c5d18cbb008231dc04f800508f202060478c448083032c659800100822e8c02d80d1139618c418180d9010232d41a18cbd025a311406e80c1189e055c0b78cbb18d23924658841113160bfc09c80e189560fb206ec041017e00046118214810306ac20780cb196601045d189cb1bca034402d800108f232ec6278c69049202040b08e1281b3001461780e701d2046a020c0e1180e032c659809f0002010c03e83a1079632d465e8061066a103c06e8041024e0e4c29980211962045c65780d70b6a093450d82291be231a409d816301b1045e000814d1366)))) (q (q (q (ReplayFast.packedGroup 6 0x266630851c806f10b40204035800e23a2009c0370f6e004c003800b006a1d847ee87ba806b017c01b87b701423bac3d580350f7a31642c388d30f7500d604e80350f6a1b7c04c87b1085a003c0204037814200d401b40a18f7202842cb87ba814300d47e887b4813b017c04e8dcf0f5502763c980351f6e1ed201ac05f006a12746e787ab00be00d424e84ed159e1e4a01ac05f0bda00d4050809d0afe3d0a04ec007001600d43dd80a1013a1ec402080131d721eda04ec05f093236e46da837b01f61edc787809c81431ecc3dd8041002602843d88eb90f6e23ec43087bc8143001c005803500be004c24c84890f6e06dc04ec05f013a02843de403580821ebc3dd80350f6e23ec21487bc806b3d6c009c05f006a004c3db818f008202ac3dc855f11f61ef2055c0130f6e00d402f85f515ee00de3da8037015a1ef201bc05f0a5e001c00586df1dd61e4c04787aa802700d402f80370082156c3dc80131dd61ed426380150c3900de02f8035000e002c0078d610f260b6c00a8b7d0f662a4c6d54035800e002c3dd87b10876017c01a87b501560d3c6c2847f1b2e17d401b40ab8f761ec421d805f015601043148036815702d43de80ab0f6e1ec42af8fb10f72124c3d740358f6202ac3db843b0016120479e89d709be002c3dd89e90f2621a401a40b5815623ec3db40ab8f761ec4003800b11261e4a054c00f094d02860508583015202ac1a68acc815717b4376830c815302845fa85ed0dda160c02085650c2a00545b240a1808202743ba80a10ed23ca43b940a1808202743ba80130b361dc204ec041111202742bd87671f621da40098ead0ee102760208889013a1dc41ce855b07222dc4566409d911201042fa869315ee11fc112876880831f8405087c10f2e01044a887e28083010404e879701421f042bc8f190b0e165c2de87df040a3ef2020c09d000e002c3cb80a10f8201044a887e31b3a176462f40a180823bac661409d80821f7404e80a105b63bac16f87df0fc6155c16640a18f8202843f189510f2d02863e0809d18b23e943cb409d8fba001c005876503822372047c2fb1f3a0c7413a808e81333edc028403f807e0fa2049c5490319023e14d8f191dda249c6c4841f02be3c32041c619098235a42b84077876e30ea00bc5f51b3a1a4c2bc80171591010609087e4801f0104444849b16c220a424d8b61000e003c14b881f092e205c27d8083115601da041c49b16c2003c40f804110ea250a03bc00b00d23bdc6c0400f80820b3c4fa8375001d01065b0849b092e205c41583e7105100fe02d83ec806b00d404880378f723c2c3c940358eaa3c2c3a34011800e002e008877f00821e3c005842d0f0d004e2fa8af68017002c009804101261e3a008c013001601043c7808f0139002e02080770f02002c0908791006a02a430582db007d002e005847f0022373c00940118efa01043c7877905f60b9c3be877900821e3c0e38f1f0f15002e03b878100821e3c0058010806b01043c780770f020046214877e8017002c00880410f1e00d4314849d1f5e1e2c6e785d90b221df429380368023002c020878f010600443bf85270bb23ebc01a4083801601043c7875d01061dfc2af80aa810701043c780830efa09cc7ce87788107027c01a407780821e3c03b8791010635cc2fd407780821e3c01a808f0efe02643c48783090601da04cc035011e1dfc04c878b072201043c7855f0b2215fc13385a11a61023e3148f4b0f1613040208ef30f1d0106020808f0f06004c47d8789006a00fc7a8877f013f12746e7408f81861e040478013031e126c05a809f0141030e062801311ee030a062c0130af63fbc52d860f03b5030e0618a6f0af6004c7f78a370bc21354591867b1ada011a061c57b02421e4424c837f2005023e1f7808f0f0e23ec0908791093202d66e7803e806b1e0c3c382f5087600d4056878908ae0d643c0857b0e2902b62bc8714815702643c5403582421e443c3878f006a3bac810878a806b1e1c3be80351c9902a63c7842b0f0d0286537861c813f04843c8877905f6373c3be409d82421e445378ef30d2e1e2a047c4270efd00fe3be87890f02023c3c5809d093a027c3c185fd0f1e182c387873b0b0e00fa04fc721159e1de204ec08f0f161e243c08ead0efd023e3c485f50c521dfc047878106aa361a04cc77f0bea02643c0809d15ee3ec43c1409d8a0a17d404e878f12062b246d181fb1d2902763c38fd10b161e3204cc2eb0afe0e3a049c4990126174c77940938d261e2a047caf70f0500462af85650021020e2b4855d0ac61dfc3c5873d0f11020618783910a7101ce07f882880e3140429d406f8fe62a1c3ad406d82e21b4a031c5331669016e2bd8f4500b6134c031405b80b615ec7a288b7036a02c202dc57b00b60a64144806d048e024c5fe85be80db016c2bd823b080d016e02d857b0c1a01bc30a85d5051223f41768bfb012601b2037c05b055a23f413f8b1280b7016c7c484bf08923a6c04c81ea80db15ec12388c50436289202dc0070401014e0b78833145e2832028c4c7087612047c28d9f0c3218740ae80d50826095471f847c809b2acc719404b876a2e0a023cedd02a1010e06380c918fd01063bc8b131fe2161c78c82910ef900fe78c8778806f277c3ae403585f61de2018c5050a4a005e59e87328027) (ReplayFast.packedGroup 6 0x128203ec0d3009a01f448687e880fb017c02687e9110e3bac16d8891021e01f444c8805020a2a0c2048a7e820b042c05e8105020e3bcc4ad899d05363a5a083c1ed0e5e2c3203ec10b009a178459184d50b4201f433d81070cfd043e30285d71fdd041608288a68217017c087810b1b9e1274088c05f002e200c40583e71011043e07b805f021e12746e787c6821f1e7402f810b1b9e126c402880300be373c23f87f5021e2214009410f81a610ec0268a131d161fa2085c0f70f8d041674c88b281ef03dc00840ff8abe010207bc0f70ed603fc0e089270f3903fe404805f100a1e7400b8951101503de07b817b063a0bec3ce40f781ee013402f81a71ede004a07bc57d01fd02660698a1280b3070404c404d800e016400587c7024203dc0268105100a005c07fc0ff10150416003800b0f3a3e8c082880b11121daa082c00700b2002c3e380ff819e1e7207ec357008103de3ce80f70e363bb2076c0ed00e903de02c87c681e7034c3764059824200346e7805909321fd421d8dcf08fe004479e874e80b3200c26a8dcf00b2128402c84c70082001c77582db100e0e441508cec80b3373c24d849d09aa001c02c811905b6200c2638c36819b033403d40d38bda017a042c2fb1b12048c18d8eed1e32094c06984d1010903b627c86d71ac603a623b8eec81b33bac02f40cf9e3e023a065cc9d04162e82063cf83079d005e00b828481530a34020871b1dfd01d678c8eed083e0bec14d831b063a249c6c480d302be01d2053c57f1211023e074808e80a303a4028408581d22b1a041c0e9019d01ee0748e8880eb03a4786407381d239da037c1c10391015e04a805680bf04840064059956e1d3a01ec9e9012100166ec8059050e28a41438dcf01be00f474a82df1c5607f41e585a1000a208c2d785b5199900f602c8dd91b3a175c6e78e95062e1a1c6748b49050e01bc607803d00bd01be2f6823f0c29017e6658229181e017c034c1af0d75017e06f80010e56092c3058913027628c202cce95050e08ca006c04d102e01bc3f9800d085620aa006c00d103e01640268829000e017c14b8069015203f2034c04d102e01bc034400d80de1fcc02c804d102e003427b8a01084e0102006c06f105215e400687d300b2296c03983810ae101be02c882900de01d440f86230812209203ac0070016016400687d300de3fd4009829d0af620a427d80751aaa3ffc479877703720a2c0324075800e002c02c806f1fea004c14e875b03be1ddc1be82e9101901be414882b009a0f9c40b4059800e0164559804d00e9016e2ad804080b30134003805907b2200440b806f101a016c0bd81e10e05016e003800b009a016c0488013102e2d4c02c83d900de203425681e109d101be25e84bb03c2112c468405b80b2016c0d885c900e5016e02d805907b2029a02dc81f0fe601344008723102d016602c805b1056017e00682df0fa5016e02c8829168a232c02d881e80b320a4003804d1002016402f82970aee171428088251ef207844eb405f800e002c02f80c680b3001c005804d037201640dc80fe80bf001c005804d00b3024455982b8809b01640768007009a20ac47d805f11120a5a02fc04d105623ec40f800700be01643f988291aee0444400404d8c1a01643f9805f0eb6001c00588290b160134340881f09f63f4c0418800809b20a42c5805900be001c037807b08460134347861880f720a42c5807a80bf016402f800d0fa6064c04280cb099e03642218a3881b3001c0df40cb901a032c4008059001a1f4c3f988290e3e130419040cb80b2021447d882b0fe6032c1ba84290081032e042805f02d1021600687d300b21fcc40f80f3010a0d543f2800f1b290216042800d0fa603cc52d84430196043c0c9805900be20a4003815106de0be425e8243068639cc72780411dba0bbc06c8dcb052e0df44154085801a1f4c0c980590fe601cc0a8808507f103ce40f80590fe620041ac8801001a1f4c0c9843b05a6115a065c00d19921f4a02cc05f001a1f4c003800b019621fc3bb80f3103e016408140f3801a1f4c02f80cb0bde1c9c2bf8f430bbe20344f0852b10020d3c43786e68197001c00580cb1ce21ea2065c75b00be001c00580fb15662e24079881f0196004c74287770b06354472a8a5b0596203406a8130819720a407d800715662e2440f84fb01e617c43768ff5052e032c28d405f800e03dc005400d801a2034414805f103e13ec003800b087e1b5c3d4405f80be23ec41540c581f60312081ce85002503de0dc80f681ff004c00380d081b703ec6ba400d801a20ac02fc82912a21ea202dc1c71049003647d800d00be016c3f9860d000e002c40f80ff0eee036c3ad8fd31236200206dc05b0c1a001c26780db123606fc10c8b6281ff207c003800b038203de49387a881e7003c09440f1845e0fcc2ba40ed90521fcc40681e515b9036e40b87f3103e036c391880081b7205c054814700d1030e06180408087036c0218c0481d710040a840e982421bec57c80070db62b32073c60f05650236714808d00f903760d4824681b7033424840d983f20edc41740d59dba044c03e40d1954e002a065c10b0081032610d8090818f2a9c00940c58016394400940c38d8a1cdc10640b583ea359a056ce2908d902ae03e804908d9028672e8210813b1d0c3b1817d0ed9)) (q (ReplayFast.packedGroup 6 0x3f422e405382e205a201bc05f093a18a470b4017800a017c3e28037002e00443cd80ed0ff100de003800b0ffe1e6c00280cf0f89003656a868b1ace007c1a28d6d03b602ca002c05f05b602f40068005002200dc3a88f3b0f3d00de02f80bd01b200146e7847f000e00dc02985391b3d014e8108052817b014c01b800d01b21fdc81087fa80a7014c01b87ff001a001400380370a26377440a400380062bb40b7802195a22b92002c05f000a02f47128020817b00840c980bd0026056444284091025056602f80210326373c23f82410f3d02f602f8e950042064c0098811110a1e8a04fc1a1030605645e340219bb200844488eb08043017c05e832d0662096c010809f044505665e184ad1725014e02f805300be027c7da815903c206ac02f80371b9e11fc12087f683c3017c00b8dcf08fe090440741ab80be263c6e7415980be00dc74a801700221f9c3f787ed0f3210ec7b840218042049a0a2c05f1d2a0e7467740bd80be014e01b8dcf001a128201bc05f05b6017c6e7849b00a6047c39b84670c5a00dc05e8e551bb21a1c1ef87410356061205ec34d00bd00de05e803700be3bac0298dcf09361dd414885c102b2223c6fa4037817a017c6e7849b0c5a00dc3b640bd828a3ed402f8053028a0dec6e7849b017a002c775834f0c5a077c0f08ef1101e408440c41e19de220720efc1df103a016c41141df82d609620c6c02703ce085a0a2c05f1b9e126c029862d028a1a1c033815980be3bac0c6414580be373c24d862d0b32019a056c7550eb240843a8405380be0b6c056833100be18142ed8dcf09360a3c0ac805f0c0a176c236805f0502014c16d8eeb028a373c24d80bd05ba2d3410b40ad80be18142ed82db1dd6373c24d839d015a041a029c05f1dd60b6c0a2862d050e37640298b4883b71a2c0a0414580be0b6c0a241798c8e05cc327414182f2076c0bb81730281076e0bb8173177d05e60d081790e11051602f81db1b3a176c2368dcf0936051474a839d020d076e02f82db00be373c24d8e95112237d40ecc73703ab07540ebc1a702ee33ba0eac1a71755073e3af81c10f4107262638810837f069c67741bd82fe316a0dbcd6100bd057e0af8136836b02fc26d41b38876172a0d8c3271199031e7db8050812711b406381091fb6024c58341ab857605fc6768c6b095a33aa0d3c18302fe2ec20cec3e902c1051644889b6820b019422b4025847e0542006c05f013e18b477582db000e067400681a9023222440828144801b069c04f82db0356064c0068047034a043c01285848357027c3168eeb05b6001c0ce8119035330e40b98c330e6e060c61a41a7813e18b477582db000e067447d829112c204645898c3907060e74619816f186906760ce81a7000e318c0d488fb05be3b240058fa31cb106a60d38007033a0c7c775853905b606a414a851301fe0d7a0d4c007034e067404f831e834f03ec66440cb819605fc65341a197a20c4c5ca419f833e05fc0c18b98833f2e5c0bb8c90833b18b402f41998a0e05ac557418f800e03720c6c2db04c9062e3d0805b0f45062625283411b39061e0b88b24830b03440594041874601020c1c3ad008106061d5804082ff0ebc0204179876e01020bbc3c3008105d61df804082e70ed4020416f874e01020b6c391008105ae2b2804082d312ac26e416589561132026c4b90099058e25d804c82c312f4026415f8c1a013202bc1d500ad00ae00b802a80ff00ec03f4145801a05120aec21d008104f61a5813c810b0bec042831c82b326dc236414d9b3a017a0a5c00f07a9052601f8e9a805700ac00e8d4515a504c653e8130824326dc23684a0823f3a5402f40dd81da002a06acf8900990346221804c818f0af408540b3897e013204dcbc5009900966e780410c22064c0688047004901961a980408043008430882871cca091c04a8065001a026c06a834d01ba083c1bc860d0bc20c940598edb03d2031a06ec2870c1e0cbc08f82df1059026e010828700ca19340d2809b065e2ca4718409b8c1a0c9448540218136081c104833106562244010811e8137069430681d7024202cc6bd809b008203744e6865881bb0a1c059860d0c2203744cc8a251e220faa04dc60d07d6183407b809b133216740a94121864a08ec0a8400d824237f416d800c8097120c020402589e212641d08729004a001c300868b1ace0d1442a804b0016052c09a813f0292318c0a6818905f60b6c2b9414d82ee2b5a0a5c647076a193a0a4c2a510aa053a0a3c21100162aac0094141972212b45dd4055870601540ca858304a101de0128040809701dc1e1804a80ef01dc5c340d381a605ca09fc0d3055104f606983008273034c687413781a61cc2049c0d3012504d606986208267034c57e413181a60cfa097c0d30b4904a60698a7a824f034c6a7412581a61bd2091c0d3126904760698ff28237034c805411781a62e2a089c0d31d7d04460698e46821f034c30a410b81a617aa07bc8f700bd02ee18680bb003224642618cc081d7034c48640d181a618540c980ea80fb0344009404d81ee1f1c026807d00be042c0208eeb100e3ab4088880480fb017c6e78499009a042c0208fb10fe9013603e87e901a6017c026810f14262874402410f83260b6c5bc81e30365041e3288040820b1c9c2eb860480fb017c03e8dcf0216) (ReplayFast.packedGroup 6 0x6c0148315003a034404940299dba007e01a8076803b001c18a840501a6038200dc15901de006407584a103ea13f423081270271006600c801b01de007416b8136803b05641ef80ef0032006c0968031049214bc2d3801d078e0e547c1801f000e11fc01c800b00521ed4620805701f6307c0b140298362078200ec00103ea152c2a7850b04062724035401b8036049a00cc019003a006c099401d8002056400380eb07be0074124847f03ea05ec11f85a700ca13a4014806910ba15341e383cb03f607cc01680c5012d01a6003895506e601e41e88541028d00a626180d4803b000400d800703ea142c09483950461006e000824903ea177c0738dbb11be0d0c2a8820301450066000824903ea00642f180e71b7604f446f4019803a00a400d815908fe05ec07783df188203547968018803b056423f817b003a1794285809107d20f7c00c8f2d0165006600c8068803b02040ac800f03ea0072032c00700c9007e003808e803b007c00e800701220fa4157810b07be05940b1408182b2001c00782b0806300040ac81f50a0a001c0e38081042a003c1b881dd033600c430880951ba23cca04ac1251e65020647d81590a0a07d404084eb001a2172040c001038e001c28288fb02b207d40cd80310c22024409f885c80fb00040bc8dbb09f901ae0a98095014901a618e81e080cb0784005808112ce1bc443b4063837a2e3201cc1fd001e1fda000c1b7000207f408f80630392018c01c812b1c1a2a1408f8cdf04e208ba031c0390256009c08f8b51017e07dc014839f0b56018a000c001023e23ec01c800714ba2d44095818d017e0a24506403d813e05fc0bb8d271a5a12b463840358d162cf4019c14102c5000601c812b01ea00a40138b5102ae02fc0968e0d0c0600d40a681f503ee16a41cf82ed0002018c1178ce3174e30c466d8c81083a094c01980cc806b00e40db800701b229740fe8223023e06dc01c8a5d001e001c0fe812b004e2d4405f83cb03ee16a403180350a7237740a8403980d2029c003803900d623ec032811f037202b401e807c815b06dc00781b9000e002c056815b0571029e034806b036e0194290836703960f340d28523014e06b409240a793020532032c11f00ca0e740ea4065836e00e4250806911f63b74053806480d701a408f80b9020e20f4296821700d6314a083c0b900d200e447d857f00cd02e6034811f036e05342ec8529079a084c0d7821680d707dc05c8df480d300e4034811f00d606243cf406b836e11fc0358107031e07840f68d8506b21c542bd81e880d701ac0c58145020d062e0f18fb710290516003800b0aae16440678cfd03c209440c8406b800e002c03a81a080d301ac08f8039028a01a43d387a320421e7a0a2c1a103c640840f04069807201ac0db800f023e077c17d8eed19c20724561839d00d2018a035c03900d604363d0810783ce3edc407406b836e003c08f803900d6062c02d81a103923bb2035c06b036e003c08f8039020e20440b68144820f32140db800f03220e74057810719de338412784ef021906462638cfa820f06dc007839d02da33ba035c11f036e003c01c839d033603bc1248107033201ac343819104aa019c0758014833306dc0078039023e0e7408382490332077c0df4199836e003c1ce81d70321041e0db800f000e1b347148106832306dc007839d029a401c2ed829308da0d3c6fa81a703310626028879a811f062421581e90016023c183418980160c1c03a81e282a3001c00581e10f3e0206067881480cb06dc0078066807306240db81fd073a06dc0b4800702a206a40c881fd09be00e4032800b01022eac66d8033043e093464186f702b7040400b4065835205440db816903fa001c0408c48807306dc0b4800702a206a40c881fd010205440db816903fa137c6248edd00d6336c605821f007209340cc8c830286056c3a68065037506a600381b702d2054408c81fd0351064600381b702d2054408c81fd0352318c17d8245001505460a881d902a206dc0c481fd073a01da0a8c1b703fa3b740c8868702a106460db81fd03120e7476e81510322096412b4189836e05a40fe818884b301040b98cee84af01ac0db81fd0332060c674425599b2010466d41d9836e05a40fe818903b100d60f6894f006a033c5304251836a16a20cccce51bea2eaa077c21f01dd017e0fa8502800b00140cc402b8056017a05dc00501750436002810c849f001416a424d800a2bea124c0051249039e00280e6813b001404e40318062017a123c05f000a0b0200cc005003109160028572848700143ab4241800a141a11fc0051abd08ee0028aae846f400c02f42358b26017a119c0050b4508be0028918802b001400a422995ee017a112c00514bd088e0028a66843f001444b421d8966017a10dc0050add08667d7805e842b18a402f4211800a3e7a107c9eb00bd083600289f0840f3d2c02f42058d2e017a0fec49d00bd07e66cb805e83eb17d402f41f1800a27520f7c00513b507b600287c483d700144dc4197800a065a0cdc005033507a600287c283cf00143e541e5800a1d220f1c0050fa1078600287c883b700143e741ab800a27920d0c0050f99064e002879482df00143b141698932017a0acc69300bd03be0028b2681b3017c0778a650936189c05b89b6804b026c1ef8024817b))) (q (q (ReplayFast.packedGroup 6 0x1c00587a7103a03b40f14009800e002400080030016040408c800f1ce21e82007c003020202f47c7800f03363cc4738851703261e7c0be8c2c801f0874103803702e2065a004c75903ca001c00580cf0e8d001617685e902a63c4c0b04003802e00060048205000e003c05a801f017e00240008003006a3192001c019001207d411482050006001400d847b011602a2002c00f000e015c079822d007e34aa000c001162600045f08009003207d400d802b17f1000600c801f02ae02dc007800903ea08a4102801d00ae183c00d819f002208ec0108e550d022cec12080050486010c00088d303862e942c7858d00f5000600481f50452003c00c801d040a067c02b82430c1e1a041208113047a234c2d98000804300240fa801f017e000c02b860f0222088200cc01f016e00640048205000602aa00fc009003e000c00c846d03ea015c003800f045a0b2c08b8027188e2d4407c401f803e00240fa82050452019a00fc01f004223ec00c800f001207d41028007003a000c02b846d023629f45698025005217042cf80b501820394024804f010d00a600480570b7200d45838d7e804b00240fa801f00420814001801908da003c00382290b8600f405a84db08f602a2010c00f000e015c1168148803f0064007800300ae007c079846d0af62c5c39f401f801e015c00f811b1d41007e00c800308d9006602b860f000600240fa8019055a04940918e55040a001c00781f904be0674114810f0472141423380b50036013c2a78587003e00ec010401f801e00240fa82290482234c1214019801e001c08a804500120814003800f03ea07e412f84671ace006a007c009040a07d4114802503f20074162814f07320234233801e801300740298019007a006400780331dba0e7401480570012093c017816d194e3064669822b013a046c121823b0b1201c2004c0090032003c0198edd073a00740c18c0318e631f45f1822b0b6a013c63c824b03461a3450c8acb07de32340978c928013006400780331dba0e7400e8c9118fe31d4602804f18f605b4004403b80663b7400e817502e6060c6018c89191e31cc63e803b0456119c2da804f15da02241258c78804300cc76e801d192231fc63a8c0518ce01840c08041081e035c64b8c8b08ce37d40278021016e297463d82e1164a092c31f8b6900e500be07f805b047623ec120400f801e000c234836506a200bc6208056805f02bc04d82ef16f900a600c805700520124017800f01920742017c019003a011a014c00308d2003c00c846d008a023200cc029073a00a400c82c500bd00a6007870e803300a40c28a550296030c014818514aa00740cf80250036119c02e84c70ea2093c016816d069e001c1ec80570032050c017820107fa09a2017c75100ae1fac0338f9502360272014c057004a000c0b080b1036a02bc1528a2115b5009602b8efb004a024200ec003001a0074017802902d2003c1ce807708ce018c10d804c80c700a40078169003a00341ce818700bf133402e4029800600a2017c00300be00a6234846b005200ba02fc16903350076001801d001e00a4234401d81be000c71480aa8007015c2ed85e9045207e423180030422066a001c00301a2176c11482c503f2003c107801c8007176c0fc8463001e3b740aa80030bb607e4007805f009e255c05f803d200e08a403182e48007176c0fc800f041e015c30785e9026a3b74231800280c71114068820f01c2098202fc5e9041a015a02ec05d030605dc5e3405d97a205fc6964057802a269c5be809a80a705a427a403183fa0154387402d805a165c3d2402d805a165c185402d806200b42cb85910b0e06ac62c816e805b3e8c2cb803103de00c42c88597005900c614d8fa90a6e358c07485ca805b23ec0d54029805211ac2ed81f880530d94006839f06ca18ac2328377001a00c40278057005204240298237044a00b406481d30175015e07b819c8003032c00040558e760002027c203000100f61058000806b07fc000403384120002018ced1005f003471480c28053066c029823680370f4403b40198032060c0bb8b84803300a45c3400d82b20064119819b03ea08a410c80310036065434384eb001a017c019815d10ba00bc0278954805f0e0c003802f00aa2912019c00103ea056400c819b045200c410c801b070613ac006823303fe038c2a78551032e169c2f2850b00da0712017c22101e60282014c17f1879006e00081f502b200640cd821909d6003402f823300ee080c4248d8b044d00660fa80190432006c11a8edd02a5006e0ac81f500320864275801b003b01dc3458032803707d400c822900620864003862f003601740a9401b821e054c4e680e6803300640ac84a10036106c014801d1c52007a00ec24708d9006e0ac80190036128423d8461003a05c45928160803b056400c801b0942118423d801d027602cc000815904921a1c03e8b3d006229f423d8ad3025a07d429780ef0b4e21747ed854f12aa04c40ff802f009e1334161803500c634ec4468d1519aa34b40b38082806b060c60b8cd100fe34ba00ec1590032006c25084ef01de0f7c00e868708f62cf4230803d016500760ac84a1000e07d40148315027e01dc71480df048e048200dc01902b200742bd83df003600a4205401d8032056407584a1049207d407785a707be) (ReplayFast.packedGroup 4 0x640f6800f003600740f5872303e1007600081ed1e72056200dc00103ce07b41ac81e88033003c10a81a0802b00140f38889000207b407e801b0015003e00a84f90016003c14d81b3000a0054007800b000213e449386d7038210fc0af8768802b003c00481e7005a3c62007c0090f42003c000879a801f14bc00a834f01fa0d640078798802b0014444800b00b21d7a007c005162600f42bd81cc801323ec002c007001200140078019001600740098015053a0b8a00eca1d003a162c00f827312a203c43cc40218876012c082401f819e1d7a00ec0cf0f49006613d8008801f0014003800b0f4e0bec4138e4b00e900160f180070012002c0c9800103da3cec73881e501f6076c74c8dcb00260bbc30781130e4e00146ae81e88013001c005800f03ce00240b781c1124e064a004c00f00320024003800b0326036c738400f801e006400480070016007400980150651007600780f30031003e00780070016007406781cf1a7d00763b780ed0ebd00660078009000e002c00c801d003e033c3d0401f89be04ec00f87990dca0a6c042401f8002033c3cd85fd1f0e1e8c10a804a803b0004003800b001e0064067879b018e1e7a00cc00103da079c0f48359003222e40f0401b80b205ba00cc00103da0d642fe81a1042a05ac75b81da801f)) (q (ReplayFast.packedGroup 3 0x3400a811d162609ac7348012802b005400b80210fd9005e0028889001a007c0ac847f002a03f4005806f0016003c03a875e802b007c00a800503ea07e423f800b001a003c00e88890046006c03a81c1154e005a00dc00b001e01d400d401d801a002c00780750039007e0078819001e1e8c06e800c800300043fd401d8002253200dc00110e5006600087f8802f00044884015800200540058019002e03f47c74019802a003400580ed0e8d00563a98001002e002c080800f1b3e11fc0ac8818801b00340058001048a0ad414d8192801b0064006801503ce0264615800b020605ba00cc00f03410056000801503ce) (q (ReplayFast.packedGroup 2 0x3f442c380548003000c00480110002001c006800b002e0562008c0090002056400a801880030074004800f1022068440c80010036004200ec01303fa004c0ac870e802b004c004801503fa001c005810d002f005c00dc0ed00a1005e00981fd01da1e7a00ac009000e0032007c007001d004e0038009000a) (ReplayFast.packedGroup 1 0x130002000c0ac80150071000e0078013000600141f1803080072044000c0050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29140 : (runProg 6 (evenMask 217) (s29140,get4 s29140 0) p29140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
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
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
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
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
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
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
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
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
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
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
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
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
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
  have u21 := (R u85 Z1023 85)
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
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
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
  have good : Claims4 f s29140 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4866 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1002 84),Z5690,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1969,Z6938,Z1969,Z1969⟩,Z3107⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z5239,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1213 84),Z5830,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u43 Z2243 43),(R Z7444 u28 28),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3500⟩,⟨⟨Z459,Z5400,Z459,Z459⟩,⟨(R u63 Z1566 63),(R Z6244 u77 77),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u57 Z2518 57),Z7772,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4246⟩,⟨⟨(R Z779 u12 12),Z5511,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1758,Z6731,Z1758,Z1758⟩,(R u126 Z2816 126),(R (R Z4788 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4894 u12 12) u76 76) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u85 (R Z1072 u69 69) 85) u117 117),Z5715,(R (R u85 (R Z1072 u69 69) 85) u117 117),(R (R u85 (R Z1072 u69 69) 85) u117 117)⟩,⟨(R u40 Z2035 40),(R Z7060 u77 77),(R u40 Z2035 40),(R u40 Z2035 40)⟩,Z3318⟩,⟨⟨(R Z296 u69 69),(R Z5308 u117 117),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u57 Z1245 57),(R Z5857 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2290 u76 76) u107 107),Z7535,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3637⟩,⟨⟨Z493,(R Z5431 u91 91),Z493,Z493⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6340,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2596,(R Z7806 u116 116),Z2596,Z2596⟩,Z4543⟩,⟨⟨Z811,Z5563,Z811,Z811⟩,⟨Z1818,(R Z6804 u116 116),Z1818,Z1818⟩,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z4807 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4956 u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,(R Z5748 u117 117),Z1114,Z1114⟩,⟨(R u57 Z2100 57),Z7189,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3375⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),Z5344,(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,⟨(R Z1336 u94 94),Z6004,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2401,Z7615,Z2401,Z2401⟩,Z3756⟩,⟨⟨Z657,(R Z5458 u91 91),Z657,Z657⟩,⟨(R u65 Z1695 65),Z6428,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2655,(R Z4711 u117 117)⟩,⟨⟨Z882,Z5610,Z882,Z882⟩,⟨(R u40 Z1836 40),(R Z6861 u116 116),(R u40 Z1836 40),(R u40 Z1836 40)⟩,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R Z4826 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5043 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u85 (R u71 Z1169 71) 85),Z5780,(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨Z2164,(R Z7298 u77 77),Z2164,Z2164⟩,Z3428⟩,⟨⟨(R u71 Z366 71),Z5371,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1459,Z6100,Z1459,Z1459⟩,⟨(R u40 Z2459 40),(R (R Z7739 u28 28) u116 116),(R u40 Z2459 40),(R u40 Z2459 40)⟩,(R (R Z3998 u12 12) u76 76)⟩,⟨⟨(R u7 Z716 7),(R Z5486 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1738,Z6580,Z1738,Z1738⟩,Z2674,(R (R Z4770 u12 12) u76 76)⟩,⟨⟨Z908,Z5644,Z908,Z908⟩,⟨Z1893,Z6892,Z1893,Z1893⟩,(R u121 Z2959 121),(R (R (R Z4845 u12 12) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4879 u12 12) u76 76) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1010 84),Z5695,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1975 u110 110),(R Z6992 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R Z3121 u116 116)⟩,⟨⟨Z268,Z5250,Z268,Z268⟩,⟨(R u84 Z1221 84),Z5838,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u43 Z2248 43),Z7461,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3506⟩,⟨⟨Z473,(R Z5413 u117 117),Z473,Z473⟩,⟨Z1582,(R Z6264 u77 77),Z1582,Z1582⟩,⟨(R u121 Z2542 121),Z7778,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4322 u91 91)⟩,⟨⟨Z787,Z5516,Z787,Z787⟩,⟨Z1762,Z6756,Z1762,Z1762⟩,Z2826,(R (R Z4793 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,Z5730,Z1076,Z1076⟩,⟨(R u40 Z2042 40),Z7074,(R u40 Z2042 40),(R u40 Z2042 40)⟩,Z3323⟩,⟨⟨(R u7 Z306 7),(R Z5320 u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1271 121),(R Z5864 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2294 u76 76),Z7554,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3645⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5436 u91 91),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1649,Z6360,Z1649,Z1649⟩,⟨(R Z2610 u116 116),Z7827,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4563⟩,⟨⟨(R u85 (R u65 Z843 65) 85),Z5578,(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1822,(R Z6840 u28 28),Z1822,Z1822⟩,(R (R Z2876 u103 103) u127 127),(R (R (R Z4811 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4961 u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1129,(R Z5764 u117 117),Z1129,Z1129⟩,⟨(R u121 Z2126 121),(R Z7250 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3384⟩,⟨⟨(R u7 Z337 7),Z5350,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1352,(R Z6022 u116 116),Z1352,Z1352⟩,⟨(R u43 Z2408 43),Z7631,(R u43 Z2408 43),(R u43 Z2408 43)⟩,Z3823⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5465 u91 91),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1703 65),Z6500,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2659,(R (R Z4738 u12 12) u76 76)⟩,⟨⟨(R u84 Z892 84),Z5626,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1848,(R Z6867 u116 116),Z1848,Z1848⟩,(R u57 Z2947 57),(R (R Z4831 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5051 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1175 71),Z5786,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2183 u110 110),(R (R Z7322 u28 28) u77 77),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3445⟩,⟨⟨(R u1 Z389 1),Z5377,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157),(R Z6172 u77 77),(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R Z7746 u28 28) u116 116),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,(R (R Z4010 u12 12) u76 76)⟩,⟨⟨(R u7 Z723 7),(R Z5492 u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1743,Z6602,Z1743,Z1743⟩,Z2683,(R (R Z4774 u12 12) u76 76)⟩,⟨⟨Z935,Z5655,Z935,Z935⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z6897,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,(R u121 Z2963 121),(R (R Z4851 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4884 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5700,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z7002,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,(R u126 Z3197 126)⟩,⟨⟨Z288,(R Z5273 u117 117),Z288,Z288⟩,⟨(R u84 Z1226 84),Z5844,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2256,(R Z7472 u116 116),Z2256,Z2256⟩,Z3548⟩,⟨⟨Z485,(R Z5421 u91 91),Z485,Z485⟩,⟨(R Z1603 u127 127),(R (R Z6288 u77 77) u116 116),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2563,(R Z7792 u116 116),Z2563,Z2563⟩,Z4470⟩,⟨⟨Z799,Z5534,Z799,Z799⟩,⟨(R u43 Z1773 43),(R Z6771 u77 77),(R u43 Z1773 43),(R u43 Z1773 43)⟩,(R u63 Z2830 63),(R (R Z4797 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4930,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150),Z5736,(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150)⟩,⟨(R u40 Z2053 40),(R Z7128 u28 28),(R u40 Z2053 40),(R u40 Z2053 40)⟩,Z3351⟩,⟨⟨(R u7 Z316 7),Z5327,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1288,(R Z5968 u77 77),Z1288,Z1288⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7588 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3665⟩,⟨⟨Z609,(R Z5441 u91 91),Z609,Z609⟩,⟨(R (R Z1658 u94 94) u128 128),Z6392,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2619,(R Z7832 u116 116),Z2619,Z2619⟩,Z4650⟩,⟨⟨(R u65 Z851 65),Z5592,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1828,(R (R Z6846 u28 28) u116 116),Z1828,Z1828⟩,Z2885,(R (R Z4816 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4985,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1146 7),Z5769,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2140,Z7261,Z2140,Z2140⟩,Z3390⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z5358,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z6032,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨(R u63 (R u43 Z2418 43) 63),Z7715,(R u63 (R u43 Z2418 43) 63),(R u63 (R u43 Z2418 43) 63)⟩,Z3868⟩,⟨⟨(R (R (R Z702 u77 77) u94 94) u110 110),(R (R Z5469 u91 91) u117 117),(R (R (R Z702 u77 77) u94 94) u110 110),(R (R (R Z702 u77 77) u94 94) u110 110)⟩,⟨Z1718,(R Z6528 u116 116),Z1718,Z1718⟩,(R Z2663 u116 116),(R (R Z4744 u12 12) u76 76)⟩,⟨⟨Z899,Z5630,Z899,Z899⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6881 u116 116),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R u121 Z2951 121),(R (R Z4835 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5209 u91 91),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1196,Z5820,Z1196,Z1196⟩,⟨(R u43 Z2194 43),(R (R Z7381 u77 77) u116 116),(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3469⟩,⟨⟨(R u65 Z421 65),Z5390,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1554,Z6200,Z1554,Z1554⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z7753 u28 28),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,(R (R Z4030 u12 12) u76 76)⟩,⟨⟨(R u71 Z740 71),(R Z5497 u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1750,(R Z6648 u116 116),Z1750,Z1750⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z4779 u12 12) u76 76)⟩,⟨⟨(R Z942 u20 20),Z5665,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u40 Z1925 40),(R Z6919 u77 77),(R u40 Z1925 40),(R u40 Z1925 40)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4856 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4889 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1051 85),Z5709,(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨(R u7 Z1993 7),(R Z7020 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z292,Z5289,Z292,Z292⟩,⟨Z1235,Z5850,Z1235,Z1235⟩,⟨Z2280,(R Z7491 u28 28),Z2280,Z2280⟩,Z3613⟩,⟨⟨(R Z489 u76 76),(R Z5426 u91 91),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1614,(R Z6312 u28 28),Z1614,Z1614⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7796 u116 116),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,(R Z4498 u117 117)⟩,⟨⟨(R Z806 u76 76),(R Z5547 u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1814 u103 103),(R Z6791 u116 116),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u63 Z2839 63),(R (R (R Z4802 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4945,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u85 Z1106 85),(R Z5743 u117 117),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z2083,(R (R Z7135 u28 28) u116 116),Z2083,Z2083⟩,Z3357⟩,⟨⟨(R u71 Z321 71),(R Z5336 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5992 u28 28),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2344 u77 77) u110 110),(R Z7593 u28 28),(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,Z3692⟩,⟨⟨Z625,(R (R Z5450 u91 91) u117 117),Z625,Z625⟩,⟨(R u1 Z1672 1),(R Z6412 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,(R Z7851 u116 116),Z2632,Z2632⟩,Z4667⟩,⟨⟨Z864,Z5603,Z864,Z864⟩,⟨Z1832,Z6856,Z1832,Z1832⟩,Z2908,(R (R Z4821 u12 12) u76 76)⟩⟩,⟨⟨⟨Z88,(R Z5032 u117 117),Z88,Z88⟩,⟨(R u71 Z1161 71),(R Z5775 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7270 u116 116),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3417⟩,⟨⟨(R u71 Z361 71),Z5365,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1435 84),Z6060,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2451 u103 103) u127 127),(R Z7733 u28 28),(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,(R (R Z3986 u12 12) u76 76)⟩,⟨⟨(R u7 Z707 7),(R Z5482 u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,(R Z6560 u28 28),Z1729,Z1729⟩,Z2668,(R (R Z4748 u12 12) u76 76)⟩,⟨⟨(R u84 Z904 84),Z5635,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1871,Z6887,Z1871,Z1871⟩,(R u121 Z2955 121),(R (R Z4841 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z5216 u91 91),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1205 u20 20),Z5825,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u43 Z2207 43),Z7416,(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3475⟩,⟨⟨(R Z436 u77 77),Z5394,(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1559,(R Z6228 u116 116),Z1559,Z1559⟩,⟨(R u57 Z2509 57),(R Z7765 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R (R Z4042 u12 12) u76 76)⟩,⟨⟨(R Z754 u77 77),(R (R Z5503 u91 91) u117 117),(R Z754 u77 77),(R Z754 u77 77)⟩,⟨Z1754,(R Z6704 u116 116),Z1754,Z1754⟩,(R u126 Z2809 126),(R (R (R Z4784 u12 12) u76 76) u91 91)⟩,⟨⟨(R u84 Z997 84),Z5680,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6926 u77 77),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z3071,(R (R Z4862 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4876 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1004 84),Z5691,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1971 u104 104) u110 110),Z6939,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,(R (R Z3118 u116 116) u128 128)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z5241,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1215 84),(R Z5832 u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u43 Z2244 43),(R Z7446 u28 28),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3501⟩,⟨⟨(R Z461 u12 12),Z5401,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u63 Z1569 63),(R Z6252 u77 77),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u57 Z2524 57),Z7773,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z4286⟩,⟨⟨(R Z780 u12 12),Z5513,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1759,Z6740,Z1759,Z1759⟩,(R u126 Z2818 126),(R (R Z4789 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4895 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u85 (R Z1073 u69 69) 85) u117 117),Z5725,(R (R u85 (R Z1073 u69 69) 85) u117 117),(R (R u85 (R Z1073 u69 69) 85) u117 117)⟩,⟨(R u40 Z2036 40),(R Z7061 u77 77),(R u40 Z2036 40),(R u40 Z2036 40)⟩,Z3319⟩,⟨⟨(R Z297 u69 69),(R Z5316 u91 91),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u57 Z1248 57),(R Z5858 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2291 u76 76) u107 107),Z7539,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3641⟩,⟨⟨(R u43 Z512 43),(R Z5432 u91 91),(R u43 Z512 43),(R u43 Z512 43)⟩,⟨Z1637,(R Z6344 u116 116),Z1637,Z1637⟩,⟨Z2605,(R Z7813 u116 116),Z2605,Z2605⟩,Z4546⟩,⟨⟨(R u1 Z814 1),Z5574,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u40 Z1819 40),(R Z6808 u28 28),(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R (R Z2873 u117 117) u127 127),(R (R (R Z4808 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4958 u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1118,Z5750,Z1118,Z1118⟩,⟨(R u121 Z2115 121),Z7199,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3376⟩,⟨⟨Z334,Z5345,Z334,Z334⟩,⟨(R Z1337 u94 94),Z6008,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u43 Z2402 43),(R Z7616 u116 116),(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3794⟩,⟨⟨Z663,(R Z5459 u91 91),Z663,Z663⟩,⟨(R u65 Z1698 65),Z6440,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2656,(R (R Z4734 u12 12) u76 76)⟩,⟨⟨Z884,Z5611,Z884,Z884⟩,⟨(R u40 Z1837 40),Z6863,(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R Z4827 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5044,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u85 (R u71 Z1171 71) 85),Z5781,(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨Z2166,(R Z7299 u77 77),Z2166,Z2166⟩,Z3430⟩,⟨⟨(R u71 Z368 71),Z5374,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157),(R Z6108 u77 77),(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157)⟩,⟨Z2461,(R Z7740 u28 28),Z2461,Z2461⟩,(R (R Z4002 u12 12) u76 76)⟩,⟨⟨(R u7 Z719 7),(R Z5488 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1739,Z6592,Z1739,Z1739⟩,Z2677,(R (R Z4771 u12 12) u76 76)⟩,⟨⟨Z909,Z5645,Z909,Z909⟩,⟨Z1897,Z6893,Z1897,Z1897⟩,(R u121 Z2960 121),(R (R Z4846 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4880 u12 12) u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z1013 84),Z5696,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6994 u28 28),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,(R (R Z3123 u116 116) u128 128)⟩,⟨⟨Z269,(R Z5254 u117 117),Z269,Z269⟩,⟨Z1223,(R Z5839 u117 117),Z1223,Z1223⟩,⟨(R u43 Z2250 43),(R Z7466 u116 116),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3545⟩,⟨⟨Z476,Z5415,Z476,Z476⟩,⟨(R Z1600 u91 91),(R Z6268 u77 77),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u121 Z2547 121),Z7779,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4345 u91 91)⟩,⟨⟨Z788,(R Z5517 u117 117),Z788,Z788⟩,⟨Z1763,Z6757,Z1763,Z1763⟩,(R u63 Z2827 63),(R (R Z4794 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4901 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1088,Z5733,Z1088,Z1088⟩,⟨(R u40 Z2044 40),Z7075,(R u40 Z2044 40),(R u40 Z2044 40)⟩,Z3324⟩,⟨⟨(R u7 Z310 7),(R (R Z5323 u91 91) u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 Z1279 121),Z5866,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2295,Z7561,Z2295,Z2295⟩,Z3649⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z5437 u91 91),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z6364 u28 28),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2611,(R Z7828 u116 116),Z2611,Z2611⟩,Z4582⟩,⟨⟨(R u65 Z845 65),Z5584,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u40 Z1823 40),(R Z6841 u28 28),(R u40 Z1823 40),(R u40 Z1823 40)⟩,(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R Z4813 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4962 u91 91) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1135 7),Z5765,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),(R Z7253 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3385⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z5352,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1353,(R Z6024 u116 116),Z1353,Z1353⟩,⟨(R u63 Z2411 63),(R (R Z7695 u28 28) u116 116),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3824⟩,⟨⟨Z689,(R Z5466 u91 91),Z689,Z689⟩,⟨(R u65 Z1704 65),Z6508,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2660 u116 116),(R (R Z4739 u12 12) u76 76)⟩,⟨⟨(R u84 Z894 84),Z5627,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1853,(R Z6872 u116 116),Z1853,Z1853⟩,(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R (R Z4832 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,(R Z5193 u91 91),Z141,Z141⟩,⟨Z1182,Z5817,Z1182,Z1182⟩,⟨(R Z2185 u110 110),(R (R Z7355 u28 28) u77 77),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3446⟩,⟨⟨(R u1 Z392 1),(R Z5378 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u85 Z1484 85),Z6176,(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨Z2487,(R Z7748 u28 28),Z2487,Z2487⟩,(R (R Z4022 u12 12) u76 76)⟩,⟨⟨(R u7 Z725 7),(R Z5494 u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1744,Z6628,Z1744,Z1744⟩,(R Z2689 u20 20),(R (R Z4776 u12 12) u76 76)⟩,⟨⟨(R Z938 u20 20),Z5656,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z6898,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,(R u121 Z2964 121),(R (R Z4852 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4885 u12 12) u76 76) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5702 u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z7006,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,(R u126 Z3204 126)⟩,⟨⟨Z289,Z5275,Z289,Z289⟩,⟨(R u84 Z1227 84),Z5845,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2259,Z7473,Z2259,Z2259⟩,Z3550⟩,⟨⟨Z486,(R Z5423 u91 91),Z486,Z486⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z6292 u77 77),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2564,Z7793,Z2564,Z2564⟩,Z4482⟩,⟨⟨Z800,Z5537,Z800,Z800⟩,⟨Z1788,(R Z6772 u77 77),Z1788,Z1788⟩,Z2831,(R (R (R Z4799 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4933 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5738,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u40 Z2054 40),(R Z7129 u28 28),(R u40 Z2054 40),(R u40 Z2054 40)⟩,Z3352⟩,⟨⟨(R u7 Z317 7),Z5332,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5976,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7589 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3689⟩,⟨⟨Z620,(R Z5444 u91 91),Z620,Z620⟩,⟨Z1659,Z6400,Z1659,Z1659⟩,⟨Z2620,Z7837,Z2620,Z2620⟩,(R Z4658 u117 117)⟩,⟨⟨(R u65 Z853 65),Z5600,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u40 Z1829 40),Z6848,(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R u40 Z2888 40),(R (R Z4818 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5008 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1148 7),(R Z5770 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2145,Z7262,Z2145,Z2145⟩,Z3412⟩,⟨⟨(R u7 Z342 7),(R Z5359 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z6036,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩,⟨Z2431,(R Z7716 u116 116),Z2431,Z2431⟩,(R (R Z3895 u12 12) u76 76)⟩,⟨⟨(R (R (R Z703 u77 77) u94 94) u110 110),(R Z5470 u91 91),(R (R (R Z703 u77 77) u94 94) u110 110),(R (R (R Z703 u77 77) u94 94) u110 110)⟩,⟨Z1723,Z6532,Z1723,Z1723⟩,(R Z2664 u116 116),(R (R Z4745 u12 12) u76 76)⟩,⟨⟨(R u84 Z901 84),Z5632,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1868 u116 116),Z6884,(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u121 Z2952 121),(R (R Z4836 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z5212 u91 91),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1197,Z5821,Z1197,Z1197⟩,⟨(R u43 Z2196 43),Z7404,(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3470⟩,⟨⟨(R u65 Z422 65),Z5391,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1555,Z6208,Z1555,Z1555⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z7755 u28 28),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,(R (R Z4031 u12 12) u76 76)⟩,⟨⟨(R u71 Z748 71),(R (R Z5499 u91 91) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1751,Z6652,Z1751,Z1751⟩,(R (R (R (R Z2741 u21 21) u54 54) u61 61) u181 181),(R (R (R Z4780 u12 12) u76 76) u117 117)⟩,⟨⟨(R u84 Z947 84),Z5667,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u40 Z1928 40),(R Z6923 u77 77),(R u40 Z1928 40),(R u40 Z1928 40)⟩,(R u126 (R u121 Z2998 121) 126),(R (R Z4857 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4890 u12 12) u76 76) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 Z1054 85),Z5710,(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨(R u7 Z1995 7),Z7021,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z293,Z5290,Z293,Z293⟩,⟨(R u57 Z1239 57),(R Z5853 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2282,Z7519,Z2282,Z2282⟩,Z3632⟩,⟨⟨(R Z490 u76 76),(R (R Z5427 u91 91) u117 117),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6316,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7799,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4506⟩,⟨⟨(R Z807 u76 76),Z5548,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1815 u107 107),Z6798,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u63 Z2840 63),(R (R (R Z4803 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4946,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 Z1108 85),Z5744,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z7150 u116 116),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,Z3359⟩,⟨⟨(R u71 Z327 71),Z5340,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1316,Z5996,Z1316,Z1316⟩,⟨(R (R Z2345 u77 77) u110 110),(R Z7594 u28 28),(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,Z3694⟩,⟨⟨Z652,(R Z5454 u91 91),Z652,Z652⟩,⟨(R u65 Z1689 65),Z6416,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2634 u59 59) u179 179),(R Z7852 u116 116),(R (R Z2634 u59 59) u179 179),(R (R Z2634 u59 59) u179 179)⟩,(R Z4679 u117 117)⟩,⟨⟨Z869,(R Z5604 u117 117),Z869,Z869⟩,⟨Z1833,Z6857,Z1833,Z1833⟩,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z4822 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5036,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1163 71),Z5776,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2160 u58 58) u170 170),(R Z7276 u116 116),(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,Z3422⟩,⟨⟨(R u71 Z362 71),Z5366,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1438 84),Z6068,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2452 u103 103) u107 107) u127 127),(R Z7734 u28 28),(R (R (R Z2452 u103 103) u107 107) u127 127),(R (R (R Z2452 u103 103) u107 107) u127 127)⟩,(R (R Z3987 u12 12) u76 76)⟩,⟨⟨(R u7 Z710 7),(R Z5483 u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1734,(R Z6568 u28 28),Z1734,Z1734⟩,Z2669,(R (R Z4749 u12 12) u76 76)⟩,⟨⟨(R u84 Z905 84),(R Z5639 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1876,Z6888,Z1876,Z1876⟩,(R u121 Z2956 121),(R (R Z4842 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z5220 u91 91),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1206,Z5826,Z1206,Z1206⟩,⟨(R (R (R u43 Z2210 43) u59 59) u171 171),(R Z7421 u116 116),(R (R (R u43 Z2210 43) u59 59) u171 171),(R (R (R u43 Z2210 43) u59 59) u171 171)⟩,Z3488⟩,⟨⟨Z440,Z5395,Z440,Z440⟩,⟨(R u63 Z1560 63),Z6232,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u57 Z2512 57),(R (R Z7766 u28 28) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R (R Z4043 u12 12) u76 76)⟩,⟨⟨Z758,(R (R Z5504 u91 91) u117 117),Z758,Z758⟩,⟨Z1755,Z6708,Z1755,Z1755⟩,(R u126 Z2812 126),(R (R Z4785 u12 12) u76 76)⟩,⟨⟨(R u84 Z998 84),Z5684,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1956,(R (R Z6930 u77 77) u116 116),Z1956,Z1956⟩,(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188),(R (R Z4863 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4877 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1007 84),Z5693,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z6944 u116 116),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨Z247,(R Z5243 u117 117),Z247,Z247⟩,⟨Z1217,(R Z5833 u117 117),Z1217,Z1217⟩,⟨(R u43 Z2245 43),(R (R Z7451 u28 28) u116 116),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3503⟩,⟨⟨(R Z462 u12 12),(R Z5404 u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1574,(R (R Z6256 u28 28) u77 77),Z1574,Z1574⟩,⟨(R u121 Z2535 121),(R Z7774 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4302⟩,⟨⟨Z782,Z5514,Z782,Z782⟩,⟨Z1760,Z6741,Z1760,Z1760⟩,(R Z2821 u117 117),(R (R Z4791 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4896 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u85 (R Z1074 u69 69) 85) u117 117),(R Z5728 u117 117),(R (R u85 (R Z1074 u69 69) 85) u117 117),(R (R u85 (R Z1074 u69 69) 85) u117 117)⟩,⟨(R u40 Z2038 40),(R (R Z7066 u77 77) u116 116),(R u40 Z2038 40),(R u40 Z2038 40)⟩,Z3321⟩,⟨⟨(R Z298 u69 69),(R Z5317 u91 91),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u121 Z1268 121),Z5860,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2292 u76 76) u107 107),Z7549,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3642⟩,⟨⟨(R Z514 u12 12),(R Z5433 u91 91),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1638,Z6348,Z1638,Z1638⟩,⟨(R Z2607 u116 116),(R Z7815 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z4561⟩,⟨⟨(R u1 Z825 1),Z5575,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1820,(R Z6837 u116 116),Z1820,Z1820⟩,(R (R Z2874 u103 103) u117 117),(R (R (R (R Z4809 u12 12) u76 76) u91 91) u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4959 u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1121,Z5761,Z1121,Z1121⟩,⟨(R u121 Z2117 121),(R Z7217 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3380⟩,⟨⟨(R u7 Z335 7),(R Z5348 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1339 u94 94),Z6016,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u63 Z2404 63),Z7627,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3799⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z5460 u91 91) u117 117),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1700 65),(R Z6444 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2657,(R (R Z4735 u12 12) u76 76)⟩,⟨⟨(R Z885 u20 20),(R Z5613 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1838,Z6865,Z1838,Z1838⟩,(R u57 Z2945 57),(R (R Z4828 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5047 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5783 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2171,(R Z7300 u77 77),Z2171,Z2171⟩,Z3441⟩,⟨⟨(R Z386 u104 104),Z5375,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6120,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u40 Z2463 40),(R Z7741 u28 28),(R u40 Z2463 40),(R u40 Z2463 40)⟩,(R (R Z4005 u12 12) u76 76)⟩,⟨⟨(R u7 Z720 7),(R (R Z5490 u91 91) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1740,(R Z6596 u116 116),Z1740,Z1740⟩,Z2678,(R (R Z4772 u12 12) u76 76)⟩,⟨⟨Z910,(R Z5647 u117 117),Z910,Z910⟩,⟨Z1902,Z6894,Z1902,Z1902⟩,(R u121 Z2961 121),(R (R Z4847 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4881 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1017 84),(R Z5698 u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z6997 u28 28),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z270,Z5266,Z270,Z270⟩,⟨Z1224,Z5841,Z1224,Z1224⟩,⟨Z2253,Z7468,Z2253,Z2253⟩,Z3546⟩,⟨⟨Z483,(R Z5418 u91 91),Z483,Z483⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z6272 u77 77),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u121 Z2548 121),(R Z7780 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4347 u91 91)⟩,⟨⟨Z794,Z5519,Z794,Z794⟩,⟨Z1764,(R Z6762 u116 116),Z1764,Z1764⟩,Z2828,(R (R (R Z4795 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4922 u91 91),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150),(R Z5734 u117 117),(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150)⟩,⟨(R u40 Z2047 40),(R Z7080 u116 116),(R u40 Z2047 40),(R u40 Z2047 40)⟩,Z3325⟩,⟨⟨(R u7 Z314 7),(R Z5324 u91 91),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1280 121),(R Z5869 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2310,(R Z7564 u116 116),Z2310,Z2310⟩,Z3661⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z5438 u91 91),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1655 u94 94) u128 128),Z6368,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2612 u116 116),(R Z7830 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z4639⟩,⟨⟨(R u65 Z847 65),Z5588,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u40 Z1824 40),(R Z6842 u28 28),(R u40 Z1824 40),(R u40 Z1824 40)⟩,Z2878,(R (R Z4814 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4963 u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1137 7),Z5766,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2131 u107 107),(R (R Z7255 u28 28) u116 116),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3386⟩,⟨⟨(R u7 Z339 7),Z5355,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1358,Z6028,Z1358,Z1358⟩,⟨(R u63 (R u43 Z2413 43) 63),(R Z7696 u28 28),(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,Z3854⟩,⟨⟨(R (R Z700 u77 77) u110 110),(R Z5467 u91 91),(R (R Z700 u77 77) u110 110),(R (R Z700 u77 77) u110 110)⟩,⟨Z1706,Z6512,Z1706,Z1706⟩,(R Z2661 u116 116),(R (R Z4741 u12 12) u76 76)⟩,⟨⟨Z895,(R Z5628 u117 117),Z895,Z895⟩,⟨Z1859,Z6878,Z1859,Z1859⟩,(R u121 Z2949 121),(R (R Z4833 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z5195,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1184,Z5818,Z1184,Z1184⟩,⟨(R Z2187 u110 110),(R (R Z7358 u28 28) u77 77),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3447⟩,⟨⟨(R u1 Z398 1),Z5379,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1496 u77 77) u94 94),Z6184,(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z7751 u28 28),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,(R (R Z4026 u12 12) u76 76)⟩,⟨⟨(R u71 Z736 71),(R (R Z5495 u91 91) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1746,Z6632,Z1746,Z1746⟩,(R Z2691 u20 20),(R (R Z4777 u12 12) u76 76)⟩,⟨⟨(R Z940 u20 20),(R Z5659 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z6899 u116 116),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4853 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4886 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5703 u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1990 7),(R Z7007 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩,⟨⟨Z290,Z5285,Z290,Z290⟩,⟨Z1228,(R Z5847 u117 117),Z1228,Z1228⟩,⟨(R Z2268 u12 12),Z7483,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3551⟩,⟨⟨(R Z487 u76 76),(R Z5424 u91 91),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R Z1605 u91 91) u127 127),Z6300,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2570,(R Z7794 u116 116),Z2570,Z2570⟩,Z4486⟩,⟨⟨Z804,(R Z5538 u117 117),Z804,Z804⟩,⟨Z1794,(R (R Z6777 u77 77) u116 116),Z1794,Z1794⟩,Z2832,(R (R (R Z4800 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4937 u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 Z1103 85),Z5740,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u40 Z2055 40),(R Z7130 u28 28),(R u40 Z2055 40),(R u40 Z2055 40)⟩,Z3353⟩,⟨⟨(R u71 Z319 71),Z5333,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5980,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7590 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3690⟩,⟨⟨Z621,(R Z5447 u91 91),Z621,Z621⟩,⟨(R u1 Z1663 1),Z6408,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,(R Z7849 u116 116),Z2623,Z2623⟩,Z4665⟩,⟨⟨(R u85 (R u65 Z854 65) 85),Z5601,(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨(R u40 Z1830 40),Z6853,(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R u40 Z2897 40),(R (R Z4819 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5017 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1149 7),Z5771,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2151,(R Z7263 u116 116),Z2151,Z2151⟩,Z3413⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z5360,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u84 Z1431 84),(R Z6040 u77 77),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2448 u103 103) u107 107) u127 127),(R Z7730 u116 116),(R (R (R Z2448 u103 103) u107 107) u127 127),(R (R (R Z2448 u103 103) u107 107) u127 127)⟩,(R (R Z3974 u12 12) u76 76)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5471 u91 91),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1724,(R Z6536 u28 28),Z1724,Z1724⟩,Z2665,(R (R Z4746 u12 12) u76 76)⟩,⟨⟨(R u84 Z902 84),Z5633,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z6885 u77 77),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,(R u121 Z2953 121),(R (R Z4838 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z5214 u91 91),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1202,Z5823,Z1202,Z1202⟩,⟨(R u43 Z2198 43),(R Z7409 u116 116),(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3471⟩,⟨⟨(R u65 Z427 65),Z5392,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u63 Z1557 63),Z6212,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z7763 u28 28),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,(R (R (R Z4035 u12 12) u76 76) u117 117)⟩,⟨⟨(R u71 Z749 71),(R Z5500 u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1752,Z6664,Z1752,Z1752⟩,(R (R (R (R Z2743 u21 21) u54 54) u61 61) u181 181),(R (R Z4781 u12 12) u76 76)⟩,⟨⟨(R u84 Z950 84),(R Z5668 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1931,(R Z6924 u77 77),Z1931,Z1931⟩,(R u121 Z3046 121),(R (R Z4860 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4891 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 Z1060 85),(R Z5713 u117 117),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u7 Z1996 7),(R Z7051 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R Z294 u69 69),(R Z5294 u117 117),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u57 Z1242 57),Z5854,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2285,(R Z7520 u116 116),Z2285,Z2285⟩,Z3633⟩,⟨⟨Z491,(R Z5428 u91 91),Z491,Z491⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6324,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7800,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4531⟩,⟨⟨(R Z809 u76 76),Z5561,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R (R Z1816 u103 103) u107 107),Z6799,(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,Z2848,(R (R (R Z4805 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4948 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 Z1109 85),Z5745,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u57 Z2089 57),(R Z7156 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3372⟩,⟨⟨(R u71 Z328 71),Z5341,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1322,Z6000,Z1322,Z1322⟩,⟨(R (R Z2346 u77 77) u110 110),(R (R Z7595 u28 28) u116 116),(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,Z3696⟩,⟨⟨Z653,(R Z5456 u91 91),Z653,Z653⟩,⟨(R u65 Z1692 65),Z6420,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2651,Z4683⟩,⟨⟨Z873,Z5606,Z873,Z873⟩,⟨Z1834,Z6859,Z1834,Z1834⟩,(R (R Z2926 u116 116) u128 128),(R (R Z4823 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5038 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1165 71),Z5777,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7287,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3425⟩,⟨⟨(R u71 Z363 71),(R Z5369 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1443 u76 76) u91 91),Z6076,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),(R Z7737 u28 28),(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,(R (R (R Z3990 u12 12) u76 76) u91 91)⟩,⟨⟨(R u7 Z713 7),(R (R Z5484 u91 91) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1735,Z6572,Z1735,Z1735⟩,Z2671,(R (R Z4768 u12 12) u76 76)⟩,⟨⟨(R u84 Z906 84),Z5641,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1879,Z6890,Z1879,Z1879⟩,(R u121 Z2957 121),(R (R Z4843 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z5233,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1207 u20 20),(R Z5828 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R u43 Z2212 43) u59 59) u171 171),Z7437,(R (R (R u43 Z2212 43) u59 59) u171 171),(R (R (R u43 Z2212 43) u59 59) u171 171)⟩,Z3489⟩,⟨⟨Z446,Z5398,Z446,Z446⟩,⟨(R u63 Z1563 63),(R Z6236 u77 77),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u57 Z2515 57),(R (R Z7768 u28 28) u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,(R Z4239 u117 117)⟩,⟨⟨Z774,(R Z5506 u91 91),Z774,Z774⟩,⟨Z1756,(R Z6712 u116 116),Z1756,Z1756⟩,(R u126 Z2813 126),(R (R Z4786 u12 12) u76 76)⟩,⟨⟨(R u84 Z999 84),Z5688,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1957,(R Z6931 u77 77),Z1957,Z1957⟩,(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188),(R (R (R Z4864 u12 12) u76 76) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4878 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1008 84),(R Z5694 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6961 u28 28),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,(R Z3120 u128 128)⟩,⟨⟨Z267,Z5247,Z267,Z267⟩,⟨(R u84 Z1219 84),Z5835,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u43 Z2247 43),Z7457,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3505⟩,⟨⟨Z472,(R Z5412 u117 117),Z472,Z472⟩,⟨Z1581,(R Z6260 u77 77),Z1581,Z1581⟩,⟨(R u121 Z2541 121),Z7775,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4306⟩,⟨⟨(R Z783 u12 12),Z5515,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1761,(R Z6746 u116 116),Z1761,Z1761⟩,Z2825,(R (R Z4792 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4898 u12 12) u76 76) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u85 (R Z1075 u69 69) 85) u117 117),Z5729,(R (R u85 (R Z1075 u69 69) 85) u117 117),(R (R u85 (R Z1075 u69 69) 85) u117 117)⟩,⟨(R u40 Z2041 40),Z7073,(R u40 Z2041 40),(R u40 Z2041 40)⟩,Z3322⟩,⟨⟨(R u7 Z305 7),(R Z5319 u91 91),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1270 121),(R Z5863 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z7550 u116 116),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3644⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z5435 u91 91),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1640,Z6352,Z1640,Z1640⟩,⟨(R Z2608 u116 116),(R Z7821 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z4562⟩,⟨⟨(R u65 Z840 65),(R Z5577 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1821,(R Z6839 u28 28),Z1821,Z1821⟩,(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z4810 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4960 u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1128 u94 94),Z5763,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2119 121),(R Z7248 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3382⟩,⟨⟨(R u7 Z336 7),Z5349,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1340 u94 94),Z6020,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u63 (R u43 Z2407 43) 63),(R Z7630 u116 116),(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,Z3800⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5462 u91 91),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1701 65),Z6448,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2658,(R (R (R Z4736 u12 12) u76 76) u91 91)⟩,⟨⟨(R Z887 u20 20),Z5625,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1846,Z6866,Z1846,Z1846⟩,(R u57 Z2946 57),(R (R Z4830 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5048,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5784 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2177,(R (R Z7305 u77 77) u116 116),Z2177,Z2177⟩,Z3443⟩,⟨⟨Z387,Z5376,Z387,Z387⟩,⟨(R (R (R (R Z1471 u21 21) u30 30) u61 61) u157 157),Z6160,(R (R (R (R Z1471 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1471 u21 21) u30 30) u61 61) u157 157)⟩,⟨(R u40 Z2472 40),(R Z7744 u28 28),(R u40 Z2472 40),(R u40 Z2472 40)⟩,(R (R Z4006 u12 12) u76 76)⟩,⟨⟨(R u7 Z722 7),(R Z5491 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1741,Z6600,Z1741,Z1741⟩,Z2680,(R (R Z4773 u12 12) u76 76)⟩,⟨⟨Z915,(R Z5648 u117 117),Z915,Z915⟩,⟨(R (R Z1919 u69 69) u103 103),Z6895,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R u121 Z2962 121),(R (R Z4849 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4883 u12 12) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5699,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R (R Z6999 u28 28) u116 116),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z271,Z5270,Z271,Z271⟩,⟨(R u84 Z1225 84),(R Z5843 u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2254,Z7470,Z2254,Z2254⟩,Z3547⟩,⟨⟨Z484,(R Z5419 u91 91),Z484,Z484⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z6284 u77 77),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2560,Z7791,Z2560,Z2560⟩,(R Z4350 u91 91)⟩,⟨⟨Z798,Z5522,Z798,Z798⟩,⟨Z1765,(R (R Z6769 u28 28) u77 77),Z1765,Z1765⟩,Z2829,(R (R Z4796 u12 12) u76 76)⟩⟩,⟨⟨⟨Z35,Z4924,Z35,Z35⟩,⟨(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150),Z5735,(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150)⟩,⟨(R u40 Z2052 40),(R Z7097 u28 28),(R u40 Z2052 40),(R u40 Z2052 40)⟩,Z3326⟩,⟨⟨(R u7 Z315 7),(R Z5325 u91 91),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1282 u91 91),Z5956,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2313,(R Z7578 u28 28),Z2313,Z2313⟩,Z3663⟩,⟨⟨Z606,(R (R Z5439 u91 91) u117 117),Z606,Z606⟩,⟨(R (R Z1656 u94 94) u128 128),Z6380,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2613,Z7831,Z2613,Z2613⟩,Z4642⟩,⟨⟨(R u85 (R u65 Z849 65) 85),Z5590,(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨(R u40 Z1825 40),(R Z6845 u28 28),(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R u40 Z2884 40),(R (R Z4815 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4968,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1139 7),Z5768,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,Z7258,Z2136,Z2136⟩,Z3388⟩,⟨⟨(R u7 Z340 7),Z5356,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z6030,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨(R u63 Z2415 63),Z7701,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3866⟩,⟨⟨(R (R (R Z701 u77 77) u94 94) u110 110),(R Z5468 u91 91),(R (R (R Z701 u77 77) u94 94) u110 110),(R (R (R Z701 u77 77) u94 94) u110 110)⟩,⟨Z1712,Z6524,Z1712,Z1712⟩,(R Z2662 u116 116),(R (R Z4743 u12 12) u76 76)⟩,⟨⟨Z897,Z5629,Z897,Z897⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6879 u116 116),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,(R u121 Z2950 121),(R (R (R Z4834 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5196,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1191,(R Z5819 u117 117),Z1191,Z1191⟩,⟨(R Z2188 u110 110),(R (R Z7375 u77 77) u116 116),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3449⟩,⟨⟨(R u65 Z415 65),Z5380,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1553,Z6192,Z1553,Z1553⟩,⟨(R (R Z2503 u110 110) u128 128),(R (R Z7752 u28 28) u116 116),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,(R (R Z4027 u12 12) u76 76)⟩,⟨⟨(R u71 Z739 71),(R Z5496 u91 91),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1749,Z6644,Z1749,Z1749⟩,Z2731,(R (R Z4778 u12 12) u76 76)⟩,⟨⟨(R Z941 u20 20),Z5660,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1924,Z6900,Z1924,Z1924⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4854 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4887 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5705,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1992 7),Z7019,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u63 Z3231 63)⟩,⟨⟨Z291,(R Z5288 u117 117),Z291,Z291⟩,⟨Z1232,(R Z5848 u117 117),Z1232,Z1232⟩,⟨Z2279,(R Z7484 u116 116),Z2279,Z2279⟩,Z3611⟩,⟨⟨(R Z488 u76 76),(R Z5425 u91 91),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1606,Z6308,Z1606,Z1606⟩,⟨Z2576,Z7795,Z2576,Z2576⟩,Z4494⟩,⟨⟨(R Z805 u76 76),Z5545,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1813 u103 103) u107 107),Z6786,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,(R u63 Z2836 63),(R (R (R Z4801 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4939,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 Z1105 85),Z5741,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R u40 Z2056 40),(R Z7134 u28 28),(R u40 Z2056 40),(R u40 Z2056 40)⟩,Z3355⟩,⟨⟨(R u71 Z320 71),Z5334,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5988,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2332,(R Z7591 u28 28),Z2332,Z2332⟩,Z3691⟩,⟨⟨Z623,(R Z5448 u91 91),Z623,Z623⟩,⟨(R u1 Z1666 1),(R Z6410 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2626,Z7850,Z2626,Z2626⟩,Z4666⟩,⟨⟨(R u85 (R u65 Z856 65) 85),Z5602,(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨(R u40 Z1831 40),(R Z6854 u116 116),(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R Z4820 u12 12) u76 76)⟩⟩,⟨⟨⟨Z87,Z5018,Z87,Z87⟩,⟨(R u85 (R u71 Z1158 71) 85),Z5772,(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7265,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3415⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z5363,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1433,Z6052,Z1433,Z1433⟩,⟨(R (R Z2449 u103 103) u107 107),Z7731,(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,(R (R Z3982 u12 12) u76 76)⟩,⟨⟨Z705,(R Z5481 u91 91),Z705,Z705⟩,⟨Z1726,(R Z6548 u28 28),Z1726,Z1726⟩,Z2667,(R (R (R Z4747 u12 12) u76 76) u117 117)⟩,⟨⟨(R u84 Z903 84),(R Z5634 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6886,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,(R u121 Z2954 121),(R (R Z4839 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z5215 u91 91),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1203 u20 20),(R Z5824 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u43 Z2202 43),(R Z7413 u28 28),(R u43 Z2202 43),(R u43 Z2202 43)⟩,Z3472⟩,⟨⟨(R u65 Z428 65),(R Z5393 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1558,Z6224,Z1558,Z1558⟩,⟨Z2507,(R (R Z7764 u28 28) u116 116),Z2507,Z2507⟩,(R (R Z4038 u12 12) u76 76)⟩,⟨⟨(R u71 Z751 71),(R Z5501 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1753,Z6672,Z1753,Z1753⟩,(R (R (R (R Z2744 u21 21) u54 54) u61 61) u181 181),(R (R Z4782 u12 12) u76 76)⟩,⟨⟨(R Z969 u91 91),Z5669,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u40 Z1937 40),(R Z6925 u77 77),(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R Z4861 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4892 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 (R Z1070 u69 69) 85),Z5714,(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨(R u7 Z1997 7),(R Z7059 u77 77),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3317⟩,⟨⟨(R Z295 u69 69),Z5296,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u57 Z1244 57),Z5855,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2289 u107 107),(R Z7527 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3635⟩,⟨⟨(R Z492 u76 76),(R Z5429 u91 91),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6328,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7801 u116 116),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,(R Z4539 u117 117)⟩,⟨⟨(R Z810 u76 76),(R Z5562 u117 117),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z1817 u103 103) u107 107),Z6803,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,Z2858,(R (R (R Z4806 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4955 u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 Z1112 85),(R Z5747 u117 117),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z7175 u77 77),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z3373⟩,⟨⟨(R u71 Z330 71),Z5342,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1328,Z6002,Z1328,Z1328⟩,⟨(R Z2347 u77 77),(R Z7596 u28 28),(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3729⟩,⟨⟨Z654,(R Z5457 u91 91),Z654,Z654⟩,⟨(R u65 Z1694 65),Z6424,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2652,Z4686⟩,⟨⟨Z881,Z5609,Z881,Z881⟩,⟨(R u40 Z1835 40),Z6860,(R u40 Z1835 40),(R u40 Z1835 40)⟩,(R (R Z2928 u104 104) u128 128),(R (R Z4824 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5042,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u85 (R u71 Z1167 71) 85),(R Z5779 u117 117),(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z7294 u77 77),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3427⟩,⟨⟨(R u71 Z365 71),Z5370,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1447,Z6092,Z1447,Z1447⟩,⟨Z2454,(R Z7738 u28 28),Z2454,Z2454⟩,(R (R Z3995 u12 12) u76 76)⟩,⟨⟨(R u7 Z714 7),(R Z5485 u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1736,Z6576,Z1736,Z1736⟩,Z2672,(R (R (R Z4769 u12 12) u76 76) u91 91)⟩,⟨⟨Z907,(R Z5643 u117 117),Z907,Z907⟩,⟨Z1885,(R Z6891 u28 28),Z1885,Z1885⟩,(R u121 Z2958 121),(R (R Z4844 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5235,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1212,Z5829,Z1212,Z1212⟩,⟨Z2242,(R Z7442 u116 116),Z2242,Z2242⟩,Z3498⟩,⟨⟨Z457,(R Z5399 u117 117),Z457,Z457⟩,⟨Z1564,(R Z6240 u77 77),Z1564,Z1564⟩,⟨(R u57 Z2516 57),Z7769,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z4243⟩,⟨⟨Z778,Z5509,Z778,Z778⟩,⟨Z1757,Z6713,Z1757,Z1757⟩,(R u126 Z2815 126),(R (R Z4787 u12 12) u76 76)⟩,⟨⟨(R u84 Z1001 84),(R Z5689 u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1960,Z6937,Z1960,Z1960⟩,(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188),(R (R Z4865 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29140 ok29140)
