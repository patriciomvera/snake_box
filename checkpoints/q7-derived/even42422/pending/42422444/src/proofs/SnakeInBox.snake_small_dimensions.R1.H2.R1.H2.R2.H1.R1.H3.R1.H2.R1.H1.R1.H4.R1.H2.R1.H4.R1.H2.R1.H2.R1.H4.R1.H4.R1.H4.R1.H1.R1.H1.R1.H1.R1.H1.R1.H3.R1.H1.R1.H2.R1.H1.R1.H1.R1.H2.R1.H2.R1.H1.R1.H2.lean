import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s38421 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9059893259) (lf 747682203089240090) (lf 90117)) (node (lf 32438613270563) (lf 7822320292945868685340) (lf 32438613270563) (lf 32438613270563)) (node (lf 12249124504285399777292) (lf 1116994970223067194) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 2007219) (lf 138000521216048) (lf 2007219) (lf 2007219))) (node (node (lf 3020136461) (lf 1008900880973791243) (lf 747687702794911780) (lf 3020136461)) (node (lf 11879686289) (lf 1026926274868150312) (lf 11879686289) (lf 11879686289)) (node (lf 12618104422856315781142) (lf 9372062998708729348180) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 1810621) (lf 7453160222693544607756) (lf 1810621) (lf 1810621))) (node (node (lf 954848892909928580) (lf 116554273030155) (lf 7969849220534656024624) (lf 954848892909928580)) (node (lf 105015911276715) (lf 1026915279752085548) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825364451407) (lf 675621316220600340) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195173) (lf 675621310113693716) (lf 3195173) (lf 3195173))) (node (node (lf 104464276209814) (lf 864793387331960856) (lf 104464276209814) (lf 104464276209814)) (node (lf 13624713411) (lf 125359358771296) (lf 13624713411) (lf 13624713411)) (node (lf 16711999689) (lf 138001460477984) (lf 16711999689) (lf 16711999689)) (node (lf 3408215) (lf 81370169262100) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1335431) (lf 109955994812427) (lf 7453250302382673575962) (lf 1335431)) (node (lf 59926672416811) (lf 1035913683048022044) (lf 59926672416811) (lf 59926672416811)) (node (lf 130855844045002) (lf 9150485886046581620800) (lf 130855844045002) (lf 130855844045002)) (node (lf 2007269) (lf 1130522266477199422) (lf 2007269) (lf 2007269))) (node (node (lf 1302667) (lf 1106010) (lf 855774093852000292) (lf 1302667)) (node (lf 65425170161703) (lf 1026943867054456872) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526426865737) (lf 1026943867457142880) (lf 66526426865737) (lf 66526426865737)) (node (lf 3187075) (lf 738667307118886924) (lf 3187075) (lf 3187075))) (node (node (lf 1677910037) (lf 139646433181707) (lf 972885284000301124) (lf 1677910037)) (node (lf 1564735) (lf 109963377180726) (lf 1564735) (lf 1564735)) (node (lf 15101296848) (lf 1130514567077117972) (lf 15101296848) (lf 15101296848)) (node (lf 3522861) (lf 693635711173345300) (lf 3522861) (lf 3522861))) (node (node (lf 6644097059) (lf 116555346771992) (lf 6644097059) (lf 6644097059)) (node (lf 1026937276696404162) (lf 8486340043499488362550) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 109412288176132714901618730) (lf 134702523777060) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3375461) (lf 82468069965846) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4630618117) (lf 10469212171) (lf 91264163037216) (lf 4630618117)) (node (lf 103915728511117) (lf 11543085096) (lf 103915728511117) (lf 103915728511117)) (node (lf 679955) (lf 9372062987713613070400) (lf 679955) (lf 679955)) (node (lf 17114783975) (lf 1130517869235929162) (lf 17114783975) (lf 17114783975))) (node (node (lf 663569) (lf 16644137080) (lf 882806693175001126) (lf 663569)) (node (lf 105015642841255) (lf 123156845821996) (lf 105015642841255) (lf 105015642841255)) (node (lf 52233044189259) (lf 137999716098084) (lf 52233044189259) (lf 52233044189259)) (node (lf 3260681) (lf 747674510265991180) (lf 3260681) (lf 3260681))) (node (node (lf 102814874558611) (lf 900805692213133336) (lf 7674728344649111994430) (lf 102814874558611)) (node (lf 105015911309487) (lf 136351925076026) (lf 105015911309487) (lf 105015911309487)) (node (lf 13134604257418382426180) (lf 1130507970141470742) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3277119) (lf 6493992585651732906004) (lf 3277119) (lf 3277119))) (node (node (lf 10773096719422698307588) (lf 774704900767809564) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5973286983) (lf 9371900852629469298742) (lf 5973286983) (lf 5973286983)) (node (lf 1648378493627318350) (lf 134702523793446) (lf 1648378493627318350) (lf 1648378493627318350)) (node (lf 3342703) (lf 7969741119849947774998) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1188972293469110276) (lf 109960223064104) (lf 130854232637472) (lf 1188972293469110276)) (node (lf 16040452267) (lf 15435874344) (lf 16040452267) (lf 16040452267)) (node (lf 119311307415701) (lf 1026930673317609544) (lf 119311307415701) (lf 119311307415701)) (node (lf 1007723) (lf 6124985642184786214924) (lf 1007723) (lf 1007723))) (node (node (lf 12013707411) (lf 102263910383674) (lf 7969786166841337839658) (lf 12013707411)) (node (lf 136352328261814) (lf 864785692495446060) (lf 136352328261814) (lf 136352328261814)) (node (lf 794717) (lf 1130493675819008012) (lf 794717) (lf 794717)) (node (lf 3227925) (lf 909828289194442764) (lf 3227925) (lf 3227925))) (node (node (lf 86322065875085) (lf 12214255640) (lf 1071964470836445252) (lf 86322065875085)) (node (lf 175926223028256) (lf 13422641224) (lf 175926223028256) (lf 175926223028256)) (node (lf 61029808136231) (lf 138001058578458) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490121) (lf 7969786154746709934100) (lf 3490121) (lf 3490121))) (node (node (lf 1324114368224616482) (lf 123155772080156) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 58829979607107) (lf 864793390150582330) (lf 58829979607107) (lf 58829979607107)) (node (lf 1712305) (lf 1130511270018580522) (lf 1712305) (lf 1712305)) (node (lf 3187075) (lf 101165136855062) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286731) (lf 85770966892568) (lf 882790193923620890) (lf 286731)) (node (lf 10994736881380184383498) (lf 8486403079600620503068) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 5436465223) (lf 9150593969139103825978) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 16845832262) (lf 2023603) (lf 2023603))) (node (node (lf 6346382602072256233604) (lf 1144008872681259052) (lf 7969759141945038684196) (lf 6346382602072256233604)) (node (lf 3959873587) (lf 1008916274136809512) (lf 3959873587) (lf 3959873587)) (node (lf 5973385289) (lf 1117015860944044122) (lf 5973385289) (lf 5973385289)) (node (lf 69826975227967) (lf 6125012663782550487052) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 116558702747780) (lf 116555346771979) (lf 936845484885590064) (lf 116558702747780)) (node (lf 9224227824150620029098) (lf 1008900881645305900) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332690051153) (lf 137998641659924) (lf 53332690051153) (lf 53332690051153)) (node (lf 3227943) (lf 7010438369321756573716) (lf 3227943) (lf 3227943))) (node (node (lf 53330676293661) (lf 900825483422728216) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235375299) (lf 139653010145376) (lf 15235375299) (lf 15235375299)) (node (lf 2040009) (lf 16844898336) (lf 2040009) (lf 2040009)) (node (lf 3391835) (lf 972858889681436692) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597579) (lf 9328869400) (lf 101165405093914) (lf 1597579)) (node (lf 59926672416805) (lf 8412724189696705167388) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027448521) (lf 1008911876090445888) (lf 14027448521) (lf 14027448521)) (node (lf 8121147495) (lf 138001863196740) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433735) (lf 15033524320) (lf 972867685371658276) (lf 1433735)) (node (lf 11437512784544503578662) (lf 1144039658134208552) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769369) (lf 1117015860944126048) (lf 66526963769369) (lf 66526963769369)) (node (lf 3252619) (lf 855760899175350284) (lf 3252619) (lf 3252619))) (node (node (lf 5972893717) (lf 1117015861950873696) (lf 118759604551750) (lf 5972893717)) (node (lf 69823216705591) (lf 125356540198966) (lf 69823216705591) (lf 69823216705591)) (node (lf 7181475939) (lf 137998642167828) (lf 7181475939) (lf 7181475939)) (node (lf 3260721) (lf 693635712783958036) (lf 3260721) (lf 3260721))) (node (node (lf 11476967587) (lf 136347495645208) (lf 11476967587) (lf 11476967587)) (node (lf 1026937276495052932) (lf 864791190053584950) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315742765) (lf 134701180829732) (lf 7315742765) (lf 7315742765)) (node (lf 3506533) (lf 82469680578582) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13221601413) (lf 85771235835932) (lf 93463186325536) (lf 13221601413)) (node (lf 6936768500368374268044) (lf 1026915279751708712) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1744981) (lf 9150539933640156676168) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 1130522267685158992) (lf 2039929) (lf 2039929))) (node (node (lf 11879456909) (lf 864791188308672523) (lf 972878685722574886) (lf 11879456909)) (node (lf 135802505322663) (lf 136350985551916) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232909840411) (lf 16845283398) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195149) (lf 7453250294686092181516) (lf 3195149) (lf 3195149))) (node (node (lf 837756402579759242) (lf 85769020735512) (lf 972881979425620030) (lf 837756402579759242)) (node (lf 140200551866527) (lf 12885639232) (lf 140200551866527) (lf 140200551866527)) (node (lf 107598678076771388835266596) (lf 137998776188950) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408193) (lf 7674584206371291693076) (lf 3408193) (lf 3408193))) (node (node (lf 125905692565637) (lf 1008892084880736284) (lf 125905692565637) (lf 125905692565637)) (node (lf 12101460473106039095364) (lf 8412724203990356328502) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 17114718415) (lf 134701315047462) (lf 17114718415) (lf 17114718415)) (node (lf 3424627) (lf 7969759134248457289750) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1138699) (lf 126450682626059) (lf 107758448312352) (lf 1138699)) (node (lf 1450033) (lf 837769590141796392) (lf 1450033) (lf 1450033)) (node (lf 9002984002601856041108) (lf 1117002666804592712) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056379) (lf 7010429357724455305228) (lf 2056379) (lf 2056379))) (node (node (lf 14161207443) (lf 105559156588555) (lf 7453367404769078444074) (lf 14161207443)) (node (lf 1531963) (lf 864785693569187884) (lf 1531963) (lf 1531963)) (node (lf 761885) (lf 138001058463756) (lf 761885) (lf 761885)) (node (lf 3277079) (lf 7453340366678639755276) (lf 3277079) (lf 3277079))) (node (node (lf 121506572230797) (lf 14227767320) (lf 972891874627551302) (lf 121506572230797)) (node (lf 106115557171377) (lf 123159530176596) (lf 106115557171377) (lf 106115557171377)) (node (lf 13208400238163494748198) (lf 1130514567479771162) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3375437) (lf 101165002440724) (lf 3375437) (lf 3375437))) (node (node (lf 127005875298467) (lf 136349911810076) (lf 127005875298467) (lf 127005875298467)) (node (lf 13624688778) (lf 8265042167208377647162) (lf 13624688778) (lf 13624688778)) (node (lf 1007735) (lf 1130522265135022122) (lf 1007735) (lf 1007735)) (node (lf 3416479) (lf 7969876227838769135638) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 9518817198302440800260) (lf 94567060045848) (lf 6272631660065350516762) (lf 9518817198302440800260)) (node (lf 6862972516324592599178) (lf 954848888949997596) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989323) (lf 1144016568390074426) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 138003206307928) (lf 1859795) (lf 1859795))) (node (node (lf 774704907278172292) (lf 12482723851) (lf 855785095276511268) (lf 774704907278172292)) (node (lf 12550824099) (lf 1026937269984591912) (lf 12550824099) (lf 12550824099)) (node (lf 8120967257) (lf 1144039658134208602) (lf 8120967257) (lf 8120967257)) (node (lf 14093884496544902529086) (lf 7010456379322219577356) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1252030384833749010) (lf 123154631229530) (lf 104465953243198) (lf 1252030384833749010)) (node (lf 9224227823600260169882) (lf 9371972904725949218860) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332689952801) (lf 1130496974890811412) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457321) (lf 7969669061156398088212) (lf 3457321) (lf 3457321))) (node (node (lf 10625756967207516209168) (lf 954873077803057176) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 5704851525) (lf 139653278580836) (lf 5704851525) (lf 5704851525)) (node (lf 59930564976683) (lf 138003205521440) (lf 59930564976683) (lf 59930564976683)) (node (lf 3162463) (lf 828747003898052630) (lf 3162463) (lf 3162463)))) (node (node (node (lf 7158066364012550996100) (lf 9060565016) (lf 936833390257684506) (lf 7158066364012550996100)) (node (lf 97318390292645) (lf 9371954881531346681884) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101206673) (lf 8486511185782886891584) (lf 15101206673) (lf 15101206673)) (node (lf 1040503) (lf 1130534361507938372) (lf 1040503) (lf 1040503))) (node (node (lf 1695919) (lf 15436144742) (lf 8781623046772594769956) (lf 1695919)) (node (lf 105015777091763) (lf 139646433312808) (lf 105015777091763) (lf 105015777091763)) (node (lf 136903762026697) (lf 1117018059967381604) (lf 136903762026697) (lf 136903762026697)) (node (lf 3350935) (lf 936825693675978764) (lf 3350935) (lf 3350935))) (node (node (lf 50029725442067) (lf 1117019160754192486) (lf 972888582535184458) (lf 50029725442067)) (node (lf 1432213954964701238) (lf 139650191573046) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 15504023779) (lf 137998775877654) (lf 15504023779) (lf 15504023779)) (node (lf 3424567) (lf 101165002129428) (lf 3424567) (lf 3424567))) (node (node (lf 12013854883) (lf 1117015860944044056) (lf 12013854883) (lf 12013854883)) (node (lf 6912811079) (lf 7822320307239519846454) (lf 6912811079) (lf 6912811079)) (node (lf 1941733) (lf 1103500666968145956) (lf 1941733) (lf 1941733)) (node (lf 3424615) (lf 7453223278585886048278) (lf 3424615) (lf 3424615)))) (node (node (node (lf 882795696851353733) (lf 1116978478823964700) (lf 972874282441244704) (lf 882795696851353733)) (node (lf 8707709974640019669132) (lf 12214255656) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510599237843) (lf 109958277054536) (lf 121510599237843) (lf 121510599237843)) (node (lf 206716307144792) (lf 134704670687320) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1204243) (lf 100064887128118) (lf 882796791127900198) (lf 1204243)) (node (lf 9076653869361651925158) (lf 9371765739143089799212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357895706) (lf 138004682154094) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162383) (lf 8781415867995595816972) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236565) (lf 327704) (lf 972885277557702724) (lf 18143888236565)) (node (lf 9371810785588751548590) (lf 12885770304) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 15906676933) (lf 1130522263792844822) (lf 15906676933) (lf 15906676933)) (node (lf 3547567) (lf 7010510426915794632724) (lf 3547567) (lf 3547567))) (node (node (lf 125355399856260) (lf 774704903854850076) (lf 125355399856260) (lf 125355399856260)) (node (lf 14564335817) (lf 8486529194683838267446) (lf 14564335817) (lf 14564335817)) (node (lf 16040960209) (lf 1103500667102363686) (lf 16040960209) (lf 16040960209)) (node (lf 3252619) (lf 7674638250666331865110) (lf 3252619) (lf 3252619)))) (node (node (node (lf 614411) (lf 11543830572) (lf 6308806688) (lf 614411)) (node (lf 1369121227708629008) (lf 1144014369366392872) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 6376071191) (lf 116555346821204) (lf 6376071191) (lf 6376071191)) (node (lf 2056429) (lf 7674512144379207122956) (lf 2056429) (lf 2056429))) (node (node (lf 46731190542357) (lf 1144019866924613643) (lf 972870984309342250) (lf 46731190542357)) (node (lf 32439015923739) (lf 900814490588217388) (lf 32439015923739) (lf 32439015923739)) (node (lf 123160135106716) (lf 134699570216972) (lf 123160135106716) (lf 123160135106716)) (node (lf 3277083) (lf 936825693676290060) (lf 3277083) (lf 3277083))) (node (node (lf 990878240020267148) (lf 15435874328) (lf 972888576495386698) (lf 990878240020267148)) (node (lf 106115624272048) (lf 136353669906516) (lf 106115624272048) (lf 106115624272048)) (node (lf 16577847527) (lf 134701180551200) (lf 16577847527) (lf 16577847527)) (node (lf 3244369) (lf 855765297758978068) (lf 3244369) (lf 3244369))) (node (node (lf 1035927981531652230) (lf 9150404801462079504412) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436432397) (lf 8265096210403906191418) (lf 5436432397) (lf 5436432397)) (node (lf 1007715) (lf 1130507971886301232) (lf 1007715) (lf 1007715)) (node (lf 3539325) (lf 972859988790263830) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1335429) (lf 1138712) (lf 6272640667264605274138) (lf 1335429)) (node (lf 837765199679471754) (lf 9150539909450900865052) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7449862223) (lf 8265042170506912530496) (lf 7449862223) (lf 7449862223)) (node (lf 991349) (lf 138001460543550) (lf 991349) (lf 991349))) (node (node (lf 1187975) (lf 13422878792) (lf 936849888569327652) (lf 1187975)) (node (lf 34638307680295) (lf 126450683035688) (lf 34638307680295) (lf 34638307680295)) (node (lf 8120901657) (lf 136347495776346) (lf 8120901657) (lf 8120901657)) (node (lf 1148555360443678910) (lf 7674539165976971395084) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 100065692762246) (lf 9329000538) (lf 1071961177267748926) (lf 100065692762246)) (node (lf 12953559213) (lf 1144008871808679980) (lf 12953559213) (lf 12953559213)) (node (lf 12986944727638820388896) (lf 1130507970007253012) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3260715) (lf 6493947549655459119124) (lf 3260715) (lf 3260715))) (node (node (lf 2617548835) (lf 1117002666804314136) (lf 2617548835) (lf 2617548835)) (node (lf 97926681115941660810297348) (lf 16643981418) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 58830516477995) (lf 1130494776941264932) (lf 58830516477995) (lf 58830516477995)) (node (lf 3408225) (lf 765694402843901974) (lf 3408225) (lf 3408225)))) (node (node (node (lf 303109) (lf 85770966990876) (lf 90164651393056) (lf 303109)) (node (lf 95119232770189) (lf 9371981903129110954012) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107603027) (lf 1035933474525855808) (lf 6107603027) (lf 6107603027)) (node (lf 974903) (lf 134704670638150) (lf 974903) (lf 974903))) (node (node (lf 2214731789) (lf 868363) (lf 828759099599880230) (lf 2214731789)) (node (lf 105015777091735) (lf 105564659515436) (lf 105015777091735) (lf 105015777091735)) (node (lf 136354476007636) (lf 9372063008604333998182) (lf 136354476007636) (lf 136354476007636)) (node (lf 3383707) (lf 7969732107153134878732) (lf 3383707) (lf 3383707))) (node (node (lf 10404368996933625331722) (lf 139646433312779) (lf 118759604600920) (lf 10404368996933625331722)) (node (lf 106115691372703) (lf 123157785346106) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504007331) (lf 1130496975025029142) (lf 15504007331) (lf 15504007331)) (node (lf 3506491) (lf 936830091722489876) (lf 3506491) (lf 3506491))) (node (node (lf 8338730055520019054755) (lf 1144040757645852696) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120453701) (lf 8412670160794827784246) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826438324327) (lf 1130496976098770982) (lf 69826438324327) (lf 69826438324327)) (node (lf 3441003) (lf 828753600967917590) (lf 3441003) (lf 3441003)))) (node (node (node (lf 2751668241) (lf 327691) (lf 111063023042592) (lf 2751668241)) (node (lf 12819243183) (lf 14227767336) (lf 12819243183) (lf 12819243183)) (node (lf 121510330785941) (lf 8486511190180933402696) (lf 121510330785941) (lf 121510330785941)) (node (lf 16711884985) (lf 5534689831825006821388) (lf 16711884985) (lf 16711884985))) (node (node (lf 3422773267) (lf 102263910252602) (lf 972868784883286054) (lf 3422773267)) (node (lf 9076653868811560468630) (lf 8264979109117012951084) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869909) (lf 1130484879725854732) (lf 6241869909) (lf 6241869909)) (node (lf 3293455) (lf 7969786150348663422988) (lf 3293455) (lf 3293455))) (node (node (lf 18143888187405) (lf 11543085080) (lf 936856480941473860) (lf 18143888187405)) (node (lf 9371806279240076607646) (lf 13422510152) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1892455) (lf 1130493676758532122) (lf 1892455) (lf 1892455)) (node (lf 3293511) (lf 7969759133148945661972) (lf 3293511) (lf 3293511))) (node (node (lf 30239321546787) (lf 105563585773596) (lf 30239321546787) (lf 30239321546787)) (node (lf 6107521091) (lf 1116992771199942710) (lf 6107521091) (lf 6107521091)) (node (lf 16040730801) (lf 1130534359494672422) (lf 16040730801) (lf 16040730801)) (node (lf 3449251) (lf 101165136658454) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1663115) (lf 954857688331354156) (lf 118753564753952) (lf 1663115)) (node (lf 11879702701) (lf 1144016568389681192) (lf 11879702701) (lf 11879702701)) (node (lf 7986733127) (lf 9371954912317672259668) (lf 7986733127) (lf 7986733127)) (node (lf 2007261) (lf 675616912067182604) (lf 2007261) (lf 2007261))) (node (node (lf 10182981046451145187332) (lf 1117002667811340360) (lf 909828291610361904) (lf 10182981046451145187332)) (node (lf 11585104749883086422042) (lf 954857686116761644) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510338127) (lf 1130517865075179532) (lf 6510338127) (lf 6510338127)) (node (lf 3211553) (lf 909804096851623948) (lf 3211553) (lf 3211553))) (node (node (lf 990895282651824268) (lf 837769590141796376) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 5033746499) (lf 15435874394) (lf 5033746499) (lf 5033746499)) (node (lf 16711999717) (lf 138000520839200) (lf 16711999717) (lf 16711999717)) (node (lf 3424597) (lf 882786897133862932) (lf 3424597) (lf 3424597))) (node (node (lf 3288670247) (lf 8486367050803601473564) (lf 3288670247) (lf 3288670247)) (node (lf 6241738765) (lf 1008908577555562554) (lf 6241738765) (lf 6241738765)) (node (lf 679987) (lf 1103496269726875696) (lf 679987) (lf 679987)) (node (lf 3441023) (lf 7969930271034297679894) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 155653) (lf 9060024331) (lf 765696601867157530) (lf 155653)) (node (lf 58827831877675) (lf 900805693421453340) (lf 58827831877675) (lf 58827831877675)) (node (lf 12249124504285802430476) (lf 1144016568389943354) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 2056439) (lf 1130534360165761072) (lf 2056439) (lf 2056439))) (node (node (lf 80999653353768227677749252) (lf 1035922481624170540) (lf 7969741127546529169444) (lf 80999653353768227677749252)) (node (lf 12953460881) (lf 1116998268757737512) (lf 12953460881) (lf 12953460881)) (node (lf 12618104419557378146326) (lf 1026943867054456922) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 1126034063100707004) (lf 7674521151578461880332) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 116558702747794) (lf 116557561413716) (lf 882802288686039088) (lf 116558702747794)) (node (lf 105015911276699) (lf 1035922479141044268) (lf 105015911276699) (lf 105015911276699)) (node (lf 8523604047) (lf 1130485979774369812) (lf 8523604047) (lf 8523604047)) (node (lf 3227941) (lf 6051207677487115059220) (lf 3227941) (lf 3227941))) (node (node (lf 35736342732825) (lf 102260621656088) (lf 35736342732825) (lf 35736342732825)) (node (lf 14161584323) (lf 126458870415456) (lf 14161584323) (lf 14161584323)) (node (lf 2040037) (lf 138001863180320) (lf 2040037) (lf 2040037)) (node (lf 3424599) (lf 7969903248337021779988) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597575) (lf 109960491499544) (lf 7969759136447480545306) (lf 1597575)) (node (lf 24741897609229) (lf 85769021243420) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 8265096213702441074752) (lf 1712209) (lf 1712209)) (node (lf 2007253) (lf 138001460740158) (lf 2007253) (lf 2007253))) (node (node (lf 1433739) (lf 737291) (lf 7969849213937586257956) (lf 1433739)) (node (lf 65425170161687) (lf 1035951066443415592) (lf 65425170161687) (lf 65425170161687)) (node (lf 66526426865689) (lf 9371972933313251541088) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195139) (lf 747674506507845644) (lf 3195139) (lf 3195139))) (node (node (lf 2214797335) (lf 139647305891930) (lf 107764488323140) (lf 2214797335)) (node (lf 35738356244535) (lf 116560447045686) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101264080) (lf 1130517865612050452) (lf 15101264080) (lf 15101264080)) (node (lf 3178801) (lf 7453178241490100633620) (lf 3178801) (lf 3178801))) (node (node (lf 3422904355) (lf 1117009263874179096) (lf 3422904355) (lf 3422904355)) (node (lf 954873085387358340) (lf 9150422830154240180278) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1941613) (lf 101166076616740) (lf 1941613) (lf 1941613)) (node (lf 3391845) (lf 909809593067241494) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630683653) (lf 10470121500) (lf 972868784883023904) (lf 4630683653)) (node (lf 130304007577741) (lf 819749693805658152) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916739) (lf 8265096218100487585864) (lf 14295916739) (lf 14295916739)) (node (lf 17114783927) (lf 138002266046538) (lf 17114783927) (lf 17114783927))) (node (node (lf 3288604689) (lf 17046757502) (lf 101166210400294) (lf 3288604689)) (node (lf 105015642841239) (lf 125355869110316) (lf 105015642841239) (lf 105015642841239)) (node (lf 52233044189211) (lf 138000118751274) (lf 52233044189211) (lf 52233044189211)) (node (lf 3293449) (lf 828755799320117260) (lf 3293449) (lf 3293449))) (node (node (lf 102815008776339) (lf 85767946993688) (lf 936853181466984510) (lf 102815008776339)) (node (lf 105015911309471) (lf 139650460008506) (lf 105015911309471) (lf 105015911309471)) (node (lf 13134604257418382426148) (lf 1103489670912180246) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3309887) (lf 828752501322055700) (lf 3309887) (lf 3309887))) (node (node (lf 88255274378863047984037892) (lf 10469310492) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436416069) (lf 1026920777310224438) (lf 5436416069) (lf 5436416069)) (node (lf 1648386740300070990) (lf 101166210834470) (lf 1648386740300070990) (lf 1648386740300070990)) (node (lf 3482023) (lf 747680007824130070) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1188989885655154692) (lf 123154362794024) (lf 104458302767136) (lf 1188989885655154692)) (node (lf 12819226791) (lf 868392) (lf 12819226791) (lf 12819226791)) (node (lf 121510330671253) (lf 1035937872572366920) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007707) (lf 6272559594774731063308) (lf 1007707) (lf 1007707))) (node (node (lf 14161191059) (lf 1116994971498381370) (lf 855785095679164458) (lf 14161191059)) (node (lf 16644513974) (lf 8265006130714777223212) (lf 16644513974) (lf 16644513974)) (node (lf 6510321693) (lf 1130494775330652172) (lf 6510321693) (lf 6510321693)) (node (lf 3277077) (lf 936849886958714892) (lf 3277077) (lf 3277077))) (node (node (lf 103914386186389) (lf 12482723864) (lf 972888576092618822) (lf 103914386186389)) (node (lf 175926222913568) (lf 136352864600136) (lf 175926222913568) (lf 175926222913568)) (node (lf 65427854647335) (lf 1130507970409906202) (lf 65427854647335) (lf 65427854647335)) (node (lf 3195211) (lf 792714904586289172) (lf 3195211) (lf 3195211))) (node (node (lf 1324114369164148775) (lf 125354795368476) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 99740291233317385788735498) (lf 9371810782835944980538) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 130857723101360) (lf 138000118366250) (lf 130857723101360) (lf 130857723101360)) (node (lf 3219847) (lf 1071957876451164182) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 286739) (lf 85771235328024) (lf 84667093221402) (lf 286739)) (node (lf 10994736881380117200906) (lf 900805694495195164) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6376005711) (lf 9371954898024021098554) (lf 6376005711) (lf 6376005711)) (node (lf 2056419) (lf 138002266783818) (lf 2056419) (lf 2056419))) (node (node (lf 702640716170477700) (lf 12214919222) (lf 828759099465662500) (lf 702640716170477700)) (node (lf 12550856883) (lf 1026930672914726952) (lf 12550856883) (lf 12550856883)) (node (lf 8120901717) (lf 1144037459110920282) (lf 8120901717) (lf 8120901717)) (node (lf 69826975096895) (lf 6272586616372495335436) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1237015) (lf 116557561544788) (lf 972874282441424944) (lf 1237015)) (node (lf 9224227824150620029082) (lf 9150593961442522431532) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690051105) (lf 1103472078591655956) (lf 53332690051105) (lf 53332690051105)) (node (lf 3260711) (lf 7231799298206673846292) (lf 3260711) (lf 3260711))) (node (node (lf 53330676293657) (lf 105560230330392) (lf 53330676293657) (lf 53330676293657)) (node (lf 1017928978064244931) (lf 126459138850916) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 136354878750920) (lf 138002265882656) (lf 136354878750920) (lf 136354878750920)) (node (lf 3440987) (lf 8781623037976501747732) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1335443) (lf 123154362794008) (lf 936849887898239002) (lf 1335443)) (node (lf 11068532859376786292772) (lf 8486511165991677591580) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 15101206735) (lf 1026926274868363328) (lf 15101206735) (lf 15101206735)) (node (lf 991351) (lf 1130517868833275972) (lf 991351) (lf 991351))) (node (node (lf 1695879) (lf 15301927012) (lf 7969903257133114802212) (lf 1695879)) (node (lf 11437512784544503578646) (lf 1117019159478976552) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426767385) (lf 1144037459111002208) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260675) (lf 882782497342226444) (lf 3260675) (lf 3260675))) (node (node (lf 5972959257) (lf 1144037459110920203) (lf 12348801094) (lf 5972959257)) (node (lf 1432179870104240182) (lf 126456051843126) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 7181492323) (lf 1130534358286712852) (lf 7181492323) (lf 7181492323)) (node (lf 3309873) (lf 738671705165398036) (lf 3309873) (lf 3309873))) (node (node (lf 12013838499) (lf 139646433181720) (lf 12013838499) (lf 12013838499)) (node (lf 1026937276696404100) (lf 8486367065097252634678) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 893029) (lf 137999715713060) (lf 893029) (lf 893029)) (node (lf 3539301) (lf 6125057705276382412822) (lf 3539301) (lf 3539301)))) (node (node (node (lf 11074183301) (lf 1008892087498440732) (lf 972870983906312224) (lf 11074183301)) (node (lf 8707709976289488486564) (lf 1035922479140667432) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 102762974726248130400632900) (lf 9371900862525073948744) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1693419988264583256) (lf 134704133816400) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14026940557) (lf 900819990092513334) (lf 101166210596902) (lf 14026940557)) (node (lf 135802505322647) (lf 139649520484396) (lf 135802505322647) (lf 135802505322647)) (node (lf 50033349713947) (lf 138002266234954) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244301) (lf 7674611223571009454092) (lf 3244301) (lf 3244301))) (node (node (lf 837755303000948874) (lf 1116978477548142616) (lf 8781623061066245931070) (lf 837755303000948874)) (node (lf 140200551833775) (lf 123158187999296) (lf 140200551833775) (lf 140200551833775)) (node (lf 13134604257418382180388) (lf 1130514567211335702) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3440961) (lf 7969732111551181389844) (lf 3440961) (lf 3440961))) (node (node (lf 94569074278532) (lf 1116978477548240924) (lf 94569074278532) (lf 94569074278532)) (node (lf 119311039013061) (lf 8486511180285328752694) (lf 119311039013061) (lf 119311039013061)) (node (lf 17114718383) (lf 137999849930790) (lf 17114718383) (lf 17114718383)) (node (lf 3473779) (lf 765694406333644822) (lf 3473779) (lf 3473779)))) (node (node (node (lf 106507) (lf 9329000488) (lf 111055641034784) (lf 106507)) (node (lf 35737416605737) (lf 864791188308672552) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002017000365523092) (lf 1144024264971468872) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1007725) (lf 7231790286609372577804) (lf 1007725) (lf 1007725))) (node (node (lf 12013756563) (lf 1008911876090232843) (lf 7674728333653995716650) (lf 12013756563)) (node (lf 34638576115755) (lf 9371810775139363586092) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101305045) (lf 1130507969470382092) (lf 15101305045) (lf 15101305045)) (node (lf 3293463) (lf 882782497476739084) (lf 3293463) (lf 3293463))) (node (node (lf 103914386137229) (lf 737304) (lf 118753564753990) (lf 103914386137229)) (node (lf 869299194305118384) (lf 125358553464916) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13208400242012120989734) (lf 1130517866014703642) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3457357) (lf 936849887495585812) (lf 3457357) (lf 3457357))) (node (node (lf 819750800901554310) (lf 139648446742556) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 113263322349706) (lf 900822187169611834) (lf 113263322349706) (lf 113263322349706)) (node (lf 974947) (lf 138000118562858) (lf 974947) (lf 974947)) (node (lf 3441021) (lf 882787996645490710) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1106053) (lf 94560952975371) (lf 6493992588950267789338) (lf 1106053)) (node (lf 783720904639398026) (lf 8265096193911231774748) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731147) (lf 9372062984415078187066) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 16845832286) (lf 1859763) (lf 1859763))) (node (node (lf 647185) (lf 12483387450) (lf 882806693040783396) (lf 647185)) (node (lf 12550824083) (lf 1035944469373550632) (lf 12550824083) (lf 12550824083)) (node (lf 6510288921) (lf 126450951569498) (lf 6510288921) (lf 6510288921)) (node (lf 14093884496544902398014) (lf 7231817308207136849932) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 100615985488019) (lf 125351037190155) (lf 909831590682116158) (lf 100615985488019)) (node (lf 12953559227) (lf 9150620983040286703660) (lf 12953559227) (lf 12953559227)) (node (lf 12986944728738600517712) (lf 1130500273425743892) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162411) (lf 675621314274443284) (lf 3162411) (lf 3162411))) (node (node (lf 10625756967207516176400) (lf 109957203165208) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 6778593349) (lf 15435907174) (lf 6778593349) (lf 6778593349)) (node (lf 61030076801099) (lf 16845094944) (lf 61030076801099) (lf 61030076801099)) (node (lf 3277151) (lf 7674539171474529533974) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1089541) (lf 136348502523928) (lf 747687700647411744) (lf 1089541)) (node (lf 97318390292621) (lf 8486529180390187106332) (lf 97318390292621) (lf 97318390292621)) (node (lf 1008921229322158224) (lf 1008911876761583680) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523800631) (lf 138002265882694) (lf 8523800631) (lf 8523800631))) (node (node (lf 7600842271574581133446) (lf 15435874315) (lf 828755801064947750) (lf 7600842271574581133446)) (node (lf 101717107957927) (lf 1144050653250650152) (lf 101717107957927) (lf 101717107957927)) (node (lf 136904298930377) (lf 1144039658134257764) (lf 136904298930377) (lf 136904298930377)) (node (lf 3449251) (lf 972854491231813644) (lf 3449251) (lf 3449251))) (node (node (lf 50031738724379) (lf 1144040758250029158) (lf 1071967774337515594) (lf 50031738724379)) (node (lf 106115691405495) (lf 105565599039546) (lf 106115691405495) (lf 106115691405495)) (node (lf 15369789635) (lf 1103472078725873686) (lf 15369789635) (lf 15369789635)) (node (lf 3522871) (lf 855765297221861396) (lf 3522871) (lf 3522871))) (node (node (lf 15235080355) (lf 1144037459110920216) (lf 15235080355) (lf 15235080355)) (node (lf 6912794691) (lf 8265042165009354391606) (lf 6912794691) (lf 6912794691)) (node (lf 1941677) (lf 134701181026340) (lf 1941677) (lf 1941677)) (node (lf 3457383) (lf 7674584207470803320854) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1237127) (lf 1144000076588236828) (lf 104465953177632) (lf 1237127)) (node (lf 8707709976289488437388) (lf 12482723880) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119311307530437) (lf 1117002666804461640) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130777) (lf 1103512765085892696) (lf 16712130777) (lf 16712130777))) (node (node (lf 1543675923) (lf 1144014369970962486) (lf 7453367402570055188518) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 7084387488397454164012) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584816600607743361050) (lf 666609718516678668) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3211535) (lf 828759097855049740) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236557) (lf 105557411561496) (lf 107758448328772) (lf 18143888236557)) (node (lf 9371810785588751548574) (lf 136352327729216) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15906676901) (lf 137998776385558) (lf 15906676901) (lf 15906676901)) (node (lf 3457347) (lf 747678906701889556) (lf 3457347) (lf 3457347))) (node (node (lf 1026915284114751620) (lf 9150359765465805717532) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 118761216090308) (lf 9371972910223507357750) (lf 118761216090308) (lf 118761216090308)) (node (lf 16040960177) (lf 1130522264866586662) (lf 16040960177) (lf 16040960177)) (node (lf 3375481) (lf 7969786155846221561878) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1155211) (lf 11543085067) (lf 130849266253856) (lf 1155211)) (node (lf 1369129474381414416) (lf 864793387331960872) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 5973270551) (lf 1117009263874228308) (lf 5973270551) (lf 5973270551)) (node (lf 2056413) (lf 7969660049559096819724) (lf 2056413) (lf 2056413))) (node (node (lf 10182728842672787832836) (lf 109957203165195) (lf 855785096081817648) (lf 10182728842672787832836)) (node (lf 11585104751532957909034) (lf 9150485875051465343020) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510338139) (lf 76974068908044) (lf 6510338139) (lf 6510338139)) (node (lf 3293467) (lf 972854491232124940) (lf 3293467) (lf 3293467))) (node (node (lf 990895282651873428) (lf 868376) (lf 972891875030270032) (lf 990895282651873428)) (node (lf 106115490054320) (lf 139652204838996) (lf 106115490054320) (lf 106115490054320)) (node (lf 16040911015) (lf 137999715434528) (lf 16040911015) (lf 16040911015)) (node (lf 3342673) (lf 855765299369590804) (lf 3342673) (lf 3342673))) (node (node (lf 8486322024707295297670) (lf 7379535384781250838556) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6241738821) (lf 8412670162993851039802) (lf 6241738821) (lf 6241738821)) (node (lf 1007699) (lf 134701986136112) (lf 1007699) (lf 1007699)) (node (lf 3359103) (lf 82469680889878) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1597573) (lf 100064618266648) (lf 828753601236353050) (lf 1597573)) (node (lf 1417261) (lf 9371900838335818137628) (lf 1417261) (lf 1417261)) (node (lf 14027448523) (lf 8412616123096857378880) (lf 14027448523) (lf 14027448523)) (node (lf 958565) (lf 1130514569895690302) (lf 958565) (lf 958565))) (node (node (lf 1302673) (lf 13422911560) (lf 972878685588357156) (lf 1302673)) (node (lf 34638307680279) (lf 7114276904) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332287332425) (lf 139646433312858) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204511772862) (lf 7969687071156861091852) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 100066162565254) (lf 136348502523994) (lf 107764488126532) (lf 100066162565254)) (node (lf 12953559197) (lf 9372062976718496792620) (lf 12953559197) (lf 12953559197)) (node (lf 123709890961617) (lf 1130511268542185492) (lf 123709890961617) (lf 123709890961617)) (node (lf 3309867) (lf 828747003763834900) (lf 3309867) (lf 3309867))) (node (node (lf 2885984291) (lf 1144024264971190296) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182403) (lf 17046683754) (lf 125908377182403) (lf 125908377182403)) (node (lf 109412288176133265261609034) (lf 1130496975964553252) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3440993) (lf 792716001010778134) (lf 3440993) (lf 3440993)))) (node (node (node (lf 565253) (lf 774704906874748956) (lf 972867685371379744) (lf 565253)) (node (lf 130303739125901) (lf 1116978477548781596) (lf 130303739125901) (lf 130303739125901)) (node (lf 5704933443) (lf 9371981922920320254016) (lf 5704933443) (lf 5704933443)) (node (lf 17114800375) (lf 16442441798) (lf 17114800375) (lf 17114800375))) (node (node (lf 3288473613) (lf 1138794) (lf 792724798580326438) (lf 3288473613)) (node (lf 135802505339063) (lf 109962706092076) (lf 135802505339063) (lf 135802505339063)) (node (lf 136354006204616) (lf 1144050653250650218) (lf 136354006204616) (lf 136354006204616)) (node (lf 3178761) (lf 8781388846397831544844) (lf 3178761) (lf 3178761))) (node (node (lf 10404369013426366930954) (lf 85764591550488) (lf 1071975470918910040) (lf 10404369013426366930954)) (node (lf 140200686117047) (lf 125356808634426) (lf 140200686117047) (lf 140200686117047)) (node (lf 1035953273856082082) (lf 1130500273559961622) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3522875) (lf 972858889278324756) (lf 3522875) (lf 3522875))) (node (node (lf 1351717) (lf 136347495776280) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 8486457137089800208438) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030076833871) (lf 1103478676869480486) (lf 61030076833871) (lf 61030076833871)) (node (lf 3457387) (lf 747680006213517334) (lf 3457387) (lf 3457387)))) (node (node (node (lf 4899151889) (lf 1138728) (lf 114361557975072) (lf 4899151889)) (node (lf 16040468655) (lf 737320) (lf 16040468655) (lf 16040468655)) (node (lf 117112149942421) (lf 1008916274808094792) (lf 117112149942421) (lf 117112149942421)) (node (lf 1121531563521802424) (lf 5682263784414951669772) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5570256915) (lf 1026922978950807610) (lf 7969930279830390702118) (lf 5570256915)) (node (lf 136902151184567) (lf 8486340038001930223660) (lf 136902151184567) (lf 136902151184567)) (node (lf 761947) (lf 1130485979237498892) (lf 761947) (lf 761947)) (node (lf 3326223) (lf 855785093665898508) (lf 3326223) (lf 3326223))) (node (node (lf 51129505521677) (lf 900814488306286616) (lf 8781587035567761784900) (lf 51129505521677)) (node (lf 1581121) (lf 123158724870216) (lf 1581121) (lf 1581121)) (node (lf 61029808365607) (lf 1130494776270176282) (lf 61029808365607) (lf 61029808365607)) (node (lf 3342663) (lf 828759098391920660) (lf 3342663) (lf 3342663))) (node (node (lf 56627600613411) (lf 109961632350236) (lf 56627600613411) (lf 56627600613411)) (node (lf 7181262915) (lf 864793389076840506) (lf 7181262915) (lf 7181262915)) (node (lf 1941713) (lf 1130500274902138922) (lf 1941713) (lf 1941713)) (node (lf 3473785) (lf 909828289865531414) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1155085) (lf 94564040146955) (lf 1071975465952673824) (lf 1155085)) (node (lf 12953460911) (lf 900825483422728232) (lf 12953460911) (lf 12953460911)) (node (lf 6375923735) (lf 9150621005030519259220) (lf 6375923735) (lf 6375923735)) (node (lf 2007229) (lf 6272568601973985820684) (lf 2007229) (lf 2007229))) (node (node (lf 117108525670547) (lf 1117002668079775816) (lf 972878686393663536) (lf 117108525670547)) (node (lf 105016045559979) (lf 9150539918246993887276) (lf 105016045559979) (lf 105016045559979)) (node (lf 8523620447) (lf 137998105296908) (lf 8523620447) (lf 8523620447)) (node (lf 3244321) (lf 8781559983183671934988) (lf 3244321) (lf 3244321))) (node (node (lf 10671579287) (lf 864791188308672536) (lf 10671579287) (lf 10671579287)) (node (lf 5570650179) (lf 868442) (lf 5570650179) (lf 5570650179)) (node (lf 15504023753) (lf 16443179040) (lf 15504023753) (lf 15504023753)) (node (lf 3473749) (lf 909808493555925012) (lf 3473749) (lf 3473749))) (node (node (lf 3288670245) (lf 864776897476165660) (lf 3288670245) (lf 3288670245)) (node (lf 7315529797) (lf 1026922976333479994) (lf 7315529797) (lf 7315529797)) (node (lf 111830139851395718072385586) (lf 1130517867491098672) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3473791) (lf 972859989193064470) (lf 3473791) (lf 3473791)))))) (node (node (node (node (node (lf 286725) (lf 1105931) (lf 101165404782618) (lf 286725)) (node (lf 10994520700901422022666) (lf 8265042150715703230492) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1695823) (lf 8486511182484352008250) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 138001461477438) (lf 2023651) (lf 2023651))) (node (node (lf 95118293082253) (lf 94567328989228) (lf 828755800930730020) (lf 95118293082253)) (node (lf 864788446912544912) (lf 954873077803057192) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1777753) (lf 1035951066443415642) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 7969669056758351577100) (lf 2089087) (lf 2089087))) (node (node (lf 116558232961156) (lf 1008922874092453972) (lf 7969876242132420296752) (lf 116558232961156)) (node (lf 105015911211163) (lf 94565114265644) (lf 105015911211163) (lf 105015911211163)) (node (lf 12913288357932669026382) (lf 693635714730115092) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3162407) (lf 6493929535256949604372) (lf 3162407) (lf 3162407))) (node (node (lf 53328528777241) (lf 102261695397912) (lf 53328528777241) (lf 53328528777241)) (node (lf 15235326147) (lf 15033253984) (lf 15235326147) (lf 15235326147)) (node (lf 1876169) (lf 7852310560) (lf 1876169) (lf 1876169)) (node (lf 3490135) (lf 909808494898135060) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1204363) (lf 116553869885451) (lf 855785094605422618) (lf 1204363)) (node (lf 59926403964941) (lf 1116978477548650524) (lf 59926403964941) (lf 59926403964941)) (node (lf 6510223433) (lf 954868681233039424) (lf 6510223433) (lf 6510223433)) (node (lf 2023543) (lf 1130534361105285182) (lf 2023543) (lf 2023543))) (node (node (lf 1695883) (lf 1138778) (lf 909817289648947236) (lf 1695883)) (node (lf 65424633159703) (lf 1117015860944044072) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526963769417) (lf 9150621011627589025888) (lf 66526963769417) (lf 66526963769417)) (node (lf 3219847) (lf 765688905285763084) (lf 3219847) (lf 3219847))) (node (node (lf 5972893719) (lf 1026943867054456843) (lf 111063023042630) (lf 5972893719)) (node (lf 69823350956091) (lf 12214550582) (lf 69823350956091) (lf 69823350956091)) (node (lf 123709823844560) (lf 1103500665894404116) (lf 123709823844560) (lf 123709823844560)) (node (lf 3211569) (lf 7674539170375017906196) (lf 3211569) (lf 3211569))) (node (node (lf 6644129827) (lf 1144030862041055256) (lf 6644129827) (lf 6644129827)) (node (lf 1026930679425286276) (lf 9371783759039157452854) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315742821) (lf 138001058660388) (lf 7315742821) (lf 7315742821)) (node (lf 3424613) (lf 936831191234117654) (lf 3424613) (lf 3424613)))) (node (node (node (lf 10000375941) (lf 819740903416971292) (lf 91265773649952) (lf 10000375941)) (node (lf 103915460010125) (lf 94564040146984) (lf 103915460010125) (lf 103915460010125)) (node (lf 14295916691) (lf 8412670170690432434248) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 1130534361910591562) (lf 16577781943) (lf 16577781943))) (node (node (lf 5436088337) (lf 17046683659) (lf 909828290939273254) (lf 5436088337)) (node (lf 100617327796375) (lf 126455380754476) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398212635) (lf 138001460928574) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326217) (lf 7010528436916257636364) (lf 3326217) (lf 3326217))) (node (node (lf 6862900449933387776138) (lf 1026906483658555416) (lf 972881979022819390) (lf 6862900449933387776138)) (node (lf 140200551866551) (lf 109964048269376) (lf 140200551866551) (lf 140200551866551)) (node (lf 13134568224772871192612) (lf 1130511268676403222) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3350935) (lf 7231862348601457147924) (lf 3350935) (lf 3350935))) (node (node (lf 10773348923200854310916) (lf 864776894657396764) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5973286981) (lf 1116992771199811638) (lf 5973286981) (lf 5973286981)) (node (lf 17114718439) (lf 138001058676774) (lf 17114718439) (lf 17114718439)) (node (lf 3359091) (lf 828755799991205910) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1188989886728896516) (lf 123151745089547) (lf 107756837699616) (lf 1188989886728896516)) (node (lf 16040452263) (lf 16643981352) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834406084) (lf 9150620998433449492552) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1007675) (lf 6493920523659648335884) (lf 1007675) (lf 1007675))) (node (node (lf 10403111059) (lf 1144016568994218042) (lf 972878685991010346) (lf 10403111059)) (node (lf 136352328261814) (lf 8412580083304722071596) (lf 136352328261814) (lf 136352328261814)) (node (lf 761941) (lf 1130496974353940492) (lf 761941) (lf 761941)) (node (lf 3162391) (lf 972878683977744396) (lf 3162391) (lf 3162391))) (node (node (lf 121506572230805) (lf 12885426200) (lf 111056983244870) (lf 121506572230805)) (node (lf 106115691421881) (lf 139651399532616) (lf 106115691421881) (lf 106115691421881)) (node (lf 13208400242012121219142) (lf 1130511268944838682) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3260747) (lf 855785094202769428) (lf 3260747) (lf 3260747))) (node (node (lf 1324114369164140578) (lf 126454307012636) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 113263322349706) (lf 7822320309438543102010) (lf 113263322349706) (lf 113263322349706)) (node (lf 958563) (lf 1130514568553513002) (lf 958563) (lf 958563)) (node (lf 3375485) (lf 882787995034877974) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 548883) (lf 9060024344) (lf 936833390257373210) (lf 548883)) (node (lf 102816082665643) (lf 9150485866255372320796) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449747535) (lf 1026922976736215098) (lf 7449747535) (lf 7449747535)) (node (lf 2056403) (lf 138002669437008) (lf 2056403) (lf 2056403))) (node (node (lf 774698310208405636) (lf 12214951990) (lf 792723699068698660) (lf 774698310208405636)) (node (lf 12282388643) (lf 1117002666804314152) (lf 12282388643) (lf 12282388643)) (node (lf 5973385241) (lf 1035953265466703962) (lf 5973385241) (lf 5973385241)) (node (lf 69826438225983) (lf 6493947545257412608012) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1677910035) (lf 1144030862041055243) (lf 972874282844225584) (lf 1677910035)) (node (lf 9224227824150619963546) (lf 1026915280154820652) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332690018385) (lf 1130493676355878932) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309863) (lf 675621312663830548) (lf 3309863) (lf 3309863))) (node (node (lf 10625612834976674545680) (lf 1116998268757737496) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 1613893) (lf 15301689444) (lf 1613893) (lf 1613893)) (node (lf 61030211084363) (lf 138002668584992) (lf 61030211084363) (lf 61030211084363)) (node (lf 3473755) (lf 6125012669280108625942) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1597587) (lf 123154631229464) (lf 972878684917268506) (lf 1597587)) (node (lf 11068532857727317475340) (lf 1008892085552283676) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15101206729) (lf 105560230543424) (lf 15101206729) (lf 15101206729)) (node (lf 8121147447) (lf 1103500669115629636) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433759) (lf 15301640203) (lf 7969930278730879074340) (lf 1433759)) (node (lf 11437512780695877238806) (lf 1144040757645852712) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123709622493385) (lf 9372063005305799114848) (lf 123709622493385) (lf 123709622493385)) (node (lf 3285391) (lf 76970511826956) (lf 3285391) (lf 3285391))) (node (node (lf 1269787) (lf 1144037459983581280) (lf 130854232637510) (lf 1269787)) (node (lf 1432213955031851066) (lf 12214681654) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 6913024067) (lf 1130488178931875862) (lf 6913024067) (lf 6913024067)) (node (lf 3359031) (lf 747678904554356756) (lf 3359031) (lf 3359031))) (node (node (lf 15235063971) (lf 1035951066443415576) (lf 15235063971) (lf 15235063971)) (node (lf 56629748359235) (lf 9150449851752004452406) (lf 56629748359235) (lf 56629748359235)) (node (lf 7315693613) (lf 1130514568150859812) (lf 7315693613) (lf 7315693613)) (node (lf 3359079) (lf 6493992586751244533782) (lf 3359079) (lf 3359079)))) (node (node (node (lf 13221666949) (lf 1008892087766876188) (lf 101166881308704) (lf 13221666949)) (node (lf 8707655931444491223180) (lf 1116987273641295912) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 102762974726248130400632852) (lf 1008916274136957000) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 206716307161204) (lf 138002668699728) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14027202705) (lf 954863185889493046) (lf 1071957877524906022) (lf 14027202705)) (node (lf 135801968320663) (lf 7822239236948668891180) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608357357961290) (lf 138002668888144) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3260685) (lf 7969759128750899150860) (lf 3260685) (lf 3260685))) (node (node (lf 837756402512576650) (lf 1144000075715018776) (lf 909834881834991684) (lf 837756402512576650)) (node (lf 140200551833759) (lf 125357211287616) (lf 140200551833759) (lf 140200551833759)) (node (lf 15369789637) (lf 1130517865746268182) (lf 15369789637) (lf 15369789637)) (node (lf 3506497) (lf 6494001592850987663380) (lf 3506497) (lf 3506497))) (node (node (lf 125355869642914) (lf 1144000075715117084) (lf 125355869642914) (lf 125355869642914)) (node (lf 14027399365) (lf 9150593966940080570422) (lf 14027399365) (lf 14027399365)) (node (lf 1144045712428351662) (lf 1130514568285077542) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3506547) (lf 7231916392896497319958) (lf 3506547) (lf 3506547)))) (node (node (node (lf 221195) (lf 136348502523944) (lf 114354578571296) (lf 221195)) (node (lf 26941055115281) (lf 100061598367784) (lf 26941055115281) (lf 26941055115281)) (node (lf 9003002018649834291348) (lf 9372062992111659581512) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 893021) (lf 666609715362562060) (lf 893021) (lf 893021))) (node (node (lf 14161240211) (lf 1116998269764829248) (lf 936842186350706730) (lf 14161240211)) (node (lf 34638576115739) (lf 7822320301741961707564) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101304989) (lf 1130511268005314572) (lf 15101304989) (lf 15101304989)) (node (lf 3195163) (lf 7674728317161321299980) (lf 3195163) (lf 3195163))) (node (node (lf 121506572181645) (lf 15033171992) (lf 1071975465952673862) (lf 121506572181645)) (node (lf 106115624304824) (lf 126458065109076) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040911075) (lf 137999044821018) (lf 16040911075) (lf 16040911075)) (node (lf 3490125) (lf 972878684514615316) (lf 3490125) (lf 3490125))) (node (node (lf 1035923583015338118) (lf 7379517370382741323804) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436432453) (lf 9150485882748046737466) (lf 5436432453) (lf 5436432453)) (node (lf 974931) (lf 1130534359763107882) (lf 974931) (lf 974931)) (node (lf 3473789) (lf 8781532967083465801750) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1138821) (lf 94567328481304) (lf 828752501724708890) (lf 1138821)) (node (lf 837765199746654346) (lf 8486457122796149047324) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 6375989319) (lf 7822320312737077985344) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 138004682702958) (lf 1728691) (lf 1728691))) (node (node (lf 148439304372234) (lf 12886007872) (lf 101166076182564) (lf 148439304372234)) (node (lf 837769598262853778) (lf 1117009263874179112) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8120901705) (lf 1117019159478976602) (lf 8120901705) (lf 8120901705)) (node (lf 140204310388927) (lf 693631313126834188) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 819742003734659206) (lf 126452897726554) (lf 972881985465417790) (lf 819742003734659206)) (node (lf 12685107373) (lf 9371981911925203976236) (lf 12685107373) (lf 12685107373)) (node (lf 12986944728738600517664) (lf 134702523645972) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3195179) (lf 6051225691885624573972) (lf 3195179) (lf 3195179))) (node (node (lf 87046201075363972785569808) (lf 1008916274136809496) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 55531042054213) (lf 136354877866086) (lf 55531042054213) (lf 55531042054213)) (node (lf 61030076801067) (lf 138004682096672) (lf 61030076801067) (lf 61030076801067)) (node (lf 3318163) (lf 738672804677025814) (lf 3318163) (lf 3318163)))) (node (node (node (lf 106501) (lf 139647037456408) (lf 792723697592205344) (lf 106501)) (node (lf 130304007577771) (lf 1026906484061798428) (lf 130304007577771) (lf 130304007577771)) (node (lf 1728595) (lf 9150593972437638709312) (lf 1728595) (lf 1728595)) (node (lf 974951) (lf 134704133701702) (lf 974951) (lf 974951))) (node (node (lf 1187857) (lf 15436177510) (lf 7231889380094826070054) (lf 1187857)) (node (lf 101717107957911) (lf 100067101294636) (lf 101717107957911) (lf 101717107957911)) (node (lf 1117015867454554312) (lf 9372063007504822370404) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3514795) (lf 828752500785184780) (lf 3514795) (lf 3514795))) (node (node (lf 50031738707987) (lf 1144040757645852683) (lf 972891881070067792) (lf 50031738707987)) (node (lf 140200686117051) (lf 109963645616186) (lf 140200686117051) (lf 140200686117051)) (node (lf 15369789603) (lf 1130493676490096662) (lf 15369789603) (lf 15369789603)) (node (lf 3391803) (lf 882786895388737556) (lf 3391803) (lf 3391803))) (node (node (lf 12013887651) (lf 126450951569432) (lf 12013887651) (lf 12013887651)) (node (lf 12027736546106405347394) (lf 9150485880549023481910) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 15906676909) (lf 137999715909668) (lf 15906676909) (lf 15906676909)) (node (lf 3359083) (lf 7969732112650693017622) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1368199) (lf 94567328481320) (lf 107764488110112) (lf 1368199)) (node (lf 11879702699) (lf 12885426216) (lf 11879702699) (lf 11879702699)) (node (lf 119311307530389) (lf 1144024264971337800) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712130745) (lf 1130534362850115672) (lf 16712130745) (lf 16712130745))) (node (node (lf 1812111379) (lf 864793387331960843) (lf 7969876236634862157862) (lf 1812111379)) (node (lf 9076626847213796245654) (lf 7379535393577343860780) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810525) (lf 1103463281961631756) (lf 1810525) (lf 1810525)) (node (lf 3244303) (lf 792710504929165324) (lf 3244303) (lf 3244303))) (node (node (lf 51129505521691) (lf 123151745089560) (lf 1071964470836248644) (lf 51129505521691)) (node (lf 9371810785588751483038) (lf 139650862661696) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15369543845) (lf 1130534358420930582) (lf 15369543845) (lf 15369543845)) (node (lf 3195205) (lf 7969741118750436147220) (lf 3195205) (lf 3195205))) (node (node (lf 125355869642884) (lf 100066027552796) (lf 125355869642884) (lf 125355869642884)) (node (lf 1663051) (lf 9150620988537844842550) (lf 1663051) (lf 1663051)) (node (lf 1958097) (lf 134701315244070) (lf 1958097) (lf 1958097)) (node (lf 3408249) (lf 855785094336987158) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1269899) (lf 11543863340) (lf 972888576092618784) (lf 1269899)) (node (lf 1369129474381381648) (lf 102260621656104) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 6376022087) (lf 1144030862041104468) (lf 6376022087) (lf 6376022087)) (node (lf 2056381) (lf 666609716973174796) (lf 2056381) (lf 2056381))) (node (node (lf 83418980732527781374738436) (lf 1008916276754251848) (lf 882806693846089776) (lf 83418980732527781374738436)) (node (lf 11585104751532957909018) (lf 9371846803936382615596) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332690034767) (lf 137998105100300) (lf 53332690034767) (lf 53332690034767)) (node (lf 3375389) (lf 76972122750988) (lf 3375389) (lf 3375389))) (node (node (lf 990895282651873420) (lf 16643981336) (lf 1071971067906211920) (lf 990895282651873420)) (node (lf 1597507) (lf 15033172058) (lf 1597507) (lf 1597507)) (node (lf 1108016365720846502) (lf 137999849668640) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3375445) (lf 882786895523250196) (lf 3375445) (lf 3375445))) (node (node (lf 26940786663461) (lf 7379562406379015110684) (lf 26940786663461) (lf 26940786663461)) (node (lf 7315480645) (lf 8486457139288823463994) (lf 7315480645) (lf 7315480645)) (node (lf 811091) (lf 138000521019440) (lf 811091) (lf 811091)) (node (lf 3383707) (lf 1071939182068809750) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138823) (lf 105562176487448) (lf 6494019610548032061466) (lf 1138823)) (node (lf 26941055131685) (lf 1008892084881145884) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040730831) (lf 8486403099391829803072) (lf 16040730831) (lf 16040730831)) (node (lf 958549) (lf 1130517868430622782) (lf 958549) (lf 958549))) (node (node (lf 1433745) (lf 14228185172) (lf 101166076379172) (lf 1433745)) (node (lf 30239992635415) (lf 136347495645224) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769429) (lf 1144050653250650202) (lf 66526963769429) (lf 66526963769429)) (node (lf 140204511707326) (lf 693631314737446924) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 819742003734659206) (lf 136348770959450) (lf 909834889216999492) (lf 819742003734659206)) (node (lf 12684992669) (lf 102266795671606) (lf 12684992669) (lf 12684992669)) (node (lf 123709823844560) (lf 134700107087892) (lf 123709823844560) (lf 123709823844560)) (node (lf 3326251) (lf 7010456383720266088468) (lf 3326251) (lf 3326251))) (node (node (lf 2886000675) (lf 1008922871206674456) (lf 2886000675) (lf 2886000675)) (node (lf 125908377215173) (lf 139654620758136) (lf 125908377215173) (lf 125908377215173)) (node (lf 109412288176133265261609002) (lf 1103478676735262756) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3490145) (lf 101165136347158) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1409392645) (lf 774704907143184412) (lf 792724797103849504) (lf 1409392645)) (node (lf 103915728511141) (lf 1144000075715657756) (lf 103915728511141) (lf 103915728511141)) (node (lf 745555) (lf 1116998268758081600) (lf 745555) (lf 745555)) (node (lf 16712130791) (lf 16845094982) (lf 16712130791) (lf 16712130791))) (node (node (lf 270353) (lf 16644104312) (lf 7969786164642314584102) (lf 270353)) (node (lf 101717107859607) (lf 116559775957036) (lf 101717107859607) (lf 101717107859607)) (node (lf 136354476007624) (lf 137998776573974) (lf 136354476007624) (lf 136354476007624)) (node (lf 3211529) (lf 828753600296828940) (lf 3211529) (lf 3211529))) (node (node (lf 10404369013426299748362) (lf 10469212184) (lf 130854232637534) (lf 10404369013426299748362)) (node (lf 140200686117039) (lf 126456320278586) (lf 140200686117039) (lf 140200686117039)) (node (lf 1876069) (lf 134702523662358) (lf 1876069) (lf 1876069)) (node (lf 3211583) (lf 81370168950804) (lf 3211583) (lf 3211583))) (node (node (lf 55528357404707) (lf 139646433312792) (lf 55528357404707) (lf 55528357404707)) (node (lf 4899528773) (lf 954863183674900534) (lf 4899528773) (lf 4899528773)) (node (lf 69826438324303) (lf 1130500274633703462) (lf 69826438324303) (lf 69826438324303)) (node (lf 3285391) (lf 7453232285785140805654) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4899282961) (lf 102263909990440) (lf 118759604551712) (lf 4899282961)) (node (lf 11745452199) (lf 15033172008) (lf 11745452199) (lf 11745452199)) (node (lf 121510599237829) (lf 9150593976835685220424) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056315) (lf 666609712812425228) (lf 2056315) (lf 2056315))) (node (node (lf 10134659219) (lf 1035930177937129530) (lf 972868785286086694) (lf 10134659219)) (node (lf 12886417590) (lf 837764095804915756) (lf 12886417590) (lf 12886417590)) (node (lf 6241869853) (lf 1130488178260787212) (lf 6241869853) (lf 6241869853)) (node (lf 3178773) (lf 882806691430170636) (lf 3178773) (lf 3178773))) (node (node (lf 10478164982626875817996) (lf 1035922479140667416) (lf 972885277960503364) (lf 10478164982626875817996)) (node (lf 35738356162593) (lf 125357748158536) (lf 35738356162593) (lf 35738356162593)) (node (lf 56631493189671) (lf 1130496975293464602) (lf 56631493189671) (lf 56631493189671)) (node (lf 3408201) (lf 7010555462912068419604) (lf 3408201) (lf 3408201))) (node (node (lf 56628540153895) (lf 116558702215196) (lf 56628540153895) (lf 56628540153895)) (node (lf 7181393995) (lf 8265006138411358617658) (lf 7181393995) (lf 7181393995)) (node (lf 1941681) (lf 138001058709546) (lf 1941681) (lf 1941681)) (node (lf 3506553) (lf 936849887629803542) (lf 3506553) (lf 3506553)))) (node (node (node (lf 24740957921293) (lf 94567328858156) (lf 6272640672762163413028) (lf 24740957921293)) (node (lf 106114751766673) (lf 105559156588584) (lf 106114751766673) (lf 106114751766673)) (node (lf 7986733079) (lf 1117009263874359380) (lf 7986733079) (lf 7986733079)) (node (lf 1941725) (lf 7231799293808627335180) (lf 1941725) (lf 1941725))) (node (node (lf 117108525670533) (lf 1144024265575612488) (lf 101166881685552) (lf 117108525670533)) (node (lf 105016045559963) (lf 9371900847131911159852) (lf 105016045559963) (lf 105016045559963)) (node (lf 6376087631) (lf 1130534357749841932) (lf 6376087631) (lf 6376087631)) (node (lf 3277089) (lf 1071933684510867468) (lf 3277089) (lf 3277089))) (node (node (lf 12819095707) (lf 954863182198259736) (lf 12819095707) (lf 12819095707)) (node (lf 6644392003) (lf 16643981402) (lf 6644392003) (lf 6644392003)) (node (lf 2040039) (lf 12349038624) (lf 2040039) (lf 2040039)) (node (lf 3490133) (lf 936830091722801172) (lf 3490133) (lf 3490133))) (node (node (lf 1333091880732508196) (lf 9150449837458353291292) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 5436383245) (lf 1035930175722438714) (lf 5436383245) (lf 5436383245)) (node (lf 2023669) (lf 1103500667773452336) (lf 2023669) (lf 2023669)) (node (lf 3506559) (lf 8781623039076013375510) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 548869) (lf 123154362793995) (lf 855768595756744730) (lf 548869)) (node (lf 10994736873683535806474) (lf 8412616103305648078876) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 5436465227) (lf 1008908578226700346) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 16443179078) (lf 2023635) (lf 2023635))) (node (node (lf 95118293049477) (lf 1116987274916986924) (lf 765702101304426532) (lf 95118293049477)) (node (lf 1466419) (lf 109957203165224) (lf 1466419) (lf 1466419)) (node (lf 6510288981) (lf 123152416637018) (lf 6510288981) (lf 6510288981)) (node (lf 69826975227999) (lf 6051225687487578062860) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 954848892909928580) (lf 1026937269984591883) (lf 909823886718713904) (lf 954848892909928580)) (node (lf 102816351084699) (lf 1116987273641672748) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843297) (lf 1130488178797658132) (lf 1843297) (lf 1843297)) (node (lf 3211559) (lf 828744804740546580) (lf 3211559) (lf 3211559))) (node (node (lf 53328528777233) (lf 1144016568389681176) (lf 53328528777233) (lf 53328528777233)) (node (lf 14161633475) (lf 136354475212896) (lf 14161633475) (lf 14161633475)) (node (lf 16711983305) (lf 16442245152) (lf 16711983305) (lf 16711983305)) (node (lf 3359067) (lf 7969930269934786052116) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335435) (lf 116557561364504) (lf 882806692369694746) (lf 1335435)) (node (lf 26941055082509) (lf 1144000075715526684) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396644407632502259728) (lf 9150539929242110165056) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523817079) (lf 134703328313412) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302663) (lf 15033491552) (lf 936838887815823396) (lf 1302663)) (node (lf 11437260579116744491030) (lf 1144037459110920232) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 53332287234073) (lf 9371981940512506298464) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227907) (lf 101164465258508) (lf 3227907) (lf 3227907))) (node (node (lf 2214797333) (lf 123152416636939) (lf 114361557975110) (lf 2214797333)) (node (lf 69823350956087) (lf 123157516910646) (lf 69823350956087) (lf 69823350956087)) (node (lf 6913040483) (lf 972858891627593748) (lf 6913040483) (lf 6913040483)) (node (lf 3244337) (lf 7969687075554907602964) (lf 3244337) (lf 3244337))) (node (node (lf 11208532131) (lf 123151745499160) (lf 11208532131) (lf 11208532131)) (node (lf 8412670170696942895236) (lf 7379562420672666271798) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 893035) (lf 1130507971080994852) (lf 893035) (lf 893035)) (node (lf 3457381) (lf 972859988789952534) (lf 3457381) (lf 3457381)))) (node (node (node (lf 11074117765) (lf 954848892238331932) (lf 101166478606368) (lf 11074117765)) (node (lf 130303739076749) (lf 1008900880973791272) (lf 130303739076749) (lf 130303739076749)) (node (lf 116562394103954) (lf 954873079279550536) (lf 116562394103954) (lf 116562394103954)) (node (lf 1144050661371723958) (lf 1103500669920936016) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 5436219409) (lf 837769595577647158) (lf 936849888703545382) (lf 5436219409)) (node (lf 105015642742935) (lf 11543593004) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909905947) (lf 138001863581764) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178765) (lf 765688907164893196) (lf 3178765) (lf 3178765))) (node (node (lf 711654513434574986) (lf 1035913683047514136) (lf 7969903271426765963326) (lf 711654513434574986)) (node (lf 140200551866543) (lf 116561118134336) (lf 140200551866543) (lf 140200551866543)) (node (lf 13134604253569890156580) (lf 134700241305622) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3375425) (lf 738671707447132180) (lf 3375425) (lf 3375425))) (node (node (lf 125905692565667) (lf 900805692213231644) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973352521) (lf 1144014369366687798) (lf 5973352521) (lf 5973352521)) (node (lf 16040911055) (lf 1130507971215212582) (lf 16040911055) (lf 16040911055)) (node (lf 3391859) (lf 765694404723032086) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1188989886728962064) (lf 126452897726504) (lf 972885277557686304) (lf 1188989886728962064)) (node (lf 16040583343) (lf 17046683688) (lf 16040583343) (lf 16040583343)) (node (lf 9003002018649834406036) (lf 9371981927318366765128) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2089211) (lf 828743704692031500) (lf 2089211) (lf 2089211))) (node (node (lf 12013723795) (lf 1144016569262653498) (lf 7969849217236121141290) (lf 12013723795)) (node (lf 16644571321) (lf 8486367059599694495788) (lf 16644571321) (lf 16644571321)) (node (lf 6241820701) (lf 1130500272888872972) (lf 6241820701) (lf 6241820701)) (node (lf 3227927) (lf 855760899712466956) (lf 3227927) (lf 3227927))) (node (node (lf 103914386186381) (lf 13422362648) (lf 1071967769371164742) (lf 103914386186381)) (node (lf 106115691389105) (lf 14227816532) (lf 106115691389105) (lf 106115691389105)) (node (lf 13208400242012121219110) (lf 137999044624410) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3342667) (lf 882806691967041556) (lf 3342667) (lf 3342667))) (node (node (lf 100617059360931) (lf 10469851164) (lf 100617059360931) (lf 100617059360931)) (node (lf 13826089098) (lf 900822186095870010) (lf 13826089098) (lf 13826089098)) (node (lf 958547) (lf 1130517867088445482) (lf 958547) (lf 958547)) (node (lf 3391869) (lf 7674728322658879438870) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 548899) (lf 2684551179) (lf 972862187813208090) (lf 548899)) (node (lf 102815948431523) (lf 9371846795140289593372) (lf 102815948431523) (lf 102815948431523)) (node (lf 5302214727) (lf 9371981919621785370682) (lf 5302214727) (lf 5302214727)) (node (lf 2056371) (lf 134704671424600) (lf 2056371) (lf 2056371))) (node (node (lf 774704907479523466) (lf 12483354682) (lf 7969786163542802956324) (lf 774704907479523466)) (node (lf 12282388627) (lf 1008922871206674472) (lf 12282388627) (lf 12282388627)) (node (lf 6510288969) (lf 125351439925338) (lf 6510288969) (lf 6510288969)) (node (lf 14093884496544902529118) (lf 828747003226963980) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3691192343) (lf 123151745499147) (lf 882809992917844030) (lf 3691192343)) (node (lf 9224218816401005428890) (lf 9150611975841031946284) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690018337) (lf 1130494775867523092) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326247) (lf 7674521155976508391444) (lf 3326247) (lf 3326247))) (node (node (lf 10625756950164750401552) (lf 1144019866924613656) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 4899512387) (lf 136354743648356) (lf 4899512387) (lf 4899512387)) (node (lf 61030211084331) (lf 134704670638112) (lf 61030211084331) (lf 61030211084331)) (node (lf 3490139) (lf 6272586621870053474326) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597603) (lf 126452897726488) (lf 101165405290522) (lf 1597603)) (node (lf 11068532859376786243596) (lf 9150593952646429409308) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14027399313) (lf 1144019866924826688) (lf 14027399313) (lf 14027399313)) (node (lf 8523800679) (lf 138001863393348) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695903) (lf 15301959780) (lf 972867685774458916) (lf 1695903)) (node (lf 11437512784544503480342) (lf 136347495776296) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 136904298930389) (lf 9371981942711529554020) (lf 136904298930389) (lf 136904298930389)) (node (lf 3318163) (lf 909804095509102604) (lf 3318163) (lf 3318163))) (node (node (lf 32437539397651) (lf 125351439925259) (lf 936859785516154954) (lf 32437539397651)) (node (lf 1432213955031851062) (lf 136351656640566) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 7181459523) (lf 82471224082454) (lf 7181459523) (lf 7181459523)) (node (lf 3408183) (lf 792714901499150356) (lf 3408183) (lf 3408183))) (node (node (lf 11476983971) (lf 123152416636952) (lf 11476983971) (lf 11476983971)) (node (lf 5302198343) (lf 9371810780636921724982) (lf 5302198343) (lf 5302198343)) (node (lf 892973) (lf 1130517866685792292) (lf 892973) (lf 892973)) (node (lf 3408231) (lf 828752501456273430) (lf 3408231) (lf 3408231)))) (node (node (node (lf 13221798021) (lf 85771235967004) (lf 96761721258016) (lf 13221798021)) (node (lf 8707709976289488486540) (lf 1144008871808172072) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 102762974726246480931749908) (lf 1026930672914874440) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1693419988264583256) (lf 1130534362313244752) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 114361021636748) (lf 100064886997046) (lf 7969849215037097885734) (lf 114361021636748)) (node (lf 7010591510958326464662) (lf 8412535047308448284716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357961242) (lf 16845283422) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293453) (lf 765688908775505932) (lf 3293453) (lf 3293453))) (node (node (lf 1286173) (lf 94560953106456) (lf 936856480001867844) (lf 1286173)) (node (lf 7084410014100092207262) (lf 126456722931776) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15369789605) (lf 1103500666028621846) (lf 15369789605) (lf 15369789605)) (node (lf 3522881) (lf 828753600833699860) (lf 3522881) (lf 3522881))) (node (node (lf 1026915284114751620) (lf 94568469331996) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564270277) (lf 9371954895824997842998) (lf 14564270277) (lf 14564270277)) (node (lf 1958125) (lf 1130517866820010022) (lf 1958125) (lf 1958125)) (node (lf 3539315) (lf 792716002487304214) (lf 3539315) (lf 3539315)))) (node (node (node (lf 352267) (lf 136348770959400) (lf 118753161953312) (lf 352267)) (node (lf 11215908654132547092496) (lf 1035927976698888232) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 6376071239) (lf 1008922871206723668) (lf 6376071239) (lf 6376071239)) (node (lf 1711434936395595868) (lf 7453151215494289850380) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1220629) (lf 1144019867529101376) (lf 7969903260431649685546) (lf 1220629)) (node (lf 34638576050203) (lf 8265042159511796252716) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832803997) (lf 76973666254860) (lf 14832803997) (lf 14832803997)) (node (lf 3244315) (lf 909804095509413900) (lf 3244315) (lf 3244315))) (node (node (lf 846763051944411276) (lf 15301640216) (lf 130849266450502) (lf 846763051944411276)) (node (lf 106115624304816) (lf 14227947604) (lf 106115624304816) (lf 106115624304816)) (node (lf 15504007335) (lf 1130534358689366042) (lf 15504007335) (lf 15504007335)) (node (lf 3178833) (lf 101165002637332) (lf 3178833) (lf 3178833))) (node (node (lf 1035927981061849222) (lf 8486322014807327686684) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6241787979) (lf 9371846811632964010042) (lf 6241787979) (lf 6241787979)) (node (lf 974899) (lf 138001058758704) (lf 974899) (lf 974899)) (node (lf 3506557) (lf 936831191234428950) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1204357) (lf 1105944) (lf 7969732114849716273178) (lf 1204357)) (node (lf 837764100167843978) (lf 954848890023739420) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7449731143) (lf 900825484630753344) (lf 7449731143) (lf 7449731143)) (node (lf 9224480056518695862450) (lf 1130511271360757822) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1187979) (lf 12885426187) (lf 909828290805055524) (lf 1187979)) (node (lf 1499191) (lf 1144030862041055272) (lf 1499191) (lf 1499191)) (node (lf 5973286937) (lf 1144040757645852762) (lf 5973286937) (lf 5973286937)) (node (lf 140204511772910) (lf 7453178237092054122508) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 86871553228934) (lf 9060565082) (lf 104465953439806) (lf 86871553228934)) (node (lf 12685107357) (lf 1116987273641803820) (lf 12685107357) (lf 12685107357)) (node (lf 12986944728738332016672) (lf 138001058529300) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3244331) (lf 6125012668180596998164) (lf 3244331) (lf 3244331))) (node (node (lf 1335331) (lf 1026930672914726936) (lf 1335331) (lf 1335331)) (node (lf 6778691653) (lf 139653412798566) (lf 6778691653) (lf 6778691653)) (node (lf 61030076604459) (lf 1103473179177041956) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375457) (lf 747680004065984534) (lf 3375457) (lf 3375457)))) (node (node (node (lf 172037) (lf 139647305891864) (lf 101166075904032) (lf 172037)) (node (lf 103915460059301) (lf 9371972895929856196636) (lf 103915460059301) (lf 103915460059301)) (node (lf 696403) (lf 1026926275271098432) (lf 696403) (lf 696403)) (node (lf 7986798647) (lf 138002668585030) (lf 7986798647) (lf 7986798647))) (node (node (lf 139277) (lf 1106026) (lf 7969759143044550311974) (lf 139277)) (node (lf 105015777091751) (lf 102266124582956) (lf 105015777091751) (lf 105015777091751)) (node (lf 123159866671304) (lf 1144040757645885542) (lf 123159866671304) (lf 123159866671304)) (node (lf 3547567) (lf 738667309400621068) (lf 3547567) (lf 3547567))) (node (node (lf 10404224881745549475850) (lf 136348770959466) (lf 114361558089808) (lf 10404224881745549475850)) (node (lf 106115691372719) (lf 12482986042) (lf 106115691372719) (lf 106115691372719)) (node (lf 15504007363) (lf 1130494776001740822) (lf 15504007363) (lf 15504007363)) (node (lf 3440955) (lf 81368558338068) (lf 3440955) (lf 3440955))) (node (node (lf 15235113123) (lf 1117019159478976536) (lf 15235113123) (lf 15235113123)) (node (lf 1646665) (lf 8265096208204882935862) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 1130534359360454692) (lf 1957999) (lf 1957999)) (node (lf 3391851) (lf 6494001593950499291158) (lf 3391851) (lf 3391851)))) (node (node (node (lf 2751668229) (lf 1105960) (lf 12348604448) (lf 2751668229)) (node (lf 11879702695) (lf 13422362664) (lf 11879702695) (lf 11879702695)) (node (lf 121510330785989) (lf 8412724213885960978504) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905775325369) (lf 138004682096734) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1812127763) (lf 102263641817146) (lf 936839987327451174) (lf 1812127763)) (node (lf 9076653869361651826838) (lf 837764094731173932) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321755) (lf 666609718919331852) (lf 6510321755) (lf 6510321755)) (node (lf 3260687) (lf 7453277316283856453644) (lf 3260687) (lf 3260687))) (node (node (lf 15944730714125) (lf 136347495235608) (lf 7969930296323065118788) (lf 15944730714125)) (node (lf 9371810785588483047582) (lf 116561655005256) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 9003074083391570215076) (lf 137999044313114) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227975) (lf 747678908312502292) (lf 3227975) (lf 3227975))) (node (node (lf 1368103) (lf 102265050841116) (lf 1368103) (lf 1368103)) (node (lf 6107553867) (lf 9371981917422762115126) (lf 6107553867) (lf 6107553867)) (node (lf 1958065) (lf 137999850127398) (lf 1958065) (lf 1958065)) (node (lf 3424633) (lf 882806692101259286) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1400971) (lf 837764098019508268) (lf 972891874627551264) (lf 1400971)) (node (lf 106114751783085) (lf 102261695397928) (lf 106114751783085) (lf 106114751783085)) (node (lf 5570617367) (lf 9150593983432754987092) (lf 5570617367) (lf 5570617367)) (node (lf 2007277) (lf 8781316788803793485836) (lf 2007277) (lf 2007277))) (node (node (lf 10182981044251920580612) (lf 1035937874518523976) (lf 101166881488944) (lf 10182981044251920580612)) (node (lf 11585104751532957843482) (lf 954857685043019820) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 69825498701915) (lf 1130514566540247052) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178785) (lf 7674755338759085572108) (lf 3178785) (lf 3178785))) (node (node (lf 8117414155484147122316) (lf 17046683672) (lf 1071975465952723032) (lf 8117414155484147122316)) (node (lf 4765294659) (lf 15301640282) (lf 4765294659) (lf 4765294659)) (node (lf 1892581) (lf 138000118136864) (lf 1892581) (lf 1892581)) (node (lf 3391829) (lf 7969876226739257507860) (lf 3391829) (lf 3391829))) (node (node (lf 2751782949) (lf 8265006121918684200988) (lf 2751782949) (lf 2751782949)) (node (lf 5033730061) (lf 9150539925943575281722) (lf 5033730061) (lf 5033730061)) (node (lf 811059) (lf 1130514568956166192) (lf 811059) (lf 811059)) (node (lf 3408255) (lf 7969903249436533407766) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1204359) (lf 109960223064088) (lf 828755800259641370) (lf 1204359)) (node (lf 26941055131661) (lf 1026906483659063324) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 900825485704495168) (lf 16040714443) (lf 16040714443)) (node (lf 2040053) (lf 1103500668712976446) (lf 2040053) (lf 2040053))) (node (node (lf 1695889) (lf 14227767307) (lf 1071957877390688292) (lf 1695889)) (node (lf 34638307581975) (lf 139646433181736) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287332377) (lf 8486529217773582450784) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162371) (lf 8781343810401557757964) (lf 3162371) (lf 3162371))) (node (node (lf 18143619768341) (lf 139647037456474) (lf 936856486981271620) (lf 18143619768341)) (node (lf 864795044787617948) (lf 105565330604086) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15101296856) (lf 137998641971220) (lf 15101296856) (lf 15101296856)) (node (lf 3391789) (lf 7231817312605183361044) (lf 3391789) (lf 3391789))) (node (node (lf 3422871587) (lf 1035944469373550616) (lf 3422871587) (lf 3422871587)) (node (lf 125908377182341) (lf 837769592289312822) (lf 125908377182341) (lf 125908377182341)) (node (lf 109412288167125515646877738) (lf 1130500274499485732) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3514795) (lf 882787994900365334) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483134469) (lf 10470088732) (lf 101166210138144) (lf 2483134469)) (node (lf 97318390243469) (lf 9372062967922403770396) (lf 97318390243469) (lf 97318390243469)) (node (lf 680003) (lf 1144019866924957760) (lf 680003) (lf 680003)) (node (lf 16712130743) (lf 138004682096710) (lf 16712130743) (lf 16712130743))) (node (node (lf 401425) (lf 16643981323) (lf 855785095410728998) (lf 401425)) (node (lf 135802102669479) (lf 11543461932) (lf 135802102669479) (lf 135802102669479)) (node (lf 1117015867454554312) (lf 137999045009434) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3227913) (lf 747674508655378444) (lf 3227913) (lf 3227913))) (node (node (lf 102815008792731) (lf 819740897712504856) (lf 882809985267433534) (lf 102815008792731)) (node (lf 140200686117023) (lf 12483117114) (lf 140200686117023) (lf 140200686117023)) (node (lf 55531981545509) (lf 138001058545686) (lf 55531981545509) (lf 55531981545509)) (node (lf 3244351) (lf 6125057704176870785044) (lf 3244351) (lf 3244351))) (node (node (lf 55528357437477) (lf 1144050653250650136) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436416071) (lf 9150539923744552026166) (lf 5436416071) (lf 5436416071)) (node (lf 69826438291535) (lf 101166210785318) (lf 69826438291535) (lf 69826438291535)) (node (lf 3309935) (lf 7674593214670058078230) (lf 3309935) (lf 3309935)))) (node (node (node (lf 4899282969) (lf 105562176487464) (lf 12348801056) (lf 4899282969)) (node (lf 12819226795) (lf 15301640232) (lf 12819226795) (lf 12819226795)) (node (lf 121510599237781) (lf 9371954905720602493000) (lf 121510599237781) (lf 121510599237781)) (node (lf 1040507) (lf 6051198665889813790732) (lf 1040507) (lf 1040507))) (node (node (lf 10403094675) (lf 1035930178205564986) (lf 828759099868315690) (lf 10403094675)) (node (lf 136352328261814) (lf 9371783753541599313964) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321749) (lf 137998104789004) (lf 6510321749) (lf 6510321749)) (node (lf 3195157) (lf 101164465569804) (lf 3195157) (lf 3195157))) (node (node (lf 10478164980977407000588) (lf 1116987273641295896) (lf 8781623064364780814404) (lf 10478164980977407000588)) (node (lf 175926223028272) (lf 126457259802696) (lf 175926223028272) (lf 175926223028272)) (node (lf 65428391780391) (lf 1130500273828397082) (lf 65428391780391) (lf 65428391780391)) (node (lf 3457353) (lf 792714902975676436) (lf 3457353) (lf 3457353))) (node (node (lf 1324087979945549858) (lf 10469720092) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 58829174300739) (lf 8486367067296275890234) (lf 58829174300739) (lf 58829174300739)) (node (lf 15906513073) (lf 1130507971483648042) (lf 15906513073) (lf 15906513073)) (node (lf 3539321) (lf 972878684648833046) (lf 3539321) (lf 3539321)))) (node (node (node (lf 24740957888517) (lf 1008900883591462956) (lf 828753601907441700) (lf 24740957888517)) (node (lf 12953460909) (lf 1008911876090232872) (lf 12953460909) (lf 12953460909)) (node (lf 12618104422856315781190) (lf 1144030862041235540) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 1941693) (lf 675616914617319436) (lf 1941693) (lf 1941693))) (node (node (lf 85771907383428) (lf 116557292978260) (lf 1071957878195994672) (lf 85771907383428)) (node (lf 103916399583387) (lf 1008900880974168108) (lf 103916399583387) (lf 103916399583387)) (node (lf 8523604059) (lf 1103464382010146836) (lf 8523604059) (lf 8523604059)) (node (lf 3293473) (lf 5682272796012252938260) (lf 3293473) (lf 3293473))) (node (node (lf 12819095703) (lf 1144014369366392856) (lf 12819095703) (lf 12819095703)) (node (lf 97322144410151951708749891) (lf 17046683738) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1892553) (lf 16845832224) (lf 1892553) (lf 1892553)) (node (lf 3359063) (lf 972858889278636052) (lf 3359063) (lf 3359063))) (node (node (lf 1400875) (lf 9371810766343270563868) (lf 1400875) (lf 1400875)) (node (lf 12249124504285802479684) (lf 102261695660090) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 2007267) (lf 134701986332720) (lf 2007267) (lf 2007267)) (node (lf 3539327) (lf 738675003700281370) (lf 3539327) (lf 3539327)))))))
set_option maxRecDepth 524288 in
private def p38421 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x365491180c3012a1b543548709241e37640fc922d129e498e1ad829706a14986039808aa4bf488c72b520f80aa098c0d3920f03d5497613791b903bd496e3f08704a49b33f46ca80b900d6496c0bf817d1cae35546b781532499496e0fa925704b219a4333923f06a949663f186eca4af19d43388669049e094c03b825f24ab06a410c52538fc61b4a0fac1f51c29494637b818ea49f19a4333835501660d6c202818d248b025491486f6a44f19a40a4c0750291487e913815300e633f2356c60f0c06014c02a82d5243d07d691e8ded0cd2199c0fa801d003e026405380a924260d546b783671b2a489c3568e0283eb19a4333924503ea380c1b38355243b026c14241f5a47a37b40fa821d1b6e087c67e804700e649143348d950d5a053c044809b243a052414b82b9056e35bc6aa8dd901ae067492146ad818601bc356817f02fa395c6aa8d6f249b488c925c12301ae025436886d30d421a9437b86ed031e13cc09c46ad8cd2199c1ac835505720adc1ad8d551bb2048c356524982fa484a922c1f5247a37b43348667013a028c056826304b23764701821d043e36dc67e80470112053c922835106b636543568127024634ac6aa924781ba0452356c1f90186063437e86ad0e5209d2922d23d1bda07d412c8e03043a36dc10f8cfd04c637640ce80ad052e0ae46aa8047039600ac9098d6f01ae3654921c12303f204440ef92418dd21ef43854a458222018436fc6e50fc21aea1a9c7e30dbd07d69228e1506ce380c9208a4506a619a433381cd1b6e07d46ec9243056e0d62922d2410cd2199c1aa9243948a0d4c13182591bb2380c0fa81cd1b6d49060bf8e571aaa11ec71f523f86ce385291ec66903ab01dc0ea523b8d5e1c3291bc4c9246d29163338a4f148a13fc72b52398fee1ede3f487b6a46f0f9c722523585720452919c70d012a1abc36c522f8cd248ba0eac25f042907360e6801903a948c603a922e929f06740ef435386a6487c4a7522f81ca0532916c26f2457025439192298fc21b42913c14f02a2054c6958cfd244b01140445223882a38fa90fc6690cce029c0548358929f253c66886670cba0c8490f826304b2376470181f9149a463c527521f86a619a433383511cae487c70a83671c0607e40fd8dd924432c4c6db521f8cce293c27f8a44a43b19a43338b15813602741ac4b13834e07aa4a7c6690cce0d4c1a885791626004c00c81ef1bb2385432c83671caa380c6ca812b03f2253a589c6690cce0d4c1a88b151c2a19641b38e550396380c6ca81a7162607e46ec4b158cd2199c1a88db71c2a19641b38e551c0636540fd8b138256253a359c46102090d4e35983530cb2385235cc05504c6069c0f646b38b0a1ae43338b1b162e19741908af3149a15dc589852b0c5e48743d886b30ff21a4235cc62b0d712bd61b983548d730c8432e8353090a4864333858515ea2c6432587d30d721eb42bb8a4f162a14ac90ec5650ace0efc0fc8e4f0bc2380a90cc6270d2246368c6864a86a70d4c2c19219162d486e00d802f039548661a985851caa199c5798b1b0aee2c4c317852b24321fe435987b10782159290cc667163619741908690a42f18bc90ac6910fcb1fcc35c857b8fca19ba1a9c3530af5484e334921180ea05322bdc3211aaa395466886670cba463c58c921115ea15ec58a852b0c5219343e986b90f5a11cc2b25211892a39528c7c627231d483e15b8e1486a70ae470a435186a602b41a847338b8a1a6235bc6b70e6506ce0d881b30c2d193e226877d0c9e1ad635a87dca41b188c341520b89c6061428a52098c52192a903c62723e148163eb86b30e960d7a901c635076211fa900c4230bc547fe31f861f05b6196a8fec79d0d6a1d341b051fba35600c28fcc6330d2547de0c58360a3eb1d1c396c7f50e5947ce28987770fd21e628f8c65f0d2547be08782aa8f931f242fd47798fb21de23c3c7870fea1bd28f6c6670c761a628f5c3670bc619f432c85248e731e3c3cf8738a3d31dd48f3c7f50f0d47963c387f50fa51cc6359873105551dfe3fa877ea3c719a4185830d0522084a8f0d1dd0c2d0a0e141827b0165477e2e78682a3bb00ac016853aa3b718e424991d9821e12028ebc31b0d05475612f8210a3a7097410951d18c96473e28991cd8fae1f643cd51cb8c3a122421b844aa393005c01683a2a38f01341d541ab835606a48db51c5861646dc03b81a904be084a11bc1a9046e08428e1c3350615470607080fea37f037407f51bd81fe00ac0e851bb84e246e638287e10e450c3e3348315061d46de334830ea36b199c8d9c3190d0546c63de86e8a35f186c2a591ad8cde1e943ec87eaa35706ac0d686168f231f843c851a98c3e18ec32d51a78cce19a460851a58fc21dba1f2c0790702106c1f251a38cde0d7c3f387e90e91468631684a90c9d467e26d866307ba169c266919d8cde1e1c8cdc7f50fc946661308214a32f18643268543232b1f543d1c7e90f45464e30a860702f605f416951918cc6136c1ee84d2a31f1934348918d8fa6462e3fa87f2a313186431584990c9d03b60768146a30f18642528650a30b1864316864ea307110c2228030a3031994144832305e507ce0d7825d03e545fe26b866309e610f42665179891e10948bc517d8922125460c517b986a123c610464b8c32192a8bcc3b10791) (ReplayFast.packedGroup 6 0xdbc69681231309341e6838d2d1aae048c4b94d07a63a341c06e8a630cea19cc9948d5b03ee3564025931981fe05d403980c926314cae32c82e6a6534bac15e8d60930b199c3348984a64f1c6c367c7950d9d4c966ac9323819208fc142529f80e6032411f929ea6431f5c3a546b18d621dca4c2c9bd130a0c944c5531f835e097410c531d92e6049c6ab531b9aa61a346aa5319847e023298bc25703d54c56326930b8cde1f543f487e68e231f0c38852eba5d64c2c3338b2d06522e6a914c0952452018a989c125025634c2988cd5102463642987c65905c54c3602980dd0231193e30c84390946136432746b58d6a1df2975d2eb261719a459f53058cea19cc056809b260a0a12984c6670cd20d9c1a852eba5d62cb2983c6270c994c1611f8178a6071fdc3c4c7e90f114bae981865d260a47e497587f6a60b13fc5bd52eb8fd21cd497553038cce2e6a3ebc7d90fad4c0636c8094a5ff358c57a8d40a5fb10b429252fb95ea35823c2c7850f3e1ff23bbc7e90eed4be61f58e1aa5ef08646ef52f58cce19a456e8b19064a2ba2349c63109f61a4a978c0750cd24bc2979c17d06b14bc610b8215005602b49094af582f62bd2976c0750cd24bb2977c0750cd200d401b8ceb1a324bb606f816102954bae144832905e94ba609181211a111fce3fa87f3240d4b9e6ae85971ad14b9620e80b2a5c737ac970c47b1bc54b7e1bc8010a5bb10546e552db8cce19a40bf82b906b1489604d80a124494b6696c92db19b2054466e52db82b2054c68352d99a12355c0ab8cdea46b014c0bf9234a47f199c91f85cca5af0fac95dc41b0bc546c68d885bf8dae1c2c04a85bf03c91c4e3f087128d5319c490046a1812a1b5435487090da21a8439192baa4cb01dc12f8669042a086410d819724c94aee33486672576253a96ac94f03c615846f152d3a516253a968c7d10e114b3e69c8d11259b048408852cb82fe0ae496252c98df64b1e3e886bea58b014c08d52ad83f24ab2960c1f50d4a19a433392c100a605fc15c8359014602c412f8db9022a2bd46ad8d750cea19cc01680dd07d6343c0b98dcd02a2165c51192c38992375a960c6a5256e34da95fc5971b994af60fd8d98a5770a5c1a8835b04e94ae620c8dd6a56f372c95ac47b1bad4ace0578358a56301e41f352af80e60232956c03700c14aae6e685611c651b263f186c8a45748ac13852a9852e253a953cd5b254b15846b3519b8bf619bc8cd87c4a5471b4404a47e58fca1a4a950c6190fca481a94fc04701114a763f18714a5174a2c38451bb9b9a4a4c05f91baa5231b443f086c6a5070124046475b88364a423acc413082e38ca382c75b0d63025435886da8d5f1c1438686a10d5e1aec3ac9282a5371b5404a5299812a1b4436a86a10d521aec3ab9283a506019294bc7d10ead4a560cb8218a52706740f0529180e60f9a947c02b043149d633481df129e065c6ed925784be0862917c4171be9483e2cb837909920f8a57ac075245d1a9657a9257247a07d4352920f1bb949c63738110a41f07d457a86a504c619d4334866700de483c1b9835106aa0a5c163817d24e9492e0308003022148fe2029284a41f07d457a8def0d4b495c91e826300aa19d433986690cce0adc1a8835903d60d6c05080af02fa00bc0cb81a702ea0fac3528d791abe339c6cf8ddb1c0237dc0a984c904462742352d20f247e1a9410e821f19c148fe6d681fb247d483e33a867302ea33946cd8d5d1aee37946f5822702a613244e84af584c6015492581a724e2098c0fa86750cd2199c57a817f02fa0dcc1a88297241d4a1e9438094a5131f44373520f80e6483c9448deea51b1b9c945c7d10da94a2693b92759a7e02fc6bf8d6124ea048c06b92878dae46c68d8811095eb098c33a86690cce2bd2942c0950db209cc395c6af0e554a0e00383b4a503165c6a5527780da01bc6ae526f834e011c0e5524b84c619d4334866724960d541ac82b706e549ae2dc8ac4a49b1f84372524ba49a19d4338826300e6483c125805503ea026c0bf817d24de01bc925927703d60adc935524b9b3e34d46ac8d731b6a030c20c924b00e6053c0a88089008a343293bc1f504c601cc907924d24de01bc0bf92771af234ec700841924ff00e405e812324fb018493dc095245348a435d527783ea098c039920f249a49bc0cd817d015e19d4338824b00aa0874938927700e6030c352927987ce362a93bc06f04e21c8c35086d124eb384c20c8094a4e7098c02a9271856e07aa937c26300aa07ac15b8ddca4db1ef437846a580de104c2cb8b05040e1c5435286d3012a030c6ab84c91b2549ae0fd8deea49b19d4338826300e6483c125801900e619c42f180cb011948fe0378df71b5a362c721821d01861064916520f8cd249b20fac6750ce219a40fa924d00e6483c91f826324d6092c936c1af043149ae91f92491c2949a61ad818ca49319a43338367056e0d4291fd20f1b6e37640fb8dd92492380c93381f5249a08cc6f6806f0cd2199c72b9223012a1b543548709129e0a5c91f5267817a365291fd23f06a149269078db71bb20664926807303ea086c33a86710cd209a4125825f043200ac9248d6f00da497c93280c31b2949963348667012a48b436a835b0d520d44384829703bd483e92681f5043619a43338239047e37b4701806f1cae)) (q (ReplayFast.packedGroup 6 0x75c16c812d09ea02bc5d7925f0f7a2e7c98c9335179e175c72b4b9f8cce19a45e38325173d4c660fb9337025a13d405680af11aa2bd40be860f0c06075c16c8baf24be1ef40ce806f0142165c98c83e71c854c6646a8af502fa183c30181d705b2199c20c868d012a2f1c36a87d10e1207942b08d89179f1bf437480a10cd2048c08880d109e6052c0a7818e975f19cc333936526f219cc3338db50bae17846db8bcf1b5d0cbe9be81f7266e235457a817d0c1e180c0eb82d90cce2ebc98c832f26ca4dec9b08db4a6fb07dc99b88d515ea05f4307860303ae0b641ad9319065e4d949bd8d9b04fe4bc29bdc6730cce4de69a38deb0bae17846f68de7179f14843468511179d4dc636b87bd0e814d966bb93471ae54cde05e80c10bc23632197c8d5025a13d405780ad24be1ef437486fd0e820cbc99b9311814219a40919310a633235409684f502fa02bc05680a10cd236046d380bd02464d1c6ef925f0f7a1ba437e931182220634068936491ab4c6446a53059b4e4d1c6ef80af0142175c7128597262123560be8af50cea199c3348d311a8202f49b8836f260a07e41ae937711aa0ca4478537795ea34c40be8d4106ba354c9b39375812a4dce36887e10e4609d29b8caf51aa64d9c69880bd025a13d405780ad014219a49b580950da21f84363926919b600d49b893291a06037c0a5814f0106086c1f392f11a9634e41f885971a9a17646aa537195ea49a466d80351aa64d9c69880bd015a4dac04a86d30fc61a8c36887e10dee1aec363812d09ea026c050866900c207641ed814b029e0634041936f86b64db610d828487b72bd405780a1005a03441f5801107b6352a934caf51aa64d9c69880bd015a4dac04a86d10fc21bdc35d92ed1a0600dc093806103ee34d4934929ea6d701bc0358d3926d34d5c66d5367882a352298cc29f26314d960a7814aa63305f4711847b1c314c461f38e1aa60b37c414f8d3aa4d3053c57a8d351a6249a498252f3813602b433a867104a235cc9348284a4bf067403786670dae1c2c04a81e50ab216ec2e6925ea4a7199c334825925e5015e02b9252a4ab048c6bf52539b3235fa6cfc011012a494c351471b8f2a1c6a6ccc60f0c06049c0918d171a7e03740298117023205fc1684d918cd2367c6ed8d0d80ee495202bc05703f2192433a8d0d1af2049c0918d131a7636649b34d0d8c92015c0fb8d0d1b22369c6b99365262136466c8812726224c649b2c2b926114c6657a86750ce64c6468c531182464c446a08367265536466c0836705cd343602b81f700be19d433986691a1a03bc0948127265236446b98af5268e05cc6ab8d77253e0bbc66f92d913e60f3c1e88d8307fa3632686c64905ce3434324805700b20b8c190860f0c060a5c16c93651a522bd433a867326314d9657a934724ee0d6c33a867326ca4da468893198096037498c5369833a4da4195832f05de1a342eb8d6ea6d3199c39f87430fa21e5438486d903ca02542ac84192446096c2e65365a68e0d6c2029277012a1b5c3de874106560cbc34685d726b74d6c6b7534783524d1a686c64900ae07dc02c8d0d1ae6048c69a8af501ba35646da935d052e0b9c1ad806d26ca1d0c3ca86d9012a10642eb9222a6cb0cbc9b0c68d0bae36da9aec05302314d6e1778deca6b30fac6fb53558352093a91ac2551b71015e9aa8dc500ae4d646ccc0dd2469015e6cc8ce326aa4d6c6ad8dc500ae016432486751b8e4d846ba936526ba4d9e1b782e6a6cb054c06e805300d619a404a86d10dae1f843de86c70e82020c10d8117023202840568297042a36e4111821f05de07f419853618c1e180c16c82e2a6b72bd49ac535780e619a411982149b334d549768d5b1b8a1924333866926c236649a982e705c636e49ad8dc726ae0bbc13481fd16854d869768d5b00da016402f81fb1b7a4d7404a86d10fc21dbc9b05363879e12ea9b0d35d0bc2373c9afc4271aea14446eb535da572175c6ec535b85724d666ba81231a6d4d5e33a836ea5234a4404a53559a1e049c6ba5353808e08e40d481caa6a31b4c04a51a5812a109c8d286d0a69f376c1778df0a69b01dc37f534ba6420d8a9a4c14f02a64a7c67453478cd201dc1188216a65304849945313a5920632939c1a724e54c469899310a68b1924171534380a605fc08a533f816e4cfa9a0c64905cd4cfe0418063267b4b1c365533b81ae044299cc2ef04094cce26b843d09e6133a998c4f319454c7e333866902fa09641aa471180de08120fed30703fa1c443ed53078c324c1a975c26b06c5341e03a86750ce619a400b804b008e05e40a546ff8cd24c7a27ac98515ea01d4975829714c6199c3348d0706b64cc4057817d12e601649998c9b12724ce409381231a064bfc6a980df02960cbc0a787430f2a1b6437f809509ea064299cc0751b02364c197874324f31e5436c8095082249e2999c67502fa0dbc9998d81266f364c34693358bae3652999caf50cea05f41b7812325fe354c34685d71aa94cc64c292e912e51cd63f48734a65f02f40c6811125121bea996c7bd0e314ba690980df15ea4ba46819329824e34c2683c98515ea4bac30786030cce19a468382d305aa05f413183549a0f26144b98af51a0d4c762bb81d09a0f4c4c9959310930b4bac53186751a0e357c6ab81f91ac2356c15b82bd1ac6) (q (ReplayFast.packedGroup 6 0x63446a8d5f04de086c10e82151ab923560a7815102a61c2c7008cfb1a5209bc10d92248e17199c27984fb153d1b962df82972612384c23d8e088b7f048c05e832f015e02b438c86e509ea341c6af8d59268e357492f87bd0dfa35840c68367029e16fa372c719024602f403680d726764cbc37286e9029e054c3f087bd0b7e1aec36b870b262223541b38ce8a62307dc01c806099d333a494f8da4a60b09fc1b746ef8cce19a41ad86ef052e0d4497952f7815a02843348197033a4bda979c10b065e0602976c15102a6346467592e1808a022a377c35b024602f419786ef0b7e356c036933b0dd21ef436b92e1012949e601a9278a5c34b746eb45bf865e02bc05087190b7e357c27a8d071ab24d1c2eb8d6f07ce4b9a683c123017a07dc52245bf8e32341c09180bd00da4cec37286e90fc21ef435d86d70e1616fc67388d5006a07dc0304719824602f40fc8a448b7f048c99d86e90f7a1b943f086c71a0e02f438c85bf14894b0e2ac85cc8b7f02f404d80ad03ee0a1410d85bf00da02b40508669032e001410c8ce524f3054c04145bf8dae01b404a870b015e02b4333866903ca15642e6922f0b7616fc64d8c11026628f2917cded268e36da38cc12326761ba43de871900da02f4057809b015a0674142821b24be081a683c123017a026c05692c300da4cec37487bd0dae1c2c38c927903f207dc46a9357050a4c8c10d8d9b033a175c103809503ca16ec6db48d5815e02b43338d91033a02540f2922f0ab2173470146ef86b60cbc33a867302ea2354961806d0cea19cc197817502464b0c99d927903ee07e437387d10dde035c0a78d070272132470080ad264636d2961c123017a291419780ad03f207dc9614d0782460cbc68387bd0dd24cec6b38d0988f635b2683c123017a1b046838d08a5874c946af4d078cea19cc1978175015e02841f38039015a36b493c81f91a0d49e609180bd1489342633a8673065e05d4056806103f207dc5e78dad1a0f4c8c6fb4bcf815e02841f348d5865e053c09180af0142356c03680d726761b9c3e886ef02724b0c1f38dcc865f0cbc46a93371bad235646a80af01424d349b58d0726322f3a683c06f25c12f3e9a6927911aa341c6bb80bd0246025436a8bcf0fa2000c9384bcf91aa4d346bb8123017a05f46ef936b24f2026c05680a10cd21b4436a87e10fa21b1c37b86e702224c44068835b06ba052c6ed814f050a2f3c10d80829a0f235457a80a10cd24c14979932902464bb4684803501be02540a586d1029e1f8436380830436088c6838d72a5e74c1493c88d525e6000c94352f3a60a49e446a80a10cd24bcc0a580d1250d4dde36b8094a60b02f405f80b7260a35e2979d2f3248205f4979814f26d649e409684f5012a1b4436b8bcf0fc21ef49bb86f70e82087c1018d791be2063c27d8330a5e7053c9b592f3260a02545e7d27911aa199c36886d50dae1f843e887bd0dee1b9c08880d325da2f3c0c7937989f626aa976ccdf25da3422982c12d09ea02f40608d8d19be1d6c9828d8aa5e7053c9a6807b016e4ddc10d8223012a1b443f086f725e6341e0d38d0703954dde05b9291a522020a9b5d34d24f223540be809b015a02843348e231b2637ac05e812300de4dac04a86d10daa1f843e886c70dee1b9c988811106b60d74068800301a638040a58d29050a053c976821b010633ea9b5d34d1bd601bc46a8d93024602bc050866926d6390c1f58e3d005a0e042048417029638bc7268e57029e00ec1de875b19f6176499f821f1c014dae2078e3ca4f349e414b832f1bae4d346f5812d09ea02bc05680a7014207ac01788c907d6395c2cb8e42a4f349e499b5361806a00dc67192ed1a1d4cde19788d508f6372a98cc411082a0f9c71953058b2e17646ca528b86ba09d293cd279052e235405780ad014e02840f5802f07d611ec7195279a69a235409684f524f2165c9704b13815a029c5895279a4f22352910c297015a029c910527988f6232471f5269877a0ed2925c55903d92f1e288842691ab2bd41978d37269a34e409684f5015e02844648d550b2e0f9c6a548c9815e02b433383db8ae61732197c12d09ea05f457a80af015a028430786030cce19a40eb82d911aa0cbc6988d411aa602f49b388c926d649a404a8cdb0da21b4c36a80350fc21f8c3e886c70d461c245e381f71a6a4d1c69c819d07b607940a58559029e17340418d5504061a345d24bc7815a0284334894f03be4a5469c48c995ea05f41978d411a6202f446a860f0c06075c16c867506de34ec0fc835d11924dda197c32f178e490605e80bf1af12f1e19788d515ea05f4307860303ae0b6409684f5015e02b45e381f903ee37c47008d791b22497c3de86e90dfa2f3c5cf9310978f235457a80af0142291499481231a12364c9768cdf00d629b493c870c94db02b40508669129e077c94a8d76948b49043ca870d03be002c0028a44865f235405680a10cd20cbc5e38a6d1b26048c92087950e1a253c0ef92951bd5490636186eb24952f1e19788d5015a02f405b8cdf25da4d5c6848d770242034c4a79241022129c620c922294db0cbc46a8af502fa183c30181d705b2199c53684ff14e12ebe94581e294db0cbc46a8af502fa183c30181d705b229b2197c12d09ea05f40fb9305065e02b40fb933711aa2bd40be860f0c06) (ReplayFast.packedGroup 6 0x4a2c0d381eb057a3812478c8c902311ac6702837b857a2c4a0aac09524561b443f087232516377c10e8da682330cbc05680a10cea19cc334837b02fe04640aa8d5b1aea371c6eb92dd00da02f4358836f1b7a0d74942821b042a17546dc85211b9e0bbc2888bdc8d63175c08c4155815a0464050866902aa1ac46c980bd14d2175c700835d17b6065c0ce88f094d31ac408c81f90bae3802478c2191bd51ac605780ad0cce04642e68559065e028433488f10d62355c05e8a6919c20864017819707d60df40388d6899c349dc6ae8bcf833a0df2534c4151acd1ac647880af015a199c08c85cd0ab201b43588a69179e0df420a8d88979f02fc0608d790bb23632534c0ad014219a40cb819d14d11ac605e806d11e2055408c85d7179e1ac404a835d26e52f3e05680a10cd210546fa835d17b6065c0ce82191bc523c608c85b703f22f3c2eb80bd0baa1ac42058dfa8d630cbc08c8ce100da16dc5e786b111e133862eb8d5e979f4cd46bc48f18232175c2ea8df51bf614441df842683b30bbc5fc4155815e02b433381190b9a15641bd817f03b24bfc6c092f71c4601b405e88f106fa07e40aa48f1882a38620aac5d71be104665e7837b02fe0cbc05680a10cd204646ec8d6f1b2a389472b922300da025436886d50fc21f4435d870902aa37b410c8197035236dc0fb931103be04ac14b8e15261e39520aac32f1ade01b491180950da61f8c38a86ed015e026c05082ef033a081410d921f246e04ea08ccbcf06f605fc19781191bae388c6b681551bd60bbc4788cbd882e38f2478c1551bd606741978d6d00da02bc05080950da61b543f187d10e2a1d5c10585971c860fac71e837507021584343d2691c5d05561978d6d00da02bc05680a10cd20864017819703520fac6da8e4303ee104c1be85611c7904665e7837b02fe19d4333841902320dbc0aa88f100da025436a87d10eae1a1c65e8d751b8e37346de8cc58d1a3312617c35d185d32f60568ce1197a07e40fb8d9099c319d40bf836f015a02843338669032e066497b82191b221a346bb8de5198b0d742648c2e997b106403680950daa1f44384867502fe0dbc1be81df0ac20a5c70c868d197a33146c584c90dc932f63468cc506ba32f43724cc580da10643338c2f1a0e32f62648df691e319d41bd817f06de106419786671ab6358c6ab8d5f0d1a07e41ae88f11a0d05561bd817f02321064197806f02aa356c6b18d571abe07e4536c35d1a0d046620c8bcf065e02bc050811909ea356c536927725ce02541f586d5254e359c1ba83810fa235943ab926894db0cbc05680a10cd208649ab9347032e33746ac806b03ee4a941be411988322f3c1bd80ad014e0284334806d012a1b543e8870902aa32f46ba8d7726ca08640fb802b14da0a5c08c4cbd88322f3c03680950daa1f443ab81550d0e1b5c3de87930da21f8435d86c706f605fc19780ad014219a465e8ce10d1a33142648de5042a4d5c10d927919ed338603680ad014219a46ef821526ae086c93c8cea998b2f3c2828511198a17846f34cc5865e02b433a86730cce4d5c9a38175144e06140a9931119c132f633a86730cce371c6e68db90d1a13249ab817519c6054c5134687815e02b4050866907d600bc1ba8381043237846dc86871bc5055620c8bcf00da025436b87bd0e821b4c3f187630e2a1bb41bd817f015e02841f381548d0f1584934415580da106432e86670cd21c3465e8dc725ee331470d84c90b2e2ffc1038c9b07c60bc43438154997b197433386690d1a0bbc60183311822132426384c30b2a163c6e68ccb05430a8414c919a8e1b19a43868d80979f0dec0bf832f015a19a405e80bf016e03046ab8d811b2636546bc8cdf1b1a4d5c3ad8d770e1b362c177859709922ffa1bdc1d9065e02b405086691a5a34dc6a9806d256e4d9c1bd8d39043206a469a81f70e1a35545e7837d017e02dc9b48d3a979f15846a4470d83b20cbc6968d53014202bc33480ad06f634e410c8d37035234d40fb9367256e01b433385cd0ab21c321bed23303c10dee0ec8d5326ce34dc95b832f1a5a01b405780ad0cce0dec6aa85cd0ab20df4386c1e10e1a1e5436c8095017e030469d85d91a990df60fc85d71a750dee0ec8d371aa64d9c95b832f1a5a01b465e865d0cce19a45e78d4b0992165c64d8bff0d0e0bc469880bd012a1b4c3f186ed0e2a1d8c10383e302ab16bc006837b06fa466c0aa8138a56f02b40508669032e067410c8d38a4bf4dc404a41e39752078a8dcc5971bbd341e05f937497b702bc05686670b9a15640f08ba9a37209d2534c2191aed07660ec8a691b252e7e3f487c70bf529a60ec847b1b111b3e04186cf0e1923561928a688e17067417786ef84360812372c6670cd22e7c1918327180516fe3338669175230bc1948bda83b34bcc37792b7024602f419780af014216fc372870b0df61bf43e887bd0d4e1afc36b872911aa01840fc81d91abe380403680d7012a0044208837526b1235605e80af000223540fc8e01012a10449588df691ab2354700847b1be9235605e82748e1702f409181930cce1b9438581f91c0213cc9bc470b817a048c0c6814f03262354197809b0142341c0a9870b19f636d4023808a9a0f1c2c6b64ce9809603fa46ac6690dca048c05e832f015a02840fb93110d7e1f4437d87270326)))) (q (q (ReplayFast.packedGroup 6 0x1e4c36987e30e2a1bb493b86890276378c1778e188d13026c050814f0d121bbc9768d808ddf0bbc3774ced9b2a389490f82ef043604f400582048d13199c6ef8d771bd637b43468505030a26aa0d1c4dd05de197433386690b2e13242658c110412082c6678689034529de6a984c91a951bbe0a78d8902a2054c68f8cf5253e48943778daa8547060471e8181099202bc1514a69a492060470441a5834a23265388e3c834b176471e840b1c6d06061978119269a49dc46481811a0e02520c0cced0cd229dc5ff86671806385446488f102aa0cbc08c934d24ee06040fa80950b7206945fe8a690afe035c2f08be7077e353253bc8c9065e04649a69277012a29dc0988a6899db366c464832f02324d3493b8d45012a069670a8ced02aa0cbc08c934d24ee1b4c3f186ed0272035c0d28d409a8b366c464832f02324d3493b809514ef1b543e886e70da21f8437b8e1502aa046419786670cd206049248d7f14ee048c0c69263267529de70a88c9023202bc05680a70142354c2648d4b07d629dc1c08d449c2b33b446488f1065e04649a6927702fe388c6ef8e25012a1b4c3f187631c2a483c70d4e15865e04649a69277119233b404a80af015a029c0508da787d629dc1c08e169b3704bc534ca6902fe055408c92491a7e11ec7094a69829e33b446488f102aa0cbc08c934d24ee38946c0815102a6025468c8ceb0da64a7c91287e31b4e086c351871514d133b6464832f02324d3493b809519da341a6c1d2770cce19a46c18c03027a035c98d4d8385de35ce69c8d1b88f637aa683c8c911e2046419780af015a029c0508bdb07d629dc1c08d6499db366c1978119269a49dc46488f1012a1b5c3de879319da37b46f38d771a3637ac34685110a0933b66768d9b065e04649a692771192025436b87bd0e821b4c3f187150dda055404d80ad014e19cc1778cbd026e003400582050436341c1db83c1077e39247158cdb0afa14846b980d51a4535ce23084be9a3704649a680af014237ac26483e71bc933b61978119269a49dc46480950da61f8c38a86ed02aa026c05680a70142053c6c18ced25b235cc1778cbd027a002c06a82051a36086c02480889ae735dc0a88d1099db360c0a78d9b065e04649a692771192025436987e30e2a1bb40aa809b014239541778e15027a35cc006800b19da081410d80891a0e0efc67c4e55829e04649a6809b014235dc0a992e119c9360e6cd86730a42360a377c19b0ddd35ce0a98d771ae6066c11182049b0723c46cd8133029e360c0a88153234a33b472a51a58cce19a46918d2b1a5214443468c0a9cab02bc04d80a107ce022c67b84c919f533b608c934d119205541979277013602b4053804d008a339465e8cec9b0704649a688f1064223240aa832f24ee02bc04d80ad014e02846ca8d771b2632f43868d8307020faa70ac14f02320cbc05680a7034e4a7c0f692d900964c726cdc5e102a9341e1978119269a49dc46480950dae1ef43a086d50fa21d5c0aa809b015a029c1da855919b707c4142829706b60caa65ec0950dae1ef43a086d50fa21d5c36987e30e2a0ef41bb83b50ab207b40f88197052e08149b7832a97c700640f64be18cce19a460184c917bb11ec6a54bdb82324d341978b1389ea4b9c6b74aeb8b2e0f8a56fc09b0142022a53bc6d50fa21d5c1ba802f077a492c1da4985852e07aa464c8f1082e105472b46db8db60252343c51123490f869248e12834b492469f4155823205540d28df111921a920d2c155015e02843438df5081e0f9c6fb41a3834a068c2d7919a801f0bbc006800f027a0f841054687865e04649a69277012a1b5c3de8741065e05546af8119015e02b405380a11192380c700934d1bb60bbc33386690d1a300c19884c9052e37dc1f5802f03d5055608c88c902a90a8e9588e3282ab055408c86a51b020a8c08c934d0d4a055419792770cea199c334898514ee025436a8d571aee0dbc3e882ef17c62f843ab85970d0d26161978119269a49dc6f6935b1cae488c04a86d10dae1f843de87230e820cac91081fb043a09ba151c1551b2a0cbc08c81550d4a4d346c09277130a35dc2cb8a77012a1b543e887570d0e0a8c6ab468794ee1a342dc80af0142390c1f58e3d06ea0e043434a77883232f2151c2ef02aa0cbc08c934d24ee025436b87bd0e820cc414b934d0cea199c3388669162635cc125821d15bd0a6e151829b2335261693b89851aee0bbc8d3868d14ee1c543f186d3197a025253bc669041209ac53b4a6982324d346ef832f24ee02bc05080390336004410383750b2e4be23acc7d124e10dee091932e82ab0cbc08c934d24ee19d4338815511e21a942f1836f06f6086c127875b0d624a141ae8e228d7f048c99d46b18eb238fc2078e4486f70cbc08c934d24ee1ac47118deb14d21afc10e837a8d7f087c53446b182324d3435f86b094d3199c334835d065a4bd49428aeb0b7a35ba35fc03903f6018435f87d10e4e09c4945821d1bbd1ac605680a714d236d21bdc1190d6236d41bd8e1295a71d6c70d46b18246336c9378d34865b0d741778ad282ab02bc0509319065e04649a69277015a029c47886a50302025436b87bd0e8205540fd86b106ba4a1410d8a691b6e35646cd868d05de0cb2534c1a703da15dc0e646b18d62369a0aac0950da21f84391934d02aa) (q (ReplayFast.packedGroup 6 0x6446c4520f803a180c14d860b0aea0cb403686670cd20bbc925868d181e49c490780c124c5483e3468a71012a1b4436b87e10f7a1dbc3a0920f066149c620d92b0a41f01e41f3868d0cce19a4301860b0aea303c538841b241e158409a8dcea41f199c334920f1b95492e92580b701821c32925cdd90c06182c2ba8a71012a1b5c3de8741249549be1c083e8a49713fc9254e498836033472483eaa497199c3348c0f0662483e0ee8a7889870dd41f4432d8232199c33484c3065a4d346f18ddf04c60d64163847b1a710cb600e84c31c4a0a6c03c8a7100da492c19680b104be09541f58e191b8e37c41c08561017e07e49078e16865b492c196829aa4d30d9c6e2432d80f219a419652639b9e158471b4e2583ea3892925c4c31bbe492c14d924380f2490a925d2e31a724b6c6ee44c3853601e4261924381620f9a722c0bf01823856673875b1bf536b633885e29997376471f8e031c6207e401d83bd00c9130e14d801d030229dc26142a18cd2199c5f7857f054129de9a68a7100da025436c87950f7e37b434685c30e7f1564150c05500f20a840f6418180f2046433480b5017e02dc060818104320084059841b1bf64d5c67c44c3803a0a6c03c866909860cb4346801d14e201b404a86d90f2a1efc6f18db9098f15842e144c380f219a46f6832d84320a8601783e88537132400e8a7100da0cb46d68de50536386c131825911ca492a14dc4c91b5a379419680a9003a391466584c3098e29c403681190cba199c33482ef0d1a30442c785950542095c6fb80bf012a1b5c3de874106620a5c14d8a76854300742648e450d1a36b46f282ef065a02a4538806d023237340ce82a1012a1cfc14b829f14ef046c53b473f8cce19a4198873f0fa2261c384805903bd0a862648dcd0cce1a3433482ef182216542c78ccb0986131c32e86d70f7a1d0415083309b5b0074538806d065a132412a8df7017e028c37f8e4504be386c34692ab1b27025436c87950f7e170a196cd93003a132472284c3098e29c403681190cce19a46d68de524c60cb470d8359052e239404a86d30daa1b5c3f187d10f7a1c5437387090e82490c70a48e5817a362a196cde50cce19a4177868d11ce239405980cd0659498e00e84c91b2629c40369263012a02fc2f08df6a4c700742648dad1bca046433386690daa1f4437387090d12386c1ac8355052e382c9218dcc8d131b5c3de87411c6602ac72282ef0d1a0cc43448297023536b600e84c91c8a29c40368dad017e02dc6fb935719ed492e6e68df70d4307e43505243858e29dc35f8d8aa44314446054e158232199c3348dcd1c2a386c1ac8355052e382a70acdcd033a332c036865d05de1a34102820b066216a42ca82a09b5b19a403b86ff043237340cb81a91b5a07dc955837c9c17253c0fc8e0b06ce37da00eccdf003908269638716803b175470a8e43098a132c667801d00da197472680c1080e082412d826504ce09847008dd71c4637ac0fc819d012a1b4c36a87e30fa21c54384922b0416253c11085990541082670a8e4d041248825d4c1f91751488633385cd0ab2385472192211c7a48de20383792449003e33385cd0ab2101c060806d012a1b4c36a87e30fa21bb438a8757001e38f4912c3bf0769082670a8e43041239325d4cba9129d488e1b38e12a443390c20380c100da1c12104ce151c7a0efc04f80a5080e030400e806d17b637ac04a86d30fc61c541ee83ed07e208247178cfb243f086c9414bdb8cd21bfc10c8dd703522f6c6da4ce7817e02dc673432f865e0252907c3bd2531469e0ce91a583f20df272ac1190cce19a41ac82971bee15cc6e6819d2486362a356c28306ce1ab270ac5d51c29366e3348077043200846cd4e2b833a0792196cdf71bca0c8433a86710cd2032c6c5836f19ee093c10f832c9b3719d4338866900ee085410c80b30352366a70accdf1b2713240368e410182102c04a86d10fc21dbc7198ce58816030409ac3bf09e6109a00ec133026a38ac672801d0152099c70a8e22803b354c08c86670cd20074711835906aa0a5c1ad837b1b25007633482ef1c2a37ac010801d0431392601180b299cb337c67284c91c5604d409981190cce19a453b8e1b04ce0d641aa829706b60dec6c54e2b826a014c7158e151c46099c96d8e129c2b01b408c86750ce219a41778deb00ee098410a8d450432390c0cb81a91b6a00e47248e4d083a3852724c0c1080e025436987e30d464b7c71e4e2b8992339466f8e1b04ce4b6c7054ce589920bbc6728de31a8a38ca70ac0b30bb2366e06582529a8b19a4683c07704c20864017841f07d5339617785d5082a13240368cdf17c319a46f28e4100ee1bfc13080c117c1337e03c841f07cd2f8610c83bf1b9a06a46d68bdb812a07dc01c832f8daa0556963806482330cbc0aa80bf016e030408c8d5f19ba35ac3ad85d917b52b4e6fa85d91c6d29a672b847b1aa923c667d875b1c991c3667e875b1c9d1a267228e430d1a2f82151ce231c3a33ac2648ad2830337ac6728de709921d6c6f2411982aa02fc05e81191af206049248d7e8303055405e80b719be03046c6875b02324d346bb88f11b2a1c346c94155865e06040aa8d66834b355471280d705de04f20aac8f1023205540c081a505460cbc9a69277012a29a434446efa69a3772344c6d70f7a) (ReplayFast.packedGroup 6 0x175c1d98dd71b9e376434680cd1806247c49180b305de48d21d9c06d03ca175c04a8007003a046430586030cce19a42ba88f10766158448a8bfd192e0bbc346870d1bd50ece36987e30e2a1bb400e806d1c9e0a6c06682ef19da04ea0f2c0070bae0ecc00e860b0c06199c2ba81e51bae373c6ec8ce58d1a325c23783b11ba60f4462a41e580da025436a87d10e1202c4052801d0cce19a4672856117fa325c17783290d1a37ac94a81e499cb01b404a86d30fc61bb400e81190cba199c3348e5719a2393c14d841b0d120bbc5ff8c03027604f42c885990d16333e27480db01b2466a046c7e30ec5001e003808d1c312fbe2058e3c811b0234003801d0232175c478c6670cd238f471f868d1806247c1778de30e1b095438648dd812a1b443f086bb00ca00141be470d8cd201dc10a870b850202ca046c007011a38621f7c3ef23351aa602783a4811b001c04683b3803a199c3348e3d1b9638fc3468c0305de378c9a38dab03ee2a7a046c40500da107c7198dcb012a1b4c3f18715013e029403683ed07e238a467a81a30092378c385808c800f0074036860b0c06199c20483bf0bae15d40038e231b8e1c3471240078d52102403680950bae1b543e887570da61f8c37686d10fc21dbc35d86030c1615d40ec92b1084619cc29083bf0812001c912856126bd076621186730a4200743348e571b2a0a6c28881d8800f00740368007001a0de41d980630272362c0c28c848d530efc204801d00da182c30186670d52388c6e385d71c4a15d4386c561012a325c36887e10ede13ec21346a9877e102421181190bae108435480ab014a045c36cc02d07d11aa603680950da61f8c37680b1014a007409686691b0629a45ed9347043211ec69a8197065a34da02ec01d00da00341bc813d05de01722afc1331015156e2ea8e2483c70464333866904ce0d541ac85cd06b60a5c2ac8df51b9607e40f144cb84b235d2263c07907d5131667c81a31bcd0f6633383d8898715641be81f91be90f6613283da865b15840fb837c85371b543e887091bda01dc37f8dd9023219a4917825503ee066410c81df004200ac14b829f022a35520c0c29f148904c63348dcb1bc637d403b8261043207e40cb81e080bb17545f0401d803a01740988e3d03020cb41518e230453395c14d841700da0674114856107b20df2151c32d00da0bbc151432d816e030447842a380f20a8c35492831c990a8e72b8e3d082e025436a87d10eae1c2415180550dae1ef43a086d30fc61c5408c82571c92393419692250ab207b40f88197052e082c2dc8330865b01e426142a39cae38f408c860b0c0619a46eb8575033a15840f288dd052e0a7c08d8d528303007402e8e57026238f420b807900da37ac37f8dd70ac20a8c02e8deb026202fc0c082551c010a8e03c86ff1bae0cb471e82a325320f660fc8e00865b38f41de83bf1c5e0f9472642a39c7a01e408c825517b639241df8e4c8263017409880bf1c0203042f08e4c834709549ab4131803a017472b8e43082604c471181a30537375c1f086a4834701740d18deb00da08a43508e0084530464333866904b2488c1aa41a380da0464333866900ee1bfc12f8dd704320d640cb81a9052e36d40fb923303bd04c600e805d1cae104c03680950da61f8c376871502624d346f5859705de068c105800b026d04c600e805d1cae104c03680950da61f8c38a8dd7026237ac2cb82ef033a082a098c05d1bae007472b841300da025426284cb026238040fc8228853318e48cd422980ee025436a87d10e12333c32e86692456086c10b819703520df40ef8db50abe156c14c8229233504c603b86d30fc61a8c36887e10d8e0174036866904aa4d5c10a821919f6086c0cb803501060f64098801080bb007408c829b065a131c02e86d9017a02dc06082a304c635d435246d9865a007414d84c700ba01e4538806d012a1b443f0876f0db21a9470c81352506387236cc01d14e201b4196829b098e017404a86d10fc21dbc08c82571c921b6438681191c9219cc333866909fe04d4910473f80f2483a36cc11904ae392403681330db21c3670e92491c191b6612b80950da21f8437b811919ca492a02ec06d05de017412b8e4500f2017405883eb005e095c538809524021b5c36c868d0f7a1e543a087bf0662170c14b80550ab207ba02ece15016e0304386868d0e7e199c3348c0f14f201742bf8bee9c2b38549388daca41f130c91252018ce2480403c92831c9d385653880950db21e543df86d70f7a1d0402a920f0d1a0cc414b8e150b85483e08c8e4914e238fc6728e4e9c2b15640f844c78536490c14d8119098e02f405f80c11c2a35d67248d8c898f0cb400e920f1c4a0a6c03c8a7100da025436a87d10e12131c6ba927924c64a0e20d83e6a4f329c40368ce5812a1b443f0876f19c949a69608dc49aeb38646e586a11be9131e00e8a7100da0cb49078e25012a1b543e887090da21f843b786030536182c2ba81190ce6199c3348e4924f213fc2638c0f1aea48866c48521244135d61df8561178e35d2263c06d012a04cc2639268a4f3498c71b44c78da21f8437b8119098e492e92585111b1149a608c86670cd2371c9348354898f1b643ca87bf098d392603c8e48a4c7046433386691b9e38740ce856106b20a5c0f2524b8cce19a470c835506b6))) (q (ReplayFast.packedGroup 6 0x22e03680950daa1f4438486d30fc61bb436887e10e461aec00e8db91bbe07e40328003000a04f40ef832304e9003e0038ddb1a8a003c700400d8846001c33885e3083e00349a680b10232199c334808b06aa0d641ad82b7058e109c003850d1c261bbc5ee450d9c0211ec69d4427a5c634e2045c41f001a027c05880ab014a0efc00e806d0d5a025436886d300ba1f843f185590ede1bb45f184270a1a390c71183f105de33ec09d814f011514361df801d0cce143448a8e211c360fb43448e168d5b107c006934d077e007403686671bd6379404a86d10fc211bc3b78de907da109c6f0868989f60f3c62a400d8846001c338800d0bc50f866f882291c050036058800700da04643338669001a0d6414b86891bae38040fc809525a60f82344c6890232199c0588669001a0d6414b835506b6107c003806d012a1b543e887090d5a1bbc7058dcc8ddf01b404a86d50fa21d5c36987e30ec61b443f0876f077e00741bc923707c6156491f8203084e141c53b46ad816237bc23d92db1a751a26006800700da0f822c6c1171a750f8605880a50cd20464333835506b60f8410a821b083e025436a87d10eae1c242c6923f245a15640fc92371b99163608c8667016219a41ac8297014a36f46c881f724e90f866ed8db903f24dd2006c0b1014a0efc003801d00da19a40068dd71c02388c0fc8bdb1bd607961778a74801b107c006800f8b6e0efc211801d00da19743338be1012a0de436886d300ba1f843f1847908de1dbc3b183e30a56169c213859d09f61ed462a87f50b121f4c3258c9c801b107c04f80a5077e001c03680950da21f843b78427122a371c70d8df107e20fb40fc922b19d6487c70b4007823209a4003800d17de003c56988c8801f2fbc2028257081e003c72485d90d61003e9588e40801b001c12b81190cce19a4007800d06b20a5c163806d012a1b543e886e719e90036007800d000e095c9a6805504d2007408c83e715a6079471e83e10b19079670e8e25019a39240f280b287c319a4177822911b20f822c6c6671bda377c6f3868d019a248c05943e79bc6076470c82ed9c7a08a6333866905de1a3460141d99c7e023620e8e36801f0034003934d001e49245d781f5011a11ec114408d801e001c08c866704ae19a41ac82c7001a4d3400e806d1a9a34e47248d4b012a2bac04686d2801f00340038257269a007403681190bae025436987e30ec60bb4676806d000e095c006800f0bae025402a801d0232199c33481d905de300c46c868d07c302cc0668e4e801f01b400780951c461b4c3f18763001a0f9c14dc41d1c99003e006800704ae4d3400e806d0232003c04a86d30fc61d8c14d82ed9bbe38747128e4915d6386a14dc06d012a1b4c3f187150dda027c006800704ae015400e81190cba199c33481d905de2ffc6018cbd027a04ec346868b1c62002c06d80d919a2393c1f282050d1216a42cc83b283b31b5c3de8793001a001c12b934d003a046432e86670cd20a6c6f38cc30d1a39246018c9b0a0a11e423a8de505da164c2c684e12335003e036865d0cce19a420f841d1c8238746668de705de02545ff8c030da616442cc868b0fc61bb409e8ccf02750036007800707c2003c37780070232199c12b866906aa0034211801d0ce6148453b86ad04fe2464101887c801f003c0ec8e3c83cb079470d41d980da003c04a85d703b23862007c00d000e4d3400e806d0e82003c04a86d30fc61d8c6768ddf1c4a2bac9588e1a99db1b4c3f1876307cf001c9a682a3803a01b472b8deb05462bac721400f800e095c9a68e23003a19a46f5800f05de0f9c7214741801a001c12b934d00aa00740368ced012a1b4c3f1876303b2377c7128aeb1c3601e46d341d98dae1ef43c98007269a007433386690e820762676c3bf00da33b43438d8099db001c12b800d0cce17342ac934d077e007403686690d0e35dc04a82ef00ba0f9e46c83e6801b001c12b81190cce19a4006835924920a5c1638cec99eb352435f8d8899db01b404a86d50fa21b9c69f92552675336e091819295d70de457546ef800e49243774229845237aa53bc6670cd2300c27d8bf8801b003470c80070bae01b404a86d70f7a1e4c006801d1c7e38f49a686670cd21d063468c030a0a0bbc2888d76801b29dc711800700da025436b87bd0e821b543e887570da61f8c38a86ed14ee027c12b8055003a33b4177813d001a002c91282050ab2086c66d4ceda69a37aa53bc5d7000e046453b8cf519da381267ac47b1a8129de03684230842027c052800704ae015400e86670cd229dc1778c03197a1a349378e3094ef001c12b8a7699db015415e93170056047248ac01d0cce19a417784fb1805017636a87d10eae1b4c3f186ed246e489402e8e1a800f0464003891517de175c12c81f514e2104c7268e491c852fbe2048bee975f17647064915800e19a412c81190cce0d541b389151c11247e08c866704b219a41aa83671afd24562eb800703ea19a412c81190cce0d541b38dc50232199c00382590cd20d6414b835506ce0d6c0368561012a23c436881f70fc235fc6d286f71b324d240c648f1975e02521d9c4e92335079603b91b91231001e00381e50bc238720f2c01d02320ecc0f2470d880a4ac435843b3880a175c5388e57082e23c20f2c007003a0464333866903ca) (q (ReplayFast.packedGroup 6 0x4566f685611b71036e3338ded1b7234e4346829f17ad035e1df80c1080a02c400384f50cba32fc6b7808b269a49dc6ae92e70b2a163c6b680950d1a1b4436b87e10f7a1dbc3c98135054214141758509011b11e423a919a8117001c6b78d5b0ac2180c30585750182108c2028667084235b43468935012a1b543e887570e7d016603a9227029a007c06f80590165019e05e80c11b19003e003841f001e35a47218af517b901660648178803b001c08c86691ac6377c03a801c80af001c08c86691ad2379400ed28f0299003e00383dd09e900360388705246d001e00380bd017e35e40068007017a247a006c007017e0074006800f00ae0f84700400f803a001c05f800d00ae339c6ed80730dfe003c6fa4057803a001c05f80b7018200342f08dfb1c3a393c26282291c99003602c841d0bb2001c05f81190cd200740608057001a37c202cc007018202dc05f801d0cd237ec70e84c5001b0bbc53a8007003a19a402c8982800f001c38685d5001a38dc003800d082a393202ec6e50b7d015e6fd8ddb04c2366a003c007003a017402b808b03ea1a94033860b0c06199c54f8a9b0b7215d454c408b80ae003408c86670cd2099c1ac808b0baa373c16383d91a9a023423d829a8117017404581190cce015c334826706b20a5c1aa835b1751022e02b826700ba00342ea81190cce19a41ac829706aa0d6c6f380770dfe48f410c8dcf0436065c0fc925c80af0174003801d00da025436987e30dda1c5404580db00ae3864036866905de236409e813b1b5a002c06a814f040a086c10f821d05da035a02bc0db0116003403680950da61f8c3b1801d00ae38747128aeb24e2386a02bc0db011601b402e800700ae4d3404a86d30fc61d8c38a86ed003a19a417788d9027a04ec00580d5029e081410d821f043a36b406b82290545035e6958cfd1b6e012c06b40db80ae4d346ee8de300ae4d346ef808b00da025436987e30dda015400e812d0232036c08d8d8281b74d3415e8d7281170034036805d00ae025436987e30e2a1bb4333826501b604540458e1c822b003400e806d0cd20bbc46c813d0276002c06a814f040a086c10f821d0baa348c67c8daf07b2012c04f808881b709949a686671bce022e20e83da80af01740368057012a1b4436986d50fc21f8c3e887230dda1c2404580db1c32007400681ff07ce19a41778bff2562045495f8dd8822b01b400e82ef027a034433488d70cce300c08c81f9129e4a4c14b81e5022a069206dc08b1c32022c6e5808b00da015c04a86d10fc21c8c02e801d0cce07e409880db1c7e2a7c0f2c6690b722ffc19282748263022c02b805d000e007433a86671bda38f4346836f185e35da06dc077012a1b443f087230cd223c41be8297032e1b9410b821b04dd022e0368057012a1b543e887090da61f8c38a86ed0da21f8435d805d000e36b404580db05de371c71281f90ac24a4a06dc6030c1615d4003801d00da199c3348bff1806236409e813b17fa002c06a814f0b7208146958ccb0436087c0268cfd01af032c044408b80ae017403686690116371c6ef8e2503f201dc2b0837d032e085c10d922a8117007400380571b5a180c30585750cce022c6ec8ce51bad022e00e80570c06182c2ba806d012a1b543e887090da21f84391805d0cd207e40458077245609d410d86e5042e0a5c0cb81de8117199c3348ded25aa15845fe8329192d015e02b85d500ba003400e86691b9e022c70e40578baa017400686691b9e379c70e807704c2086410a81970436015a02ec00d000e00746fd805d01ae37d43528dbd1c0619d430586030ce219a42b0857519262ff454c81f701b607fc2cb82031bee2c0c3ad824e81b7376c12f8d9080bb001c6fa800701ae0074007934d00b9035e003800d0baa37ea02ec05d1bb500365f7800c811707e40f2400d8846001c338800d0bc5019e0fc926880af01b404a86d50fa21c2400e81f9245a077c14b86e4801b003408c86670cd2015c133835900ce0adc7044067800e37d408c86670cd2099c1ac829700da372c0fc9265012a4b4c6f14057801a0074036865d0cce19a402b934d07b2107c6648e331c7a38646f1809505de1b4c5ff8c030fc616442cc868b0dda04f406d80d907dd015e0068e19001a019c2db8007003a01b432e86670cd2025436886d30fc21f8c35d86ed0e2a022c1778bff1806015c09e83c30016036c06c82050442087406b8bfd0a5618bc2b287ad0f5e1fd43f487a10f8e15142fd8bfb1982155466340d78986372a045c00700da003403380950daa1f44384808b1bc6199c13085cd0ab204c2045c01d00da19a405280b11b9638640fc80950da21b543f087d10e461c24915827504361b9410a8297129e378a033c0071be9003621180070ce200342f1400f8c06182c2ba86671be236f47018e010d1a158464b400d801a0efc00e865d0cce16dc007832104ce17342bf85770afa31546278c530c36463a007c00d07b200341df806d0232199c00780950da21b4c36a87e10fc61f4435d86ed0e12017402b82ef1b8e07e446e894f00ce156414b85cd0152043c08d8d4080af0074036866917ce04f4001806500c6162402b8c0080bb01b400380950da61f8c37681ff003a0464334934f11ae04f406880d70b19003e007800d077e01b433380950116351413092c300b9) (ReplayFast.packedGroup 6 0x1c404a808b8822388a007c01d001e022c02a8cdf00f2001c08c86710cd204546b3814d005a4b5a08ac079023219a408a81310db20532098c0071a1234b208ac119022a131c0168116822b19c495d408b803a003c03c8007023219a40458df51ace372c05f8af5029a07e406f82a281170074007805700f20464334808b15ea053401683eb0262106c08a408b80ae001c6b78d5f1ab64a9c20b80bf03f2022c26383811aca0ef4004c8dd0d5e00240f0408b800e106c0458d6a80af001c08c841f1a8a131c0168381242635946af8d671ab649dc01d83bd017e07e403286bb0fc21b4404a84090baa35aa007c0571c66003c09a8057000e13d49a68e3f0b2e378a09ac01d00ae079433480750232053406f924115ea04d41768df4826b003c00e805703ca068c09a84110826395a09ad2f1043601c433480750232053406f80d1244e053c9208af5012a1b4436a87e10fa21b1c35d86e7026a07649b08d371a1e020c0908ce300c208e495e41d980e2077a09acd3b1a2604d46de41a383b2068a0d2c21b04e1015e0078057269a035c57a800709ea08840d28d1b0b2e29a20d2c1a51aa9036e6fb8ddb0b2e380a02bc00f003a015c57a82a1001e007402b8af5040a183c30182d924821ac406d850d25e2077e10d81de840b01c411041df83f248aa06dc05715ea4904358820501b6068c6fb806f033a4aac8d240578c06182c2ba80071ade356c2b080071abe07e43338d6d0d1a2ab2007c00f07b2007402b81e500ea2bd408c92410cd2053406f81de854735241518d1e83bf37d46e58d4905d6347a02bc00f07b2003c02b8af5003a490433480750232053406f81df04c208146fb82ed9b9a352c69082eb83f20a8e14f8121148908161bc840f00e22bd404a86d10da61b543f087e30fa21aec351870900ba0814150d2b51a6d081633480750232053406f80d115ea067400880371a26340c0fc829f129d017633480750232053406f8af51bb6344469c805d1b71077e33480750232053400f802b15ea199c2e680b30432156405a85d5044201c4207800d1bce373c8d38dfa80af003c0038d6907b200740038d5f000e356c0fc805704c235740ce840f00e202fc27a86670cd2025436886d50fc21f44391870904e209d40ef8203064e0f746014057800e13d433385cd0afe17546b583bf07ba2a1a007c01d023219a405280ab0162101420e806700ae2bd40a6802b01a2037c0078df51c66352468f80710242025436886d50fc21f4435d86e7255a04444c28dca801f19a405880a50232015c0a6802b0156003c08dc57303d9017609092ac801f007402b8af50c1e180c16c8675001e0dbc02e4057800e107403384051ad235ac6b68d6700e20efc04a86d10fc21dbc5e38d56803b001c27a81190cd2175c02b8d6325fe389403a814d25de00b406f8d190242007403785971c360fac70c84050836019c70e83bf2451007602b801d04aa377a02bc5d70232015c08d934d04ae016495880d68237015c00381190cd2046c102807907d6359c016814c840b046c2eb80570232183c30181e515ea016416c82550cd22bd400384f50cce068c0ec8de31c7a37346a5868d053e2e94101827915a1076633480750232053406f80d115ea001c27a80710826165c6dc8d111a72048414f81110dd21ef436b8095017a35da0d1c66900ea04640a680df01a22bd46f68e57040a01bc53886e90f7a1b5c93380948237180c2eb860b0aea015c00381190cce046c03c83eb005a0dd41c092131aca35bc6b692a7077a105c34683b5126a1d5c3e886d5012a02dc033875b19b9046e30185d700ae001c27a81190c1e046c0d18af500b20b6412a80db03b2165c110cbdd1c85076657a8a688347180c3058575000e04643338d6b1ade356c6b680d7019a1a342b0807704aa24cc059411b8bae1ac4003805709ea046430786030cd203040d1807515ea053402c82d901a2037c12a80db023601bc04a86d50fa21b9c102847b2501068e06086b1000e35bc6ad8d690ac2003202cc6750ce619a402c40d7800e2c4a02bc00709ea046405880d700ae4d3411081a303b1088605885d7269a088457a81190536392408ac1151c990a6e2f08420845334e41bd8d768443001c27a81191ad635bc72492e680af001c06b80b1014a13d408c866900ae07646b3814d005608640d1cde30b2e38cc7248e3680af035c05880070232015c7248d6b1c9a2bd408ac47b1a99015e00385d70162029427a81190c1e180c33481a315ea053416c802b01a2037c10c8057017a036c6ca85971b15036e301860b0aea37ac08a80da8347101405880a5000e13d43348d6f1ab635a49738071268e068c10c8d5919ba065c05b832c81af101405580a5023219a406080d704424d340f28af5029a00ac06880df1bc6352468f806f0242025498b86d5052e1d62110c0d70182101405880a5023219a40f28af5029a00ac06880df0432378c6e58d491a3e01bc14f8121250d015e202800709ea015c03780950daa1f4437382050b2e37346a581351a4108166aa8d2b026a376202bc4050162029402b8db91a7201c414f8095251a4b3a0f2c0071acd035e2eb813101ad06962cb8d38826b0a7c96641318cd2029408c814d005a108c1f484208237180c30585750cce395c6f58dd71aa634a40378561033a0a7c09091b117ad))))) (q (q (q (ReplayFast.packedGroup 6 0x91612382450d051d8e065816d24c11d862c181cc8ebf00bc1d2475b8c3e1a0a3acc6a524a11d4e3a9834e802303d400780108eaf00840e54755808e49823a9c26707b5093614b82dc8493093433f82488ea346b42a441d38056074a3a7c555074d1d161db84328e8705fc9624741808e1cfe06592608e77054401b81e48e67032c9574721808a024238fc083264e081a38ac48901e91c362ad83858d460d821c1c3850706185a36fc0610dbe4cea384c683008e091c95747038d561c5a380c5570d3a144a37fc6970aad0b5e06e811682630edc09842cf859e182416b40db80d6036a37ec65f0fc90036207800c8de301bc99c46ef88162f1a376c07115d51ba632f92a08dcf01ac99f46e58cbe463a371c04b23791b8633491c48db345f48bd46d78096072a36ac65f24311b4e32f91f88da319a48e145a18cc216822cfc6610b3d1676330859c8b3719842cd44d18cc61342266c6630999151e30d85468a93186c2a4413780da04da103c06f040d04e60368138827b01b409e408380d6020a09dc06d0275113e30e844e889b1874226420b80de082a1f1c07107c5193630c864c8d1f197c34742f38cca0bca269c66309a5133e33184ce85f3199417c42f78cca0bda17ac66505e9194630c86508897187422546918cbe1a422a5c61b0a95150630d85408a87186c2a146cf8fb21f22363c7d90f611ac63ec87828d5f1f643d245458fd21512356c7e90e3d11b63e8846c8d571f4438146a78fa21b82352c7e1254511a63f084688d471d443a746a18ea21cea34fc7510e411a763cf879c8d371e7c3c746998f3e1df234bc79f0ed91a4e3cf876086ff1f0c1bf468b8f861eea344c7c30f6519c63e1876a8cdf1f0c3af465d8f861e9a261c7f50985196e3fa87b48c1f1fd43d645fb8e8a1f022dfc7450ee516f63ca87be8b771ef43c945958f7a1bf2235c7e308d5163e3f187548b1b1f8c380455b8fe219ba2abc7ef0cdd15163f3866e8a1b1fb433745098fd619ba27ac7cf0bf5132e3e685fa898b1f2c2fd44c38f8a17ea1bfc75306fd0046355801088db1a9c008446b8d460042234c69f0021079605e81e488cf015498b44658cc64cca213c65f0d2510863338732880f01dc8e943ef80ee47521f5c04b238108de03b8236812301cc04841eb80aa07aa1f4c07907d107be02a81ee83db01540f641f180aa07c210cc0770431084603b8210842701dc109421580ee085210bc077042d0f9e333869c87c3199c34c430b8cd20c2a1edc6670d2d0f66333869a86eb188c233411d80a60472044c0730111023e039808e822f014c08b432d8c42155a188c62308d90c3631184688613188c23242ed8c4611aa175c61f0cb50a8e3348310854319a418642298cd20c22076c07501d9051e03a8146828b01d40a2414b80ea052a0f9c05503e5088637d818c840b04ac0c741f58a660e2a0f2d31300c1078e029924683bf02fc093815126264ab20ecc0bf255905c618c824a82df05c4340816e8347030c1ae826e823701bc177811b026d05362aa83a4826b13fc27e925f0661046e08d820a8263196425e411ba65a1bc208cc7950e8504563a2876681b702ec4a7821f0d9d035e03580bb044e00fc041409581a6047c088408b834e019e13280550235017603b919880b309842e64057887a467a00ec0b3004a045a007c7bd0dc5001e007805d003a001c02b8cdf0d49015e02e801d000e016408c805d001e007406d8006803b003c08c80bd0182132c920400780ba01e408c8669000e053401683eb0162101406b400780ba007400780070c16180c6ad8d671abe07e402b81f50aea105c2b08ce110d2499202ec00f000e13d408c86670cd201749a6826306aa0d641ad8297058e025403388e5011601d4913814d2482053c06885d90452165c0fa4095801e017408c86670cd2098c1ac82b706aa19d408a837300b319a403a8119029a03440159227029e003c333826306b20b1c14b835506b64d3402a805925d208a404f840500de493c04a81311a610456007805d0232036e333866904c60d6415b80071ac10176007860f0c0601740458af524824c7c929836705a9022e05e80071aad017600781190cd2022c03a814d0056495c02e801d001e001c27a86670cd204540fa80db082e104c95c85bb0b7a378c0fc8a79040646ea08ac05d080a19a40458075023205340689227029e003c57a801d0cce099c2e6835506b20d6c14b822903c6103c72a8d4a80bb022c00780d704be017403780711bc9017600384f5003a003c04580d704be099c06d81f5012a1b443f086bb00ba165c3508dcc81af19a403a8119029a03440159227029e2bd4007866706aa0d6410c835b052e4ba4114806f012a1b4436a87e10fa21bdc373818d022234c2045c01d001e0c840038d5f1ad2356c0458413080e156c6b5408b83f2001c6b48071001e04643338669012a499436a80d71aba1f44133870925520d6200ec00f000e046430786030cce19a412c835506b20d9c97d82d4801f001c08c8669001e358c03a814d005a00741f48e1a803b001c00792ff1ac619a403a8119029a037c68c812101a2007c015801d248213d403881151b8e4d346ef85971c4a0994045809502631b543e886e7130a044208ac01d001e37c400392ff1ac619a403a8119029a037c68c812124824ab435d87e10da2) (ReplayFast.packedGroup 6 0x240c41484e701e236022afc32108431904210407d80fa089611288c08403089c761412f837e152a03fc1dd098901f6421807d063604bc100807e825f01f418d8843111a04bc100c63b05d60f6c2ad861f000e13bc8ef412f908635cc05180a106b201dc03a902f222e0ca41778837021e3f2a03fc07f122213ec491407f89e613fc496407d911a210c6b980750abe20b40878f9100fa2134279884880fb01e4039806900ee04cc097887d122213e40c28f991cf23e8c7d0820100fa01fc1bc8d9e905b20a4279882c8abf01d481788750abe20a243ac10f1fc121162eb83da904f0a5430b481999da14522adc589096d089642188751032209c112855b10891a863ea864a8ab7233c17ac13300e601d40408e8e844b35cc42188751032209c45d88a50c32028c0398077004e01d426e81330512199480f8e8f1f2208942ad86a105ea0a7c0f5901a9177212445d862d0c32199426d93148997132c468c6990895209e45a88a8903321d400388d1111a209c30c86651032212440584d723421f542a288bb8b52213a40cc6190cca229426b88bb0a8a1f548d08818917713bc18d85a32419209e446882709be135c48148278a0e1994413849d1175209e41385a9121522ee30c8665230a1f5445d85449b4b0e5c22548d190ea186433284e31b4a23442bd91e7119e369e09984649b4b21d431684e30c32199445d8d9b8a8a1f54248864a9b33352c2a24d959e623c6c0a98e669b2301cc00a8077004e07441284d6d863201cc03b827f1ad922d618d807300ea22d26c6c4131b25362e2de93009aef3cac0a98e5e920b14a42a1484390860b8a466c07300ee01d409980811aee3a3410e8e8a916b13b40ba48278c32209c466890526164682421c84306361f1a44dc3dd0b35224e1ee84cc90b710e422648438146009c0f58d731086223440c889310b62294099810f00ea3e340ee805f116a160444d4d899dfe39640a98f009b0718e48f74d81886e12342264d7f89c214226bcc3dd0b3d1f1e0398025002a01d43e3816e9aef01cc03b80751d0e404410f90129aeb005401381ca9ae70284012811c8adb15b430b4d6d8b66093a6b5c50d0cba15026b2c9230652233a6b1c015004e0742472c8e50b39352e43a88bb8b5222ea6a4cd491a95358627b919e9a93352479981571d511cc639887f89a97352c8034d5f85561ade35b87de9ab31f748c248d18b5223426abc4f7099d35560ac81511d31354e36787f894eb29d42844bef97de112a6a6c68106e5352e78e81591d2135260a881531cd135060ab8eb29a7709740d781ec9a73095c6984a8595220e4c54241b78cbe16a42dc9216836b06d40db86169a6f185c0db91b69a6b45fc24884f30f121e6428a4d31834e07b2696c733063a4982234c19908d134ae03884110d4934a60228d23819208cc9574d2182fa0c140a24d1f8c5e1a4268dd121078644d23f9c7f30fa534668ca864c8a9314a42a44ceb99d602cc03a91b69a271864688d30b2309343e3fa859c9a134c0c26742af85ba0baa153c2a70bde0aba67dc21f19f5340e025810499fb067467dc083264e1c4267cc21f03b233d699e808299db1a742ab4ceb80ee097c0594ce78b664aba075c0eb24210826104871099cb087c671c19d0e213386027803099bb14dc668c6450c2d333e0bd80e5023933362ce8ccb864207fc1144cc98bd61a3a663c0c9255d330e199828b045133060ee90be997f149c2a14cbd8d3a1ff264bc4eb0d05042627583088207042400b810298ab097c1ab4c2f8d5e1ee2601c5b10d052ffe30f83ab863a16cc34143a18742006c1d54bfd80920e041d14bef8d32155a5f1c67108012f8627b8bdd89ae14525edc5a510d12f1e3bb87a30a8217d422542f7864a0bda5d7c3910ef2112a5d2c50d0d16167a589c4850a392bd6190830a95d7196c3b44ad38eee13ec568c7990a252a7e8e6864a953313dc2684a798d321f743254a7780da01c43f484390f1629d63bc844c94e3189c3254a6984be0d52522c5350a6600c2385c2790e15261618a8682930724d41f347e989b21fa249ac5cb0b9202cc21885209267172c059491fa6420d8248ac4850c952396345850c91bb19c43c648d784fe178a464c61b0cc215ea434c07100de1faa3fac7d70f711fc6985864a8fdf11943f6c78b0fae192a3f5c5290b3d1fa621c84d28fcf005c0e544c58ace1a2426247e580924982198c2ef06611f8e02581d08fc3056404147d98c4207423bec4ed02f114b61de83c1220910ee041877d031d044614f811081ef07e40ce806f006e076406986bb0d7a11a492d871306a6253c949820b0c6e0a7414f852d05ea03dc39b843b0d9d1f4602492ae8f9f05fc08b47cd84821a0a3e5c4ef0d051f2632183da8f8f041427781748f8b1b3c3c584cc8f8717241ed47c1887213323dfc40b0d491ef601580fe8f770da434147b5852e4b123d9c5dd0d0513d627a86b705551ec602292ae8f5b493492847a782fe09641b382b9069d1e4e1aa8357062e1e4a2efc5df0d051e9605884328f3f004c930479d808a49823c1c0c9008e1e0a3cac3570f270a2c8db478f863a16cc1284783847e4aba381c19b040e1c0c0e1477d8d921be23b9c37708d50dfe1bf84c48edb05fc16b476ba592063a38ad2c70d4e1c54031471f806a02dc38f47678bb61a0a123c16b0d05)) (q (ReplayFast.packedGroup 6 0x44a41e391268d670edc35983a70bc2372c78dc3bf077a0f048ab4dcb9c6a0f0c71346b3800e1eca296c3b71b961acc78e83bd078214b478d915c8a5b14b4359851e9f1b007c009831d01fd382e70590a69ef308f436b4f1d8a5a372c3598f1c9edf09a40fc8de49e3b0edc8b583c51e3a454a7a3c7f3260d3cce18a81448e4b16343924e558132004c72a4e1b8132004c70d43a78046004c3118621074d3c7628f8f1b8046004c23183a29d67007c0098eb29e1f02a404c801f00260a140038e431d67188c0824dab8c8636aa42dc4d910b51ace35983bd00a63aa67f990710246205a359cdcb0d66205a74ad05b077e415a714c4611b9d38960118013074537d63b593108d67007c00986b300a63fac09190688a5b37d4296483f83ee4262296ce25107e372c1df83c11c520ef41df805522ae43542f08e4f0a5938966fa8e95076e02ac04c892922a20f0c7124e95907e3a546e54e2980aa00847178e2910c524a641f855b092a24a274cc29f22853a561db80ab013210cc01180130746118474680211c9b38bc7268e569d1b015486c8e5f878e435a72bd0a9078e429a6decf37024636f402a8f53076e008c00983a50aaa382c7a34dcb9b963e0272acd2d0ecd06867908f3702de06847364e4f83f2218a726c1f710c5372e1db83bd00a63c4c7bc8dcb1c93008c00983a50aee36320d0c1531011067e0d0819f098539162ae864b09861f4a41fc507107d390e00f80130d060c6c07f411b833a046a719ce330d05390629485a50a8538fe34987dc9c7b1774341836905cd38de00f80130ece38ce07f8e3186360b9a41fcdf5084a0edc41f83c10156026421991729c5f15543f14e299c5207dc0fd90db0bc242f2714d083215a07e42f0908e907f123c21280070ab601548b490d90bc2442c0fc886d00aa43648b485e1221607e405f80531fe238e405480a70ca21f6c3ee866f0d3a0f2428b85130076048c38c84d509c6060414b876703ca45141ad834f062e20fa712c43322d1388e7eb812320a938868938e1d877a447a3a7c02300261d3a6c5cd891b15386e0b580889c33015486185e119f5330e2aa8cc28f3f02643cf4e179c2e402c0ab8eac9c2f05640a88e949c2b18846014e1380a63e840908f369c1b189c3474e0b83ee2032120c241050938262ad84b49c0b0c949034e038156008c2634e0186360b826fdc023002637de2a883a49beb0edc2ad84bc9be3137c28a412f8b5a04ba6f6c31904fe0dca6dec3bf07863dd247ac0531ba5156e2ad88f50cb236f42588ded113137be26b86fc9bdb0efc895455b8ab623d26f4c3bf0786446a6f0c1d1125b16d434148f59bda23d46f4892d0b12207a496c013004237740fb892d1bc137b647a8dbd077e45aa6f5c437089537a62c488609bcf11cc7d54de580aa378e84081fb2175376641c818920dd36f640b85831b7a004c01081d11bb223d46f081f710ad37860298ddf9f6a048c81d48f58b1223d26eccdd91bbb01540298ddb9f82048c8214dd98926229a47acdd90926125c47a4dd99056123c40f4dd783f207dc84748678762219a6e9cdd30246049c7834dd39e6204847ce4dcf803e004c0824dbd8cb236f40558099086644da6e6c12320bd372e09081231e79371e7f081211edd36f632c83d1226d36e635187fe9b6f048c0938f0e9b6b1a0c6d7c4ef074536b619091ec91070cd4189836e90fb220c40b487190fa21c26d5c05500a60d1414582d89b3f014c7ec812320ad363641783b1103d362e02a90b903f641fa6c4c1f903ee422a6b9c1f9101935960fb909499f707e487b4cc3802600840e8492d8b06074248cc0ab013210ca485d1f506c11c76308861503711c6e145870f862a0c2a379c17b022d1b3627783088bf7006c0118029005e460c18641378702131a005c64307c1001605d929a80070bbc10f8005026e000c0058cfa800b1bcc936871b0d9a1bc40028082827b132409e45c18712185a136c0e90239081e2b080710b2e067410381e10b821c3a103c26d040e1c742e0c5fb0b8109b61368d8b0b81237e1cf804b0659236e0c588cf923e1942463c31d02ea1df406f921091771434345859a91571a2c3c648a5822e0b62446c313198522164b789e301e22daa441c83f01e2227243ec8ab037e215a00ec053003921e63ea87a30a811e1e3c3815c90ef19a4189868290eb171432083da906f16ac41b484f872a21362948540908713b4290483d8c860cec1ec4837872615023d8c67f0cfa05d43d88172905b149c2d5854107fe1a5c3d444038a1a19c4201481589ae13dc26647378092024217ad0c1077a430a112d0b3218a165c86640a59ada01f6421807d10ee231c6b980a300e6005401381eb10ba02940ee88df0aee236c0e781bf1d6a02dc7d78079212e237c46380a3014201a414f909106b21a142e28d8d213d029643b807900e6005403b802721663af4862821f044642e483f85e1039e155486383ed218101f64218d73111a01f445a822505ea1cdc17580a511091cde41e8073004a005403a84af020221e440a80f1021e3622052c0a50146028431e863b110617341ac88890b720ca488c42f5908622d46b982f5109e080c03b880b021e3f1217ac84305ea210c416873704062462416c3211aca20a631d83d88e6f0a2405180a100ee0bcc39b877921c60d6431d82eb095e) (q (ReplayFast.packedGroup 6 0x382a14ec0f701b6049c404424180a63fbc02a90d7024e02f401b80130042082498890a70396086c11f82311de233f4876420981a6049c05e80370d761af436086a506a6165407a818f0892141c27c8e0881ef1c5406d8127017a029c04c8055003e004c0a7815902a203dc86b8ef1206202240a2821b05d2090494f8233214e43b498881990411090600f80a7028a0ba40298fef00aa435c88481d903f2060435d91430e26348467190ec81ef036c0ac814f0132014c00980f724c239fa07bc14f01b6056404c8055002603dc9308ebe81ef036c069814f003e0f0c12083c702a205640d08127017a00dc00383b70f3e33cc6778eeb19e23bcc35987b31daa07640fc871903021aec35e82a5053a3b9c6908ec700de03dc3a286a5087e0f7c297837e8483053c04c80130481068638a86810a420682120d2611c2d08f61928f4683431c5406d8127006e03bc41582ff034201ec0ac887f02de36f4212805521ae20e436f81f90eae08f488441a18e2a20ac17f80db01de06840b78e171de2109442541a185fe1a0433d867f000e036c0d086df084a218c40887bb04811b7e09380bd006e02a4053805500a6435c7f79031214e05440fb81e510721b7c1ad8317052e0a7c1a7914285ff015468e82ff1de23afc212883b1c9e3b5241dc0551d7e1a0433d867f000e02a404c87bb10c60a140fb823d1d6d20ae38a80db024e449c212882a85ff036c0ac8d1d10fe19fc0938037014e007c6de842519f2051418a82ff107624a48764cf980aa435c054809900420c5c18e831b042243b467c8285221133e60ac8127017a00dc67c4dbd817a02a404c843b10961dac10d831b050a1d5c408487f81b6014c7ec8fef1cfe109443f4d1d814e026400f801302ce3ccc044487f8cfe02a4029802102b2212c18b831d042221fc7e38929843e088c4944715876e02ac04c8715086524a6340867b000e1d5c6c6908c848302a404c824090233dbc6f2880d83ee423238ac0db12521bec408880d258e049c05e8037000e01540298d1d1f76372406987151b7a436268ec80d024e02f400393111a3a20242768e549b7b146c72a4d1d802600843ec8da89023036c09380ef1a3a1df440888089a3b036c09380bd006e1bec96380610df21b24003867f0cf61a0468e87e1043638646c687571ede3794988908c8eaf004c3ab4d8d815202643dd82849a3b015475f81d90bc23b52494c50701b6049c05e818f1023029c0a7801f01b620340a38e16901b053c3cf474580de0674235452d8046004c27583a28343004c0108245039504c630882ec820f11c449440db820e0edc02a8053000e14b409883c301b6430c7a98fbb21ae372432c8e292082048c3b386591c5201546e4867f1f1a36f470d8f0f1022420475f82272175036e098803b0a5a001c0838d8d03421d14283851b01b620347b48e070d06347400f801301fd34760298fd9017a004c010814f063a1dac0e58d64901b02f428d8507000e014c4068d1d1e1a1a0c7008e370bc23d7c0fc876b029e38ca71bcd1d000e1eec1b28f5f1c623dc2719c0990026022473680531e1a048c05e85e1063e3d7c0fc876b0302054c7b882fd1e4138060298f0d0246347405e80070152029c8d983150bc23d7c0fc871903020a5c1a78f70901b1964003801f00263acc71940db800e02a400f801300423cdc82b8d870cb236f434190391f1a07dc07f8e1b1e1e053c18b8e011d5a413c108829701b641223a2c0ab034202643a241a19b1a04c41e1852d000e068408391271efa372c6de90a703ee2032718c29f0e311dae091876b00c138a600f801308be040427684be901b014c7f7880d024641b26dec659003e004c010810505ce1b5c22f91b29b1b363409883c30342176c7104d8d820e0edc32c85db0cfa148425e41318a5a068408383b722363634098911b0cb23dd425d845f0a4136360d0852d00a63f9408390650246108c88d84850792196433788330fb61942296c3bf077a001c0d081070a5a0edc0298dbd1d66363432c84bb08be11ec71b8fe69b7b014c23d8f0a9b1b0ef40d0852d00a611ec7eb48678bc243d20d0c3b70046004c1d281a1076e15dc6c6805f10cd1f3605480990f761f3414241a1834238a47be80531b7a3c32714ce29020d217e10191808343217c08383b7123238a428d8007074e37ec34180a70132014c011801f00263c3479b81231a5a0e8c73684af034238c4404814501020c544084e3f862e051a717ce3f0791217e1db802300260e8c083852d00a611847b4847b1e0d1ace011801308ba0e8a083c6b3076e008c00f801310be13b427583a31c9a041c7174e5787221ad635a844a9c9b007c009810707820f147ba485f9232217a717cf7f077a3dda6ecc1890a31217e359852d0042217c7178dd91d1a395c8b4906f0786144472691509caf014c72b4e2f803e004c27684eb02011ace29686b31f22217c0298dd91c5e395e1e384711fdd38be7468053004245a48858ff10786102c0fc91511c5e395c28e906f0a22201c93f4dd980a6376248cc3b712311ace35985e110bf217c7bf83c71ef9217e1e083bf1f0d1ace29680210d663e4478e851d1ef2014c42f8dd987820efc23d8ff890bf0da405480991d1a395c0fb828510be218c18e848f1bb13e461db80ab0132147c2194f1d9e3a0f041df91349e3b) (ReplayFast.packedGroup 6 0x6c429645498b4a1522379c0e50de51d8e19386d28eaf032c696470989b229da368c3130da1180e03680711ad2359c0378d5d269a356c6a28d6f0c16180c384474f8c324682088c56f0221079612f81e48e8b01143b1471787020bb238ac56100111c4e2fa84d28e2300bc26347098ac215d445947078cbe1432375c65f0cc6248236fc4ad0a391b763eb864c8d970a2c16846c3895e0baa35fc7ed22fd1ace35984db11451ace2d888ad0b4622e4434865b119117fe19d800a8b1b06fc2d68cbe8a73095c0f8452f8056005c0e8452d856607ba28dc1a703dd11b63fa864a88d302fc004443f8c2a0b52206c0cb011d101e1cb8548829b05346a0900e87bf13ac1ba43ad8c6a18ac3188cb8875746dc11886e086f700d41bd43a78a7200c2152c62705490e3e1ac8357062646da1bfc1af080d0dee05b8cf500c10d4e6f181f910190cae09187ad0d7d0a761aa87c9069d07864e189cf037e278a0c6c4ed0755044630285ff0c1618440d9825703d903de2c6870681b71234249849918ed02ae2d58540811318a429388790c99003e055809900a60edc007818d01120f041df8ff9086602240c6800f076e014c1e083bd1fd214b428f4089831a003c0888089000e0edc05580990046004c1de837b08660a74195408981ee04440c6800f01b61a0433d867f00a6001c0778055006e0efc48c832b1f7e330c7d981f71f4a36dc05e93110d761af436480891fa21f346c68e8304361f82044d25b00a601547df819903c20eb40448e831a3a3e4c03680d508d102260ac80888223063407b800f01b60edc1a983bd06fe19fc088437f86f6146c003876686f7014c1d38d4282230ef401b8053000e0edc02a837b1f3e3e5c7d481110bc2105473c8f9b00d602dc0fc93510b1a330c7ca8199044e07021bdc3bd076e049c1bd809900a6004c6968e491cf90dee09380bd0cf600dc28d850700a6001c02a8159031e10ec37d821b258e01846c6875706f607e40fd8faa86f70ef41db80531c923f321a9c3b7001e0634195852d00a603dc06d80ef077e19647d28db7031a003c02983bf076e0cac1d3800701ee0d4c71e8fd086a70634029800f077e01546b98fbe8657014c1de83bf1fcd0bfe26c8439089506963ea84d908720692152d18d0d1d0a761d183a508ba1544341424da40a1942120cced0a3108de15d82b10c2d082628d868283cb0bec11b41d983960cb2088c3a7022106963bb844a8343111c30b418d81b6048440b414d82b2054474d41458c0e185416c40f781b603bc47a80f68233001c34141119bf602ac04c8013086634b4296868281ef03dc05e80bf209a178407b80bd1d2903de00783bf00aa03dc0888e21218e4c4466190988223036c07b800f077a015408890c103b2219a088c0db006e03dc03085e11986362a083c40f0d4903de40086bb001e02561d786a48113089c041400f81b60154007905720820224827809501ea090c11f903903ee026400992611b0e001c1db80ab0f9a13b42198863084a41b207ac09900264aba04ac0531f42034c02a904101de384c01b83b70046004c756806b016e025407b86cb0106086c3ab90392622066435e846b06a60e3c07a906508920e8a07bc0951d5a02dc0298fa101a6015482080ef1c2600dc1db92c70d4e4c4407a903908921d3c2f09065078641b204acead016e014c7d080d300aa41040778e13006e02a40538099003e053c70b814505d203dc831829f0222060437581f7023240e4195835b050a086c1188095209103de00f80a7028a0ba4054809906ce3484824936d012b0154820819d016e01ac1db802300261c4438b92c708da4c4481c838f029a4192044c0db00a6003c7d080d300aa41040778e13014e007c0ec86bb0e2649340889063012a053c0448ead1c2e34840a2904905d23392044c0db001e02540a780ef1c26015482081d90d861cac0fc80bf0132004c0d28088812b014c7d080d301de384c02a904103b21af41a98037076e03d42248e2507224192007c71501ee003c06d8127017a00dc1db805500a6025486b8fef221207640fc876b0a0e041c8b488030411025606d8127017a00dc1db805500a60f0c212818f0df64b1c3538061102206340ec8fbb012a43420c6c05322063f3c04ac74f01a6112407a400f81ee068405e80db006e001c077809900aa014c14e8241084a003c70390c31fb220ac3b584ed0efa1c246b2400f848210941e1829d01ee068406d8127017a0edc152800f06ce063c37d9289049a0252007c1a1053a09041e181e501b60edc15280d301ee049c05e803701de02a40c6835b05fe112427780f502f21b740079323249a1b04088931121410bfe1db80db01ee09041e1871503420a740f282a501a606341ad8127017a001c05480990046004c14285b30bae0e8c6e5913f22aa1a0c14f840d09da4a1c212880683cb001c1db80550046004c6e481e521a10a9600380530046004c6a38fe503cb36bc3d9418d824e02f401b837b031a079414f86fb03ee44fc35390a101ea11243a74241853a03dc0d0871501b60154029912721ae3fbc069824106b60d9c74c837a84830a9481882ff076e02a404c82850b6638d400380a7003e1a0c0b492111de20ba4035824085ff38d400383b70046004c8b485dd078a1a0c6d7914e854b015486b812701de02a4096816f2646)))) (q (q (ReplayFast.packedGroup 6 0x3c2c1f450ed9f224ac27bac14f062a4ac41f480b1015e106c20f802d07120e0446b879500fe0cb4227c2311a3901fe03f83d51736197c273861d16f62e3421c85ab072e14242bd850d0ef2479c338844f0fd2055c2004caf83fe43b2572c5a915c920e64638d5d195d06de078897680ff01fc273814f00f24ac41f480b1015e106c20f802d028e20e418988d723c63c2c0db4839829e139c30e92b11f220fa401692b1015e02c41ea83150f2a07fc7ba8d5d0b0615dc5ca407f80fe20e2876c12d21af0a1c8db407f86261984273814f25620fa405880af0836107c017802d0712235c10981470b4e3c2c44691b703d60a1c30485751eee01fa41cc8390b4a139c7bb4795828e1e5286acf8d16f2356c5c148398c3a0fa441c8f0b21a920e60a792b1015e0fa401685a7028e139c18a83e907020e2495880af0162198430e83d50a121f5c86b8577065a16148768357054220e40ff84a11aba2d7a876c31505160eac68e50d78c3a43565bb8b910872434627f919e8f2b1e5415050bb9cda3f1623d8e749f5714a430d84e90c923f1428486af1f553f1e7e38ac8a14307fc389508185162234199863f05b60dfc168506389ca19847cf504f8cc22e442728f9ea0931fd42cd503983ba298a818c52b170540be2938629232d3bc68c28ef099eb14ac2dc8cf4a02706fc52c50118f6e3e32807c18b0481402e32282d497df18745f7446d83fe11b438950078c3e21da7f7cb9d0b722e527f5c189030625b27f3d26b15953f962dc8b829fa318ec1ed4fcf8c6e186c98a4f939e163e4a7e6c65d10993f2e314864c9f8f2b0c72a8ac49f8b19842d38b6d18163e627dfc5b70bc53ece02380909f5720dc2bf8b569f47278c7cfc3970b4e18742ab850910d21a5c35784010446101a2e0c3870b813e66286868b1f1933be2168cee9f273e442634f0b805e006c7854f918162027c7994f8d8a5616e42cd41b78642169c30e81b7072e3e220dbcb91171e2b0c0db857d17153e2629486611ad53e1e04084009efb14a42d386610c3a14243578f79872e02aa7bbc3970a52198430e8d6a9eeb21a473f857d171d3dbe189828b06660c2a586c5ab0b5e2c32799c2851a393c3e2d788669e170e241c081d89e0f0cb42c283a29197003c4654a1389ca13a42708a128e1b06243864ef1a4122caa775c6610c3a2e1c5c486270b4e122c3f84ee78a523b561cb8ebf8156465453848bb8b7222ea5d2c49d17493a6e346835e9b1b189c6c64d1d883634723f0c4250fc13a6620d84c69cab0e5c04448c99192395430e8e7f118e2e4c1cb8e958b560222746c3451d07190c1ec4e7f971a2e2c6aec5a71ab939f61cb8dea99f3278c1cb8cf89cf319a41458cdc9cab2e3c4638b988fff29845338a630b72347a1c2c3850ffd1e560a387949c9f47943f44e4d8b4a1512724c12d09a1390e5b38b6b168e2c8c5b48b7116de2dcc27b85a5064e1ba271ec6610a52169471bd1ad0a8538ce2d288669177198429485a5117538a62ea83da9c4b231c4564e218f1245fa70dc07923060c241ba838101f600c24c2c669130935962dc8d649c3313cc40c4e138c6213fc37e4e0b92ee1d3c598471780f200c407f8716985b1f543c48c2c9c1306244a44a9f953e1452616d17f1859381e30c861b171d33961918ce491fb003c47e48f9801e23e2700c32719c91ce630c88bc85f31ce417c4d9b8c56366a6fdc02b005a086405884c68e2302b405787109bcb1e245684de3805a006c0824dcba696192a3f5c1ff10d11c4e2d287ea8bcf1a643d445e58e2617942f3859f1156134a389c57b1532479c38947118e2208623f6c7ed1ab5330e66187f89b7b12742508c5a9b5f05ec07281469b1b12743f84ba98cbe2ea26c5ccbb1932197c6b34d878c4e1b743dc4d738faa19426b7c57b23ce35a627f84cc9acf46746ad4d6589fe0ec48b74d5d8a562a626adc439102934b621c88150c4e34b26a3c63b0f85350e21c8d430fd135165bd8b8517322e6c21c849d102a350e8f4844a99f314a467c85409a4334843e14cb9993a32e463683b109e645aa61ccc39195101fe30e8a5f16ee2e445c58b29087214ac31785b900fd30e627b8c98984b30cc6128c3d185a30e448c87e923ca4822327c0f10c9d350600d81d09a5b47943264d218bfa1a0a68ec41f0bc533f613e825299f330bc2cf47f38fe6192a67ac3b10ac9168629585b90b4133ce36787b90b3d33c60d4832c99df12cc28e4ced94f2112a673cdd312e9339648f918499c707241964cc38fae4c1a605c6190c3a2dc25d4c5450faa4c1a5d2cdd30912265254cc661174929de007889892531fd490449198936127463448db8c4e465a464cb6b16de231e30d88689173062c49e487f980a16e460548698cc2169443448799e763e1c2888f8890d314a45d248678cbe218e31387f0909f4c2c328484b971e16945cc483b8cca198459f483994e24614598482d85be383a415c49b093a2d8a408c65f0cc22e6a406c49d093e25d2404c1890481201e0038e42900713b446348018952236a21dc0b908750cae05e832a800b01ac00247e1872620b2102c0bd04090036060800c8f9b02fc5d444078b4a101a3d9c5a5109d1eb60658ce68f3f00f43f0476b89ae2a6239dc1270e751bbe06286ee8ddb030c94546e7881e1bb2372c0350dcd14b630c86e48363) (q (ReplayFast.packedGroup 6 0xb41ea85b3130a347426a8c2d11923142616c269174a30f46198c2d0c992e961af87490e961e243eb864d195245fc64c41fd80fe2a6c0fe8b13174a323e31085b1101a0c544c292b107d213b405787c31a3a00b41c483810c12051c1d5832c990f0e546b34baf872a1ecc468c8d10f512e960fe927100fe4ac41f480b1005e00b45d28213175d314634084ed028e46da5d7c5a70cc21f0c3048e8d10ea0f542728baf0cfa19fc28e91b7090a04b430e85570a8a1a6c3ea87e91de22df25d7c7c30c1202bc3348baf062e13b46904baf828e46dc3408520974b01fc958887507d21f0c2fe860903fa00b405783d50b66261426a84ed028e0c3c464c1ff119120362d88f9283fb07f403f880d1627351c958480d80fe203454dc33519be0f9a406c07f1d1a0f5495883e9015e1f0c016801b0c4a161408e82df020a339c5d2864b1ba61f544b68e2112d507f603f88752562107c3e18d4707ce18242fe8625066a0fa400d802f256202c427286610c3a0f542d381fd04263f1c2ab869b1f2219fc8db812d0fd2418c5bb41fd8b4e0f542d98315130a13c40e881fd0a5220343dc871303fe09440b491b6901b1abc1cb854083fb2e045c78b77093a1afa0bbd1ad109901fe03f92b1083619f4290807f0b620f540bb857d101a13940fe480d80fe4ac420f81770afa16c420d83d509ca20323f0cb7516f21f845ac417780fe16c41ea817709ca2e341cb8d4482ef0f5403f867f0b6616c40bb904e946f39e41ab82290c12076e0f5857482ef1984272817703b63e7c56441db8cc213947cf8ac122ba2afa0bbd153171d01fe0ed927102ee01fc42189e683b7076c2c18177146e076c1ea8a338afa07f62c481fc923310948ac41fd971a2e145c987e116c1076e0ed8e4f00fe05dc0ed8b9b16f62e649388627087213644f38b8d09da1474242864b0faa1ddc6d241db82ee076c88181fc8d6b14d467841fd946e0f5435a891914662c5c6588ca90b5a07f2519c4390cbe18746968ca1161216b46b749198cbe28dc30e8b05191e326464385ad1b191ad65868a37193632cc65d8cab0cc610e424e879283fb18746968d8a83b705dc51b807f07aa086c51992b107d2106c68e8389070215dc1348585065a1ad40dd823f0462246464c8c871536324c62881fd072210940ed90eb0e3e3bb2519c17707aa28cc6478cb3196234b46504919887224646548c5b1b7a395c98349198872356c69689190f162ebc63446b5946e326c65d8cb718d610e46de86b4946f136426f8c8694670f545198b7b173234b45c24a3389ca326c65d8cab0cc610e424e8a1f8b561e4e1cb8bee8b43126c1ca844a82ef05dc30f807f00f20f543c99103193e49c4876831310ee210c26a92b107d2169c05880af083e00bc016857d0426051c8f191b723d6182417584850b423f3421c8b128b4328dc50f85a11465327e1ea92b109ca106c20f857d101b16247bb45a18872198430e852b0b7218bc7c685a10f721fdc367880d0d211e4e0bb861f00fe18741ea8315130a135495883e9016202bc20d841f005a160c46b857d0f2613b43ca81ff10d2357451947938c3e261426a831507aa4ac41f480b1015e106c20f802d0702235c2be85890f263df464f4d618c3a467264fc6610c3a169c7758d611f32327a6b0c4390c3a3582775cc83189e3bac64647938f26456a7bbc5a70fda3dd47bb87a1072e21327bbd1e70cb643527bacb8116ee2d745c584f7084a16e48ba47ed97122e445cb87e116c905de3f681771c9f440c67cc62124e20c544c284ed25620fa405880af083e347401683890702235c3ca823106592c4e4e89063143d05de58987ed00fe0f5495883e9013e106c016801b255e3dd48848cf909b205da67ccac920c62e3a0bbccf9062e13b428e8105090a05dc538812d1c9d33e63308fa3139d32d6357874a9627139465a87ed00fe0c541ea92b107d2169c05880af0836107c01688d719f213b428e848516262e3c5be8ed588723f32589ced5162533e62d3879503fe33e276ac43914e21f543c48d6896272ddc4ef852909da2c4c76a4cb589ca1fb4958841b0b4e45847bb8cb4a2c3169c330861d0a8a1f543288839890a148a3c9c5a70cc2187441c855703fe1a6c3ca87e9025a1e4c150515b9efa3242657c5a90aad168629584390cc218743c487b7173e1fa465785a0a02304b40ff91b68d1f16e4317868e9dd716e41c8842522b51fb68b787ed07aa4ac41f4841f070215dc2c28eeb16fa2e1c7f78b6309ee0e448b04eeb89ca3bac24e8d2d14e22de43ea85a7202145be8b787eca2e710e45f7516fa2322dfc5ce8b89087212742bb8585172e2d9435ac3910d6a48225e3c397178d457621c85290c4e198430e8d5b09ee1e2c3c6869b0d9e1a2c3fe82870e26332c9035155837e465a8a9cb771a5a2e027e6c3971acf3f343bd844a8fdb1fb41ea904f09ca442421c85a70cc218748a98d6720c62b028a9cd61170144265bb9063157d413e1ea8f75a09e2b2a773cd1d25612036190828704511fb6884831507aa13943f68b8f16fa2e1c21c880d1ee91fb618a87ed17022dd421c848b1ee91fb624e8ee7093a189c3f68b76a233136426f8c8aa2130c541ea8b9116fe2e745c484d9087212747bac5a5072e112c3bd865d0ce21a2c20384010e2606ec03d81ff04a101fe7ba807f2207) (ReplayFast.packedGroup 6 0x1f823f6c5ab0aad113e1f492b100fe113c1c085b307120cb405787c31a3a182411887f8889f4ac420f841b18a20fa41c085b307120cb4016844f062a16cc05780b10c4619a43e587948fc315ec8f3917e8d8f16cc4c241db80fe076c36384eb095e49c428e46c783b64ac41f483810afa1b1c26a841b083e16242c18d4707aa22ec2d287ed0fc2246454c48bb9eea1fb2363c07f03b64ac41f4838707020c24258841b0b06188c51b85a30afa351c1ea88bb174a2a6436387e1123313dc0fe8b5f07262462363c4e109b632143638c4c974b2f243f64a9996b61b1c5c14a3790ee26147c848bb97222e0445d8b8a922b0c9c21348bb89f607f20edc07f03b61fd627592710a41076e0ed807f07aa4ac41f480af0fea21d43e1860916fa2e1c5ca85a70a5613cc21e917f0f1a1a2c2cf81ff0ff2381c8cf47f9805a188c2d88f0b061e261427781468feb076c1ea8b7d170e2e742d384f703fa2e542bb8e0700ad1c5e26d84e119111ba606485e283b701fc958841b083e076c3e183e70c12189419a8dbd07d20e041c3801b005a00bc9588e030cc21ba42d2871709de386c2428d6f0fd713843a7c4db16e91c5e2d280af0c3219841ea8c9b028e1fac6c38e208dd3188c33483d50dd213bc18b86830b6225bc5c08e0116ee34d45a646e9993611b630c86610b4e4c520edc3e907120e1c00d802d005e4ac420f841b0162380c03f83d508da0c4c46b8c510e2e169c109888d03b613bc70d84850dd21d3c45d8d450c323924719474f96fe2e245d28e0a8dd32e045bb8b91165225bc27b874f03fa1f5c3fc8b8a83b74ac405883e9005e107c20d8c510426223446b85a706260e2401680af00f20f5464d814723c6076c19087f51a42323c5c18b7909ee1ba23facb91191e2e2a236d2b1083601fc6de83e907020e241c3801b005e4ac420f80af0162380c03f83d519ce1fd448a84ef1c36121454c8627117611b451b8d458afe12f251bc627169e2e0c5bc897109ee062c54f446d88da28da54ccb551792395248ac5290b4a0c541f4802d256202bc058861907aa326c54c47f587d20e041c3801b005e4ac420d8e0300fe1fd448a84ef1c3612146a28e570b4e390a72bcb77169a2e044b784f7031614548e693069c87189c1ea85770b0a192c3ea87b71f1a2d7c6d2c97100be29826a2cb5517122e444bb858503162d9421282e720b5245603f92b107d200b41c3838119ce1fd418a80af01621e542d383e907020e24958841f083619841ea89150aee369248ac1ff0c320f5473f85b3065a08c42f147f587aa19b426a8bc91c020c2431385771c923e343fa891499cf0fa41c08389070e006c016802f2562107c05780b11c06198403f862307aa169c1d582131c8628dc6a284ef1c3612146738b551cab2dfc5c489771a6b062c69a4d45815e027c0588d44946f00bc31184d519362f241848317090a22ec51b8e489c8719a47008b7717222e0472184f7051633740fe8b8a9c9f0dfc1144e499706135c5bc4e438c322ddc5c88b4d17022ca427b8627064e1bf20edce210c1215d40ed837f04c60a82710d1b70616097c1094e0196ee135c5c04da58c32326c2bd91e716ee45fc5c0471789d6210c38b47f983b618243fc4bd38c3234445e94bc989c236925e1cbc909ae2f0a6dec4eb0a41369626d8c8a9b1b10942894d8b89c2136c61447eb8fd60c3a54cc79503fe2a626c3c681061212146b7c6190fe1356e19082a09a8b1e5433f8f328d8f18c429485b91f1a0ec43dc86c70ac9348656586191c7a06fc5334d19a32a192a67cc04d074933c66c38f8c99cf18644314cdf837e2972572c5a515c932ce27484e1145d328619391851c021f4c285918b0da527de27084e913ed28c627084e91461327e3dc86c70acd326e27084e913c1324e27489e28ff313dc3c587f90ed62bd6903812d15e90eae2d88f0a80ff01fc1d58b6e991f16e47c692391a3d0eae95883ab1a8e15f403f83d50b4e2d9c5b98b6d09fe07f235fc61f0cd20a2c31f861687570eac46b86be8d6b1ad41094a9b96ce2dcc55e8b6916da16a464748d78b624ac41f4841b083e235c78546bf87562a6c03f83d52562106c35f4c8f89ee07f235fc66116ce2dc45b98b6b0b4e189c7d589dd10861afc5b44c518b66235a61ed2050c9930968e78a7092530a2c15148c98b4a346442646bf89221afa1d5c07f16e223241d58929191e2daa494c07f1d1a2c8c43a8b6d16ce169433084db1f9d0eae464807f07562dac2d88cf9101922ee2d289291f190eae294807f16e623249388b7118162d9c1ea92b107d202c4057838709b622ec5b68c2509fe0eaa612ce790cf215fc28e8b57090a0e4c75f48c980fe2dc45b383d516d2232443a8b6d1f962e9671087d4919301fc5b38b6916e613dc46483d50b4e15dc0fe8b6c919301fc5b48b6716e613dc5b8862709ae302c33083d516d6169437e88691c86155c19081ff05161a6c72482a287572dcc5a38b2306ae0c9c16f911683fb3e3491c868e80ff0f5403f8875153607f446486210b62203418a898525620fa4057841f0f86351c68e802d07120e041f386090c4a09a42c2832d064208c41d58c51025a2e9461248c980fe2c4c4644c2d8b5a1512464c07f10ea2a6c0fe92b10f8618242fe8625083e0f9c19088c9161a2e345cc8e551725232695880af07d2))) (q (ReplayFast.packedGroup 6 0xa2c51983210e9e13d42d2861b1c262dd227ac5a50cc2186c6458bc9087a15ec1ee91e709e917d60bb861b0b4a0a645a58b8916ea2c9c3a785cf864e384a27ac4d3202221a214cc299025a05dc3a785a50cc2186c2bd85f516e90a6686b85290cc2186c0bb83170532173c14391b105420c845ba8b2712da10f431c810f09e9173e30f90d7062e18ec69b84ef1caa115415742998c3e435c31d85290b4a198430d8177062e46e414385cf09aa2dd45938b6908720a622e7c6690c3e0c5c34185cf1fa105de0bb90811a3a1b843bc8b9109f620545bb4c7589be135c63a4a99a2ea38823bcc61b02ee420468e861f0dc20c5c8f7865f1cf21de427788770b4613842a2878123e6186c32f84e10a8a1fdc54c868f0afa2de23bcc65f0c36420418b84e1161a151428487810ef239f47858a998c362a628f9cf0b16f547be30d8d1d17362dfc73c80568d271a4c3d451eb8d5e1e6a40acb8d165225bc21e91db0f021e241ee88149cfb2d9c2438e7c999333242ce4f9f87ba3e7a8f4c1211fa50e161c28426a3cb16e457351e38a52167269bc6691a6e38828eac69f0f5546c614883012361474e0ee8566a39f135c70c4d3587aa1202690c8ab0b3534767ba81778dc205dc5c681770b121b842708b5d16ee10941ee848f1a4105de27085890dc22c340bb8b6116f6186c3318b51084a34744b941778dc22c3469a83930cc2186c0bb4d358dc216245ac86610c362c3469a51c587ba0ffa850c61b07ba198c2bd8869202217d26a1c3dd072e0bfc6a1877b025a1a2c85091b6990f126c64351c396ee47061cb8f929c0310f470051bd971a46ee1cb88a4961b169c58651b98cd238848db802b005e111c0da4e3d8c3638f22fad1e70cb617d27c1d1b91f05101e330861d235a101a8dccff7023e41d28d8d1ed04c2084a8bac019005645d25f1cbe30f19469e0b98175234b011408251a1a1da266a8cfc4370995467624784931321466e244848d132932be3308cae8fdf18ac3f746e18b061b828ccc0af0865463e13083e6a31b03a49ae4dad8b6e36b28c0c61910cd13062608cf0a2fb479c267517b83162062569c49b15a6472a568c49b15a145d60828172a2e70e44212849b23e60bfa8b7c321105145b621e84f323b545862128d1c8beb0f748c885f522bb166c8adc5b71fa12fbe1c88bee98ab46dc62a830aa2b300ac0178446a2a7088c20050d7868a28ca6c3c3351b0d418e32f8661197535762708ba89ab3219c5bf46e18b0a1b82611cc8510cd300e2958d5d098607fc86b4a9b89ca418a370d109180620ac3708a9b09c235645b18b7116fa2e6421c83dd1845356660186e1153644244158eed1816454c6ac8b2509c234426acc4e122123bb46058d591a222c826acc4390722308c17f83dd0d3235645964ad188720e442128c2305fe0f743bb8f7d15a1454e60186e115361384884882b1dda302c881d30b230a2c8a54dc82b16b62c9c5c38b6915362dd2876c43907ba334624d8c238722109422583ff0ce21dea54dc3910c5a29e417f46e19d1a300c4158a9b21da302c27291091dda0a2c33485570a8a1a6434d87d50dc233445be46e1a2120c5c21c9103114a1134096838d01de308c370832d0cfa05ca668c4e516b20e449048bef19a22de2884c5a70b5e2b1a881cd570fd20f745cd50ed89ca2d6c5ba8b090722229254dcc0316ce2dbc1ee8577153543ae21c9190a1ab006401783a299a310d4668506389c2136c637504f8bda2fba668c6210a623342642c5a71909355e21c8d569613169c2d78b0899db13dc57045ef8bf217bc676500f8cc619846384c4b98f212946254c238c2614d47104c15982a308a7e7c26b06bd3f1e5b18b8709362dc260ac4a518293eae5db84a117653e8e62e8cad195232941d885b922d93e4e21b8bee903f003c40f4d4389b2350a705ce0b045120ae7c9882b0922036c4d14f939f46122c7c94fa398ee12546214f9980ea009c7104f93891231727c8c117059d0766017801b0a6607627bec4fb17353dde2488b7c9eeb18ec6ad4f33883e3f42785c973165a3bac21e91da9de3395c5c3849312e93bb6331866116f53bae2798b7a9d7f12f41844e7f891e124c4b34e7989f613cc5bf4e57892212644b64e55862e05ca727c619109d390e18582a100ee382a719c07500ee0a826b4c317123205046b44e1b893212544ca4d69862e24646b4813f022d382e14882930061361e150830b00ee18246c34e038cc6198464c4e0189e6467a6f2c2550425361e19a91e3054209841f04d6985160d143218e4f05b1356e19a83d89a8b15ec8f3919095330f7454c4b198b4e16bc58c4d358af6479c1ee917e9a4313cc6f2917e9a3b129c8074ccd8a5616e46668d1e99cf169c2d78b16980713bc18b86210cd2300a642c5af160907f61ee81fc974b04b418544c1a60e2ea43e9918b09821a3a54cc4d70cc215ec8f3850d0d1613dc3b58815025a17d42f6859f0dfa07fc6ad4a37887a35a2519c63f05161fe618b87f892330a2c1a2830a91770a2c1a28228914b198c8b947f9861608a409f814106fe22923fac4fb24151f861c083e8889f11fc1eac6b10f15076e03f87f503b60f545bd8b8509ae113c3f08a3317311f860ed844f171a16ac5c28b7b0c320f543f0444f889e076c1f483ab161a2e141ea8b8d0c362dec3f0c4d70cc6) (q (ReplayFast.packedGroup 6 0xa6425784ad11f2230449a4347853205dc25784ad11f20c5c7cc8af5068e13b44c1434795ea0c5c14c8177095a12bc47c8347108610ac2188cea899f14a42cd44cb89fe133a13dc17709da0c5c334827b0c0218242c9868284f705dc45a8317066a132c114836f0bfa09ec63c80210425132e0bb84ed062e19a419a84f48533132c2a4828b05322dec331878b16dd132e3b4854905160a1c14c86610a52186c27283970ff22afc55a84390c5a132a3fcc74f1f3d1e4e0878fde8ed31524145829916ce136c2d286610c36440a2a4c54916de139458691bd16f5152618b87690a92350c55f45498ed20c5c6a182990a922dfc3138cde8ed3152414c8b670b4a186c5b984db10cd173e26d87f08a930a642e785490ed22dec331878b89b22b1c30d85ad1ca91da62e783171a862afc592862d10c6296a2a4c5490b9f190c1a287f88a932d9c26d829915f2403c30d8d110a121f5c90488751775133e21e91d88533133c14c85488b270cd41b785d307c115265e18e2116e10a660bb831709da19a414986010532469c18184f586de177c421429982ee0c5c27686690eb616241d082991022168c27a890516dd13d62c483a10532204414582870c3614a427a8acf09ca10e42a48631072e132a2a4c61b16620e5c73e44f582ee0c5c27686690eb616241d082990b460a2c56784db0a910a6614582870c3605dc8d88eed16260a645b78b2d072e139421b86390996149c2be8b928533162418b84ed0cd21d6c2d1828b050e14a427a84e51daa139430d8b25072e0a6227ac5290c362c8c55e8b6716ae18e41ee84db087a0e4c26190e90f421da427a45498c362d1c59185cf16e513d68a98548899f1e4c58684cf20c613d45e191c089eb418c30d831719022f0c2c98c72899f2c340bb84ed09ea420454c812d19de28cc3c584d9087226841cb8b9b05fe1dd48f384ff099d268618b8d428f1726845b984ff09b610f457e84cf0f161abc2a4901315792bf61c98b5694672d9c5bd8397086e13946b344f5961a186c18b881109ea28cc57e84d923752bf663f8acd89b6164a519c81118e224161cb8904934331fc26d89a0920b13947c944f5961a2b3c54c8811025a186c18b8905177a2b34519832109b613d2566c4ff087a186c5a384db099e1a6c3fe8763195e2b32482c43d153204b418b8d4312092b3e4088b0d16ce1394567490595fa435c8c8878b0d5e241254cc177062e13b454c4bd3a2fa15ea5dec4d90b2508be8ea822e93432ef44d084ff087a322a3c9cba50f252f0e26d84e518e52e9626d84e516cd2bd618b8349027e0c2a48bc393025d23fe1a385cb07c11e4e58688ff122e10f431d8e030c82189430d83170f26350c63d83dd0a6e15ec0968c02922f18ec48b48ff91fe2bd421e8663161a2e943c9c79318f92e9647f8af5062e350c5b84af595ea10f43318b0d0f262dba57acb0d062e428247fcb0d11fe245e70191c118e523fe5868af5122e34dc47f4af5862e187c8dc813f02ee3e6449a4acfa3862d9a49ac4ed126a0f6a370c4ef06e9164e27f8ba482ef05dc3708b810dc205dc5c684e10dc22b3c57a85a7051618241438e0102ee356c248861916ee2f0c31384fb0c9610f433087d50fa61e243db8b9f231645fc2cc859319912bd62708af49787198458885a917a52b3e70081770dc23bc47858e0102ee1b8418b8acf15ea19b426b8c910c4e124432587d50fa61edc8c58ccd084e323419086450ff12bd67858e0102ee1b8418b8af50b522c4458084fb0c4e124469a4af59c0219846cd4acf9e1638040bb86e1159e2f0c26b8c2b19423242567cf0b1c0219840bb86e1062e366c2d48acf16222c0427d8491087a2bd48c24ef185163bc2785ce8d1e15366e30c8d9a9e1738040bb86e11de32b0c24884e121a138063708177202131e618b83351b0e0f8409f8c789a8b20dc5b24cdf9232296a650c491194114de33084db1a890e9e29b83a6974b10f42ab8e130d360c845d284ce82ef05dc72b8e0082ef05dc5c28e0102ee2b043158cde9c0305dc7854d598c62043c3b187858f0a120269ac43d0c962bd63ea87d30f12462c57a84ce923316940df8d3490c714a42d2915482ef218c0bb8ef090c7356426b86632232186c18b8e01158e16b42ab869b09ae198c6888b2d08ca218c096891917351fce31387f29c03356430d8e009eef20dc5ac4d59a33e1a1488c861b02ee2afc7bb84e10b5a35628cfd19f1d1a2dfa8cfd11902ee2afc7bb84e11f3d446688c81770c3638045cc5195831645d60878f9ca23305dc5be47ef89221fba268c54907ba1e848f384d090d310f443450d7837e2a5a356c6ad0e912c5e2d685a5162d1b4e26f84f71aae4c0c3694c798b9231e2868c6190cc216a46888b28a02305dc5c74f9f8b5a186c7768d111649347668e865099bf169466f8d349e1705dc5c34e7d8c72132a72acd1116593426776849d09be3422710cac916fa1d3c5cc4d37886e3f3257cc5ad0b4a2be269ac64b1a3b46544824d098c361fc2434c639021e21a2645c639191521a627988689917043c4344c7985060dba434cd35099d205646e83fe853318e48cf4177853205dc3708b80853305dc14c8b848ef30c8427a474f8cc23e7a14cc17705323dd45c48b750c3610f486845f5a23231e227ac631087a13fc68491f0853305dc18b82990bea) (ReplayFast.packedGroup 6 0x20ac2d88059065a071c2f78577047e08e403d81a507d2332454d807b0986021410344c3953606946158c710985069654d81a498e710f421b8c7298e321fc21b8c6e8bdf0c742d886211c1a20ac31085b100b215dc299832d047208fc2f74c559fca2e122f7c5ef063a0462601cb65193a32046568d43197517be042807b09aa3b9c017838b086a12d462a8207199232e2103c4b5180630ac43f8c6f0bde29cc29685b70832178c21980b1015e07b41aa91452202433c8a3820721cd29ce1c88a7298ab06946158cc90987204430c865118aa189c3e98e79098640c45c24c5590fe2e246778cde98532a746a18a8c88073df427b85b916f106965c48cef034a100a02cc5b10c4231c433483170f9615dc02c4bb19fbe43ec864871920b90c065d88bb3093a2ed202ccc710cd216c43108317134205dc02483a318e2021433485b10c420c5c4d0855500b21d9c2f0843302da05a412580af05ce34ec3348c8d06020e0c3878c5505960a5c6fa8a671ba6269a180cd3b06012ff63138d5f14e1016602483a3005e2ff43348317134201642f182791a4604640f68169061e0a2c16f84bf1056356202cc049074600bc33483171342053c2eb81191de2092c0b6816900b202bc25a83010e1e0e0c62a82bb105634d2180c3011851386e5468425154931c62bb8c70983319147bb861697cf00dc0314a7398320c945f34a6b89c2458246aca7311aa29aa6c4d0e3212208748794c8d991a362483f4c758922386a5f2c4a517c917d663a85f4a1030b54809c0e90c2d40467cc85e2998f2d041018b98995f32ec1018c1298e301246388cc7195d30f61928c3c847b08f41524f77851a3dda57ec05501522bf2657cc711f3e16c465785e29f3f0124399423d9f3e08f4807cadb0b722b727cfd1e515d132be63880491f324aba614c82b096a0b9c6da8caf185244e27ccc09d013e17322c9c5931f8d3e4e58584f7160d32360fd8c8c98e315546384f77851e00c2539c327065229ca785c00f10c13bc613281ec9dab39e45ad4c1989f6306266fc4e108062dcc66f8ed50bda112a201ccbb18da418c2018c809dab192c3ee8b650d3a3632678c5a719e131c663884ef063a39f62d88e558c420462710c18b0a33138428c4df5a19643f47f0871920bd1466212851898e30124638831d0b6218846fa81189c1b001c4d04e0189f63e8a637c4fb18dd37d602483a3005e021418e84ed02da2fac13c81ed05ce12fc4158db5227241747b68127134d36d61738a671acf43240fb909a9ab344d489890c92252356489d4beb8496178c3d2821890ff4c1c1528f470fba0c9434e887f09c22fac2894d598ac200326a2c4330bc521fe43f8c0697d7197c3138f47064a35bc21285a717d5100e2d3861d084a100a6a1c5a721d931c618e85b118e216c43108261043200bc0038db49a6f10f427f920299d713bc8c1803101f60dd2664ca9b170e2dc45be8b63199245ca66fc6990fba2e248c38b64989733ac66f8c4a997332e46564d35a1f63db4864905d2272426c89a8127018614446fa4d119a222fda623cb8716fa13dc6234d1187222fb2677cb7307222d920d2c65116fe06945b94c2786f63b925f3c4ff17cd305660a8c21184e126c61a4c15982a128424e8c1899d731b4640849b1959337e250849d18bd332627f8b7c998713fc4b54cafa22a43ec1ae905c930f0c8c4c34c6f89fe31ba4d3c4fb09fe269a652c4872339328627989aa991b362485c4c2989f630a2645c295070531fe026810498132fdc6008c0922e62fb263ec4ed0eb5038607080e30c2d300e6018b7e98f348440b74c718bae092a623cc4718e226245b18b7122e62df2638cb6516fe45cc5b94c47970e0a945c44c318c8e185a54ccc731532314a614cc19185230c427f83b122552a662128a9898572d2c5a28b49168e13dc8b94c0395362e245b28b731cf245ca5decaa503ba329257ec053014e0d541674af9816602144014aed85ce3e42567c62b0c992b36192852c95330e4424d915694670c9c36949a189da1a0a4c4ccc31c19260e042824e920b0c74042827d049d0a66009802307520f4a13dc299091a09ea460c49516c9164e245849515d913462458495188d0f5621c84d917a50a664d18497189109ee244899880af015c14c862302ee13b41ea8669062e1a0c13d83330bba0dba13dc27b02ee164c256862b120a192c3ea87d30f461dfc2688529165a23045bd44d18c563ddc26888371641134641b84d0920b2e6c2948d191a892306265897289a3132c4b343d582ee0a6402b827b0b2612b425783d517322b245b18b9d1ede0e4c0968b7d09b613fc53281bf09a10f5602b8177053209ec2578b9912ea2cbc5ce8b7d0c7210f41ee84db09fe132c1ea84cc8fe313b497e4347974e043c4c4405785322c3402b862302ee0c5c2768669068e05dc25687f08ff314a441b47f18c563bb430d87f10b9f3bb42e78b7a8fe318ac32587d50f46186c29487f109b63dda3b4c4db16fd015e02b82990c4605dc33484ed062e0d1e3b3851c80af1fe41458317053205dc1a384af162e186c3b48b7d173a13fc02b8b7c8ff30a640bb84af068e2d4c597897516fa2e7427f843d1ab11e2e17382ce8ed3418c64c8acd19750d1e1a3859382ee1526276851e89eb4224855859721610d1e1a3860907b20d1c1a481770c12)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21fc19286d5160a13dc26d8c5e97d32d4c5c38b41064a30243a3918b084d2bee30c8afa97cb1a348484afb8b5e35723e6c07500ee46da37fc5b10f990ffe21284df19a20ffc2f986fe8403437c100908495b301e45f24a999532438476c8223211d2a6654c821d044e3b3254cceb9043e422243fcc8915b11f3e04b80a3050917d612a82148807026c8cc420789de100c1c784ed09aa15dc2fa82071056302c3e7832515f621fc3468a9895f7339c5fb8d11114a3002261c0ad2439100e2768176871f16c41c784ed08050e3e261838e87570eac263438f863616c4310838f02312b460d4821695332b4457d49bd970e31bc6144703a19243ec0fc8a66871f2a6418d80330b622fa4381827f038e0e3c127470390561c0a4d5cee5226a0ff489049a5813a02c46a2499382fa4842381ca990fce340c54c87e717d21354019816f242205ec25f811b12ea1c0c58c8993137a26948d089aa8fcf00ac3f34be9863605dc13f8ded06de0ccc1714a99863616c43108a9902312f961c0803095f72c245d44ad1854a13dc6428ba8954f2a9c5f484a117e12a9e24e8be48fff0fa4299838106591f3e60587cf1612219c5c347cf98161f3c3ff4a99905600cc54c85b10636164c60584d510222c644278c02953316c4019831b0b26135454c8b871612302c4334a99981632e43ffcce716e22df45688b628f9f3d1c27b8c228f9b00640178f068e07302c65c411b82363cec0918f108b2709fc129411b8242049c7d340338066046c2c98ded188d164e019811b0c4216c443b81691ede0b8a11bc2e31bd9046e01986210b620c6c11b811a898718842d8831b046f13bc08c411b80660c6c2d8814f046e15dc54c84ed02da05a408d8049074600bc39d85b11f3e130c3e8411b89aa16c42bb8c0b06b60cb429985350e76046c1b98111096a164c7b6902d21924174381909a8e7709fc2f7c24b071f0dbc0efc25f0431046e1f484d5042e046c4158367042e0fa43098c0b06b61cec2f180cb086602c405781ed071e0a5c15c84b503be1f342f78e79132517be4d385ef1f06165c61c84fb18bd1cee1b3832106b63bc45718267015e0e3c25a82970e762a9c4c9473b8b6e1b543e7411b98160d6c1b785d70222046c2c9cc4b0b262fac7e3411b897e046c39d881118161ffc58c884f14e51ffe6058cb9170e331c5838afb1f261ffa614ca9518522aba65cd10910cd32268078ad709ee262262fcb0910cd1cee81190b720963d64381c1f70e7513d66638ac88237422484184f51e96405c08d90a288070c6c72a423780660c6c2d886211c1a1554019831b0b62188411b816d023108de2bb8033063618842018a990ce61c0c13f8ded06de153c11b82e28e0716c43814a99863639f2201c57700660c6c2d886210c1a1a0c0b487031bda4d4c2d885770e0609fc1b7832106b60b8c25f829724e60ae42018c4b1532264a553cc4b097e2a6673c87cc93272a9c62f805f1365100e25f827f0aee0d6c46b84031f8e1f3c70087cc8f9f17543e684ff15323222201c4bf04fe0d6c2968f471056077c4d38f830b2e100c5c24703808e1c0a02cc2d50f9e0b42019c993006613bc02c85b10c4232ec1768cb90c220cb265dc16b1c1932e60238621132600cc277805905da183412287330a4132be2778ebe9327188402c80330b62264c25e84ef061232063068682932700cc277805902d612f418848f989fe13ec64443019f56129418047ffa2e62bca019c0330cd216c43108317134220ac02c8033188e021433485b10c420c5c4d087ff08661d9c20d84b502d205b4173912120ba44a48988f6d205a44e41de84c9024e264a3ffc03300b2311c33485b10c420c5c4d085770ffe0cb430985330a6a12d40438073190223e40188141061e08cc69d82e71a3632345464c818cd20c5c4d082e7224244d468d8c8102da2612640d05d1eda049c4cd89951322264c1f68d2c8fff00cc02c8c470cd216c43108317134215dc25a87fe98ab14b47a3840318a91ffe3ff82e720ba346c7b6812712cd1ffe11f823902c21ffc187865105160b7c28d8d1b21f643240fc8a8c8fff1f4c8c5823f04720c5c0b0830f05420a2c19082df0a361ffc637d0fb03f24322623c6690b62188418b89a102ed00ce6238032960b2c142dc8b02988f13b425d851e98570c9460441dfa1c2408c7ac90b703be412a571c2670b9929ce6578b1a834b3f3c3ff40338066011c0d285770b621c0e39992af098703248084033990200cc103ca9b185507666768ae2806701642bb81a51902081c54d853d0b6201642bb81a503b20cb429a80331901081e13480c90bae0a1412c882b096a130c7d184fb040d130e983887f0fbe31bc3518e9b229629cc8af403387d2085c65c85e301961ccc2198033016202bc1aa81ed1056311c38184b509851c0e34682e72226438c6468d892122165c3814cb98b6e20ac623cc4710fe1b5425a8c6f14e6419c1ae9104990306942facc4b0bea204458c8e4f173931c6192836098132b247e78a6483b3069402c85b103b11f36878910d0f9a43725f5c4d10b522ea22f7cf8b02423ff2261d07922920d7488642079536302419291488237035408d41a58b62188418e8e0d105606942a785ef034a0fa429a831d0b62081c12585e10bae044425a82e71ab1081e042831d046608641308bea834b) (ReplayFast.packedGroup 6 0x7c009847b1b3e048423b8f3706c6041423081f9017e419494d803b02a9145e02a80531f2e11ec82044778e961f5c8c486591179067e4538493111620f444a818b00a63e9c23d906e821b205c4538053092604342fb8ffa821b156c32b84b9114e124c2ad873900aa014c45e880511161944315883d1b561f4c3ee8895111e1a740c588330cca372c7d48517208a41c423080bf08ee0434204906926a2067c01d87728caf0a9c453805500a6195c24288350ca21f4c8c588c309f6109c15283210b6e207444582d90c2615d4458868f116d20764538657106a230c24286510fa6462c40e8835052e4d1240ec05509f6207421348a1803e004c2588104906b229c45e88c309f6156a419c05310663cf40918f12906704840938fa88e6318c439884268caf195c461481d9896432a32bc8a7103a156c45e849100a63fec40b85f7824641e2153c8a7054e17dc2ad863b092620d22fbc2a70bee195c153481b9b7231c232bc8a7092620ca153c2a71036195c2ad88a1114e20cc0c582e720bd195e32b881b114e13cc48d4657854e206c450863f114e13ec31d88d300a620d40c5810f1f3a195c7d348a1914e23b42ad863b09f623ba40dc81b114e20c627988a0903b13ec453444189c21512069c0d30882120240dc2a710361924029881d05c220be6e68fe0903b315405382a70c92015400f87f306422bb240dcc55054e20743f9832710361914418882e98ab315432188c298ab229c15388170c92311e1708c4686170c5c1854c4780a622548ca888a90630a942dc88308bef124445342a7914e323c62a8c470922189432587db0fa61a243968c791912190c44586411162189415682a70bee0c841f385b70acd31e631286411162190c445847b18f2124432587d30e5a1f6c3448cb906420cd444782a985120aa265cc3e70b6e15aa647cc550c86222c02a80531912323c7dd810f102d323e4538c4718aa3224321888b0922189432587d30e5a323c2fc84770559323e3128c47114e124462a86431116192c3e9877f23b6205a644c643111619044588c7983ba215a62ac8a700a6230c27d8c551d51317e091907098ab229c46184fb188e124462a88a7118613ec02a80531f86205c091904498ab31544588645111619243f982e3189531562b082a49897014c14f8fe0988f229c45e855b0c7613ec461483589f620d261ec4ef23ad2a7e26f849d153d30e602a80530c26181416a4c2d83063e5a615c28906460aa2614c5a50f461edc65f8c27982a06ec0ff824a984716d4098c1310659133e2d284ce982b16948f14c118cce3852426c5a510991e7e05c879e8e8f197c3a34c09878600ec0314c07960a05da602c61b185909f62898cbd23e109de13e82770165300e26d850897f301348e4810097ef18ec1ed826710512fc6256851e97d70ec48944bc9809a0e8a584c3ed20ed24ce2e4893295a7172c1f34aa7867e0cf405949bd8312138c28a49ab84a6094413b821892f3021467e48a580ea01cc0ba477d89be2b4a38fd13908f644a215dc2bb0c2d000e05d80028dfb0c9437e470389b222922e7c3251669134618d877c871f0c944bc4301883610ca0d2c4e11b35046622292108067069418e803309de39f2019c577034a0c742d886210066046203fc17902ea037c6814033871e0b9c0d2831d043600cc2d8814f09da01fc26881c70b9e08c469c830104d212fc2eb871f182a312c7e38aa70c4e30f2180c3e9256200b4681830089a30c742d88b08860302bc63c407f89da12fc1c784d505ce069418e80330b6201fc5e48301049e34ec38184d11f8e26f2381c4bf18961c0a268c4bf05ce302c3b484d10b4e2ea23b4d1311dca0fdc8904301834a0c0403f838f09da12fc173821b0066053c1188d390bae20ac38fd0e522624324772913b033a165c38f43019792069427684bf071e0b9c18e821b006616c41288253065a34ec2f086130ed20c047e389aa86032fac190830b02ca05041804beb89da31525e4c1a5071e00cc2d88555239231fc27684bf05ce0c7410d82511a761da45e48fc72192426c0fb8a64979334ec8e4830102dd1da625f8c4b1b690c0627684bf029e04fc1828f91199e374c3b48bc9060230525f4c28f24212f268488edb06f607dc85f4b0989821bfe29a86fe95cf00c40a08e4286030c9c1804769a136309c0fb90c88b9f093c10c809d016209846a244c184a2094c13c8218840f0f7452d41d9840608aa0d2c1d9034a1214103851e83b306940ec8b9d09222e220ecc177071e2fa463a81a58aee18842d881d9160a069458c8747173a18643b4884e834b0e3c0ec86210b622c140d28ce716a62d041928b7d172a2e641ee8c8e834b0e3c0ec86210b622c142608a710fbe1a8c3e9918b0b9e069430c85af10ce136c59b45cf8c3216bc43384db16911306313861915ce173c30c8add15ae130456d4ae78c322b9c5708ae90983169c26045cf864a1b548848fe70b9d2c16334831713412bee52c839114ad21fe2728abc83b307645ce817716321d1c30c8bc9109d1d1e3328661182108f61cd844305d907662bb8177071e07645a98b41064a30ac3a3918b172a2e647f78d1e83b305dc1c781d915f618646c58f0e83b321fc0ec823c95f729c43ef86a30fa6462c57d81a5864a069257dc61915f62c246038bf90982301243fc619047a)) (q (ReplayFast.packedGroup 6 0x273c0788abc938b187c13f82e7138a328633c8a7f8bc214824e2c93b1c1e187c31184b892f710643524955824635ea416c61f1059254e24286790a3a24ee30f86231276121c2488b709277187c650848b170d0e3e1c7897a836f06dc4f548e191c224ec0c58185138924ee53f8183139123864aa8953031224ea23fc43d08fd231e2708b5a8a6f169c29b444d886e122c22646f987ba231a03cc20300f201cc03b807501023b2474583dd026623820a6c14d0df1212627484db1091211e27484e5108d34862768cde91b3198c33288d89223136c27089108f1f01cc03b878e9207139426d89029a370f742d38d2109991c36271870c9a33414c0918fd49a2304847b24d05864e3522680cd771e29248e7508fff02ae3caa3e6c28b0f99239e03b807505160c3a466c1571d4513f670b84fc9013138c40448898146028403e834e90a7239c4918889119a214a494c07700ea0d144944cfd82a6063a677c029002a0e92435c86b08f2080c42e4295805e00b414a4ced8b661d6a671c6610b4e13a42a24cdf8cce1a0a66dc5b5073e338a668c25119930324930423f8c4208fa663c397109932f61cb8b709977030405f8df8997329745c081bf158108fe11f81cc9943188c5b44c8f8a4e35aa604c0c11811322e2d28f88934f269c65089b2991318dc8e94c79810a094a62ac623063a1f2a625c1bf1c81311e1a681169877188c615c2d105aa05fc8408116984f0f04853475f80321d7a5f8c045006203ec04847258376465a154c1dd0551070605f819b007208740fd826f0e4a07025efc02f004e008400c83171c152f7631584f323a11e16318878523e12bce33e8681049d2076277881c8f671ecc2508d189127013418443d7887a224a165caf305960f5a5d5c4ef05d92bce0ac83d6949705640a88e88923730ec5ef832917551c5620b871491df098410c48ed8c6e07746154791954e0f623aec75d02ae0544755475d9d26056480444fd89fa39b2394c47d1cc11be67398f2702a63cea37bcf1f02a63cd227ecf3702a63c8223ecf1702a63cb21ebcea702a23a3a165c15720090ace0df8b8e853f2ca40df8ab4832306442ca8728832b04ac0918fde832704ac14f415b83e207b415f81b2820f038407f403d89d623b401e40f9863605d204ac4eb123500f6224850706b602e404a803d02b6049c0ca86fb0d4e03e204ac4eb0a4202e40ad807b09a20254275851f095a0d6c035850703221bdc1f28a03020e3e141eb86a4820f13f4352409580f613440ad8507020e256c24284af032602e41ad81910dee02e4035809483271bcc211838d1e1a3e04091894b08fa1d72083c0b900f613440ad835b09d6141c0c981910df21bdc3648791020e00d404185af0a3e3e0424284af07ca3dec20882b2820f0d6c05c815b0a0e064437b806b07ca0b2c0838f8485970d6c05c81910dee01ac20a86a4856713241fc8a25230214120c9c0b900d60d6c2838f211e521054922819082b7056c1db88ef0566054c003815906b613ac283862314963c8479484150596064c77f42cb82fe1d0c08b82b9058e0b0c1658017005a42042a683a494970edc0be814f0292051c43b8017005a37da0c9c0b900d6048c922819292b713ac28f48ef89d623b21f7c1b507dd0ace6de82b30bc20dc2159c0071b7a13ac31188ef09d6147c31185071b7a056c230895b000e05641ad86f3076e118422984af0a0e188c57982b314963dcc7b8847b1e110ace171858b05660afc2b786169497292c5f88bdd082a3c4c7188f5697bb02e403586a50dee1c8c0c9805f0dd92bce3798075001e13ac2838623047a0e7c2aa854d05c60a5c7bb8617057e2bcc52583af17ba2fc6782847b1ec52f7605c806b250a1a9411386f719b63c0a579cf5d1e121c647a84a4b9e1a3d7c7188f5292b7054c0038159017201ec0358f2907ca352479084151e46256c02f86a50e4623bc3768f1892b70d6c0c98d2b0ded23be1b485de82b713ac0ad88ed88c2147a469c03500c5056e2758623000e292c1ef84ad11a6292c1ef84ad090a23bc0ad85b312b5056e2d1815902b6054c4768e4e92b702044ad4a4b89d6114c28f48ef89d623bc48dc4af0a3d23be2d9808115e522c600b88b091db341409186f31a01234e8d980811575230e0408a4a916f01bc0368e8a916300b41d2425d805e00b464541af835e09740f548a789f207c407480ad0239223e31e885583e202b49624111822234e419641718b6605c2427c26503e120d62798bdc9033138c40c483389d62fc2418cd5323e120768c183088a07140c9bb48058d020dd23fdc33906e11dce34487fa8ebb38bc325474b8c3213a45d447398a5219743458c270a85195e18c93048bef1864274884e8ab716cc43b4517841a05da27cc1b303dd11e603b807304922152102c50f040911de09381231e090aae3bb875c854f0cec171429f82463ed20cfd0c9053e4452004c8a7001220c42ad40098012205a086c5b32369002600486390cae0a9c087810d117a46243e9872d07b2356c190888f05120aaa0aac32107b1043614b8c47114d002632b8009107a222a004c657021a205c0cf88a7054e124c27c800f00aa014c44588951b56062c44786650a2e05546978f9d1f4211dc23c847506c20d8c19081f9017e20a416c8009117a0a1c72241558316145c40284f9001e) (q (ReplayFast.packedGroup 6 0x2e64669865d0fb629c4242864e99a715fc5c98585171a149c32784ad1ef22dba652c5891732193c31584ad16de121443a8b930b0a2e34293864b0faa1e8c7bc464f8b122e64216851d09d613b46528b6f13ce2dec5cd8875172618a43274ca58b1210b428e8b7b09da279c2758b6f1732189c327c64f12e5327e2c68a62992f188c64b4c4780be298a622cbfd173212644b94c43a21235ba5fec58917fa2d82607c58317192ff6531805f12e52fa61e1916884cb0c641324ba1a0c2048c7f14ae98b4a16b457445678a5616e42b342d58c860b4462382d4973f186c30e8c44951712e421684ba9323125424c848b13212676652919b1886125c4ce4a8588c2471a156c1dd021e0ab253ac04d08c24724082498185a60b5413180c092ff40fc0918fb891e3149c7bc48158c3a29d23e5c62d0f7f186498a47b58cca0a245cf450b864a460453887f30fbe142c3da44a9895229c23dac6a318e1109e19284268f630a0c07247a7839a07442d993548ef313846c647658ae6213a3a9c07b043e080239fc39716ad1c06542870107222a2a380c39715091bb6113821f20f91b9e4f28b6d01e225c236dc75307b11a560bf8263069d0fd61f683f50e0117c61e28205259225ea2ddc1f924f9150628485f10a81166606f81468b23011439f456d91f232b22b1c49d1add14ee29d81fb03ee40f229dd03503f240ca282c5b30f6108be117854287c70e241f443d596ee296c55f858d16f10ece2f89196871f38fc11442fb805a006c07f42e985d226c424389a285e30a2c5f442e98922122c4ce42858c0e185416942759f1a14ac64f426584fe0daa130c4db0b4e0f7440a83d684b706546964255a36e08a4096877884270ca4144810f09322ff2105c48b033907ae25e837483474abc0b7419d886e0e5c272844a830f0c5c33486230f950606331861d07a904f6309860505a104e6061929a822b0e3c4bf832706522602072c31b06dd034606287be801b39b40068181022e3382060c1b303d9024e00d84c6811b03345d0400d9cda3384736800d011a39dc1328e6101260984731825b1cca07e44a78297181d024e006808d1cee039472d825b1cca02fc058806d005a4b4494d840f027102360728e5b00da023473280931cda105c9a880c11a5d024e0728e5b001a023473282591cd2095473182ef04ae39840ce80b1005a4a741058597027102360468e611cce0af4607408d83f234d405f80e51cb601b40c08e6d0ac21ed4478400d801a009400f8181030e02cc05a80931cd207ac73080e51cb601b4068802d005639d42638e6f082234ac9bb93010e4649b491d813d05d20864731894f052e0d3c1ad828304ea3992006ce6d004a007c0c08187016607ac730802d011a39dc2b081f91cca0334738800d027102360128187003e060405980931cd203a40738cd919aa15b40468e630b9a039c074856d005a00ac34a86170432084c29d82fb050216cc2a78252811b00b40728187004a007c0c080b30b7602d472d806d01a239d49bb86db24da04540468139898e39ba046ccd319ae0de4264813d07c604e417885990b2213a40464187812639a40f58e6101ca039c04f8505030e068c0fc8e651cce1e9c1b3830f0509068e73681eb1cc214140c38e63033a10140728e5b00da03446698cd7034639dc20f8e751cde13241bc93770db60df493681150aba158c09e813907c60bc423a85910765068e2028561034514160608d531ce1061e0c3802b03b608620c3c0e51cb601b4202937724da03440158e751cde352409e409381ca396c07380d100560c84049850524da1b9c20f81871ce91b9e0728e5b005a039c282926d064203440158e75098e061e737813d05de061a282c09301ca396c036850526ee16ee3768e748a0b007c0128181016a0304059841d1ce1024e0728e5b0642039c068801f004a00ac0c08e771a7202d406080b31ce2106c7368e751cde1a3426480930eca1b9c0c3c5711cc5024e0608e711cea106c73784c9012649b42dd81390a0a061c72e4d399cee039472d806d03d6398469a9301247634e419081eb1cc2039c072802b030215c473187b51c5515c610c870f042507ae2b881ea9a930ba410c4c0f83024b120f5c02b03d52e8612d92e492f702f40958062830339b40c08e711f8a39640bd8e5b1cea397403680c5077e1a1a376c4151cd9060673681811cd239d40bf847b1cb106066a481811cb2397405e817b1cb601b473a8c0f1cc207e42ea86ed1cee25ec391418183022e842ea8e768303303c730818103f235220c0cc0f1cc206046a9c0bf1a9135160da8218981f35140568c0f1ccd35262f08e649a8b42ec72c4ba1974239cc0958e5c9743397405681231cb2399c5d08c0f1cc12e8669a81231cb2399c32c8e6d017a05fc734817b1cb601b49bb85bb25364a5c73a868d1a7235141db83cf17420ed26a2ce751cb602bc25e85070a0a13249588e6e9a8713ac1764d398ac239b2607c2bd181d34d620b8e6c9a5f17847384ce19f8a3962607c1eb00564d725ebc0e720251a1e2058686979f0e0c6704ba186ee39aa2b8c2bd1ccd068e0378bce8323068c1ae81908adb15c42b6498f8f8602ca165c2cb1b29246e48d8c0f06462f5a4c3c91b064e0c945d0497f871e261c4c7438f871e25fa696d05d024a3e72094c125025204ac7804d2392b2) (ReplayFast.packedGroup 6 0x21f2082c00f0132007c0098833020a4abc26847d9801e0c64003801300421f646f0489580aa3cfc0fc8f4090c3188c40fc4eb19bd1f8e0c692ae80a712346f5400f801e4cac44a8052853347a47b040538fc621840fc829900a51f8e3f18ddd103d22560108a770026074444c800e8fc729dc40f800f004222743f18894913b0a6440f886100aa04ac29d47e38fc622662c382e68533002453b85e10b0a20cc14c4053903e218402a8053024a423c0fb90bc80a70154029886d9f5a07dc7db481f903e1624436488b8b6a3152436c2e7001d2186430888b10d922560298128911716247854861a682003a40bc663180510fe2d58d08833f16ac64741958b561efa007c81700a6007c009800f089204146e9400f913a003c53b889500a6067c3c98053032a0154029888b059e4624190891e833f12b4004400f801e22f2054c19f1fbd029e2308c7e801f015402980a7087e30e435f8afd2352362440f800f1132029c0298055087e30e435f8afd2352228447a40a7912a02a405385891b1a0d5c465857d10c20c9c47e4861801e015447b8cc110c1232e2c488ca9b2718f41754d8d8012162440f91a9095e373c47a4d89896600226c3c32719811b7e27586de9b07169c72746cb9a761b2a6bbc7431051151e29385469abf13bc1884d5d89ce03c42264d598c46038422d8a9e9a032134617cc2f099d248e4918d0082af35640ab81531e71356600681511d61355e2cb90f89247248c0ac81511d0d33f673c8cfd16e9076634f81d8843b087475a435987b60d62178c06b00e23a5a151c2f1054648426a9ca3f09fe289239ec31504510ba68c182ec81b7036c174433186620bbc39e925902753526037807121dd151e32e86890a8e07dc2b44d39808e0742609c4310bc50afe15f8616871f197c3328c1285470e3c1514d1f877e11a267ec4ff1711328e27f8ca299ab0cd41898228993f299c64ec1bf15950aee7bb82ba991705fc1b684c2990f264c0b74061806e02f40938060988b31d462e849313312c5e037806b1d8d2c3e05e80b71d5908be2d6826b037e08ba1e4cb17161e16a465842ab8912472c15583c898670c744f44c258c36322a607c32506c24c849834bfd94361284507424983da34ec12b8248836f06dc5b9474b8b4e1d2a5f4c28504c610fa0ccc19b033242da5e3c97513d203c45b84b9b831231c24d7d18b1a3d1c6680e900320321c647c744cd899a30cc5168183135d2e664a089f503162812227c43d089e0f5a47cc8f9193925e62d58bc68acf18bc2b344a9831612a22f8c03b0be1168626f85a0911f18fc44741d98b5207621ebc4db07ad1a5618d897880af14f402b426d89d609b2163c2c70d29234e05b88d282e309fc0b843ad8d0a0eb25c9c6490759164e2d98592916f01ac45b4b8d82f648c25c2c0cb0fc90ffe30e83fe8e7716cc39d45e58cc61792573c31715cd26ae18c89aa96f716947e6474f89b21d3a5b7c4df190d101e2d58406899718c42654b61867a463a403ceb3100d164e18c859284f7264413d4b518626361a59fc4d91aad2cb60e681d103522bca563c61916f92a7e02591fa817302e467e4a6380920e041d2443f8c0e10fa4f3c68d1b25262e78d898b078a0f1c8a7498b97d245424b9cde9224d219e27584af0a391c0e07e80fb074d193e13181f0899b13340c2818b13f51336704898a87eb155c381869b07ea1332254cc71264212a208fc64f170a2ff45cc811f092218ac32587dd0d3a20d45bd47f38f4e094a08fc11f16a2193c3f98b848d271a4c8bc427d89f609f23f9c18b12e515ae2d98c5489030c8c69a42a98c720ec429381dd0ad1088631b82a8823f193c5c2811f171a16145b0842504422e6c08f8b8d0b062e643278b850b0a2d842528cd509f63092110c11f171a15dc5c982210b0617fc5cc8b2d14c618a432687d30e5a0f9c190833505522cfa110c11f171a161408f8b8d0aee2e4c31a8c450b6e2d841d88221173248243ed86890ad620f481c8b2c8443303c08fcc450c3633543278b8504422e6408f8b9b09f6120456385ad10cd047e1108b9910ea2e4c90487d50f46149c41e8b2d0c56186c08f8c9f158d047e08f86570f6a0cd459f42218c9e2e1411089e712e615f45c987f31eea2e6c27d858924162d843cd86b1023e480a3f9c57d172620ec66a858919ae2d82110c64f170a3bac11046a78b8a17fa240c4810a270c8432b4221829e0d6c3278b85188a08841908bfd1732120433383351076144c2d1910918aa034c5b745138c9e2e1466a8d9a89031fcc5cd4329821e0ca2110c31b0c9e2e1432b836d02ee2cfc24082db165a25cc08782208903193c622865702ee20ec66a8b990c56310a110c32910522e6a08fc43d16f503ce2d9827f0f4e164a069c4370c56127426f864b153e1f543e987dd0eee1dfc34e844d1bd6120406985130086047c07980c50d4e0882194c32905121cc265ac58d196a4baa24fc18b093e37c269ac2891b0509b6257837483c709b40f1837497a713740998bd29a5f13b42924bc789ca2f1a5f7c4e517dd2ea630c8ba89a5b149c644492d8c4224b23c9c4990f2517661f385d906dd33867e885d50a45193e327897299b319646f64c478b6646ca327c64f188e2d8266bc61b0a4e16ac8d6883699ab136c5bd4cd38a4e20da652c007192d193e6528b9b0b12)))) (q (q (ReplayFast.packedGroup 6 0x50e18a802d002e22f440a820d028602ca466c9871235174e19f80e50ba60f9a394c729149623348004c3789d228525e5c5b9023d2eee5e5849d17752ede2d8862123ad2ba627084e5176d0dae171836a93cf10644f34ae595d22b9461b4a2d89c228b24eec4e509d22772630c28918c133ae13f8a44985b30b41254ae391422b8a66fcc1100652bc62d785a715e1330626d8b5891ab235453346918c4e1a42653cd2f1f3e13422f9c5f308952b76332866115b9328e18e892c990f03243ce42579a76095a4c0c047009605e22e5c0ad01310d2e1a585cb0015038e0718c7e827b1814309860b0c2218844c080dd022e02b40bf813c98c702743f2425783da095c1254c5b86ca1a0a4f6c6f313d904f629a81ed027931662d3811e98af062428c4c4d89c213a45154c2d8eaa093a60fcf6d024e417260ec4f3194d306e12b815a982f477407047b58c860d341ec41cf8cd21ed200dc02f0036073a4fac66513e90a1614280c0981b328c6414bdd898e00bc1084bb3885210bc059434186820d0c0594ba789de184438183749733048c7ee4b09849634e41274aef802e021c6434a8999c6205c508489391260dd2543cb0d0a8929ee245849912d1034e27d80d29417197c90a49f58cc230324f6c0dd0299265e19c80b2932b21c430b493589d227d2434c4e909b6280a39cc5a50e71219e0ff81708e6304145b245e7821e1cc21a3c4f71bdd04161a3883d0dbe0d1c7ba81050dbe2c4c5ae81cd10cd04366468a56820b1b7c08283470cce26545898623021a09fc31d85e70b2605c45b082191a8a0064015875f08a249849ae80cb132d179e08286df068e26542d986670632325c2be8b5d166a186c2d585e71626188c08684d50a3614bc9ae893516422d644b38e7f10d1271e0da8216932b199c082856b0dbe07344ca8b5c932f2c2452b49959626199c2b588679aee2aec52b8b2116b2259c08f81bf021e0f747d8434790ce3a341a34933851615ac39e870f1a7623fe6d782d89033186c6b54347868e219c36f863b020a199c0e682af090a12bc6bb8c4f16ba2aec2d58b450c360b7440c81bf206e2e640c48bdc868f1b7c4338347069220a21a3c6df0c76219c47f81050afa07c431186c7162630e427586670ad64b1441483211266186c49a8995182e307453d8ba7183e0d1c0ee83dd1f792656776870d18b22a245d9899503ba043c616493593da280a499cc1b132e315c249893290cf1b7c49a886716ba15f45058b4490333bb45448a8711c2271c279881894172cd452b896714162aec0c581bf04d632d40ec8c6294172bbc62c863718b5219e08288670dbd179e7768c59189a2ecc62d83dd087a179a49ac667020a1b7c2b58b5d012a276c5a28b5b0c363bb42d5893490cf3f442ea886693db28244f68a0b1282271c1ee810f03ba3ef2630c20319e530f63118c3c85f30f7421e813305f2134a627c56b02ed30e62d585a718c11e1e3c384d2982b080c60a4c19897a4172434c13310d1300e3d0865b18292fc6403837497db138c6cd4bdd932a2ecc0c19174940b080c389432389d21384502419397da30841918bb4824b064c81d81251f292f5e0df8b5c9613259c5eb81250246419c584907497af2f3c0958f9b03f63e525e7cff91fd20fb47fb43f1979e2f5c1f883ed1db92f5e88e83fd1dc12f3e771912f07ee447a444c33b111222825cfc99307b12bf607282a706e52be61c68d5e95cf2d8c24c896692170c8c0c5890b1a692b6626b8bdc954f347408f4a9f999e05ca53bc6110ae9291619a80e4940f0f843048cd4931f18ac3df4935a2de1c32499cc57140e313c0c491fd106900260048d5885d30024174491f80122a7a15dc00905751c0e0048702874f00241d347b180121ec247ec009179d0236004808c91ef00244c748f580123062468c00914891e460048790919700245f8481d8012207245ec0091c1509de004827691430024553489d801224ca44dc00915cd22660048ad8912b0024675487d801224d2438c0091eed215e0048af8902b0024721470b80121c2a141c009050502ce00480b28063002401848078012460a3ecc7af19111eee30283da8f6b063402b46e98dd23fda378c0f112cd1ba632c8fda8d4306ec71e45ed881a1ba404741a58b5e069221fc0090c860f641a68934815713941cb843f0bd617b446880aa894725e4350419d8946067212fc21911de097c1f041d983b239022f3c52b0bcd18de2c681bf04d607660ec87aa820b04145ab45e7851218dc36787b922b9041636f8b9f16ba2d641cb85ab09ca179c082857d18c51b7e43a858a8bcf0e5c1d4c3dd22b634020cec9791ae504167768c8e82030c641b940f5873e237c17640f39ef2179c0ce4083807e088c0cd8083264e1bc204ccbd7022d015621b88148013002442b4023a25243242b0913a80430c6c1b94009801229da00fc5a71135004e21b87b4801f42bc0fb90dc801300240078007085a007c18c827f0b66325c00987d9100e0154421887c8027003c2c283190132004c276926101e5007e2c28105085a13ac27680f50026008c1d48021039e007c080887d10e23d147a483fd0019015602a889503ee07ec7a64105820a1b7c009801f01fe00840e5800f000e16142ee8871106621f468587bb1e851b7e009801f020a03fc01081cb085a161443888950dbe) (q (ReplayFast.packedGroup 6 0x1adc69a4c2f9bae42f40fd9082984742b41df90a88533308c0fc829898473d540908fc0983342541df909897c307e486f8d5721fd2c961e08e5e95d343641df90da95b743dc1de90f495ab30bc7204a89892e255a4b9c9731bd23872525c48f092e26c250ec47b225928061ee8a9c8eeb183c3ba43b9877230924ffc0b1256527e622a861685570e4415549d187220ec4155482389321254411497990d218ac4bc4985888a2e7a4bcc4db09d2289c67a8a20926b27fc49a84e919ea27e24b0c4db12d50b8627482e092bb13a426d89d0874f33741d388f49287129428c91cd230d1f2e4a18c228a8319343ea87d70f461502251c6650f95122e24584a292870724174494180ee01cc128493d8a5616e464449198b4e2a22457c5b31b21217e89a85e121f51e3e3c7870b18f202ca098c6810cfe04c2416c4e114391e4e2d385f68ad328541d88a0085c3136c4ef42ad95361efa109c6610c323932084c11f055a25840848a7b0425042617081090c5a186432687d712d6442440b44cb902e250a170c21309561924573883305c1042608482ad0c5a186432687930fa90b9624a894085c3395c10941098426192417082ad14f618b43248e57021222bc4b741098c9a1f543c4848511920e346af8109261a110c4b583e907ae0f742388fda855b1264109c11f04262584156821305ca29442c2848180be2c82172c6510faa1e8c528829f1c822ca2156c213055a19443ea861919c62752156c5a70c92084c1568a4b115e2ba46cd42ad84260ab459486510faa25e459142ad84260ab42d986510fba1a7418e8ca5189e2c9c598818b17c22c92156cb1f04270ab4109862d0c961f5430c891905ca1e4c316864b0faa120430c8ce300be276a240c6611482270c2d487cb09ba296a172c4810c5a192c3ea864905ca186426585690f27338c49e45698c9212ec3c944cb8b621884316864b0fa61cb43ea861909d6261441644818c920b9424088b91831120632482e50c9212f43c98964855b084c26586210b622c1452585850aee18b432587d30e5a1f6c34487d50e6a0ab469f848110be351402f8b34890315a44ae848115b515a629581dd11da15a41d88ad49a7f132c10986210b622c145258577055a18b432587d50e6a290442f8a529a2714e442785e2855b18b432587d30e5a29544b28b33169e0a241564a4b8c42001c0c644cb8c5a192c3ea8735042616c431084cb180e292c6a286490b0a12f469f4ce581fa03ec4684c1f8a7207c442789a495eb161425e4a4b8cc2169c6c58e4e9233161410948af863a0f7e27783de8997192410984cb09aa19842d38d128ac707745a744cb863a0f7e2c28cde86c707e487942138c5a186432587d506c6307c1b182130cc20f7c5b584cb161a344c26c8b76899718b432587d30efe1cb42d9831d115e25bc6b98b77099645b45c88b811a4218042fe8af510f90f7e1b182130c5a192c3e9872d0fae18646b98a4b161a35621b1c21307be0d8c2d2866113ba393a1b1c62d0c961f543d18e410b4a1984311856309d6246436381e11c9e13741b18ad992a206fc4ac43638c5a192c3ef86a303060d8c0fd8a5a923318b432587d50fa61cb430c882d99c62b622b1c64905ca22e4672882d0ac6078465c84e31c9d20b64b68bed1279158e45c810f1f3a4d74667874301ce1c3c82f8b3709e62ce21efc2130c5a192c3e9872d0faa1cd41ef85631232192c3ed864905ca0c742d9882d1516001c0c689c51f7e1ce22b1c62d0b4a198432484b91a7e25b42b189689a7f1924172879287bf18b432587d504261f4c396873507be27dc48cc0571a8a120455b891914a527de18e855f8b6632921efc2130c5a192c3ea87a31c821f7c35187d30e5a1cd41ef805719723514240818b156e4bac52943df8b4a198472784ef0c920b9418e8a9f07be13844b643df821e34fc2b54213969a18b432587d51b121ddc10989d912ca35745a342138c5a192c3ea87a31b2a188c4fb84eb0d8e18b432587d30e5a1f6c34483df168a29544b28b330552084c69a8b4f0abe2d524fbcd8913ee16946cdc6611c9d3626316864b0faa1e8c6c48d94905b20b4708818c9b2b2d347208d8d94aa06fc55c4d898c5a36245a685b3063a192c3ea8777194a082c5a34d89969a18b433085a51b161efa60fcce313c5068e9628ccf261a026c0d147938f264c3460f48b99fd622e21efc64905c20f7c4b24d7392de120459d4d59902e2dda627c6670ad52b664ec893d0902275a0a1c025028523963348c4e91130cd444440ab893a02aa1d9c5e9076512462488ad881c7116c07142f180da0bc2418c66111c9150630d85408e77197c41845bb817e16ea13ac5b904e9158e26f856287ff0e441ff466b86321cea1d9c66b07651d4e13487528323030c0c84d1b89b6346a1f7d23d07dd232e03988ca88d307e42344b7b89ca2dea5b7c5a516dd101e2728406917b38cc45e4a9fa61a2a7a6a2c95910be258a45cc8b913c134e62d98c969793185c1c1845b179134764888e4e93ff13a44ff4a2389d2136c5114a2d89d228b2684c4ad0a910f7e25683df0f2534062728b6c99e7136c52d43dfa6ba4c3422283de986f1d0c1b64bd3887a13fc5e94c0d89ca30da50bc4e909ca285a5e8c41d06b1292e31185b30cd22c14627498789f6303248dc04b02dd2056316862917a1) (ReplayFast.packedGroup 6 0x1f5432585e9209d0da63bb85f2855b277462c82739dda263a10bcdaf0f15077e1d8835280a318446728baa807f161401f8c75007e0144242895a80a3192413d803f80fa01440ef803e80a301440e2c649006501462bb803f04fe00fc03e81df007e01440e282690c9212f410b41c58b6218841b48811000e1a0c26a8c430c4e375a028c1c509d618842d88050842f44a410b83bf10bd071601f827f007e071403e81df04e62e4c3a38a13188509ce324803f0bc20ab20efc5d70bfd071601f807d111a379486a8922807f15dc01f41a591b23472047c64506fe017453b89c6807f192401f81a500fa023c41e85330b6a0c64129866b0032248c9308b85202104f6688813d0261023e03e883d0b62077c03e8def04e6192404781c484e7085402e89a4842f2bc419141c5897a2e4c54c81c483bf01f401f84eb03be17fc2ea852083bf16c401f84eb0c42014643b8050838b1d1c4ae91090f7d01468848b930e8e0b843df403f807e01f4324883d006500fe03e8051007d02ee19981de80a314cc6fc403f80fa37bc2d8864900a201f425f835b0dfe085c05d803f06961cdc20681ed185e262c52b40bb86b6023c01fc1030a7a2a64691800d1e963d647b0803f033602ec13987270d560712299c3330cad014632489910b6226ac03e832d0a6a37bc02883190bdd01464d5807d065a14d46f782170206014400b8091163901464d5807d1bde20f4081832d0a6614d404780510062211c6a5918110a526ae32489ab13230c6c4c849ab8b62435403e8bf90632092c69089aa97f31cdc5fc90d500fa2c7410b8def86263486199836e963b0d6c32484bb1532348c7b08f4b03823d62172c4e909320b92522c58504f50ab625d8522834b0c6c1ef407d9bde291403e82ad0c920f7c18b831d163a2ad459386650349291603e81090c921bfc690827f02e229142f642ad80fa1924156831d07be37dc08482ad1bf31bfc3354df780fa0ab40848ceb1be10ab603e8109055a0c6c6fb4b6196c208526fbc64907bd0ab66f7807d02ee18b4884883b055937c632485ec9bdf01f4324899106360422522cb61148a0862690c5770c9201f4084831b13222a6c884811f0cc22eea4c8c5b10c4234842f6407d9bde01f42c289909bdf01f44ee811f0b4e30a22eccba916c91246218842b0bb101f62c28def0212192403e817104fe06bc1718c8c80fb01f452e8a57084a124452d4def80fa37bc88485771bd618a464d892c985318643288c290fa937be30c807d221219443ea8c9b18533bb42a2492d9dda1efa03ec58509d6042403e8319000e24b203ec07d09d629fa03ec57700fa13ac32482e3000e3854491813103de1c846f8407d985201f2471d09b03f643ea03ec1090b621884275887700fa1cdc6f7910905c22ea44bb8a6716ca2b2c25588e29bdf13ac290842b0baa10c445083e698531cdc084864905c6001c2d88621185237bc6f8cc8d1be137be27c8def0c8d37c652b8a4114c2270c04083b11dbd37be0f8884f067a0f9a6f5cb5f094a2e0a416c7d7102e1f543308ce3105a1512513c2ff144d37a6340825286473bb41918e4e9bc3161463a49438312250a2f9c5f30a8937762748f869863114c6184ddb99a21e7404e821891ff23fc38749ab9356318e63182188bdb1614019408f811e3e642f64dd79632393a6e7c05f1299373625082fe9b97189c32f87bf149316ac52447f589261fd2524c5af149136e62ee8a98991f17544c5447980e630bc54c84788e2b238438a4c0187ba3002067c5d7019d31ee30b81b9100d318605784c6889f0ec42274c4987ba26a2614c611065a114c9b14a4d82de0c141f046ad9396020452640cf8baa033c44e422b84561ab47e74c0398063902476c53901c91e3e2d9878e8e5f151439788ec9777393c5dd87be97ab13a426d8a24976706fc6b949c19382138c52347d98a5230a43ec49378e86195a0cfc397033d247619e833f1766314231cc6390c6a2f52471cc2f035e2a62443c5a918c1202e6e982cb101521460bc8c8f02e51d7663d83b118911d4630d875080f324dc42888e3110e01e448e46f78eba1bdc0064db59c521482606c05d03aa0f820a4c14902fa0f6223bc4771e5e04847cd4a17923218a460649198c3235bc3258a1709ca1f543eb89189b2b048400641a187060682588c5ab1621362e2f58d72977718a43168bba991f01246ca498d9b1626340c58a2e962316bc58849fd8c36323a38ad05120f6410c8379067017e0ef438a4599a36e367c2cc498d931a362c4fe4dab98d20f746294a1f89ca287a6cfc22902fa46da4d8cfed077a3fd24a5c9b11295366e9ae8dd29b2b36540bc4d899b1241526cad2af013648426c8c6070c0a0e2a668ccd10495362e0c28183186926c64d88189131936261de90569ae7186c71b4d5d8cc619946004c91a662324247cc0070c2d15b62b684f311f134462d8832c97c334447ea422597c208926acc5550b15355e2308bf8940328045574d459bbe07dc6ed4d3f9a7e0ef41e191429a7f45041df913e9a6b07744a34cdd89fa0ef43ae800d19ba054c78f4cdd9e6a0ef479b45318a6204f2622c4ef0741132e27484ca924716c429a832c8bb322842ec4729924607dc39449bf935213fc4df4a4b94963112544c4951511292e63a8a4a994b13ac8d94c79a1860efc86346b78c96))) (q (ReplayFast.packedGroup 6 0x67e30d84e5033d1a1e1c9869319a519be1d2830c8cd710dc2448bae868310943be41438682050a2fbd18112ed17ce80580dd00b117be14583a68bd7083c5ef45e9815a02bc2e64141828246da2e3c541123d035606a8e388a8300bc6a0420b8c92150413f820b0811150629e84cd839a014225fc5ad1765128e324858a89230b8c132446d805a051a226ccbf135e1e82220c7a30331074e02581d301fd10262d58408887f326c3df4409858e06ec170819a858f0b1c0088c9300220b1c2048c59175218ac3df866517223a3459d43fb87f61302172c4ff05c910362d2811e858f103420482c7068a11042d5862b0016288c21f864d0b6e14a41f99048888316ac13942c785c20b1a21fca230c562322206c83b05c216ac4c7440980a204221d9c6190a8217ac2f48d6a86ff198c66b43798cca35ca1b6c49515cd0dae60985e30856222213ac1f904e90da63338c3c867319a449943138cc61f1217cc4dd0f0d0bce062868684fb17243d842758812347a097c63104f9037e317827481ab0ef4716407d82f2037c4c9405180a220f4008805101aa192409785b304fe35b434a807d067e0cf444e88f7123a19042c5412f825e004406a817710762c343f5898e825f014406a88b50636124442140d580a220f409780d485130cd432b40d580a220f402880110512035417c8c9b05e6292452984a314a10be6586811f0cc20be452e8bed13850be608f8b51025a18ac4318ac10fde2afa06ac2f301aa0144529831308420be2189ca510c5a0c844a884990d6d0be614482f300a229842938a510c5a03545298a41002229241f382f9023e16dc32582031a1d0bce315828905e6047a17cc0110c9229ec419858a85e7186432688630faa338c4e740d58c920354028428980a220f414442e5887a346a144c6490022014406a8ac31926278c08f8b291676080c14482f916ed03561898335107a0b8c1b640d3890a2be2055cdfd03f636c2028c0d301aa00445c882e500a22e24055825716e50146172801101aa192418c85b304fe01446f6865705c60cdc19c878f0b16171c21585e285cb034c4f584e900222e44163c5ab052b20444c7420b85c60082069c0d501a6047c98387d50f6e1e8c3ed83190b6609fc0b8873903fe16e438987f907ba2d642bf8b7881a70354069820b04af001c2b5420b8022278c3a5811e81a700441ad8b6b0416053c12b80d31701095e105801114be01445ae805f12dd082e0088b6b09ca4c1c3ea8777110a1132097c649046d0356008825701aa2c445338c9d025e2e24270819b8766362c3df412f81aa095c0978977033619743ed820b10662d92105c4ab0ca1066e5338c9d0333390408f412f94ce2dcc5658397025e1ea434c820a81ab066c12b80d5052a16b498387d50cbe18640e28198852b095c0cd93070faa1e8c14a8833034b069452b429581aa071698387d50f46312c08f40d5a60e1f5c32f86190b5603546bf8ac081ab4c1c3ea87a301aa342455d81a58ff2047a0cdc2570022066c0e293070faa1e8c2d681bf034a163432f8c050afe340212bc01104ae2e4212fc40d1b79095e0088ac30b5e2ea426d8b76838b4c1c3ea87a3038a2964663811e838b2a442728dca8387177461e41a58f4606942a540d58b5603520d2c9170e7d066e2d5887f175106662208a5c827b12943bc40f7810227aa06ac95d175101f618d836a80a310b4421403f898e0a542e0403989ca12841c88368802315dc2c2807d038a0b9409e803f0c920044333856b1056199c2b586ff063a086c2d88643052e14f412b84bf05ce359c1bf909b219200e412f819921ca070c07b894e802316c4172813d02ee0bcc41d8011065a01444888d4b08da0692008c5b100fa04f40e282f30ffe0b940bb834b042a31d4324803f05ce0e7c1cd81c508920b9409e817700fa190c333814f0c42069443884bd1a92426c89890e5225222542a6803903360de40dc861717923a0c16389851eda374c81680d5002106966a581a485e70b9409e81770c9220ac54d91091076393a0e2c1c502790b962c282e500fa1ed4321813d05e6208c43e42f3827a0b9403e8649007e19443ea8735069618842d88b0509da199c65187b505ce10fc01380250f9e07b416a8aed191a0a1c190885d10d60bca191c1211f410b966f8813d85ca04f46f042e598b200fc09e8322855b0ec4779413d80fa00fc15682e50b62190c31086490f6a207c09e839f1d1a052417384cd004a01cc07f8117101513361cd839f0c861f0c3da84eb069602cc266843108a61472266c6430cce1884438854d0c2d11b63df86291bd50fee0228dda86471864328882d0c9228b42668e4f05ce35f2172c3230b0a23042c2832318b20b945d443238b0a00fc5c9864b0fba1a7419185ef146211b440887bf0b4e0fec61f8a3d1bb232aa236cb930c9628c43ed866f08da32dc6359179195517be19185850bde31643a385f7141e373c4e645ef86460ab427586210d8e2c645c9864b0fb61a242c288110bde1efa09ec2e702790c8e2f98b930c961f6c344858518b22ea41918a2d19ea31322f9c2ad0be600fc2c2862109d61b1c62c8ba91726192c3ed868909d22e4c335811f13ca16e467a852d064a27ca335c93513f517ce2c28b930c961f6c3449109175217be4bc8a2286ff190c18a83450d9622ea1b4c61906d2) (q (ReplayFast.packedGroup 6 0x54c85f8035219604d4035821104364a42177c1271e9e4c344bf413b824e3d3c4bf80bd05e64c340bd901b02fe42fc05680452196037414b828b051a03fc0a78191026b42cc177806d026a0bbc036813b066249b42814191a17e084410d8233047242e41b88c8d06ba06442798a7c85e725fc073811681a31554646401b879e1aa2002c0d121964314038903f000a431c00d82f281a3027c95840018ee21dbc96380d10002018a066c6f32035006e63c8005800a17548664005a196032c75e8419019a42e400d8005258e026c17a903f11a602d64bf81270ba1006e0658ebd006a01ac81f80b52186105c00d90c90782030e93d897a8037430c20b80cd01963af4035903f016a0f2c9a886c90036030a2e8c2d71e9d006e0278555074a006c10d879f1e9e11842e840c380d61a9439193510d9200d485c8c8d20fe030c93e4447a4361f9c223424f805a131a106c20d049d09f62e9827c84570c9411546e1817a1d62328d13d143a3f8a322cbb70b1517ce578930a8bdf276c3788b568ba315541d04129825230ba2e7c643021115d614b810f0cb215bc986906f024e3dfa2b7c6591fe1149621e878a889b00643de43f987f20efc1e0907687f341b41e3906e87672c9457442b394ca0acc56443a780a22802107c20f02ed0c4e21e84ff06250e2640d842686db16e42d2844c865706ec028430385161cf2162c34507c10b0630d8b5c84df308c1e38c26849b169c7c641a58c9a4c1c0d241e993122d920d2c62918cd066e1738972821b04342c185850066066c2aa81a503d2486c74c82e3049a25cc55d424d92e621a42d785d883d3160c17181a504ca04220d2c19b0b0a155408685770b06235c16f927112e62ed46368a8d1842361c632419b8b621ffa0c9c5cf168900c60e481c7006103de00680f71595043608683810712066c74183e70baa160c32b82df0212076c2c281a512e6064a0d2c5b1065a15dc28d85830b0a34fc52b8b5f034a077459041a585c642fa086c10d098d066e1d5810d883e0f9a06bc071081e4a6a061c0c3044e035c0c1826e81f736345a640d38c760c0c41440038d2619140014083809e0124260402989de1b846af844510a1000e01489f700060e343f585ab0765000e014831d0b66000c277862319020bb2014c53d161a000c014811f0cc2020c26d82d281070ecc0698e4e805314f458680030c9215fc014838d0a9619743ed836d0ca100a66af8485154d000e349829709de188c29e814f0c9203ec0148675063a0c5c18d816302d62c340e682e7021a15fc0478083210a3ad480a90370336141c1958faf05ae1db426190910006422a0cdc64914962a9a041c6230d261924173808f0a7a363456c819b1972062c4008ea7200a411c05b80828337363456c86930a7a07342bf864905ce2c340cd84210e8e327c0d28615061212140f48aed0bde130c64641e98d260b142b98d1917421a3441741a58c4617cc2b789f90a3d066e56c86930c460c843b6825b090a1154328824d0faa09a43d1819b0c2e15bc2f9419b8a7a073434982c1191a0692086c0290cea188c349845b0fc21184324831b05ce14f418e81cd161a05ac07d80fd0afe33bc5d383a7033617542b985d71e3a04320cdc64905ce14f40e68575058a096c56c8eb5212e0fe40cd40298052116c31186490a7a07a4173800708c20e34277857f0ece3c7461c83b30a4a231a0f4c0fb0c4621fa014c69309de14f43248029061218340f480510ad607320f4c4ef0612110c30680fd0c460b9c27281e9114a2252014c693005215fc2e84029805222222f7ccf31c9d174607e86930ba2192429e84550f9a0b9c00380fb0c460e9c38185ef090a13bc3b38575058210844b987471872194472787d50f46231c08f8a57031a1c9c72047cd81fa01446b181d10e0607a42ba45d18c9217422f7c6690f9a17ba2e8c4550c46001c2e8857f195d17464d085d11085222622a84ef114a03f43118703000e23d243fc0511ac6001c2e3421582ee0852349c20b021111a63498b0b106a2c1a209d17722e243748b5910d08261584234486d992a2f140ee8a9c8db707342c2805d8db613b43b081cd0c4216c40198cdf160a079402e83e690d7189c3df46db82ee2b42181c17f0db503ae18180ea90c745648d54473930e3242094c47306a607ec0fc8de6823704a408d485f891a124c547447386a611cc436485da6ba463400b802d0cdd08ae135822a90a734d449f4715985e1c522e0c5c1098d211e04e809b069e20a23d2c09d0f4920b677990a9044e442a411c64f109e47b240fcf3902423e92405c99b076226e2147c28f23c1139630384e48fdf430c20a90ca8d5b0ec40408ef2855b2a3455586ad15120ab23e2c42513a1055e0ab900d02ae355479241118b6a34ec0f68111013a30b229ac5b50a6a071c19647b18c22336c40345fb85f617ea3bec6430cce18842a6877c8ee713ec3b9478b89e6346a227c9b71352113c4dd46c38c7e1b0a3b9c6310d1e1dcc67a4787969a062c4b7477d873e114c1cd89948be719142f9474ba3260462393c1bf15750b4e52d81bf157d0b3e02c86b91a620b4c0568116850b18fc30f8285059d1c4e4d18c77030a2862365c09923ba045a35bc5c107d11aae9058a3a8177093c12981a901751a4e585895f030a274a33fc67f06e5139630886151855) (ReplayFast.packedGroup 6 0xb8c0e5854f090a16c400b935d0392012c02380f51ba6181c6da824710160eb41798619260e0b143eb866d0995072e0088c8d02b100762bb85850b060074012c011172a0ec45b1401d803a005c01e84eb0aee16142c185b10c42153c0e4804b008e03d4003860709ca36d4123832305cd007601e84eb0a4210c421585830b62188410882e9004e009405080a3000e007464b81cb1a8613940c7c18f0289072e0e5818d01fd0ba6108854f007a13ac28f84850a42178493885770b0a160c31082e9000e0004272838b10e230ec31286430bda0d940ac8b6303f22b6a1b2c8110663047c17085a71add0ba601e84eb0aee14842c285830b62188417a8d4305d2181c22281c71b6a0b9c39985ed064721dc0a582c386460b0c66e83b113c90c8e5ca806319ba2d8a17ac5830b621884173883d0bda33a43f380071949084601e84eb0a4217842bb85830b0a16c400881df12460cb40ac88d105d2182c3098605191a037464b82d9031f0d94173403d89d6147c24285210bc2108c2bb85850b060e342aa839f08c200440ef8b9502b239f43ab818f01a214ec171877d0bda084431a8043007a003409382f3933226fc227418f873e13ac29085770b0a160c2aa8011172a39f433a81590bc2077c28f8453073615342ea862103620afc304818f05e630c432783e685e7160c3be8204857f185c43884f883630b8c0d882be85df0ad49ae42d5824e0c8a168ca3b07ba2892164cc4913750b1688485f6844f330c15240f7844e03da161c86915e21762123c5850b6218845828033173e05ba108cd53042108ce2d48ba884570a2c47f41df8146009c0f68011126221bc0ef88fa844f0b848848ba8842328ec1308a24840b047c2dc8b9c832f080c115419197ca42720c7d0ff03f6427a052c83d014905ae27485af0a11058627f8ab282b32e541d88a8c82ab0a7c5284153993e2e420a8cad912dd04ee16480c0826b1d0c1ec40e98c3a2c8a06bc8c9023d03160c48155119d02f60ee800081731f2408440938c9a1f543db811f0a52169446481090c8619844ac8c05012616dc05c859f04060b144b140b9823e232432687d512b219841f98c04812714a42d283f30b3501963488acd0b3a0c844b181ff0605018e1d88a0c80870ec44cc8183184101060fc90fe806f0b5c08b80e9061900d67d78123206d00167a181fb1eb5000681f8035000a432c01b90c7012603142888ebd000243043f2814f031e1bec01b8c79258e00dc86380c500823d3c01a8be6800300048628065006f00dc86182f500823d3c01b90c1008600048628035017a035c9638062806f00dc05e80b900024314865841100e200d486183b10dc24c0427d85bd0baa170c86640378002431486580411e9e00d401b80bd00c634ac35d40b980823d3c0a78159170a3af202ec06d02a21b82000d03f00ba431c05c90c121960f0c00040b981723af4049805d80ba04ea05cc13b079e012400292610fa20e046e283a31116298a05bc43309d60e82049d0c7006a31e446986c50b7e432c377903e80bb40fc20d80411e9e001405e805d0d82165405b814f02b23af40499260816f106c00280b707a210ca05bc0350a0e063a02ec0bd00823d3c01b803500c60f9417a4041a186054c02e8041016e355c86040b7a07e02f43f7805d218600d41de803b00c64b1c410929a80bb04d402084ad020501066e28dc1026a010475e8005008a1f8a020c135108602dc80d8163207e0104860813509da371405c90c908c20f2c02e40b9829e00d486183c111a61b042ca8205219502de81f8041218204d4283803501721bec96388d3076e29d486483c12185017670a83a0808302dc09a8041029e141c01a83fd218e40fc0c7843b0df64b1c46983b70bc2017485c4135844e053c0b08197076e00d40b58ebd0bc242e409a86e482d7089c0b080450f5a1d146e08dc5048d0586865819102c23ee406e816b18fe43020b0c16108e24322000c6ef018a00d4000416b82c2432486390cb207e17c40a7816a82c3431c0b0822682d700141fe879d1d79058611990c1032200146e283fd1d7a05ac0b0816d042212e2119c3cf032d089e0c88102842314143ad4197832e06444ce90c8832f064425b40d18b1617840684191827606448638461218200141fe8ebd0f3a40fc0a780c5006a30243608595031e14448654191800a06440cb8433083a432c09d82f51daa3f4425e413b827643220cbc13b07a2432209dc13b21850646861846102a7432409dc46f219500d601a903e80bb086c10f82272166017483f41358436087c11390b30db641fa06ccd630b8d033606e80a6816b311c0e6406587da431a01ac035025643240938f4f12fe037406680b500ca040c23090c101fe0bec0228ebd07ee0ff48628e99218d01960bf830b015e037405390c105ea4d7416a829705a218940328de3234a3af41fb84c7218901960a7817f217e02bc056901b0fde432c05e845f00ca3af40ba83f7063a04d45ee90c480cb11240a7817f217e02b486180bd02d611d409a819106ee00ec0bf80af00da02f40d48705076a036435e8065191a08cc64540d9835241fc0cb802f06ee42fc0368dbf1b86163c235839901b214fc2638d29098a431485c837119890336379897e806b25fc6e08dc50c12184c09d8ebd05de0a5c161828b051a1fbc2e580cd017a))))) (q (q (q (ReplayFast.packedGroup 6 0x1e643c4804282c3263409cc83d046d04ce2588b7d096212b40518133131a2e1c65984850cc63862099c4b1095a32cc051848502662d44701812d0a8a1e6409c8b7d087a14da099c4b1095a32cc05184851aba15142bd87810f32479c32d84690afe2e540998139995232642798160826712c405184ad027216dc2ff8b7d170e45b423289f102662e8a0b0c6ab195104e6295859d0b36080c60040f58a521d4206fc25d19f100a618d8d5f0052329c0bb40a3814625bc049806501ea25d2051c01d12da13842c189750b0a259c8c387d70c32047c33085a70a11024e06f80a312da00744b78065012625d2051c97712ce028c4b781390b0625d209cc967092a01944b7801d12da29c43ee869d09f61de206fc58912ea01942c2896e817325b4051c4e10a7a197c06f896f00ca15f44ba40938b1215f44b8896f014625dc318896719a61e843078cf5023d0196324806512e204e404980b912ed04e6324869300ca25c408f85290b4a1a9c4bb80f78656236a051c0a301ee259c2c480f712ce25d474a8397106625a207bccd30cba1f6c07b80f581ea047a07bcfcb12e903d62c4896707260ea44b540df99ae25c205cc5c50171024e4ba806512e2047c29493070faa1e8c2bf883712cd019608f85290b4a25d434980f512ca3f2c3ea87d30f6e462c049897701be16e40324093823e14a42d28629232e06ec06b8093058e0e5c627896881eb25d4314811f0a52169434991971f9606ec3ea87b701ea25dc2ff85b70b3a07fc4468963182a05c44ac40f592ea3f2c3ea87b7023e14a42d28629232e06ec06f85b910ce167206fc9750c4e25642d6865f12c21efa061cc15023d028e2be897080870f5c08f403d8e860dba012c5830bd9007600e811e804319b450b401d808600f400e8577004a18a468080210cc21e4a031ce8d0212018644183350bae0f9a012c03d0cc2009400e85a7123100962c180630bd9008601e8021003a15dc2c2802500c615a405189db0942030c4f783910c5a29e403040c38b0a15dc01e8011004a018c00e80210aaa15a405189db0212235c28d89c313be27541ee839103ba434a051c0630b0600f400885550b0a190c1ed85d513b620f40cd40638cce00f42bb85830b0a13b432285cf1b69009601e801d0aee160c2f68025142a28440318a1a804b160c2f6803d003a15dc2c280250d321f749838a3917fa4822012c0250722283c5018a0900c70f74678402580c200945fe8a2680c328246e68a20804b169c0128039140500961ee802515d6093201ec5830aee2e5401083b10079010e2c1801d148900f62c1858516c500962d391c505fe108c41c4021803a160c2c280210a46147c93885d50bc213b401280110aaa1d04587803d20d645948b39163229a3bbc20c83c5007601ac061403d84f645441fb8ef2804b009401e8dab00be280201ed06b0256458a012c9a313320b244ab8391220e07ec8a68555214900862c28583097600762bb85830b0a16c431084eb0a42147c21192710baa1784242801d000e325c010803d05c600940308d43008610d4303810b0de60b9c6da8645194a097c27e8063172a283451d8a251aca28fa031cb930c961f4c3bf848280c30e342aa801103be0d4c54e8aaf0efa05841304043831e350a01ec001224a415c89590f700e2104409c81f914da4b1c88880611ed211843b68001224a415c89590f722363f6403884110076048c2dd4025804213ac290801d0bc249c42c182e305ea00441a982e7153a0e9c41e816122c900862bb84eb0a42161400e80070a3e12142ea92710b06188401085ed004a1154230859101ea00f417a82bd00222e5431a820505e641cc5b18123136100f676f912507ee446a012c5830aee13ac01085ed0b6214842c2801d000e325c28f85e1004a00f400885550a36018c6a1403d89d608f400384850c422e5401e863503be04c4179854d073e114c6e982bf059a03d2012c5830aee13ac01085ed0b62148400e8007192e147c3108025007a04c42a68453036100f65ca81d709d6155469881a70e82350c05180ad0f9603b467384fd147628fc16880de804b160c275851f05c60af42bb80210bda075c290801d090a00445c9864b0aaa34c40d387410fb6350c05180ad0f961a2407680f71c2e0b544f289490ace253200ec4eb0a4215dc2c285830b6200f400e8d3b000e325c01085ed00860b8c15b80250262350c69881a70e82111405180ad0f960a8c16140258b06161402182e30aee0bd401240438aee13ac00e80211022160c2f6851f090a010c5c9833080c7181c30a8445059d010e2c1857709d6007401085ed0b6214842f08007192e00f428f84850b0a2e5431a806305e6010c6e981310de61d04165404380c616c4310845501ea14c419686b906e22d8c0218d8881eb191c27c40218a4217546da83e70c86193a00ec03d09d6147c29085e10baa49c42bb85830b0a16c400e82e3039600845ca815901ea1154108886107ce0794000822503ba2f62108c5770b06153c31085ed0c8e0fac47c40f58aee160c31c84eb0a3e161417184851a86181c8c68db51ba60bca010c0f50b0a160c2bb84eb0a42178428f801d05c6072c24285d50b621884084802110ee37b41b8836b01221f9c3a18993000203fc1658dd313ca25342b0822681eb16142c1857709d614842f0851f003a) (q (ReplayFast.packedGroup 6 0x6dc10642f3997205440c281e0826b00a400291ff0c7620a47e8813506ce1d9409442c585fe3ed20dec95b0a9200140de92cb0a3e148c34085e106dd081e051805f16bd06f608181c0831f017c5eb8aba80b715f40f74029814600a424b858914ad00a602d802905f647fc98680a314a2043c10383e90dd1016e02d8319060600a417a81c080b747fc014818f0606016c0de81c18236028a0ded18d26ba27b439b830c80b729041ad91ff000a028c0c78303261a00a422682fb0dae0bcc191810f1f6a162452b82c50ab2297c0518a5700b647fc1ad81bd10b20cac7e081af08ce3f240e08fd28657001452b856f075e0df2179c0ef0af2161c52b88cb05e6290c3568a6e85e7043c17988c31d090c0e01489c2831f028c01482c9020647fc0c78a511386043c788935d06064b1217ad1ff26ba0bd44f6430393da005c56f418f8146123452c4029814600a424b8a57031e1fc442f418f814600a4249820d09de028c014849725fa295a014c583065600a406fc589074100a618191ff034635442b5861f09de00a400291ff0caa16240c780de86570c0c8ff81a31aa20c6c30f8fe9065613bc36686070c2a1adc3b38bce8657162438041a3a6ba24dc0d14323a3fe29420d1c01703450c0e8ff80a3021e294217fc10f021605546ef41d583aa17d407242f5a6ba00f400b8cc8853f2cb4129400d801a073414f8f4907fa3d1214fc1e1053e077423e42ef84fe0732154c64f11d9063e18d861f17fe1d9c697817681731d9c4c540058b12063c05c91ff000a294452b82f3014500162c4818f0172364c8ff80a30552075c2a48005017a1202002c1ef089a0012154cd9323fe0aa40c791ff017a0bba179c10f0762125c7f8930d1efd001628d853900090b0e2978d02831f364c0c78d931b49063e2c48b5e817302e46c9818f0dce364c05c858916be063c5b691a9172e1524161820c831f160c2c482eb01de181c8ff818f061902e617580ef0c0e47fc05c830d0b12160c0c7c8b11b36028a05cc18f0172364c8ff82a90002077452c42a98c9e14e41b841b78926028a0c7c18f017246a40db820d14ce10dc2c4858316ca2e4415487750b4106de0c791a9089215240db418f81720bac0c782f30146123408780bd111e3f7a179c549138609b607880a2831f083424384fb227102e617a82eb01de18946c991ff0b12160c5958a5116422ca41d880b916460bcc21b8489072a139c225818f0ef502e62c1858905d6181c8ff826d061a02e44588d9a85eb46a48ff8b3085e7364c8ff89d51656152410682ef8b12160c5908687165105c68ff857d04fe05c46174207840e047a174c61b14bd0b6e00e81cc85ab12640514259913a02cc1f082590bc50b3e54d850c832f16a40cb42cd8b4a21aa164ca5901e2270a12dc25b0145038602682fb01fe33e42a680e0858b295453082db076215d452842c387220d0211ec4db04790afe2d78ddc816302bc05842a38c561eca13ec4a71c4109e607382ee84cb13643e042618c5618e2075c17d01d50976330888680ef01dc23c424d8cc62f4a123c31d0f1d08f62d391c4816302c45e842278a5e051a112cbbd179908862aa87e50b25075e07b8039041a2e1c52e8089164e082c1718b810aee2e0c0ee81d68113083401c80890b0a08845c18039044a16dc2ff8bcb17110896106896d170e08845ad84ab170618a432587d50f6e08845c18b75023e007e295801e844315dc1068039011302245c041718a3607cc0b841d784ca193c000416b88ba0e8201cc11f04422d6c1128b870b4e05ac01c8b6882d7066c5c1816b044a2e1c08f819b1706000c0eb4225833615f45c14221833615fc5c1419b841a2e1c0848c5901ee08340cd8b87159e1f543db8b891696047c29585b90b3a2b3429681ff1672084619083028337066c106c58916b629740f2c05f0145066e5c386190c52066c54d864d0faa047c0efc6610b4e15120e2c5a71af1066e07b8c4f13c22e1c30c8fcb0faa338c08f416b8aee2e0207bc16b170603dc2be8b8682d703dc5c38583023e2e0465c819b1c7a05ac59c419b9582080c29e852b01ee2e1c52e8cb90b1a18dc60187a1169616dc2dc872d0c1e2e240cd85ff164d03de560811f0b52198407b81c5170618a421f40f7958216bc0e28b8303be079426a80f70cce07145c186291582047c0bb852b0c9a2ce43ea87df04061edc351859d0b6e2edc5a5810900160c847e78a5c83cb07145c18629125903de5c4865f038a2e0c3148ac103ca03dc5c085ad087d03de2c280f683cb2b0432485af038a2e0c2f681df83be2e020e2c57717021a4c2bb8b811582297465c81c50d4e10845a5834504d62ce40ec811e838b15dc52e8ac1170207145c4416b82ee326a07bcac11712189c32f86490c3200cc4f086dd02d502265c388a9023e03dc19d85ff0d4e16dc5c18089072e2da40f282c703762b541ee8b7483cb09f41b440f7823e14a42d58b8701ee2e220efccb9205d02262d58089170d075e64d86a1058d072e689800083630c5413c820c833732246d68220831f0e542a34161978e1024442404380862df2099c4b1014612b40998161031e23946ae8b8709ae062c2a28b530f0245b441e8b2e831f04cc0b084b1095a23946ae8485239e2e1a0b0c4b116f904ce2588b7d096212b4051813302c212145c384f3106a) (ReplayFast.packedGroup 6 0x2d600e86670c4613ac05a4181907a082c5bb417982f22d640c0858516ed060659b86650b5614f4315864d0f7e1f545d282e10f46313c00183d482f33a340844169813a027c42b416784021d4c111908a82cb469c081410f94de2ab4551810f0bce13ec2fc878482bf21b4279822482bb0774597408d866a0f9c0468882820f10e45f740f1803a212a071c5ab0499037e2d3839717c643aa064c2e70206037c071407191560712037c9e901022b22035cc5318d2149462e403f823e01ac01f8bdb0f721f5c567406b80e201bc03587d50f6e0324459811f0a56169c2cf40c98aee22b2036c1030c46041a035cacf007f00fc42080c901e201b4038806b1146225c0eb8189087a0be2064c03f0192228c26e8840819322fc04a806d00e2032437a91e702ca228a064c0c9007e01b4035884102ba057c0c1882482cb10f4269413f803a075a064c0f1112d00fe45f80f100e208bc09f803f0192243c43d85af0d66061c48083ff0b1223ca064c03f027e083426b86b3030e198c036807110e6227c2d7826c80d3444c82c835d21f100fe44b803f027e01b40378891118a0bdc19287350e920d7c638806904d622040c5881280d321948fb880e807f04fc30f86670c760594799816710522fdc606803f069a01a4059829700da01bc45b901f01920ae415b871882cf18ec09f8c0d02ca059c799863b0cce187c035806f10522fdc0be834f1d860ac42e04165827e18ec036807100de0594606902082cb04fc0b281678cce187c0b381690d661a0a0b2c63b00d601c40378c0d1d9104fe038806b00de060409f81791d920bc40b2882917ee08ec4c94165830201ac0388179027e0bc45c68e811df20bc4035807119ee0c7467681651b2a269a11dc02b043105e609f818102f201bc03588b7171a39ec767847b162d05e609f8d071fa208ec53482531fa20604036806b1d3a3a7c0bc8e90847704fc38841798d1a24ac2798920827f04fc589813f04760604035806f02f209f476792b1030201ac037841b1d963a94288820c84fb0c140b74179830204fc035823b0cd2187c1f187e107d24ac41548387083e0b2435f816f02f20c1c35b863d116607cc67e827c82f301ac0378ed11d9e1a34762413f830201ac11d831d00e201bc76482f1060a3ba4414813f02f23abc26a84ef05923be4036807100d601bc3468efb083a3bdc288890f058a249a09fc18100d601c4178806f1d920c14774813f0cd201a477c856b0e160b2476b8eaf06ba23a427b88ea847719a40c0829904760bc214cc66903020c741f4823b02ea13bc6f1423b82ca2ffa0c0c1810532180c036807100de0b441778c5504762c4c81042ef9536227c451806d00e2198c3f4861b0d361fb2168c5831159060614c86030ad60b242c181810b4e16ac497418183022a6c036807100d60b444878b690fd20e5c5f142d18c3601c403582d112020e5c20086710e0d0b46036807100d61dac3c686710d1610045ed83971211060603689251226241c27b818085931bac54d806d00e22484486861d0fd2479c2bd85a712710b162d385e4853305a414c42a99756110c1f4422f89da08bc14cc00717fd09f67608efd0ac23bd2129c7111bf64842117c0f1112e21cc035801d115a15f44598527045e2162078c253117e03c418d80070d6631f2078c8bf000a121413e80a3108203c438488a284fb094c45f8005095e227a0afc4e700da01ac0af426d9ac21fa2129c8bf041a160c270807100de389408f415f84da057a11ac1d709c2395c2d68c28841f0cdc1b84207866e265a0f4c27d23d6334a0eac2cb05a228345178425225d070e6db881e837b09bc0fb83b2836f22f423682a0835b4d5412941a385be0fc20c7c67d19a219f463184c0830b19f40e8894082e307a45b141359ba6028a094c089014622e40c289d881fb2a0c4e581891549038e5e38f3081bf26344a5403d856e3c72014c5eb02ed003e29384be801b05444428d23037e0b22004cd151a2e1a0a002c57d0b06001406f8005037a47fc006800f001214bc68181c0801347fc0de800d001e16243d281f1000a2674014817100120b14051400fa58a1624201400d800a00a48ff8589001e333c986935d034624dc4c5802b002e081c04885ef03de0032007c1bd000a16244ce802923fe028c007851b0a5e0bbc6818298801f028c0de8005133a00a48ff8171031e3ed40878480800b15f4002800f007a1b346af80fd06361f1c40e91ff05521c740de820f000a003c01e86cd1abe03f418d87c7103a47fc154871d0c1a30f42778a9f0052075411a8128807b003c01e855100b7001c61e403da3fe00f4007805b0b020aa202dd1ff007a1d7c02d403d800a003c8ff831b09de2a7c0148007038604a2004ccb902a2124c6a24005801e13bc00280090aaa0c22004c005001e18342a98c3c800b003c0e680050d9a18342b54005800a358c2a081cd001e0c6c277861f009e07440d68655000e00241228178801f160c8ff800f01461624371885d0235003e051800f026a47fc071830d231a00f2071d1ff261a04d401ec1bd23fe075c67e84931ff6043c4ea818520f1003e09a81bd005247fc01e80e30146075c67e8493001d038e29c84670af216043af403d800a00f40db86550afa47fc003861f09f2038c0e0403da3fe46349868805007906de0148c2f037a))) (q (ReplayFast.packedGroup 6 0x239c31081c703b60a5c0b880250b0a15dc2aa83150222160c07e876709e21ec40c3803101fe0c3406e82e7053103fe00e85850b0612f207ec5b50bc603462bb80330aaa009418a86690b06161400e86210bd2477c278817f097a00dc12d40c9804a160c0648171027e27a45a98b41173a06241c440c982e2009409f858501922b3c3ef86a30fba1a743e9918b01a22d145aa84fb027903460688b651736276a068c4a518ae109c4f540c99666275c4a18b34814b03fc52a403d82b203f2019c5850b0615dc00e801101a200f418e83df00661bfc052882b096a199c321834b1c5207b461785d700162d8c310898b1e3a15348e482b1034100f6068803d1d06160c0088b9d003a05c42c180110aee2e540cd8583002216145b185830aee00445ca848f09f61dcc3bc879b0d6234dc64c403d82e2160c0088585003a32cc190803d0192057c51f8a2f084a123c097415f803a05c42c18585002232cc190803d0192063c2bb8b9502be06240cd418f986a310436c8425025d057e00e81710b0616140088321007a03242bb8b9506c2066c3a6869d091e1462064cc2118ba28346368189070900f62c180110b0a2d8c0f5854d01a20d1432186670b0a0324310818f007a11845e48e2905623c7201ec5770b0600445ca8c3307621a040f580c901a200f40da807502bd06d61cf877d17e1057e03984fc807b15dc2c1801103d6153406886430b0a032400e8027051a1df4714815f036a00f40dc41b59a7606f20c7c39f0cce16d43108c11031e334422b81b483d703441a285850b6a032400e85830a6a344430884bd06120c3434083fa819300742c1801102e20322068c58302e20b7c0684159972a08940ee8bad031227c2068c5b5003a15dc2c28c1f03d600442c285830aee0074000822501a2056418e83df014905662c2801d0022160c2bb81eb00020894068817101fa056482b40d180022e540ee80d1176a109441f41eb8aee14d40f7858302e20b7c00881d580022e540aec15d14c901a65418a0100d105fe2c182e702e300742da827f03aa160c2c2802502fe178c0f582210b6e12f46478ed502e107ae2bb81d50b6a09fc0bf9010835b30b4477801924c206b20bfc17f0b0a14cc0ea802504fe0c6400e85b503d614d43d281f5013e086461641f58b0a05fc13f8319003a16d42198657019602ea0f5c1d5004a15545c2859283ab20f40bfc583046d03de08f8ac50b521924139801d01ee2a6c27189e500d617b20a4cc4f00d503fe2b18b1e80ef160c0a4834b003a190c0358585105615dc3da807702fe20f404f80fe80ef009c6ba81ed107a1f3c03b417f8696190c47b4149803a01ac25c40ff80d616c400e85850b0612d441580ff086609641ec834d02fe0b7c38f8fde81ff01ac2c1809b01fe1f9c0518d03022e0b9c6e940ff813a01ac2c2801d0b0615dc37f801103da029441584b505ce359a052ca9b14ae2a5470d8159055501ae2c280a50b0602442d8801d0aee03fc71485e30b6e01ac25e8c8e80d71fac03540ff80f216c42bb8583014a024400e839f1ab200445ca80ff03aa1ccc0a485e30e2e213c2db806b007a0f620eac5771ab2004400e8b63172a2b2401c83b1091e20b20afcaa502b2386c2479168829300445b183b106a6299207fc583003a12f2052c091108901ae7768af1131e01ac5ca409180f2203432085850c8618ec16f81090c0e007404886410c762e5432185b7109e01ac00083b102be44aa048c58505be04245ca801d0122155428d87e7195e00047d9815f0346100c08e86510ac244aa048cb950122425c892913302b215840fd80010a7243e2048cb951b5628041d8909503ee07ec000853921ed01ae634852b00d501e6052839d073e16c41b486670c4215dc2c1854d1ab2004404886070c2a356c1688b6100f231ec41e81f0819f1ca427e814d0782295a048c583014602440678681107a0b8c61b8dd2819f029400e8583073a07ac048c0a5073a15dc2c18d59002216c41b4839f01220074333862108c20b4422680e103da190c52582ad05c6359a052c0ff0baa0b4407f85c90b621ad417780a505ea0cfc141833b0b06033c098c2e31a99033e17a833b0aee03fc2e4801d0b620b4435a82ef0b0609841d5866705e218842c283690292304462d80cf0261061e22181f48263326c0988fb3030e0752067c2f50b6203fc16886b505de029419f83690e42033a17ac3d905e316c41b4801d05a21ad407f82ef0c4a18ec2c28c9b030e2d8c00e8af5191d0bbe66a86091ab503fe2d882d10d6a03fc19a8a06830f0b540c340ff803a16c43dd8d110b060bc41ed860706d21f9c07f82ee85e31eec2ff85830b62007416888df05ea0cfc178835885eb00742d888df0b060f84178c60705df2bd418642d1867a2b4a164c6191022142201fc03f13cd0b1601f9300855300fc19741a5807e48aa082c03f2509035e154853d020a06945b2862701ae0b1c001827c834b14f408281a50fa6462c5b2811f16be1a3c27f8b58855306ec22087d5159d091612287328533292c5d8427d87261cfa0f2c68502f2079452d426d8cb225ca135cd470865094e2ea8fd0849b37b432c8004847712dc117c005055d088e32c8000830312bc002417996fe05e40c08105041b16245be41818b0a2d620bccb5902f216140c041879076310a0c1c01d16ed) (q (ReplayFast.packedGroup 6 0x17f430086230d260b6419086d5152e0a8c5584089801202aa042c009197501fe11a81a480eb01d40fd81f91b2d01d60048d9d03ee36ea038c0090c4219ec33b81a716120732004c07100fe002404480a31ae201d4042408980e2187c310808900fe187c004805105cd002631080091b4227140a8407f8cf219ec311823f00fd0026004808c80e3028c31181030c3e328425c80db1b1e049c69240099af619e433d86230cee01c4093817b001203740b2408d9af619e433d867700e2049c16b800880eb35c430f82e30cf219ec311812700ea342c0bd811302c902264e282b2810b01d409382d71a1501f6310861f0ada1a4c23940758c42188c093812319fe0b0c699407192aa34f2037c071167d01a630e84f700f9003e034857d16be01a42c1811f00de169c03a85b9001e18bc66082c10a26282a037c11f00de295c3d7808500ea24f4590406f80d2160c5ae861b19823bb4037408580ea18bc0078cc100d2160c5ae82c10a4e022408f85a51062021450581ff042102265e58074810b064c505407d88721cea007c0690b0633047768b5d14ae003c55d40798cb2424a03ac0690b061cc2039c191213d01a65b18069003a231c5b180730c323bb42f98ace80e701cc0188b5c80e72d8c56787d50a7a18647768c39118e1512034c0d716b9015e11190d88043047c0108057159e1f5454d821280af015c034803100ed015e56787d500a6008454d861900e6014c010803d00ea075c24e805680eb0044010803d16d22d1c16a80c480e7077c51a4057802201a404489e3018a2d32029c06900ae00c402940578f6a015a037c40d0a89015e029831d115e0d2c01e8057048e027c47b405780a60c744578e8d069600f468680570f861c2a02bc5b3063a260c47b40538c32008454d8acf0faa05dc03b8a8715ba08d44fa4021804201a456787d500a60d2c3da803d0f8600742768667063a091c0c688af138a02cc4c080850f4d014e30c8053120624a446c8d9880a71ed401e887d00430b1c16d8069159e1f5430c8021109224a446c8052804316cc034834b007a1f0c56787d50f6a186438580b3182610c42e282c71a62008411589dd1076014a010c5c5159e1f5430c83451076148c242802100a731642a2403d80ae18ec32180690c822e5403a803d004e31cc0398c0b0c4a18245978b8f16fa047c26c866b16c610b465e884300a601bc18c8c5104fe16dc3ec8a6480df0f7426c8ac900de097406f8b41025a1b42029c11f07ba2e3c26c8b2f007a16cc02940578c76190c0348641172a01d401e802718e601cc605862517862cbc5c78b7d197a047c33583dd16c601e4029cac904ba2d040518053091a1dec02b8671057e27a203cc42d172a16cc16f815d039501d600e802680e718ec0398b70804f009c039c64300d30044084403d8a4e14ac6584027804e2a6c31d8b710c76075c3208b95007a2e3c031c52701e500f62c287c516c5009e31d80da802708040b3821d1da500460138171004e00740138011007a004c2bb883d1076326c8848bba802701e40134011907a009c008854f004e0044009855306d1004e0138011007a1f9c00986210cce218c2238826807b356c009c027003a018c31282d50c961f5401380911536190c320883b00262eea013c027067e195c2664027899a00f441e806900fa025c1ec80b1067a009c059808500e619f403a869480fb20f404682d50c4a082c32587d30efe075c5948b7722da028a03ac33d0162343448288a0807b01a4013803d013e22746284073863601f407c4027863601d4013801500e606140ba403d84ee01a4324803c811b01a44218069107a133404e88b5011a05a405083d901621e42050c069116a133404e808d1006021c27686670bfa0914028409d89da0cfc53f80e480d3027443a80970d0a01a41db8179107a082c40a82d50c96075c3ea878913c6369c59d409d90ea1a1403483b702f20b5441e820b102a0b1c05a820b0c92058432587d50eee216c5b5409785121332034c875094500f618d8afc802718ac30c811f01ee16a42958ab5156e004c55e403398be3fca018c583005a00f474680330aee146c0b88030807b007401e802d05aa047c41d806902922a6c6c140699936360a01ec02d0b06161400e8d5d007a05245b1811f10562dc45be85a7020d00f600e81710aee160c2c28cb31aba2e540eb89e916c6047c5a98189084a0ec424785a71b0a0902018c2df02120752016c0c90aee00cc2aa81c7004a0c54088858302e20074018809d0136027c14092b1005a0b7c0848357000200f4034402d8062026c04e8097062a19a401281710066153c0e486210516028405c82390b320c3c3ca8daf01da00b415d813481730284018809f0aee16140198669012e18840e392b1003a0a040688555004a0c540888583097a03f441584f101723b5420940fd8066153c33481c90c42071c2aa85830b0a00743d881870576292c3b440a18aee00cc0e38555004a0c5408881710b06085c38d40318aee00cc2aa81c7004a0c5408885850b0605c400e875501fa028405784032562068c1a181430456364401840fd8b6a00cc0128755036215dc2aa81c7062a04442c181710392007407e82df02120d5c00081b7021a00f41188069a09a07e403440fd8b6a00cc01287550362034447380b303b60a6c019801d0cd2) (ReplayFast.packedGroup 6 0x616018829103a105c608f803101f214a407f80f1062a06140ce413998162a6c09c4165844e46da083c10716d104e619091a302b504c6001803101f203c408f81ff02ca1be2083cb470e1a041a082c5290b4a19843a8410185be057400040f18b660c540018663010a062400e80f90cd234e408f80f10a52063440c40e38b661fca05dc0bb018f028c02fc00f00be042a01fc257007e14cc41e800302e2031c07c403f8632157c05d83190b66038c0808007007d040600782e31e3a11744b940e384fe02ec248813901c604c404440e393fe2c5421940c78c36044c08680e302b102ee6f680bb18a210a421782e31ada081c32b40bb8afe0c6413f835b0b66086c0d2865704ce040405182a71f32173420282e3057202ec19981ad000e00fc0b681c308ee031c08241a59ada10a42178ae30cad068e29481ff0389010e08f80311c0e03e42d28257023e19840b085570d36061402141a18226075c0ac863109c213ec37e419d8006047c02181130f1a1a6c31883dd0d161ff48f88ccb0b3d03e607c8b8e82bb03e40ae40f181f203c2021c0f9008504ce07c8132833703e4102419981f22e520cac0f90565064e07c84f4832303e43ae418f81f21c4a0c6c0f91979062607c8bd4830f03e4639418581f215b20c1c0f91ab905fe07c838e82f703e41e4417981f22f1a0bac0f914e505a607c906282cf03e4701416581f21c5a0b0c0f91965057e07c89d282b703e45a9415981f22d020a4c0f9165d050e07c8b70827f03e45df413d81f22c2a09dc0f91635048e07c8cac822703e45ce411181f22b22086c0f913d1042e07c8a64821303e454a410781f2286207fc0f9109503f60d781ef0c9e2f7a07ccc5900062b3c3eb8619102d02d630680b480af0ec4247805681ef0e4400740f389660012070c489001d037e21c84df07e90376891911d0992409a06ccce1096612bc06b8ce104a612cc136800e81af160c1d040d593160f4c00740d18cfa37a2004c009182d032600480e0818b002409d40c18012477a05cc00910c502d600484e48167002414740b180121b2a055c0090181028600480d8811f002404740998012026204fc009039d027600488fc812f002460d40918012056a046c00907dd022e00488a6811300242ad408580122c1203fc009134101f6004820880eb00240d940658012177a029c0090ecd01460048382807f0024341403b85ae045c22282ec807325cc00740038006079452d85890126008602f800e8023129c007400380762df40088b7f00a605245bb801102f22df400186290c9a1f543d18cd2800700ec0088b7f16fa014c001803b00222dfc5be805302922dda008cb7d002204245be868500762b3c3ea87d30fae1edc8c5811f004216a40288039166e0b2418b828b199a2e94001c00316f100e65be802100a2047c56787d50f4621343db823307e62812010c11f16fa019403a8039007e2ce42708020807301d408f8b7d159e1f4c8c5801116ee2d2400e8c0f1c0a00e428785a70a1501d608f8b7d159e1f543d18011014601d45a487f9198e12a40078b67106600e203acb3700cb019408f8b7d006201d4336802080eb00241458b7d159e1f4c8c587d50f6e00ec18e811f199a16cc582868500ea392414a4075801200ec2d98b0516fa1a1403a8c8309c20a5203ac11f16fa197c01d800315360b32032c009023e2df456787d323161f543db87a30076019456b83170516301c2d185b1199a2c046638b0300062bda032c01115c22df456787d32316381427d8b7d15fe007403f8b0080a31a1403a8b76802301f4032852716fa00445bf862700a216ac392406596fa01f401d8b7900062d9c0ce806480ff2b3c3ea87a305a6066203ecb7716fa004403ac5ed0075018e1c98833001d00ee051803b0306018a01dc075007605e4315865f05c2065203ac03b041a003a038c0090d8d018e0f2809300c600ec2c4800e80c72df45638c9b023e3bb456787d50a8a32142d2803116ed00fe00e8bfa8077017c52d40218b4e2ea2004c6210c4600240078075074203541e283c11c4d0026010861f0c462a2c0108009085a24ea004c0210baa394471c841500c6387c0048dfd017e0edc0108e530afe00fc03f8561007637441548d3b00e20222031c5fd004210b403185d507b624ec7288e3900fa11ec6a7407d857201f203fc3cd1c59018e01080630042187c3118a8b1c1d01d6010861f0c462a2a031c61f0c46036c216827a8043002465d802112a619e431085fd0c3e018c6fe8e0f0a3a391c7288d4f25960b8c15e840b07b237442b6847303f201fa031c6790c3e188c29084b88043002433b85e30c42018c0e6821b0116254c2db861f0c4601d47258dff1c7637540fc82750042157404880f3152900863108623004218ac32587d50f46262454b88f1155101d623d80091c6a37cc6e48085081607e40d2406392a6002433b85e30b6e188433d861f0c46018c03a85731a76092c04682b30042054c152847b03f637ca046cdb308f636a2031c10b0c3e188c0468091012e2a540318b94812f002433b85e30b6e042c04680910c4600845c9864b0fb61a2404b8a93152e149c152847b0ac9025e3118021021602345c9848b0123188452f408d801219dc2f185b70c4217142bf8573001e297c30f8623011a2a54557866b1536139c42189ca811b)))) (q (q (ReplayFast.packedGroup 6 0x29c84c41058b6e06040048113003a03e408f852905ca000a080c181021903ae89b84c92055032e27f84f30245031627d8e7f1379030e00e80f900c6063205cc0090225003e1de800e814f0efc00740a18782003a041c3c3001d01fe1e2800e80ef0eec007406f878e003a035c497001d01a61d8800e80c318c4189405d849a02ea02bc0190105010e093805c807b193c13180c4805b0024005c00b02b200f40018c59022602ec0168e0702b60c94709403d89b6000a018c0bb0b5e0442013c21b021606540cb400b823e198401880f91c0e1694294800b03121434345802703fe07140014027801202ec703866101f216940c485090a52056c0898027062a08a4143828b029218cc19386cf0006002408983150cd20d1c21c81d71a72050a005c0bb02b6002408985b3004e0c54334807f03ae010c0a1800300160a84114812d051628cc0a4400b804e000c00480bb02b60c5433485b300fe010c0a1802903ae047c01880f90a52044c0ff851700160524319832700d21b4c143812d0ae1002e013800300120c5433485b300fe010c0a181d7023e00c407c852902261c6c096806e8013002c004803d0b062c32005c03d0b12015c62785830742021c00584b701a9002e02b8c4f007a199c5ff831d0b1218ec2c180870baa178413580cb23da034457980e30a5e340c5268aee801300f42c4863b00ae021c005800911ca08ea005c08703ae018401e85890b06002c02b887500d6313c5b5800f014607a45b6406b801601ac332803d0b12003c2c180a105d201da050c03d0b0602840058589001e0d6c56180a30f0e129c975874d0d3a1462050c61b001601ac332803d0b12003c03bca6b014501ae0058061007a160c43a807700d6028c59d818b156e2cf465a8a5280ef00f42c4800f0b06015c43a866717fe313c74684d517e62fd41bf800280c300f42c4800f0172126c00184390cc62fba01ec03d0012018403b817b030600f4004806100ee21d40cc808701f2149c0ca87eb1ae5018602b8c4f028600f40c1803101f221d40cf8198807b015c043831711ca00f403085b30062009c07c816707c2047c07f85b70bae1ce460582ce80c3015c04381768017002c0ad8057010e02ec0bb80a08017015c005806119d6028641e800880c3002c02b8003189e16240078087168e018421c81d716de047a030c5831699002e04380570b0601841a5806b107a029c00580fb039a08545728b4d197e1e843d5865b0d3e2ccc55c811f040630540ec9085045a09a415b807b0dda1584050400b80c220f42c18b4d00c201ac41e858315ca002c2db80a701f632fc3d0865b1666030c55c40a790ea2d3a035cd6900ad018602b808702ee002202bc057020a003c053806101d621d404381990b160b7c03584b510562faa02bc109020a003c08080a710ea021c2c1882303ae2ca45c581dd00ad0426082800f010e326c1c98107984a047a082c0a701d6018443a80870b0a16240bd81cd0332058407c819505be149c6d18d7282030414080800f0b12042a082c10b0b06297a080c08703ae1a1c43a8a6081830e4c0074061814e018400440a7907a029c33387c9018203ac746831e814f03ac03b84d50202162408f80a701f1040632183db01d6040443a80770b16003c04385d5096e1174136410181d601dc04387c90baa003c0e683f905e609ba075c87501d61824321863b0012009c0cc80bb0e7a07cc08040eb820a00246ad81050012041c2c48e29001e01c401880eb02d60aba083c1050012009c1ec4105810e00c408280f9023e21d40cc8109071a38a4083410982c2169433089fc820f021c08f8031020a03e42d28e0710ea198441e858b01aa1214099818707b22dec1908106820b047c05188750b12021c41e800f0062075c253812901a60ec43308b4f1716279430d85a509c60ee440440d3a0ae196483740b9810e075a053c1951c79002604380b9020a211c43a863b0b12003c2c18667021246a406980a31ba60024053826b04d9042616e8105817218ec2c48d7707b617540028659001e160c66c897301e307340078a851ba6054460c40eb84da035205cc875010e02e42d88585183e03ac05c80310b0a003c035803d181a21d40cc808701e20e440ae8193216a155483e40f18332042409f81dd032212d441590d881d721d40cc80b9006201ac0dd86ff03de161401e8c0d010e05740c9882b096a42da05cc875033203e470385ab01d6065405d80b9021605240ac815b0cca1cba075c0f90b5621d40cc8527010e075c0ac84e106f1036617184bd1496426a05cc0870cce2a6c2b581608143421c75b821f2119021e043803d07b60364001811f010e16dc1ee801d01f2133c3dc86af031a2132043c0d9003a20cc36f4027817616cc18a8131004e047c018808706920d1462780a1049609446688c87002e0b7c9a18134814301c426a8669189e03e42d2861b037602e430a8609052604141c68393001e04cc050830c81730c540b24087804e03c40214027823e00c433080ff01760c542d98131004e092c13480f10271009e09880f1064202ec0dd808706920d14013811f006203fc330819d062a19a405d8141023a02e40e882df009604d2043c08701d605c2043c0bb064203c40dd811f006205a407f819d02620c3c0c28087123505061498140833b03e46058407020d) (q (ReplayFast.packedGroup 6 0xe842bc802114c201a47b4401d8016004c0028065096d004e00580050cb2007402280130e6e002c0098005003a117418c80070eb6090c1b940138026002c002801d08ba0c642c185b304fe038c0448056802700fc005801d000a00cc003842308ba114c0228181090a00242c181cd0ca6176c2f0900706e20c8401e808d191a004c4e080248067002c00e80050962118402285830211007600580050cb212c401c800b000a19646f68037001600d400286591bda060400e80030012160c2f087fb1a9a00ec6e981510066427201ac00b000a19642be80090bc20dc43a1864f006900de3b0800a803b00240058005096215f4022844d0cb200e400e930d03de00d600580050cb200042be8045030212142c185e10baa37b40e68371191a0c840518035006e2e84179856101a5007600580050cb212c42be80450072117c2268181052e160c2f08ded039a083c3fd81ed007632346fa80030146046452f8035003a327a00ac01501b9011600584ef06360114003875a808b002c00286590bba19fa01bcaa30926043a019c4ff09e626ca016c9b909ee26b2013d09103f643ca012ca4f025e291a00cc0d700150056007811c8023002c2c4800b0b06002c00c801105d6181c186863f261a096a008c02d001613bc00c801509d6074c22c844d0afa009c06a84030bc2175416b802501460044092402d80320c34275802d006e070200cc463003200cc13c81c0807f15f400540338016118c22b867300321954028866f002a13bc002875f116213ac001857d004e070437981170986100c01980a2804f13ac339867d0122025c03389a48033002c45882eb0c7e4d7412d4015802a0064340867d128200fc277802701450066005803f0c0e0bac22c800509de13ac0dd8d6305ba011400c804701aa009c01687a501da00dc004857d03da0514190804d0dee053403b84fc809b25144a3894d06da2522022c00b0d0213bc01f860705d6358c4038101034e001416e84eb01aa015401687a50baa0a740a2401588ae005427780a308c6013c08d403f86120c34366801501aa01242c886810cfa178414f401f8b12002a00ac00b0b12224c00a803f06190056449801509de011400f80a2808b118c0e0403f809a012c02280d50bc2034200fc00b004e007c024805b002e224c9ae81170ce6000c201863f01aa032401f405b80aa46fc1ba4055809e03542018036809f002c33983a511624d7431f80e5056a0baa024c5830015009e0058583001615f401340338092013c079806b006630bc4e44027803e009c00c86110c1a181c036811b013200b43af8310807f01ac01981d6805b115c20180d4804f002c303822f05d6009c038833908b20ae408d40278016181c00f82eb0006002411788070cc6111430a86110c1a052c26d802d02360af404c809b080603543f2809d019e01ac0198a29004e28aa019c4f310f2049c83c402d8016001422d804b008a035412487a508060d5416b8144804b002c0028714803f0254005401d80d213fc019400b805a007c0ad8003007e002c00480250b0a007406580550b5e057c09e8631018a39fc3cd86b10aee018c0cc4055801216bc09d403f807e02e4004800b003a032c0cc81fd023d00fe2bb800b81fe015402d800b1066018401f800901f2186c0d0400b801602e407c861b0cbe06242a28799017204340eb87f50145016e016817b0006136c33180f9018203da013c5ab018d002e01f800900b6044c00580270221016e0ac802d00c206240bd80f90186044407a810a807f007c0ad4027804e047a00fc01f00aa028c419805e806344840079128803f007c2bf80df00aa00fc075809f01b207340ca811f01f200c406d801f1c821eac34f8193045a01ec02d8007011d016e02a84bd149636e402d40eb81be03e4060810481b3037c02a803f032a073406c40df8aee007a06dc055007e0442063c0c113f9007e00f8585018d02ee01080a280c701a423f401f803e015401f817a803f007c02a803f032a00240cc80f90a4e150c3d0860f0216066c6968148803f015401f817b032a03e408f8055007e00240cc85270a861e8432d8003038a007c03180ea80ab002405d8055013e05fc6058c590226050c0eb80db000613dc06f4055820602ec0bc8a9b18b212e406d8f3b1a4e01540c740bb8286002405d40f5837e002407a4109839a03c437982cb03c2042203cc0790247029c08ed12b20521324892411989fe3072041c083014e446a02ec05d1ecd02061ee808081eb047c0b480f4820f443c0079110820b062408380f8820300ac14881ab0352367c0a340f7832a46ba008c011197103ce0a6806f02ad03ae2dc817481cb01442fd40bb8016044400e80f9023e1d3c001409f801217b4030c0b90006047c1ee84db01f214a430d831700c228dc143878d0d1607140ff825480c7018c446408181ee099446e823c80f303ac89740638346047a02ec00f1ed100360328063010201740328063003a05e4002800d039a22140bc83a104fa01e2040c0f302f1019627685210636001c029406381de13ac0c0801d017603e403184d10636256c0b98485013e14847cf8d430c1a0464032817d01c9018e00e8181017607340ca80f900c604440bd81050a961ea43d586970d3e060400e80f900c602ec0bd825f023e040404082bf045a165c75d4109a12a) (ReplayFast.packedGroup 5 0x2d0a013c009137202f432785390a3603f40358026805b00245e0402980122cc200dc1dd064e0194000400d807600c40048049001a0ba4533865f003600a4524802d007a2a6c380854521261fdc65c8155122a019a01ec00911ca01540468106805b0124004803b0062008c1d088e508c2028c02a808d17c100a60248007029e086c2b5807107421c04014816d1c460dec76e40299fae3d9c09080a28037003401d8049000e053c01181cd0a8214bc10d856b00361c047eb80290f063b741bd81211a063d9a014d0f5017e09c439580391d32446c88e840f05890036018803b009201b40038023001a07342a0856b003601bc01c80030092358c004803108461e9420185d500a2010401e80291136012c6e989b5005a02044cf406f8046012400d85e100710036018803b009201b40038023191a17840068c4500e203c2006c031009201b400081f7001901b60f881ef0f4a1d7c01c403b807e008c01d803100b6012409a844d08c21b8c0f7800f001a00040fb80688077007c018803a80cb193c29c851b004d00ee25b80228063021c011803b0062040c6e980928063210c01885db010900c6018802300c6021c032806d004201aa036c08700aa008c031810680cb021c02a80651ba601ac7ea911708f64442032c02300c629d2018c0870146299c41784ff0005008e00f809700460194024842b086200c405b851e80cb009400f806e808300041b1803d00d900c603f8030807b0004020856119f5008e0118065009200fc01e806f0c0e017c01285db00fe307c00c875f0022224c0e88003191a028453384ff2255008e01f801f012e008c2ea8094812f007c2f0809580de0092011c01f00de009401885db007a017c04a8065183e1e9400c8403004600440f18051015229ba04acc6f0a36238a037c0a700de44a203fc0a100fe446a005c06f014e002a048c15300ce07846828154811f13cc0eb400b81a6002a002c0050149023600288d481131b0c005407b9046002a03bc285001501c65ff800a80db0014466406b800a0452034c00511c1019e00280fa80cb46a400540638966002a030c6530015017e31f800a80b712c40054057800a2a0202ac00506a101460028356809f00145a7404d800a2952023c005163d011632c800a807b0bac005403b895e002a01bc005166500d600585830b562ee2019c00914cd0096051905b003e04ac0938b99226a3dac0668038801f002c242865901a6003c82a401d800a2d52009c0150005003684a800f2125001600585890016001432c800b002600740818005096e003405180251ece00840098afa804b002c009801d0206001425b800d0146))) (q (ReplayFast.packedGroup 4 0x1d2a006c6f3022e318400a400b8002008c25b805f000e002c006802b051a016401c84530155002e0038001000a14f402f80ad0162008c29e800b007100360128017001a020a00bc00103da005c05a8007000a14f402f80b30de6000c01c889900f1005e01280170072003437981170006048c0578136801b008c002853d00172a1409a40058092007c05180050042015a002c005011e000a002d05f031600845504001803e00140008ccf007e0124004930d0e864b149ae88550136005c073852f0baa17846468a6700e6002c00d800280171c3c18592af012100060028023000e0094667803f0092020c066806101160004005801d001a298c165816b0a4201a40108852803b0094041816f0006298c03c401b811a299c88b90251eca414c27b85010085003603c8002800b00fc01d803103ae003402380a3009a013c00280bd065203f401b400d8062003401381d70046016c54d801b14a2008c24280a3031614543cb918b0ec600ca00dc031001a009c0eb802300b62a6c014801d00362db200ec02300b61214074802d12fa197c01a917a803700c40eb801b003900a6018800d004e075c011805b1536028c24f87990eee36040778dc6804f00c40eb84fb006600760138005800a007403d8000804f00ec014802700122e5c05e890b01fa) (q (ReplayFast.packedGroup 3 0x13dc83c802103160132000c0450002008c00280630112001c006800b00ba00e40818de30bb610ac03e8163098e004a006c0050046018c024800101120e8401180050146018c093800e80170014000802300c6022400c4005807e007c0058403000a0034011853d01462a146e988b1022d0036005800d0de6000c00a841b002e093c08b4017801600343798003002a026c180400d80060034000800b0bc2001c02f82970f4a02ac0478df4801b005c0008023096e110c2228003016a07b40068be8802f00040058023000e12dc02f802b005e0a3402c807503ce1144229800300a6003403b80171d32005200bc00105fa) (ReplayFast.packedGroup 1 0x10012012400f800314b2297c533865f01c210dc50f4003803e02ea000c009003e0004008851f03ae000473f8003014600140108a66800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38421 : (runProg 6 (evenMask 217) (s38421,get4 s38421 0) p38421).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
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
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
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
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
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
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h4 h15 h23 h26 h28 h30 h38 h43 h64 h68 h76 h80 h84 h90 h99 h102 h107 h109 h111 h116 h117 h120 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have good : Claims4 f s38421 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3895 u76 76),(R Z7294 u80 80),(R u1 Z4 1)⟩,⟨Z1028,Z4992,Z1028,Z1028⟩,⟨(R u38 Z1949 38),(R Z5564 u109 109),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u121 Z2953 121),(R Z6524 u111 111),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u38 Z267 38),Z4227,(R Z7494 u99 99),(R u38 Z267 38)⟩,⟨(R u120 Z1224 120),(R Z5121 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u43 Z2212 43),Z5788,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 Z3209 126),Z6911,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4559 u109 109),Z7701,(R Z488 u76 76)⟩,⟨Z1484,(R Z5286 u109 109),Z1484,Z1484⟩,⟨Z2415,Z6103,Z2415,Z2415⟩,⟨Z3489,(R Z7038 u80 80),Z3489,Z3489⟩⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R Z4813 u76 76),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨(R u65 Z1692 65),(R (R Z5397 u26 26) u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2700 116),(R Z6316 u80 80),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3718,(R (R Z7155 u99 99) u111 111),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4003 u76 76),Z7337,(R u65 Z26 65)⟩,⟨Z1080,(R Z5031 u109 109),Z1080,Z1080⟩,⟨(R (R Z2024 u99 99) u111 111),Z5596,(R (R Z2024 u99 99) u111 111),(R (R Z2024 u99 99) u111 111)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6588,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4282 u26 26) u90 90) u109 109),(R Z7532 u99 99),(R u71 Z324 71)⟩,⟨Z1359,(R Z5172 u84 84),Z1359,Z1359⟩,⟨Z2256,(R Z5839 u117 117),Z2256,Z2256⟩,⟨Z3318,(R Z6932 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u4 Z548 4),(R Z4647 u109 109),(R Z7744 u28 28),(R u4 Z548 4)⟩,⟨Z1553,(R (R Z5315 u26 26) u90 90),Z1553,Z1553⟩,⟨(R (R (R Z2504 u80 80) u111 111) u128 128),Z6148,(R (R (R Z2504 u80 80) u111 111) u128 128),(R (R (R Z2504 u80 80) u111 111) u128 128)⟩,⟨Z3534,(R Z7061 u99 99),Z3534,Z3534⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4864 u76 76) u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1759 u102 102),Z5426,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2745,(R Z6362 u28 28),Z2745,Z2745⟩,⟨Z3775,(R (R Z7195 u80 80) u99 99),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4059 u26 26) u90 90),(R (R Z7416 u80 80) u99 99),(R u1 Z42 1)⟩,⟨Z1116,(R (R (R Z5057 u26 26) u84 84) u90 90),Z1116,Z1116⟩,⟨(R u57 (R u43 Z2099 43) 57),Z5652,(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨(R u121 Z3055 121),Z6656,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R (R Z4308 u26 26) u90 90),(R Z7589 u28 28),(R u7 (R u4 Z341 4) 7)⟩,⟨Z1378,(R (R Z5201 u26 26) u90 90),Z1378,Z1378⟩,⟨Z2297,Z5898,Z2297,Z2297⟩,⟨Z3355,(R Z6968 u111 111),Z3355,Z3355⟩⟩,⟨⟨Z631,(R Z4739 u76 76),Z7771,Z631⟩,⟨Z1590,(R (R Z5338 u26 26) u90 90),Z1590,Z1590⟩,⟨(R Z2581 u52 52),Z6200,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3610,Z7084,Z3610,Z3610⟩⟩,⟨⟨(R Z885 u26 26),(R Z4904 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u4 Z1827 4),Z5472,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R Z2848 u23 23) u56 56),(R Z6410 u28 28),(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩,⟨Z3825,Z7223,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),(R Z4142 u84 84),(R (R Z7452 u28 28) u80 80),(R u4 (R Z162 u3 3) 4)⟩,⟨(R u71 Z1171 71),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2177,(R Z5694 u117 117),Z2177,Z2177⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6888,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4408 u117 117),Z7639,(R u65 Z421 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5239 u109 109),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u62 (R u38 Z2362 38) 62),Z6048,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3415,(R Z6995 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z683,(R (R (R Z4784 u26 26) u76 76) u90 90),(R Z7816 u111 111),Z683⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5359 u26 26) u90 90) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2632,(R Z6256 u28 28),Z2632,Z2632⟩,⟨Z3658,Z7124,Z3658,Z3658⟩⟩,⟨⟨(R (R Z940 u3 3) u23 23),(R (R Z4945 u26 26) u90 90),(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨Z1888,(R Z5517 u117 117),Z1888,Z1888⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6464,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,⟨Z3866,(R (R Z7254 u28 28) u111 111),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3974 u76 76),(R Z7299 u80 80),(R u1 Z13 1)⟩,⟨(R Z1047 u23 23),Z4997,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u7 Z1984 7),Z5570,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2957 121),(R (R Z6544 u28 28) u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z294,Z4252,Z7508,Z294⟩,⟨(R u57 Z1248 57),(R Z5131 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u43 Z2244 43),(R Z5821 u109 109),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3229,Z6919,Z3229,Z3229⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4575 u117 117),(R Z7713 u99 99),(R (R Z492 u76 76) u90 90)⟩,⟨Z1495,(R Z5294 u117 117),Z1495,Z1495⟩,⟨Z2456,(R Z6112 u80 80),Z2456,Z2456⟩,⟨Z3501,Z7044,Z3501,Z3501⟩⟩,⟨⟨Z774,(R Z4826 u76 76),Z774,Z774⟩,⟨(R u65 Z1704 65),(R (R Z5402 u26 26) u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R (R Z6324 u80 80) u99 99),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3735,(R Z7167 u111 111),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4020 u76 76) u109 109),(R (R Z7355 u28 28) u99 99),(R u65 Z30 65)⟩,⟨Z1089,Z5036,Z1089,Z1089⟩,⟨(R u120 Z2062 120),(R Z5625 u109 109),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3020 57),(R Z6604 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4288 u26 26) u90 90),(R Z7548 u99 99),(R u71 Z328 71)⟩,⟨(R Z1363 u28 28),(R Z5182 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2261,(R Z5848 u117 117),Z2261,Z2261⟩,⟨Z3322,(R Z6937 u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u4 Z561 4),Z4666,(R (R Z7750 u28 28) u99 99),(R u4 Z561 4)⟩,⟨Z1566,(R (R Z5321 u26 26) u90 90),Z1566,Z1566⟩,⟨(R u57 Z2512 57),(R Z6160 u111 111),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3548,(R Z7065 u111 111),Z3548,Z3548⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4881 u76 76) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1763 u102 102),(R Z5435 u109 109),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u62 Z2781 62),(R Z6374 u99 99),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3782,(R (R Z7199 u80 80) u111 111),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4092 u109 109),(R (R Z7427 u80 80) u99 99),(R u65 Z68 65)⟩,⟨Z1123,(R Z5067 u84 84),Z1123,Z1123⟩,⟨Z2136,Z5670,Z2136,Z2136⟩,⟨Z3071,Z6676,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z363 71),Z4319,(R Z7593 u28 28),(R u71 Z363 71)⟩,⟨Z1385,(R (R Z5206 u26 26) u90 90),Z1385,Z1385⟩,⟨Z2310,(R Z5926 u99 99),Z2310,Z2310⟩,⟨Z3373,Z6976,Z3373,Z3373⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z4747 u76 76) u117 117),(R Z7791 u111 111),(R Z649 u109 109)⟩,⟨Z1595,(R (R (R Z5344 u26 26) u90 90) u109 109),Z1595,Z1595⟩,⟨Z2585,(R Z6208 u99 99),Z2585,Z2585⟩,⟨Z3615,Z7090,Z3615,Z3615⟩⟩,⟨⟨Z909,(R Z4914 u84 84),Z909,Z909⟩,⟨(R Z1839 u52 52),Z5488,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u120 Z2859 120),(R Z6422 u99 99),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3837,Z7234,Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z194,(R Z4171 u84 84),(R (R Z7465 u80 80) u111 111),Z194⟩,⟨Z1182,(R Z5088 u84 84),Z1182,Z1182⟩,⟨Z2186,(R Z5703 u117 117),Z2186,Z2186⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6892,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4439 u109 109),Z7661,(R u65 Z428 65)⟩,⟨Z1447,(R Z5243 u117 117),Z1447,Z1447⟩,⟨(R u62 (R u38 Z2368 38) 62),(R Z6064 u28 28),(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3427,Z7003,Z3427,Z3427⟩⟩,⟨⟨Z687,(R (R (R Z4789 u26 26) u76 76) u90 90),(R Z7823 u99 99),Z687⟩,⟨Z1643,(R (R Z5375 u26 26) u90 90),Z1643,Z1643⟩,⟨(R Z2637 u52 52),Z6272,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3671,(R (R Z7130 u28 28) u99 99),Z3671,Z3671⟩⟩,⟨⟨Z958,(R (R Z4950 u26 26) u90 90),Z958,Z958⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),Z5525,(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u57 Z2938 57),Z6480,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3875,Z7268,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z3982 u76 76),Z7308,(R (R u1 Z18 1) u3 3)⟩,⟨Z1070,(R Z5013 u109 109),Z1070,Z1070⟩,⟨(R u7 Z1992 7),(R Z5583 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),(R Z6556 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4259 u26 26) u90 90),(R Z7522 u28 28),(R Z298 u102 102)⟩,⟨(R u121 Z1279 121),(R Z5151 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u43 Z2248 43),(R Z5827 u109 109),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3233 u64 64),Z6923,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R Z4624 u109 109),(R (R Z7734 u28 28) u99 99),(R (R Z514 u3 3) u15 15)⟩,⟨Z1499,Z5302,Z1499,Z1499⟩,⟨Z2463,Z6124,Z2463,Z2463⟩,⟨Z3512,Z7049,Z3512,Z3512⟩⟩,⟨⟨(R Z782 u15 15),(R Z4839 u76 76),(R Z782 u15 15),(R Z782 u15 15)⟩,⟨(R u38 Z1723 38),(R (R Z5407 u26 26) u90 90),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2729,(R Z6336 u80 80),Z2729,Z2729⟩,⟨Z3750,(R Z7178 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4034 u76 76) u117 117),(R Z7378 u99 99),(R u65 Z34 65)⟩,⟨Z1103,Z5041,Z1103,Z1103⟩,⟨(R u120 Z2076 120),Z5633,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 (R u43 Z3030 43) 57),Z6628,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4294 u26 26) u90 90),Z7563,(R u71 Z332 71)⟩,⟨Z1368,(R (R Z5189 u84 84) u117 117),Z1368,Z1368⟩,⟨Z2282,(R Z5858 u117 117),Z2282,Z2282⟩,⟨Z3328,(R Z6941 u80 80),Z3328,Z3328⟩⟩,⟨⟨Z606,Z4704,(R Z7755 u28 28),Z606⟩,⟨(R (R Z1579 u15 15) u23 23),(R (R Z5326 u26 26) u90 90),(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨(R u121 Z2535 121),(R Z6176 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3575,(R (R Z7072 u28 28) u80 80),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z851 65),(R Z4887 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u43 Z1773 43),Z5444,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6386,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3787,Z7209,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4116,(R Z7440 u80 80),(R Z87 u68 68)⟩,⟨Z1127,(R (R (R Z5073 u26 26) u84 84) u90 90),Z1127,Z1127⟩,⟨Z2163,(R (R Z5683 u109 109) u117 117),Z2163,Z2163⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6690 u111 111),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z387,(R Z4356 u117 117),(R Z7605 u99 99),Z387⟩,⟨Z1389,Z5221,Z1389,Z1389⟩,⟨Z2319,Z5950,Z2319,Z2319⟩,⟨Z3382,Z6981,Z3382,Z3382⟩⟩,⟨⟨Z653,(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R Z7799 u99 99),Z653⟩,⟨Z1601,(R (R (R Z5348 u26 26) u90 90) u117 117),Z1601,Z1601⟩,⟨(R u116 Z2598 116),Z6220,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3620,Z7098,Z3620,Z3620⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4929 u109 109),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u116 Z1861 116),Z5494,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u120 Z2907 120),Z6434,(R u120 Z2907 120),(R u120 Z2907 120)⟩,⟨Z3854,Z7243,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4190 u26 26) u90 90),(R (R (R Z7471 u80 80) u99 99) u111 111),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1205 u23 23) u56 56),(R Z5101 u84 84),(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨(R u43 Z2196 43),(R (R Z5764 u109 109) u117 117),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨(R u126 Z3197 126),Z6896,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z453,Z4467,(R Z7682 u111 111),Z453⟩,⟨Z1464,(R Z5254 u117 117),Z1464,Z1464⟩,⟨(R (R Z2396 u102 102) u109 109),(R Z6074 u99 99),(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩,⟨Z3446,(R Z7017 u99 99),Z3446,Z3446⟩⟩,⟨⟨(R Z700 u80 80),(R (R (R Z4794 u26 26) u76 76) u90 90),(R Z7837 u111 111),(R Z700 u80 80)⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z5380 u26 26) u90 90),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u116 Z2644 116),(R Z6294 u80 80),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3691,(R Z7138 u99 99),Z3691,Z3691⟩⟩,⟨⟨(R Z968 u84 84),Z4964,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u38 Z1928 38),Z5544,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u57 Z2942 57),Z6500,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3879,(R Z7274 u99 99),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3988 u26 26) u76 76) u90 90),Z7320,(R u65 Z22 65)⟩,⟨(R Z1075 u117 117),Z5019,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1997 7),Z5591,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6576 u99 99),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4266 u26 26) u90 90),(R Z7526 u28 28),(R u71 Z319 71)⟩,⟨Z1352,(R (R Z5167 u84 84) u109 109),Z1352,Z1352⟩,⟨(R u43 Z2252 43),(R (R Z5833 u109 109) u117 117),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3259 u128 128),Z6927,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4636 u109 109) u117 117),(R Z7740 u28 28),(R (R Z543 u76 76) u107 107)⟩,⟨(R u126 Z1541 126),(R Z5309 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2480 u64 64),Z6136,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3522,Z7057,Z3522,Z3522⟩⟩,⟨⟨(R u1 Z814 1),(R Z4847 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1736,(R (R (R Z5413 u26 26) u90 90) u117 117),Z1736,Z1736⟩,⟨Z2738,Z6352,Z2738,Z2738⟩,⟨Z3759,(R Z7190 u80 80),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4050 u84 84),(R (R Z7404 u80 80) u99 99),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1108,Z5050,Z1108,Z1108⟩,⟨(R u57 Z2089 57),(R Z5643 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 (R u43 Z3034 43) 57),(R Z6638 u99 99),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4299 u26 26) u90 90) u117 117),(R Z7578 u28 28),(R u7 Z336 7)⟩,⟨Z1373,(R (R Z5195 u26 26) u90 90),Z1373,Z1373⟩,⟨(R (R Z2291 u76 76) u107 107),Z5868,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3341,Z6955,Z3341,Z3341⟩⟩,⟨⟨(R Z621 u15 15),(R Z4719 u117 117),(R (R Z7763 u28 28) u111 111),(R Z621 u15 15)⟩,⟨Z1585,(R (R Z5333 u26 26) u90 90),Z1585,Z1585⟩,⟨(R u121 Z2548 121),Z6188,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3595,(R Z7077 u80 80),Z3595,Z3595⟩⟩,⟨⟨Z859,(R Z4897 u76 76),Z859,Z859⟩,⟨Z1819,Z5467,Z1819,Z1819⟩,⟨Z2836,Z6404,Z2836,Z2836⟩,⟨Z3805,(R Z7217 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z4127 u26 26) u84 84) u90 90),(R (R Z7447 u28 28) u80 80),(R u4 Z158 4)⟩,⟨(R u71 Z1163 71),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2169,Z5688,Z2169,Z2169⟩,⟨(R u116 Z3117 116),Z6884,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4392 u109 109),(R Z7614 u99 99),(R u1 Z404 1)⟩,⟨Z1393,Z5228,Z1393,Z1393⟩,⟨(R u62 Z2354 62),Z6032,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3388,Z6988,Z3388,Z3388⟩⟩,⟨⟨Z663,(R (R (R Z4768 u26 26) u76 76) u90 90),(R Z7809 u111 111),Z663⟩,⟨Z1605,(R (R (R Z5355 u26 26) u90 90) u109 109),Z1605,Z1605⟩,⟨Z2613,Z6240,Z2613,Z2613⟩,⟨Z3649,Z7114,Z3649,Z3649⟩⟩,⟨⟨Z919,(R (R Z4939 u26 26) u90 90),Z919,Z919⟩,⟨(R u38 Z1876 38),(R Z5504 u117 117),(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u120 Z2914 120),Z6448,(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨Z3861,(R (R Z7250 u28 28) u99 99),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4216,(R (R Z7483 u80 80) u111 111),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u120 Z1212 120),(R Z5114 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u43 Z2206 43),Z5773,(R u43 Z2206 43),(R u43 Z2206 43)⟩,⟨(R u126 Z3205 126),(R Z6902 u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z466 u26 26),Z4506,(R Z7691 u28 28),(R Z466 u26 26)⟩,⟨(R Z1472 u30 30),(R Z5273 u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u43 Z2406 43),Z6084,(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3470,(R Z7024 u111 111),Z3470,Z3470⟩⟩,⟨⟨(R Z704 u80 80),(R Z4799 u76 76),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u1 Z1672 1),(R (R (R Z5392 u26 26) u90 90) u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2694 116),(R Z6308 u80 80),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3710,(R Z7149 u111 111),Z3710,Z3710⟩⟩,⟨⟨(R u4 Z976 4),Z4986,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u38 Z1933 38),(R Z5559 u109 109),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u57 Z2947 57),Z6514,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3883,Z7283,Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3903 u84 84),(R Z7295 u80 80),(R u1 Z5 1)⟩,⟨Z1032,(R Z4994 u109 109),Z1032,Z1032⟩,⟨(R u38 Z1950 38),(R Z5565 u109 109),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u121 Z2954 121),Z6532,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z268,Z4236,Z7497,Z268⟩,⟨(R u120 Z1228 120),(R Z5125 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u43 Z2213 43),(R Z5817 u109 109),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6912,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4560 u109 109),(R Z7705 u99 99),(R (R Z489 u76 76) u90 90)⟩,⟨Z1485,(R Z5287 u109 109),Z1485,Z1485⟩,⟨(R u43 Z2418 43),Z6104,(R u43 Z2418 43),(R u43 Z2418 43)⟩,⟨Z3491,Z7039,Z3491,Z3491⟩⟩,⟨⟨Z770,(R (R Z4818 u76 76) u109 109),Z770,Z770⟩,⟨(R u65 Z1694 65),(R (R Z5398 u26 26) u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6320 u80 80),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3719,Z7159,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4004 u76 76),Z7339,(R u65 Z27 65)⟩,⟨Z1082,(R (R Z5032 u109 109) u117 117),Z1082,Z1082⟩,⟨Z2030,Z5610,Z2030,Z2030⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6592 u111 111),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4283 u26 26) u90 90) u109 109),Z7535,(R u71 Z325 71)⟩,⟨Z1360,(R Z5173 u84 84),Z1360,Z1360⟩,⟨Z2258,Z5842,Z2258,Z2258⟩,⟨Z3319,(R Z6933 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u4 Z551 4),(R Z4648 u109 109),(R (R Z7745 u28 28) u111 111),(R u4 Z551 4)⟩,⟨Z1554,(R (R Z5317 u26 26) u90 90),Z1554,Z1554⟩,⟨(R (R (R Z2505 u80 80) u111 111) u128 128),Z6152,(R (R (R Z2505 u80 80) u111 111) u128 128),(R (R (R Z2505 u80 80) u111 111) u128 128)⟩,⟨Z3545,Z7062,Z3545,Z3545⟩⟩,⟨⟨(R u1 Z828 1),(R Z4866 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1760 u102 102),Z5429,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2772,(R Z6363 u28 28),Z2772,Z2772⟩,⟨Z3776,(R Z7196 u80 80),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4060 u26 26) u90 90),(R Z7419 u80 80),(R u1 Z44 1)⟩,⟨Z1118,(R Z5058 u84 84),Z1118,Z1118⟩,⟨(R u121 Z2117 121),Z5665,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3057 121),(R Z6664 u111 111),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4310 u26 26) u90 90),(R (R Z7590 u28 28) u99 99),(R u7 Z342 7)⟩,⟨Z1379,(R (R Z5202 u26 26) u90 90),Z1379,Z1379⟩,⟨Z2299,Z5906,Z2299,Z2299⟩,⟨Z3357,(R Z6972 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z637,(R (R Z4743 u76 76) u109 109),(R Z7777 u99 99),Z637⟩,⟨Z1591,(R (R Z5339 u26 26) u90 90),Z1591,Z1591⟩,⟨(R Z2582 u52 52),Z6202,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3611,(R Z7085 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z887,(R (R (R Z4905 u26 26) u84 84) u90 90),Z887,Z887⟩,⟨(R u4 Z1831 4),(R Z5482 u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R Z2850 u23 23) u56 56),(R Z6411 u28 28),(R (R Z2850 u23 23) u56 56),(R (R Z2850 u23 23) u56 56)⟩,⟨Z3830,(R Z7224 u111 111),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),(R Z4162 u84 84),(R (R Z7454 u80 80) u99 99),(R u4 (R Z163 u3 3) 4)⟩,⟨(R u71 Z1172 71),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2180,(R Z5698 u117 117),Z2180,Z2180⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6889,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4416,(R Z7643 u28 28),(R u65 Z422 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5240,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2364 62),Z6052,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3417,(R Z6996 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z684,(R (R (R Z4785 u26 26) u76 76) u90 90),(R Z7819 u99 99),Z684⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5361 u26 26) u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2633,Z6260,Z2633,Z2633⟩,⟨Z3663,(R Z7125 u111 111),Z3663,Z3663⟩⟩,⟨⟨(R (R Z942 u3 3) u23 23),(R (R Z4946 u26 26) u90 90),(R (R Z942 u3 3) u23 23),(R (R Z942 u3 3) u23 23)⟩,⟨Z1897,Z5520,Z1897,Z1897⟩,⟨(R (R u120 Z2928 120) u128 128),(R Z6468 u99 99),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,⟨Z3868,(R Z7256 u28 28),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3976 u76 76),(R (R Z7300 u80 80) u99 99),(R u1 Z15 1)⟩,⟨(R Z1049 u23 23),(R Z4998 u117 117),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u7 Z1986 7),Z5571,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2958 121),(R Z6548 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4254 u26 26) u90 90),(R Z7512 u28 28),(R Z295 u102 102)⟩,⟨(R u121 Z1274 121),(R Z5132 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u43 Z2245 43),(R Z5822 u109 109),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3230,Z6920,Z3230,Z3230⟩⟩,⟨⟨Z493,(R Z4576 u117 117),(R Z7714 u99 99),Z493⟩,⟨Z1496,Z5296,Z1496,Z1496⟩,⟨Z2458,Z6114,Z2458,Z2458⟩,⟨Z3503,Z7045,Z3503,Z3503⟩⟩,⟨⟨Z777,(R (R Z4834 u76 76) u117 117),Z777,Z777⟩,⟨(R Z1706 u99 99),(R (R Z5403 u26 26) u90 90),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6328 u80 80),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3737,Z7169,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4022 u76 76),(R Z7357 u28 28),(R u65 Z31 65)⟩,⟨(R Z1098 u30 30),Z5037,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u120 Z2064 120),(R Z5626 u109 109),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 (R u43 Z3021 43) 57),Z6612,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4290 u26 26) u90 90),Z7553,(R u71 Z329 71)⟩,⟨(R Z1364 u28 28),(R Z5185 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2262,(R Z5849 u117 117),Z2262,Z2262⟩,⟨Z3323,(R Z6938 u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u4 Z564 4),Z4671,(R (R (R Z7751 u28 28) u99 99) u111 111),(R u4 Z564 4)⟩,⟨(R (R Z1574 u15 15) u23 23),(R (R Z5322 u26 26) u90 90),(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨(R u57 Z2518 57),Z6168,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3550,(R Z7068 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4882 u76 76) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1764 u102 102),Z5438,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z6376 u99 99),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨Z3783,Z7202,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4094,(R Z7430 u80 80),(R u65 Z69 65)⟩,⟨Z1124,(R Z5068 u84 84),Z1124,Z1124⟩,⟨Z2157,Z5671,Z2157,Z2157⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6678 u111 111),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),Z4322,(R (R Z7594 u28 28) u111 111),(R u71 Z364 71)⟩,⟨Z1386,(R (R Z5207 u26 26) u90 90),Z1386,Z1386⟩,⟨Z2313,Z5930,Z2313,Z2313⟩,⟨Z3375,Z6977,Z3375,Z3375⟩⟩,⟨⟨(R Z650 u109 109),(R Z4749 u76 76),Z7793,(R Z650 u109 109)⟩,⟨Z1597,(R (R Z5345 u26 26) u90 90),Z1597,Z1597⟩,⟨(R Z2586 u52 52),Z6212,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3616,Z7091,Z3616,Z3616⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4919 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1855,Z5489,Z1855,Z1855⟩,⟨(R u120 Z2860 120),(R Z6424 u99 99),(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3839,(R Z7235 u111 111),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4176 u84 84) u117 117),(R (R Z7468 u80 80) u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1193,(R Z5089 u84 84),Z1193,Z1193⟩,⟨Z2187,(R Z5704 u117 117),Z2187,Z2187⟩,⟨(R u62 Z3181 62),Z6893,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4443,Z7662,(R u65 Z430 65)⟩,⟨Z1458,Z5246,Z1458,Z1458⟩,⟨(R u126 Z2386 126),Z6068,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3428,(R Z7009 u99 99),Z3428,Z3428⟩⟩,⟨⟨Z695,(R (R (R (R Z4791 u26 26) u76 76) u90 90) u109 109),(R (R Z7827 u99 99) u111 111),Z695⟩,⟨(R Z1654 u128 128),(R (R Z5376 u26 26) u90 90),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2638 u52 52),Z6276,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3675,(R Z7132 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4951 u26 26) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5528 u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z2939 57),(R Z6484 u111 111),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3876,(R Z7269 u111 111),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3983 u76 76),Z7309,(R u65 Z19 65)⟩,⟨(R Z1072 u117 117),Z5014,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1993 7),Z5586,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),(R (R Z6560 u28 28) u111 111),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4260 u26 26) u90 90),(R Z7523 u28 28),(R u7 Z306 7)⟩,⟨(R u121 Z1280 121),(R Z5152 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u43 Z2249 43),(R (R Z5828 u109 109) u117 117),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3234 u64 64),Z6924,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z531,(R Z4627 u109 109),(R Z7735 u28 28),Z531⟩,⟨(R u126 Z1530 126),Z5305,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2475 u64 64),Z6128,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3517,(R Z7050 u111 111),Z3517,Z3517⟩⟩,⟨⟨(R Z783 u15 15),(R (R Z4841 u76 76) u109 109),(R Z783 u15 15),(R Z783 u15 15)⟩,⟨(R u38 Z1724 38),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2731,(R (R Z6340 u80 80) u111 111),Z2731,Z2731⟩,⟨Z3754,Z7183,Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z35,(R Z4042 u76 76),(R Z7398 u80 80),Z35⟩,⟨Z1105,Z5042,Z1105,Z1105⟩,⟨(R Z2078 u102 102),(R Z5634 u117 117),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z3031 57),(R Z6632 u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4295 u26 26) u90 90),(R Z7568 u28 28),(R u71 Z333 71)⟩,⟨Z1369,(R Z5192 u84 84),Z1369,Z1369⟩,⟨Z2285,(R Z5859 u117 117),Z2285,Z2285⟩,⟨Z3333,(R Z6942 u80 80),Z3333,Z3333⟩⟩,⟨⟨Z609,Z4706,(R Z7758 u28 28),Z609⟩,⟨Z1580,(R (R Z5327 u26 26) u90 90),Z1580,Z1580⟩,⟨(R u121 Z2541 121),Z6178,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3579,(R Z7073 u80 80),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z853 65),(R Z4888 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u43 Z1779 43),Z5447,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6390 u111 111),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3789,Z7210,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4120,(R (R Z7444 u28 28) u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1128,(R (R (R Z5074 u26 26) u84 84) u90 90),Z1128,Z1128⟩,⟨Z2164,(R Z5685 u109 109),Z2164,Z2164⟩,⟨(R u116 Z3105 116),Z6698,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u1 Z389 1),Z4366,Z7606,(R u1 Z389 1)⟩,⟨Z1390,Z5222,Z1390,Z1390⟩,⟨Z2320,Z6029,Z2320,Z2320⟩,⟨Z3384,(R Z6982 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z654,(R (R Z4755 u76 76) u84 84),(R (R Z7800 u99 99) u111 111),Z654⟩,⟨Z1602,(R (R Z5350 u26 26) u90 90),Z1602,Z1602⟩,⟨(R u116 Z2599 116),(R Z6224 u111 111),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3627,(R Z7100 u99 99),Z3627,Z3627⟩⟩,⟨⟨(R Z915 u90 90),Z4935,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1866 u68 68) u99 99),Z5498,(R (R Z1866 u68 68) u99 99),(R (R Z1866 u68 68) u99 99)⟩,⟨(R u120 Z2908 120),Z6436,(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨Z3858,Z7244,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4191 u26 26) u90 90),(R (R Z7473 u80 80) u99 99),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1206 u23 23) u56 56),(R Z5102 u84 84),(R (R Z1206 u23 23) u56 56),(R (R Z1206 u23 23) u56 56)⟩,⟨(R u43 Z2198 43),(R Z5766 u109 109),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R u126 Z3198 126),Z6897,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4483 u109 109),(R Z7688 u28 28),(R Z461 u26 26)⟩,⟨(R Z1469 u30 30),Z5256,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u43 Z2402 43),(R Z6075 u99 99),(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3447,(R Z7018 u99 99),Z3447,Z3447⟩⟩,⟨⟨(R Z701 u80 80),(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117),(R Z7843 u111 111),(R Z701 u80 80)⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z5381 u26 26) u90 90),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u116 Z2646 116),(R Z6296 u80 80),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3696,(R Z7142 u111 111),Z3696,Z3696⟩⟩,⟨⟨Z969,Z4967,Z969,Z969⟩,⟨(R u38 Z1929 38),Z5545,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u57 Z2943 57),(R Z6506 u99 99),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3880,(R (R Z7275 u99 99) u111 111),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3990 u76 76),(R Z7322 u28 28),(R u65 Z23 65)⟩,⟨Z1076,Z5020,Z1076,Z1076⟩,⟨(R u71 Z2007 71),Z5592,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6580,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4268 u26 26) u90 90),(R Z7527 u28 28),(R u71 Z320 71)⟩,⟨Z1353,(R (R (R Z5168 u84 84) u109 109) u117 117),Z1353,Z1353⟩,⟨Z2253,(R (R Z5834 u109 109) u117 117),Z2253,Z2253⟩,⟨(R (R Z3260 u111 111) u128 128),Z6928,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4642 u109 109),(R (R Z7741 u28 28) u99 99),(R (R Z544 u76 76) u107 107)⟩,⟨(R u126 Z1542 126),Z5312,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2491,Z6140,Z2491,Z2491⟩,⟨Z3524,(R Z7058 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z817 1),(R Z4848 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1746,(R (R (R Z5414 u26 26) u90 90) u117 117),Z1746,Z1746⟩,⟨Z2740,Z6356,Z2740,Z2740⟩,⟨Z3760,(R Z7191 u80 80),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4054,(R Z7407 u80 80),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1112,(R Z5052 u117 117),Z1112,Z1112⟩,⟨(R u57 Z2091 57),Z5646,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3045 121),(R (R Z6642 u99 99) u111 111),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4300 u26 26) u90 90) u117 117),(R Z7581 u99 99),(R u7 Z337 7)⟩,⟨Z1374,(R (R Z5196 u26 26) u90 90),Z1374,Z1374⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z5871 u117 117),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3351,Z6958,Z3351,Z3351⟩⟩,⟨⟨(R Z623 u15 15),(R (R Z4733 u76 76) u84 84),(R Z7765 u28 28),(R Z623 u15 15)⟩,⟨Z1586,(R (R Z5334 u26 26) u90 90),Z1586,Z1586⟩,⟨(R Z2556 u117 117),Z6192,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3596,(R Z7078 u80 80),Z3596,Z3596⟩⟩,⟨⟨Z864,(R (R Z4899 u76 76) u117 117),Z864,Z864⟩,⟨Z1820,Z5468,Z1820,Z1820⟩,⟨Z2837,Z6406,Z2837,Z2837⟩,⟨Z3806,(R Z7220 u99 99),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),(R (R (R Z4128 u26 26) u84 84) u90 90),(R (R Z7448 u28 28) u80 80),(R u4 Z159 4)⟩,⟨(R u71 Z1165 71),(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2171,(R Z5689 u117 117),Z2171,Z2171⟩,⟨(R Z3120 u128 128),Z6885,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u1 Z405 1),Z4400,Z7623,(R u1 Z405 1)⟩,⟨Z1427,Z5230,Z1427,Z1427⟩,⟨(R u62 (R u38 Z2356 38) 62),Z6036,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3390,(R Z6992 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z667,(R Z4772 u76 76),Z7811,Z667⟩,⟨Z1606,(R (R Z5356 u26 26) u90 90),Z1606,Z1606⟩,⟨Z2626,Z6244,Z2626,Z2626⟩,⟨Z3651,(R Z7118 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z921,(R (R Z4940 u26 26) u90 90),Z921,Z921⟩,⟨(R u38 Z1877 38),(R Z5513 u109 109),(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6452,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,⟨Z3862,(R Z7251 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z247,(R Z4223 u109 109),(R Z7485 u80 80),Z247⟩,⟨(R u120 Z1217 120),(R Z5115 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u43 Z2207 43),Z5781,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨(R u126 Z3206 126),Z6905,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z473,Z4508,(R Z7693 u28 28),Z473⟩,⟨Z1475,Z5275,Z1475,Z1475⟩,⟨(R u43 Z2407 43),(R Z6092 u111 111),(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3471,Z7026,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z742 71),(R Z4800 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1677 1),(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u116 Z2695 116),(R (R Z6310 u28 28) u80 80),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3712,(R Z7152 u99 99),Z3712,Z3712⟩⟩,⟨⟨(R u4 Z982 4),(R Z4987 u117 117),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u38 Z1936 38),(R Z5560 u109 109),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u57 Z2948 57),Z6516,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3884,(R Z7287 u111 111),Z3884,Z3884⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3911 u26 26) u90 90),(R (R Z7297 u28 28) u80 80),(R u1 Z6 1)⟩,⟨(R Z1044 u23 23),Z4995,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1977,Z5567,Z1977,Z1977⟩,⟨(R u121 Z2955 121),(R Z6536 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z287,(R Z4240 u117 117),(R Z7502 u28 28),Z287⟩,⟨(R Z1229 u84 84),(R Z5128 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2242,(R Z5818 u109 109),Z2242,Z2242⟩,⟨Z3211,Z6913,Z3211,Z3211⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4564,Z7708,(R (R Z490 u76 76) u90 90)⟩,⟨Z1487,(R (R Z5288 u109 109) u117 117),Z1487,Z1487⟩,⟨(R Z2425 u15 15),Z6107,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3498,Z7042,Z3498,Z3498⟩⟩,⟨⟨Z771,(R (R Z4822 u76 76) u117 117),Z771,Z771⟩,⟨(R u65 Z1695 65),(R (R (R Z5399 u26 26) u90 90) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R (R Z6321 u80 80) u99 99),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3722,(R Z7160 u111 111),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4011 u76 76),(R Z7353 u28 28),(R u65 Z28 65)⟩,⟨Z1086,(R Z5034 u109 109),Z1086,Z1086⟩,⟨(R u38 Z2041 38),(R Z5613 u117 117),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z3018,Z6600,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4284 u26 26) u90 90) u109 109),(R Z7546 u99 99),(R u71 Z326 71)⟩,⟨Z1361,(R Z5176 u84 84),Z1361,Z1361⟩,⟨Z2259,Z5845,Z2259,Z2259⟩,⟨Z3320,(R Z6934 u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u4 Z555 4),Z4651,(R (R Z7748 u28 28) u99 99),(R u4 Z555 4)⟩,⟨Z1557,(R (R (R Z5319 u26 26) u90 90) u109 109),Z1557,Z1557⟩,⟨(R (R Z2506 u80 80) u128 128),Z6154,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3546,Z7063,Z3546,Z3546⟩⟩,⟨⟨(R u1 Z830 1),(R Z4867 u76 76),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1761 u102 102),Z5430,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u62 Z2777 62),(R Z6364 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3778,(R Z7197 u80 80),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4064,(R (R Z7420 u80 80) u111 111),(R u65 Z66 65)⟩,⟨Z1119,(R (R Z5065 u84 84) u109 109),Z1119,Z1119⟩,⟨(R u121 Z2119 121),Z5666,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3059 121),Z6672,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4311 u26 26) u90 90),(R Z7591 u28 28),(R u7 Z343 7)⟩,⟨Z1381,(R (R Z5203 u26 26) u90 90),Z1381,Z1381⟩,⟨Z2304,Z5918,Z2304,Z2304⟩,⟨Z3359,Z6973,Z3359,Z3359⟩⟩,⟨⟨Z646,(R Z4745 u76 76),(R Z7778 u99 99),Z646⟩,⟨Z1592,(R (R Z5340 u26 26) u90 90),Z1592,Z1592⟩,⟨(R Z2583 u52 52),Z6204,(R Z2583 u52 52),(R Z2583 u52 52)⟩,⟨Z3613,Z7087,Z3613,Z3613⟩⟩,⟨⟨(R Z889 u26 26),(R Z4908 u84 84),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u4 Z1833 4),(R Z5486 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 Z2856 120),(R Z6412 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3833,(R Z7228 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R Z4163 u84 84),(R (R Z7461 u80 80) u99 99),(R u4 (R Z164 u3 3) 4)⟩,⟨(R u71 Z1174 71),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2183,Z5700,Z2183,Z2183⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6890,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4418,(R Z7648 u28 28),(R u65 Z424 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5241,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6056,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3422,(R Z6997 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z685,(R (R (R Z4786 u26 26) u76 76) u90 90),(R (R Z7820 u99 99) u111 111),Z685⟩,⟨Z1633,(R (R Z5362 u26 26) u90 90),Z1633,Z1633⟩,⟨(R Z2634 u52 52),Z6264,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3666,(R Z7128 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R (R Z4947 u26 26) u90 90),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R (R Z1919 u102 102) u109 109),Z5522,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u57 Z2935 57),Z6472,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3873,(R Z7265 u99 99),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3978 u76 76) u84 84),(R Z7302 u80 80),(R u1 Z16 1)⟩,⟨Z1051,Z5000,Z1051,Z1051⟩,⟨(R u7 Z1987 7),(R Z5573 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2959 121),(R Z6552 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4256 u26 26) u90 90),(R Z7515 u99 99),(R Z296 u102 102)⟩,⟨(R u121 Z1276 121),(R Z5136 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u43 Z2246 43),(R Z5823 u109 109),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3231,Z6921,Z3231,Z3231⟩⟩,⟨⟨(R u43 Z497 43),Z4587,(R Z7727 u111 111),(R u43 Z497 43)⟩,⟨Z1497,(R Z5299 u117 117),Z1497,Z1497⟩,⟨Z2459,Z6116,Z2459,Z2459⟩,⟨Z3505,(R Z7046 u99 99),Z3505,Z3505⟩⟩,⟨⟨(R Z779 u15 15),(R Z4836 u76 76),(R Z779 u15 15),(R Z779 u15 15)⟩,⟨Z1712,(R (R (R Z5404 u26 26) u90 90) u117 117),Z1712,Z1712⟩,⟨Z2722,(R Z6332 u80 80),Z2722,Z2722⟩,⟨Z3738,Z7175,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4024 u76 76),(R Z7358 u28 28),(R u65 Z32 65)⟩,⟨(R Z1101 u30 30),(R Z5038 u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u120 Z2073 120),(R (R Z5628 u109 109) u117 117),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z3022 57),Z6614,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4291 u26 26) u90 90),Z7557,(R u71 Z330 71)⟩,⟨(R Z1365 u28 28),(R Z5186 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2279,Z5852,Z2279,Z2279⟩,⟨Z3324,(R (R Z6939 u80 80) u99 99),Z3324,Z3324⟩⟩,⟨⟨Z599,Z4672,(R (R Z7753 u28 28) u99 99),Z599⟩,⟨(R (R Z1577 u15 15) u23 23),(R (R (R Z5323 u26 26) u90 90) u117 117),(R (R Z1577 u15 15) u23 23),(R (R Z1577 u15 15) u23 23)⟩,⟨(R u57 Z2521 57),Z6172,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3572,(R Z7069 u80 80),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z847 65),(R Z4884 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1768,Z5441,Z1768,Z1768⟩,⟨(R u62 Z2790 62),Z6380,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3784,Z7204,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4096,(R (R Z7434 u28 28) u80 80),(R u65 Z70 65)⟩,⟨Z1125,(R Z5071 u84 84),Z1125,Z1125⟩,⟨Z2159,(R Z5680 u109 109),Z2159,Z2159⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6680 u111 111),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),Z4332,(R Z7596 u28 28),(R u71 Z370 71)⟩,⟨Z1387,Z5212,Z1387,Z1387⟩,⟨Z2316,Z5934,Z2316,Z2316⟩,⟨Z3376,Z6978,Z3376,Z3376⟩⟩,⟨⟨(R Z651 u109 109),(R Z4750 u76 76),(R Z7797 u99 99),(R Z651 u109 109)⟩,⟨Z1598,(R (R Z5346 u26 26) u90 90),Z1598,Z1598⟩,⟨(R u116 Z2589 116),Z6216,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3618,Z7096,Z3618,Z3618⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4920 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u116 Z1856 116),Z5492,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R Z2877 u117 117),Z6428,(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3840,Z7240,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4182 u84 84),(R (R Z7469 u80 80) u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1194,(R (R Z5094 u84 84) u109 109),Z1194,Z1194⟩,⟨Z2188,Z5707,Z2188,Z2188⟩,⟨(R u62 Z3191 62),(R Z6894 u99 99),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4462,(R Z7668 u99 99),(R u65 Z431 65)⟩,⟨Z1459,Z5248,Z1459,Z1459⟩,⟨(R u126 Z2390 126),Z6072,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3443,Z7011,Z3443,Z3443⟩⟩,⟨⟨Z696,(R (R (R Z4792 u26 26) u76 76) u90 90),(R Z7829 u99 99),Z696⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5377 u26 26) u90 90),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u116 Z2640 116),(R Z6284 u111 111),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3677,(R Z7133 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R Z966 u84 84),Z4954,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 Z1925 38),Z5530,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u57 Z2940 57),Z6492,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3877,Z7271,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3984 u76 76),(R Z7310 u28 28),(R u65 Z20 65)⟩,⟨(R Z1073 u117 117),Z5016,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1995 7),Z5588,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),(R Z6568 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R (R u7 (R Z317 u3 3) 7) u15 15) u23 23),(R (R Z4262 u26 26) u90 90),(R (R Z7524 u28 28) u99 99),(R (R (R u7 (R Z317 u3 3) 7) u15 15) u23 23)⟩,⟨(R Z1282 u90 90),(R Z5155 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u43 Z2250 43),(R Z5830 u109 109),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3255,(R Z6925 u99 99),Z3255,Z3255⟩⟩,⟨⟨(R Z540 u76 76),(R Z4630 u109 109),(R Z7737 u28 28),(R Z540 u76 76)⟩,⟨(R u126 Z1535 126),Z5306,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2477 u64 64),(R Z6130 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3519,Z7054,Z3519,Z3519⟩⟩,⟨⟨Z784,(R Z4842 u76 76),Z784,Z784⟩,⟨Z1726,(R (R Z5410 u26 26) u90 90),Z1726,Z1726⟩,⟨Z2732,(R Z6348 u80 80),Z2732,Z2732⟩,⟨Z3756,(R Z7188 u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4046 u76 76),(R Z7400 u80 80),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1106,(R Z5043 u117 117),Z1106,Z1106⟩,⟨Z2083,Z5636,Z2083,Z2083⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z6634 u99 99),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨Z334,(R (R Z4296 u26 26) u90 90),Z7570,Z334⟩,⟨Z1370,(R (R Z5193 u26 26) u90 90),Z1370,Z1370⟩,⟨(R Z2289 u107 107),Z5862,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3337,(R Z6949 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z618,Z4707,(R Z7759 u28 28),Z618⟩,⟨Z1583,(R (R Z5328 u26 26) u90 90),Z1583,Z1583⟩,⟨(R u121 Z2542 121),Z6180,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3591,(R Z7074 u80 80),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4894 u76 76) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1788 u3 3),Z5452,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u126 Z2816 126),(R Z6392 u111 111),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3801,Z7211,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4124 u84 84),(R (R Z7445 u28 28) u80 80),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2166,(R Z5686 u109 109),Z2166,Z2166⟩,⟨(R u116 Z3106 116),Z6700,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4371,Z7608,(R u1 Z392 1)⟩,⟨Z1391,Z5223,Z1391,Z1391⟩,⟨Z2348,Z6030,Z2348,Z2348⟩,⟨Z3385,(R Z6985 u99 99),Z3385,Z3385⟩⟩,⟨⟨Z656,(R (R Z4761 u76 76) u84 84),(R Z7802 u99 99),Z656⟩,⟨Z1603,(R (R Z5351 u26 26) u90 90),Z1603,Z1603⟩,⟨(R u116 Z2602 116),Z6232,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3633,Z7103,Z3633,Z3633⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z4937 u26 26) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1871,Z5501,Z1871,Z1871⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6438 u111 111),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,⟨Z3859,(R Z7248 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4192 u26 26) u90 90),(R Z7475 u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1207 u23 23) u56 56),(R (R Z5107 u84 84) u109 109),(R (R Z1207 u23 23) u56 56),(R (R Z1207 u23 23) u56 56)⟩,⟨(R u43 Z2200 43),(R Z5767 u109 109),(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨(R u126 Z3199 126),(R Z6898 u111 111),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z462,Z4486,(R Z7689 u28 28),Z462⟩,⟨(R Z1470 u30 30),Z5257,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2403,(R Z6076 u99 99),Z2403,Z2403⟩,⟨Z3451,(R (R Z7019 u99 99) u111 111),Z3451,Z3451⟩⟩,⟨⟨(R Z702 u80 80),(R (R (R Z4797 u26 26) u76 76) u90 90),(R Z7847 u111 111),(R Z702 u80 80)⟩,⟨Z1659,(R (R (R Z5390 u26 26) u90 90) u109 109),Z1659,Z1659⟩,⟨(R Z2665 u99 99),(R Z6300 u80 80),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3707,(R Z7145 u99 99),Z3707,Z3707⟩⟩,⟨⟨Z971,Z4979,Z971,Z971⟩,⟨(R u38 Z1930 38),Z5546,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u57 Z2945 57),(R Z6508 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3881,(R Z7277 u99 99),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3998 u76 76),Z7332,(R u65 Z24 65)⟩,⟨Z1077,(R Z5029 u109 109),Z1077,Z1077⟩,⟨(R u71 Z2013 71),Z5593,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6584,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4274 u26 26) u90 90),(R (R Z7528 u28 28) u111 111),(R u71 Z321 71)⟩,⟨Z1355,(R (R Z5170 u84 84) u109 109),Z1355,Z1355⟩,⟨Z2254,(R Z5837 u109 109),Z2254,Z2254⟩,⟨(R (R Z3261 u111 111) u128 128),(R Z6929 u111 111),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4644 u109 109),(R Z7742 u28 28),(R Z545 u107 107)⟩,⟨(R u126 Z1546 126),(R (R Z5313 u26 26) u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2501 u111 111) u128 128),(R Z6142 u99 99),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3525,Z7059,Z3525,Z3525⟩⟩,⟨⟨(R u1 Z823 1),(R Z4861 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1752,(R (R Z5417 u26 26) u90 90),Z1752,Z1752⟩,⟨Z2741,Z6358,Z2741,Z2741⟩,⟨Z3762,(R (R Z7192 u28 28) u80 80),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4056,(R Z7412 u80 80),(R u1 Z40 1)⟩,⟨Z1113,(R Z5053 u117 117),Z1113,Z1113⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z5648 u117 117),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u121 Z3046 121),(R (R Z6644 u99 99) u111 111),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R (R Z4306 u26 26) u90 90),Z7584,(R u7 (R u4 Z339 4) 7)⟩,⟨Z1375,(R (R Z5198 u26 26) u90 90),Z1375,Z1375⟩,⟨(R (R Z2293 u76 76) u107 107),Z5886,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3352,(R Z6961 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z625 u15 15),(R (R (R Z4735 u26 26) u76 76) u90 90),(R (R Z7767 u28 28) u111 111),(R Z625 u15 15)⟩,⟨Z1588,(R (R Z5335 u26 26) u90 90),Z1588,Z1588⟩,⟨Z2560,(R Z6194 u28 28),Z2560,Z2560⟩,⟨Z3608,(R (R Z7079 u80 80) u111 111),Z3608,Z3608⟩⟩,⟨⟨Z871,(R (R Z4900 u76 76) u117 117),Z871,Z871⟩,⟨(R u4 Z1822 4),(R Z5469 u117 117),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2839,Z6408,Z2839,Z2839⟩,⟨Z3823,Z7221,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),(R Z4136 u84 84),(R (R Z7449 u28 28) u80 80),(R u4 Z160 4)⟩,⟨(R u71 Z1167 71),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2173,Z5691,Z2173,Z2173⟩,⟨Z3124,(R Z6886 u80 80),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z415 65),Z4402,(R Z7627 u111 111),(R u65 Z415 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5231 u117 117),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2358 62),Z6040,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3412,(R Z6993 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R Z676 u30 30),(R Z4779 u76 76),(R Z7812 u111 111),(R Z676 u30 30)⟩,⟨Z1614,(R (R Z5357 u26 26) u90 90),Z1614,Z1614⟩,⟨Z2629,Z6248,Z2629,Z2629⟩,⟨Z3653,Z7119,Z3653,Z3653⟩⟩,⟨⟨Z926,(R (R Z4942 u26 26) u90 90),Z926,Z926⟩,⟨(R u38 Z1879 38),Z5514,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z6456 u28 28),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,⟨Z3863,(R Z7252 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z261,(R Z4224 u109 109),Z7489,Z261⟩,⟨Z1222,(R (R Z5119 u84 84) u109 109),Z1222,Z1222⟩,⟨(R u43 Z2208 43),(R Z5784 u117 117),(R u43 Z2208 43),(R u43 Z2208 43)⟩,⟨(R u126 Z3207 126),Z6909,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z484,Z4510,(R (R Z7694 u28 28) u111 111),Z484⟩,⟨Z1476,Z5276,Z1476,Z1476⟩,⟨(R u43 Z2412 43),Z6100,(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3472,(R Z7035 u111 111),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z745 71),(R Z4803 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1678 1),(R (R (R Z5395 u26 26) u90 90) u109 109),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R (R Z6311 u28 28) u80 80),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3713,(R Z7153 u99 99),Z3713,Z3713⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z4989,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u38 Z1937 38),(R Z5561 u109 109),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u121 Z2949 121),Z6518,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3885,Z7289,Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3947,(R Z7298 u80 80),(R u1 Z7 1)⟩,⟨(R Z1046 u23 23),Z4996,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u7 Z1981 7),(R Z5568 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),(R (R Z6542 u28 28) u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z290,Z4248,(R Z7505 u99 99),Z290⟩,⟨Z1235,(R (R Z5130 u84 84) u109 109),Z1235,Z1235⟩,⟨(R u43 Z2243 43),(R (R Z5819 u109 109) u117 117),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3228,Z6918,Z3228,Z3228⟩⟩,⟨⟨(R Z491 u90 90),Z4567,(R Z7712 u99 99),(R Z491 u90 90)⟩,⟨Z1490,(R Z5290 u109 109),Z1490,Z1490⟩,⟨Z2454,Z6108,Z2454,Z2454⟩,⟨Z3500,(R Z7043 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z773,(R Z4825 u76 76),Z773,Z773⟩,⟨(R u65 Z1703 65),(R (R Z5401 u26 26) u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2706 116),(R (R Z6322 u80 80) u99 99),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3733,Z7163,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4012 u76 76),(R Z7354 u28 28),(R u65 Z29 65)⟩,⟨Z1088,(R Z5035 u109 109),Z1088,Z1088⟩,⟨(R Z2055 u56 56),Z5615,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3019 57),(R Z6602 u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4286 u26 26) u90 90),(R Z7547 u99 99),(R u71 Z327 71)⟩,⟨(R Z1362 u28 28),(R Z5177 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2260,Z5846,Z2260,Z2260⟩,⟨Z3321,(R (R Z6936 u28 28) u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u4 Z557 4),(R Z4659 u117 117),(R (R Z7749 u28 28) u99 99),(R u4 Z557 4)⟩,⟨Z1560,(R (R Z5320 u26 26) u90 90),Z1560,Z1560⟩,⟨(R u57 Z2509 57),Z6155,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3547,Z7064,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4876 u76 76) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1762,Z5431,Z1762,Z1762⟩,⟨(R u62 (R u38 Z2780 38) 62),Z6368,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨Z3780,(R Z7198 u80 80),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4084,(R (R Z7424 u28 28) u80 80),(R u65 Z67 65)⟩,⟨Z1121,(R Z5066 u84 84),Z1121,Z1121⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z5668 u117 117),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R Z3069 u107 107),Z6674,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u7 Z344 7),Z4316,(R Z7592 u28 28),(R u7 Z344 7)⟩,⟨Z1384,(R (R (R Z5204 u26 26) u90 90) u117 117),Z1384,Z1384⟩,⟨Z2308,Z5922,Z2308,Z2308⟩,⟨Z3372,(R Z6975 u99 99),Z3372,Z3372⟩⟩,⟨⟨(R Z647 u109 109),(R Z4746 u76 76),Z7783,(R Z647 u109 109)⟩,⟨Z1594,(R (R Z5342 u26 26) u90 90),Z1594,Z1594⟩,⟨(R Z2584 u52 52),(R Z6206 u99 99),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3614,(R Z7088 u99 99),Z3614,Z3614⟩⟩,⟨⟨Z897,(R Z4909 u84 84),Z897,Z897⟩,⟨(R u4 Z1836 4),(R Z5487 u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 Z2857 120),Z6416,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3835,(R Z7231 u99 99),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),(R Z4170 u84 84),(R Z7464 u80 80),(R u4 (R Z166 u3 3) 4)⟩,⟨(R u71 Z1175 71),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2185,Z5701,Z2185,Z2185⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6891 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4420,Z7656,(R u65 Z427 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5242,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2367 62),Z6060,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3425,(R Z7002 u99 99),Z3425,Z3425⟩⟩,⟨⟨Z686,(R (R (R Z4787 u26 26) u76 76) u90 90),(R Z7822 u99 99),Z686⟩,⟨Z1637,(R (R (R Z5374 u26 26) u90 90) u109 109),Z1637,Z1637⟩,⟨(R Z2635 u52 52),(R Z6268 u99 99),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3670,(R Z7129 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z954,(R (R (R Z4948 u26 26) u90 90) u117 117),Z954,Z954⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R Z5524 u109 109),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u57 Z2936 57),Z6476,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3874,Z7267,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3979 u76 76) u84 84),(R Z7303 u80 80),(R u1 Z17 1)⟩,⟨Z1054,Z5001,Z1054,Z1054⟩,⟨(R u7 Z1990 7),Z5580,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2960 121),(R Z6554 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4258 u26 26) u90 90),Z7518,(R Z297 u102 102)⟩,⟨(R u121 Z1277 121),(R Z5150 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u43 Z2247 43),(R (R Z5824 u109 109) u117 117),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3232 u64 64),(R Z6922 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u43 Z503 43),(R Z4623 u109 109),(R Z7733 u28 28),(R u43 Z503 43)⟩,⟨Z1498,Z5301,Z1498,Z1498⟩,⟨Z2461,Z6120,Z2461,Z2461⟩,⟨Z3506,Z7048,Z3506,Z3506⟩⟩,⟨⟨(R Z780 u15 15),(R Z4837 u76 76),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u38 Z1713 38),(R (R Z5406 u26 26) u90 90),(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨Z2723,(R Z6334 u80 80),Z2723,Z2723⟩,⟨Z3739,Z7176,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4030 u76 76),(R (R Z7359 u28 28) u111 111),(R u65 Z33 65)⟩,⟨(R Z1102 u30 30),Z5040,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u120 Z2075 120),(R Z5631 u109 109),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u57 Z3029 57),(R Z6620 u111 111),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4292 u26 26) u90 90),(R Z7561 u111 111),(R u71 Z331 71)⟩,⟨(R Z1366 u28 28),(R (R Z5188 u84 84) u117 117),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2280,Z5856,Z2280,Z2280⟩,⟨Z3326,(R Z6940 u80 80),Z3326,Z3326⟩⟩,⟨⟨Z605,(R Z4679 u117 117),(R Z7754 u28 28),Z605⟩,⟨(R (R Z1578 u15 15) u23 23),(R (R Z5325 u26 26) u90 90),(R (R Z1578 u15 15) u23 23),(R (R Z1578 u15 15) u23 23)⟩,⟨(R u57 Z2524 57),(R Z6173 u80 80),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3574,(R Z7071 u80 80),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4885 u76 76) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u43 Z1770 43),Z5442,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6384,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,⟨Z3786,(R Z7205 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4108 u117 117),(R (R Z7437 u80 80) u99 99),(R u65 Z71 65)⟩,⟨Z1126,(R Z5072 u84 84),Z1126,Z1126⟩,⟨Z2161,(R Z5681 u109 109),Z2161,Z2161⟩,⟨(R (R Z3094 u28 28) u64 64),Z6688,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R Z4340 u109 109),Z7601,(R (R Z386 u68 68) u80 80)⟩,⟨Z1388,Z5216,Z1388,Z1388⟩,⟨Z2318,(R Z5942 u111 111),Z2318,Z2318⟩,⟨Z3378,(R Z6979 u111 111),Z3378,Z3378⟩⟩,⟨⟨Z652,(R (R Z4751 u76 76) u84 84),(R Z7798 u99 99),Z652⟩,⟨Z1600,(R (R Z5347 u26 26) u90 90),Z1600,Z1600⟩,⟨(R u116 Z2590 116),Z6218,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3619,(R Z7097 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4921 u26 26) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u116 Z1858 116),Z5493,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6432,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,⟨Z3841,(R Z7241 u99 99),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4184 u84 84),(R (R Z7470 u80 80) u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1203 u23 23),(R Z5097 u84 84),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R u43 Z2194 43),(R Z5761 u109 109),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6895,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z440,Z4466,Z7674,Z440⟩,⟨Z1461,Z5251,Z1461,Z1461⟩,⟨(R u126 Z2393 126),(R Z6073 u99 99),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3445,(R Z7016 u99 99),Z3445,Z3445⟩⟩,⟨⟨(R Z699 u80 80),(R (R (R Z4793 u26 26) u76 76) u90 90),(R (R Z7831 u99 99) u111 111),(R Z699 u80 80)⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R (R Z5378 u26 26) u90 90) u117 117),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u116 Z2643 116),Z6292,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3689,(R (R Z7134 u28 28) u111 111),Z3689,Z3689⟩⟩,⟨⟨(R Z967 u84 84),Z4961,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u38 Z1926 38),Z5531,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u57 Z2941 57),(R Z6496 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3878,(R Z7273 u99 99),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3986 u26 26) u76 76) u90 90),Z7316,(R u65 Z21 65)⟩,⟨(R Z1074 u117 117),(R Z5017 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1996 7),(R Z5590 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2964 121),Z6572,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4263 u26 26) u90 90),(R Z7525 u28 28),(R u71 Z318 71)⟩,⟨Z1341,(R Z5156 u84 84),Z1341,Z1341⟩,⟨(R u43 Z2251 43),(R Z5831 u109 109),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R Z3258 u111 111) u128 128),Z6926,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4634 u109 109) u117 117),(R (R Z7738 u28 28) u111 111),(R (R Z541 u76 76) u107 107)⟩,⟨(R u126 Z1536 126),(R Z5308 u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2479 u64 64),(R Z6132 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3521,Z7055,Z3521,Z3521⟩⟩,⟨⟨Z811,(R Z4843 u76 76),Z811,Z811⟩,⟨(R u38 Z1729 38),(R (R Z5411 u26 26) u90 90),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2735,Z6350,Z2735,Z2735⟩,⟨Z3758,(R Z7189 u80 80),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4048 u76 76),(R (R Z7401 u28 28) u80 80),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1107,Z5046,Z1107,Z1107⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z5639 u117 117),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u57 Z3033 57),(R Z6636 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R (R (R Z4298 u26 26) u90 90) u117 117),Z7574,(R u7 (R u4 Z335 4) 7)⟩,⟨Z1372,(R (R Z5194 u26 26) u90 90),Z1372,Z1372⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z5865 u117 117),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3339,(R Z6952 u99 99),Z3339,Z3339⟩⟩,⟨⟨(R Z620 u15 15),(R Z4716 u117 117),(R (R Z7760 u28 28) u111 111),(R Z620 u15 15)⟩,⟨Z1584,(R (R (R Z5332 u26 26) u90 90) u109 109),Z1584,Z1584⟩,⟨(R u121 Z2547 121),Z6184,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3593,(R (R Z7075 u80 80) u99 99),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z856 65),(R Z4896 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1818,Z5466,Z1818,Z1818⟩,⟨Z2825,Z6400,Z2825,Z2825⟩,⟨Z3803,Z7216,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z4126 u26 26) u84 84) u90 90),(R (R (R Z7446 u28 28) u80 80) u99 99),(R u4 Z155 4)⟩,⟨(R u71 Z1161 71),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2167,Z5687,Z2167,Z2167⟩,⟨Z3107,(R Z6708 u111 111),Z3107,Z3107⟩⟩,⟨⟨(R u1 Z398 1),(R Z4390 u109 109),(R Z7613 u99 99),(R u1 Z398 1)⟩,⟨Z1392,(R Z5227 u109 109),Z1392,Z1392⟩,⟨(R u62 Z2351 62),Z6031,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3386,Z6986,Z3386,Z3386⟩⟩,⟨⟨Z657,(R (R Z4766 u76 76) u84 84),Z7808,Z657⟩,⟨Z1604,(R (R Z5353 u26 26) u90 90),Z1604,Z1604⟩,⟨Z2611,(R Z6236 u80 80),Z2611,Z2611⟩,⟨Z3645,(R Z7104 u111 111),Z3645,Z3645⟩⟩,⟨⟨Z917,(R (R Z4938 u26 26) u90 90),Z917,Z917⟩,⟨(R u38 Z1873 38),Z5502,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6440 u111 111),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨Z3860,(R Z7249 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4200,(R Z7479 u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1210,(R (R Z5111 u84 84) u117 117),Z1210,Z1210⟩,⟨(R u43 Z2204 43),Z5772,(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨(R u126 Z3204 126),Z6900,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z464 u26 26),Z4494,(R (R Z7690 u28 28) u99 99),(R Z464 u26 26)⟩,⟨(R Z1471 u30 30),(R Z5269 u109 109),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2404,Z6080,Z2404,Z2404⟩,⟨Z3469,Z7022,Z3469,Z3469⟩⟩,⟨⟨Z703,(R (R (R Z4798 u26 26) u76 76) u90 90),(R Z7850 u111 111),Z703⟩,⟨(R u1 Z1663 1),(R (R (R Z5391 u26 26) u90 90) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6304 u80 80),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3708,Z7148,Z3708,Z3708⟩⟩,⟨⟨(R u4 Z973 4),Z4984,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u38 Z1931 38),Z5549,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u57 Z2946 57),Z6512,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3882,Z7279,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4002 u76 76),(R Z7333 u28 28),(R u65 Z25 65)⟩,⟨Z1079,(R Z5030 u109 109),Z1079,Z1079⟩,⟨(R u71 Z2019 71),(R Z5594 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6586,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4275 u26 26) u90 90),(R Z7530 u28 28),(R u71 Z322 71)⟩,⟨Z1358,(R (R Z5171 u84 84) u109 109),Z1358,Z1358⟩,⟨Z2255,Z5838,Z2255,Z2255⟩,⟨Z3317,Z6931,Z3317,Z3317⟩⟩,⟨⟨Z547,(R Z4646 u109 109),(R Z7743 u28 28),Z547⟩,⟨(R Z1547 u90 90),(R (R Z5314 u26 26) u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R (R Z2503 u80 80) u111 111) u128 128),(R Z6144 u99 99),(R (R (R Z2503 u80 80) u111 111) u128 128),(R (R (R Z2503 u80 80) u111 111) u128 128)⟩,⟨Z3528,Z7060,Z3528,Z3528⟩⟩,⟨⟨(R u1 Z825 1),(R Z4863 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1758,(R Z5423 u109 109),Z1758,Z1758⟩,⟨Z2744,Z6360,Z2744,Z2744⟩,⟨Z3763,(R Z7194 u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4058 u26 26) u90 90),(R (R Z7413 u28 28) u80 80),(R u1 Z41 1)⟩,⟨Z1114,Z5056,Z1114,Z1114⟩,⟨(R u57 (R u43 Z2097 43) 57),(R Z5649 u117 117),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨(R u121 Z3048 121),(R Z6652 u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R Z4307 u26 26) u90 90),(R Z7588 u28 28),(R u7 (R u4 Z340 4) 7)⟩,⟨Z1376,(R (R (R Z5200 u26 26) u90 90) u109 109),Z1376,Z1376⟩,⟨(R Z2294 u76 76),Z5890,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3353,(R Z6964 u99 99),Z3353,Z3353⟩⟩,⟨⟨Z628,(R Z4736 u76 76),(R Z7769 u99 99),Z628⟩,⟨Z1589,(R (R (R Z5336 u26 26) u90 90) u117 117),Z1589,Z1589⟩,⟨Z2570,(R Z6196 u28 28),Z2570,Z2570⟩,⟨Z3609,Z7082,Z3609,Z3609⟩⟩,⟨⟨Z877,(R Z4903 u76 76),Z877,Z877⟩,⟨(R u4 Z1825 4),Z5471,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2842,(R Z6409 u28 28),Z2842,Z2842⟩,⟨Z3824,Z7222,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),(R Z4138 u84 84),(R (R (R Z7450 u28 28) u80 80) u111 111),(R u4 Z161 4)⟩,⟨(R u71 Z1169 71),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2175,Z5692,Z2175,Z2175⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6887,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4404,(R Z7633 u28 28),(R u65 Z418 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5234,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 Z2360 62),(R Z6044 u80 80),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3413,(R (R Z6994 u28 28) u99 99),Z3413,Z3413⟩⟩,⟨⟨(R Z677 u30 30),(R Z4782 u76 76),Z7814,(R Z677 u30 30)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5358 u26 26) u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2631,Z6252,Z2631,Z2631⟩,⟨Z3656,(R Z7121 u99 99),Z3656,Z3656⟩⟩,⟨⟨(R (R Z938 u3 3) u23 23),(R (R (R Z4944 u26 26) u90 90) u109 109),(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,⟨Z1883,Z5516,Z1883,Z1883⟩,⟨(R u120 Z2920 120),Z6460,(R u120 Z2920 120),(R u120 Z2920 120)⟩,⟨Z3864,(R Z7253 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z264,Z4226,(R Z7491 u28 28),Z264⟩,⟨(R u120 Z1223 120),(R Z5120 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u43 Z2210 43),(R Z5785 u117 117),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u126 Z3208 126),(R Z6910 u99 99),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4558 u109 109),(R Z7696 u28 28),(R (R Z487 u76 76) u90 90)⟩,⟨Z1481,(R Z5285 u109 109),Z1481,Z1481⟩,⟨(R u43 Z2413 43),Z6102,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3473,Z7037,Z3473,Z3473⟩⟩,⟨⟨(R u71 Z748 71),(R Z4812 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1680,(R (R (R Z5396 u26 26) u90 90) u109 109),Z1680,Z1680⟩,⟨(R u120 (R u116 Z2698 116) 120),(R (R Z6312 u28 28) u80 80),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3716,(R Z7154 u99 99),Z3716,Z3716⟩⟩,⟨⟨Z1023,Z4990,Z1023,Z1023⟩,⟨(R u38 Z1945 38),(R (R Z5562 u109 109) u117 117),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u121 Z2951 121),(R Z6522 u111 111),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3886,(R Z7293 u80 80),Z3886,Z3886⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38421 ok38421)
