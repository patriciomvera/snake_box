import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s34185 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116557561544788) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 8265123228703135580212) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 1103486372243030036) (lf 1663051) (lf 1663051)) (node (lf 2023655) (lf 7453223277486374420500) (lf 2023655) (lf 2023655))) (node (node (lf 900799099506311300) (lf 109963242799128) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819226791) (lf 8265123235300205346880) (lf 12819226791) (lf 12819226791)) (node (lf 48933972369429) (lf 1130507971080994852) (lf 48933972369429) (lf 48933972369429)) (node (lf 3244315) (lf 972881979022753824) (lf 3244315) (lf 3244315))) (node (node (lf 3422724115) (lf 85769020866588) (lf 3422724115) (lf 3422724115)) (node (lf 855785096216887446) (lf 1035940071595622476) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 6376054863) (lf 134706147934278) (lf 6376054863) (lf 6376054863)) (node (lf 102263909990424) (lf 999906881764573252) (lf 102263909990424) (lf 102263909990424))) (node (node (lf 18143888187405) (lf 1080976068271767596) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033746499) (lf 1080987063388291168) (lf 5033746499) (lf 5033746499)) (node (lf 1621361844068098150) (lf 828743704692031500) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 1026919680415924276))) (node (node (node (lf 1597573) (lf 119853881704459) (lf 1597573) (lf 1597573)) (node (lf 12416589989) (lf 9150666023434607001652) (lf 12416589989) (lf 12416589989)) (node (lf 981897982089117834) (lf 1130496975025029142) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007277) (lf 8191246162823429537812) (lf 2007277) (lf 2007277))) (node (node (lf 702640716170477700) (lf 1116998268757737496) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12953460881) (lf 1008922878186094676) (lf 12953460881) (lf 12953460881)) (node (lf 52232775720983) (lf 1130525563401519142) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195179) (lf 1071964474460110884) (lf 3195179) (lf 3195179))) (node (node (lf 83417800140907063963435012) (lf 954873082634993692) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1531963) (lf 8412724220483030745172) (lf 1531963) (lf 1531963)) (node (lf 53332622901280) (lf 6493920521460625080328) (lf 53332622901280) (lf 53332622901280)) (node (lf 126453166161944) (lf 1071978770393186374) (lf 126453166161944) (lf 126453166161944))) (node (node (lf 2080595991) (lf 1035947767908483116) (lf 2080595991) (lf 2080595991)) (node (lf 11953940561512599404548) (lf 1103472077786349576) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 131957436039342) (lf 738667307118886924) (lf 131957436039342) (lf 131957436039342)) (lf 981886982677020730))) (node (node (node (lf 4630585349) (lf 125353654567012) (lf 4630585349) (lf 4630585349)) (node (lf 58827831894059) (lf 8855392020763685584954) (lf 58827831894059) (lf 58827831894059)) (node (lf 647243) (lf 137999849668634) (lf 647243) (lf 647243)) (node (lf 3293443) (lf 999900282413105174) (lf 3293443) (lf 3293443))) (node (node (lf 1187975) (lf 1026937269984591896) (lf 1187975) (lf 1187975)) (node (lf 1466531) (lf 1026943873765376096) (lf 1466531) (lf 1466531)) (node (lf 66526426865689) (lf 1130507971886301232) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260741) (lf 7969849215037097885734) (lf 3260741) (lf 3260741))) (node (node (lf 1237015) (lf 8412697168098940895260) (lf 1237015) (lf 1237015)) (node (lf 12953559221) (lf 119853881704534) (lf 12953559221) (lf 12953559221)) (node (lf 1035953273856082082) (lf 999873890375434248) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 1008892087766876188)) (node (node (lf 87046200935750735069642768) (lf 9150422829054728552500) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 117111747289221) (lf 137997836943368) (lf 117111747289221) (lf 117111747289221)) (node (lf 811059) (lf 882806691430170636) (lf 811059) (lf 811059)) (lf 1026926277485690944))) (node (node (node (lf 73735) (lf 109961631989784) (lf 73735) (lf 73735)) (node (lf 24741830492172) (lf 9150666026733141884986) (lf 24741830492172) (lf 24741830492172)) (node (lf 1513262256589733904) (lf 138000118136864) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 3211535) (lf 130853292556314) (lf 3211535) (lf 3211535))) (node (node (lf 2214731789) (lf 1117012562409111576) (lf 2214731789) (lf 2214731789)) (node (lf 9002857884217955877012) (lf 954875278302806092) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 50033349713947) (lf 16443179112) (lf 50033349713947) (lf 50033349713947)) (node (lf 3342673) (lf 8191264189316566958122) (lf 3342673) (lf 3342673))) (node (node (lf 48929945329673) (lf 1116991671687872556) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581121) (lf 8412724223781565628506) (lf 1581121) (lf 1581121)) (node (lf 531481937547378726) (lf 101164197412872) (lf 531481937547378726) (lf 531481937547378726)) (lf 119852807585799)) (node (node (lf 15235113123) (lf 9150503893848021368884) (lf 15235113123) (lf 15235113123)) (node (lf 127007083520195) (lf 1130514566540247052) (lf 127007083520195) (lf 127007083520195)) (node (lf 1859763) (lf 101165002080276) (lf 1859763) (lf 1859763)) (lf 13422878826)))) (node (node (node (node (lf 548869) (lf 119855827861590) (lf 548869) (lf 548869)) (node (lf 1324114368627269638) (lf 9150566944242804670516) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 58829979607107) (lf 134700107366420) (lf 58829979607107) (lf 58829979607107)) (node (lf 8121139304) (lf 7453250299084138692628) (lf 8121139304) (lf 8121139304))) (node (node (lf 614411) (lf 1026919677798285336) (lf 614411) (lf 614411)) (node (lf 35737416622125) (lf 1008911876761583680) (lf 35737416622125) (lf 35737416622125)) (node (lf 46734747664404) (lf 1130525563267301412) (lf 46734747664404) (lf 46734747664404)) (node (lf 3178785) (lf 130856782643232) (lf 3178785) (lf 3178785))) (node (node (lf 10134659219) (lf 8264952078723155656732) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974287171734) (lf 9150666036628746534988) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 123710025195679) (lf 138004682850378) (lf 123710025195679) (lf 123710025195679)) (node (lf 112159514787864) (lf 972888582535184458) (lf 112159514787864) (lf 112159514787864))) (node (node (lf 17594132365324) (lf 1026937269984591916) (lf 17594132365324) (lf 17594132365324)) (node (lf 15235326147) (lf 1117018059967381604) (lf 15235326147) (lf 15235326147)) (node (lf 7181451306) (lf 7453151215494289850380) (lf 7181451306) (lf 7181451306)) (lf 1080962874132037639))) (node (node (node (lf 1597575) (lf 1117012563684425818) (lf 1597575) (lf 1597575)) (node (lf 828759099600830600) (lf 8855301948771138011194) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 42336231399437) (lf 138001058545686) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986733119) (lf 101165136298006) (lf 7986733119) (lf 7986733119))) (node (node (lf 918820095354028164) (lf 123158724870168) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1080969475564880016) (lf 119860189937750) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 4353854988144777773126) (lf 1103478677137915946) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 3178801) (lf 7453250308979743342630) (lf 3178801) (lf 3178801))) (node (node (lf 117108525670547) (lf 8412634117704157593628) (lf 117108525670547) (lf 117108525670547)) (node (lf 34088820293658) (lf 1026937270387376212) (lf 34088820293658) (lf 34088820293658)) (node (lf 15101313240) (lf 6051207670890045292552) (lf 15101313240) (lf 15101313240)) (node (lf 136348502523928) (lf 1071978771601145944) (lf 136348502523928) (lf 136348502523928))) (node (node (lf 6375596055) (lf 123152416636972) (lf 6375596055) (lf 6375596055)) (node (lf 117111478853827) (lf 1103478674856214536) (lf 117111478853827) (lf 117111478853827)) (node (lf 7584161841) (lf 909804095509102604) (lf 7584161841) (lf 7584161841)) (lf 102261695397895))) (node (node (node (lf 4630683653) (lf 1117018061242564708) (lf 4630683653) (lf 4630683653)) (node (lf 102816082649251) (lf 1080966172667199546) (lf 102816082649251) (lf 102816082649251)) (node (lf 6375989323) (lf 138001460477978) (lf 6375989323) (lf 6375989323)) (node (lf 3211529) (lf 8191246163922941165590) (lf 3211529) (lf 3211529))) (node (node (lf 1302667) (lf 1117009263874179096) (lf 1302667) (lf 1302667)) (node (lf 1482805) (lf 125357748207716) (lf 1482805) (lf 1482805)) (node (lf 123709622493385) (lf 1103500667773452336) (lf 123709622493385) (lf 123709622493385)) (node (lf 3227975) (lf 792726999885283370) (lf 3227975) (lf 3227975))) (node (node (lf 10256777031044749778950) (lf 8412724189696705167388) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1564735) (lf 1035951066443415638) (lf 1564735) (lf 1564735)) (node (lf 57181383442500) (lf 828753600028393480) (lf 57181383442500) (lf 57181383442500)) (lf 1080949681804935196)) (node (node (lf 2617548835) (lf 954873084245606452) (lf 2617548835) (lf 2617548835)) (node (lf 7822338331541218279556) (lf 1130485979237498892) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2056437) (lf 101164465848332) (lf 2056437) (lf 2056437)) (lf 1116998268757737483))) (node (node (node (lf 1122439) (lf 1026906483658555416) (lf 1122439) (lf 1122439)) (node (lf 3288719399) (lf 918839884214009920) (lf 3288719399) (lf 3288719399)) (node (lf 1513271053890715664) (lf 16845832224) (lf 1513271053890715664) (lf 1513271053890715664)) (node (lf 3326223) (lf 12348882970) (lf 3326223) (lf 3326223))) (node (node (lf 3288473609) (lf 1117015860944044056) (lf 3288473609) (lf 3288473609)) (node (lf 12819308711) (lf 112157300277324) (lf 12819308711) (lf 12819308711)) (node (lf 122610245066955) (lf 1130512370872401982) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277151) (lf 101166881767472) (lf 3277151) (lf 3277151))) (node (node (lf 50031738724379) (lf 105560230330412) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738289045536) (lf 9150593986731289870426) (lf 35738289045536) (lf 35738289045536)) (node (lf 1108016365720846534) (lf 1071965572092706824) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 7113900043)) (node (node (lf 55528894275619) (lf 8412670159695316156468) (lf 55528894275619) (lf 55528894275619)) (node (lf 1035937878814244998) (lf 1103464382010146836) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2007269) (lf 738671705165398036) (lf 2007269) (lf 2007269)) (lf 981896878281670732)))) (node (node (node (node (lf 286739) (lf 7114244107) (lf 286739) (lf 286739)) (node (lf 1892519) (lf 9150593965840568942644) (lf 1892519) (lf 1892519)) (node (lf 113813212455107) (lf 134700240945174) (lf 113813212455107) (lf 113813212455107)) (node (lf 136905708437688) (lf 855785094202769428) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1155085) (lf 1116991671687872536) (lf 1155085) (lf 1155085)) (node (lf 62126769446929) (lf 9150620994035402981440) (lf 62126769446929) (lf 62126769446929)) (node (lf 117112149942421) (lf 1130500274633703462) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326241) (lf 765702103586127908) (lf 3326241) (lf 3326241))) (node (node (lf 14161207443) (lf 9150395794262824747036) (lf 14161207443) (lf 14161207443)) (node (lf 16711622837) (lf 1035944469373567060) (lf 16711622837) (lf 16711622837)) (node (lf 1008928926708908190) (lf 138003608305758) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 5771558923) (lf 130856380727384) (lf 5771558923) (lf 5771558923))) (node (node (lf 12617752716) (lf 119852807929900) (lf 12617752716) (lf 12617752716)) (node (lf 14161633475) (lf 1117024657037197418) (lf 14161633475) (lf 14161633475)) (node (lf 16175177933) (lf 1071938084570038284) (lf 16175177933) (lf 16175177933)) (lf 1116991671687872523))) (node (node (node (lf 1335443) (lf 123152416636939) (lf 1335443) (lf 1335443)) (node (lf 101166882275464) (lf 109963645730874) (lf 101166882275464) (lf 101166882275464)) (node (lf 130305886871693) (lf 1130525562327777302) (lf 130305886871693) (lf 130305886871693)) (node (lf 770110) (lf 972859988789952534) (lf 770110) (lf 770110))) (node (node (lf 253963) (lf 131954818023448) (lf 253963) (lf 253963)) (node (lf 3557187603) (lf 13422641238) (lf 3557187603) (lf 3557187603)) (node (lf 53332287348821) (lf 1130512369530224682) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277107) (lf 855785095410728998) (lf 3277107) (lf 3277107))) (node (node (lf 117110136348821) (lf 954848890023739420) (lf 117110136348821) (lf 117110136348821)) (node (lf 9224227824150620029098) (lf 8855473099850629562452) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7181475939) (lf 828744803935240200) (lf 7181475939) (lf 7181475939)) (lf 810733704162213916)) (node (node (lf 14966841503) (lf 125351439925292) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182403) (lf 1130511267736879112) (lf 125908377182403) (lf 125908377182403)) (node (lf 132507124990128) (lf 738667311682322444) (lf 132507124990128) (lf 132507124990128)) (lf 1116994970222804999))) (node (node (node (lf 11074084997) (lf 1080990363735162982) (lf 11074084997) (lf 11074084997)) (node (lf 102266058326154) (lf 981886980462428218) (lf 102266058326154) (lf 102266058326154)) (node (lf 16040714443) (lf 138003608223770) (lf 16040714443) (lf 16040714443)) (node (lf 3326217) (lf 93461307195418) (lf 3326217) (lf 3326217))) (node (node (lf 1433735) (lf 126450683002904) (lf 1433735) (lf 1433735)) (node (lf 29140413874196) (lf 1080990367828803686) (lf 29140413874196) (lf 29140413874196)) (node (lf 1117015867454554312) (lf 138004682637360) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3162443) (lf 972878685991010346) (lf 3162443) (lf 3162443))) (node (node (lf 18143619768341) (lf 9150611967044938924060) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362592287) (lf 125351439925334) (lf 4362592287) (lf 4362592287)) (node (lf 125909316706469) (lf 828755799051681800) (lf 125909316706469) (lf 125909316706469)) (lf 98965375057964)) (node (node (lf 2886000675) (lf 1035937877538422836) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172896167501956) (lf 1130493675819008012) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 2056439) (lf 130851279798284) (lf 2056439) (lf 2056439)) (lf 13422878806))) (node (node (node (lf 1122313) (lf 112155286667288) (lf 1122313) (lf 1122313)) (node (lf 4228243495) (lf 8412670166292385923136) (lf 4228243495) (lf 4228243495)) (node (lf 6107619411) (lf 138003608223776) (lf 6107619411) (lf 6107619411)) (node (lf 3277077) (lf 15972761626) (lf 3277077) (lf 3277077))) (node (node (lf 401425) (lf 1080990361923141656) (lf 401425) (lf 401425)) (node (lf 16577405095) (lf 981896876067078220) (lf 16577405095) (lf 16577405095)) (node (lf 1126021967331868874) (lf 138004682752062) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3342697) (lf 1071967773800349744) (lf 3342697) (lf 3342697))) (node (node (lf 85231410240267290920763402) (lf 131954818023468) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 869299194305118384) (lf 9150621008329054142554) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1108016365720617126) (lf 130851011362824) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 136347495268363)) (node (node (lf 12148056227) (lf 9150539922645040398388) (lf 12148056227) (lf 12148056227)) (node (lf 110514274869385) (lf 137998641659924) (lf 110514274869385) (lf 110514274869385)) (node (lf 991351) (lf 855765297221861396) (lf 991351) (lf 991351)) (lf 112159515033676)))) (node (node (node (node (lf 1106053) (lf 136348770959446) (lf 1106053) (lf 1106053)) (node (lf 11208532105) (lf 9150611980239078457396) (lf 11208532105) (lf 11208532105)) (node (lf 8043708269824413548682) (lf 1103472078725873686) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056411) (lf 972878684514615316) (lf 2056411) (lf 2056411))) (node (node (lf 81000834017446539126980612) (lf 1080966172666970136) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11216124835161333678096) (lf 981896882375311436) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 9002984002601856041108) (lf 1130511269750145062) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260711) (lf 972878685588357156) (lf 3260711) (lf 3260711))) (node (node (lf 29139004497941) (lf 9150422815860589019164) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953526453) (lf 8265123246295321624660) (lf 12953526453) (lf 12953526453)) (node (lf 6510338137) (lf 5460866824533992112136) (lf 6510338137) (lf 6510338137)) (node (lf 123154631229464) (lf 8191327250706466537534) (lf 123154631229464) (lf 123154631229464))) (node (node (lf 2214846491) (lf 7114244140) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 1130485978969063432) (lf 55531042086981) (lf 55531042086981)) (node (lf 132507192058031) (lf 101164465209356) (lf 132507192058031) (lf 132507192058031)) (lf 109963646165050))) (node (node (node (lf 1089541) (lf 1117015862219309152) (lf 1089541) (lf 1089541)) (node (lf 58827026571307) (lf 8043699252721969889338) (lf 58827026571307) (lf 58827026571307)) (node (lf 129756131049612) (lf 138004682424342) (lf 129756131049612) (lf 129756131049612)) (node (lf 3219847) (lf 8191102048734865047574) (lf 3219847) (lf 3219847))) (node (node (lf 647199) (lf 1117004865827602456) (lf 647199) (lf 647199)) (node (lf 12550840499) (lf 1026940575230492762) (lf 12550840499) (lf 12550840499)) (node (lf 53332287348761) (lf 138000118644778) (lf 53332287348761) (lf 53332287348761)) (node (lf 3350935) (lf 972878685722574886) (lf 3350935) (lf 3350935))) (node (node (lf 954862087519248530) (lf 1026906483659030556) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1126004372998078634) (lf 9150666041026793046100) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15369789635) (lf 765686706262458376) (lf 15369789635) (lf 15369789635)) (lf 918820095219302428)) (node (node (lf 35736342732817) (lf 131948912394284) (lf 35736342732817) (lf 35736342732817)) (node (lf 125908377215173) (lf 1103500665089097736) (lf 125908377215173) (lf 125908377215173)) (node (lf 974947) (lf 765688909446594572) (lf 974947) (lf 974947)) (lf 109964048785472))) (node (node (node (lf 13221601413) (lf 131950724382826) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 9150611983537613340730) (lf 24741897609229) (lf 24741897609229)) (node (lf 1071978770998051014) (lf 137999715434528) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3260685) (lf 765702099425329178) (lf 3260685) (lf 3260685))) (node (node (lf 1695919) (lf 1008926169741606936) (lf 1695919) (lf 1695919)) (node (lf 103915996881045) (lf 1117024662405972080) (lf 103915996881045) (lf 103915996881045)) (node (lf 136354476007624) (lf 138001998348358) (lf 136354476007624) (lf 136354476007624)) (node (lf 3211601) (lf 1071961176327831594) (lf 3211601) (lf 3211601))) (node (node (lf 48930482233367) (lf 1116978477548781596) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953575599) (lf 1117019159478976598) (lf 12953575599) (lf 12953575599)) (node (lf 9003074083391570215076) (lf 1071953477464621064) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 112159514787884)) (node (node (lf 12013838499) (lf 8265060178308352278580) (lf 12013838499) (lf 12013838499)) (node (lf 12027664488512300269574) (lf 1103478675124649996) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 2056419) (lf 8191029990041315360788) (lf 2056419) (lf 2056419)) (lf 123158725189728))) (node (node (node (lf 1188963496839159814) (lf 126450682658840) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 16040468655) (lf 1008911876090413120) (lf 16040468655) (lf 16040468655)) (node (lf 14698569923) (lf 16846274592) (lf 14698569923) (lf 14698569923)) (node (lf 3293463) (lf 108863999754272) (lf 3293463) (lf 3293463))) (node (node (lf 96766755176584) (lf 1117024657037197336) (lf 96766755176584) (lf 96766755176584)) (node (lf 12819161239) (lf 9150593979034708475980) (lf 12819161239) (lf 12819161239)) (node (lf 6510338135) (lf 138004682801220) (lf 6510338135) (lf 6510338135)) (node (lf 3219847) (lf 130853695717424) (lf 3219847) (lf 3219847))) (node (node (lf 1286173) (lf 981896874993221676) (lf 1286173) (lf 1286173)) (node (lf 106115490054320) (lf 1026943867457142880) (lf 106115490054320) (lf 106115490054320)) (node (lf 66528037642343) (lf 6051198665889813790732) (lf 66528037642343) (lf 66528037642343)) (lf 918833289358835764)) (node (node (lf 15369412773) (lf 1035926877187522612) (lf 15369412773) (lf 15369412773)) (node (lf 110514207752328) (lf 1130496974890811412) (lf 110514207752328) (lf 110514207752328)) (node (lf 974935) (lf 130851816079380) (lf 974935) (lf 974935)) (lf 1026937269984591879))))) (node (node (node (node (node (lf 90117) (lf 1080980468130512980) (lf 90117) (lf 90117)) (node (lf 1324083581831888902) (lf 8412697181293080428596) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 50033081294923) (lf 1103490770289606676) (lf 50033081294923) (lf 50033081294923)) (node (lf 2039929) (lf 8191093040436098662420) (lf 2039929) (lf 2039929))) (node (node (lf 106507) (lf 954862082686615576) (lf 106507) (lf 106507)) (node (lf 16040452263) (lf 981890278997311552) (lf 16040452263) (lf 16040452263)) (node (lf 48933972254741) (lf 1130512369127571492) (lf 48933972254741) (lf 48933972254741)) (node (lf 3277083) (lf 909834881834975264) (lf 3277083) (lf 3277083))) (node (node (lf 1812127763) (lf 1080949679992438812) (lf 1812127763) (lf 1812127763)) (node (lf 1107989974287270054) (lf 8855473095452583051340) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 6376054815) (lf 138004682817606) (lf 6376054815) (lf 6376054815)) (node (lf 105562176487448) (lf 130855038550084) (lf 105562176487448) (lf 105562176487448))) (node (node (lf 17594132414484) (lf 1117004865827602476) (lf 17594132414484) (lf 17594132414484)) (node (lf 13356277955) (lf 1117015860944126048) (lf 13356277955) (lf 13356277955)) (node (lf 1621361844068098148) (lf 7010429357724455305228) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 1035926879670681652))) (node (node (node (lf 1138823) (lf 119856096428122) (lf 1138823) (lf 1138823)) (node (lf 11879620745) (lf 864793388808405050) (lf 11879620745) (lf 11879620745)) (node (lf 1679437) (lf 1103478675795738646) (lf 1679437) (lf 1679437)) (node (lf 2007229) (lf 7969903248337021779988) (lf 2007229) (lf 2007229))) (node (node (lf 7526974222789667537028) (lf 112163608428568) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16174817457) (lf 1026937276695609428) (lf 16174817457) (lf 16174817457)) (node (lf 48934106488855) (lf 134701315325990) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244331) (lf 8191327236412815376420) (lf 3244331) (lf 3244331))) (node (node (lf 83418980732527781374738436) (lf 1008916278163537948) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638576115755) (lf 1008922871877861460) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101313240) (lf 828743704423596040) (lf 15101313240) (lf 15101313240)) (node (lf 7113736203) (lf 130855172112454) (lf 7113736203) (lf 7113736203))) (node (node (lf 4228112411) (lf 119853881704492) (lf 4228112411) (lf 4228112411)) (node (lf 11953940565910645915652) (lf 1103473177297993736) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1080995317645164718) (lf 765688905285763084) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1008908580441292858))) (node (node (node (lf 1409392645) (lf 1080989263955099748) (lf 1409392645) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 9150539925943575281722) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 647239) (lf 138000118136858) (lf 647239) (lf 647239)) (node (lf 3318163) (lf 101165136936982) (lf 3318163) (lf 3318163))) (node (node (lf 1302673) (lf 1035944469373550616) (lf 1302673) (lf 1302673)) (node (lf 1466515) (lf 123158724952160) (lf 1466515) (lf 1466515)) (node (lf 66526963769369) (lf 1103489672657010736) (lf 66526963769369) (lf 66526963769369)) (node (lf 3342661) (lf 8191327237512327004198) (lf 3342661) (lf 3342661))) (node (node (lf 47830836387863) (lf 981870487788011548) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953559197) (lf 1080983764853276758) (lf 12953559197) (lf 12953559197)) (node (lf 1876069) (lf 6272631650169745866760) (lf 1876069) (lf 1876069)) (lf 1026906486276390940)) (node (node (lf 87046201075363972919820304) (lf 864790091615698996) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125907840311429) (lf 138004682309640) (lf 125907840311429) (lf 125907840311429)) (node (lf 679987) (lf 909828289194442764) (lf 679987) (lf 679987)) (lf 105562445267008))) (node (node (node (lf 188423) (lf 918820090991050776) (lf 188423) (lf 188423)) (node (lf 26391299260428) (lf 1008916280579457088) (lf 26391299260428) (lf 26391299260428)) (node (lf 1513271052682756112) (lf 134701985955872) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 3244303) (lf 130853695258650) (lf 3244303) (lf 3244303))) (node (node (lf 3288473613) (lf 1026943867054456856) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424645268) (lf 9150539935839179931724) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 51683154083914) (lf 16443621560) (lf 51683154083914) (lf 51683154083914)) (node (lf 3178841) (lf 8191327239711350259754) (lf 3178841) (lf 3178841))) (node (node (lf 48930482233353) (lf 981886979388424236) (lf 48930482233353) (lf 48930482233353)) (node (lf 35738356162593) (lf 8486511200076538052698) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143526599) (lf 7969849198544423469064) (lf 131407143526599) (lf 131407143526599)) (lf 119856096297004)) (node (node (lf 8338730055520019054755) (lf 954862082821095476) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007486189767) (lf 1130525561656688652) (lf 127007486189767) (lf 127007486189767)) (node (lf 1728691) (lf 855765297221812244) (lf 1728691) (lf 1728691)) (lf 13422641163)))) (node (node (node (node (lf 155655) (lf 123154362794070) (lf 155655) (lf 155655)) (node (lf 10847144907794593103878) (lf 8412724202890844700724) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99739700883462732043010058) (lf 137998642249748) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121139288) (lf 1071950179734994964) (lf 8121139288) (lf 8121139288))) (node (node (lf 1155211) (lf 1035926877187244056) (lf 1155211) (lf 1155211)) (node (lf 62126769446959) (lf 9150593972437638709312) (lf 62126769446959) (lf 62126769446959)) (node (lf 48384216432660) (lf 134701181108260) (lf 48384216432660) (lf 48384216432660)) (node (lf 3211553) (lf 828753601907441700) (lf 3211553) (lf 3211553))) (node (node (lf 12013707411) (lf 8412526031313100505116) (lf 12013707411) (lf 12013707411)) (node (lf 1107989973884518550) (lf 981901273039814740) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 123160269373646) (lf 134704670769240) (lf 123160269373646) (lf 123160269373646)) (node (lf 116557292929048) (lf 130855441203274) (lf 116557292929048) (lf 116557292929048))) (node (node (lf 103914386137229) (lf 116555346772012) (lf 103914386137229) (lf 103914386137229)) (node (lf 13624729795) (lf 9150666049822886068324) (lf 13624729795) (lf 13624729795)) (node (lf 7181254698) (lf 7969660049559096819724) (lf 7181254698) (lf 7181254698)) (lf 1080962874132037643))) (node (node (node (lf 1204363) (lf 1026943867054456843) (lf 1204363) (lf 1204363)) (node (lf 101166882275492) (lf 9150449853951027707962) (lf 101166882275492) (lf 101166882275492)) (node (lf 5167947789) (lf 1130507970141470742) (lf 5167947789) (lf 5167947789)) (node (lf 966750) (lf 747680004065984534) (lf 966750) (lf 966750))) (node (node (lf 139275) (lf 125357748158488) (lf 139275) (lf 139275)) (node (lf 1466419) (lf 123158724870230) (lf 1466419) (lf 1466419)) (node (lf 4353854988144777773078) (lf 1130500274902138922) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 3211569) (lf 1071950180942954534) (lf 3211569) (lf 3211569))) (node (node (lf 117110136283283) (lf 918820093004709916) (lf 117110136283283) (lf 117110136283283)) (node (lf 34088820228122) (lf 8855464092651374805076) (lf 34088820228122) (lf 34088820228122)) (node (lf 1843416) (lf 6124994647185017716744) (lf 1843416) (lf 1843416)) (node (lf 136347495104523) (lf 130856380072024) (lf 136347495104523) (lf 136347495104523))) (node (node (lf 6375858207) (lf 1080987063388209196) (lf 6375858207) (lf 6375858207)) (node (lf 125907571876035) (lf 1130500272620437512) (lf 125907571876035) (lf 125907571876035)) (node (lf 7584153648) (lf 999876089398689804) (lf 7584153648) (lf 7584153648)) (lf 102261695397899))) (node (node (node (lf 4630814725) (lf 126450951569419) (lf 4630814725) (lf 4630814725)) (node (lf 837765199679471754) (lf 1116994970223034426) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6375989319) (lf 138001863180314) (lf 6375989319) (lf 6375989319)) (node (lf 3227913) (lf 8191327228716233981974) (lf 3227913) (lf 3227913))) (node (node (lf 1433739) (lf 119852807929880) (lf 1433739) (lf 1433739)) (node (lf 29140480991253) (lf 1080989268317175908) (lf 29140480991253) (lf 29140480991253)) (node (lf 136904298930389) (lf 1130525564072607792) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260743) (lf 1071953479746322474) (lf 3260743) (lf 3260743))) (node (node (lf 10256777031044682629126) (lf 1008892085552283676) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 35738356244527) (lf 123152416637014) (lf 35738356244527) (lf 35738356244527)) (node (lf 57181383442468) (lf 7969741112153366380552) (lf 57181383442468) (lf 57181383442468)) (lf 1116978477548142599)) (node (node (lf 2885984291) (lf 109963243077684) (lf 2885984291) (lf 2885984291)) (node (lf 8412634141899923931268) (lf 137998104739852) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2007267) (lf 130854232883212) (lf 2007267) (lf 2007267)) (lf 1116998270033264704))) (node (node (node (lf 1237127) (lf 85769020735512) (lf 1237127) (lf 1237127)) (node (lf 4228259887) (lf 9150503900445091135552) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 138001460477984) (lf 1728595) (lf 1728595)) (node (lf 3178773) (lf 972881979022753818) (lf 3178773) (lf 3178773))) (node (node (lf 139273) (lf 1035953265466703896) (lf 139273) (lf 139273)) (node (lf 12819308695) (lf 1080976068271849548) (lf 12819308695) (lf 12819308695)) (node (lf 137453853434066) (lf 1130514569895690302) (lf 137453853434066) (lf 137453853434066)) (node (lf 3318163) (lf 130854233178160) (lf 3318163) (lf 3318163))) (node (node (lf 50029859659795) (lf 1116998268757737516) (lf 50029859659795) (lf 50029859659795)) (node (lf 4362469408) (lf 1026940568922259546) (lf 4362469408) (lf 4362469408)) (node (lf 1108016365720846502) (lf 8191327221019652587528) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 9329000492)) (node (node (lf 55528894341157) (lf 8486457135990288580660) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035941177416278150) (lf 1130485979774369812) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2007253) (lf 765693303332274196) (lf 2007253) (lf 2007253)) (lf 1008918476045942860)))) (node (node (node (node (lf 548883) (lf 131950724382806) (lf 548883) (lf 548883)) (node (lf 15503515811) (lf 8486529193584326639668) (lf 15503515811) (lf 15503515811)) (node (lf 120410416455883) (lf 137998775828502) (lf 120410416455883) (lf 120410416455883)) (node (lf 1121531563521802424) (lf 882806691967041556) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 42334217805837) (lf 102260353220632) (lf 42334217805837) (lf 42334217805837)) (node (lf 11215908654132681342992) (lf 1116998268758081600) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119311307415701) (lf 134702523793446) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162407) (lf 1071950180808736804) (lf 3162407) (lf 3162407))) (node (node (lf 945853788350218387) (lf 7527109337371195686940) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1581241) (lf 116555346788436) (lf 1581241) (lf 1581241)) (node (lf 123160269275294) (lf 138004683014238) (lf 123160269275294) (lf 123160269275294)) (node (lf 9328836632) (lf 122058139566174) (lf 9328836632) (lf 9328836632))) (node (node (lf 103364630315148) (lf 123151745466412) (lf 103364630315148) (lf 103364630315148)) (node (lf 15235375299) (lf 1130480481410842632) (lf 15235375299) (lf 15235375299)) (node (lf 15906676941) (lf 76967961640972) (lf 15906676941) (lf 15906676941)) (lf 1116991672963498036))) (node (node (node (lf 1597587) (lf 123154631311456) (lf 1597587) (lf 1597587)) (node (lf 101166882259080) (lf 981894682412531770) (lf 101166882259080) (lf 101166882259080)) (node (lf 130305886822541) (lf 134700241584150) (lf 130305886822541) (lf 130305886822541)) (node (lf 3162371) (lf 999881586956828694) (lf 3162371) (lf 3162371))) (node (node (lf 647179) (lf 136352864600088) (lf 647179) (lf 647179)) (node (lf 3959840787) (lf 131954818023510) (lf 3959840787) (lf 3959840787)) (node (lf 66526426882133) (lf 1130514568553513002) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244351) (lf 882806693175001126) (lf 3244351) (lf 3244351))) (node (node (lf 117110136283269) (lf 8855392004271011168284) (lf 117110136283269) (lf 117110136283269)) (node (lf 1126004373065261234) (lf 9150621005030519259220) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6778806307) (lf 7305586267904576503816) (lf 6778806307) (lf 6778806307)) (lf 837755301926486044)) (node (node (lf 122058542669974) (lf 1117018059967332396) (lf 122058542669974) (lf 122058542669974)) (node (lf 117111747322053) (lf 1103490769484300296) (lf 117111747322053) (lf 117111747322053)) (node (lf 132507124990128) (lf 828753600296828940) (lf 132507124990128) (lf 132507124990128)) (lf 1116994971229945914))) (node (node (node (lf 13221568645) (lf 1117019160485757030) (lf 13221568645) (lf 13221568645)) (node (lf 837765199679471754) (lf 9150566947541339553850) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14966972615) (lf 16845176858) (lf 14966972615) (lf 14966972615)) (node (lf 3178765) (lf 12348293146) (lf 3178765) (lf 3178765))) (node (node (lf 1695879) (lf 7114244120) (lf 1695879) (lf 1695879)) (node (lf 3557064724) (lf 1117019164847833190) (lf 3557064724) (lf 3557064724)) (node (lf 123159866671304) (lf 138001461477438) (lf 123159866671304) (lf 123159866671304)) (node (lf 3195211) (lf 999900283755282474) (lf 3195211) (lf 3195211))) (node (node (lf 13745439023113) (lf 1035913683316555804) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228341807) (lf 1117018059967332438) (lf 4228341807) (lf 4228341807)) (node (lf 1099008066820260036) (lf 7305676339897124077576) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 102263909990444)) (node (node (lf 3422904355) (lf 1080973873812209716) (lf 3422904355) (lf 3422904355)) (node (lf 1630279) (lf 1130494775330652172) (lf 1630279) (lf 1630279)) (node (lf 2023651) (lf 6493929535256949604372) (lf 2023651) (lf 2023651)) (lf 13422911574))) (node (node (node (lf 9739988966106397196292) (lf 116553870049304) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879702699) (lf 954868681233039424) (lf 11879702699) (lf 11879702699)) (node (lf 14698586323) (lf 16442523680) (lf 14698586323) (lf 14698586323)) (node (lf 3162391) (lf 101166210138144) (lf 3162391) (lf 3162391))) (node (node (lf 9731940489) (lf 1117019159478976536) (lf 9731940489) (lf 9731940489)) (node (lf 16577405079) (lf 9150566957436944203852) (lf 16577405079) (lf 16577405079)) (node (lf 1826911) (lf 1130512371275055172) (lf 1826911) (lf 1826911)) (node (lf 3285391) (lf 8191327243009885143088) (lf 3285391) (lf 3285391))) (node (node (lf 85232590831888008332066826) (lf 136352864600108) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115624304824) (lf 1080983764853407834) (lf 106115624304824) (lf 106115624304824)) (node (lf 9076870067985174806694) (lf 5534689831825006821388) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 136348770959404)) (node (node (lf 15369281699) (lf 981883680853770292) (lf 15369281699) (lf 15369281699)) (node (lf 119310502125705) (lf 1103472078591655956) (lf 119310502125705) (lf 119310502125705)) (node (lf 8121147495) (lf 909808493555613716) (lf 8121147495) (lf 8121147495)) (lf 1117004867103031372)))) (node (node (node (node (lf 1138821) (lf 1008926172627337306) (lf 1138821) (lf 1138821)) (node (lf 12416589991) (lf 8855473082258443518004) (lf 12416589991) (lf 12416589991)) (node (lf 927853687049044106) (lf 1103473178237517846) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056379) (lf 999900282278887444) (lf 2056379) (lf 2056379))) (node (node (lf 81000834017453136398098442) (lf 1116994970222805016) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12953460911) (lf 112163608674380) (lf 12953460911) (lf 12953460911)) (node (lf 1098995421161226388) (lf 1130512369261789222) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3309863) (lf 999900283352629284) (lf 3309863) (lf 3309863))) (node (node (lf 46731190542357) (lf 900825489059872796) (lf 46731190542357) (lf 46731190542357)) (node (lf 136902151184565) (lf 981901274113589332) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332690018337) (lf 6051162634893771505672) (lf 53332690018337) (lf 53332690018337)) (node (lf 125353386082328) (lf 130854635241534) (lf 125353386082328) (lf 125353386082328))) (node (node (lf 2214846487) (lf 131948912230444) (lf 2214846487) (lf 2214846487)) (node (lf 55530505150469) (lf 137997836304392) (lf 55530505150469) (lf 55530505150469)) (node (lf 131957436235982) (lf 855760899175301132) (lf 131957436235982) (lf 131957436235982)) (lf 918836587893719098))) (node (node (node (lf 872488965) (lf 1035953267681312868) (lf 872488965) (lf 872488965)) (node (lf 58826892337187) (lf 9150503897146556252218) (lf 58826892337187) (lf 58826892337187)) (node (lf 1062962225558880396) (lf 16441933850) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3227907) (lf 1071953478404145174) (lf 3227907) (lf 3227907))) (node (node (lf 647215) (lf 116554004594712) (lf 647215) (lf 647215)) (node (lf 12148170915) (lf 119860190068826) (lf 12148170915) (lf 12148170915)) (node (lf 66526426882073) (lf 138004682588202) (lf 66526426882073) (lf 66526426882073)) (node (lf 3178821) (lf 999900283486847014) (lf 3178821) (lf 3178821))) (node (node (lf 954862087049461892) (lf 85769021210652) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953559227) (lf 1008926169741606998) (lf 12953559227) (lf 12953559227)) (node (lf 15369789603) (lf 792708304429383688) (lf 15369789603) (lf 15369789603)) (lf 954848892238331932)) (node (node (lf 53330676293661) (lf 136347495776300) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111478853765) (lf 1130522262853320712) (lf 117111478853765) (lf 117111478853765)) (node (lf 974931) (lf 1071950179198124044) (lf 974931) (lf 974931)) (lf 918839886428602432))) (node (node (node (lf 11074183301) (lf 136348770959466) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 9150620990736868098106) (lf 26941055082509) (lf 26941055082509)) (node (lf 7583948877) (lf 134701314785312) (lf 7583948877) (lf 7583948877)) (node (lf 3293453) (lf 101166210138138) (lf 3293453) (lf 3293453))) (node (node (lf 7600842271574581133446) (lf 1035947767908483096) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9002857885867424759972) (lf 8043735291414593568844) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1117015867454554312) (lf 138002266783818) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3244369) (lf 7969876238833885413418) (lf 3244369) (lf 3244369))) (node (node (lf 48929945346057) (lf 9150666010240467468316) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953575583) (lf 131948912394326) (lf 12953575583) (lf 12953575583)) (node (lf 1099008066820014244) (lf 891813890416492552) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 116553870049291)) (node (node (lf 15235063971) (lf 8486421107193269551156) (lf 15235063971) (lf 15235063971)) (node (lf 12027736546106338197510) (lf 138001058463756) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2056403) (lf 81366008152084) (lf 2056403) (lf 2056403)) (lf 125357748158475))) (node (node (node (lf 9731907717) (lf 7113900056) (lf 9731907717) (lf 9731907717)) (node (lf 11745452199) (lf 105560230510656) (lf 11745452199) (lf 11745452199)) (node (lf 14698569875) (lf 1103475378200330276) (lf 14698569875) (lf 14698569875)) (node (lf 3326231) (lf 118759604551712) (lf 3326231) (lf 3326231))) (node (node (lf 1204243) (lf 85767678689308) (lf 1204243) (lf 1204243)) (node (lf 16577454247) (lf 8486529206778466173004) (lf 16577454247) (lf 16577454247)) (node (lf 6510338127) (lf 1130514570432561222) (lf 6510338127) (lf 6510338127)) (node (lf 85771235328024) (lf 972881985465417790) (lf 85771235328024) (lf 85771235328024))) (node (node (lf 18143888236565) (lf 1026932871938015276) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 9150612004428334268512) (lf 1597507) (lf 1597507)) (node (lf 66528037642341) (lf 6124985642184786214924) (lf 66528037642341) (lf 66528037642341)) (lf 954862086377865268)) (node (node (lf 15369281669) (lf 98963160743988) (lf 15369281669) (lf 15369281669)) (node (lf 972888033719779464) (lf 1103478675661520916) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7986798679) (lf 828752501322055700) (lf 7986798679) (lf 7986798679)) (lf 1026937269984591883))))) (node (node (node (node (node (lf 155653) (lf 1117009264881107028) (lf 155653) (lf 155653)) (node (lf 10847144907794593103878) (lf 981883681927544884) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 50032947060803) (lf 1130512368053829652) (lf 50032947060803) (lf 50032947060803)) (node (lf 66528440295513) (lf 828753600833699860) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 221195) (lf 98961818288152) (lf 221195) (lf 221195)) (node (lf 16040583343) (lf 8855419045659984740416) (lf 16040583343) (lf 16040583343)) (node (lf 48384216547396) (lf 1130514568150859812) (lf 48384216547396) (lf 48384216547396)) (node (lf 3293467) (lf 999917870841004064) (lf 3293467) (lf 3293467))) (node (node (lf 3422773267) (lf 1116978477548273692) (lf 3422773267) (lf 3422773267)) (node (lf 1107989974287270038) (lf 9150621000632472748108) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 105784551419033653416149022) (lf 1130525565817438282) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 13422878744) (lf 972886383511928902) (lf 13422878744) (lf 13422878744))) (node (node (lf 17594132414476) (lf 116554004594732) (lf 17594132414476) (lf 17594132414476)) (node (lf 13624713411) (lf 9150666047623862812768) (lf 13624713411) (lf 13624713411)) (node (lf 58830516477995) (lf 7231790286609372577804) (lf 58830516477995) (lf 58830516477995)) (lf 98963160465419))) (node (node (node (lf 1204359) (lf 1080983766665396314) (lf 1204359) (lf 1204359)) (node (lf 12416491657) (lf 8043645209526441345082) (lf 12416491657) (lf 12416491657)) (node (lf 5167996997) (lf 1130500273559961622) (lf 5167996997) (lf 5167996997)) (node (lf 1941693) (lf 8191327227616722354196) (lf 1941693) (lf 1941693))) (node (node (lf 918813498284261508) (lf 116561655005208) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16174686353) (lf 116561655185492) (lf 16174686353) (lf 16174686353)) (node (lf 47834326425623) (lf 134706147672102) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260715) (lf 130852890411044) (lf 3260715) (lf 3260715))) (node (node (lf 83418980840614172431630340) (lf 109961632628764) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638576050203) (lf 9150593983432754987092) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101313240) (lf 7969660047360073564168) (lf 15101313240) (lf 15101313240)) (node (lf 9329000472) (lf 8191327257303536304202) (lf 9329000472) (lf 9329000472))) (node (node (lf 6375596059) (lf 1080983764853276716) (lf 6375596059) (lf 6375596059)) (node (lf 11953940565911115702276) (lf 1130494775062216712) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 131407076245678) (lf 101164465258508) (lf 131407076245678) (lf 131407076245678)) (lf 1026922978950807610))) (node (node (node (lf 2483134469) (lf 1080989264223535204) (lf 2483134469) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 981886979388653626) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 778319) (lf 138000520839194) (lf 778319) (lf 778319)) (node (lf 3350935) (lf 7969849206241004863510) (lf 3350935) (lf 3350935))) (node (node (lf 1433745) (lf 116555346771992) (lf 1433745) (lf 1433745)) (node (lf 12550824099) (lf 1117015866312949856) (lf 12550824099) (lf 12550824099)) (node (lf 12691792317210438565912) (lf 1130512369932877872) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3162439) (lf 1071978768245702694) (lf 3162439) (lf 3162439))) (node (node (lf 10256524826167014998022) (lf 8855419025868775440412) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12685058205) (lf 1117012562409111638) (lf 12685058205) (lf 12685058205)) (node (lf 55531981545509) (lf 6493992579054663139336) (lf 55531981545509) (lf 55531981545509)) (lf 1035913685531148316)) (node (node (lf 87046201075363972919787536) (lf 9150449850652492824628) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125908377182341) (lf 1103463281961631756) (lf 125908377182341) (lf 125908377182341)) (node (lf 64877763379250) (lf 972878683977744396) (lf 64877763379250) (lf 64877763379250)) (lf 1080969473014235200))) (node (node (node (lf 319495) (lf 85767678558232) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 1117002671636545600) (lf 1433647) (lf 1433647)) (node (lf 12396716473472877428752) (lf 138000520839200) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 3260687) (lf 118759604551706) (lf 3260687) (lf 3260687))) (node (node (lf 139277) (lf 1035951066443415576) (lf 139277) (lf 139277)) (node (lf 12819308723) (lf 981896874993303628) (lf 12819308723) (lf 12819308723)) (node (lf 51683154083866) (lf 16846274744) (lf 51683154083866) (lf 51683154083866)) (node (lf 3342681) (lf 130853293064234) (lf 3342681) (lf 3342681))) (node (node (lf 396334361072549908) (lf 102261695397932) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 4362584112) (lf 1008926170412744794) (lf 4362584112) (lf 4362584112)) (node (lf 135805726941383) (lf 7969885227341442498568) (lf 135805726941383) (lf 135805726941383)) (lf 123154631229484)) (node (node (lf 1351717) (lf 8043735278220454035508) (lf 1351717) (lf 1351717)) (node (lf 927851487757353094) (lf 134699570495500) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9224480056518695862450) (lf 909808493555564564) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 136352864723064)))) (node (node (node (node (lf 286731) (lf 125353654517846) (lf 286731) (lf 286731)) (node (lf 1368227) (lf 8486511179185817124916) (lf 1368227) (lf 1368227)) (node (lf 99740291233317385855918090) (lf 134706147524628) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8121024600) (lf 828759098391920660) (lf 8121024600) (lf 8121024600))) (node (node (lf 1400971) (lf 98963160465432) (lf 1400971) (lf 1400971)) (node (lf 35737416605713) (lf 1026926275271098432) (lf 35737416605713) (lf 35737416605713)) (node (lf 119311307530437) (lf 138004682539044) (lf 119311307530437) (lf 119311307530437)) (node (lf 3244321) (lf 828755800930730020) (lf 3244321) (lf 3244321))) (node (node (lf 14161191059) (lf 810733701947621404) (lf 14161191059) (lf 14161191059)) (node (lf 12953526453) (lf 1008922871206690900) (lf 12953526453) (lf 12953526453)) (node (lf 1008928926708908190) (lf 134706148081752) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 116557561364504) (lf 999917876880851032) (lf 116557561364504) (lf 116557561364504))) (node (node (lf 10537304204) (lf 1080980466318344236) (lf 10537304204) (lf 10537304204)) (node (lf 14161600707) (lf 1117019159479009382) (lf 14161600707) (lf 14161600707)) (node (lf 58830449360938) (lf 8191020978444014092300) (lf 58830449360938) (lf 58830449360938)) (lf 1080962875944468532))) (node (node (node (lf 1335435) (lf 1035951068926492768) (lf 1335435) (lf 1335435)) (node (lf 96768164659336) (lf 918844287629230138) (lf 96768164659336) (lf 96768164659336)) (node (lf 42336164282380) (lf 1130512368188047382) (lf 42336164282380) (lf 42336164282380)) (node (lf 966718) (lf 792716001010778134) (lf 966718) (lf 966718))) (node (node (lf 253969) (lf 126457259802648) (lf 253969) (lf 253969)) (node (lf 3959857203) (lf 125357748158550) (lf 3959857203) (lf 3959857203)) (node (lf 4353854987594686316566) (lf 138001058709546) (lf 4353854987594686316566) (lf 4353854987594686316566)) (node (lf 3244337) (lf 828759099599880230) (lf 3244337) (lf 3244337))) (node (node (lf 99516339626117) (lf 9150503880653881835548) (lf 99516339626117) (lf 99516339626117)) (node (lf 32438948806682) (lf 9150611997831264501844) (lf 32438948806682) (lf 32438948806682)) (node (lf 1859683) (lf 6272568599774962565128) (lf 1859683) (lf 1859683)) (node (lf 136348770959384) (lf 130856782725214) (lf 136348770959384) (lf 136348770959384))) (node (node (lf 12819095703) (lf 1117015860944044076) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289283) (lf 134702523547656) (lf 117111747289283) (lf 117111747289283)) (node (lf 132507192107185) (lf 7453223273088327909388) (lf 132507192107185) (lf 132507192107185)) (lf 102263910383674))) (node (node (node (lf 9463472261) (lf 126453166194790) (lf 9463472261) (lf 9463472261)) (node (lf 95668988559498) (lf 8265123232001670463546) (lf 95668988559498) (lf 95668988559498)) (node (lf 13893198023) (lf 138001997414426) (lf 13893198023) (lf 13893198023)) (node (lf 3260681) (lf 90162369658906) (lf 3260681) (lf 3260681))) (node (node (lf 1695883) (lf 123151745466392) (lf 1695883) (lf 1695883)) (node (lf 3557179428) (lf 1117018065336205412) (lf 3557179428) (lf 3557179428)) (node (lf 136903762026697) (lf 134701986414640) (lf 136903762026697) (lf 136903762026697)) (node (lf 3293511) (lf 891813892698193962) (lf 3293511) (lf 3293511))) (node (node (lf 10671546515) (lf 9150593952646429409308) (lf 10671546515) (lf 10671546515)) (node (lf 4362592315) (lf 1080987063388209238) (lf 4362592315) (lf 4362592315)) (node (lf 55531914428452) (lf 1071947979906400264) (lf 55531914428452) (lf 55531914428452)) (lf 1116978477548142603)) (node (node (lf 3422855203) (lf 981894682009878580) (lf 3422855203) (lf 3422855203)) (node (lf 8412670170696942895236) (lf 137998104789004) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2007251) (lf 8191327223218675843084) (lf 2007251) (lf 2007251)) (lf 112163608911948))) (node (node (node (lf 1368199) (lf 1080949679992307736) (lf 1368199) (lf 1368199)) (node (lf 3154468903) (lf 954868679890862144) (lf 3154468903) (lf 3154468903)) (node (lf 5839167571) (lf 138001997414432) (lf 5839167571) (lf 5839167571)) (node (lf 3195157) (lf 999917870841004058) (lf 3195157) (lf 3195157))) (node (node (lf 3288604689) (lf 1080989262411497496) (lf 3288604689) (lf 3288604689)) (node (lf 16577454265) (lf 1117004865827684428) (lf 16577454265) (lf 16577454265)) (node (lf 137453853434058) (lf 1130525565012131902) (lf 137453853434058) (lf 137453853434058)) (node (lf 3211625) (lf 7969849220534656024624) (lf 3211625) (lf 3211625))) (node (node (lf 50031738740763) (lf 112163608428588) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691421873) (lf 9150612001129799385178) (lf 106115691421873) (lf 106115691421873)) (node (lf 1071983720075411622) (lf 1071975467697504264) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 131948911886347)) (node (node (lf 55528357404677) (lf 954862084163272756) (lf 55528357404677) (lf 55528357404677)) (node (lf 1035941177349128326) (lf 137998641610772) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2007221) (lf 792714901499150356) (lf 2007221) (lf 2007221)) (lf 1035940073810214988)))) (node (node (node (node (lf 548899) (lf 136347495612423) (lf 548899) (lf 548899)) (node (lf 11879637157) (lf 1026919678201331764) (lf 11879637157) (lf 11879637157)) (node (lf 120410282221763) (lf 134700240994326) (lf 120410282221763) (lf 120410282221763)) (node (lf 1121531563521802424) (lf 891813891221798932) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 80999653353768227677749252) (lf 1008908577555300376) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11216124826914795126800) (lf 9150666030031676768320) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1098997070630109380) (lf 138001058676774) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3211559) (lf 792723701350400036) (lf 3211559) (lf 3211559))) (node (node (lf 1220629) (lf 8043618171436002656284) (lf 1220629) (lf 1220629)) (node (lf 16711688377) (lf 1080980466318360660) (lf 16711688377) (lf 16711688377)) (node (lf 122610177917086) (lf 16443621480) (lf 122610177917086) (lf 122610177917086)) (node (lf 119856096296984) (lf 130856783380574) (lf 119856096296984) (lf 119856096296984))) (node (node (lf 103364630315148) (lf 125351037157420) (lf 103364630315148) (lf 103364630315148)) (node (lf 1613893) (lf 1103463281693196296) (lf 1613893) (lf 1613893)) (node (lf 131957302001868) (lf 738667307118837772) (lf 131957302001868) (lf 131957302001868)) (lf 864793392365174842))) (node (node (node (lf 1597603) (lf 1117015861950873696) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 1008916280176803898) (lf 1400875) (lf 1400875)) (node (lf 129756131049668) (lf 137998776467478) (lf 129756131049668) (lf 129756131049668)) (node (lf 3187075) (lf 828753600967917590) (lf 3187075) (lf 3187075))) (node (node (lf 253959) (lf 1008918473160097816) (lf 253959) (lf 253959)) (node (lf 11289668610479358230546) (lf 136352864600150) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 48934106603545) (lf 1130525563669954602) (lf 48934106603545) (lf 48934106603545)) (node (lf 3277119) (lf 891813892429758502) (lf 3277119) (lf 3277119))) (node (node (lf 810733704834072708) (lf 9150539909450900865052) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1126004373065261226) (lf 1080980466318524500) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 7181492323) (lf 7969669054559328321544) (lf 7181492323) (lf 7181492323)) (lf 864776899690758172)) (node (node (lf 35736342732825) (lf 126450951569452) (lf 35736342732825) (lf 35736342732825)) (node (lf 125907840344261) (lf 1130512367248523272) (lf 125907840344261) (lf 125907840344261)) (node (lf 16175186096) (lf 828755799320117260) (lf 16175186096) (lf 16175186096)) (lf 1116994970222805003))) (node (node (node (lf 10000375941) (lf 1117019160754192486) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 9150593969139103825978) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714439) (lf 16846274586) (lf 16040714439) (lf 16040714439)) (node (lf 3195149) (lf 104457765650458) (lf 3195149) (lf 3195149))) (node (node (lf 1433759) (lf 131948912230424) (lf 1433759) (lf 1433759)) (node (lf 99517816152213) (lf 131954818023530) (lf 99517816152213) (lf 99517816152213)) (node (lf 136354476007636) (lf 134703329247300) (lf 136354476007636) (lf 136354476007636)) (node (lf 3260747) (lf 101166479114282) (lf 3260747) (lf 3260747))) (node (node (lf 48929945346069) (lf 9150620974244193681436) (lf 48929945346069) (lf 48929945346069)) (node (lf 11732417495893935505438) (lf 126450951569494) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1099008066820260004) (lf 7453250292487068925960) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 105562444922924)) (node (node (lf 11208532131) (lf 1117002670831239220) (lf 11208532131) (lf 11208532131)) (node (lf 56630687883331) (lf 1103475376589717516) (lf 56630687883331) (lf 56630687883331)) (node (lf 2023635) (lf 828744804740546580) (lf 2023635) (lf 2023635)) (lf 119860190306394))) (node (node (node (lf 9739988966106397196292) (lf 5771722776) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879702695) (lf 9150539929242110165056) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 16845176864) (lf 14295916739) (lf 14295916739)) (node (lf 3227927) (lf 999890383049900064) (lf 3227927) (lf 3227927))) (node (node (lf 11879456909) (lf 131948912394264) (lf 11879456909) (lf 11879456909)) (node (lf 12819259559) (lf 8412724216084984234060) (lf 12819259559) (lf 12819259559)) (node (lf 53332690034775) (lf 1103500669115629636) (lf 53332690034775) (lf 53332690034775)) (node (lf 3252619) (lf 1071975470381858864) (lf 3252619) (lf 3252619))) (node (node (lf 85232590957989897477251082) (lf 954875276826345516) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115624304816) (lf 1117012562409242714) (lf 106115624304816) (lf 106115624304816)) (node (lf 62129454243941) (lf 666609712409772044) (lf 62129454243941) (lf 62129454243941)) (lf 837768496066019380)) (node (node (lf 125906229436579) (lf 1008905279020646452) (lf 125906229436579) (lf 125906229436579)) (node (lf 119310502109321) (lf 1130493676355878932) (lf 119310502109321) (lf 119310502109321)) (node (lf 8121147479) (lf 972858889278324756) (lf 8121147479) (lf 8121147479)) (lf 116557561380948)))) (node (node (node (node (lf 1204357) (lf 1026940571136852058) (lf 1204357) (lf 1204357)) (node (lf 11879637129) (lf 9150620987438333214772) (lf 11879637129) (lf 11879637129)) (node (lf 981897982156300426) (lf 1130494776001740822) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056429) (lf 101165002719252) (lf 2056429) (lf 2056429))) (node (node (lf 112710479126669) (lf 105558888153112) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686383) (lf 1117004871196672076) (lf 16174686383) (lf 16174686383)) (node (lf 1098997070629994644) (lf 1130514568285077542) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3326247) (lf 101166076461092) (lf 3326247) (lf 3326247))) (node (node (lf 46732801155093) (lf 864776896133988380) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622837) (lf 8855419056655101018196) (lf 16711622837) (lf 16711622837)) (node (lf 6510338081) (lf 6272523563778688778248) (lf 6510338081) (lf 6510338081)) (node (lf 125353654517784) (lf 130855037894724) (lf 125353654517784) (lf 125353654517784))) (node (node (lf 4228128799) (lf 136347495612460) (lf 4228128799) (lf 4228128799)) (node (lf 55531042021381) (lf 134699301470216) (lf 55531042021381) (lf 55531042021381)) (node (lf 131957436235950) (lf 909804095509053452) (lf 131957436235950) (lf 131957436235950)) (lf 954865384912748602))) (node (node (node (lf 1409359877) (lf 1035953267949748324) (lf 1409359877) (lf 1409359877)) (node (lf 58827831877675) (lf 954865381355978810) (lf 58827831877675) (lf 58827831877675)) (node (lf 129756131000460) (lf 16844587034) (lf 129756131000460) (lf 129756131000460)) (node (lf 3252619) (lf 891813891356016662) (lf 3252619) (lf 3252619))) (node (node (lf 81605370723245044590002182) (lf 981901273039798296) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12148170899) (lf 1080983770759037018) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769429) (lf 134702523875376) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195205) (lf 101166210678822) (lf 3195205) (lf 3195205))) (node (node (lf 7822230220957683957892) (lf 1080949679992782876) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12685107381) (lf 1026940568519524438) (lf 12685107381) (lf 12685107381)) (node (lf 15504007363) (lf 101164196823048) (lf 15504007363) (lf 15504007363)) (lf 85771235803164)) (node (node (lf 53330676293657) (lf 1117024657037197356) (lf 53330676293657) (lf 53330676293657)) (node (lf 125907571875973) (lf 1130525561388253192) (lf 125907571875973) (lf 125907571875973)) (node (lf 974899) (lf 792710507210866700) (lf 974899) (lf 974899)) (lf 105562176667712))) (node (node (node (lf 13221666949) (lf 1117024657037197323) (lf 13221666949) (lf 13221666949)) (node (lf 26391299309604) (lf 1080966172667363386) (lf 26391299309604) (lf 26391299309604)) (node (lf 7584096335) (lf 137999849668640) (lf 7584096335) (lf 7584096335)) (node (lf 3326221) (lf 891806189405683738) (lf 3326221) (lf 3326221))) (node (node (lf 1187857) (lf 119853881704472) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424759956) (lf 8265096220299510841420) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1794139) (lf 134704671424600) (lf 1794139) (lf 1794139)) (node (lf 3260753) (lf 7453376411968333201450) (lf 3260753) (lf 3260753))) (node (node (lf 18143619751945) (lf 1026919677798285356) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819325087) (lf 136347495776342) (lf 12819325087) (lf 12819325087)) (node (lf 1892455) (lf 972878683709308936) (lf 1892455) (lf 1892455)) (lf 116557561364524)) (node (node (lf 11476983971) (lf 918833287144243252) (lf 11476983971) (lf 11476983971)) (node (lf 12027736550504854511622) (lf 1130507969470382092) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 2056371) (lf 738671705165348884) (lf 2056371) (lf 2056371)) (lf 126457260073062))) (node (node (node (lf 13490004101) (lf 131948911886360) (lf 13490004101) (lf 13490004101)) (node (lf 12819226795) (lf 1080969471202082880) (lf 12819226795) (lf 12819226795)) (node (lf 981901281160872082) (lf 1103478676735262756) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3162395) (lf 122058139484192) (lf 3162395) (lf 3162395))) (node (node (lf 1543675923) (lf 981870486713892892) (lf 1543675923) (lf 1543675923)) (node (lf 16577454231) (lf 8855464088253328293964) (lf 16577454231) (lf 16577454231)) (node (lf 6376087639) (lf 1103500669249847366) (lf 6376087639) (lf 6376087639)) (node (lf 9328492568) (lf 104465953521726) (lf 9328492568) (lf 9328492568))) (node (node (lf 18143888236557) (lf 1035940071326973996) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 1035951066711900256) (lf 4765294659) (lf 4765294659)) (node (lf 1621357445551800420) (lf 6272559594774731063308) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 981883684142137396)) (node (node (lf 125906229436549) (lf 1080962874132316212) (lf 125906229436549) (lf 125906229436549)) (node (lf 118760746303624) (lf 134702523645972) (lf 118760746303624) (lf 118760746303624)) (node (lf 16712130791) (lf 7231862348601457147924) (lf 16712130791) (lf 16712130791)) (lf 1026937272601968724))))) (node (node (node (node (node (lf 286725) (lf 1117009265149542484) (lf 286725) (lf 286725)) (node (lf 1324114368157466630) (lf 8855419039062914973748) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 58829979623499) (lf 1103500665894404116) (lf 58829979623499) (lf 58829979623499)) (node (lf 66528373178456) (lf 828755799856988180) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 352267) (lf 1008905279020367896) (lf 352267) (lf 352267)) (node (lf 1450033) (lf 9150566950839874437184) (lf 1450033) (lf 1450033)) (node (lf 48384216547348) (lf 1103500666968145956) (lf 48384216547348) (lf 48384216547348)) (node (lf 3326235) (lf 122052770775072) (lf 3326235) (lf 3326235))) (node (node (lf 5570256915) (lf 900818891990007836) (lf 5570256915) (lf 5570256915)) (node (lf 1107986675349635222) (lf 1117004865827848268) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 123710025195727) (lf 138002266128458) (lf 123710025195727) (lf 123710025195727)) (node (lf 13422911512) (lf 130855172767814) (lf 13422911512) (lf 13422911512))) (node (node (lf 15944663597068) (lf 1008922871206674476) (lf 15944663597068) (lf 15944663597068)) (node (lf 14161584323) (lf 9150621013826612281444) (lf 14161584323) (lf 14161584323)) (node (lf 7181451338) (lf 7305577262904345001996) (lf 7181451338) (lf 7181451338)) (lf 98965375500340))) (node (node (node (lf 1335431) (lf 1117012563415990362) (lf 1335431) (lf 1335431)) (node (lf 12416589961) (lf 864793390150582330) (lf 12416589961) (lf 12416589961)) (node (lf 5167996941) (lf 134702523662358) (lf 5167996941) (lf 5167996941)) (node (lf 137455329968316) (lf 747680004065935382) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 918820095555379338) (lf 13422477336) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 132504104607889) (lf 1117009269243183188) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232641372183) (lf 138004682555430) (lf 52232641372183) (lf 52232641372183)) (node (lf 3309867) (lf 828755801064947750) (lf 3309867) (lf 3309867))) (node (node (lf 99516339626131) (lf 1117002669220626460) (lf 99516339626131) (lf 99516339626131)) (node (lf 34088820293674) (lf 8486529211176512684116) (lf 34088820293674) (lf 34088820293674)) (node (lf 1843422) (lf 8191020976244990836744) (lf 1843422) (lf 1843422)) (node (lf 131950724382744) (lf 999917871512141912) (lf 131950724382744) (lf 131950724382744))) (node (node (lf 4228112407) (lf 1117012562409111596) (lf 4228112407) (lf 4228112407)) (node (lf 112713432342723) (lf 1130496974085505032) (lf 112713432342723) (lf 112713432342723)) (node (lf 1974385) (lf 855760899175350284) (lf 1974385) (lf 1974385)) (lf 1035930178205564986))) (node (node (node (lf 4630618117) (lf 1117018059967332363) (lf 4630618117) (lf 4630618117)) (node (lf 90068884532267569981440010) (lf 1008908577555529786) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302214727) (lf 16845832218) (lf 5302214727) (lf 5302214727)) (node (lf 3178761) (lf 7969885235038023893014) (lf 3178761) (lf 3178761))) (node (node (lf 1695889) (lf 1080980466318344216) (lf 1695889) (lf 1695889)) (node (lf 12550824083) (lf 1035953272043389028) (lf 12550824083) (lf 12550824083)) (node (lf 12691900407449987498008) (lf 1130514568956166192) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3211591) (lf 828759099868315690) (lf 3211591) (lf 3211591))) (node (node (lf 84023517438318590189256710) (lf 9150566931048665137180) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 864795044787683484) (lf 1026943867054456918) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 57731139018789) (lf 6272640657369000624136) (lf 57731139018789) (lf 57731139018789)) (lf 85771235967004)) (node (node (lf 1335331) (lf 918844287226576948) (lf 1335331) (lf 1335331)) (node (lf 8412670172896167502018) (lf 1130484879725854732) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2023669) (lf 999900281742016524) (lf 2023669) (lf 2023669)) (lf 1116998269764829248))) (node (node (node (lf 581639) (lf 1008892084880637976) (lf 581639) (lf 581639)) (node (lf 3288719403) (lf 8265060184905422045248) (lf 3288719403) (lf 3288719403)) (node (lf 1513271053890732048) (lf 16443179040) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 3293455) (lf 122058139484186) (lf 3293455) (lf 3293455))) (node (node (lf 2214731785) (lf 1080987063388209176) (lf 2214731785) (lf 2214731785)) (node (lf 12416606375) (lf 1008918473160179788) (lf 12416606375) (lf 12416606375)) (node (lf 50033282596890) (lf 1130511271360757822) (lf 50033282596890) (lf 50033282596890)) (node (lf 3211615) (lf 972878686393663536) (lf 3211615) (lf 3211615))) (node (node (lf 396330512580509704) (lf 1116994970222805036) (lf 396330512580509704) (lf 396330512580509704)) (node (lf 4362584096) (lf 8855446081551400173658) (lf 4362584096) (lf 4362584096)) (node (lf 131407143297191) (lf 8191246156226359771144) (lf 131407143297191) (lf 131407143297191)) (lf 126453166161964)) (node (node (lf 55528357404707) (lf 8265096207105371308084) (lf 55528357404707) (lf 55528357404707)) (node (lf 8486430125394151096454) (lf 138004682342412) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2040053) (lf 130851816030228) (lf 2040053) (lf 2040053)) (lf 136352864755832)))) (node (node (node (node (lf 548875) (lf 126452897726550) (lf 548875) (lf 548875)) (node (lf 1433767) (lf 1008905279691817012) (lf 1433767) (lf 1433767)) (node (lf 99740291233317385788735498) (lf 138004682407956) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905708437720) (lf 7453277320681902964756) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1663115) (lf 1080962874132037656) (lf 1663115) (lf 1663115)) (node (lf 62126769446957) (lf 9150611986836148224064) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311307530389) (lf 1130496976098770982) (lf 119311307530389) (lf 119311307530389)) (node (lf 3277089) (lf 7010528450110397169700) (lf 3277089) (lf 3277089))) (node (node (lf 12013723795) (lf 8855247889082935050268) (lf 12013723795) (lf 12013723795)) (node (lf 1515701) (lf 1026937269984608340) (lf 1515701) (lf 1515701)) (node (lf 123160269373598) (lf 138004682965080) (lf 123160269373598) (lf 123160269373598)) (node (lf 9060401176) (lf 118759604682840) (lf 9060401176) (lf 9060401176))) (node (node (lf 12617752724) (lf 1117009263874179116) (lf 12617752724) (lf 12617752724)) (node (lf 15235342531) (lf 9150666050922397696102) (lf 15235342531) (lf 15235342531)) (node (lf 16175177957) (lf 666609717644263436) (lf 16175177957) (lf 16175177957)) (lf 1116991672695062580))) (node (node (node (lf 1597579) (lf 123154362876000) (lf 1597579) (lf 1597579)) (node (lf 101166211170440) (lf 954873084648259642) (lf 101166211170440) (lf 101166211170440)) (node (lf 112713566560397) (lf 1130514567211335702) (lf 112713566560397) (lf 112713566560397)) (node (lf 7919616062) (lf 101165136347158) (lf 7919616062) (lf 7919616062))) (node (node (lf 647185) (lf 13422641176) (lf 647185) (lf 647185)) (node (lf 3557187619) (lf 126457259802710) (lf 3557187619) (lf 3557187619)) (node (lf 1777753) (lf 1130507971483648042) (lf 1777753) (lf 1777753)) (node (lf 3309873) (lf 1071953479477887014) (lf 3309873) (lf 3309873))) (node (node (lf 117108525670533) (lf 8412670146501176623132) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015911276715) (lf 1035944469642133588) (lf 105015911276715) (lf 105015911276715)) (node (lf 6913040483) (lf 6493929528659879837704) (lf 6913040483) (lf 6913040483)) (lf 85771235459100)) (node (node (lf 14966579351) (lf 1035953265466703916) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311491) (lf 1130507969201946632) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175186156) (lf 8191093036038052151308) (lf 16175186156) (lf 16175186156)) (lf 1080966174479351866))) (node (node (node (lf 10000343173) (lf 1080990363466727526) (lf 10000343173) (lf 10000343173)) (node (lf 102266259726474) (lf 8486484160886587736122) (lf 102266259726474) (lf 102266259726474)) (node (lf 14966972619) (lf 138002265882650) (lf 14966972619) (lf 14966972619)) (node (lf 3293449) (lf 91262015504410) (lf 3293449) (lf 3293449))) (node (node (lf 1302663) (lf 125351037157400) (lf 1302663) (lf 1302663)) (node (lf 3557179412) (lf 126457259835494) (lf 3557179412) (lf 3557179412)) (node (lf 136904298930377) (lf 134706147754032) (lf 136904298930377) (lf 136904298930377)) (node (lf 3342663) (lf 909828291207708714) (lf 3342663) (lf 3342663))) (node (node (lf 86871553228934) (lf 1026906484061798428) (lf 86871553228934) (lf 86871553228934)) (node (lf 4362592303) (lf 1117015860944044118) (lf 4362592303) (lf 4362592303)) (node (lf 57181383196708) (lf 6494019600652427411464) (lf 57181383196708) (lf 57181383196708)) (lf 1116978478823964700)) (node (node (lf 6644080675) (lf 1008916279774150708) (lf 6644080675) (lf 6644080675)) (node (lf 8412670172895966150788) (lf 1103472078054785036) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2007219) (lf 999876090070286348) (lf 2007219) (lf 2007219)) (lf 116561655423060))) (node (node (node (lf 1630343) (lf 1116978477548142616) (lf 1630343) (lf 1630343)) (node (lf 4228243499) (lf 8265096213702441074752) (lf 4228243499) (lf 4228243499)) (node (lf 6107603027) (lf 138002265882656) (lf 6107603027) (lf 6107603027)) (node (lf 3227925) (lf 122052770775066) (lf 3227925) (lf 3227925))) (node (node (lf 270353) (lf 1117018059967332376) (lf 270353) (lf 270353)) (node (lf 12416508055) (lf 8265123241897275113548) (lf 12416508055) (lf 12416508055)) (node (lf 137453652033738) (lf 138001460822078) (lf 137453652033738) (lf 137453652033738)) (node (lf 3228009) (lf 1071965574777061424) (lf 3228009) (lf 3228009))) (node (node (lf 50031738707987) (lf 126457259802668) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115691389105) (lf 1035947768177016922) (lf 106115691389105) (lf 106115691389105)) (node (lf 1108012517094375590) (lf 999873891047030792) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 131950724382764)) (node (node (lf 55528894275589) (lf 8855392017465150701620) (lf 55528894275589) (lf 55528894275589)) (node (lf 119310502125765) (lf 134700106776596) (lf 119310502125765) (lf 119310502125765)) (node (lf 2023543) (lf 101165002129428) (lf 2023543) (lf 2023543)) (lf 112157300195339)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136348502523990) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416508069) (lf 8855464075059188760628) (lf 12416508069) (lf 12416508069)) (node (lf 120410416439491) (lf 137998775877654) (lf 120410416439491) (lf 120410416439491)) (node (lf 136905573990584) (lf 909828289731313684) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 81000833945388945089052676) (lf 102261695397912) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 91882494649641645491191824) (lf 112163608510540) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1098997070630109332) (lf 1130507971215212582) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3227943) (lf 1071953479343669284) (lf 3227943) (lf 3227943))) (node (node (lf 29139004465171) (lf 837755299711893532) (lf 29139004465171) (lf 29139004465171)) (node (lf 2039993) (lf 1117009263874195540) (lf 2039993) (lf 2039993)) (node (lf 1843297) (lf 16846274664) (lf 1843297) (lf 1843297)) (node (lf 123154362794008) (lf 15973417064) (lf 123154362794008) (lf 123154362794008))) (node (node (lf 1302559) (lf 126450683002924) (lf 1302559) (lf 1302559)) (node (lf 46734412128323) (lf 1103464381204840456) (lf 46734412128323) (lf 46734412128323)) (node (lf 132507192058063) (lf 765688905285713932) (lf 132507192058063) (lf 132507192058063)) (lf 109963646132282))) (node (node (node (lf 7158066364012550996100) (lf 1117015860944044043) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 32438747504683) (lf 1117002671233892410) (lf 32438747504683) (lf 32438747504683)) (node (lf 112713499443340) (lf 134706147541014) (lf 112713499443340) (lf 112713499443340)) (node (lf 3195139) (lf 7969741119849947774998) (lf 3195139) (lf 3195139))) (node (node (lf 385055) (lf 1080976068271767576) (lf 385055) (lf 385055)) (node (lf 1482931) (lf 1008926176720978010) (lf 1482931) (lf 1482931)) (node (lf 66526963769431) (lf 134701583761450) (lf 66526963769431) (lf 66526963769431)) (node (lf 3309887) (lf 909828290939273254) (lf 3309887) (lf 3309887))) (node (node (lf 954848892909928580) (lf 1008892084881113116) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1126003273486450858) (lf 1117009263874359380) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 15504023779) (lf 8191029983444245594120) (lf 15504023779) (lf 15504023779)) (lf 109961632899100)) (node (node (lf 53328528777241) (lf 1117019159478976556) (lf 53328528777241) (lf 53328528777241)) (node (lf 112713432342661) (lf 1130514566271811592) (lf 112713432342661) (lf 112713432342661)) (node (lf 16175169712) (lf 7453250294686092181516) (lf 16175169712) (lf 16175169712)) (lf 1116994971498381370))) (node (node (node (lf 11074117765) (lf 131948912394251) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131661) (lf 1026922976736215098) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040845519) (lf 134701180551200) (lf 16040845519) (lf 16040845519)) (node (lf 3244301) (lf 111055640723482) (lf 3244301) (lf 3244301))) (node (node (lf 1695903) (lf 136347495612440) (lf 1695903) (lf 1695903)) (node (lf 101716973625493) (lf 136352864600170) (lf 101716973625493) (lf 101716973625493)) (node (lf 136354006204616) (lf 134703463465030) (lf 136354006204616) (lf 136354006204616)) (node (lf 3178833) (lf 130854233129002) (lf 3178833) (lf 3178833))) (node (node (lf 18143619768329) (lf 1080949679992946716) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953575611) (lf 1080990361923141718) (lf 12953575611) (lf 12953575611)) (node (lf 1099004218327990436) (lf 1071950178929688584) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 112159246352428)) (node (node (lf 11476967587) (lf 7822338320538517733428) (lf 11476967587) (lf 11476967587)) (node (lf 56630687948871) (lf 1130496974353940492) (lf 56630687948871) (lf 56630687948871)) (node (lf 2023603) (lf 7969669061156398088212) (lf 2023603) (lf 2023603)) (lf 119860190339162))) (node (node (node (lf 1188959098322862084) (lf 123151745122328) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12819243183) (lf 981890277923536960) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 16443621408) (lf 14295916691) (lf 14295916691)) (node (lf 3277079) (lf 909820588183601184) (lf 3277079) (lf 3277079))) (node (node (lf 11879456905) (lf 136347495776280) (lf 11879456905) (lf 11879456905)) (node (lf 12819259543) (lf 1008918473831350348) (lf 12819259543) (lf 12819259543)) (node (lf 6510338139) (lf 1130525565414785092) (lf 6510338139) (lf 6510338139)) (node (lf 3187075) (lf 1071978768916791344) (lf 3187075) (lf 3187075))) (node (node (lf 85232590957989897410068490) (lf 112155958018092) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115624272048) (lf 9150666044325327929434) (lf 106115624272048) (lf 106115624272048)) (node (lf 66527500755045) (lf 666609712812425228) (lf 66527500755045) (lf 66527500755045)) (lf 109963243511860)) (node (node (lf 12148056197) (lf 1026919677798563892) (lf 12148056197) (lf 12148056197)) (node (lf 118760746303684) (lf 1103473178103300116) (lf 118760746303684) (lf 118760746303684)) (node (lf 974951) (lf 999880487445200916) (lf 974951) (lf 974951)) (lf 981901276059746388)))) (node (node (node (node (lf 1335429) (lf 1035947770391609434) (lf 1335429) (lf 1335429)) (node (lf 12416508041) (lf 1116991671688314932) (lf 12416508041) (lf 12416508041)) (node (lf 981896882577490058) (lf 1103475377260806166) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056381) (lf 130854232948756) (lf 2056381) (lf 2056381))) (node (node (lf 112710479093893) (lf 1008911876090232856) (lf 112710479093893) (lf 112710479093893)) (node (lf 132504104607919) (lf 116561655021652) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232775721031) (lf 1103500667102363686) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162411) (lf 130854233079844) (lf 3162411) (lf 3162411))) (node (node (lf 46732801187861) (lf 9150449837458353291292) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711688377) (lf 9150566961834990714964) (lf 16711688377) (lf 16711688377)) (node (lf 6510288929) (lf 6493884492663606050824) (lf 6510288929) (lf 6510288929)) (node (lf 126452897726488) (lf 8191327255104513048646) (lf 126452897726488) (lf 126452897726488))) (node (node (lf 6375612447) (lf 1026940568519524396) (lf 6375612447) (lf 6375612447)) (node (lf 11953868503918561476612) (lf 137997836353544) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1080995317645164718) (lf 130851279159308) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 102263910219834))) (node (node (node (lf 2483101701) (lf 125351439925259) (lf 2483101701) (lf 2483101701)) (node (lf 32438747488291) (lf 8265096210403906191418) (lf 32438747488291) (lf 32438747488291)) (node (lf 1695823) (lf 137999715434522) (lf 1695823) (lf 1695823)) (node (lf 3260675) (lf 972878684648833046) (lf 3260675) (lf 3260675))) (node (node (lf 1187979) (lf 1008922871206674456) (lf 1187979) (lf 1187979)) (node (lf 1532083) (lf 1117012567778066522) (lf 1532083) (lf 1532083)) (node (lf 53332287332377) (lf 138001058758704) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227973) (lf 130854233096230) (lf 3227973) (lf 3227973))) (node (node (lf 954862087519248516) (lf 1116978477548617756) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12685107357) (lf 1035947767908483158) (lf 12685107357) (lf 12685107357)) (node (lf 15504007331) (lf 972852292208558088) (lf 15504007331) (lf 15504007331)) (lf 981870490002604060)) (node (node (lf 87045020344130017658339344) (lf 837768493851426868) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125908377247941) (lf 134699302060040) (lf 125908377247941) (lf 125908377247941)) (node (lf 811091) (lf 1071953477733056524) (lf 811091) (lf 811091)) (lf 981890281211904064))) (node (node (node (lf 13221798021) (lf 1117024658312331376) (lf 13221798021) (lf 13221798021)) (node (lf 26391299309580) (lf 1116994970223198266) (lf 26391299309580) (lf 26391299309580)) (node (lf 7584096333) (lf 134701583253536) (lf 7584096333) (lf 7584096333)) (node (lf 3162383) (lf 909820588183601178) (lf 3162383) (lf 3162383))) (node (node (lf 1140957193) (lf 1080983764853276696) (lf 1140957193) (lf 1140957193)) (node (lf 9002839869819446395028) (lf 8412670172889455689804) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232909840411) (lf 138003608961118) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293521) (lf 1071965574374408234) (lf 3293521) (lf 3293521))) (node (node (lf 48930482233365) (lf 98963160465452) (lf 48930482233365) (lf 48930482233365)) (node (lf 864796144299262110) (lf 1117024657037197398) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 57731273252903) (lf 999900281473581064) (lf 57731273252903) (lf 57731273252903)) (lf 9328836652)) (node (node (lf 12013887651) (lf 8855355988668131672116) (lf 12013887651) (lf 12013887651)) (node (lf 113812943986883) (lf 1130512367516958732) (lf 113812943986883) (lf 113812943986883)) (node (lf 1859795) (lf 765693303332225044) (lf 1859795) (lf 1859795)) (lf 126457260105830))) (node (node (node (lf 13490069641) (lf 136347495268376) (lf 13490069641) (lf 13490069641)) (node (lf 16040452267) (lf 1116998268757917760) (lf 16040452267) (lf 16040452267)) (node (lf 1744981) (lf 134702523777060) (lf 1744981) (lf 1744981)) (node (lf 3195163) (lf 12348882976) (lf 3195163) (lf 3195163))) (node (node (lf 1812111379) (lf 1026906483658686492) (lf 1812111379) (lf 1812111379)) (node (lf 16577257623) (lf 9150611993433217990732) (lf 16577257623) (lf 16577257623)) (node (lf 6376087631) (lf 1130525565549002822) (lf 6376087631) (lf 6376087631)) (node (lf 98965375057944) (lf 909834889216999492) (lf 98965375057944) (lf 98965375057944))) (node (node (lf 15944730714125) (lf 112157300195372) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033730115) (lf 9150621011627589025888) (lf 5033730115) (lf 5033730115)) (node (lf 1621361843598311524) (lf 6493920523659648335884) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 1008905281637974068)) (node (node (lf 1026919682161262724) (lf 1116991671688151092) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 118760746287240) (lf 138001058529300) (lf 118760746287240) (lf 118760746287240)) (node (lf 2040055) (lf 7305649324896429572116) (lf 2040055) (lf 2040055)) (lf 116555346771979))))))
set_option maxRecDepth 524288 in
private def p34185 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16942d0855d0b4e3dc480e503785020a1430d81972075305e81b8c130332305a824c0bd1fb61a82823c61919663dd46585045811a09f430d8253038e3fb2821c6f50d2d4106346864b8dea192a81fcc9d1eea326a805c063017a402c0a5503d855a0b3281dc31306bd40e61f880808c731a8431c86951f9140de0cd81a11879195637c86549f873f0c14a503580ae028231ec0bd0cc618f434b8208a067021c03281d1203a091434a86f90d4140c6032901ca05f114c80b502d80b20292802c08b009a0282322c61f009a013c0c946438d9e02f432286688c6b1a4c34d86350c86191c3669004a057198c05e5005a00a01da814c0bd07b6198c813c6f50d91409634d86eb0d99408e0328067193540860e38252a03f0bac66f501d83a20812632c0ef18c9406e06d802b029d4066084814ea02f186428a50159eea33fa7fccfd11ff1404e0818c42a02301cc0028144852f0a5c05e46ab812a0a4c32a86f90d55402680480bca01f1bd433a500d8c3a16c2805c6750dea198a804c6651eca051214bc667052e1abe32186aea00f06840d28c30a00b00241ed5003810a021c62150018dee19ca5fac08b02f205ec050805517e93ffe031803f01ce055c7fec0731f7b02f47de86469ff7129c0a54ff985d232b27fbc6f30d0525be30f861b018625ba7facf6f05253fce05e8ff18cc63fbe31e86971f913fb61348feb80ca3f567ea80bc8ec31d843494fe9834205127f3c6f70d253f9637c867e9fc7113c28a4fe18dee1b127efc44300ce069405e865f0cc618d431e86d70d92118427a83d89fbb19fc7edc6f90cc10a061408ce48dab1a0c37986d49faf1a240e04fd59faa199a607cc0f02fa022c5f34fcb8bba1744035806d060d0a067e88cbb18f20a0466882eb05d230e4653806303a209b41108227040632345e18693007e039c0ab86350c8e01ca140cfd119760a0412a8c8d04ce31e47e5822517860bac1748c551872329c08181d100ca055c0a282030cee3f1e37986989f0b0514039899f8ce61d8637b86468cdb1a2c307c6f90cd90a064cf860f0ec23f5c7e38fd119760d2461c8281132317e431647618c321d8c3b08fc71fa232ec06181b1035a344c61c8c5502063e146848f751a06129c4c84fd18c363f360468fcc8c1f3f4430d86190c1e344c7eb835f1fb3036428a42818502040c62a4f5d811e3d72307c60f09be31527ebc31319c90a06031861b06be0994140814b194e19e40e88fd584062656321869a8c1f13f4307899513323f4e29885869fa306c468984fd09ee149c4c94fcf8d3602f432186669f9b09f41274fc798aa06847e34fcb8332315205ac0b7016a3f260e882029f8f267c61c4fc585263f0e05e8fbf8d523ef637b865e9f6f186407882930d5218d432f80bd0882110c4b84f8598aa31e46078997010a186c30c84df1346258c12081730cfe18e433080ef0179303e0bc817b02fa303c5f389a180aa02824cbc619089611244b8cd031eea3422307c60f0ba2172418b861092df0de41af460f8c1e18742ec85c90aa6265c4b785af12e125be68b85c90c3a17642a985d10af225bc2b5856907de3e124b8c61912e21dbc4dc89a5076a0eac7db898092df18644b78767136a26841da83ab1f6e25f24cbc5d90b9218742a989730ee618644d389bb076a0eac7de460f8ba217244cb8fbf0c1e25ca7e0c5f70c593efe30e86190bb217442e485530c1e0ed41d589bb134e1dcc7dec9831f6f107c2038d08932f267c4cb4d0f83f23dca4cbcfb71a1e18742ee85d90ba2172461c83070aaa345c2b58619132e12842518d131a0606c42298514932f18744cb8579133608842d94fbb8be218227dcc5f10c593ede1748ce4933f0bac6724995869218c430c899f09fa26527dac61b050a169406b835e9f6718747d8c2a30b6d3ebe2f583b309293eb62f384cd0c1d3eae0db85209f530e5421e4fa782d2060a7d2c5f10c5d3e7e2f68f9e9f4711b42434fa18bfe179c18a86109f3f0adc16e4f9d83620d7c06c8512863f17fc18f4f9b8bce18427ccc1bd0a413e5e0ed80369f2b06f41b3461383760d9a18fc5e7063e184a7c9c5e70c1d3e4630d8333066a0b14126429f854e0a7c06d4f8f806200cc2a04f8d813a06427c5c1e104fe09327c4c5d90b963d1a7c3c27d04953e162bc821112dd3e0e13d824c9f03164c1df84349eff17a424a4f7d88da12127bdc01d00660f227bcc333066e02340eb827d04993dde0eb824a9e9b0e2c7a64f75811e11341c584209ee717b418c834105b52c0e084813495fb2bf458185750af62c12581cb090aee2c0a57ecaff15fa15e457d4f71852a3dbe3498f6d8dee1aa219bc61b066d3dae06180c70a193da603783e49ecf1b2c7b2c6f30ced3d8e19e82b905b53d8606680d3006d076e0ec81db0bc93d7e037844d07c93d7622784209eb716bc2db82791eb3115c06d4e25821a11f2710ce251bb2128c71046158bfa1852232c44108c93d5e08481368c2f133c30b4f558bce185a7a9c6c51ea31bdc36b4f4f84f2168a7a6c08f089a10627a5cbb709be2ef2287c5ed03f2156a285c50f01ae142a7a4c1fd03ea00da7a3c3430c4d3d1620384e29e8709fc1274f4183ba092a79fc4070b153cf620384e69e7717d479cc4bb0c153cde23a8477006d3cd630585bd05993cce27a8f3188e2138a797c28f04b9) (ReplayFast.packedGroup 6 0x32430d80d50cce093c6104c139f9e0812333c673112e30c48358c1d211a304c042819701ae0354030826d187216942ae86670409225e0d781b1112d423606a80c90c36071c0e882531841408606b80d50b4a16842ae85a704123dbc14c4fc784a63182339c673212240847e38c3ca04306c46354fc7828219cc63885dd0ba20c2c84686731f8e09b47e88c609f8f01840818fc718de112404281972042199e34d86eb0cce03ac05e4fc7832e035c06a80c90c32186c7ba842118da00d425382530296318433b826d1f8e3f22848c1410bba1744847c349061542363398c5c944713f4511505580c24152844c2711f09420e1928354a0ef040c0428c9902e10f966248103010a05040d9815701ce035c06780c900c2186403a86470dee18cc00b837b0842142c675852b06fe0e046738ce907de0f92808c0e700f3018403c4c998c3219fc37c868b038230fe28b850a8ce7055c0cb8061193230fc620904d0ce61bdc3239010a0ab00fc039501181ce030c064806100e600e401d80a117a530fe0ab80e7032e420c8088c3f20aa41dc621501182ae039c0cb80d701aa01840e490110dd6315434d9088a117055c07382691f09420e0308157032e413433b86f30d3219cc37b864701ce035c06a908300e6001c01f90852113081c843c55d0b49421665d90551919420e0ab819701ce41de1368f849933326430f819100c2055c0cb9077209a19cc37b86470cee1bcc34c815701ce065c06b80d500c23e14039826d000e081c82f855d0b4a32ea83bc15701ce065c06a8f8504da417c6214c998c3e06440bc815701ce05040cb80d70192018430c8c41010a040c82686730cea1bdc37a86470d0205cc8418c9d083a10bc83b8c98a10717742e884df194206c4185508180c23ff283fc26f04ce330283ec0d701aa111c67f8d1320f7159c2d2507980c241de02080749ee318647b8507586c60a62839cc8d042e3392838c51d08cd408606a80c90c363f24101902118c13e1603090110dd61a6c1018011000e3e12837d02119694046030864f0cf24042836cc6f1eea31b235ac6f30d6941ae30c8449089630bc7ba8c2c9fb7005c05e8fdb0c6d1a9e37586a6a0d306b41814f77811a3dda833c10920c5419613c85a4a0c3418462a505583ae4152831c06b035e053a830c32519751afe37a86be8d9f1ae4367505f8116417630d824e8d0b1bac342505b8cc202f27eec325017a3f740b84f51817a119c7a8865ea0b309e42d75057811a26fa82ac61b04a302341285053a08206fa159c5d90ba20aca828c32502e1413e3258656a09b040c0a25035864a090a819c47109ea1392806c27706bd3fb604382429edb0d341b249bf8c3626fa546c06101ce066c0df814514bb403c34646a58de61a9252bc6e10d72197232dc6a70dd6196a513c08b01ea40d24dfc1dd04f6094a4dcc46f0982121a4b4c6670179259615682ce90f7108467547a98c3a412a34fc69f1eda0a4a196c2ad065908de43d87a9046e312430f861b12ca0d344b4831306e126d6032861b1f92080c8108c42912f17742e8830a90f71ea411b820118891eae1b78c468f5308dc3d490130b9217443d5836f05463f444dc8c4310f608443088c53136a15e44dd487b988209b4819855d0b3a0a023d5c2370f5230f480985dd0ba2186c1af81ad18261eac18382271736055c43d47ab9fda0a023d4cc490f5217242ee85d90ba218741a6896905460c4c4dc8303042a08446298555136a15d44d847a98c362592159c56b0ade11542d04237856608dc2e485d90c3a186c6238221187e155452b81eb061e26fa31cc21506050ace6238c45046e225c624861b0c3e2a341598c3f04aa310c13f900d14ba0a3c1ba8a26856708dc44b861b0f5a085c1598c4118923114135861b0f561ea431c8c42951b09ac30d82370f561eb43d4824f1886095461f8217188218e60e88639048d225e30d8fd11886311c175904f112e30f460981571735270e2fc84f90c5d0ace0eb8250846f0acc11b861b18860234127827f18a908de11b834d1386311c827821704422e6c6208c53188a01840748fc90d261bdc35485a90531270e61f8c470b92176430e855506260c3c4e181eb15190cae10b830a85670ca419582b3046e41345cd8c47209f089c1128c4504aa30fa826cc4900c2021c30d9013209a0d7c0cb81ad0362304c6288c3d01ce055c0a286770de6199422280bca09b0c4c6235013850a0a027a5cf4b17353ece30e8457209508067e882011f660a1c14082850bba174430e861b060e06b41af836120261154825c5b70b41404e81d80f1202540fe2b785a4a077099c1348c8ea027408c14986ad0dea1a5c8098fc91929404e8118c8f196208242af8cb89f670a041428fed04223ecc2ce4ffb80c632d4658901303523fea81bc381002d3fb61088fb484033f441008281050a0bac7f680d7032e06c42d285a12006169c10886190bb2174460e8c8f18ba32842b7806304ce03b47ba8fc3089232727b8c44b089240fa5f8c0f32009268606180c913412fb65f88bed178e05ec5e54bed830205f45f64bf197e230f40bf8bcc840340dc1408fd101e20a14134820100ca17642e88fed01ae06c42d285a10b4e15bc80183d31ee23f0c823844919693fb630d903a852f16742d285a7087e0a5a7b8c28504d201940e88fed087e)) (q (ReplayFast.packedGroup 6 0x10742108385087a01ac0d985a101b603d42db4c6999d60bac66d4bd189be05b4042861b064a31a45e8808d137e09fc12981c719323dc630d808d04fe094c01a861908a2108264cc06119f6327422a80eb088a09c42d28c858aba304a634c32502da303e22584df010a06cc30c861d181e2686030861b196602344df827f01d62682607c08f08a210742108423006a0dec1c2843d181e31660428c2d81d63f7a607c61b04ca09ac06d825301ea32aa4d0c253193a075c1388c850ce702f401f8672836703ac0d946679a26129c61c43e5864a129c52241b38cce035c06a83e50366313483d8c548367065c0d981b1035e26846078c591ee1303e60789a181aa035c33381b320f6268461641b38cce06cc63480d501ae0f941408c82836731a433383e51f6e06cc82b9003032e018405e828119314146030800900e9326633086f90cfe400c0cb8c0f02ea32ec1928cf0981f030c6078c7898d3199c1f28fb720ae400c0cb80d701aa018485290a70dc206b435c8c830cd319a405e4beb9862137c61741b387ca199c0cb80d701aa06cc0d881af17d64144616907b18b333c41928c3918d231e2616c1af03620f9433390572006065c6368c2d18b2055c64c5051a0ae32c483d8cba9907320c1378ce920f633c2641d057195e32c483d909a98b330b46588ce9020641425f5cbeb13420f94220897093430f9433380d701aa41ec4d04beb836606bc0d8866720ae320c5f58c05a13633c25f5c1b3036206bc641866720ae400c0cb8061017a198c37a867518f205e40d7819700c205ec0be904d18b22faa4d0c17918da05ec0be8c0513422f7a7b8c66720ae32ea641c17907ca3dc433390572006065c06b80d520f631b46168cb119d205f41378bdf144e3ffc64141b3a0fa06cc14090a78cce06cc17483e501ae035483d8cd8a0fb199c1f28fb720ae2f44801819700c206b4851826f017a197c37b86d7214a344c1f290a69f6f035c06a86192152265c67f907d1f6d42a683d844519fd429e26f89718c3225c2852c3e50cce035c06a85a120f6169c67f907118d9428e30c8ce919da3dd426f8cea97a3411c26f8cb487cb428c5e883e5214a06c467850a5850206ca851cbd107ca06b46784bd197a20f9462a4bd18cce415c1f28bd119752fe6630817b17f12f461928bd098b326845e44bf580c2055c0a34bd18cce415c8018443032e01841f2909b017a198437c867f0cbe1bdc3238f710186085403b8005007600fc0b88c5917ea2f4284cc06121314286030803900ed427e2538c2ea13709bc65d5099817a197c37b864700c241de020807698d3055c83b43e588860f9406b80d50b4a157433390570192018430c8c6921320f6c1bd8381084231ba84cd003032e1b2437a8663017a41ce1378c6098d3018406480d7032e199c82b900301aa16942ae83e5185616842d3861918d2119c28b90730d921bd433180bd04de142c65a507380c218641ed83810a1641ca634c0610192035c0cb866720ae400c06a85a50aba0f9484c8c2b8c321b6c37086f50d721b2433483db017a0dec1c0826f10f7108465946c58a3a3d421f2c66707ca31241748c4687cb0f94635866705d231a21f2c0d701aa16842d385a50aba018430c887b09e606c461583e507b61b14614c6f70dae30fc23343e5801200541f2487b8cce21ec67682e919bd21ee06b80d50b42169c2d2855d032e018443d81ad1852040c84d487b81ae032430c851d08ce1b6c37a86c907b60dec1c0887a9853199c0d982e91851427632586daa13701840ab84a7028e3d9c1ee4f719ee2035c06a861d20963342204c26f064a004c00a81770812091a7b8c0d701aa18748258f7118f141ce06b80c900c218646828f75084233fc1bd83da9f6f3dd46824f7181ae03547b885a10502426c7b8866701ae03542d0828120e6415c44b9003032e01847db507381ae03542d0866720ae32ec12a9072951b055c546509b86c633c27b8c61d1ee216c2826c157209930ae67681af185541ae32f80bc9f8f001c03b4f718cce035c06a82110b49225e83f826b195d199e7e38c5d01ce31040428667032e018444b8ca11ee202f432f86f70dae035c06a906b21331684837c5a720e13f1e33380d701aa41ac2d2855d112e01847e38c5118e20214073906f01ae03542d286190bb217442b78f7508823412837c197017a198c37a869701aa032430d8c13203a41ba7e3c66701ae035483585a50aba065c06480610c32186c7e38c3d01ce111484b8253006a071c2108c130112313a84bd003188641b60e88c129f8f199c06b80d520d616942ae819700c2186404290971f8e03ac6098449089641b27e3c0d50192186c0e381d11f8d425e042866701ae035483585a50aba065c06480610bb2174430d80e70ade0f4c84b81c703a2094c82384490c79425e2228c129f7f02f41b18fbf0531424e1928a4c8ccf035433381ad0192186c849827104da42561278caea127035433381ad0192186c64b826f049e323a835c667035a41ac848cca704e233c2835c0eb0cce06b444b80d50192186c63c8cf11a2641ac846c24f197541ae62a8085032e01844cb80bd0cc21be433f80d70186032430c8325181e05c40ba801309be34247ba841d1a06108c7ef5015a02a34127eac0bd0ce7197c37b86729f9f01840428fd48ce7191c03b46678ce6) (ReplayFast.packedGroup 6 0x18640b581b31fc630fa7e3c08f0c3210841c28029083a187413a8fc701b530fe0b581b30c3230fc21f8514a0f70a0c83d506d8bb2174413c85a5205e15ba61fcc3f02d606cc30c906d0a293ece30c81b30a22145c1418fb320ef09d42d085a708cd32160308c84a0db114c22b8d029a0f01840048076987f05ac30e90771a0e30fc6848457209b0a0c8254d07a09a09bc04281a300c202f433186f50d2e41b464e901d0abe341a83bd04d04de02140d18061017a197c37b86d702d606cc30c907704ea30fc68484570b4214442d3851708cd30fe826826f010a068c03080bd0cbe1bdc36b8647064a05ac0d986190c3630fc2118407084e42843d68515018e115c0528be6a0ef0f4c0b585d90ba241b46848457207f09e481f506da09a09bc04281a300c202f433086f90d42197c37b86d7064a05ac0d98619187e101c123851503a2115c6534c3f8c3230fc230491b86c6246a82fc1b3202d3f667ec8fb6a09b05ac7f98cbb011a06cc30c861b0a2a036412749bf8cc61bd434b8cbb011a26fc65383492122018484281c9040540de13582711921407e30e827f20953fce30c81b31fbf115c28a4cf784e6417a0b5c16b19ee344a7e5c08d0c363dbe139824e9ea716a468b4cf782d633c40b58cf71ea606940428f6e9f8f03d421e4f6f81d609bc4cb8061017a197c33186f70dea1b5c36486191eea340c4cb8061011e186427e84f707b211841bd8423083d33c61408cf09ea73d4c06c826501d605ac30c8cf7011e10841c28997034a021403080bd0cbe1bdc323806120ee33e27a9c16b19ee023c30d908c99ef137c0b58d0882db32740308fc882d718640b6816b011e3dd4228841d084233fc211837b070a33dc020808500c203ac2218f5304ca0a1467681a31fa93d4e22180eb0b4216942d3855d08c63d4c0b746778abe34420b5c16d1a0a021403080eb088205ac1328283050a09fc6508ced196a068c7f9416b82da05ac7db8cb50cee32260cc8c7098d30a647b78fc88cef16942ae816d1a0a1104075808500c20a9c676867718b233fc83d8ca104da41b262cc44100c20e041ed42a78b4a157422080eb010a018413780bd0cc2198c37c86f50cfe1a843648697081205bc67f907b203a32820b7c06107b505ae0b68d05019a031c22a8cff070205bc676816b196a0a9c80f900697a33f2434986350f531bdc2ae86a917a21672153c61b03660d7c0b68d0507021104075808500c219dc1ed855d0b3a169c153826719960dbc66f42a7888202f432f86f70dae0a9a33bcd05088203ac04280610d921b2c37a86f30cc619dc05e826d19420be4638904d17d505ae30d80eb010a01844df82531942071c0eb8c89007e01dc32386f70c66005c0b58fde82df05b422a8cff0702031c066844101d6021403081a302de32d413780bd0cbe198c37b86f50dae1b241ed855d0b3a169c153c463084610942138cf7205a2f8a0b7c0610c3626fc1298ca103ae09c43398c8882db05b4142826501b2032c26f861902de428c675841d0842108c1bd8c5882df05b4141826501b2032c26f81a5010a18640b782a71eea1074210842306f61ea42ae859b0b4e0694042806101d61114616c0bd0cbe1bdc607c6d708c51ea60d2808500c203ac2228c5920da326a153c061193a03ac121c4451fe505be0b6827f01a2137c0d282a682db06cc30c861d0f5205b4047824282db1ea42d0816d02de137c0d9861b19d60d7c43d829f0a4e31bc4b7c51d0f4521ee30e85b6853f0a7c1b78fca8f5305b40b784df0c3611542288cfb18d22fac25384f70a4e291a0b7c1b30c3218740b7808f08a2090e20e842100521ea20b7c16f04de30b426f81a502da02140308beb020603ac22280bd0cbe198433186f70df21bd432386d70cfe1a84364869702e23f1c07580cd018e303c4b7824282df137c0d280850c3205bc43d808f08a200a42104c2d80d605b40d986190c3a21ec1378c2d011e114420e84210f53036c1c287a9087930b626f81a5010a01840758445017a197c33186f70dea1b5c3648697185a3f1e2d085a50b4e15746188cfb20f6407464e4c31888a03ac030846709ea0f72616c08509be03ac0d28061088a02f433086f90d4219fc32f86f70dae191c03581b3019a031c607824312de05c407d814e981f01847e3496f82f218744b780a1014e016421a496f888a2f8404984f708c121ee26f81a5010a05bc7b882a7981e411a0b7c445134105b60b6816902de0a9c43d8c2d050a25bc6764c2d986206cc30d896f19da0d7c1b08a8d18e12f462d3829890f721ec042861917a2023c228841d0842108c1bd903704ca0a1461690a2a06f18745e8808f0c32114420e8421070a10f401481b301b61ea607a87a897a321ec26f82a702de05a40d9861b17d633ac142835f06c22a34637487b89be186430d832517a2009c011802901a2034c129887a854f05bc0b682a712de407c6764fdf810a11047db8cb504da3fca7dbc61b19330234127496f810a186c1928cb5011a26fc13f8f7104a6328468281c703ae09c4644803f00c203ac2208c13017a157433085a50df2115431b903719fd0a9e30d806b17a23264851828503660d7c17584df18d2023c22880db0b420a9c4b74c9989be01ac5e8861918d2023c228841d0842108c1bd8c9904ca316264cc61d09be31a4047861908a2))) (q (q (ReplayFast.packedGroup 6 0x161464b8cc1190209a43394585820e0214030861d206e107605e816f0aba10262db859c86a7114406380d9019a041c042806120fe02f432f816f0dee157436b859d0b4e119c2318c35084633ac213842517ba40b4673429f88a2041c0b58085036601846558caf04d602f43308aef0df2129c33f90a91841041e0d98107053e10fc221844112e241ec7e38cfa820b0c94082429f820e0a7c0d190a4854f145461c429f854e041c2c2829f05d2417c66f429f854e2f2408381b304ea186c1af83490b0a05ac30c84f30a4e33c460e85a1053e208c11e8762854f16140838275010a01841538c83017a197c37b86d706a6107483d8fb319fd0d4e04280610b0a041c13a82a7190602f432f86f70dae10242c2810720f641dc28e8c6c854f16141a982a7083b06cc30c85151a250a9e1e9810704ea415c82f8ced02d601c430c861b196a0a9c192841d1a090d4e0839057010a01841a98c05017a102667884f313410d4e2c2810704ea415c0b5808500c216842d3840906a631aa210c4270fd10d4e27983530d89102608382750b0a16942ae85a10b4e415c27983d302d6021403080710c32186c29386290812318405e832502de10763d08a33083a1084615c3a707f118a630c851d20e2206c6154585820e16141748629050232e622a8cd8991329740e246298b0a18a41404c2f87b2004c1c0814b185d2f267fc81068c53161408382e908ae337c2c2810705f2115c2938349214a415c0b5808500c218643148bc9017a30741208b6518eb13e45a04c1d8c32186c52684f914892f262288585020e0be41a490a500c2198c37a8675179231bc61781570206129c0a34bc98cc61bd436486610df21b4c32f86f70c8e161408382f9018e03340b5808500c20e041ec840b094e108c21390a1014a2f22314c5270c323184610851d094e2cea2c2c1070b0a068c31445858b0a33c408390570b0a26fe602808500c202f433086f90cfe197c37b864702d626fc1928a5182ee001403b46298436334a2c2c10720ae05ac04280610c32186c22b845108aa30e460e8ce9196233fc67d832504de041652880bd0b0a18a433086f90cfe04140bb4c39834606946764c1d810a018461c80bd183a31d41378cd298eb041c82b8c1d19590d4e28e852706a530e660e845108ae041c13a865f02de1bdc2ae86d70b3a169c2338cdf08a2334c61ac4f915dd307610d8106881341cc63543538c32186c5268b6504820d4c657416f8cc61bd436486610df219fc62c816f214e33aa083c1b3020e10fc221901717bd041e08384090c3609dc0d9835f069233c45edc2a30b41041e08382810811041e204845717b6115430d827703660d7c1b7810719b12f6e0d28c88820f102430d827703660d7c1b78c9508ae102430d827703660d7c1b7810719bd199e1368fc8820f102422880cd0c3609dc0d9835f06de0214083826d17b6336c1c0866718b12f6e30d855f049e32e2333c61b04ee06cc1af836f02d6021436386f90da6102c2138cad19ee2f6a083c061017a197c33186f70dea1b5c3648697020e05bc00a820a820f09dc2ae855f0b3a41bc63a4105820e04142e244098cce10240d9861920fa14525fcc6f90da5199e20481b30cce10fc221844120da25c2333c40903661864333851497a7023c20e46678812115c848845701a602140d18061017a198437c867f02d606cc333832502ee03ec081814f1871199e04281a300c226fc05e4409810a199c2048bdf17a633b464b81a519e209e42d28fb70aba32bc13686a097bf1864222844120292f4e2048bd3212202140d18061134202f25e9c1a302d6021403086190c3609e42d085a50b4e15747db8bd31942323c1378325017a197c37b8a450dae13e42334bd38346021413886a180c202f432f86f70c8e01dc0038c128813199c2048ce908aa33c2204c66700c205ac204843f010a068c84880bd0d42198437c86d30cfe068c21f80c7019a05ac0428971137e102c1928423084a109c0ba8cf917ce05e402c80a28d43197c37b86471a0d10260d1843f01b20334042861b08a2115467d8c9b04e202f433086f90cfe1a843698bd3081610241278cb097a7031c0668423084a109c679902d17bd199e1e986671fc633c41e986671fc64244221808500c2068c05e83d31fc62686293816b0c32186c6898c79137e147484946678cce33b464b81a519e2110c0b5808500c211446758381134231642af8cee93431b1c36486f90dea1b4c331840b017a109c1368bdd19ee32ba333c443010a01840d189a1212202f433086f90cfe2f4c33380d302d606cc5fc4bd38cc61bd436486610df219fc0d1844302d6021403083d9002605dc19289be95df018433086630df21bd433f86c9214e0f624d0c4510346110c0b5808500c2186430e8527183a02f41378271134232846478c5d19ee147421c8bd3084e2bba60ec45101a6110c0b581b300c2198433186f90dea19fc36490a707b205bc5fc8c350abe32842538c1c986b34442538c34a153034c5fcc14f0346036406680850c3600c407d810904a605dc0b9832517f1429e0d1816b010a004c1c08177064a2682825c61d187f0a14825416b82d618640d98c3f0a2942960cc8c1705f231aa84dc619210b023c2104c3f987e05ac83ec45719e130fe0758c3ea07f01b413a80da9fc717642e8903e987f) (ReplayFast.packedGroup 6 0xa9c0b781051882311413482430501103e0b7840f083b0ba40828c46881f03ac207861b02de06cc132835f020a310413487ab1889103e1538105188a313c6208441020a313c044816f00c202f482286631fde310a153c16f020a06cc30d82770f560d7a0b7c10502de312214bc457052d05be153816f081e10342288296881f0a9c0b79037081a090e30c8f75020a01842288f7121360e146258c45189a3104621804101d201dc32386f70d26103c80e416f881a0a9c0b78297054e05bc81b8105036618646278c410a2a041480f8c43011231140748061053e090c628416f854e041422b829f01d6115421f80c701b203346228c4f189a09ac0b742a7854e10360828c54854f0414624840d054e04140d984210c5210747f18675205e2f7a20ec279083a168233ac279081a16942ae80eb020a06cc0308fe3205e3edc14f8c4104e2425a314c2790b420f4c20e8fe28843186430e808b011e2f2c21c8421189d10760d982a5207d1036206845508391036228840d0c52415c0828457053e10fc06380cd01d609e4621826f02df05bc2118425084e312c8168bca8c531144314840c8ce709c46474629820a115c14f843f01d63104138816d081f157c62942a7820a312407582a7020a18a4207907b1899103e30c80eb054e3f8c7ba862904f216842d2855d081e09bc043810503660184836829f17be02f432f86f70dae19cc3508c9c8ce7169c0758105046e101c231462984f203ac15385a10b4e16942ae840f04de021c08280610886417c14f80bd0cbe198c37b86f50dae1b246188c50854f041422b829f08aa114421f840f04de09e420e8105054e313a207c105081e415c62145859fc2191a207c0eb04f204140d9840f1fc616941e9855d1f6e411c6478089088209c4817829f0d41103e075810508a2115c22a840f083a103414f8271087e09e4153441d820a3132207c105188110360828c4e854f041411b840702dd0a7e0d58c5082df0224030816d017a157432f859d0dee169c607416d80c202243218c58820b03ac082416b80c231a2083c36314490416082844308822f7c7f98970820b04141408105020e05ac0d98619054e0414848808500c202f432f86f70c8e329c03b80071f9d05ae082816b020f415c6028cf10346021403080bd0cc21be433f865f0dee191c82b810682d704140b68d0308a630e4082909119e2041406c80cd0c3605ac12981c71f9e329a0b5c08500c202f433086f90cfe197c37b8647020f1614082c16d020e04140b5829705d232e20b5c10702d6412c042806108ae115464d8cff04d2069482280bd1fe232c20b5ccc508aa412a082c16d020e05ac04280610c32186c0b7829f20ae0a5c44b845708a2115461c8cfb19fe33a40828cb0853f05b40d98619081e0a9c0b6816f081e041c0b5808500c2186414f8ce9192e3dd480f826919d632bc05e81d10cc2321437c85a50b3619fc36980cb018a169c7e1825704aa2f746408057014a02842118179081a08f40ba429f820e18742db808500c205b40b7826b017a198437c867f0cbe1bdc323829f02da103c2d0827f0839103e04280610c36033406c845708aa30e464d8ce904e202f433186f50d2e093c7e48cb082df041c042861d198233140d18455203e41ec6558c91206e074464285b70b3505b60b7828102da06cc30c82a702de33c40b7840f20ae26fa2c2ccbb053f0c9414f440f82de02140309091081e0d4c05e440fa122197c33186f70dea191c34b8061081e329a0b7c16d020e187461f810702da0a5c0d98619054e05ba14bc61d209905be083808500c205bc83f80bd0cbe198433186f70df21bd4323867f0d2e0a7c1928fc9192d05be083829702de40dc1348c9682df05b40428061017a10747b8827f210e05ba20ec08500c202f433186f50d2e197c37b8647191e103e03b800704050a5e0838cc119563dc413f858482db0a5c1a9816d20ae0a5c1408c05081d0a7e0b5808500c2294214bc16d08ae0a5c61c82f9200d0a5e228845702da415c06c810702d606cc03086190c360a7c1af836105d20be420e829704ce18a45a0824114890a5e083808500c202f433186f50d9219d4617862919be0a5c84f46299996129c612441d87a632d46598c2107023fec253867b0d9e0f6214fc45101b2041c04280610c3a0a7c83f841c853f11440b6905701b2041c04280610c3a32bc655826b083905b60b6829f06a7068c678429f82da0d4c14f8235081f021403080bd0cc21be433f865f0dee191c0b58077000a33c4830817686a70a04848429f81b2033430d908d02db036408381b300c2186c22b816d016e069461c8ca119960d7c1b0829f17a232d214fc0d9019a41720b6c457020e0214030829f02da32846658269017a3fc4314416d820e0d4c11a816d207609b4648416d86a606cc06c861b053e0d7c1b08451020e021403080bd0cc61bd436486970ce605b414bc08500c202f433186f50d92198437c86d30cbe1bdc36b816b07023164207855d0b3a0a5c2d3823d08ce145c60e467380c2331c1c083d9197e129c1758c2486a7186c06c81b3053e0d7c1b080cd020e02141a9462981b2033430d81b306be0d841a9c24f00c232ac6478269017a1a843d4865e853f115c042829f194233b413886770d410a7e22880d9019a041c04280610c360d4c14f825303ae)) (q (ReplayFast.packedGroup 6 0x1bd435940bd8022186c13b85d10bba02f418381ad06be0a8c0d98280817b00447e880bc849f1bdc33e40bd8022186c13b836f06be03241758c17044e02b45d28ba704da02f45e142439f9208f47fa420b843e0c2a083c0fd02a2051205ec08900ca02b430d82790486110405e86630dea1a5c083820b038e07441298ba6820f09e4056855d0b4a11545e0855f176900460568011020e2e6c10f8c4682df00d41e74107820e00440568baf043e334a083c61f049e0dd40089057020e331c6378cb306c60c9433882971a11041e0b78011049e187c1ba810720ae01b42068cbb064a102410f821908421074079861d0116029481c8434883b187c008824f06ea041c10c85c9043e1744308816f04221072210c5c90ba2184420485d90ad21074079808b0c321874052843501020fd4314441d8bb2172430e8555087218f2206c6c90841102630c861d0c36013c026864500a62fb421d8915122e101c489416f80220a0c127861d04221022083d057020e0a5c0b7424f849e004410e816e849f00440568665002209d412784570b42169c20e9057200618640d186931966103467d826f00ce110c05e8c290cbd1a4e0d1801104ea093c22b85a50aba107482b9003043a02b45d38243176a09bc2208067070240a2127c011015a093c332c21d175d11968248246849f004482b821d049d107622a907a849f02b45d38325083908162ae80d50b3900461028c4f0022312481b8c45187a093c62a80ed18920d8c620806508ca111c6269021205d119604486e901da06740328fbe849f00441028c490c3e0dd46209037188a30f40768c4f011206740328c51088a02f432f86f70dae0d8c6288c3d01da313c11b86190a4e1474540840708ca16a46294205849e00446758cf119a6330463580ed192e09a403280ad175e186c3328457044a32040e486d30b4e405c06480d50b4a157410286930dee1aa414a825521291b4e22b86190da51ba622b86190b4e1b4e2d080d50a2919966358199010a3304076806504d233b422480bd0cca1bcc37484df0a3a264428246778b52119a270c4e10b8919d622985728567096c0718fc4849f19dc2ee85d10cea004412782b319a11b2619286c918f20d8c66846c98c32186c51284df1a2519de008824f0c3219dc6688fd905670044127816f18f2329c0768065206e068c0428d13132e02f415986630dea1a5c11282030392323233fc065040919de30f801106ea093c30e8cd10b6632ec192861b18f20d8c7a98a28849f186c1278673811a3d0a127c24f01ae035433985a08ceb06bc1854673802221ea127c011049e32cc1928cc70c3e18641ba8c6f06c63f7c338c6190c3628945118d048cc3199405e4107815a186430d8ba717562e7c7a58325020d093e1278c8f064a0044648861f0c32186c1ba8c5d06c6289426f8fdf19410ace2ee85d10605093e008824f206e187c30c837505663f7c07980650346021421083250ce6198437c867f200a19c40bc817502e2040c5f54673888202f40788c648ce303cc034861f200a40640c744218a4e18646558c61196a0d8c26f851d15010ace30f801106ea186430e843903223f7c30c861b0a4e0acc192842109be245451c8a4d144a258c04981bb17990ace2938cab17ae318465a842706c61474533424f815a2e9c19286191fbe1072008c011049e312462a8c4104e201946278089032e035c06a80c90c3616942ae8441056633dc1298bcb038e19c2159cc4f0882035406b85a50aba31040cb82b301de30f2159c27100ca425a127c24f056519c60728c128c7b18742d78be71a2e109c57e424f8bba1744127830a8c5314ac285440f80ca18f2127c01101aa032430d824f081d108630d8be318e205f42138912883b149c05686190c363d2c5de8b9f0a3a2932207c011035e149c2ee85d10606089c0568f4b177a2e9c1928c1c856702b41594353811a3dba14fc4711e8900467e58011053e0d4c62a429f883a3124207829e883b30e4207d02f0c510ace1598bae802317742e8801106150ace1138cd2854f0a6c06d4105853a036a008c011020a05be0568bc2820b17742e882270605004613c806b020a02b430e816f046e313c5cd8c3d01ee03bc0088fe301b640bc04584210a4e314421c84070a3a1faa0b7c27902de041480182a71fc61694817855d056632846828c7100ca074422080ef18250ace817852707a609e403580ad0c360acc7a590a309be03dc1928c6f12de036a159d02f0a4e09e403580ad0c3230741928baf18d603dc28e881b01b50a9e0b7810508ae0044153840d056603bc638440d81de31ba159c3250a4e137c60e42a781de31aa121c0ad01de2e7a0b7c0ad174e089c6564105820a09bc1368c96820b19cc657401188aa408c22b843f200602f4082843f08aa408c05e86630dea1a5c0668279002226d462040118bba1744181843f08aa408c05e86630dea1a5c33086f90cfe115c056816f064a004411382031749004600881d102ee327426f8ca083670acc2ce416f815a089c5d741058cc21be433f8caf1966310c65a84df215102b60b7841d048602b205ac6f30ce102b6153816f020a31046228fd1020a313c20780ad016e05bc0d9861b081a310c142835f06c205ac05a85a70d3616842ce86eb08aa15743668c59189918a622b8fe2881f05bc20e840f0487) (q (ReplayFast.packedGroup 6 0x18dc3244fd784ae07447f64fcf80be00da7e5c1cb04b23fb27e4c53d1f8f18042f24fc5818e03142d04f53889a3d4a7dfc2b7068a0b727dbc5891f670d247d6c23506613ea62dc862a9f1703d40524f8986ae0cd227fc4ff0c553e1e23684b1090d3e0e297854a827f17fc7cd4139827e007409c4f798bfe3e4a7b8c39509093dbe2ef85529ec711cc7d74f5f8a0e106a7acc47309293d4e1c583e687a3163c2db43c7878e00841e84f4b8bb2189a7a1c059085e3d061c283c89d0711cc24b4df385720cda68bc473093534461dc849c9a1317c46624d078bbe15542a9805f070e0f22682c1f3006d340e1a0862699ff0adc16f4cfb877e156267cc4f309d5212e0448087109533de257852299e715ec304484b8b16212a678c2ab059d33be29d803699db18942d74ceb8be2182a674c2a306f1339e24385bb0c153366097849a99a714ec29c803699a33ea42424ccb88e613c2663c5f50c153316257860a99830a3c12f4cbf823e061a65dc4b30c1532e60fc82da996b13241dc849499670d241b34cb183ae0932657c089010e32aa656c5ef0c1532ae298858c89cf11bc2734ca780ca1b3481389952056003433f4ca18c4a10d264ec38307de3da264dc0590145325e5e99085070a10f2648c6550d8d323e1c08c8d87b632162c28076820f010c03180e1190a041c8008652990b060404a435581d201da14bc26b06c625a414b83549907161403a4c819b5210ac7414c21812a30840e04c798bca076c01b853903fd31c62f5862698df171c3134c6d835a053a635c033021604341ba8c698ac615942f24c6584ee0aa2630c38f071a179262ec08704de3f7262ac34505b51196043826f064a1192629c7610cfd31464b783c88d93062c5f846b58d6a1b225f6cbed040d313615b82da98970fcc0404c49888a1b4a623c03b085601d4622d04f012d1ade80786b6988340047eb4c3f86be0cfc61c4c3d84da07440438fea98730afc19b4c3583623012618c51f08c130be1be83d89853053c0198f68984b070404b8c218caa1a2a60ec03b02fa01ca60bc67f002a0f6a609c2fd05ee1792607c45306e930161428f5897eb114c1f54beda04a0f725f5c079213a11825f3c1ad12252f8e28f8bdf80f22f7682081c097a30e0c5e6c4531ed12f2e06f803b15dd2f261568326978710ac04b4bc18b2610e25dec03b12292eee28f81c0976f00241ec4bb58bce189a52ec51b0942070452e814697631b4c7eb4baf806207fa5d5c48302452e9e1c18374974b191c03c4b9f80aa02825cdc55d06e92e6619081709727076c0ff4aef80ee1d843334a81807e01da533c6471fce080a528c55f149b0df41ed4a3988aa036a514c3b308692896018810f05ba07fa511c3b50b263e242a949bf8c9601e24dac64b00e926860cc817b007a01ca4cbc383079925c60bc8bf092df0e241c385e492c7015c21980a4922f0694369491580ea267c35b46ab81c6011412d86aa922704240a746a38d46410c333489782ae1ada43dc9950c9e01da184c0e900f10c0618085d706111eae21180a48f53192c03b424380ca090a122c26704891aae04186aa8567020c15946f980ca304a0b6c44702d905ae134816a8c6b019c31a46f783363ffa123c26f048d1bd604390348de703ac23046f1888a41c2377c26b20e91bae30d8f78820f066c08346e983362fd2372c19b211502b60568f4a8c2f179c30b407780c201da03ac06100e905c60428170840701941014099810602620b9c08502e505de042817687b7019c1ed4095810602521ecc06707b10f7603383dc82eb02140ba420780ca081a104c0650411052e031814a828f018c0a3414980c605220a2c0630289102e044840a812f020c04b409b8106026a31dc6f50c751b8637a86ee8cdf1bd433746d38dee41aa319c6f70c651b4637b86d08d731ae437846c38d721b9235ec6b90dc11ac635c86c2856b1bcc15a468f8de61a3a31bc6f90c6d190637c86bc856b1ac415a40178c82005a31fc63f002d18ee31d80168c6f18dc00b46338c66005a039c0e700c201ca364c325034609bc1aa466780ca199a35bc10300c63fa2204c19908111ace2fe8fac8d4b02347c5469f811a3e0a34dc08d1f0d18562f386148833023c20c40a9811602a2052c08b014915562f4855485bf17b416f42e18bda0b8220dc08f0835107e047841e84970234125424d811a093234bc08d1e810cce30d8332892f17ac24b44eb8c3213aa276c61909d913be30c84ee87cf01bc1f3408180d20202051c08b0145029e04580a6829f01ac0a745538bd2154a2adc5e90ab5155e2f485568ab317a42ac449d8bd6127224cc5eb093112562f58494893717ac24d42dd8bda0b72171c5ed05c50b6e2f682da8673186c19c43358c360cd2198c61b066113c630c84f087d301bc1f443eb80de0faa05ec40101791a4e2fe8f928d0b17b47b1468387163d7a33ec0ad177919c60568bba8ccb02b45db4663815a2ed232fc0ad176119160568baa8c7b02b45d34629815a2e62308c0ad172510860568bc0848b1a7c122441d8b26189a206c163038101ce82980728813021407f817b02e1028604580a087db0fb40be817b1b110fb66d4817f1be5091e04381a3064a091c0b8437580de0fb2123c2470d4a1a0a14bc6eb0d6d06ce13880650346420c0d98fc884a71a1434d41b38d2e) (ReplayFast.packedGroup 6 0x1c8c05587ef08461f6c0638bd308360e4427547db8ed21fbc2119019014a007c010804d00ae215c20d80d9089a09343ed876c9a731894408c4eb0bc60cda3edc7ef010a021c2c78d391cb20fe43ed81eb102134e6044808308591da604180870ed10cb604280870659215e01080551a2e107a41fc0c5018e093401a841a81571c8c3c28083010e02ac3b4c8570ed2163c892883e815702ac69c80850112021c72f4d3981561e14391907f03ba34e4062824d03ae0a9472ec0850112020c6ce80f3045934e63c280ab1a72020c04480851b39367e22b827f01b534e60ee87ef0846029400f804d00ae0934139822c81571e143f784230156003c00180b3010a02240418087089e106c01a80210716367c6cb8e5d014a03cc69c80770c8e3f841ed91278a6a16326cfc08501060934062827f014a367a83fc7ef08461db63b685950112020c0438261085a16340f283950a5a155a418c45319391c8e3c291270fde117c41887230a5520461cc875a8fc707ac83f4723a24e1f8c3ff8723224220423f1d12709921f8a894c11505a5447e26485228fdf0224043911f0b26162c3f7511fa23e20fc893c089010e162a88fd11f010e020c892c1eb04c1448e15f8302a2430474811511f995e1da288ec5f90c551e1604480870b161e1288dc4cd092a17547c95119867a0cc2092c483024932366468206a22f17842b7508982ae422288ac5e3060d444e228827f0b3d18d66468634a2230e647fa470d8e5a1c342598712a21f13f414f510d81ea0aa2569cb3307322c12565c5750af62b4a563cacd15962b1a602c06901e63012885c1c904e2080a884c04f1ead441e23984ea8d3f14fc01b440b86fe109420541dd83ba1a7a620c1a102ae310444b4fdf8096151c1d0459d807a3f7a2cdc59b01b21672882ce0d1a46088c6fd510384d603c47a8c5a91ea1016602c80a0a203021408181a11fb543fe25a84b909762c9287ec5f30c111b5620586d502e543ee2378484a1f313ac8424c258086309287bc6950cfd43d68598728a1e706a42538146a1e33a0c1e450ef851e0daa876c2210aa943ae0cd8072a1c7066c07390e2936b26d434650e78302439a874c08703a218da873c0e1012d30960c08c24a1cb177c24d509b877e3dbc24d462989e6149a056c4f301a601ac03480290c3218a484d84a7015a2022871c15717ba01d2870c25b0131437e2c7906ea1bb074437c50db83d60b4a818c26d2061436601280190bda17ac09d50d7857e0cca86ac0cf0a29434e2de82ce9c7b14dc2aa45718bda38f22b6c5710ba615b2727c19b1c9d43462f8862aa19f072485550cd869a3e92865c33f06bd432606980290b22106a646c015000e3232863c3171f35431619f818ea187163c2a950c1808201d41d086410c9142fe2978548a16f01ac03490b69923324404b4d6780de01ac0348d6b1a6e128c6b350bd8bee18aa85dcd5d02b234c285bd0b5216e348c03580692173054469850b780d642d40348d3ca16b42d40ab815d1ba942d66f781531c5d35060ab8e7c9a4f01ac0348d371a8205446934f218b463b167628f210abe3cb2859c317027d39e619e86269c7b0d143134d5b80de01ac0348e3d1ab6055c73c50b180da01ac15b8306a15f01bc03690ad8a6e15ba828c64d0d9641441ec50ab84d21be231ac6350cfd42a623087a98f521b6a853c04d01e60202852c0c7018a1692851c38508314286050909f867e189a84bc4df02ed25a603181a912d142561c985e4a12711441c9841a9f131004276490b86763e22444c4010b0d21a6444890b10d20474497490b8232047c46048899112242c08d89e8a03701ac80d509181260622846c61b0676189a845c57b1f75421e2668faea10714c42a4507f8af641f62a585b90c1141ee83685bf0b0d41de14082850b3941d62f88606a0e718940c8818f20e30154052506f8a6e154a7a0c5550aa6017c7a0506d89ee138a835c5350b0d41861d583bd006d417e02c80a898a7314c03b505d9daa372412b8ee8a0af046c8114db584b636d2829c08f09d930760cc8c1ca09f17f47cd47198e2a13d438c504d87321522825c58f0c4d41260f5903ca08f07e42aa50378b2240da822c4c9092940fe79d880ca0770d0c72a5039822a064a202cde902fa35e2201c403080a3f6a81bc08f011610e281ac5310a9537ae11e8da7811a369c81a817d02fe37aa81acda7011602346be817b1b4540be25e8ce6a05b101c2c35029811e37c2812d02520521bfc08f870ca053046c08c877aa04b1bec398811d0e75408e23684b5090d407e298823d080e163279ec11d090d395604581909be311cc2774ddf88e23cf26d3c08b011a365c72881811bbd323e2238c8e9b37366c80f8df102fe369a6cdcd9b1ca940860458e531b3206046f04d038bda340a194c2ad0651378e23784869b37378c0c08d9aa03f05ec0be8d828c87190c1ec501d933e051280cc0590149405e11e8326a02b077c0f085e4a00f17940f08336a00b022422486d2a00709c40d5902a9fff01547c54ffb84e63dda7fcc05101012b462bd8ad0959715e42bb8aca9feb14c42a64ff39fc60cda7f8c427084a36127f7c28f06c9320e64183d89fdb362c0ad8d729fd7137c2054fe980b604ea32ccff70cb2025a5d5c04917553f8e046827d01b53f7e07480749fbb03f40818d749fb3))))) (q (q (q (ReplayFast.packedGroup 6 0x485c5c151fb921a24044ac81eb23f60e54623843d050e024413152218c362e244a7833f1769486e8bb90c723d2486a90fca11138627fa90ec11d10c1486e30d918d067e2ed42758b5316f6485e2f185f909f248361999205869218ba8c6d0b312a145de863918d23ce45da8f5c2a3188d45de8f5833f031e04548bb51eba382252a8c6d0c7231a479e6848522a3bf186c8f5518d8802477c8f3918d23ed479e67584b3097a24da8efd1e723360cfc8ef818ea3d70cfc8f55185854a16d204ec09d2309431e8639205241a484490b921983d644ba90bd0b3137548565c192139f0e2d72908d0b31711483e0ee9122a41b047c8178ce7095e12cc2918b4aa41310f40488188a40b431c90284011fa648248f290b3151d482615f84012412047c16982cf0b82163411a825506ca482e1a48338a41342cc4d95205a18e047c902920785a60b3c2e185bd0912151c3045205a18e462e08f918b240333dc673518b823e40bc8c58ce6a18f431c9009203a166287a900d1c10a4e283a082c2a50209431e2008fd3218d47fe25989f4a18f10048358a130c0247fc8638a18a3ff180c2f891ef143247045054f93899e3e4a8fec39515bf2a94551c5f10c1612bc1fb442d95be024c2168fd3072a182c25783f715452b7e7e98adea2d707ac1cc916b12b247ee2a685bf0a5e12144a984af0d2545ae2a685bf22d6121249cd1fb23f224e467551fb925207ac86d8ceb09063fd28fcc399195610b412c9110a3ef0cfc4085095895e3e8a4d8c391212925fe4bf89b1073212242368998a3eb38f42b682150b6947ce0f28e3ca3e311ac2754afb95fe474457d4af5a3de047c81782d303d62bd28f7ccf70c1547b62288ceca3d310047e947698ed21db441591e8a3d713ac2e68626a3d30cfc8c251e7a38225228f2c33b23c70afc1ab8332a3c3180489151df822a339a88cd119049947760498260a39b13ac1c891cc8ed300c4019876892bf257c50a89dd0732476e049842ca38f471c5895177a2ee339a8ecc2110add475e0f2855aa3ab047c8e451d389f23e928e8c693095e43828e7c3930a81473620d913388a216ba6fcd1330ab1379e6f38df902fa36428e5c47b09d524e62598938a39342a424451c7895e12dc2918b22a38b12bc7bc51c388da0e6424251c1897a33aa8dfc1bb237b13e429051bb8716113420d482188a216923ffc2850b65139e042882109ce1ffa8dcc081045946de0948036a36b13f427151b3837645ba8d8c57b13a546be2fc84fd0c5d46b627b8fa4a343023c8d08036a35711442da51a989f22cf28d3c57b15ad46861c291a0a34b0f0466c51a386260c028d0c1350935467e08a8964a33b13f44fd519b896612f45a35199822a121a8cbc8dd232b17c48c9c4c10c1545fe014917ea3230a1c1b5518f896e2c3a8c6c2351955462e2598b46a31304744dc51878b860b328b2d1651421461609d8192a30708442b651818066008409d517f81a642128bec393210945ee2368b42a2db047c4b25145872645b288cc273223107860f09144a2f312cc5585177897a45d62598b4aa2e70d243165171876a41ba8b7c4f50a4145b61c28552a2d712cc49d5169a2b62dd28b3d15b16e5459683d8a08a2bf14dc8af516389c613f45a55161837606222a4c52f0aea15228afc5fd0ad145764ab811f16692c2e27b84f9161543a625f90e8a2b711bc836515989fa2d228abc1bb0a41455625e848aa2a70d343165151896e331a8a7c34d149145362fd85c4a2970d3452c5149869a270a8a3c4cf0a4540be08f902ea28b075c2aa51438966331a8a0c4b115610ede1db843ca27f122c242811f08da24ea89ec3b507f144ee2e082cea2730f0c21e513783ca0b4a89ac11f059d44ce296858ca26312c45ae512f823e0b4a896c5f30c1544ae25889caa23309fc2d850fd897a12c455a50e98962229a873c4d31f2522ee25b88baa1c3121c854c5c3059d428613f85a0a12f12f44ea507f897a12fc448505181d642a2801c61b214130860708c2094bb067c52e4c5d834631725f1c0eb17c511960d18464944b04245124245810e0912092c049024931060738c409dc315dc87e4c2581c2309273bc0eb20a1397e0329002881b039c2064c6b88aa31aa0b6c0eb02d905ae074816a980b022c6024e5d808a438272cc06521d132be0d2909695a315dc5684bc381ca2f0a623c5910b6d26860728c4690af05744d046f584de1bd2378c0ef0de11bbe07686ee8817110420547fb8086439a331c5751f0502b6067806900de198c30c80d3015a145433e46978572446213dc27b0d2d1d6e3fd8083010e09843ad47fb8eb607ac3fd484b8b2220ac42580c7014a34e4010841e909716444158d3917a520ae41f876d01491c8e02b81fe815702ac042808301121c8c6ce47ef83ae093413f82730b691e165e9841b08e60e1424d47238e4602ac3c247db844e16d23c2c083010e02146cb476d803e00843b4c24d01b2106a391c7850e4607743b487ef08461f6c06c827f08360e2c3b647db83ba1fbc211824d006a106c228844d0edb0224043856d224e212a055c7850e4602ac3b487ef08461f6c3b688570a4e03d43b48089010e163c72c8ee11cee1474657882a9cb303140ee824d03ae397242bc7ef010a02240438e5f0846029400f81dd049a09cc21180a5009a015c11647db8f0a) (ReplayFast.packedGroup 6 0x24e608a8cf0827b016c24d40ab815610b44bf85910156262409e8939165227b459b80ab131607ac7ba82cd0b8247f42a649af8b1e45124bfc13d127202ac20f8393072225fc4a78b3692ff24e409e80ab083e0e147ba8ade927325fc49c80ab0b222626899895d210925fe055893912bf107c4aec3910726253e2f3861b057e17fc2f24949885636ba49cc0ab085a47a449c813d23ce2cb249cd1e91271250e7998b1692830afc19c48bd99d6130c45e4939827a2cb459085f1231e182a497c5f30bea2d52494c5910b5d2426237846d168910b62c7842c920307ac75042cb95ee456c578413d815604f42c8841f17a6036401a824d0c4a30e209ec52701560b2c48085e7027a1004425894b22b6250a480c0ab05962404484846f23ce287c29184af1e7a23da484d19716e9240616580ab080223fc237915b22c523fe5ba91c116c90b2e165813d015610b429385e70802212c7e9894922b62502425c61b213d0b2e29380ab085a0b2a3b6c235066d18de27e8b46890308448f042cb827a02ac200863709021db423785f1109614c490382cb19d5212e8cd8cea89031004240876d9fa6212a240c5f10eda14c49038ceb09020b2e2e2848305963fd23b6d1c116c118de31b876d22b628423b6c46f0be2456c4848a0b067e14c42c685c5046a1db231bca0123822822273c1eb1e69076e08e8ce6827b02ac216817903b6100405584e711fe24048999085006a00cc01081ff027a44cc842838506f6180c08f8f750802149c908892903d637fc6fe8e03088a019c1ce82d10b860ac415784870c6e127c3638c2e9253268c4d48f331331240608f840112022dd42379169170633dc2434901823e1004480920121b624364d1915b13512406900886291ff1004502846f233a138a431cb6b22b62de20edc1db023e100489d858690972dec8ad8b6c907f171c2e5856890233344410476d85560cda0edc4011fa6076a3adcced1871076e055840103b610b68a291332109076e501846f09c613f44fb40ab8156076c2c8858f0c4a33bc3ad842d15c224c44c58093165207ac4ae8260885b076c2c88cef015610b42c791e9125d10b621681db0156163c8f490b3165910b605581db0b1e16448f491bb080226242f8842c8eb7076c055858f13d247a44f640ab83b616442c7840119de02ac3ad894f121a24048b5892a8eb716442c7875b12be047c86d811f12fd1d6e50a811f16a23e1c3ad40ab880223fc43191f903b6163c2c88cef015620fc47f918d080224e2055c863107e23fc0ed859119de212c05586250126047c8e58401197e06242758811033203bc1c8823503ba1db420d912704be098409e843f219e35ea431c8ff107e076c2c88cef135e163c2c8892903d60b4c08e8862935f20fc47f81db0b22163c90c811f080241ac57d85f115e923fe47f81db0c4a1004655895d846a204247fc1db0b2233bc41f895d0b1e23fc08f918b23a226ca4aec4011fa6257218ac2bf12160d5c2ff831503ba0c0a4aec58f20d626ba41fc95d03b6164415f90c90c4a29c4408833308a220fc1ae8fe292bb276c0ed84010b1e3f4c4ae4d0589f218aa677c7691a71276e0ed85910b1e10044ed840120d5276e4ed91f9142529c62c891bb23051d6e2938b7889f70a942db41dba39a472c04781db09f61d6c863912b12411d6e27d81db0802477c4988fd3125d13ee27d81db0eb51fe627c8b128eb7023c8e691cb218e10543e7875b02f216dc5138d05087915f61b5857d04c51d6e2ad8555078633ba27dc1db09f642cc29184af0802416227dd0b309f515f60c082d289f710048e681db09f61fe43ad84010afa471a3fccceb0eb7486c53a46e185460dc22becfd323d629c227dd02f20b213ec8e38b3689f7416483284af02f21d6c27d8b2d03d63fd41ca91d9154d13ee2f8860920d6169c8e2836706d60d3c1a8828d1fa643443fc8b210afa13ec370902aa38b06d40dd88bea0cb263c4c384b71309416682c8ceb166d41666758fd3165940be4f68fd313d1249625b89e283b74734492808f2396431c81781da99a341642db41dba39a249404791cb218e33440ed49238b5e41942db41dba39a2494895808f2396431c0ed892719d612f4491502fa05e148a895c33f09d6177c2f186eb0ab210bc0c850c78c360ed486390e78aa6156c19f85e10dd5076e8e681db0a4624940bc808f0c36472c863902f89ae16dc27585d50bbe43b47cd4a0d857e1dfe300830683b7076c30d91cd205e023c8e5892502f2431c3bf8cd115891dfe08f861b239a023c8e58179218e1dfc8e28a0c8eff43f43bf4cd18bfe439a506c11f0eff47c424341db8c364734817808f239624940bc90c70bd210542008cd11422283c3bf906b141a38f434985fd20de12bc1ca83c3090a00dc23581da99a344ac9018179082610042d785b704f2161c2d285bf1c7a289c668513d890e122c2e1839523ae0b42817d13d023e023c30d91cd239624940bc90c7205e339c8fdc4b3155544f6047861b239a472c4928179218e47044e750c7876a10f42a98bf10bc244f403790c69a0b0f0c68251d9887a2fc41ff51778a6e451e30091d8a18f17a41da843d0aa6156c2ef85d300ae31e2492d0c722ee47ec8ef8401231a3f4c4ac91471249486e84685cd09d547ee8bb90c7239a186c90d922123f60cfc5da84eb16ba)) (q (ReplayFast.packedGroup 6 0x2b02570c601042214dc2b54ac19582178c1994a7789f229da56fc40720d52b262c78bb492bb257459d8ac38bf22a8e8b988629507154c2ef853b0a7246dc24d495d95460efc541895c954725744d18a83867e29cc5738a7b89fa4472539c4071e7e243410949a38b26439a46ec4070b1608d446e8330931713f4868495d96ca2d2c2fc84fd125e18ba4abc589057e3eb24a9c2bf0b1e1bac71e494b8ade15ac288c4551ed1027619f808f013a113c288894981aa06c47c8409d85920272498c59322e124be1a488628b7713dc83685bf0b761634317890d846a2b7a47fc33f1219027647f809c925713f4315490d8fc6252247fc40110c623761a4821290c70afc3fcc33f06651da62c983bf20dd084e2c385b90c59027605582130ff202743b48863238242cc57d48639352252c90c8b788ed32cd44c58931165207ac3b4831521162cda3b4ca730afb0a3c2be42d185a20984165c09120710276109892b125e02743b4839109d61fe4200895710c60e64165409d84260cfc46e91cb082613ac2f183331956007c013809d06ba3fca46ec4010156084c495892f12a624348ad88ff11ba0c5454148dda2b60a3c1b581bd11b9255e3fc8213080224347ba840110c607ac2a68ac90a5a451a4a9c33f168213ac90b8b5a925f2c6c19f84eb242e2c4a495c0ab0ff2084c5bc8aa3170624ac4ae8768925726a40f58401125e2e04495866316f924ae2fe91f7082613ac0ee90a10bbe15aa3fcca7b0ff20e5410980ab08022b0c57089531346255c08f915512552b864d4894b23b62bda561ca7b0ff20e5410983b515862a948a08395227d2b0e59191d5129529ee3fc838504261da4534c5e90b26212a3b4c41f0ed247da4ccc28f1429257e0f285568ff32d4410980ab12be1fe44a989a3238224ae495831516d524ae495811f1f0e266422f8a68933306ec0c4899901262ba2495c45f1255268e5618953966a117c570493b896246f23fcc0ab04262d444af859313461fe430d893b06762ed44ac811f242524ee4af821316a21fe42c9906f12a63e1c49d8a7b037648224a9c11f12a62bc485e4afb92b2047c90a4ac3a2ba3e1c5ad47f98b2641bc59787f92179268e2c98ac3097a2bec2c99075227a15e44d1811f22e2254a57dd15d22792b0e57d8b3492bf257c5a88213011e2c8c4a5811f16de46ec56183f7095e121c2368b4a96df164c8e58b6f1706164c41785e90c360afc2ff843d0aa6156c02b85df18f12dbe08f917522792c6e2008b1b1e662c4a5aac5370aad2d46109895f140b47dc3b485932255257e109895f140a2d545e984511eea10045a8916922be2b225a8cb3722be2d425aac95f0b2610048378ac996a2456c5644b5196362dbc5974b41a2ce2cd257dc5931f7633ac2bc89a3097a45c45974a05940a257a109d1070425255e495845f12ad2bd64858357241d2bc627c893a957713e47d54ab184b60b4a551cb8121162de24d1c5790aa614dc567421381561004109892f13462dcc22f8af093472bd4836847108be2ba2109c9a307660e540558213154610045618abb20da16fc2388b51133207ac2a649a38156084c551895f1346126c5588b75210e2aea558c11508022bec843840120da11c45584afb93762e240f58afb05a1268e055840108ea421406c80c708a22d545b98b7513462d0427c831505522a0c1478ef696ab11ac8364aa395460efc1c2841e95473dd4200895f15462f4c2288b5516ea457c5644c398bee34125aacaf51e662dac8af8b5516df13dc85e4b6b88be2c1a57ad06d08e22d6a551c95f0b262a8c8378ac996de17dc63a862a95472a8c24d8115080242a48364aa38b263dba4afc401125f2d945a588af88e246d2216cad50af62b22109c42d140a0e1420f8213115e33aa109ca05070a107c1d983c1210a11448bf8f75011e3cdc4af8213125e182a502cf7519d62a8c4af49f78aa61f8e2f0853b195510b60558b81085a26a43f18b78929f17d43044949877e24062c98552885b30e41df8593087a10b45b59084885b0efc2c985eb018e10b467d85df158110b602b90028157149c055842d13ee283c2008dfd140902ae4fb80ab083e008401a842d135e07fc57a8bd3083e0e441c98fe3018e0084052838508a2253c5ba89bb17122c1c0f5890109ee25227f1c94f17053a8627b862e95eb02ac4fb8af49bfb3ccc4fd40ab815627dc6fe48af895e130c7d788ae90d7256449d8f3b10d5380e305895f896e2ac2216c9f7015610b46fe895e9bff13dc8d44dfda2fe17ac2c8884b2266421401a803300420e448d0442d8a4e10b26d7c21d0ad934e6300853f0bc910b68f4842c99ef0154678c0f501411d6e27e84f7169d10b63ad89f7080210b45b68b7b1e662d4a109c5df042533be19f82bf19570cdc199827d049930e620f838516d70e445604afb8b8641b24c4c5c31311084e2ea82130ae52bd620f838507222b04055475ba3d21d6a56fc34906692b0624a849b095e04545014ab997e210f23adc9f70eb528560dd836a8eb7285420f803517a6036412684510eb529c621e8bf107f1285605585271eea10042168a1507662a8a50acac115723ccc556498985a226242a643cb88e61254741838500ba0f2a505c53b03e61552501d0d30c1527de88380aa93d30e547fa49db80aa10f24c4c395022a126a4bfc4af0929) (q (ReplayFast.packedGroup 6 0x32aa45ec45113624212417c06f147120ae2db822307f11fde63083748fc70e5486147d9831e0644163c0550275078654f84b9114900a64a981e1058e00a234bcaab096a22a2163c33f05720cdc2f4861b0c4e2794276882b03210b164d184ee83fb144c276409d861e1a12014ca6900520b1c30188bd067e02745b285f1057218b454b834916c61804108830f22450276014809d058e17c40fe89d7164507f601482c70c0622f415c809d067e07f446e8adc83fb00a41638603117a0cfc2f882b90c16130446e88b4805329a404e833f058e180c45e82b903fa1f343f1882f058a009c01487d90d2e0d248d691c10fed20be04e82c7105e26a48e0845f15b526a68e08b1c905f0c54163447d861e0b7218ac4f721a10b1e3f18b3b058e11f45078b83105e0b1418a89a9069231d434b447d94d20b1c859809d166e2dd48988dfc858f2cec19f82c708fa280465c8b6888fb29a416387e308fa22f4579882708be0b145bb447d96763f1c57d89f2858f29a423e82c7117a2be419f82b911b90b1e59d833f1f8e0b1a63ac1dd0bfe0c44891494389aa0ffa23ec47d128622f415c8d0e92870c5423eca69013a11f44a1847d09ee41ec2038fe318e911f604e847c9f8f0cfc65cc2b919710b1619f82b90f9a0b1265cc31d19713eb60fc855688fb0cfc23e41e1867e0ae42c981e09f4b183c3634c7594d614840de88b883fb04b40fe82e096770b244a94a83a0c2154a4a9d0b312a529ce630856e940b0a3c2d549f7803e00c454143bd877a155a23ec2bf0bfe32ac01a847c93db047416749e5867e23fc83989d9818e144a4ebd1750c15254e04e88bd12a60cfc27982bf06660d2431849cd889e106a4a9ca0509d922f645e8953141202744f2914313e5254e04e88bd12a627c453489e1142211bc50f89cd1e89254e53488bd013a276419f89ed12a612f419f809d14d222f463a895392a6275a4f6d1c113d9276604e89e7228627d2163ca0f14e62762162c58f03c227dc16282c720c122f653488bd16762bcc5b4809d163e3e942588b449f4b2dd419f861b057e2a5c5b88ae508d612141ca90df08be2dda59dcb3b1f4a3eb42378fc71fc712c4576840722b53f1e57c875b1e893eb68988b829f4b31d459d4dfda1f62e0c583842522d12cee04e8b25166e250e5718407128522f66fe8b3b238222f27c8c21907f52b060eb8ac0917b027445e8b3a83b713040ed4b3b813a2c648a18b3a9bfb29a46fe8f91097a31d27c8c2bf1f220cfc7d28407066e08d42c685c11f593ede2c78e3c9f5b0cfc7d5cb73059d3e966758ae789662b9a7c8d17519d53d262c7855a9bfb37f419f82bf0be213dc9064ef786920cca701c1bd06d537f604e8add013a2c8c19f8a7298eb0cfc5bec46f090e2dce08a818e8fc729a43f14b6f823a22ca3f1c09d057e0cfc3f186eb1956007c01a83c90aad2cbe00f803507912b962f485371f8d2b260fd855a95332a644594ab7897a47ea554c593013e44e254cc4bf15892a0e09d90c4938f3f045994949939e425c4e448ff81922522359c4130869008e011833488fb00c423e86b28fc31f8487e8b41119243fc58b47e1954247ec56247d998ea2cba3eac8a915422b148c48ab68f9b00b465541f5829e0c0204ec8ff15060f141dc83b1077e0cfc04e82b902622b9417081f5165e1f343f087d90faa101c79987d0813b23fc1df83b90c360cfc5418a9b013a271a541c473220e13bc2278a8283c332ac0f0833693bb14d42c449cd89ea27fa47fc33f153223fa4d1c44f0a2523fe19f88ff13460ae4098849b15ca0b8423a847703fa3d240608b6e9347268c88d89a3013a186c19f8ac911fe271e5b989c7155227724e5c4f909ee27ca4e3c9c713962b544e64b73940227d44ec910f141d268e04e8b7d0262268c5b98c79910e33aa63ac0d10499221e63a8887097627d263ac4c3096e22125bec49d09b2126c23b84750bbe0cfc57289a3013a155c5be8f49170301a403783f896fb34245b94b7993fa3cec4474b73943e28244f0840722c92dbe0528194866b0ccc19a808d16012dae43f84b913392d4647084b916892d0626184b7114d2cbe19f8b0119552ca645484bb15552c6e740851d1e312c0616282c7006d2b96045819295ab101c7994ac184e60932544c1fb0aad26a65c089a91fde2a2254dc5e92095027619f809d153311cc814910709de113c4a4851295070efc4aec3850835254e20385ba8d6717a430d82c50a7617922dcc40720f5027604e83b9077e25743598a8312a616e454c83b908be2af254cc3b9077e2a622dcc4f7067e16e24a9c33f0c362b2455f84f70b7642f4203895316092a0e359809d0772257454183b915362aa622f8ad495370ee41df8a9a95070cfc30d8ac915ad1ace04e83b9077e25743598a8322a22aa254bc5351f6e3f02541c33f0b76101c67584b7152d1ace2f88e02813b1acc560895d160202745418ae515f713e488e4ae588be2b92541cafb1685027604e85930876027c859808b104e2a0a580c33f0c36437c5648b7116ea255e29a89571f811ace560895d013a2bdc27b833f1f021acc2dcc62b0c6216e44abc34912ad1ace58d84f7217a117c54d8b070d662c0258dcb5b15f724bc4e14af7867e17a430d904a9583257456090d109f233ac578c4c311952ba62618cea958313dc19f8fa50692) (ReplayFast.packedGroup 6 0x16dc2c784d10aa6174c2f0855b15ee0a8c14e82150442423a7f1cfe50c9113462c784d10b6d3d062f88fe289a313447a09155895e14aa7a0c2a315ee0a1c6758a371eda2992628c4d70a5513462c785b715ee0a9480c83530b1e31440fd85510446085411083c91e820e0c26887e122a9456e0d8835ea2ab3c3c7828ed11b8a35747848eb9088e157c06f826d0c6931462c785e90aaa17642f085d318a201740c651478c0215ba0b6c55f02d9431e8638036a28317842e9908ea27f017409d513d868a064289cc2b71f9144ce17985e4a26308f412e50b99d3a372412c8ed4a16b2dac4d64645a16a34f485c8d22840319141008610a2570ec423a849a9d8f09545e44e8d8b1e15526dacec71b6a3a3251ac08f1469448e4d78fd1a3564212740cced032139ae2ea894a9c8b26bc20d4e3184e6092a6fad0a50b61358e02f855298832c6c7408d631c8a310473542019fa2080412b863c9787011c5e14dd783ae094269fcd250e0928d61c28036945f28d425e8a2e9a4b34fc6fa8d2502ae375a69fcd3f1a6a05747184d3f82a2054c69f4a1f943e258288dc391083131b61838c6d06052d163ad8b4509f22da2376c0c30dd93f8e2fc8fe2a1fb0a142d24ef3869a0d9a776c41508693b067608eed1ac63a043728e4482d735ac7718ef302d63b0a874ce851e320d8c77950e788f6434e27590d1939a13ba864c34d1475431e09490c4968318045f185e4946300f403a49d793ae0d345184b2996822ca2854ca75069a290a850c307213f04442f25097818a030c1af4a1f938208f450f502f824e00da15ec2bb057a00da5f1c2c117c53ed603680d1205d2f8e161803694c73ed400849cf9396273a4ebc9d714c52c2e0b18be291b32c2c46c4a9995322a9a847c303060e06b41af50879e6e00dc09484969633178c1814a31946613f45184327869a0c9a46ccb0d09fa2c62465c8cb11b213f446641e1a1d2078283dc05d079204ec15b896ea0cb06bc18050598bfe40e2825c10b021a179281cc2c3060540ce1a68fc0a05f01ac067835f0601401e37582da91a7114c1fe48c5918a12cc26088d29f2712ec4634c97954e22cc25a8ab496272ce447c84b516bd104621c8c9708223d724c2c9850966130443a4985930a12ec43948c5962612ec4624aa5a2f22a9246eccb911b93e362bb857b14353d7e014833f08e632ac01a8f5e91bb00a429590c511ba3e4c7c64fe38bee2d627c9c48f067e0afc30d80290bd6189c591833319560d7401a8f5f1f2641ca7afd1071ebe13ba7c6c2bf0c3600a446e85eb067e189c2ca84c9067e1bac65583371f1a007c12481dd055246e27d9c2311ff208aa7c9c6ed0a4d12ae2fc84aa9def11bc8bd4cb9867e478a5b2c31919d12d2e6fe82da967b0e6454e48dd857e237247fc9bd03d62882443cbf90db117f62fe8f928b770d742dd46ed818e145215ac2b50c7d16ee19f87cd005232ac7c6802701b6104c28384ec862b15d465c42d189762d1a014c2d1062a00a42dd90b316f62d1c25d88e28b770b4418a8029216633ac5bd447d896e16ea18ac6ed11fe11f4168802922a20c5459e45bb8986233a23ec2bf05a216ea1cecfb306c90b4615f82d108fa0e7447f8b65067e221c5a5447d9dee0b4423e89931e7621da23ecef708fa0e747f18ceaa007177c23a894a8d3f14f434f4a298b2228a277bd0b305a20e7447f8b6905a242cc3ad8b4f0ff22c762fc9204910f3bdc8d7439d910e0e741689006910f33ac1ce447d88fa2c744439002895711c427e84ab0c5e0504847447d867e11f458e82d12006401e63a8b0d097622fa801cceb1639380e1d6849a963b0b448598a1105a242cc19f839d02620b8441a8b1d0f9a380a7f9c4c3096e21d27f1c4af03d60b4c7fa8fc7822a3f8a7d4c3130dc10b46168833f06660d247dc49f783d6138616982cd022a17044fb849a85a33f1c8598fa9067e138427b8337046a0b424c4c1eb08d616fc4c442d1867e0ccc1a491af0c5e26742de82d09fc70e5424e44e1943e27fc29884e11e653f1e1ce90b3067e0ccc7f188ff88e623fa7d4cfa90ddb0e748e086ec9f530cfc23ec13108f92bc625b8af09c0707dc0f88dfd1e6e126c24b83a909b137f60f881f7006d1db630082110a7a0f842b746ed873a2cec675439d857e0e742ddd0b300522dec19f83330692270c5a9439d857e479485985bb135a380c50881eb170637f419f8179151640d48888a971fea0e743b686ec8b7742cc19f8fa91f8e26ec4d385310b7613844ce4fc7857e3f1a7f1c34913862d12376c1eb224a3cbc12e858101c6025c32a86ec9f8f42cc7018fa9067e0cdc11a83330692270c5a284f70c5e16f4168921e9f5323742f188fe91bb380c46e4f9b8b2210f2701c33f013b0ae4375809c9bfb42cc19f8b37057e0cdc11a89529a1f295c23046d18da2194a65cd0350b5609544a94c75898212cc4664b3b898622ea591c59110952c7619f803119552b76279862e95b7016c5d74aab8962470a4f9cfa90b1113862fc89c3206613841a482ab066513d627a89f2862317fc1888f9a94ef12fc08e90e0947304741694a0f851e380a4fbc3950a9927ce25c852093cb13dc27c8b4285a307ac16848cb89ee13e446549d789ee29da4d1c61b200e32aa47fc33f09d613bc47f89a29353461c27249538a62162246ec33f13ee)))) (q (q (ReplayFast.packedGroup 6 0x1d5c18889828eaf0adc187875712fa25d44384757861e0adc2f687570eb218041088303060e0d240d68ee312f615ec4c0896d0eda26e40fb8dfd144a044430f89770bca0e4c8d7897893733dcc4dc4ee383f214dc761c2db0c4a15524dcc68504560a741af49758aee15e44bd896d130207e42c782df0aaa156c08a83b912ea0e4c4dc89789d8304c47df43938bbe13ac27783931399261e4c38877097a21ca751c98f135a12fc43f4987898613044c346e78bda44e2282c50502e63f943734e819e6e125273bc5010cc139761ad83769bb30d046ec4e33868207e46ec4e21861a3e7a6ecc30d1899374e02f8a349acf0dfc025863e9a8301847ea4d3f807a03fc0bd80e702e63f8c03a4d27884a3f7a67dc44b185d339e22184a3185d3106223838107b12ef607f819902e5146e28d819f08192d960d0814696470df4413c483073d202e0ae81571ba520260368069045d1ece0ff822c8bff045468b434b86960d92255c8091a12310425590f501a6033c28987172166202c0358d270bfe37dc0ab8dd88bff054c0ae8e328957202401280190276045425780d3019e144c2ff90b30f1e1ecc0369107057e12ac41347b392ca1eca404c80919d62d94404c7171012310425c90f49013202406980cf0a26310438b806f00d613e48598d671c9638840a987289013009400c880902752c6e06f8bbc90131c5c8598809102e2c8c67548099636202464180d3019e144c6b390b30e2e01ac39484b91c96055c7424c83a2a21c5a58dc0d3019e144c88345ffa16617fc5b285ff102e1c5c25c87288bff17fc58d4c41a166205a2ffccad0e2e17fc4054c059c8235046af4b658e2e12dc591c4c30e1d2c6e2f7862a90131c5c27c84f710112ade1dc90c2901713e440b47178e2e202a558c601061e42c241ac5e10ba60c1a38bd0b3106a1c5c25d85f52166182c41a4a999fb201da544c6012161293e1dc906e945f0d045b249d78b2633ea4e7c1b1180925260718e5c88070224201429780c64022121c19d052d090612082428dd3055c73b8f650dd2004c0028c82904301447cb47ff95620daa3eaccc50a551f3e02e8f7b026d1bde02780808dab154c50590608d6701741e4467182320b3a268c46f0236121a21dc537208d0f9616182c10c0242bc29b876d20c22a245f142ff9c3235740a98e3e85e7035406b85a082d717a42c7816b068a07e47a5416b89a20bcc1df816a85e7163c66885af21be208421a416b98a213441e1858f14162c8c7d8816b077e39142ad85530bbe17842e9849b025205b401b806b019e03441af832a82db022c047843a82d713441e184db02d60094034806b02761f3c3f28ab71a7d05ae2688b231f620f0c2c78a0b02d6156c2a985df0bc2174c29c816d032600dc8e586b30a2606bc7ce832a8327023c277416d8b1e13440b58b231f6210d42c7855322fa448c06c914082d713445918fb10786163c50583af22d605ac2ef85370aa205b48e584ef1e86104c28980d50b4a3a020b6c2510ba617842ef916b07d2064c28587e101f6136c211817902da3c147868f091cca112c1c084df034a1b520b6c2f305de0bac28587e109b610e485382ff1dc639b47938f1f1e4a3b0c78c8d6b04de068c0b642ff8a161f8426d89cf0faa275c58d42f38a161f8426d8113022a0bcc84b82e9010208b414e835f01ae169479487e119ce2d12179c4db0616083c10d821f0a161f840bc85b50b4a310421f89d71d463b8c7258d6b1d0a021c13786f683273d0c8b3819082d72c8c0b584d10b1e282c1e18fb1075e45ac23d84ef0826472c8b1858f0aaa144c7ce80d5029a16948b8416b8b1e15540f28b23129213441d791631646163c505825109a20f0c1d7916b09b617a428583e902d60444084810f0326063c30f85e505e60bf417f8e651e1e3b447868f051df63c2475c832509be157c527416b89a20ebc1f48b230b1e282c128855507863ec48b5802b0bd22f8c0b585d50bb60cac1f28221042a42821f2c7ff187e035c2d285b086570cac182416b8a16163c2aa84db0bd205ac84b8ff90ce2179417d82ed1d723c3c71f8f0d1e0a157c2538aae82d7163c2aa84db0b1e282c128850b22be448c0b58e651da238fc7868f051df63c2426f83e482d7163c8af850b09b6169c10b82251d82275c874816a9293252454c903d145d45c62da915f8442457a8b5c037227e022c0c641939e86459c0c9516984320c1a2ccc29d0b3216d28b3d1ed21090f0e2c783c315913ec62c78fb0964713442f48b2280470cfc04680c9019630fc0114f4b9e9615528b2c53722c71804108894aa1ab03cc0524e458a720ec42a94d2f868633a2673cce711b11f7e0ae81511a5d13462c784d10b6d1e5e2c783c5159113462c787971c7a085486f84d1076214dc300894a8f2f2bdc1a987970a7607cc10682c103c51e5e2c78af705460a748a084d10f2e0f141d891630252124c2488f611c8a149427784f30fbe435401b47dfa17a1f7a8b1c58f15ee0a8c14e9141054a40640c651418ab6154c10a822122811e5e57b8353053a0a8c26883b1078a45948b18e55031e04a43cb8be3211e00da3cbc7b90f2e40cc3ee5165878a0ec406680d317c6423c06983b1078a033426c9086a2c71694676515f860208542aa915d8bc2174c182508f8a7607cc10681e28fa712ec3e944d18b1e) (ReplayFast.packedGroup 6 0x217a2c1c02310b20c443db87730b063b7442d45838fda008c1b0831110b21edc187877300e2150c0fc885b046608f41438d4704be169c2c14d1d811602346c983251b45161601d8585215d1ece01187b317b70c7482747b380461fb403888590f6e0c3c1088231045e1dcc14381e52262216a011c7ed00e2033406590b300461f2c68e82110f662f6c2b64d1da16621543b9808d00461f2c48587b710b608ee29a8239847a1622011c36121661e4c017802b003600b411c8601042242b47f181ff207a1cb43db80230e9e04d468e42398fda42cc3b982390b4e21546a885430476216c1438d450f6e08f42c1825e9aa342cc424885b21661dcc6a287b71a9b08f44a94d45811a354a2c1c03b0b0642bc35c865084770f4411cc3610fda42cc0308071019a032c05f808f0116023442f877305520a3c3d9885510b6167c7788eef1d96398c6df8dad088e0e0411e82390476037c01d91010f6e38ec17c89408f67006c0168601042242b43d94d43867e3952202c4051bb9347e6d08e4d02fe37a268ec1b5023237a23f6d0b30fd9208e3d0823d1045346e11e87a1080e1e6a3f6c7ed1a3a216c3b98d4d0f96346c6a28d1f10aa3474066808d12820afc87e83370c4a35446d6828f10bd346e6a687cb1a3a1dcc68f80cd0196022c0468d1b0b3e217c1478ecb1b7e356412c82191d2d346e3f68d1d0ee6216c68f858f1aa21edc11e8d551a36085c6a14d558116023410f91d89aa30334046894121fa16c26a6c77310b602348f283130f6e08f46a887ed1a3a1dcc42d91e50f6e08f468f80cd0196022c0468d4d04320f442cf8ecb1b76096c7494d4d8fda34743b9885b23ca35163db823d07a2347c42a80cd019602342cf8d451dbd347668f80cd0196023468e8fa123ca0a8c42d88550f6e167c3b9823d1aae3b7c10e8d458abe3aaa68ecd1f0fda0234859885b10aa351c2c787731a3a15546aa85e1066e1edc11e8d4d043a089c6a24d4d819a032c04685a51aad34768598d1f0ee6215442d80cd011a08541118d1d047a1edc4a090fd1a9a157c6b44d558fda42cc68f8d470ee6216c2c788550bd215542ef8193105240dc3f984071aaa08f43db885910963aba6aac08f011a355410e8ea89d5f02341a38d53a36e25026a3c0cb017e0aa26a2cea70abe3b3268fd1770fd934766a9855f1a8d346e045808d1a3a351468d82551a3d351612b82591a893a3e10f856e9b5b3abc2af8eee905b175c88b48078d721a723f6d0b3100d16e6416884d103e16e43f64807819a032c046885b23be201c4a087b7069a36b41878773047a3a3c10885a51db13a3e064802b03e936b604689410f6e006c01681ff011a1dcc7f1823d1d1d201e1b0884901960324047808b00360234016835f187e216415f874f0f9a18943b98fe303fe4744047808b012636b48888407239a201a8efc85b0f9647943db87731dbb08f476e51d9843236d280dd01b060d3b764a988489d53023c0468edd0abe3aa26f9d1b70dc1353e0be81c09a8702346a84859811a0cf46f9476f8ede216411e87ae9a3b34746a1825b1a9d475e19287b6a3a310e43f951cda05220a2761c5d30bae3b0a872c3bf21ca275a8e3c47909dd4716209850709e1045e1588117059d47062bc85aaa31723a422f88b89f1b179c2f585ed1442462c59c4a178c4216da509cf8d142615e450b42078392081a8dcc5c1059946de1a48fc0a36b130444251ad9fc21aea648c0e51882109c648507981d641e28d4c1d71ba546862f485e70bd62cc28cec57911d9466e44881eb11dd465e49a811d12212cc65968b390aea2cca593c5e90bd62cc42bc857b164d2cc62f485eb165615dc598518f92aa15d44ad4b3b8bce17ac2f68b3b13fe463c58b429d853a083c1184b3b9676130425e84af0a56233259dc4af0bd614ac59d8b0ca31f047446b518d8982233a8c5c11d11f12c8e0248b22a31318041854391872213a484251878bd645fe1818307035a42840a7507d83d641f28bec055015145ee29b85930aa60ebc4989162a2f30efc24a5175855e0b3a8b8c51d038545ae3128190a2cf17ac87bc6190c4d435602690d49ca7017424a4d99a1ee394c6cc514f8b26156a8a0c10d09d544e61878c4ca247188c0c750f78302366287acb5911e612d459950bb84e2082258cc5d5163128ce13480158abe0052516c23d145a101c51950af81be01da837c19d01de19a2823c27f049540561899009842208aa6d2d14f14f936666d2817b1b31394e0bf8e529fc721243b981eb0f251d763bd875d03d61ff27ecc2850b413f5685d816302ae38fa7b9c4930a553d2e01881349e87040c0a34f25820605ca78fc34303213c6680a824a9e13113c851429384ae099c14949b5936a071218dc31b1ea93c1601d80749cb310042784d218a4e14ac27984c909961f5488e8ab49017024c43f47d58be21f523efc80b0fbe3482653c6af0ddd25de13689769913066c6448144977705446c0429984ce0a62581c3f50a551ac6358865c937303bc5dd4981809e2c0a4bec04f02751be6226838b06e9005665383db001e005437c491d923a06f40dd8864923b22740db891c92f70e4c27784eb0aae25e61c289cc92ef396487b49758c4a16da3acc9830eb233aa0b7c05f02de07fa3acc97721661d644c1496d8882118a438c05f03fd1d6625d88708eaf)) (q (ReplayFast.packedGroup 6 0x32405f86ff0e3221643fa870d187e1c4c2bd87270e3a1d240b48725022a060c3e28319056e1804108901a830706d40c14725846e1c3461f871910b21fd401187130af61c743a48169061e408238ec5fd0e311c4e011903f0e391c3611b871910b21fd4011808b20521ecc0c6870d0f9620e4392857b0e861c4c38e472581161ecc0c687270e261d2238cc23706d2008c3c6857b0f011c56045818d0e921dbc6d3470d8046200c2bd87fc8dff008c37f88450af220f237fc7ed004508de11b808b227a022c11b818d0f6645ac1b4802b00361df472a813b0ea20cfc3ba8787047a1bfc3c08d471e7e1de237fc787011e407c3bb8a290ef108de11b870d06d21bfc0119029232a1dea389c1b506c21ecc6d383210e691c3611b87b30e1a1c54389872f0e321bf411e87248e33022c0da8719061e366238cc7b30e311cd63d980cb0192022c08d8ddb064a0d7c6cd472f90b21ecc814879d0e02046c0da8719861e37ba389c713046d1c5611b87b31b4e1c4e814873b0046450c39e470d8f961cd46d388590f2a1c4c11e87c28df71f0c3df87bb0e0e1e5211bd037046e1bec38688590e2628bc3e187bf0f761f0480f87948e2728bc3aa470da06e08dc37d8859011e1cbc38987570ed61d8c37e870d0ea51c4e38c87150e251c6604687e90f361c2438c8169036a394238ac08b01261c5439c87250f5a06d40b48d928e2b022c0468715104606d46d147398126023c045901f080e1c040da8da88e5f1cfc39987430e721d1c80f872e8e27023c40e87a50e3a2104386c169036a101c72b4707847a1c3237dd03706d200ac00d86fa846f40dc1b4802b003608dc37dc13509cd08de37d858f206e216438382370e661ce43a3872f047a101c38987410b1a16fc83647138b1e203439b423790b2023c11b87570ed61bf43a9840702d2313c72b81b51a061d5211bc859011e022c3898719012608dc38087ad080e36a45f081b51a061e5211bc08b02d208f411b8d930e4a06d468187c28e331e6c11e87f08e272164046870d0f361c240b48c431ca206d468187ba8e1b023c045808d012636dc6cb840702d21eb2383c8590116023438a873f0fd21d8c04988231b462f5c0da8d030f7d1bee81b83690056006c09b84e710b21bec39f87631046369a37dc369206e006c015813709ce2164047808d0df61ccc39c87470e5e101c11e830f1d9d1bee42c808b1b4e0fb437d870710021fc43d6876b0236024c0b48d748e0f216468d84070ead139e3be87310ef21e1c20383ec86d30da4164808f0056006c389902909ce05e409a83ed0e1a1bec51487068e1b139c08c802306d21c4c00d802b059205e409a83ed140640a401190370df6130c8aa881b1066101c3f546fb8e2a1c24203872487db023c04583ed0e1a395c0c08d9c89cf008c04584e70df6063472a8115067e1c644b287008e33008c27386fb1caa0cfc045818d022a12bc261852b12ca1e8a37dc6fb09761cf2273c3690046022c2738719031a3cd489681e51f6e1d12273c08b09ce1c640c64721899214aa38cc1151a89139e011874309ce1cba389c2c9003600ac09d87190116063481280230e263444903875d05a51c66389802306d20b2400d802b0276022c0c690250e321bec260873a8e330334065808b1bce0b4c0f28fb70b491c4e38980228e1b023c04583ed1bc90da601183690e1a1c4e164801b005604ec045818d204a280a386c02310be15e41b4870d121640a4164802b003604d46a88a031aa6046439287070e4224c442887130e121c6414f4d538e6e1d1c3a2893110a21ce43a084071e661cf26a8c73f0e2a0464501480d87723dbc822470d86d2008c42f857b0e3a280c0458115023206343a143698046180c40683690e19344638e84c10ff92036011885f0af60b24015801b121604d4688871d09762032688c4af1a221f4e3e987069a8f0efc0b6490b8046217c2bc808b22d6063472a8115067e0b3c15682d30f4e47cc3fa485f80461c9c4858d45011604540c6885e9a8b280c0114d1d80461e342bd85790f021ddc4988782987f008c412857b1039242e25d881290bf1c9c08c874890a3132468848498992125a41cc0230f8215ec3e247f580461e942bd87ae8fdb15dc2bd88508f970d047104369897613043fa4023804642cc1b481fd10511ece814808b0056006c286c137227a04ea1b4d0b306d21d3c28685fd868a3952286d0b300460da428687b70e9e20e4396808b0f26063472a811506861dcc3e581bd1f2a1ffc68e450d9a861d3a1b4d0b310b642cc3968023107206dc04683691ca2143442c87b7047a1dca286c1790e5a00ac00d8793026a04646ed43698e5a20e40db80c902f20da426e80cd0056006c26f81690f6e21643c98135023214346fb436982f2023c045802b0036395c0b483ed0f6e216409a41fd819a032404781fc8047008c066802f06d23da42fe837486d30da481b87f310b620642fc87b3221e20a23d9c08f09da160e279862a86d31dcc046836912161edc42d903b0e9e0334065808b0056006c046823d0b4239846dd816902fe20a47059029026d0da642f80cd0196032405f808b011a1f2c2c183490b4230fc3a7877305520a3c6df8e6302fa0da22c1c7cb011a25043db834d0c5a17e440c402380460c442c18023061e1ecc42a87cb1c660d0442485751be6) (q (ReplayFast.packedGroup 6 0x3614102800f178e2f1439c8d870886339c6188d7308463644849814f1b020b0c08891328e73147c1028d8f0b521cdc2344715840a362438a844108c11b0e22a800f04f21cfc3b543e784d235dc0768455033601941f986c30aba0f9c7a98bf506f60e0c6c48d8d1b0a40147f886bb1fbe363a361c26901da072433f8695132a19043618d8d088a25a404487388d87115434188311ed236246c2837b1a4e363a350c0e70293058c03a40e9979a0e2c1c18d85086e1c54451400f840a03a42228d8d001e1e9468c400f81d211046c4800f1b0e05246c584c787e61a0a0a4c0e9088a36340d88d83035e35cc6bb8fdd040a147c0ac87a1191103a61028197029235dc3508d190f32360c0d681b11ae63f746c6851d01d21e9c6c584a1028e19ec3618fb9098d1e9e3508d19001e361c1f980d701861e9a074c73d040a003c6c380e91af6065c06181591776362c1f98ff9044e35e48678d7e8f3308140a487988f530fcc3d3cf69004202023d0c3630ea11e660748d7b040a1cf40cb8271081d1e560ac8d8a8d431cf46bb8205029203a46bd81970f4a1a846c6827104d214746c187ad00f21934347836503891d2635e8460840b03bc6bb41498aba003c6c382051a3235dc3a483f107e6363c6c28d8b0a3e05240078d870df203a46bd8065032e03546c4871506fe118436d86d70d7e1b4c693826d1af232c46be4749801e361c06b83ea840b15740078d87032e035c3a4820507ce3d4c1c18d891b0a022484c474981d235ec1388d830f5a1ebc3ca42058aba08146c587a10f52000c3d34205801e361c0cb83ef1b0a01046a0814981121e62007c0e91af6003c6b981ad1b0609c46bb80ef0292346422186351b22003c6b98d7701de35d4042819701d235ec03281ad1b0609c40d78d8d0d8a169c102414981d235ec032800f1ae635dc07784431aea02140cb81ad1b0609c481590430e92110c0078d731aea02140cb80e91af601946bb80ef035a360c138902b204e06bc6c680d701aa1b142d387bb1b16127c1ee855d0b463642007c44301d235ec0328197001e362c6bb80ef0292129c6c681b11b0635d47ee8271010a40ac14b90272086055c68c87490f770fd46c78a511b091d260748d7b01863fe43dd41499aee03bc22180e91af601940cb8d75010a05243a4902b204e0f723a4c0e91af609a46bf8d77088603bc3748748829303a43ab8d7a801f35dc251844301d235ec032819701de147c0ac81490cf6403c36786bd0d860f641ee86ff098e003c8158269238105260ac81488e931d2468c47bba21635e23d7c99f00f11eb60d68d7702ae35ca3d4c0e91af61e946c680790c8e192c8008e5f1b0606b46b98d7509423f745b247a78f4203a46bd8065032e1cf47fe47a581d235ec0cb81af036235cc6c1879ba11235da3ccc6f91b1103a66bb879b01d2055c3ae473581da35da074c7351af21e643bd8d19007e03a46c082ef1ae624546ba4795835a35dc3ca8d728f471d0c6c147a19b16058c6bb479d82ae1e6e3bd8d188f331e346bf4795912e35d23c6c21b1b011e1e0758d408f07159c3c0c45506e91df62af8c8c8ef7087c6c0477981e216a4286477786fe349a3b7c76f1ae51dd6087909e8edf0be46c146c5888a1b123b5c06901ee036a3b3c19d04d61b4a3b2c08704de40aa3b0c76104111d8e4b78fce8ebb36041778d728eaf157c6c74755807e1d4e07580768ea335fc3a4c2271b0119de07886768e8f0bbc6c047458fee361a1c8c44f07211d0e1748d808e83021c86e473f8046363a39ec0851ae91cee1128d808ac70bac6c040398aba09a42b1802300e20a1c5e38bc50d42110c2228d871b2236340378d7701f230d46c186e51ae606bc01c86828ac7000c0068c5287c3022422086a080730f8401185630aba01bc85d8fe70c8e01dc01c814f02222d0239cc6831b111cde21191ba8e6b085c6c047338b2241ca398c2db1f3e016c09b472f8982130c5904725a2962a3a38ece7b1a7a056c7174719930e3a8a38ac42b084a3622389c0eb0f521432384cad3170d05260cd84a302911bfe221851f08cd1436212896c89cf427403a446f94ae118a21dc01307b10fb623784e286d3340c1a18138846f03dc029808083070844118402381160da40c183ed00461df43c387b3031a1cc46d3823d0ea1008e0c186ff046e008c045802b003610ec3d98709104a15e43eb881f1c7a2d548b583b9026d10ee37f83ed064210ea1f6c18307da21643d087b30bfa1f2c399872f0f290fb60c1823706d20334065808b0efa1dd481487b3218a409439885a11bcd060e1b4802b003613740c183ed0eea139c6a1813487db060c37f82370046022c015801b10b21ebc3d685790f321e9c0fc89311c7a2d543cd916b0772101c399813707d9060e26e81830a1a139e045818d046e0da468e84e68a1b060c19086ff087708dc01187150af2143421d86250df707e489c450d811606343a2884d1bd61d9a0c1c23706d2022c0c1850d0f1a44f43a4450d83061bfc1b48023011600ac00d85790df61432384c1f90dfd1bee04586fb0e621e0c3bb916b149d1bee09887370e8a07e40c3c3b916a9060e08a83210dfe00ac00d817902d204d409b870d1f4e061c0c1870901261bf20c1c70d09ba060c0db87131c661bea389cd210ec91c362c98d468dff08dc01180cd0196) (ReplayFast.packedGroup 6 0x2ee5a2862a817317842e98302816711140d586d2816304e43224015809e312a007c00f1d92096474a400f84b6095c748400d81de3122003cac715a22b2c56c4003801a1ebc6c080031b1e05dc6b980151a3235dc0ab800f01ba001c6bc90550c8e3f9c1388d830176031c5e38bc505da0b94103877d0aba1d12003c00304d208846bf4003800602e40bb8d73001e037400a8d19000e1e946bd400d801e005407c40078886361c00a8d19088a36346c88567052d000e0018d7b0e8602ca001c0031af2072453380031af200543aa8d188007003c06080151a32000c058800d0c8e090c6c280070d3a410c4ca86cf01d2021c0448d7d23523622074c0151a32003c0bb8d73048636147f680dd00c240ac4b481431b1a20c46c38bb70ea5001e00686470406005468c80070ea5003600a8d1902ee35cc00780dd00c23f9c00687950da500360068202816305dc6b980b10f2a003c06e80151a3201843698ba4816305dc6b9800f01ba005468c80b11f0902ce6c180b31af61cf40bb8d73034e003c06e80151a320184369864701d2090c6c240e982ee35cc0d380151a32003c06e80c1017e000c5e38bc51b020b9c17880e91af200fc6a040e983aa1d8a059c1771ae6360c0d3800f01ba00543cd8d18807312dc25e8a6c801f1d1c1f38d7d011a00e40a58d8700de02cc0748d7b04d2005468c873500c2003c1f0902b0112362422680db04fe36421f3c039016603a46bd873518790f8600a8d19016603a41298d7a848701043a94039802a346405c814b1b0e02cc0748d7b0882362401c86f88287000c00781430485052e05980e91af609a400a8d190e6a110c3ab863481d303a41418d9081d301b400a8d19001e363c01180db01d2361c6c8845708a236346c483e10eba129c0a58c41000a1b3c3288752816735fc6c787af0166008c007855f1b22361c102c279105d02ce05980151a3201b46bd820507ce35e41108d8087cf081c01f887a8167364401180151a32003c13c80db040a10fc22a84511b0e362462c86cd132a323c01f8d79042a35ec00a877d1a3100563a886950006003c00a8242815f09a4221855f0cee1b6c8139043182d005613487351b1e35dc0cd80af1b0e110c00a40af8d8602bc6c58d81044a36441f38d78815f02cc6bb819b04d201946c785a90e6a008c03486c51b1a02bc03f867f088236446c48c350e72360c65386de8cff09a40328f50816709a46c78089016600346c4838b089a19dc36d9043173619fa361c73d1aee066c39d8d770a3e362c28e8d8d0a2e1cd46c78d7903921b0c6c3883108a60fcc7b484d3071a126a361c4430abe42aa2b1c44314990f860d481ab0edd0a5e3c684531afe0dd41c18d8500820e2c6c487130b52363a129c2690c96410c3e0403984d21cd42ae83e11b1200e46c74243829e35ca0bbc7a1000735d40018d870886021439f8d7b04a635cc0d082431afe1cd40bb855d0f46103a121cd9104a635cc0d080850006361c3d180fb0056003c13c820504861dac68c8d7702ae110c14b42439b22094c6b981a1010a000c6c380630f4610fc22884570cd236246c686cf0702129c1ec41778006361c2218d7f02ee360c39a8d9104a635cc0d080850006361c3d180fb004a00ac80584a71b1a429461a417782ee1cd401887150d86090c3d38d7c82ef1cd46c8873f1af6094c6b981a10006361c3d180fb00660364142827f1b0635f4192856302ee1b0a39fc205010a094c6b981a10f46018c38a86611eca03ec3ce471580061eea121c2531ae6021403182428d87094c6b9808500c60c94121c2431aed1a563bd8d7a8cf3193403c4003800603a622a8d90800700cc0018f68815f03a40ac8d768007000c3c18d7a80071b0c68c86951eca193433c89950f461f043df8d7f015e000a361c6950cf61af41f883f31aee36146c5851f0e2a1cfc6bf86c31b211efe3d187bf00ed1f061aa87bf800e080a34ac2531ae61a543cac1a11ae91a561298d7301f6051434a8d1902ae35da34ac3f30f2a35da001c2531ae6018c3d18033000609d413b82731af6360c6be81a7010e1a54102902a8007094c6b987a301f60094015800f01b61dac06e8d191aee055c0cd8145052e3d94001864d00e91ebe3c68d7a8f071e0c6c847a59aee055c7c24695a0862e6c81845638d02410c0e8820284a700cc6c882530f7e158c6c882831af609fc6be81d10f461a543ab867e8d2b158c6c882831af601946ba82851b0609fc6be832504f235fc39a874701b202143d180fb00661a548218fe502ee40aa129c5631b220a0c6bd827f1afa074413c8d7f0e6a0a146c180d91aea044408787a3178e2f142ae8c691b0e1f14129867e8e8f35d40cc8d768ac71d1c2b18d828e8f35d407d80311b221ebc7fb874708ae11443e08d8c8e8f1ebc7fb8d91040a35d43a38d7b0222043c0188bc7178a1f0c2ae8c691b0e1e943e2c1a30f4603ec01983250e8205de0bb844709ba42146c447c38b4a36423e0cd89195e0c943d247bf8f02361a3ddc4431b0d1ebe6c882051aea068c3a38d7b00ca0214088810f0f462f1c5e28661088611046c38d8918d21be23d3c32104951e760a2879d1aed1e8e3d3878d1afe09ac3d1478380661e0a0a5c14b1ece31023d6c1dd06711e9e13280311af609b43d2c24d1af91e86007814e8f33067c362473f8d9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x164463846938626033a255c34306f10c767dc8728827f040c09f431788860f6209fc4dd02e5033e18b80cf095604fc2578692862f04fc38280cf8e1604fc0678717019e0c5c394831d100a0474187878e863b1c2c09f80cf063a201409f9095102d1c5e1878be08e1712ac3ee813f21661f94382c4af225912ae38284ab0e150c7618e87b88957033c38d84ab063a1c5c3828afb102d1c6e382813f095e133c2648817100a11b455888050e523cf43c747059a1204fa349ccc7101d04fe3828693027e1d52349c693027e1f72382c705062f0c5c06747058e0a01a403783fd0fc91c3e1ca90be8e1742cc3f247058e1604fc382470b827e17cc79c87d08e0715e441d413f80de01a41fe40cf97ae01bc03480cf0e061c2c38784c907f604fc067872917ae1c0c38583b90e363b8438f806d00d628347da470f8e2e033c09f872900d601b4180834923a61c3a381c0cf027e1ca48a1870e819f01ac03480250032033c381847f02761912381c0cf17ae04fc381806b00d22f1c4028be11faa1ef25e3c0cf17ae01ac0348bc7034e2f8626484aa978f01ac0348025003204ec684815a819f01a40358bc7027e033c40290b7022a408c40b40cf97ae04fc38180d3019e01ac03481a71ab6132438b81bd1c5e2f8440b84a70a2630125f0c06b00d2069c2578cad21612f5e09f87e50e0a01ac0348bc79a12069a4bbc131068a1f1e24d85e305b91ef6036806b19660c023dcc4cf09551c0e4bb87b90f8e17c43de8bc709761c0a5e3c7b90c161f1a4bbd0b30f8e320c3de47b98f7201a4267897684fb09f42ee4bc58b26426a500c3b512011016500840495a316a477a442d885a2e248d38b909403347c0c0817b1b29272e4e58ad114012ef604980029777164c71e4bb787060fc40638f6889d313a4227911a94af032442c835e81331104213846114ae02625d2c4c909392e6e79b849a82c30b9c0b04b658c32179423cc47b08f200da5b1c4d907952d465a88199034238aa5a8ce4f1c4d2cfe13d8fcd06052c9e2598f92964311ec0894af1811a367a48bc085122d2b4e25087f495a313f44fa4ac9884a161a122c25704892b1e1f0886d023e223a550c47308f604da54fc9b7137a15d44d943a7874e3bb2541c03d01ce057403a4a6d810e099c8154a6796522b1425c88b294bb16dc21c80f500b129461878fbe949b2ca455a40598872016421a4a2588a2428a501c4ef220e113c3c249fb88a2106a2b9c73b0ae527b68bc85df13ad267e106822e932b12fc2684987805604d24bbc06f07fa1ee24b6c0071e1d25a64b49197023604644f84969919221bc08f8890926746c44ea4915855a27b2487c5e105862a0a485c62507261562138c27104de3a9a46ec17b1de522fe1a683288bbb175c2e785dd0bc63c6245dc47109fa12a2400c1991001225e0de8ef2911b09a47eb474583321d1238ec0410e391bfe07786fe852710548e340e381c60a4a412c5df1049221e2a188dc8fc7172c3f1487b888630ba42fcb272341214606f8f04909b00ec8574841893e33ea41ec17b177920e62e885d90b3615bc22a86191eea3f6400848339ef641ea410c06910410cd619f8334905f0b0c850482588f239aa411caf116a1207e00e8a248d2f1a5c64b481d858234e240dc6830871200e02d8f96900303846a747fd826a04e402e8f588feb06847a147f18892109428e840b110e1bca3f6c36d0c4d1fae0ac8a5c8fd3175488a45978b1e165c1f191f48fc7174c2f085d907d11f5e2c983b508691f1623585df0fc612123e1c4cd1ef11f061a1875c8ad30ffc5d383fc850714dc856856905061eea3d0c7a124051efe0b484e48f431e844fd47bb88ae16823d7c31304051e9e10891a28f4b0d348d747a3823642423d0cf3b11191e760f58f828f37024c13146978d2e12ec2608a9e8d2f229425988a683c3078434b8aa08f2b0cfc655478d9ce638d40ab8d4883a307444bb47838886118a3bed0b313391ac6023839f0d62025a3bdd1b90a951dbe2008cca8ed702e42b5475d85420de23abc05b045d1d563f2870519d612ec3e84751850a06c43a846e988861ba23a9c19b03811d460c88f1f21951d1e0ab90ea8b5b16b4313474582ba34fa3a1c5e105860b0483090c28e830f9c2a08f8f003e04d239fc3b5229d1cf604882571b691cee6308f688e73007c01881368e6b0b5c7f4471d8a364104350466d82be26e43368baa8e2b11247f54713832201540c746d580aa028a1f4cc6107d11b3628484ea8cb3011c070817d0cb205ca362ccd30aad1b0e23a91628d3b1b545058cd320c22b22170c5570ab6178431282e087830f0424d43bd8a6e0ef234ac1b506cd19fe07a82308c7315543128c4c8c6b3bf476a83251cd10c361a082b71bb20c3431c83708acf17948c48111029d0f9e019802102690f861f0811b023a243a1f0c933023227ba17fc9bd135a117c4c142e7a1fe0b9c26084c31619003e0078dbd1b6209546dc42f192b6046451042ed8c4a0dc2173d0ff169e43fc25f8b1685cb2cfc27c8b62852f27945b3427f86760dca0b0c27f11d2232425888d682b70bfc0ad8dd502c234c20adc15b02aa348a13fc27f18ea22fa13fc4bd1175081e2ea85e30609080e1a18372835709b43a041a79faa1c720bbc61b20260d7a0a5c3b30939050e1dc84990bbe430a074c1b10a25) (ReplayFast.packedGroup 6 0x2d22441c33b06ae3ea243ac60302c233aa411c2a3104521b679d8aae8c6f18dc5b04713a20e113c6f840a58e26029478f4865883200d4125482392ea0dc23eac671060d1c4606189d88dcf17ac30c84730bc919c615b82eb029e042416e453d8bbe14f424b861382662f8a288c3830a21181672984968b33200c24d440f881e220c25d89e2881f12cc8da405180a233aa0e5c119036a2832028c1cb00a2455420740518422180418982a3202a060c0288671145e07fa207c40f039631e41088601056e0c3c53983070b320c0a207c40f0c0a22745748a788c0b103c8a88f3b113d103e20784ff965233aa207c21100461db467586050dce103c8b988cd09fe24dc08c81b5141a264a27fc86322a6291a207c60302c212bc261840f0692184c750886516de208a207c4c30e22180c0b084af0c021574436891d10ca184c1b5834d06a20d3c44982bf0faa21d4285882311960a3427f840f1ce921b626184af0c06218c5b7889310460d3475046e799d6180c0b08605095e072c25b84bb11c645cc37347d58c3617ac2398f6307261792373c6010bd61b9c4339153112a186c15f887703d60ce411a91dd116a28a47b188bd12511b9e3b6802310c62dbc44a88cb219919c601882c106062d941834599835a16641af41cb8faa15dc2bd81cb16ae3cec47843d38a0e036a0e5c6010faa15ec61e85f1042219c40e58ab313fa235444c91931629072e33882110c021f542bd86030046072c189886d116224cc25d8b4707a61b9c55e486d8ce21f542bd802303960c4c30082110eda2d1c44784bb10da05e461e88b717020f4c50348b780460c4c30082110eda2d1c0bc89ef07c23e8a0e5c7d50af6313479d81ca91330adc1878303060e06b40a78109022221220e5c67110da08443008c3d0faa15ec44785ed056e0c3c5398303060e21f444c81ad02ee053c0128109022214b416f8f9f11ea079411e91dd116e212459388c708da12140e5858c8ce321b43ea857b1336120449e8a49055a19c446a43d388e2180458e84fd0bc20f4a4cdc86d0faa15ec49e8a7d11aa04640da8a0d133524f63ea857b189a1f542bd8c3d10da0b240bc860119d62c9c25d8b81189121b661e87d50af6008c551886d127a2f1c5594aa38faa15ec436893d0be22a8c2bd8da50c5921b63ea857b18963cec4364c4b8faa15ec6258c4d9e7622c2625c57b00461db466384af164e12ec5b78c499316237a621c6f907f130fe2f1875509530eec66c43d38be2451c1e984a8987b1f542bd8ceb186b30d45a684bb11cd30d626184b711a9305e79d8b1487f731841fd4be3825600da412c31305420dda13fc35704fd1b9e30c88250dcd2f8625d84b311811efe23884fd0f7d2c7627e8b1d06052f5e0d6835f01b21454293476b8c021daa5c0c6190bd613247b18e830ffa0e4c825476b84ee09e43b547d58faa2e025e3c34306260dcc1ad8359178e0de25b7c5eb0c3211cc5b7881d025e1dd25e3c2a101b60f8c293871723052e6e2838526970311f45804b6f8bd61864239881d09360eec1d983a921ce00da5b2c35b029d11f623e8cea96970fd424d448186ae0c4c24047578eae04d2539c68503ee0cf42f682bf0c36008c3008211060e207c056869f14e52d1e15b87cb167a2d060848306967b1ca46ec4b01968e3cec4714af1851e3db2558c6f500d92ab65b789d4951300fc87147ad857e06bc3d6830a94cf11cc4fb4a4d8bd63d1a51ad03d146d28363ff81888a930e542a4497795b222c44b1cf3b156505a60b48dde921f17ac2f288bd091a10d2455c8ab084e10946e048ab9dfe10ac6e143cb879637c2453c8ab09762ab2446c22f111a08aa11bc22f046e08aa446c0f701011b0e2ef86c28ae7177c2f18572910340d456b4853959a213e4558f3b1559210e0988a509077046c90e42a785420a9a40bc0f5014d006600c8b9a901f0064578480980322d9223cc01908f1200e00c8802900b0064487410580320412362c0190d891d0e00c87428d3f006434f476380321d8a3f2c0191ba51f7600c8b408fa3006466942a780320a9a3dec0191d011a7600c869c866b006419a47b98032431a3c7c01914691dd600c9086857b006415e475580322f8a394c0191bf91c6e00c8b008e2f006461a470380323d6a06dc01901b500de00c80368deb006479b46a3a286229a08dc11f02362202349c1b506d5196e2f682b70e750da60f5877a83970e542008ca081a711c48a640d187321522067c5e309dd03065538b3d159902b600c8b4a812b299c526406f8c4a0da2036c3ad092901ae02282590396025432d86f480d31a8c4464027803204b481740258eea053a00cd0b30032034403480d321b21c5c06780ad018201ac3f6896322d5006600c8027019e0094069813b06322022035c0cf00da01ac8d1406997021d52013c75501a201bc03480270e0625dc3494703804e1d54067806f00d20c64349cbe107f5009e06783130eaa0ee403680690032009c38d80cf01a20c7609887ca81a3009400c80d1026a034e34990b7019e01b403591a306920c72068c0cf06321c5c15180d301a201b403591a31bb22a241a485a30e521c0c78b47299f82214a38fc37d073d1c6e0ff822e8e0707e406782a30e3e1c6c381871f8aee15ec427471b819e0a8c0fc88428e2f01b4034869304611c2e18982308e0b)) (q (ReplayFast.packedGroup 6 0x67c00648bd917a43d2471c4431861236e0cf917091ab02246b348cf8a2a148a461cdf10e26106a458c96f079f01741e748ad8d2e135c78746718bc611dc23a872905bd15ce29f90448a7b0d4c11543c187661362065c0cb14ad036629e80d8857b0adc300830f04220c0c18381ad0579036615b8601061e08441818307035a014406c82bd868219c206cc2b70c020c3c1088303060e06b406c833d0ce1036615b8601061e08441818307035a05dc2f6900d212e0d7c06c8285057a19c42b982d90c1a180c25784970d2d0af61878cff0dee08a215dc2bb0c260f0415e453d80a2180c29e82b70c020c3c1088303060e06b43388341067a0d7c80682850306460c1f98f0f114b12bc2958160913f3a3c1fc453d8a7a0c6430082b704221f2c181830702562d92445c3190682178c23b8475015914fe1dd83a90c261bd4424453d80a218342578601056e08441878303060e06b40bb91870a7e053c015853c9113014430443bd83f60ef2261cb27162a130446a44b7898612dc4f344c3897a249225bc4bd23fd0b4625b84c305a112de46784b711c521b61dc8f488f170ecc21e47899bfe18da397c577119d0b9617284f722b11a8e85291848cb71cbc44f463980b600da2ccc9e91eb112161df84848af31bb429344b3823222921e2c13900050ba62f4855112510b8613c8230854b035401241db8a6e42b41c1894a83a708cc174822c82030a941e8405180a20f1408084b303b60ee417084ff0be2074c2bc89f91e72222a191c3b909920c8a0edc4b302020f1402886390b321b0c8b283b103b518e618781f919fe0b84499849313d916664e9857913a10b860fc82e08967040402884b307723424191c0230e860c8c24a44b38966074c2bc810100a216641d8916510d9166625981d30af221b40288101078a084457086c310722b9449c849a8967074c2bc8101078a014425984ff11a215e41dc8afb11ca13244c58f5911b512ce0e985790202014425983b122ca22b2259c1d30af222b402881010d86076e6848f7e83a70f1425980510202076c0e983b90be2166430584af09763d645ad8aeb15be2d0a2ccc593101a30d430544b383b60f144b141d3878a076c0e98f3b16ad12162c98bc5229e04a42cc41db82020f14028802303b60ee446a915111ce0e5e26490450e860c8e23a82b588ee28f20edc3c51161074e08083c500a214dc27f86c30be2458c1d88cc51efd04060e981db078a01440808579056a0c8c18782b71dc63cec588432393d613fc4e442b5a32a074a080c1db078a014408089ef061e0adc0fc8ee31d8628fa080c3c503a601442608101061e0adc71981f90d0a33fc62a86fb0c723b0c31285df0a1e0e5402e813702124574183820f22b613ac77b8484820301441e281db03a60ad42f889fd13a611b42608f7108da286c3d084c11112040215ac60104222b8427f90ad1072115432d89d283a70f1435181d3118e15e446141d38d4601440ed84b30af2222c45e88d1061e07e467f846d233104063d085350f121e2c4ef84870b8a16242428fc100920c8c0e98101072e0ad2351c1db078a0144300821115c213fc856883908aa196c35189c883b7076c2bc8a411491297611e8f890b15222648087d70a5a2222524c8bd19d5290652082c9078a01442f486030c0214dc1088ae109fe20e47e282f322c6135c34b8025004246040408d24948329040ed857911860f1402884ff114929060ed86a30be232ec2bc88d08d470f1402886a309ff2b84108883900460f9427f41db83b60f1460b84b283b7076c259c3c5118e0f1467584b311a928fe2cd89ef166a0c3c15b81f90d0a263459f8a41047a3b5a499c9330c4a44e251ec1fb03e600da4ecd06b09e6396227fc5370c0217a4856856b07c613fa141cb550a560a0c29347438aae177c24a42e18046155c17085978a7214ec309456783ea030c83944ff8c020bcc7ec8566850720c41414499941a248a1e2c0510b1e0f1424c85b70b5e008c3a18cd109fe17c4491845723dd13fe152858f0d3a18047db85970422088427f80da8933126402883c50b1e16bc4ec8a0d88ae149a4ecc58f1246163c722916490eb142429345999c8a17a401185530bbe17642e9859889ff053418344998c0617c434b860a878b01442c7802309fe282c34e801d10ea0ee437a83c50252126a1e2c87509fe01442c780230d3a007450586f50772276428783c51a1212624ecc87509fe014401187430772342450641a7834e232c4ec4a0d9e920ffc112858f0aa63d241ff85d322d1278e25e8ae693b337346b58e4b163639b24cdc7810b5d02f605e8cda927b28f425b8a3e926f0fc410c90ac807300e453c84b314dd24ce5058023061e0adc0fc850f0aaa0b7c29c86130d6524a624685e4878b042409a805b078924764e680aa878b008c2ad8555078a1f42460cd5d1c32057473d484f9f1e412a23ec59111122972028c05108fa2304390884e80a315dc460847d00a217c43908aaf1e7222b2460c8c10be2182c47acbe1231a2c3a45ec8bd162212ec46148c18aee01442f888c116223ce446148c18be215dc30588bd898212cc4684811925216444088a5c916f1be4538489d850e25d223ec89d1602227423e489f91c612f4460489d8aee0144447857700a233ac44cc4c3096e23423bac3a90ee9223e4728ceb0976) (q (ReplayFast.packedGroup 6 0x6f40da894c8e631cc453e81bd12992a665c48aff170e2b7c5b64a7d91421cc448f4a798b221e2a539c9dd166d29be56b8a9d080e2afa18aca93062a25aa52bc8ef165a2d4c82b89509493024c12f4a2f8752184a18dc31b11dd28b647c8fef114114fe29f886e93f3125c2ea900293d320ac22a892293bf43448a049d382661ef24d5c9ab0465274652c823d136526ae67b843c934b31847b087f6932b414c23c84ea931b2bb47d18ae285bb2cdc16e8a42921307942a54903818a031c2d148cf8a9e1f2a445c909091121f6003859b1e3921e60038f1a8fab3fd43e347cb94b22a3c8198b868f8f2cdc58391c316b91e1647284ef082e1e123d1cfc111e51d8e7e088788e6306dc0da8a8a8cbf15d447c45738dea15ca29fc8e903762282265c0d501860aa2243c8f711c2226c47788b9203e21fa1fdc909090d0d062ba89b6863326f43b188f8857b21f4481898d135626544d240bb9e8202ea100c65f052d00461a0831919d20042056c8f71172232488888ee804f2c7c8168ae280231f2c1a083190eba07542f68dd903e20b540088127040612ac81d802706b60d6410a8223029e036c18383df0ba20fe46158f47203245aa008c0ad0a560d0418c80110e6200ac056875d1bb20b5416d853f06b20d6c06d810d040247147d091e514de04542578ceb057a10dc1ca83fa857b113c2934281967223e44ad84d116ed08066ec81f90b2a0c641a082d500220b6c29f89d10b360a046814011815a37640f881f703f20d040ea831904020af404780111a0616541d984ca802341dc008476396122ce43d1895a8a7f0dc410a8300885b22f43e344218352399a1fdc48b162e24d458f87bf148508060ea853f11164112056c0ad0f9504c626a89e9003102b61a0831919d202b40988fa109aa058410043758a16233a100c31913a502b66ec80ad06820c6416a82db0e620434100835b06923e840b084d513a20b143ea89f884030c642108dd8815b0c644e88dd905aa07542f689df04020ecc7d780ad0baa176c2ef8475019a45fc1ba8f90840304ac4ef8dd903ee02a410085ef03aa0c7c18c834107f6008c0288b3d07523d641b98b4524090fee09589df1bb207dc05482010baa0c641a0837306b60bf41628a2c84030c644e88dd905aa0754216835b029e0c1c10a821904020fec066856887f707c40ea85ed167a1d8c1fd49df82560c644e881d5095e124c266848f145e277c2f78a731492295a539d02905262cf252bc50b0c0e2d142cd8f2c93bf0c646ec82d506820754216835b029e0b14183821914ae008c59e89df071630aa52bc50b063241d45a28f12945f0754266848f02560c646ec81f7068202a451785ef06e60d241ad82fd058a28b40288b450c5d28b61bc8361044628b2210c4210601292602880ba945f37640fb80a90632274416a8361085a0d241ad814f058a0c1c2858219145a01442d94a2d8a1619944658dcf1ade3a1c60e8e6e8fab01443ea49e987ea08c2162c2c509d5277e5378436919f2d1478647d59f8225544798b3309a22dc22d9cfc10b651f1e5b88de3166516ce5b888f30b662dfa332cd611cfe055c721465f8cbe0b942ba8dfe8cbf0b942ba86368c23435420ac41509dd16ce27b8c04899710d44f48378885b0c0c210c21506ed0c760be806a863725445b684d116590c3638b85b283ab3e840ea831b06821bec2958a2f057a292215dcad9153a117c56241d583aa0c7426b41d58632277c1a081d50eba0aea0eacdd9145e277c0ea8a570a56124c3e541d593be295c21084950baa11d42ef85db1eb20d043e382d5025604cc2f6917f061a07541ad8f61119d10864ef834114ae29bc0fc84cb0682145c2f687d50d0610dc2ca908d1a06459c6eb84210cbe184431e8665085a011c0728a2d01311f5628b834114e61f54003859b1e463c746e88d710856110c023905094e708541bc4a7191ae13f44704a6f944e0de252bcdd9145e29bc52b8fa103f229260038a4894df060c10a87d494af3e8426c4a49812a166c7954a419d7e157c7834a3f9b8e3a6c12c8ed293bf28bc4ef4a1b954a2b5a4fec48b166d27e618c8f0e93df00cc01081368fab0d0415b860106060d6c15b86010fa927ae01e803b000527a62ca8cf1086d0b8e5a984fd16d90aee7fc808102660b8a056c3411116125424b83ad02560aec05649e78b2631c24f2cad11e550a5e4f2829693bf277c257831b0d2d277e18c8fa109ae274e41d89d186820adc300830d06b608443ea42dd847a263a14bcb4d09fa0a5a16dc2db05ba016c7ab479f9e0e3afc2af8f16872f0ee41cb47018f3e12ec380498ba1ca0efc2c9912b087a015c05080c7210a3e02386c3b30e19258e23988c3070a13ba34fcfc90d3e1f721e0ce830782345a46ec8bf11ba25924a5c0511f750ba61748496927333e48ab49338fa23a32494c3bf1a2d22562fa8888897b12f444a4925877e3d62473cf5d0155231e09781290fa1213e427813687c32b1c1f088c69077166c78847ad823620ec483476b83f21cfa386d04519420e4488f459793ae1c342cb90e48577178c15d427584ea1daa1aec35d0f5922ee2fc88ba80df187c03748e381de238a46dc0ef11b51ba607386e8865f00cc873427d865e09f2472c4751c051d9e0308a988e630adc3984505834a141239ec2870e7903b60768766801b) (ReplayFast.packedGroup 6 0xc3c15b800f0bda3e7c67f81e503e207e40fb814d0e12126416d81fd0726202216dc30f1f3e33fc008800f03ca07e401380b9029a1c2417284990baa0b6c18084eb035e0b1216dc027069217bc2ea8add09d50b667a0862e829b003c67f801108e640a4103849b109212bc1fa83a90e52053432288a110de235c8df88e8829b053416241f583ee213a05cd0b30171054e23c80cb163102e600780b90d2e054c06081f5022a122c55341f581720c3c007815301820f1c26b869719fe07946eb87d50e1e3b6a0a9c0b9004e186418782b703f21bec16f86250f9e054a05cc0270c32004418782b7001e17b405c812b1be20b645b18707118617bc20b82db03ca2b340fa820f042a16942da8007110107d6239854901aa07d4275834915b90b6e0138df1061e04cc46184170bda186415b870705b2003c0089139111a083c17d85a50be20f2c249917d000e21f443c8dd108561c0216cc02703f21bec46183b1121502e601384731405009e859830f0172009c0fc800f0c0e079408a878f0fe60b648be82b713de0b6c20f8f41060a08648b98300860b0ffc45584af1319009e00780b92272009c54c830509322d1485e875e860b00440078607022a02e43e98027861e44e431280b9001e1bf4303811500220adc013869d0a1e042476183050996425c107835f01ae1694676860b18ca2c0c1194027a272187c312800f0172181c08a8027072a054e2ac85d30ce1009e0a98a1b1116009a0a9c3fb004e27f205cc00f0dfa181c8be8115002204cc05c81f103f2121c2f9857302a517ce007878e8173181c099812b001e1bf48be8115002244e405c8933090e12640a9cb450a16054c55186031b5617cc0498f410e0218ba3c7cf410f1d1c068648a6a8be31f2c67641e395260d3452f40b9861e181c099800f0dfa045415b801101721c040f183530ae5078e54c811522fa1c042cd8007111a14ac7528dd103ba124c7728f1d04b215144dd8983205a269a05cc01122721894099812b001e1bf408a82b70d3a1f442ac84930be214ac10681e3168a142c04a815301723f348744607a1660c3c7cf800f0c0e126405d47f3872a1f7e2978a988f9728342d24607861e33fc0fc81e50022003c30387098e121f2a303c011001e0c3c67f81f90552166c37e81f703e2079400c87df0ae62d14285860715463a223efc395000e233a3e9c7cb04a20c5421690330aea28144b3478f956a24ac55f475f96b22ccc5828aab16fd1ce65a98b2d1f0e2dea384c52f0e12198c5c88b0922222ce2387c9d11711009e5998535004d1c1e46189b11be1182e0b0860a8e03121c1548aa30c0617cc0c48093160a28ec11d8b068dfb216c3a787b70ee61fcc38388288ce31bec31285ed1066143a18dcb5311de0c6c25a8b2c862b0c5447c40d1917223cc06888c88cb7263c57180931269182e1fd8b1f166e2b8c56f8b328a5f15347fa852f1719181e45c88d711c223a456a88f68c072a8c49f894d09ea251a2f9c99d134e26b418ccb6b22dd09461288a94862b256c0da8318857b25542ba895085532a5454783151521054e0a9896a84a32a3c5488a6b01a229d20a9c91f14d629f484840d98776345a01cc7df1bda34ec0a98e2c801f036401c800f00a2180c18781f90b2e1dac456400f80721bec312850f007207e41878cff00ba0adc62a917d0df6189434280510c0600442f989ef0f9e1ce409b8251021a04244ef8ec3060a0c1c84b820f06be035c2d28923055208cc0078b0307ea1c644f282bc8be700e40fc830f19fe124c1dc80510a561c022f8c3b10c2500e606c830f00720adc19e90068a83041462344bd82662ac430942078ce2125a01cc2070072164400885af1022248c2b8845114c5124607a8df4807333ac01c84af097a1c843e988a700a212440f881f70dea1502248cceb007212bc25e8721114e014424885d50a8312541ca90bf21062b3a25ecceb00a20b44409852f121200e467584af10260b4402884910baa1c3c24a4491a272187c01c830f19fe04ac67582b7167e31b4257820d061e3b0402882b70bda33fc8be85f3005e1f4c2a085e509220ffc10e800f0dfa12ec3af403980a200e40f285f10c0e231481a88f48933189424c42e5842a25d201cd1390c4a014410380110c1612642f886070cb600e425e90cd05ca2364297904d13c5126624c85ae8c1717c489c8625040e180c39381610c151c9e2d789230a0e11442764701965241d231ac3f5092d16e64f485ae8a9f199446541a78a16069a265c2b718aa0c1c83484ca8a93130c0fa83010a4706bc88344c3a2b613aa103c0d919d601441878011040e023442c8701019618d2103c20703ee07c40f28ceb098612bc02886f5092e25fc1ca8a2f0a9e229a103cceb00220c3c26184af056e33fc342813302561e3c1a9888f019203343e987270196053c28a82070a4612547d782d10a9216e2447c30f19d612bc2618cff13a628bc7b98b288f1f11cc7ac84ef070a1e3c461820d07662232409c899111d1c9e40984bb0e4d17ce09581330bda00dc4b789d28987036426144cb856e0c0c0088cff0d0a403449e4353841a08ac05cc4cb06a6403405c81e2898733ac30188f5098622f42f98cf2927b0c1c884822889832ae44d543ad8c3e18941d68541006e1794248816c875b0eb44d88ca0897b24f426084bc9547)))) (q (q (ReplayFast.packedGroup 6 0x2e24068906a8a4b2dec5a98951025a23ba291c71720ca1c0a186c30d0a4d126647e84fd11f50f9637c8cca878f0d0c1e3820281770e5c05d83bd0f82288c05240bb8bd202ea1dec5231f4247947a0896902720f943168349104a029c00183bd09321344890899d012624fa268c4d110fd0ef61de8b328a471f5c2c983b5116d0f1e1e3907713cd143e8598f4112e618ac279850f16b2296c5c684fd14ba2dc2287ca3704762b5a27fd0b309963d04314862a89a322e409c8969014e2ef443743e593c22b8c45c912115d90f2e50889ad11d22e0c8f28a55047a2d3c2fc862b2242162c2798b450ede2c921dec2dd14e502ee30083e5042214dc570883922fd02b605d816109aa02b42f48601077a0f9427f8537061e20241e540ada3ca2bec056899c8177479405d860107ca293c10885370c3a461a05dcf4115f618ac05d899d16ba292c2798a5c899714dc5708211228e1154265829b0b41132e10885370c0217a45708839105e451c22a9009147a0e0c2a98fd905d90ad6020807280db01b44f682b522f104f60ff88710279130e489818e8023180400844c192b2047c59b44bd931e047c48244bb92260652202c08b003600b47f181ff080912a6482811910fd122e24589a689332244488905713fd0d061a089bc891724144b387bf1339121e1f388e488f30a8c21085b6885b2d2c24b41b7935a21fc0db890485b32d1416c44218c4a0de2103c4a90bd6081c11544178bd60a8483987ec882b07fc115440f8bbe0b121d6c3b308e60eb4106830106b60b121fdc4ab07a62e6c15343d386860d6c1b943cb8a162d1479340d9825e03621e3c7c101490ede2ef85e322fd0ec629181da875b345c23991a50252049c01b43538d861804187821113f20d4c24a831b18da00dc1c1882c870f0844300801d00fa0eec636822f0bc604f218dc2c302120c6a1a9c01d0c0a178c6364345944215d450e433d942241fc4f8431b84221dfa18ace831a2e13641dd83a907ea267c01b405b80b607fa008c0110efd08de11b822f111a013c24d431181aa035c2d2430f80620b041068c6c860b1dd43de4079a13a01e2173cc4308690b9604f83b685bf3fec11741a5834a108471441a58342069472042db8ba231ba15ec1090fb10aa602d8baf02690a760f5825c85270c4c10887a72072418a141c60d130a23d483e840e80db11d403642818dce243a128cfb70505081e0078b9283fb03bc3cc41f9858220120fac1990cb1061e82f917d014e345c2bc4153830e054a0f8d0630a49078e11682ef04650266072809883b711cc16241778bbe231c24d40a5868602920a9c6010422076c5aa4137a072418c1804131877213243a1412d89722aea013c027216904ae47084071171034657f8b6d080e2e22065c0571f150276494898a804f3fcc43b84bb1325003e013800f067a0ae418786010139003e0138bdb001d0276108877f1f3e00460848c6c801f009c187809d001e084415b877f0c020c0c0d6814f08f60b12007c09d061e009c00780110a162d1415b860104221dfc1818c6d035a032c8068031003a04241af828501a2081c0b08f2881a304c426c409d813a00440138601056e0c3c10883030efe06b40bb83490bda45fc2ef84eb09e618c204ec011004e180415b830f04220c0c5eb877e804f0c4404e8026818315d45024027804e03041a2800f00221bec89c81e501a204b2093c479082903462c88a51024e0d1489c82b7061e15c406885d118d903060608811004d034610a8c468183003c00881e3025607c401391390c4a03047a08153026d030609581f503e2045400780110552034421680c1140a40cc4b341f582560c3c013876b0d2e135c41d4137826e160c8a0412b8256079401381f5001e004409641339a2631c2095c02703e20adc187801102560a4c81483530c2504ae89c81f1001e009c095870d017504ae89c8625004e07d4099812b001e166c15b830f0bda001c4468e71041a09ec1d684c11dca0bec249887923ae12f20fac1f90b2d07c6008830f001e33fc0f1c1e503f204b6154812d1e82454a0a9c05d13b5053651385b6825b296c52c866314c10346589828081830c6c15e857516662dc445e84d111e502b65ac8a4b04762d72017c01f0141009e187802f05721a1401381f10f2900be859802710860d1437d8011001e44e40f280ad03e229440968115005e0b9c2fe80d108f21ce43af87c713b242f2017c02f0a5502e64698568805f009c2f68011001e0c3c15b83450df6210c5288115227207940f88dd70172049c09684af01821a8c01785b90c3a03440a682190446054c2b385b5050a130a0a6c3f9053a1be44d285d50d9a064c1e984f081a30fec85489c6805f1a8c0f28395079e0e1c3f283f50fbe00bc36684f1053a0f4a060c027001e210c1a2913903ca1bec008870881730f1c34b80c109ae3b6c297870e804f009c04ec33d0139009e859814d004e186415b85ed03c61c1c05c81f903e902e600785ed004e186418782b7029a078c38380b9002244e42658625041a07f445882db022a2a8402780d10932250a068cf4104a20c5452b862d01a20d34854902314950b6e30c84ef239e17920fec50f0aaa0eac2ef90d283c7174c01385d509de434c1c28fad080217bc007801103c618b20fbc9cd09d5078e3928fd303c5053605c80270022) (ReplayFast.packedGroup 6 0x13540b08e1901c601f403d816f0546088c74c8f0f00a206dc2b3407b86263e840b084d500f63374300876d0ae20c3c3aa835b081e20220b7c31300ca3e840ca84d501c601fc0d2837706b20d6c06d81a723d616d4115816f08aa0fda0d3cfa1034d081e0288f0e834f0c4c0b084d5107501ee285807b1e19069618980651f42065426a816119ba038c03e820d1e1e014408382f505f60be41ba8b211012269401b838907ed065603280e300fa0c4c0d2876d04221d540088194834b17ac03280e300fa3e841898195034e0a8c10e91e502b6081c180835b0fda0aa40d282a70bd61fb41b682a30a16105c7d7819107e6166c218845885530d6c1a48223026a2fc401881db0d36142c16c80511e2639a46e48e7f217205f424c4207922626041d8810920c63c7c06b90d51e9e3ebc2578f15168a080483a41a7834e06a61898478834f0aa40d3831300ca3e842f5815b06ee0d6c10385ef03b622240d442a9834e0c4c03280e31f4217ac0ca837706b6244c41a834900fa04d482581db0bde222416c41a786260194071807f032a17ac03e820d041e086437a810706b60d5c17a82fb01b617943a08343025200dc4d289b104f60c6c0bc831306c2166c22c850b0c223bac76b8dcb1d3e099c35541958bd601f4089820d02b610b2089c6f50c6a0062071c0651f420c4c071860104220c3c117805b03fe0e1c08940e39f420c4c1b080e302c213546ae8113027205e4097835b122639ec2978e3e825f01bc1b9411382c213546ae83611c32399442b8e7a81c70c4c08980e30546019409781a706b6244c1548a4d032a06961d68594832b05e41a48fa106260d84285841705a206941d9819485530aa411741a786260c04489810907a60c4c3ab412f86260d84097835b06da08bc0d381db0ad104be1518fa106260c041d882b48227038c1518fa1062608540898115025e058426a8f0f1d32014439c81b7868207ac1a2412fa3ca044c0718215041a019413d81b706260f4c0978305092604a401b82a707be0fe20dbc2a11f420c4c5cf81b706b60d4a0dbc2a1173e3e84151831d129611cc18981b70a4a0d044fb8344836f39fc85c81b6863b0c4c0d480511dfa39fc6b08ed51d3a372473480e706390d4e15387131296142c5a28a3f0915044e07182151f420c4c089816109aa3c3c74c805111820c568cd887e861b0d0c0c7411381c608541518fa106260ad41d8831508e60b0c08942b58626142c0d480511cfe35847898e1d02ba232a0d4c3130305038e18980e30461056e2ea83b681c7041c7d0831306c20be40ad816109aa357471f80e3027205e42978e7a81c73b9c71f80e303523c3407484571e210656028854f0569056e1898195041a056a168c50b0b65065608382f905f60bd41a48fa1062619141b085690dce14b411981e50f4601442a582d08307166c2858b451e29056e02d8232820f0c4c1bb40e39c7e35740ad8e190b3a03f480e407b9196272c08e88d880cb0c4c0ca835b00ca0844083807b0542020400e8021029e20d48b1407b820e0654189806501c608441ad8fa103061dfc3f48c51062612ac7d982c300f615e43aa81350f09060e1898601061e053c00e81ff2029041e0ca831300ca1804071821106b6041c1538183106a149c159c4570ce9060e1898065042206541ad810706da053c00e881f1119041e189818280cb06541ab835b01c63e841898065214e0acc15182a10446001c0408e7f1b92007c00e804f0d36053c70e90b9020e390a159c2b306260de44ba80071f66240c78b406585660d5c1ad831304620a8c1538007087e3af41178d611cfe01947fd80e71daa021c333826d208640ac0cc8e6885670c4c1ab835906c20be413d8573214e087410c8421056613ec18642b3800e372473f8ed506a63ba47218e9d04ce018c0cd82b28ae70c4c17c85170ae60d841518215000e39fc6b08e430cca3a74073803f033626d22b9c357062609ec17c820d069210842b98df5061915ce00382330cca1c8c82e8762832b038c0ca852a845308a40a784bb806200740ff419581c63e840ca86010526149a13fceb508963aea0cac31306ee0a6c151827f09ae20940038e7f06a606547fc821d163208da0cac3131dfa0a6c1b08195045e3af47bb8e6903663b521a9c43f0b463c5a0cac19d0329069e40f814e832b358413d82151daa3a74043826f007e1e1a071cfa10626136404a80e30686069c1ad83570ae625b42ae860104220c3c2c190a709761dfc161819506a625f22c1c3131cf6160c75c8d5d0956039c71882a71da210fc0d54583833239922b9c34306370c4c67441a7862615c4370896c81c73e8404a84d90626069c8538dc50ae60d641ab8e7b063615743008211061e3ae4189836104963b4481890430d5a038c77382231d323c3c12c8051036d0c6e26c8095063515ce189809509b215c4411896c834f3e8404a84d90626069c18dc47912d9069e189860109020c3c2b881a70d363b420d3c57106b60c4c1088eb91aba199c7f386471cf62a0c70c831b122604d43fe8055034d15c618982111d72180418784810aba0d8477d8377217638c434c8e650d6a3b4215acd5f1e0239f460282b48ad3142c32288cb1abe39f473388571c35159e5bd8b8718722d4a168c2d120e915268c588f882ef0ee40bb85528a5f2a34002874681a3)) (q (ReplayFast.packedGroup 6 0x1b5c230842b084e3acc75b8c9d0d063ae41f88d490076052218dd05b061b066472d430782fa396a182c78d02ba419c70242fd90a20be63c6815d05f10bee3c682f99226381217ac7fb1c090bb66058c090c4d0b7e18984ca85a324c40b542c5820a25d205dc34d01750a665258b1722da27fa141c299152226dc16f828f171e0a1c62389b7001e287414c8a91058a0a0c4aa8b0501260b440c442c585060b12174d12900310b7e14c8a91050625541b582d1836a23ca141c28305a2296c497829915220b7c5c78fef136d0b7e1688a5b067e186c54d89b7170e07ac89490c485a30a0c81e829915220d345e482d104aa26da168c2991eda2a42162c2c512a90a6614182d10532259452d42d986862dca168c115061a25540078a1d058a0a6452d800f12ca2872162c11911e50b0e7a0862c855344ec2c44299801e186c42a80028507003c50e411b8506241c08d89c885071eb4259892084db003c3d0424586fe10a438a86d1012d0906249913e846f0d1450c4229803e3d2a01cc0391a5209546964207939e1d42101c68b1fca040c0b981f789ba142a0e8c00f000507263f78e8c836f18242fa81a6836713f40d341aba16625da0d3d0b312962ad20d2ca65069a28da0c3c58f228a107c0c383d0812b025455b8160832b27ac03a41878b1e06942aa858f228a023c0c38194834b163c8a285df03ed0656275847b1479061e274897b030e06bc2c7915e830f113c04781048307019c0448447205505be0148c98825f266c1fc40e3876a05aa05dc2130c62137c45f40b18bd21072056c4c9029501ee43f823d113501be22084250de501b60788c2d08464352034d0011fc2129c225843b21e5016e1f381350eaa2d02001c00300b602b44a5831300f501966eb853c80b7252c0018fb10626000c2f4805b02b601a47d08c5100ca145c26582371ff2088c063890307d605ba034cfa109b202547d88313099620ea032c3130006016c032806d0461016e0018313041a084402d821d043201a403e894b00de12ac1de406f8e7e252c7d08313072e21b437a897b030501a610891e51296143a02dc0030bd20c4c02d8069016204e4037875d083a0292058c397015b3ec44a58fa1062602b41e5406980b6000c7d0806909ae1a5c09c816b0626084441d406992960c4c001806500d201b615184fe80d3000c034858f12ea31c2034c31309fe01967d084d900da3ec415d405b8422000c02d806512960c4c034807b9f6202ea034cfa10626058426a8fb110750196001805b12960ee468b839704223e8418980650546060a032c20d062608cc0fd801880b7000c7d0831300b6135c34b8e1900ca0c4c10340659f421a5c26b8211062625a40b5883a80b7252c18980030422016c69783c680b70c4c001805b23ca09ec108820d1f42019408382f505f608cc0fd86f505d20062032c2a3042a2f140c3859b1d3e372c76b825912e5016e7d0831309b2025474181a680070c4c03d80e300b64794001813900de04bc25583d30f8202942618f1f054e0b1c02a85271f9a00c407d82c30e2e114c22781ff060e0b6c2198ebf1e2e3a7c7858f031dae29041bf804b03a1000e02d80e300f60194058807f032a0d641ad80db00d20db40c7819500ca01ec18980e300b602c41ac835b00fe036c03482a323ca3e845f88229050e01fc06d843f00e225a45fe8e05220a3874001815b039203940d2855d0c020f8c78c8daf1c2a381c38b8bed0356140c70d41a59c0a069470c8529117a1c5c2298a40834b0fd41f98e131c2a151c2af8b8680d310fc18991e50a2e3e84255894b12d20c4c70680f11c0a0d641b08bf1000608ac14c8f77038e381c034824104890656058831300b6479407180651f420d84101819505460ad41808b1917fa06cc7188031103a06940a7419580fa0c4c1808e5d029e00c420a40b18626016c071807b1f4206541a4835b036e0db415380b1114a149c261845708a619148c18ceb0f4502c6071805b032a0d6c0db82a706da0a8c1ac831323ca3e84058822980a20aa2058c43f12d22ff47028d231bde056c11480b1050508a65fe82fd029e207c6f08f191bf602140cc8e07007e09b43c341b780b61c2a0cac3131f420d841018195036e0ad40d9ce051c2237840d98e06836f0c4c8f282de832b0c4c1808e5d0451016e071807b0a2e0194189820d0422065409c918100de05e41fd84ab04060f4c02d8e25043a130c17a82fb1e3e0b1c7c785e518fe2eb46338a89184d0656107820d0626145c7d08361032a01fc10e8e5d0956036c21f81b706ae0a6415ac94b12d10a667068e1d01e216a433b86df0d5e0a6434d8e06836f0c4c0ca821d095608647d082ed06e206dc5f885b7067625a4001827b1c1a387439e85a913790a0e4b4889b12ca22420cac19506260be410885171f420d8414180511c3a358472186451cfe03f40758c8885533874434908b07c10a0e17c83490c8a1e8a0cac1950a5506de0288282832b12bc6758313040620941088fa112d2348c08382a3042a37ec0ca81a581ae3d3c70f4195807e145c153843f20a2108c0538003084e387c2288e1682df3bac75f8f17015e3c1a071c0650e4201ee7d0831301c606540b084d500f625f40868109034a0c041ad816e834f081c1ba41a58626087472e816f9e1e0144162837480f70c4c0328fa1032a) (q (ReplayFast.packedGroup 6 0x396c04281ad1d62035402a808b1d76067c08482bf05820adc3aa813506f605e44ca824b1d4e09c41928005148a137c75b838b1d6a09fc321400589fa0c9404281751fee39da000c0bf000a175c73980011b6603cc6a4800902f200340ae8e05056e015402d400d800236cc0798d4900c203d475680b71d7639cc0cf851d088a037480886470c9a194434786bd038a1bc472d828b122d002600080e91b65000605b8ebb1ce6147422280dd0106002423086d90dae1b7432a868f01f2236c04b8001008a00ec0068e8b1a92088c75682890135042e2158d0f178503de3c6810f029d03a605b8ebb088a001406e80f301ea35247568e7300c203a417b8eb106c609ac46d81490d1103a605b8ebb1ce6147407980dd1c6a1e343a9868d0c96070a05bc00501ba39cc17e80e91d6603dc6a4824320f2010432386490c9a093c32a868f1cb602dc5e18073038236cc28b80f51ed63ab426e836302e63ac408182fa816f02dc07cc3071ce503de73980f31b660c1c0748eb301e636cc0028e7305fa2f0c329824f01ee0bdc3768e35027e396a07bc0050bae04da074c00501f23524079810b1d7203dc074818c81ef39cc07c8d4901e636cc0858eb9060e0fd407b800503b20bdc71a81bf10c107667568e731d620ddc48d410b81f235240798db31ce60c1c17a80f91a9203cc6d980051ce60bf44dc86910d7a07640858383070a3ad475b842711c5076617a8e73000a0bf44dc868b0caa147c07c8d4901e636cc07b8ead01ba308404b81d9084e0e1475b42fd833a066c75882fb85ee38d2085c0f31b6600142eb85e3017e324c64a804500863a2c702810b10410bd673980050bc2175c0618c93192a05640128e3481f339cc038824305ea38d40cd80f91d72147c0e1864d0d1e1034183867f1b6509f63a28e5a81f303e40428e5a81f300140388e7310623ad407c80f51d5a018417a8e350336110c06e82432022192c5368ea705f609f475842fb80e239cc4188eb501f203d4756844304860184076864703850bd6002810f20c5090e00285e10bae030c6498c95004a1e320ecc005018a02fc12d82571d163a9c0ec805f0e36092a0e1d0111a9106fe0028e7302a23814074c00f02160902002c0b7000a39ca03fc4411d6d002603f8423037d00160048d490076001475c851f0d42058c04cc64d0d1e0c12004c0f31b6639cc18380f31b660024759842b000a3ae4739851f01ee3ab406e8bc30cba1af41218468801300245db8eb4801303cc6d980831ce603dc75680051d7201fc06e80991d66002421184271d6e3c2426e8e5b02fa0664074817301f6040c8318e3481d3110c033851f0d0e3fdc12786bd0cc21a2437f828b038500262218e7301e636cc0028eb90186238c36d86d9204e19543fd8e0501d200241ec84a3122638d2074c0f31b660bd473940999ce603cc6d980dd0856011c47186db0db2409c35f865519ce1c7c59180971c6a11fc7028179221100160748db3000a109c75b82fd1d7d00160748db301323ad403f8e730886037438886ed0a2e137423086d91fca195417a87fb000a381418390671cb62d440b941bf884e3adc21589791d6503e66d98d4905f603e40fe86810d1a0a1c4288647037e0c164008e5a837f020c221806701ba145c7b584dd1cb605f40cc81bf02ea0d2c36942f581ba0c1c04b40e980fe03cc6a48e7303fa404403f80991d6a39cc07a8ead08860374063864f0ca21abc35e82f508ce145c37780e91d610bd607a831c83fb39cc1828d488133026405bc0b71b650266063807f10623acc06e842b01323ab407b8d4903fa3afc17a86f91d6e14342d38f4e85eb3acc215807f01ba324c64a8c6907223adc22084610a2e1c420fece730db61b64325865506120bd204cc07f0122325464980c71d7a0a1c2d4809907e603e204ccbf50e7606ac2b285b480ff01fc75d851d1ce501fe75d807f1d6a02dc6d98e730106019c22280dd033e02640fe902b05f6352407b831d84863ab204ccebf088a0c746a480f71d5a099c75380990db22fe432a83411d6e0e0421387151cb50d0606282fd129232c474542fd884610ac17e431d9d7e111406e82fb0db61184211842708563adc17eceb3070a27ea17dc0710186192c17e42438b523af205bc0f501e608c203fcebb088a01fc17d8eb7071602dc6d980f301ea352475680991d7e1b6c4fd864b085e090a05bcebb088a02dc32b865d0c961af404c8ead01ee39cc6a488510612057470240b79d7601fc17d8eb7071602fc05b8d4901ee3ab473982671d7e3a9c4fd84231eea25243fd8e8b1c0a45040eb8638816f02dc06e8e73063a38140ae818117ba214218ec44501ba031c73983090c9a194434786bd08c210ac7598c9d1d720c1c28d430980e2030c1a0885085f71114061831d0db61b643258bf90caa0c2475680f501ee36cc7398d49084e1fec17d88508683244c3c6430984d63ac41848db306823acc4268bb71a910d0620584df1cb50c260798d491ce60c24541878d17ce3812121c2431d650c7606e8461084e36cc07a80991d5901fe75d844500fe36cc07980f51d5a02646a48061088a037436b8149922e396a03fc07f1ce5026633b8ebc80ff020c75d8445018a052400680610002352407b8ead00fe3adc04c825b04ae3a2c6588ea680ff01846a4807f0d05052606e80c70c8e) (ReplayFast.packedGroup 6 0x43e07784450a32001472d810315a61fac33d81790d7a010423040e18942146400288cc81bb39cc1ca801d01ba02e40398e3507fe016e084804f00b501ce0cd801d1d7202e4002800f027205e44dc82031cb501c66a48005137d007605c8005000239cc00e8d49002a3ad475e800f004604e44be8179021238d40388ebb09aa3afc38b905880db03bc002875302161a446d986bd00da1182038c0ef0a3a01a43448752803b007403940418002108c21586d51b650076002801d1d6641e432886bd0c9a1a3c323824f200201c473980ef0172000464a8179134236cc0c58e5b010a06640e0851d1d76419c26a8e3501c21fd479280410a1a3cca00ece7300e6043c71a800f0039043e06e83ef1d6a0fd46a480ef000a1ba42538ebb0cf2142c26e819b02f23fdc7928e5a80e702e4006404181de00146a48061008241e403986470c9a0d8434781c108ba1b4c132828b221a3ab2070c7331769037606e80b903c23ae206ec4d30173001405c88a901c23ad4087838301ba3ae405c8519179a3aea087c10f1a92037475c80b901c23ad475980f7027f001483c86510d7a01bc079410f8172000437b40e181ba3ae405c8137034d02fe5f8843681733af406e8eb9000a0384087813f07e202e407b805111d102e630a80bf01720f9209fcebd01ba3ae40028eb5026e3d5402888d6826f127c2518ebb0223419c71a410f9d7200147598f5907ee3d3475b8425116a03de28f8e7281c303747b180be81bb11fc002800119263254249848f1d66038426680dd084603dc6a480151d6a3af408781110ac6290407c8f9b026e08ac36485ac826f000423f848f09263acc07080dd084603dc6a480151d7a3ad40888563000a133408780f90b2220aa088c37d0d8e409c32086db1fbe3a2c1118ead01e216a43c140f981f24674477410f8b26121455c40f98aee197a07bc0051926325402090790c92190438f839f074a3ad41bd837f1d6e3af404786f90a8e3afc7458c6b0aca200a070c0f70846038207bc4931d6611fc00280010dee352402090790c92190438f839f1d6a0dfc079c6831d6d037607080dd000a133445c80e980a23af206ec4931d66000406e40e189263acc00280011146037621590711b6502fe002850b11963aea05bc72f11ad026e09c8135021a125200ec10904810046072846f012d00167398001000a35240088e3502b2054475c8e05002a01ac75a8eb306fa110c0778ebd1cb6040c00e8db302fa10ac0858bc3008a07d404d851d0cba0fb475686bd0ef100760088e3502a238140028d49009e00040ac8eb9002a3ad40778e5b0206110c0cd806300da026c4b8801c8137004471a81511c0a00146a4800102b23ae40358eb3002a3ad41be8e5b0206021475e806304463a2c0258fdf0d763f84319887b0ac607340e785fb094a1712036c0010f5500760428ebd1d5a08ac2d4806d08c609ac13386d91d623a9c7f281d717321a6a008c0051a92000472d80111c0a05ec07f815f1d72026c015801d01020fcc07780331d6a019c2218001035e3afc38b880f1d62317475340338002026c00e808107e63ad4033844301de3af40888033006201ac7598e5b1c0a03fc0bd8199010a324c64a8ebb0a3a042c6d980b71d62304c05f8ead0b5201b41338ea70d4a3afa05fcebb00023af40358eb304463a2c2a3801d0102472c11190d50e7e149c31b40b7810a0d248818c5d1d5a3a9c1398bf1066a092a04dc00100d63acc72d8e0502f606640428c93192a418c75d809b07e63af475a827f01de14740118067021636cc026814f035a056c75891031d5a088c74586c509d6151c29387888137418c75d8e05000201ac75980491cb605ec85380811b66008407082451d6e418c6498c95029e035c0ad90f880d70fd4029888d04463eca008c10920c6325464980051a9200040278081001e04244be80111d6a3aec03583f51d7a3ae4294851d093e1f0c0288b4e80d704240028d49001e25f408a814117ce2c6424a84af02cd00461f983f10013056c24a400580e205743c68e05021207f475d8009000a053c00880d71cb62e9c37c8eb31d6e137c3f84005801201c40b18eb903fa0574702878d0212039c75a8e5b00d60014006847f09263acc1be800f026a01546d9817d008b10ac358400d801e04e2002c00f035a1fe40bc80d71cb63aec08480e704823acc0208b19060613ac2f7800523020b1c6d9916b087a091420c8eb6800b3ad41be804102f206b475880d701aa396c13f8ebb033e039c030847f008a36cc00682450d62001475b842310c9011623f8179035a3ac406a8eb5033e039c0308045000a092c1be8041035a3ac4042819f01ce018404d83db016e192403b40b783ae3a2c1be8641074615142a3856081371b1c813864120561c7c13584231ffe3ab2022ceb50082039c022406b80e20be2022cc85185d002603881631d7207f475d815d1c0a1e3408480e7192632542f185d70bc200246d9803b05ee0afc16082b71d620904759806b1d6a09fc1528e5b1d76067c073817d1d623aec0308045049600167538271000901ae0848c93192a053c0648e5b02fa091475b838b0df2200c2b58e8b208e01ac753405b801e04ea022ce5b1d620034759805d092604ec16a82b91d1601ac2ee8ea6801b0df42c283d8801301c40fe815d1c0a1e34073806101ee))))) (q (q (q (ReplayFast.packedGroup 6 0x460048e05002600446d94013800210bc80c400d8012014c6d98013009a015c0068eb3085e0fc405b400d80120e5424e800c80af014c6d98013009a015c75d8eb9001238140008eb5093e01bc0518423085e3acc43d91ad164501be02b8ebb1d723ad424f827f0012381472d80ff00a636cc002817900de3acc21785190a0a137475e8a25148215b4468401380ae3aec200801280af002470280531b6602642178eb3093a108c72d80ff0002015c0508179010239ca02bc0091c0a3ae42418049000a013402b8d491d1641e432486410c1e0e9409281eb10e5026604c8021139902664bc8eb309d2113c0048e051cb603fc0298db31d7200140008c93192a028c0bc8bab0cd6093c5e9839309ba05cc0d081a31c6a304c75840818012381475c8e5b01fe066433640139a9203ac009405380123814008ce5b02fe0042022c0091c0a00560c0801080273ae475b80091c0a352401e80050a3201d43238fe1008a004c7598841002a3ad2022ceb70087114475f40139d7214646a48445000a0024702803d00ea194435e84610846428c26e8d490012381413e8e72802300247028045002200247028043000a004c02983850102352405c885108461924307812308fe0264117805f07fa0f2204cc0091c0a010c00280530102352439b80b8810300440298099010102de1c290f11e9902060298011070a020421189fb1d7d020675a80131d7203940048e050086025c32e86bd11c639ca029c01301ca00247028043000a3adc21380970cae19bc0918011000a002470280431d723adc21380b91a92014c23f80e5012e197435e8441012211842588c911d6a0e0c1f883cd17820f22009c0131a9212bc07280091c0a010c0488005032a191c324824f0c1e048c73980091c0a00441ca90fb107a396a009c08100233acc5e186570cde00144d08d490012381402180b71d72004c23f80dd0242004475a83f3003a134a008cbc30cae1afc81386530856020c033801106fa158c1d0863301c307a433140dd80123814022c0ff1cb5004e5e186570cde039402180450026048a05bcbc30cae19bc07284831756004c022409987e21a0a008c44308560042040c00100d501be4208fa517550076000801d00de014c040406f803a0e0c28b80091c0a00146a4803d01d601bc7b480d7087e3af4273809880df352407580091c0a00f428b800500020fbc03a8ebd0c9a1944011868f0d7a01bc04c843f01b60b8475f40998046000433b8ead040a3afa037c5170a5201760048e05000a06bc71a8e731cb605ec3a9401d8a2e002470280051d66007402e819700de352483c80eb0c9a1a3c73980799cb605ec0e0406f81ae00043d4405d803a3acc28b8005000239cc02e8d49008e3adc047844d0df2036c13a823080bb00241f9868300de38d402e8453006501be7598eb7084a110404480ef0a2e002470280050002018c0cd8c251b66022c5f881791762099406d84551d7d01b68538db280bb0fcc6144047a0f24274037401d801a3aca00ac3ff027d003675c80091c0a120c0028f5501d22322004c009002a00740868495001900260048001008e352406e8b9f1b65011e027800f02690076023800d08fe3ad400a8eb90886007428b8005026e069c262861707721b8c75e8fe1016e0f72023c05d0002038402380dd1b65011e002806d1a9203ac03c804680db01740008080808f002400086d5003a145c075807e808300141f88d4901d6056a00ac06d0132011c00a8eb300ba124c1c189970d66164c40d4015808e01b4000801d001200546a48041088203ca04cc00100122e7a036c001003a002400a8d490a2e3ad4023844301d60104759849300da108c23080710db501b60208eb301d6002400e8517000a000464d86b31b660e144288eb70ca2109c3a44047803a1324006c00900190106004801d0a2e00140209079213a1bca00ac6f709920032004c01d0a2e00140008179001236cc02a8e731cb6066404c8eb301de0704346864b20f2352407b8eb9002a011c75a8e35088601b207bd155003902667398e5b033205e400e8517000a03bc0e0868d0c96070c04c8eb5088639cc00e8517000a05e4077800100d63ae429480df022102660048db300aa000404c80e18102352204cce731cb6066400e8517000a05e40778bde80ff108c217807f08c1002600e85170012352404c8e72801300740048eb3000201ac29540df83361d4c251810f0d1102061f88080801303940bc801d0a2e00040048eb901be005475a84430215037e0bc800513423522023c6f70992016a004c3951926325425780471c6a03746a4800900b5037672d801d0a2e0014428864d0d1e200473940479cb6011c0bc80050856025c35b86568173214406f8c4480e712dc19e401d80e6007407b8eb880e7038475d80b91ce6037402d80731c69043e7f0900107b2004c0a340dd9ce603747598d490292058c0878db282c703bc00280010daa056e211842f1d6e11045f54149829239ca04cc005013221420a4c1791a92007475c8e5b03322c2a070c01d1d7202e40a4817901c238d402d8d491ce6067c58540e1803a038475c4149803a3ae428c80dd1d66017405c80051eae38d425088cc821f0014183886681bb007475c80b9000a037475d8519088a39cc0878e3500b6352483c871d0ca205e435e80410de5) (ReplayFast.packedGroup 6 0x14c2ea82150add014e02983d10a4e141c43a81930209004e7d880530b1e004c034806b0bd243dc30c8059057e2b94036c0530b1e1c9a035c06b216605aa035c06b00a6004c197858f0d3901ae029808b0f660632034c4731a0d01860d98abe80bf04ac47b405380a6149a02ec00f13a90166007834680af358c2aa40538b1e16bc1e8810108ae09e42d28fb7042a088402980c90a45014e02980cd0a29014e3768702802742cc029816b01c60b44009873e80a7014c7db858f00ae12441e180a080af014c293858f1f6e10e4227892280a7149c81b858f0bd2014c30f805708723e6c1c28391089e154402f87dd1245015e2c7814c80a7149c2c785e921ee0534208404d9172202c437404792ce0d344b54045808a011c30c8591009a104c029862700ae02ac04785d7067206c416240578b22011c30c804d0156014c3138413011e0d7416240538c46173c19b404d8bda39e2023c591008a104c0468047009a14242a0404d808a164402391190826248c0ef81dd0a2606c40d79188808f186427580ab0b9a39e2022c59108721644022884b00b2164402286190c4e03d44ba40458b9a13ba021c9531fa608d420080cf066d01062368488806725a41e2402f86921eba00ad0b31121004e1e882230b1e430c415838f025d00362ef85510935002e01a802103fd00265098236800b42cc59280510c1217d458640019ce600547598001001600142888ebe800b3ad40068eb70702192c81380ef001238140028317002628c46a4400b80161474077819f00123814002868d00f100560228db3001614740068eb70892067c0028425008e352407784610dba1a3c4b881c08003002c28e80ef001a3adc22480091c0a00140198eb500023acc024837f084a011c2308d490db60fcc35f88271d7100060198eb5008a36cc005851d033e0024702800107de0fc475c8d49002a01040174033808a36cc005851d01de067c0068eb7000a00041c080431d6600cc75c849f062e1b2c813868f0db601344dc4043801a3adc1c0800b0a3a03bc2248005084a011c2308d490db6004c8138316806701146d9800b0a3a03bc0cf800500020fd4038868d0db601340e0402f82f2326a009c00b09e6002424f84a700263ae200ac03d0d424104206400b801a3adc2208ebf005e3ac40ce80151d723aec0068eb70112002470280010016352401e80e70d42015c32682710d1e203c28f805c801700247028ebb1d7e00040178eb101de002c0298271101e396c0bd80ff035e38d40ce80151d72001428f866d01be3acc0218eb48017005475c8ebb001a3adc0048e050016019c75a80431d66120c0194053805e3ac400a8eb900123814029819d001a3adc04486d30d1200144dc405780c23ef4350404d82f201fc64d404387e22f42019c425001a3adc1bf80091c0a0124002839f0d8202d40298122805f000475d80451b66022c38b8ebe803b1bbc07686a8802b00140048e051d7600746a4803d01ce01d43239001002a38d407e819b0289005675d80451b66005475a80050012381400e8d49007a039c03a8647035e0c34045800d1d6e111c033808900021b4c13280db08ae3afa00ec00100d6003475b80151d6a111c1c08eb3003a00bc36c803307b6019c04480ef0a1a0c6c2d3855d04ca3afc22b859e803b3acc00e800d1d6e005475a844700123814002851701de109402384611a921b6432a87fb00d900ce0068eb7002a3ad422386c7204e1b6c017851701de1094230402f801a3adc5fc81f70815007600e800d1d6e005475a8381088e019c0048e05000a00041fa8d491d7a03bc01e8075004601c43238fe120020f6c52087171d6206743b28ea7101e06bc72d8e3501fe051200ec0151d663ad475e83f91cb6008c0068eb701de002470280490702111c0338089000a000407f817b005e1de400e8ead1d7e3a2c13c87170eee3ac435d8c5d0c663a9c0e3824c805f05ec0cc80ff084a01241c0806701121b6c36c90270cde1afc31d8fe51882158c09083a1055e14cc0698172803b003475b877904463ab200ac00d1d6e02240048e05000a20c4759804906fe03bc2208425002a0fcc6a48ebd20f2430432386510a8e093c35e8e8b0ef2396c7568ac101fe066420490810ece08fc7534015801220c42298f69071a005424d801c802b2fd482784d8802313bc285400d80123814739800d002a36ca006c0111d6a39cc00680091c0a1a0c1f98e5b1a921d1426e8f74802339cc0268423001238140088eb3000a396c04280ff033205ec02b80690066010c047800104ca036c0d88eb104e200bc1264069801238147398e5b02f6066407f80850066010c026842300223acc04780050002063c19f805704ca036c0d88eb104e219cc75f405788860df403380ef00921b4c8158c2d1fb619ac35d902702420e840708562806739cc07780091c0a001475d8033033e147403c405382f6396a026c0431ce600340048e05009a3ad47a6868309ba0fcc72d87451a91013602690d51a9101360088eb3009a13cc73980091c0a100400290790c8e3f84127887b1cb603fc0cc817b1e6205ca026ce7301de00140008ebb033e147401981c102f2028c010841a80670044759800d000a1a3432590791a9200cc2638eb480671a2400280111d661a3432590791a923aec739800d001201a4009c0331c69)) (q (ReplayFast.packedGroup 6 0x275c2ac88c9072a455487d406f81da03dc30d804311420cec05880d300dd03b6069800f12ca0052069c115001e25a409780de815707940078015015a010c8f288a08133003c1698014809b010c450800f0e5a000a021c0ab11f223dc021800f06c221fc04c88b900be034c076886f009a476c1ca80fd00260484474811319024584054879712d103f67e988ee81db034c05588f90052004c44388ee81a7010c04c805f11ee02ac47c800f002a03f403d8135207a449c47781e51f6e0a0a04cc8f710fe02ac47c800f002a164409b88ef0bd2026442580fd055a0d3480b4099801e005405588f9026e23bc2c8886f01a623240768bc5022a026209bc8f7015623e42988135110e11f209ac87f001e005406dd04901f902ae47b800f002a02ac477887f062a0a3c05a913110de221c07b40ab91ee010c43f828f015603f403d9131026a017c2c540ab90fe0a3c2d3800f002a0d8405588b9026a28b4169825d069208d48778263059a060406d413583ca1cfc06f40ab90fe23dc2d3804311c21cb4211840720d60a0c09a81e516aa0e542a488b3072e22940554135801e00542d38361145a0d2414782cd1e5e1e6c11a80db90de0aac06d411b81fa003c08d41059f0e235a021c00f002a04d447c810511de010c43780b510fd010e08288ef026e03dc47b833f0085041609b80f7020a2b0c46b4105826e03dc09a88f910fe0a3c1b28349020a013412f813d846a2502082c00f002a21bc08280d31191041608280de826b04dc07b800f06c2011409e801315ee21bc0268113026a06241a4896908e6061c277413d90fe04dc07b804511de003c00a81eb117223dc88888c908e6138209bc87f069a003c00a82ad202e23da09ac8a102260d9a097c06d029504ae12f84270b15049e46b88f711722384538829e824b2784488809312c104864d780588107252c0414087a4320332042c1b50029020e85981210f92021c3a68085010606140da872a810f42cc3b8812702421f240418087198221740098847224a0492093d0b3024e1ed4431834902421f2441b8f950e55049e859832d024904867d0800f0f2247940904125801e1e42090c32d0f69006e00d898680cb0774032400d801a2752016c92d14d606ec57c402b805a00ac09041239296044a090c0371caa04d208dd03d0029044e398853e82232a545c2916112b5035e81e8a4281a32ff45ff8626818712a44b040ada07a03f204cc01512ca03f203ec00f01d100e6477811912a10096028811501f2003c004811d004a046409180391716063c19f88ff207a298201cc099050615d45a980f900fa2dec25c803880fb0a0c2ba8099000e02b4424847301a100e603e83c1007101f65bd916f16d900e622f8afc804b03e40078009023a026442f8119022a057c0a8815d00a2048c1418007023603e40128039093a34d471f821f022100e60038283004600e403e83f507e6044c68b820d0a160804724855f1c7100e600382830072345c28582011a6d00e6322802307de0ea41d983bb1a66157c17f8d2b041a083c10b821b0f72092c01c4025800e0a0c0078121031e063430f8125004a12341d99019018603d40a78031027a078a012c49b1a2e17542ef85e308ee0094831820101aa035c6af85a30fee0bbc7624125804601f41fa83f30226345c018820d20c6053c10080d501ae3c82090c14b024243540c64123a31e2542090c2831aba0bbc6a584970abe11d46b687811ac9046e0118849174a0eec26484770dea0144106828303e2044669a8e3707e2157c72340ad800e02b404c40f981f223c4475810f8af60a0a086d1b90a99042e08e91c8820b01b44924101865205ec4b240fda16603de44d8895112503ce03684d881db121c1df80590869026e04d849c81bf42cc06f88b280b3016448e40e996f22882072c035024d037612d9160801b033406e90b3001a03a41ca80e5077e252c49391d5154d03a606e90b301ca03a406f8abf14f6069a074c2bf0f2a1fe484782490b750396072894b153a2b5c15f8795165e3d7c55f910f034d03961ca894b057e186c4b98927153a476c2008a6f23aa2a9c665847309e62b94071d0bd0505003606680dd057e00342ab855303e618943e687950aae07cc0fd81e505d20b2408d82d2801b42cc06e82bf0bd2177c2e9800d01c6156c31289a2801b0b240b58f4903ca0b4c08a800d0235038e29b859b0ba642cc06e82bf0c3617a407180e51e2e3bac028821505061f8c3cf40e58442085c77c805105060fa46d640e38b3606ac071831312960382071cf1715ea0144070ca65051e25ca06ed0b301ba037e02881b681bb28dc06e8927207a079406f8e3d050640cc7e0802f14c9037e51b82ad0fce0b2430e897315ae000c0d2901681bb259408c88b281b70cfc19840d3823e44bc8e481e5072a453a067d1c9072a257c16940cda166214a05cc58f02ee05aa05bc9f5112a42cc50840b583d615f2055c8c921f62382051c0a300a2253c52340a3a1662952050c87f12c204744c7409980a22cc2044c0510505020615689630bfe0b3a03fc1e503d61cfc5b640798ffe458203ac119129901c6470805f1e6501be0078015062a0b4a036cd09099a1324035c8e915f6235a034c58f02ed016602288e680a7133c18f4015802a01444a788848027004c1e8852b00da3edc29b90df07de) (q (ReplayFast.packedGroup 6 0x173400584bb007a008c0288b3900de007c7c68a77015e300c0218581100e0822021c55d0f02303201ec5e90bda12ec00585e701d207942e386230b9217ac31085cd007a41f4595884500de23b408e82ec807b179c2f680e90bd22e2c0468043007a436a046c5e90bce3e0c5c5408380620184118407780e217a42f684bb007617ac2f68fe9172a2efc2d480511f1901c60308082807700c45d480eb015201c43248655006200ec5fd815d18c500ee01885e90bd617b48c0813902f201dc5ec803b1786025c6618423079d01de2f585ed00620b1c08480e080e300c42f485eb150201dc63e803d17f6017c65e40618062023410885cf0c46018406380d100e209ec0e9833280e301c407a80e70bd2179c2f585ed01f200945f980550276315c08481571831039e02885ed0bd2179c00481eb171616a417780e701f103d60188ccd1916095465b40e780620386611815718c5034610880d10b363452068c5e90bce03360288a9e818f0184018823280c3084410b8060811b023410b8bac811b2efc02885e70bd200c45d485a9171617b447f8ba0811715d4087408980a22e2a038c03100e22f645e7825517a9020e018822c8103157c141406b9806157c5fb405d929631cc0ae801e808709a43b083548063003402e8031011a008c045821b044e328c5df8cb717962f9201fd03d014500c62f385eb0bda017410d8221044e02a403580310272010c5f98bf717de2e5401f80e702ae01dc040864705d63f9c8858c0080630174113821b00622e8c5ce80a900d6172c2e385cf0c46179c2f585ed224606448c0808301ea2e5c0ac8bb909aa149c044856b0e2e0c2a044c5e7181e02245d9403182f20174110821b0c4617ac2f680c718ae316c8918083182a30ec3ec803101d60332044c55f0111033608181a1007e2a04323824f02e20c845778e3118bd031e311818f00ba02a40ab80e70442086c0418c19007e2a04323824f1836039c0bc85c70b9e188c2f585ed0fb2304401880fb033205c4190830b15de09dc1258c1e8107188c2f585ed057901ae31185eb0c4217b46398bbf01060574619806b05d902a62f3809d9296007a02ec5e719c202a404e8bad18ce188c2f586210bda01740ae80d100d7042403540a98bce33842e585c7043a00040548cd70abe15bc04440a98bce17ac1f988a519b90276028801e810f1b3c063405d80ba309a041c157044e2efa040c5e70bd617b4619804317d101862cd8ce280bb2eb40ab8c66801b42cc4a5805d0592020c03080810356021c493800d146e0cfc066897301c207ac16982cb04c500361648973207a07ac006408792e602045328061035602d4090408183aa2754054892712e6020455380870a8604d2040c97303aa27540978a37024e07544ea812f146e02a44938ad7013a2a740408abf02d2069a040c1d513aa04bc0408a36813b467c04e412f825e04d60ea800c825f07544ea8061035625cc1b484811595046e1568faa815307544ea8cb9146e2b5c4b9802f855a00bc80b4061801e275409a8013019a25cc0f58061124e02a416940618236018409a812f067e25cc00980cd001e275430d811b157e04dc5538705153a2b5c4c48f44826f04d400980cd001e27544b981eb155a0b4a09ac973158a046c55f800f13aa13dc00681eb059a16f4315412f92e6003c51b808313aa049e82480cc8237017408d8127019a221c4b98127019a07ac51a411b8236049e2a181218592003208dc92712e6033490c8a67154d02b607880ac820b40f452f40fd8146253403a8fa716d101d603a80b681ef29640f589c081bb037416940f392960a0a076c94b216629d2065c0cb01ea40642ad40d781de03b2010c0d7001e27c40f2802081af079400789f115ee035a041c54300190076041801c81db020c5d840b3810602ca06fc08320dd036e0418fda81a7020c31f40c7810619a2062c0830da5005e04180168163020c31d40ad81063f0a055c9650153046400f409996d22854543407b934e4124529407180e2096412d8ca880e331ec12b8c7c80df1cd42f5880280d71f6409c405f8e6a0b5c56d404380a225a200fc04d00d5005602188ef002a013447b800f062a007c0798598803f0134474801f00e2235a021c015008614b455b80de8087007c47b858f0086228400a806f00f60cec8b3805f0b0d01be2c488f6803f005402188a1001e1cb406f806d1f5e176c0014015801e00544b4804d119204144744015809a003c02188a10686005420088c9003e23840b08b7c803f13bc23d87d8802b013447b800f002a21fc00f809900f60964037409991ee003c02688c90152026418a858d0b7e14d41418b5502c23dc204cc00f002a026405640a9801e005402681e500de079408d401f90fe23dc00f81e5015201ec13040a983ca02660078015009a01be014802192d20b4a00fc04d11ee007c014807b0b15007e43f800f12d204e4019801f00de13440548817018e008420d8e0104aa383a037c00f12d201bc2178099229e0c5200fc00f006621fc00f806f086210bc13088f7001e37e418a406f801e04e44b4804d1c020c5439f84db0fc2388a00fc00f027225a426880a9018a031c00f8021049a106c704404d80de049c30c804c80df003c00a806f10fe02ac477888701b502ae02188a1015601bc1a185e90162164c87b85d911c2) (ReplayFast.packedGroup 6 0x1f0c007803a8017000401587c3076605b4390802500320b94022800b0c32345c23983b1074e04a461f8037220e076c34f820d1f3a0c4417387db0601002e3e183b3005605b43908025003201a40078a29008a142c5a28f7507f201340328ed31e263c0438785471d36088c0058fd0809b2d1411391ab210a1db40714025801e0c4c00186190a162d1466f401980021f0c390801f008a0ecc015816d001e006430c8d1708e6036408a812901ca1a7401b81db009a207406a82f3009e05bc50f83451dc9006639087c3076600ac0b6850b168a015c04f8059187e009424e849b003217542ed85df041a0a042b580e2804b1c843e1850b168a00ac02b8059013e0ecc0b68129031600dc63882db061e19f40128d1280b300ac3b688e50b36062c099405780561e2a022c7210f860114003800f0c360ecc015816d000600a4243843d0122015c02c8a2880af044c00f805700b643bc178811080b726b418c899c80af29fc27a8a8a808b1f0c007861b076600ac0b680031ec601142648029022600ee01d8961016e03a44e28999122100ee3e18f6309920ecc68b8115095e11cc02b803b152a1ffc0884057935a25ac49c890480771f0c4fb90ef151e44dc39f402b801e1f0c2c88721129600ec015801f0c3a40a4001862500ae258405b80e9141e271202bc00f2052000c00f804f057e00a41148caa809f04544b28a61014628ac5078966809b28644d98b8b16f62a3c4cc895112ca00a452c402b8f861c844a585930056252c3e1803b022a013c026800703d629ec3be404d800e003c026404f800e003c169804d94f627fa01dc7c30e42252c2c986250766345c24d846b0bc600ac5a2800709ca00ec01ecb5d15f62e0a01dc953046a0cdc3188a7b064a292a015cb45223a2d4a012c2f30b36013c489800f043e1db4015875523123f64142835f08a200a405f40159eda09541934007a166252c00a80070052003c504802500f62db200acd21163e269c0128b6d002a2bcc1cc800f141200c60f5810c804b001c4d3802514a62dd40078a09055a405c1a68a870686046a012c02516ee269c003803119723fbc5434031800e32e41a4802516ee2dd4003833f134e00545798a87051e0afc19882350255009600080070b1e212c00080130b1e269c414800714a60094141853721be3edc0e4805702d602e41d58b1f16ea08f430089370c7a1f7404a87c4804b269c0188a52802b20a4003801516da164c5548025075e00ec38d8a0b0f2900ee5ba89a714a600ec71e81e5007900965ba8007002a2db44d380250a5a178429d87950472294a012c01512022db200ac015004a294a01ec00f207a282201dc23b05050056003888714d22db2003c007002a252c859804c800f252c8598007001e28244a3800d002a269c390807f225e2c7a003c00f1412001c5438947023206d457981890126269a00ad0b3000e00544a58a86802b00544a58b68802b003c4a58947000e0264504803b134e037408c80148077252c01d90b3128d00ee4a5803b007a42cc4d3403d800e42cc543899916d100ee4a58b77001a003c503894511be04640038a8516ce06ec14b850b168637dc25c8139099a3a12003cfa11296001c5bb8883000e2ddc52980251f622db2018c23b16e900964d3800f20922822003c9a70b4e20a40078a09000e2db45ba82df050608ec52982bf06762a5a003c1eb0cc640f4141848114a500062f385eb114a000401886210b6200f4000803b0bd2172c2e385e70bd6001c02e8d0b00b63374603821f0ad6009202ec0011a2a000401d83f3107e17a42f385eb004a016c60640078bce17ac26b8001007617a42e585c70bce342c003856b043e337201ec0011a1a00f402e80011a290176000803b0062333c61b8ce318ee340407884430336087c5198ca4807b00ec2f385eb07e6135a000c03b00020894006803b00ba00c431085b707ea0fcc000803d129617a42e585c70bce17ac2f6889f004a333464580a101ea444c12d843521aa2f9202ec03d00be2cec02e894b0bd2179c2f585ed003e12d44f88b2d191607ac050405f9a16017601e805d000200c42f485cb0b8e179c31085b700be15bc012405f843e00ea02ec03d001a252c01d83f100ba018401886210b6e179c2f5848300be2ce42d48c7c80c300c431085b71296330c2d48f8c80bf17a42f385eb0906151c596405d806218842db85e90bce33240308c86807b00344a58001007600c42f485e70c42017410f803d1992321c685805f07e216dc030ccf50b52151c5c5405f993e342c2e585c70bce33f42b78080807b17ac2f384d500ba00ec02f85ed0bd6016c09c803d0a4d017e01d8001043e00344a585cb0b8e188c2f3862105da301c1f983f5113e01ac141405d8bce17ac452403d800200ec2e385cf040e082a000c5e70bd6000426a8cdd0bce17ac0b04001801a33840188cbd007a145c01d85e90bce16a429583f307ea335c66a80af0002086463f8547011101464a58b16807700ec01ec031142d00ee01e8077007601442f385a900b9014601e80770076018403886230bd618842f685a918e60bb46518fe902121b94619404392962a5201ec03100c208b404180610bd217ac01e8ca300be01447c68bf6807b01dc075803b04d200f414a82530d5900f601d82690106179c2f680e900ee17a42e385c90bd6)))) (q (q (ReplayFast.packedGroup 6 0x33a052c3990219014e07a8f33005500ce4a9801f0b1214d4079858b0802054419f85e30baa00a43758250803705240b78135047a047405184bf21c10006000801b0692041a00dc01b00a6003c03081a923ca023200dc169059e16f43164001801e014c150801b0002029405381251a4200ca052c2a10149000602985270546000414d816912ca03243dd8ae08193007c86d848100f502f60f2800f23920e545aa801f0732016200dc01b01920c4c1ad81d10c3e0dca00dc00101960dbc00d903b054e149c2278211017a074200dc0010c020844029800f22f6006c153852703a21764159401b8232006c0a340cb8a4e04c40004009811a0182000c00f00a60274004816b02da05c40a680cb000203348f2816e80030a8c029800f02ba00040928032829b003439f83b5087a288c51340cd82e2014c04e800902d605b40a680cd122a479403f414d8196014c0078f1f029a00ca066c16b02e2002406580530546003c0b6828702d200dc2cd80cd000204ac1698259006505c6029800f013a00240b5816d01e60a8c0b48593006e14d48f2816f011a259403a807f1592042a0b7c09900c2245403d416d864600320b5c2a30b360c4c78b40cd8bb243b4672400980a60a8c143800f003e03cc0b4816b019a436c004416b82d6007c3ce85ab012d05ae2d580e880a7014c00641699a420b6400790b30569059e00f85310a9a405c07b4163822a015424b415f8c0209420aec0610c36023201cc0550071021602f808502be0574074415f82be0d9c1a4834d015e0afc199889d06d5057e042805e82bb43bc030400789d6001a0adc4ed000d05462778006829f141c0034021a166008205cd0b3017104c63008292824f017c04e905701f5002e29b8601001502d68d780fa8007000c006408d829200dc04680b481c7254c12e89dd003e07945dd80f2811b02bc01b80e3017e052409382df0119038e8a9834d0b7a405a069c45f01cd02d64ee80f2805b039c06c80d701c200b403c40a98396027204fc0c70376024204dcf6501a502364a9801e8103026404e912100c9016607381eb0eb1013e8a480fa807b06d404e4037807a02a4046804f006e02044358059003e02d41364059810221ac04d80e3011a00f4054804f006e0a3c02c800d0f3626640f28131013d0206046803d0152013c01b828f06ca00f4054834d125e020204dc08d007a02a40278037051e026c7b680808137026c02b886a8137023401e80a9009e00dc04e81b521dd013e04d886b007a02a4046809d036a1a54027834906d60204143897521ad04ee443801e814307ac1698fc70219026e04d80590172007c046804f029d016604680a1007a0544054886b001e1e8409d805923aa486487081e5072a007c2578f4916aa00dc07990bd09e62664294809e82a3023402780810052218c1a4815104d9013e01e80a9069a0d94007804f0f4105668bd801e82af06ec03c4151807a02a40468fef006e004c00f81eb207a01640a7c8870101007e4a5801e804b252c01240219296008207bc94b01ed04964a581248187252c061414d9296196a016c94b005900ce4a58032808f252c023414b92960a620a4c94b143d051e4a58404827f252c25e413b9296130209cc94b057504de4a58aa2826b252c16e413392960bfa097c94b215104a64a5875a824f252c3c9412192961d2a08cc94b0e9d044e4a5857e8223252c40c410f92962052082c94b16bd040e4a58a4a81fb252c5a740fb929627fa07cc94b145503d64a58a8a81d7252c57140e792962782072c94b15d9038e4a58b0681c3252c53540dd92962c2206cc94b15f1035e4a5892c81ab252c4a640d19296256a063c94b120902fe4a589c4815f252c4e040ab929627c2054c94b152502864a58b36813f252c5c1409b9296216a04cc94b131d025e4a589bc812b252c4d64091929625aa046c94b137502264a587728107252c5c240819296297a03fc94b147501ee4a5896680ef252c53040759296290a038c94b0f6d01be4a587b080d7252c48f406992962462032c94b133901864a5896080bf252c488405d929624fa02dc94b126901664a58b37225e256201ec94b001e1e844dd803d003e07ac8f28104807b252c01e801310b601641a48fc100b501663d7805880b70b7c141403d929600f202cc94b12b2479452f800f01561e8202bc94b110e29a400f405588e6001a005c61b057e002a026c50101ad011668b8006807313c4003402fa20e001a00fc01f005e015200fc045003e01345a9803905c64472017c02f000e29ec5a9404d92a204640264039805e4794547402f805e254401c81b511dd00e6022802f12a200e40c487ff136500e601c802f96a617e40178a59125e18bc27984ed080247dc11a858b171100be0178a8f069a264202aca8f005f003c4d98a19171232e40178a58809f3b1c81e404d92ca2962022c00f143100ee4a58b38806f252c5c8402ba166252c53f400180023d1a00cc0011095002e00085e48007252c1d9802b02da1f0c00787210032142c5a2800b0626337c001400b801e002c39087c300322d14285801f0766044c01b849d1bee12bc2908074806f003c00587210f86006408983b3005610f4022801f00aa026c2578b45001e148407e4019801e002c39083b3005605b430c80030f86044c68b801914f22e7c38891068033) (ReplayFast.packedGroup 6 0x7201dc001024500762d3803900ce00ec0ce91db088603bc1c0801d149209bc3b280c5204e1b5c22183d915f6119a01dc039003e024c033800123b6110c1c081850312068c07f803b03da079c0f580b1007a0dac066403d84d603c40c1403ba3ba1e6c2a68ff501e214cc232403980720004002803b0056270c69080f48077007c002803d00ba46bc007805513ee017a01cc001012200f406340338d260272012c003000900463bd81e903de016c08b80da80030004002803300aa00940088038804b023c0124033862604a40fb8cdf03a2008c789401b80aa138200bc055000d005604a84f900c9001600a800f0002001407d85f91a0a02da002c081002e006c01f800515f60352002c03f007600140f281eb003e00cc00a833b00820e545aa8082807f006c019801700ba047c0b04033802e049a002c03b002e0054019800500a230e424080f2807700ec00b80a300ea006c0a481768077006c16482b512c900ce51c809c80370054000800d00520b240198015068600ec0f2873f006e027400d811b023201d408e80bc807700a401d4033827600cc01dc09d147240f403a4033802a000400f81eb003305fc04a40178002005600a8019002e034403e80970152010a00bc03b007e006401d804d002e00640078084802f00dc019811f05a6013c1a6834f00de44d48ea811722ea0aa42e0804b0b0e0dfc46a80171fee1a9c7e585bd197e32bc315405b852206e41b5404f8c5a16f489a4033806e01a41a680bb0066084a026c03b0032003c0278121018e017402f8173132244842fc90ef06a20d3c026862a809f003c01d80370032021408f8168807700ec01b80eb009e01442fc80ed01320a3c31680e3069204f201dc037003200ec027800f01560ad40b4404f80ea003c076801900b62374055403b806e006401d804f00d2003c05791350292170c038404f807e013c31685f90261013e01f8037001e0064027808480e3122416785c11591013e1a48019009e04fc0b38940809f0d24147813d025500fe00c806b02d600aa01dc019007601ac8b680cc80770064190834d0c5a17e402e800f029500660078019011205bc04e4033807618c200cc019007e00ac2fc8032807f006401f80e101f200dc11e8f3f0b1627cc01dc40102b5006601d8019027600a419f8057006d006601d8019007e43bc1478365069e0d34097807f009e150c0a3806f006e281422d842501be41ac35c8112809f0b2400f80f70149006600a8019007e165401b86250076013c0148057857e033c0f28a9702be03ca027c015001e023200cc01900762bc4010403f806e00fc027805700e214c40ac4071847200fa02bc14f006d013e01b8057008e0b0c01f8099001e0184156917b00ca007c23685f90a62171201fc00f00ae01d403780f9002a108c01d80af00f60a3c01f917b01ee05ec8778365069e03bc08185f90c56140405986d708c100fe02b80f901e6166c0608fc1003e0d242c98057015e01c400681f90d3a1cfc1da8a010ba60cac084809d05ce04741128e1e8077005403e8015007600fc0b88076807f032404e4033806e015c19f80e10056443c316890d0065008600780ae802b003c04f803f002a02dc0108175009e02ba010c0b700be06ec0394015813e00fc0858021055a40f40a680150131053681e82ad029a3df400a8718829b0054032410b807e042c0ba81790145042e01f80210216049e0028afb00a1042e8ea810b01a900fe01f8099007e003c0558013003e0084018403f813e0084007803f024e02bc1a68013029a05f404e4127802604ec093416ba0ae027204fc00f017e03b401fc1470043003c01080bf01da05ac0154021872a003c04f8175007e02ac04c807502ba163c010855a807f027c0ba800f072a00fc057834d030e0e640c54187801e05d4057834d030e062e00f90df0585061e007817500c202bc1a68365050e06320bec34d112e18bc31480b6807f027c0be8175030e00fc0c54175867e05d201fc18f002600fa0c7c01f013a047486d418d988e00dc6a6807e8317022481e807a830f027c1ca81e51e92007c09d81eb0303011c4c8806482fb05f40bfcafb00c905f628b8029072a05ec0f281eb1e92007a0bdd03d02f32bec081409f82f205f41ca817b02fe027c49d806482ff003c0bd808502e705cc085417d82f2004c00f8399001e027415a817d22aa43820bec0e700be311c0da919082f7003c05b80d5012a4864897801f03ca3d220bcc00f0132016c05480aa82ef3e1c08141758c362a6c09d4041823e01020b9c11f02ad05860b090e082e3245404e416d9e8a00da0b5d121013900be279802e800f05444e6800682172bec02e403d807a0d9a064c11d006e0cfc09d82cf02160b4c155839503ca2a5c5aa80f28107032401b407981a2010c03c808282d30b3c2de82a9046a45cc4a04167846a0aa20adc4f302b50576824801e82330464079414f847603ca0a6c0610b7a059c01b414980d2047c03a414782160272069c0d3016d04d6015810502633fbc032411993ba00da067c28f019d01ce05b80fb00e646f2069c0d301d1041e0478150819f0e7479740b583d602d2066c00f017d032e887803681130cfc01b80890193255c079408981120032053c055005e054424a814f12b90226014800f00c2022419f813b0a6e0e5c0c78099022a)) (q (ReplayFast.packedGroup 5 0xb4c0044007800a002c02a8007002b0044002800b00aa00dc0a884010ed2004e83580f28017004400280250032002c01180130172021453d8023000a004405c80a900b9004e0128019002a004c008800514f60394006845f006e03f402b86251019004e08280cb01b9002e0128019001603cc2fb8013140a24ac0824013802a009400c8011000a004c0948029003603ec07e805d02ae00748ab401b802a00440098029004a00640058001000a006c06c802d01ae46cc00ec115001a12bc0a1401b81e62b7c01b400b804a00540088a7b01ca002c235816d004a0064008812900262814082401980ca032c3ac4015802a29ec081401580020044002834d0f4a044407d8135003602e402e4011802a009c27e84710bf2003c000801902760074008801f235e1e9427184e506a2011c05780f705a622ec25680ff0041009e00780190276005400e801f0076019408180fb016a40f200cc01514f60062010c06303d6436c08682cd02aa01241bf82af0136051200cc01d00720d3c1a8801f002a0094002810f01ca019402e800f01f607ac08b80310f360b341cd8d21051a170c15781290806138a00ac005001a0074012809d004200640138095002a3e62010c4c9014d00660028055001a006404e813b003a007c4fb8021037a1c8400780328043007477980208033001400687210032007c002805513ee003c0028055001a0074012801f00be00cc07d8125025a45840368162806700cc05b401d803e0004048801d027603e40079049017d00760078001012202fc00f81eb000a0004035802501c2477411a89f70002001401585e300aa46bc905801c80770d340814033800a27dc04a401d800200ac03587bf01f1004600f801102760074019803b001a040c01e8afb014500f600284c9014100ee019815d003900ce00080110276060200ec00f0022027407d85f9027602bc000817d017d006e08083668023007c00080050072006c008801d0056003c05f81eb007500760078349003e0074068805f069a0a3c034813d0539007604e81b521de072c07440118002006c01c8349003e02440238065012e031c1a78351057e003c03080110422462404e80c3028206d4096816522aa0252008c06701e6022c1eb83d50021006e01c8001003602441a783510002031c04885a70066019c22180ac803700e4012801f000a007402e80d7001e017c0f5801b059a00c445784fd221e0ac415784291352091c892401d803a009400f800501ca003c0738059007729ec00d401d807200040338005012600741ca8d21007a110c01d81850312068c08a8045115e014c43d834f06d60a34043403d884a) (q (ReplayFast.packedGroup 2 0x443c01740078022001c002800b00aa32d4006400780160054003800d000a004455b8539002d001e0038015000a002c02a80010022034c09981390772011424a811500da04dc8778078800f00dc0058007000a004402a81510802054c0094007800e00d467780050016015400880072256045408380b903ca) (ReplayFast.packedGroup 0 0x42cc0078001000a001c004800301c1002601b80070002001401585f90c56)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34185 : (runProg 6 (evenMask 217) (s34185,get4 s34185 0) p34185).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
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
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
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
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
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
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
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
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h40 h46 h54 h55 h58 h61 h63 h64 h76 h77 h80 h84 h86 h91 h104 h107 h110 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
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
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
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
  have good : Claims4 f s34185 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4576 u117 117),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z917,Z5390,Z917,Z917⟩,⟨Z1871,Z6134,Z1871,Z1871⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7089,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4787 u36 36) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1172 71),Z5625,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2140,Z6368,Z2140,Z2140⟩,⟨Z3445,(R Z7457 u80 80),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4933 u86 86) u117 117),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u91 Z1388 91),(R Z5743 u117 117),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u63 Z2418 63),(R Z6650 u55 55),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨(R Z3996 u76 76),(R Z7745 u28 28),(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩,⟨⟨Z663,(R Z5265 u86 86),Z663,Z663⟩,⟨(R u1 Z1672 1),(R Z5847 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z6891 u28 28),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z4292⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4635 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1007 84),Z5415,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1923 u117 117),Z6188,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 Z3204 126),Z7155,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4836 u76 76),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u84 Z1225 84),(R Z5665 u36 36),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2196,Z6440,Z2196,Z2196⟩,⟨Z3519,(R Z7545 u55 55),Z3519,Z3519⟩⟩,⟨⟨Z461,(R Z4992 u36 36),Z461,Z461⟩,⟨Z1447,Z5768,Z1447,Z1447⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6737,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨(R Z4032 u76 76),(R Z7831 u55 55),(R Z4032 u76 76),(R Z4032 u76 76)⟩⟩,⟨⟨(R u7 Z716 7),(R Z5287 u86 86),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1735 u36 36),Z5974,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6932 u80 80),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,Z4392⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4680 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1038,Z5548,Z1038,Z1038⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z6244 u77 77),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z3325,(R Z7254 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z319 71),(R Z4862 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5687 u36 36),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2258,Z6500,Z2258,Z2258⟩,⟨Z3637,Z7601,Z3637,Z3637⟩⟩,⟨⟨Z493,Z5030,Z493,Z493⟩,⟨(R u126 Z1539 126),(R (R Z5792 u107 107) u117 117),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2556 u117 117),(R Z6790 u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4096⟩,⟨⟨Z780,Z5338,Z780,Z780⟩,⟨Z1756,(R Z6024 u116 116),Z1756,Z1756⟩,⟨(R u57 Z2946 57),(R Z6993 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4448⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4739 u36 36) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5584,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u40 (R Z2052 u36 36) 40),(R Z6304 u80 80),(R u40 (R Z2052 u36 36) 40),(R u40 (R Z2052 u36 36) 40)⟩,⟨Z3384,(R (R Z7342 u55 55) u77 77),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z336 7),(R Z4881 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1339,(R Z5713 u117 117),Z1339,Z1339⟩,⟨Z2313,(R (R Z6562 u28 28) u116 116),Z2313,Z2313⟩,⟨Z3696,Z7675,Z3696,Z3696⟩⟩,⟨⟨Z561,(R Z5206 u86 86),Z561,Z561⟩,⟨Z1606,Z5817,Z1606,Z1606⟩,⟨(R (R Z2635 u55 55) u179 179),(R (R Z6846 u28 28) u116 116),(R (R Z2635 u55 55) u179 179),(R (R Z2635 u55 55) u179 179)⟩,(R Z4221 u86 86)⟩,⟨⟨(R u65 Z856 65),Z5371,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1794,Z6080,Z1794,Z1794⟩,⟨(R u121 Z2962 121),(R (R Z7058 u28 28) u77 77),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4498 u36 36) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4590 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z942 u20 20) u27 27),Z5395,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1888,(R Z6162 u116 116),Z1888,Z1888⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7112,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4793 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1184,(R Z5634 u117 117),Z1184,Z1184⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6392,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3469,(R (R Z7487 u55 55) u80 80),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z415 65),Z4945,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1392 91),Z5750,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2431,(R Z6672 u55 55),Z2431,Z2431⟩,⟨(R Z4008 u76 76),(R Z7755 u28 28),(R Z4008 u76 76),(R Z4008 u76 76)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5271 u86 86),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1695 65),(R Z5858 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R (R Z2741 u54 54) u55 55) u61 61) u181 181),Z6895,(R (R (R (R Z2741 u54 54) u55 55) u61 61) u181 181),(R (R (R (R Z2741 u54 54) u55 55) u61 61) u181 181)⟩,Z4301⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4644,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1017 84),Z5518,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1931,(R Z6196 u28 28),Z1931,Z1931⟩,⟨(R u63 Z3230 63),(R (R Z7178 u28 28) u77 77),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z4842 u36 36) u76 76),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R Z1232 u86 86),(R (R Z5672 u36 36) u107 107),(R Z1232 u86 86),(R Z1232 u86 86)⟩,⟨(R Z2210 u171 171),Z6450,(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨Z3545,Z7572,Z3545,Z3545⟩⟩,⟨⟨Z473,Z5006,Z473,Z473⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5775 u117 117),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z6750,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨(R Z4042 u76 76),(R Z7850 u55 55),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5294 u86 86) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1740,Z5986,Z1740,Z1740⟩,⟨(R u40 Z2897 40),(R Z6940 u80 80),(R u40 Z2897 40),(R u40 Z2897 40)⟩,(R Z4405 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4688,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1060,(R Z5556 u107 107),Z1060,Z1060⟩,⟨(R u7 Z1992 7),(R Z6260 u77 77),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3352,Z7275,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z324 71),(R Z4866 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1288,(R (R Z5694 u36 36) u117 117),Z1288,Z1288⟩,⟨Z2279,Z6518,Z2279,Z2279⟩,⟨Z3645,(R Z7641 u116 116),Z3645,Z3645⟩⟩,⟨⟨(R Z518 u27 27),Z5036,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1553,(R Z5797 u107 107),Z1553,Z1553⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z6808 u28 28),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4112⟩,⟨⟨(R u1 Z814 1),(R Z5353 u36 36),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1760,Z6036,Z1760,Z1760⟩,⟨(R u121 Z2950 121),(R (R Z6999 u28 28) u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4463⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4745 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5604 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u40 (R Z2056 u36 36) 40),(R (R Z6312 u28 28) u80 80),(R u40 (R Z2056 u36 36) 40),(R u40 (R Z2056 u36 36) 40)⟩,⟨Z3390,(R (R (R Z7360 u28 28) u77 77) u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z340 7),(R Z4887 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u91 Z1372 91),(R (R Z5721 u107 107) u117 117),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2332,Z6576,Z2332,Z2332⟩,⟨Z3754,(R (R Z7695 u28 28) u116 116),Z3754,Z3754⟩⟩,⟨⟨Z609,(R (R Z5243 u86 86) u117 117),Z609,Z609⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5821,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R Z2660 u116 116),(R Z6868 u55 55),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R (R Z4239 u86 86) u117 117)⟩,⟨⟨Z873,Z5376,Z873,Z873⟩,⟨(R Z1815 u107 107),Z6102,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7068 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4607 u107 107) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 (R u84 Z952 84) 91),Z5401,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1898,(R Z6170 u77 77),Z1898,Z1898⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7128 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z247,(R Z4797 u76 76),Z247,Z247⟩,⟨Z1202,Z5645,Z1202,Z1202⟩,⟨Z2171,Z6408,Z2171,Z2171⟩,⟨Z3475,(R Z7510 u116 116),Z3475,Z3475⟩⟩,⟨⟨(R u65 Z428 65),Z4950,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1424 91),(R Z5756 u107 107),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2451 u127 127),(R Z6704 u116 116),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨(R (R Z4015 u76 76) u107 107),(R (R Z7765 u28 28) u55 55),(R (R Z4015 u76 76) u107 107),(R (R Z4015 u76 76) u107 107)⟩⟩,⟨⟨(R (R (R Z702 u77 77) u80 80) u110 110),(R (R Z5277 u86 86) u107 107),(R (R (R Z702 u77 77) u80 80) u110 110),(R (R (R Z702 u77 77) u80 80) u110 110)⟩,⟨(R u65 Z1703 65),(R Z5869 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2812 126),(R Z6900 u55 55),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4307⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4659 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5523 u36 36) u107 107),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1960,Z6224,Z1960,Z1960⟩,⟨(R (R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64) u191 191),(R Z7198 u80 80),(R (R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4846 u36 36) u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1245 57),(R (R (R Z5676 u36 36) u107 107) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2243,Z6468,Z2243,Z2243⟩,⟨Z3559,(R Z7588 u28 28),Z3559,Z3559⟩⟩,⟨⟨Z485,(R Z5017 u117 117),Z485,Z485⟩,⟨Z1495,Z5780,Z1495,Z1495⟩,⟨(R u57 Z2512 57),(R Z6754 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4060⟩,⟨⟨(R u71 Z751 71),(R (R Z5299 u86 86) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1746,Z6000,Z1746,Z1746⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6957 u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,Z4413⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4700,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1074 u86 86) u117 117),(R Z5562 u117 117),(R (R Z1074 u86 86) u117 117),(R (R Z1074 u86 86) u117 117)⟩,⟨(R u71 Z2019 71),(R Z6284 u77 77),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3359,(R (R Z7295 u77 77) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4871 u76 76) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5699 u36 36),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R Z2289 u107 107),(R Z6532 u55 55),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3661,(R Z7648 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z547,Z5045,Z547,Z547⟩,⟨(R u63 Z1563 63),(R (R Z5803 u107 107) u117 117),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2596,(R Z6819 u28 28),Z2596,Z2596⟩,(R Z4192 u86 86)⟩,⟨⟨(R u1 Z823 1),(R Z5358 u36 36),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1764,Z6048,Z1764,Z1764⟩,⟨(R u121 Z2954 121),(R (R Z7036 u55 55) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4478 u36 36) u107 107)⟩⟩,⟨⟨⟨Z141,(R (R Z4773 u76 76) u86 86),Z141,Z141⟩,⟨(R u7 Z1146 7),Z5611,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2095 57),(R Z6340 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3417,(R (R (R Z7397 u55 55) u77 77) u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4895 u76 76),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u91 Z1376 91),(R Z5728 u117 117),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2347 u77 77),(R Z6600 u55 55),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3800,(R Z7722 u55 55),Z3800,Z3800⟩⟩,⟨⟨Z620,(R (R Z5255 u36 36) u86 86),Z620,Z620⟩,⟨(R Z1654 u128 128),Z5830,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2664 u116 116),(R (R Z6883 u55 55) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4247 u86 86)⟩,⟨⟨(R u84 Z892 84),Z5380,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1848,(R Z6112 u80 80),Z1848,Z1848⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7073 u80 80),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4540 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4616 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z999 84),Z5406,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1919,Z6178,Z1919,Z1919⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7133 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z270,(R Z4823 u76 76),Z270,Z270⟩,⟨(R Z1207 u20 20),(R Z5655 u36 36),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2186,Z6420,Z2186,Z2186⟩,⟨Z3503,(R Z7527 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z452,Z4977,Z452,Z452⟩,⟨(R u84 Z1431 84),Z5761,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u40 Z2459 40),Z6713,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨(R Z4024 u76 76),Z7791,(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5281 u86 86) u107 107) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,Z5964,Z1729,Z1729⟩,⟨Z2858,(R (R Z6922 u28 28) u77 77),Z2858,Z2858⟩,(R Z4376 u36 36)⟩⟩,⟨⟨⟨Z35,Z4668,Z35,Z35⟩,⟨Z1027,Z5534,Z1027,Z1027⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6232 u55 55),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z3320,Z7224,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z315 7),(R Z4857 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1268 121),(R Z5681 u36 36),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2249,(R Z6488 u116 116),Z2249,Z2249⟩,⟨Z3613,(R Z7593 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R Z489 u76 76),(R Z5023 u107 107),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R Z1499 u77 77),Z5786,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R u121 Z2541 121),(R Z6767 u77 77),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4080⟩,⟨⟨Z772,(R (R Z5307 u86 86) u117 117),Z772,Z772⟩,⟨Z1752,Z6014,Z1752,Z1752⟩,⟨(R u57 Z2939 57),(R Z6980 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4422 u36 36)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4712 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1082,Z5575,Z1082,Z1082⟩,⟨(R Z2024 u104 104),(R Z6296 u80 80),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3376,(R Z7308 u77 77),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z332 71),(R Z4876 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1331,(R Z5705 u36 36),Z1331,Z1331⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6544 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3690,(R Z7659 u55 55),Z3690,Z3690⟩⟩,⟨⟨Z553,(R Z5052 u117 117),Z553,Z553⟩,⟨(R u91 Z1584 91),(R Z5809 u107 107),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2611,(R Z6838 u55 55),Z2611,Z2611⟩,(R Z4212 u86 86)⟩,⟨⟨(R u65 Z845 65),Z5366,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1787 u36 36),Z6058,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2958 121),Z7050,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4486 u36 36)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4779 u76 76) u86 86),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u71 Z1165 71),(R Z5618 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2126 121),(R (R Z6348 u55 55) u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3428,(R (R Z7446 u28 28) u80 80),Z3428,Z3428⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z4901 u76 76),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u91 Z1384 91),Z5736,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u63 Z2407 63),(R Z6628 u55 55),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3868,(R (R Z7732 u55 55) u116 116),Z3868,Z3868⟩⟩,⟨⟨Z652,(R Z5260 u86 86),Z652,Z652⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5839 u117 117),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2671,Z6887,Z2671,Z2671⟩,Z4272⟩,⟨⟨(R u84 Z905 84),(R Z5385 u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6124,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z7081 u55 55) u80 80),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,Z4565⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4580,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z938 u20 20) u27 27),Z5391,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1873,Z6142,Z1873,Z1873⟩,⟨Z3071,Z7092,Z3071,Z3071⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4789 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5628 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2151,Z6376,Z2151,Z2151⟩,⟨Z3446,(R Z7462 u80 80),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z398 1),(R Z4934 u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1389 91),Z5744,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u63 Z2420 63),(R Z6652 u55 55),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨(R Z3998 u76 76),(R (R Z7747 u28 28) u55 55),(R Z3998 u76 76),(R Z3998 u76 76)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5266 u86 86),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1689 65),(R Z5848 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2692 u20 20) u36 36),Z6892,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,Z4296⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4636 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1008 84),(R Z5512 u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1924,Z6190,Z1924,Z1924⟩,⟨(R u126 Z3206 126),Z7159,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z295,(R (R Z4838 u36 36) u76 76),Z295,Z295⟩,⟨(R u84 Z1226 84),(R Z5666 u36 36),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2198,(R Z6442 u116 116),Z2198,Z2198⟩,⟨Z3521,Z7561,Z3521,Z3521⟩⟩,⟨⟨Z462,(R Z4995 u36 36),Z462,Z462⟩,⟨Z1458,(R Z5770 u117 117),Z1458,Z1458⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z6738 u28 28),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨(R (R Z4035 u76 76) u117 117),(R (R Z7832 u55 55) u116 116),(R (R Z4035 u76 76) u117 117),(R (R Z4035 u76 76) u117 117)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5288 u86 86) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1736 u36 36),Z5978,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2876 u127 127),(R Z6934 u80 80),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4396⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4682,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1044,Z5549,Z1044,Z1044⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z6248 u77 77),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨Z3326,(R (R Z7255 u28 28) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z320 71),(R Z4863 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5689 u36 36) u117 117),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2261,Z6502,Z2261,Z2261⟩,⟨Z3641,Z7627,Z3641,Z3641⟩⟩,⟨⟨Z500,(R Z5032 u117 117),Z500,Z500⟩,⟨(R u126 Z1542 126),(R Z5793 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2560,Z6794,Z2560,Z2560⟩,Z4100⟩,⟨⟨Z782,(R Z5348 u117 117),Z782,Z782⟩,⟨Z1757,(R Z6028 u55 55),Z1757,Z1757⟩,⟨(R u57 Z2947 57),(R Z6995 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4456 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4740 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5591 u36 36),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u40 (R Z2053 u36 36) 40),(R Z6306 u80 80),(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨Z3385,(R (R Z7352 u55 55) u77 77),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z337 7),(R Z4883 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1340,Z5715,Z1340,Z1340⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z6566 u28 28) u55 55),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3725,Z7682,Z3725,Z3725⟩⟩,⟨⟨Z564,(R Z5227 u86 86),Z564,Z564⟩,⟨Z1614,Z5818,Z1614,Z1614⟩,⟨Z2651,Z6852,Z2651,Z2651⟩,(R Z4224 u86 86)⟩,⟨⟨Z859,(R Z5373 u107 107),Z859,Z859⟩,⟨Z1797,Z6092,Z1797,Z1797⟩,⟨(R u121 Z2963 121),(R Z7059 u77 77),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4499 u36 36) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4594 u107 107),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z943 u27 27),Z5397,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1893,(R Z6164 u116 116),Z1893,Z1893⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7117 u55 55),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4794 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1191,Z5636,Z1191,Z1191⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6394 u116 116),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3470,(R Z7491 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z421 65),Z4946,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1393 91),(R Z5753 u107 107),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6694 u116 116),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨(R Z4010 u76 76),(R (R Z7758 u28 28) u55 55),(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩,⟨⟨Z695,(R (R Z5273 u86 86) u117 117),Z695,Z695⟩,⟨(R u65 Z1698 65),Z5860,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R (R Z2743 u54 54) u55 55) u61 61) u181 181),Z6897,(R (R (R (R Z2743 u54 54) u55 55) u61 61) u181 181),(R (R (R (R Z2743 u54 54) u55 55) u61 61) u181 181)⟩,Z4303⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4651,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5519,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u40 Z1937 40),Z6200,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R (R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64) u191 191),(R Z7189 u80 80),(R (R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4843 u36 36) u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1235,(R (R Z5673 u36 36) u107 107),Z1235,Z1235⟩,⟨(R Z2212 u171 171),Z6452,(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨Z3546,(R Z7577 u55 55),Z3546,Z3546⟩⟩,⟨⟨Z476,(R Z5008 u117 117),Z476,Z476⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5776,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),Z6751,(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128)⟩,⟨(R Z4043 u76 76),(R (R Z7851 u55 55) u116 116),(R Z4043 u76 76),(R Z4043 u76 76)⟩⟩,⟨⟨(R u7 Z725 7),(R Z5295 u86 86),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1741,Z5988,Z1741,Z1741⟩,⟨(R (R (R (R Z2900 u54 54) u55 55) u64 64) u184 184),(R Z6943 u80 80),(R (R (R (R Z2900 u54 54) u55 55) u64 64) u184 184),(R (R (R (R Z2900 u54 54) u55 55) u64 64) u184 184)⟩,(R Z4407 u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4695 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1070 u86 86),(R Z5557 u107 107),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u7 Z1995 7),(R Z6264 u77 77),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3353,Z7287,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4868 u76 76) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1296,(R Z5695 u36 36),Z1296,Z1296⟩,⟨Z2280,Z6524,Z2280,Z2280⟩,⟨Z3647,(R Z7642 u55 55),Z3647,Z3647⟩⟩,⟨⟨(R Z519 u27 27),(R Z5038 u117 117),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1555,(R (R Z5798 u107 107) u117 117),Z1555,Z1555⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6814,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4113⟩,⟨⟨(R u1 Z817 1),(R (R Z5354 u36 36) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1761,(R Z6040 u77 77),Z1761,Z1761⟩,⟨(R u121 Z2951 121),(R (R Z7000 u28 28) u55 55),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4464⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4747 u76 76) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1137 7),Z5606,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,(R Z6316 u80 80),Z2083,Z2083⟩,⟨Z3412,(R Z7366 u77 77),Z3412,Z3412⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4889 u76 76),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u91 Z1373 91),(R Z5722 u107 107),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R Z2344 u77 77) u110 110),Z6580,(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,⟨Z3756,(R (R Z7696 u28 28) u55 55),Z3756,Z3756⟩⟩,⟨⟨Z612,(R Z5245 u86 86),Z612,Z612⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5824 u117 117),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2661 u116 116),Z6878,(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R (R Z4240 u86 86) u117 117)⟩,⟨⟨Z882,Z5377,Z882,Z882⟩,⟨(R Z1816 u107 107),Z6104,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7070 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4612 u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z958 91),Z5403,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1899,(R Z6172 u77 77),Z1899,Z1899⟩,⟨(R Z3120 u128 128),(R Z7129 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z267,(R (R Z4817 u76 76) u107 107),Z267,Z267⟩,⟨(R Z1203 u20 20),(R Z5648 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2177,(R Z6410 u28 28),Z2177,Z2177⟩,⟨Z3498,(R Z7511 u55 55),Z3498,Z3498⟩⟩,⟨⟨(R Z436 u77 77),Z4968,(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R u91 (R u84 Z1425 84) 91),(R (R Z5757 u107 107) u117 117),(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6708 u55 55),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨(R (R Z4016 u76 76) u107 107),(R (R Z7766 u28 28) u116 116),(R (R Z4016 u76 76) u107 107),(R (R Z4016 u76 76) u107 107)⟩⟩,⟨⟨(R (R Z703 u77 77) u110 110),(R (R Z5278 u86 86) u107 107),(R (R Z703 u77 77) u110 110),(R (R Z703 u77 77) u110 110)⟩,⟨(R u65 Z1704 65),Z5956,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2815 126),(R (R Z6917 u77 77) u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4308⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4660 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5524 u36 36),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1969,(R Z6226 u116 116),Z1969,Z1969⟩,⟨Z3317,(R Z7199 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4847 u36 36) u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u57 Z1254 57),(R (R Z5677 u36 36) u107 107),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2245,Z6472,Z2245,Z2245⟩,⟨Z3609,(R Z7589 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z486,Z5018,Z486,Z486⟩,⟨(R Z1496 u77 77),Z5781,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R u57 Z2516 57),Z6757,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z4068⟩,⟨⟨(R (R Z754 u77 77) u80 80),(R Z5301 u86 86),(R (R Z754 u77 77) u80 80),(R (R Z754 u77 77) u80 80)⟩,⟨Z1749,Z6002,Z1749,Z1749⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6961 u28 28),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,Z4414⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4702,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1075 u117 117),Z5564,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2021 71),(R (R Z6288 u77 77) u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3372,(R (R (R Z7297 u28 28) u77 77) u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5700 u36 36),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6536 u28 28),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3663,(R Z7649 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z548,(R Z5047 u117 117),Z548,Z548⟩,⟨(R u63 Z1568 63),(R Z5805 u107 107),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R Z2607 u116 116),Z6822,(R Z2607 u116 116),(R Z2607 u116 116)⟩,(R Z4200 u86 86)⟩,⟨⟨(R u1 Z828 1),(R Z5360 u36 36),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1765,Z6052,Z1765,Z1765⟩,⟨(R u121 Z2955 121),Z7042,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4480 u36 36) u107 107)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4774 u76 76) u86 86),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1158 71),(R Z5613 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2115 121),(R (R Z6342 u80 80) u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3422,(R (R Z7413 u28 28) u80 80),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z361 71),(R Z4896 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1377 91),Z5730,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2401,Z6604,Z2401,Z2401⟩,⟨Z3823,Z7727,Z3823,Z3823⟩⟩,⟨⟨Z621,(R (R Z5256 u36 36) u86 86),Z621,Z621⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5832 u117 117),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2665,Z6884,Z2665,Z2665⟩,(R Z4248 u86 86)⟩,⟨⟨(R u84 Z894 84),(R Z5382 u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1853,Z6114,Z1853,Z1853⟩,⟨(R u57 Z3020 57),(R Z7076 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4624,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1001 84),Z5409,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1920 u117 117),Z6182,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7134 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z271,(R Z4824 u76 76),Z271,Z271⟩,⟨(R u84 Z1213 84),(R (R Z5659 u36 36) u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2187 u110 110),Z6424,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3505,(R Z7528 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z453,(R Z4979 u36 36),Z453,Z453⟩,⟨Z1433,(R Z5764 u117 117),Z1433,Z1433⟩,⟨Z2461,Z6717,Z2461,Z2461⟩,⟨(R Z4026 u76 76),(R (R Z7796 u55 55) u116 116),(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5282 u86 86) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1731,(R Z5968 u77 77),Z1731,Z1731⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6923 u77 77),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,Z4380⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4674,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1030,Z5540,Z1030,Z1030⟩,⟨(R Z1975 u110 110),(R (R Z6234 u77 77) u80 80),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3321,(R Z7247 u55 55),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4859 u76 76) u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1270 121),(R (R Z5683 u36 36) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2252,(R Z6492 u55 55),Z2252,Z2252⟩,⟨Z3632,(R Z7594 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z5025 u107 107) u117 117),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u126 Z1530 126),(R Z5789 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2542 121),(R Z6782 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4084⟩,⟨⟨Z774,(R (R Z5308 u86 86) u117 117),Z774,Z774⟩,⟨Z1753,Z6016,Z1753,Z1753⟩,⟨(R u57 Z2940 57),(R Z6981 u55 55),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4428⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4716 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1088,Z5579,Z1088,Z1088⟩,⟨(R u40 Z2033 40),(R Z6298 u80 80),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z3378,(R (R Z7322 u28 28) u77 77),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z333 71),(R Z4878 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1336,Z5709,Z1336,Z1336⟩,⟨(R Z2294 u76 76),(R Z6548 u28 28),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3691,Z7663,Z3691,Z3691⟩⟩,⟨⟨Z555,Z5054,Z555,Z555⟩,⟨(R u91 Z1585 91),(R (R Z5811 u107 107) u117 117),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2612 u116 116),(R Z6841 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R Z4215 u86 86)⟩,⟨⟨(R u65 Z847 65),Z5368,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1788 u36 36),(R Z6064 u28 28),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2959 121),(R (R Z7053 u77 77) u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4491 u36 36)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R (R Z4780 u76 76) u86 86) u117 117),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u71 Z1167 71),(R (R Z5621 u107 107) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2128 121),Z6354,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3430,(R (R Z7449 u28 28) u80 80),Z3430,Z3430⟩⟩,⟨⟨Z387,(R (R Z4928 u86 86) u107 107),Z387,Z387⟩,⟨(R u91 Z1385 91),Z5738,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u63 Z2409 63),Z6632,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨(R Z3976 u76 76),(R Z7737 u28 28),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩,⟨⟨Z653,(R Z5262 u86 86),Z653,Z653⟩,⟨Z1659,Z5841,Z1659,Z1659⟩,⟨Z2677,Z6888,Z2677,Z2677⟩,Z4276⟩,⟨⟨(R u84 Z906 84),(R (R Z5386 u107 107) u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1868 u116 116),Z6126,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u57 Z3032 57),(R Z7085 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4567⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4582,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z940 u20 20),(R Z5393 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1876,Z6144,Z1876,Z1876⟩,⟨Z3079,(R Z7097 u28 28),Z3079,Z3079⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4790 u76 76) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1175 71),Z5629,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6380,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3447,(R Z7483 u80 80),Z3447,Z3447⟩⟩,⟨⟨(R u1 Z404 1),(R Z4935 u86 86),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u91 Z1390 91),Z5745,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2423,Z6664,Z2423,Z2423⟩,⟨(R (R Z4002 u36 36) u76 76),(R Z7750 u28 28),(R (R Z4002 u36 36) u76 76),(R (R Z4002 u36 36) u76 76)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z5268 u86 86) u107 107),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1692 65),Z5850,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2738,Z6893,Z2738,Z2738⟩,(R Z4299 u117 117)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4640,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1010 84),Z5513,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u40 Z1925 40),Z6192,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u126 Z3208 126),Z7167,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4839 u36 36) u76 76),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u84 Z1227 84),(R (R Z5668 u36 36) u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2204,(R Z6446 u55 55),Z2204,Z2204⟩,⟨Z3522,(R (R Z7566 u55 55) u116 116),Z3522,Z3522⟩⟩,⟨⟨Z464,(R (R Z4998 u36 36) u117 117),Z464,Z464⟩,⟨Z1461,Z5772,Z1461,Z1461⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z6744,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,⟨(R (R Z4036 u76 76) u117 117),Z7837,(R (R Z4036 u76 76) u117 117),(R (R Z4036 u76 76) u117 117)⟩⟩,⟨⟨(R u7 Z720 7),(R Z5289 u86 86),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1738 u36 36),Z5980,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z6936 u28 28) u80 80),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4400⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4684,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1046,(R Z5551 u107 107),Z1046,Z1046⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z6252 u77 77),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨Z3328,Z7261,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4864 u76 76) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1279 121),(R Z5691 u36 36),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2264 u36 36),Z6508,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3642,(R Z7631 u55 55),Z3642,Z3642⟩⟩,⟨⟨(R Z514 u27 27),Z5033,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u126 Z1545 126),(R Z5794 u107 107),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2570,Z6795,Z2570,Z2570⟩,Z4104⟩,⟨⟨Z783,Z5350,Z783,Z783⟩,⟨Z1758,Z6030,Z1758,Z1758⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z6997 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,Z4460⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4742 u76 76) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1129,(R Z5596 u36 36),Z1129,Z1129⟩,⟨(R u40 Z2054 40),(R Z6308 u80 80),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨Z3386,(R (R Z7358 u28 28) u77 77),Z3386,Z3386⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4884 u76 76),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u91 Z1368 91),(R Z5717 u107 107),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z6568 u28 28) u55 55),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3732,(R (R Z7687 u55 55) u116 116),Z3732,Z3732⟩⟩,⟨⟨(R (R Z569 u28 28) u140 140),(R (R Z5231 u86 86) u117 117),(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5819 u117 117),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2656,Z6865,Z2656,Z2656⟩,(R Z4228 u86 86)⟩,⟨⟨Z864,Z5374,Z864,Z864⟩,⟨(R Z1813 u107 107),(R Z6094 u116 116),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2964 121),(R Z7062 u77 77),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4506 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4600 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u91 (R u84 Z945 84) 91),Z5398,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1895,(R Z6166 u55 55),Z1895,Z1895⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7118 u28 28),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4795 u76 76) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1196,(R Z5639 u117 117),Z1196,Z1196⟩,⟨Z2164,(R Z6400 u55 55),Z2164,Z2164⟩,⟨Z3471,(R Z7502 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z422 65),(R Z4948 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1421 91),(R Z5754 u107 107),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2449 u107 107),(R Z6698 u55 55),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨(R Z4012 u76 76),(R Z7763 u28 28),(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩,⟨⟨(R (R (R Z700 u77 77) u80 80) u110 110),(R Z5274 u86 86),(R (R (R Z700 u77 77) u80 80) u110 110),(R (R (R Z700 u77 77) u80 80) u110 110)⟩,⟨(R u65 Z1700 65),(R Z5864 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6898,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,Z4304⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4656,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5521 u36 36),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6208,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64) u191 191),(R Z7191 u80 80),(R (R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4844 u36 36) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1242 57),(R (R Z5674 u36 36) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2215 u171 171),(R Z6456 u28 28),(R Z2215 u171 171),(R Z2215 u171 171)⟩,⟨Z3547,(R Z7578 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z483,Z5010,Z483,Z483⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5777,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2507,Z6752,Z2507,Z2507⟩,⟨(R Z4044 u76 76),(R (R Z7852 u55 55) u116 116),(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩,⟨⟨(R u71 Z748 71),(R Z5296 u86 86),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1743,(R Z5990 u28 28),Z1743,Z1743⟩,⟨Z2908,Z6953,Z2908,Z2908⟩,(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4696 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1072 u86 86) u117 117),Z5559,(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,⟨(R u71 Z2016 71),(R Z6268 u77 77),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3355,(R (R Z7293 u77 77) u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4869 u76 76) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5696 u36 36),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2282,(R Z6526 u116 116),Z2282,Z2282⟩,⟨Z3649,(R Z7645 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u91 Z531 91),Z5040,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u63 Z1557 63),(R Z5799 u107 107),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6817 u55 55),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4115⟩,⟨⟨(R u1 Z819 1),(R Z5355 u36 36),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1762,(R Z6044 u80 80),Z1762,Z1762⟩,⟨(R u121 Z2952 121),Z7031,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4470 u36 36)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4748 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5608 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2086 57),(R Z6324 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3413,(R Z7392 u77 77),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z342 7),(R Z4891 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1374 91),(R Z5723 u107 107),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R Z2345 u77 77) u110 110),Z6592,(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,⟨Z3794,Z7701,Z3794,Z3794⟩⟩,⟨⟨Z615,(R (R Z5247 u36 36) u86 86),Z615,Z615⟩,⟨Z1634,Z5826,Z1634,Z1634⟩,⟨(R Z2662 u116 116),(R Z6880 u55 55),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z4243 u86 86)⟩,⟨⟨Z883,(R Z5378 u117 117),Z883,Z883⟩,⟨(R Z1817 u107 107),(R Z6108 u77 77),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7071 u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4613 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z997 84),(R Z5404 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1902,(R Z6174 u80 80),Z1902,Z1902⟩,⟨(R Z3121 u116 116),(R Z7130 u28 28),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z268,(R Z4819 u76 76),Z268,Z268⟩,⟨(R Z1205 u20 20),Z5650,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2183 u110 110),(R Z6412 u28 28),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3500,(R Z7520 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z440,Z4971,Z440,Z440⟩,⟨(R u91 Z1427 91),(R Z5758 u107 107),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R Z6710 u55 55) u116 116),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨(R Z4020 u76 76),(R (R Z7767 u28 28) u55 55),(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R Z5279 u86 86) u107 107),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1712,Z5958,Z1712,Z1712⟩,⟨(R (R Z2821 u86 86) u117 117),(R Z6918 u77 77),(R (R Z2821 u86 86) u117 117),(R (R Z2821 u86 86) u117 117)⟩,Z4372⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4666,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,(R Z5525 u36 36),Z1023,Z1023⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z6228 u116 116),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z3318,(R Z7217 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z311 7),(R Z4852 u76 76),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R Z1256 u27 27),(R (R Z5678 u36 36) u107 107),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2246,Z6484,Z2246,Z2246⟩,⟨Z3610,(R Z7590 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R Z487 u76 76),Z5019,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1497 u77 77),(R Z5783 u117 117),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R u57 Z2518 57),Z6760,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4072⟩,⟨⟨Z770,(R (R Z5303 u86 86) u117 117),Z770,Z770⟩,⟨Z1750,Z6004,Z1750,Z1750⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z6972 u28 28),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,Z4415⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4704,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,Z5570,Z1077,Z1077⟩,⟨(R u71 Z2022 71),(R (R Z6292 u55 55) u77 77),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3373,(R (R Z7298 u77 77) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4873 u76 76) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1322,(R (R Z5702 u36 36) u117 117),Z1322,Z1322⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6538 u28 28),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3666,(R (R Z7650 u28 28) u116 116),Z3666,Z3666⟩⟩,⟨⟨Z550,Z5049,Z550,Z550⟩,⟨(R Z1574 u27 27),(R (R Z5807 u107 107) u117 117),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2608 u116 116),Z6823,(R Z2608 u116 116),(R Z2608 u116 116)⟩,(R Z4204 u86 86)⟩,⟨⟨(R u65 Z840 65),(R Z5361 u36 36),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1779,Z6054,Z1779,Z1779⟩,⟨(R u121 Z2956 121),(R Z7043 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4482 u36 36)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z4775 u76 76) u86 86) u107 107),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u71 Z1161 71),Z5615,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),(R (R Z6344 u80 80) u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3425,(R Z7420 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4898 u76 76) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1378 91),Z5732,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2402,Z6614,Z2402,Z2402⟩,⟨Z3854,(R Z7729 u55 55),Z3854,Z3854⟩⟩,⟨⟨Z623,(R Z5258 u86 86),Z623,Z623⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5833 u117 117),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2667,(R Z6885 u77 77),Z2667,Z2667⟩,Z4260⟩,⟨⟨Z899,(R Z5383 u107 107),Z899,Z899⟩,⟨Z1859,Z6116,Z1859,Z1859⟩,⟨(R u57 Z3021 57),(R Z7078 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4556 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4628,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1002 84),Z5410,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1921 u117 117),Z6184,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 Z3197 126),(R (R Z7135 u28 28) u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z288,(R (R Z4829 u76 76) u107 107),Z288,Z288⟩,⟨(R u84 Z1215 84),(R Z5661 u36 36),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2188 u110 110),Z6428,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3506,(R (R Z7529 u28 28) u116 116),Z3506,Z3506⟩⟩,⟨⟨Z456,(R Z4982 u107 107),Z456,Z456⟩,⟨(R u84 Z1435 84),Z5765,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u40 Z2463 40),Z6719,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨(R Z4028 u76 76),(R (R Z7817 u55 55) u116 116),(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5283 u86 86) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1732,(R Z5970 u80 80),Z1732,Z1732⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6926 u77 77),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,Z4384⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4676,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1032,(R Z5542 u107 107),Z1032,Z1032⟩,⟨(R (R Z1976 u104 104) u110 110),(R (R Z6236 u77 77) u80 80),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3322,(R Z7250 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z317 7),(R Z4860 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1271 121),(R Z5684 u36 36),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2254,(R Z6494 u28 28),Z2254,Z2254⟩,⟨Z3633,(R (R Z7595 u28 28) u116 116),Z3633,Z3633⟩⟩,⟨⟨Z491,(R Z5026 u107 107),Z491,Z491⟩,⟨(R u126 Z1533 126),(R Z5790 u107 107),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u121 Z2547 121),(R (R Z6783 u28 28) u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4088 u107 107)⟩,⟨⟨Z777,(R Z5310 u86 86),Z777,Z777⟩,⟨Z1754,Z6020,Z1754,Z1754⟩,⟨(R u57 Z2941 57),(R Z6990 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4723,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5581 u117 117),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u40 Z2038 40),(R Z6300 u80 80),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z3380,(R Z7336 u77 77),Z3380,Z3380⟩⟩,⟨⟨Z334,(R (R Z4879 u76 76) u117 117),Z334,Z334⟩,⟨Z1337,Z5710,Z1337,Z1337⟩,⟨Z2295,(R Z6554 u28 28),Z2295,Z2295⟩,⟨Z3692,Z7667,Z3692,Z3692⟩⟩,⟨⟨Z557,(R Z5202 u86 86),Z557,Z557⟩,⟨(R u91 Z1591 91),(R (R Z5812 u107 107) u117 117),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2613,(R Z6844 u28 28),Z2613,Z2613⟩,(R Z4216 u86 86)⟩,⟨⟨(R u65 Z849 65),(R Z5369 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1790 u36 36),Z6068,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u121 Z2960 121),(R Z7054 u77 77),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4494 u36 36)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4781 u76 76) u86 86),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u71 Z1169 71),(R Z5622 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2131 u107 107),Z6358,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3441,(R (R Z7450 u28 28) u80 80),Z3441,Z3441⟩⟩,⟨⟨(R u1 Z389 1),(R Z4929 u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1386 91),Z5740,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u63 Z2413 63),Z6638,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨(R (R Z3984 u76 76) u86 86),(R (R Z7739 u28 28) u116 116),(R (R Z3984 u76 76) u86 86),(R (R Z3984 u76 76) u86 86)⟩⟩,⟨⟨Z654,(R Z5263 u86 86),Z654,Z654⟩,⟨(R u1 Z1663 1),(R Z5843 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6889,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z4284⟩,⟨⟨Z910,(R Z5387 u107 107),Z910,Z910⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z6130 u28 28),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u121 Z3046 121),Z7087,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4584,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z941 u20 20) u27 27),Z5394,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1879,Z6154,Z1879,Z1879⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7108 u28 28),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4792 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1182,Z5630,Z1182,Z1182⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6386,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3449,(R (R Z7486 u80 80) u116 116),Z3449,Z3449⟩⟩,⟨⟨(R u1 Z405 1),(R Z4940 u36 36),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u91 Z1391 91),(R Z5748 u117 117),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2429,(R Z6668 u116 116),Z2429,Z2429⟩,⟨(R (R Z4004 u36 36) u76 76),(R (R Z7753 u28 28) u55 55),(R (R Z4004 u36 36) u76 76),(R (R Z4004 u36 36) u76 76)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5270 u86 86),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1694 65),Z5855,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R (R Z2740 u54 54) u55 55) u61 61) u181 181),Z6894,(R (R (R (R Z2740 u54 54) u55 55) u61 61) u181 181),(R (R (R (R Z2740 u54 54) u55 55) u61 61) u181 181)⟩,(R Z4300 u117 117)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4642,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1013 84),(R Z5517 u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u40 Z1928 40),(R Z6194 u28 28),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),(R Z7175 u77 77),(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩⟩,⟨⟨(R Z297 u86 86),(R (R (R Z4840 u36 36) u76 76) u107 107),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1228,(R Z5670 u36 36),Z1228,Z1228⟩,⟨Z2207,(R Z6448 u55 55),Z2207,Z2207⟩,⟨Z3524,(R Z7568 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z472,(R Z5000 u36 36),Z472,Z472⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5774,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),Z6745,(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128)⟩,⟨(R Z4040 u76 76),(R Z7849 u116 116),(R Z4040 u76 76),(R Z4040 u76 76)⟩⟩,⟨⟨(R u7 Z722 7),(R Z5290 u86 86),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1739,Z5984,Z1739,Z1739⟩,⟨Z2878,(R Z6937 u80 80),Z2878,Z2878⟩,Z4404⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4687,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1049,(R Z5552 u107 107),Z1049,Z1049⟩,⟨(R u7 Z1990 7),(R (R Z6256 u28 28) u77 77),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3351,Z7274,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z322 71),(R Z4865 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1280 121),(R Z5693 u36 36),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2267 u36 36),Z6512,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3644,(R Z7633 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z515,Z5034,Z515,Z515⟩,⟨(R Z1547 u86 86),(R Z5796 u107 107),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2576,Z6806,Z2576,Z2576⟩,(R Z4108 u117 117)⟩,⟨⟨Z811,(R Z5352 u36 36),Z811,Z811⟩,⟨Z1759,Z6032,Z1759,Z1759⟩,⟨(R u121 Z2949 121),(R Z6998 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4462⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4744 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),Z5601,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u40 (R Z2055 u36 36) 40),(R (R Z6310 u28 28) u80 80),(R u40 (R Z2055 u36 36) 40),(R u40 (R Z2055 u36 36) 40)⟩,⟨Z3388,(R (R Z7359 u28 28) u77 77),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z339 7),(R Z4886 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u91 Z1369 91),(R Z5718 u107 107),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6572,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3752,(R Z7693 u28 28),Z3752,Z3752⟩⟩,⟨⟨(R (R Z570 u28 28) u140 140),(R Z5233 u86 86),(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5820,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2658,Z6866,Z2658,Z2658⟩,(R Z4236 u86 86)⟩,⟨⟨Z871,Z5375,Z871,Z871⟩,⟨Z1814,(R Z6100 u55 55),Z1814,Z1814⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7067 u55 55) u77 77),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4508 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4602 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u91 (R u84 Z948 84) 91),(R Z5399 u117 117),(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1897,(R Z6168 u55 55),Z1897,Z1897⟩,⟨(R (R Z3118 u116 116) u128 128),Z7122,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4796 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1197,Z5641,Z1197,Z1197⟩,⟨Z2166,Z6404,Z2166,Z2166⟩,⟨Z3472,Z7503,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z427 65),Z4949,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 (R u84 Z1422 84) 91),(R Z5755 u107 107),(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6700 u55 55),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨(R (R Z4014 u76 76) u107 107),(R (R Z7764 u28 28) u116 116),(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨(R (R (R Z701 u77 77) u80 80) u110 110),(R Z5275 u86 86),(R (R (R Z701 u77 77) u80 80) u110 110),(R (R (R Z701 u77 77) u80 80) u110 110)⟩,⟨(R u65 Z1701 65),Z5866,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2809 126),(R Z6899 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4306⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4658 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5522 u36 36),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1957,Z6212,Z1957,Z1957⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R Z7192 u28 28) u80 80),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4845 u36 36) u76 76) u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1244 57),(R (R Z5675 u36 36) u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2242,Z6460,Z2242,Z2242⟩,⟨Z3550,(R Z7587 u55 55),Z3550,Z3550⟩⟩,⟨⟨Z484,Z5015,Z484,Z484⟩,⟨Z1484,(R Z5779 u117 117),Z1484,Z1484⟩,⟨(R u57 Z2509 57),Z6753,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4056 u86 86)⟩,⟨⟨(R u71 Z749 71),(R Z5298 u86 86),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1744,Z5996,Z1744,Z1744⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z6956,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,Z4412⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4698,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1073 u86 86) u117 117),Z5561,(R (R Z1073 u86 86) u117 117),(R (R Z1073 u86 86) u117 117)⟩,⟨(R u71 Z2018 71),(R Z6272 u77 77),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3357,(R (R Z7294 u77 77) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4870 u76 76) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z5698 u36 36) u117 117),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2285,(R Z6530 u55 55),Z2285,Z2285⟩,⟨Z3651,(R Z7646 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5043 u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u63 Z1562 63),(R Z5800 u107 107),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6818,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z4116⟩,⟨⟨(R u1 Z821 1),(R Z5356 u36 36),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1763,Z6046,Z1763,Z1763⟩,⟨(R u121 Z2953 121),(R Z7034 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4474 u36 36)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4749 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1143 7),Z5610,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2089 57),(R Z6328 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3415,(R (R Z7395 u77 77) u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4892 u76 76),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u91 Z1375 91),Z5725,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2346 u77 77) u110 110),(R Z6596 u116 116),(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,⟨Z3795,(R Z7717 u55 55),Z3795,Z3795⟩⟩,⟨⟨Z618,(R (R Z5253 u36 36) u86 86),Z618,Z618⟩,⟨Z1637,(R Z5828 u117 117),Z1637,Z1637⟩,⟨(R Z2663 u116 116),(R Z6881 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4244 u86 86)⟩,⟨⟨Z884,Z5379,Z884,Z884⟩,⟨Z1846,(R Z6110 u80 80),Z1846,Z1846⟩,⟨Z3018,(R (R Z7072 u28 28) u80 80),Z3018,Z3018⟩,(R Z4539 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4614 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z998 84),Z5405,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1908,(R Z6176 u80 80),Z1908,Z1908⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7131 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z269,(R (R Z4822 u76 76) u117 117),Z269,Z269⟩,⟨Z1206,(R (R Z5654 u36 36) u107 107),Z1206,Z1206⟩,⟨(R Z2185 u110 110),Z6416,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3501,(R Z7521 u55 55),Z3501,Z3501⟩⟩,⟨⟨Z446,(R Z4975 u117 117),Z446,Z446⟩,⟨(R u91 (R u84 Z1429 84) 91),(R Z5759 u107 107),(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨Z2454,(R (R Z6712 u55 55) u116 116),Z2454,Z2454⟩,⟨(R Z4022 u76 76),(R (R (R Z7768 u28 28) u55 55) u116 116),(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩,⟨⟨Z705,(R (R Z5280 u86 86) u107 107),Z705,Z705⟩,⟨Z1717,Z5962,Z1717,Z1717⟩,⟨Z2857,(R Z6920 u77 77),Z2857,Z2857⟩,(R Z4374 u36 36)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4667,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1025,(R Z5530 u36 36),Z1025,Z1025⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z6230 u55 55),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3319,Z7223,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z314 7),(R Z4856 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5680 u36 36),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2248,(R Z6486 u116 116),Z2248,Z2248⟩,⟨Z3611,(R Z7591 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R Z488 u76 76),(R Z5022 u107 107),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1498 u77 77),(R Z5784 u117 117),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R u121 Z2535 121),Z6761,(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4076 u36 36)⟩,⟨⟨Z771,(R Z5305 u86 86),Z771,Z771⟩,⟨Z1751,Z6008,Z1751,Z1751⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z6976,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,Z4416⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4711 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1079,(R Z5573 u117 117),Z1079,Z1079⟩,⟨(R u71 Z2023 71),(R Z6294 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3375,(R (R Z7301 u77 77) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4874 u76 76) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1328,(R (R Z5703 u36 36) u117 117),Z1328,Z1328⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6542 u28 28),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3689,(R (R Z7651 u28 28) u55 55),Z3689,Z3689⟩⟩,⟨⟨Z551,(R Z5051 u117 117),Z551,Z551⟩,⟨(R u91 Z1580 91),(R Z5808 u107 107),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2610 u116 116),(R Z6828 u55 55),(R Z2610 u116 116),(R Z2610 u116 116)⟩,(R Z4210 u86 86)⟩,⟨⟨(R u65 Z843 65),Z5363,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1782,Z6056,Z1782,Z1782⟩,⟨(R u121 Z2957 121),Z7049,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4484 u36 36)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4777 u76 76) u86 86),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u71 Z1163 71),(R Z5617 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),(R (R Z6346 u55 55) u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3427,(R Z7428 u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4899 u76 76) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 Z1379 91),(R Z5734 u117 117),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u63 Z2404 63),Z6620,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3866,(R Z7731 u55 55),Z3866,Z3866⟩⟩,⟨⟨Z625,(R (R Z5259 u86 86) u107 107),Z625,Z625⟩,⟨(R (R Z1657 u80 80) u128 128),Z5835,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2668,(R Z6886 u80 80),Z2668,Z2668⟩,(R Z4268 u36 36)⟩,⟨⟨(R u84 Z904 84),(R Z5384 u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6118,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7079 u80 80),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,Z4558⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4632,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1004 84),(R Z5413 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1922 u117 117),Z6186,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 Z3199 126),(R (R Z7136 u28 28) u55 55),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z291,(R Z4831 u76 76),Z291,Z291⟩,⟨Z1217,(R (R Z5663 u36 36) u107 107),Z1217,Z1217⟩,⟨Z2194,Z6434,Z2194,Z2194⟩,⟨Z3517,(R (R Z7530 u28 28) u55 55),Z3517,Z3517⟩⟩,⟨⟨Z459,Z4989,Z459,Z459⟩,⟨(R u84 Z1438 84),Z5766,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u40 Z2472 40),Z6720,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨(R Z4030 u76 76),Z7827,(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩,⟨⟨(R u7 Z714 7),(R Z5286 u86 86),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1734 u36 36),(R Z5972 u80 80),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2874 u117 117),(R (R Z6931 u55 55) u77 77),(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R Z4388 u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4679 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1034,Z5544,Z1034,Z1034⟩,⟨Z1977,(R Z6240 u77 77),Z1977,Z1977⟩,⟨Z3323,(R Z7253 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z318 71),(R Z4861 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5685 u36 36),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2255,(R Z6496 u28 28),Z2255,Z2255⟩,⟨Z3635,(R (R Z7596 u28 28) u55 55),Z3635,Z3635⟩⟩,⟨⟨(R Z492 u76 76),(R Z5027 u107 107),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u126 Z1536 126),(R Z5791 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2548 121),(R Z6789 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4092⟩,⟨⟨Z779,(R Z5336 u117 117),Z779,Z779⟩,⟨Z1755,(R Z6022 u116 116),Z1755,Z1755⟩,⟨(R u57 Z2945 57),(R Z6991 u55 55),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4440⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4724,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5582 u117 117),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u40 Z2044 40),(R Z6302 u80 80),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z3382,(R Z7337 u77 77),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z335 7),(R Z4880 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1338,Z5711,Z1338,Z1338⟩,⟨Z2310,(R Z6560 u28 28),Z2310,Z2310⟩,⟨Z3694,(R Z7672 u55 55),Z3694,Z3694⟩⟩,⟨⟨Z559,(R (R Z5204 u86 86) u117 117),Z559,Z559⟩,⟨(R Z1603 u127 127),(R Z5814 u107 107),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2623,(R Z6845 u28 28),Z2623,Z2623⟩,(R (R Z4220 u86 86) u107 107)⟩,⟨⟨(R u65 Z854 65),Z5370,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1792,Z6076,Z1792,Z1792⟩,⟨(R u121 Z2961 121),(R Z7056 u77 77),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4496 u36 36)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4782 u76 76) u86 86),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u71 Z1171 71),(R Z5623 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2136,(R Z6362 u28 28),Z2136,Z2136⟩,⟨Z3443,(R (R (R Z7451 u28 28) u80 80) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z392 1),(R Z4931 u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1387 91),Z5741,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u63 Z2415 63),Z6644,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨(R Z3988 u76 76),(R Z7742 u28 28),(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩,⟨⟨Z657,(R (R Z5264 u86 86) u117 117),Z657,Z657⟩,⟨(R u1 Z1666 1),Z5845,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2690 u20 20) u36 36),Z6890,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,Z4286⟩,⟨⟨(R Z915 u86 86),(R Z5388 u107 107),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6132 u28 28),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7088,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩,(R Z4575 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34185 ok34185)
