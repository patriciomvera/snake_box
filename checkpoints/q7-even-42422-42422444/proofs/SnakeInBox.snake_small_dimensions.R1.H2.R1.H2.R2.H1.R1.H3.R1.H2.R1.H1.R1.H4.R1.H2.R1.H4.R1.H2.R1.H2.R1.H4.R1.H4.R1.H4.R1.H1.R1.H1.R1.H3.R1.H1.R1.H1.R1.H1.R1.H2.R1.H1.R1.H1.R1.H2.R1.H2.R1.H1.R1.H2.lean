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
private def s28470 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117012563684425818) (lf 57349) (lf 57349)) (node (lf 1368227) (lf 8486529193584326639668) (lf 1368227) (lf 1368227)) (node (lf 981896882577490058) (lf 1130514567077117972) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 3260675) (lf 118759604551706) (lf 3260675) (lf 3260675))) (node (node (lf 900799099506311300) (lf 1008911876090232856) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 62126769446959) (lf 9150620994035402981440) (lf 62126769446959) (lf 62126769446959)) (node (lf 66526963769431) (lf 1130500274499485732) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227973) (lf 122058139566174) (lf 3227973) (lf 3227973))) (node (node (lf 945853788350218387) (lf 8043618171436002656284) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 2039993) (lf 116555346788436) (lf 2039993) (lf 2039993)) (node (lf 15504007363) (lf 138002266128458) (lf 15504007363) (lf 15504007363)) (lf 864776899690758172)) (node (node (lf 12617752716) (lf 1008922871206674476) (lf 12617752716) (lf 12617752716)) (node (lf 15235342531) (lf 9150666049822886068324) (lf 15235342531) (lf 15235342531)) (node (lf 974899) (lf 972878683977744396) (lf 974899) (lf 974899)) (lf 1116994971229945914))) (node (node (node (lf 1597573) (lf 1117018059967332359) (lf 1597573) (lf 1597573)) (node (lf 828759099600830600) (lf 9150503897146556252218) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13893198023) (lf 1130500273559961622) (lf 13893198023) (lf 13893198023)) (node (lf 3162383) (lf 999917870841004064) (lf 3162383) (lf 3162383))) (node (node (lf 702640716170477700) (lf 981901273039798296) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3557187603) (lf 125357748158550) (lf 3557187603) (lf 3557187603)) (node (lf 136354476007624) (lf 1130514568285077542) (lf 136354476007624) (lf 136354476007624)) (lf 3342673)) (node (node (lf 117110136283269) (lf 8486457122796149047324) (lf 117110136283269) (lf 117110136283269)) (node (lf 1126004373065261226) (lf 9150621005030519259220) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 7047274567) (lf 999900281473581064) (lf 7047274567) (lf 7047274567)) (lf 112159246352428)) (node (node (lf 14966841503) (lf 1035953265466703916) (lf 14966841503) (lf 14966841503)) (node (lf 125907840344261) (lf 1130496974085505032) (lf 125907840344261) (lf 125907840344261)) (node (lf 2056371) (lf 909808493555564564) (lf 2056371) (lf 2056371)) (lf 13422911574))) (node (node (node (lf 4630585349) (lf 1117024657037197323) (lf 4630585349) (lf 4630585349)) (node (lf 837765199679471754) (lf 8855473085556978401338) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14698586323) (lf 138000118136858) (lf 14698586323) (lf 14698586323)) (node (lf 3162395) (lf 855785095410728998) (lf 3162395) (lf 3162395))) (node (node (lf 1695883) (lf 1080983764853276696) (lf 1695883) (lf 1695883)) (node (lf 3557064724) (lf 126457259835494) (lf 3557064724) (lf 3557064724)) (node (lf 6510338139) (lf 1130507971886301232) (lf 6510338139) (lf 6510338139)) (lf 85771235328024)) (node (node (lf 13745439023113) (lf 9150611967044938924060) (lf 13745439023113) (lf 13745439023113)) (node (lf 11732417495893935505438) (lf 1080989262411497558) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 66528037642341) (lf 7231790286609372577804) (lf 66528037642341) (lf 66528037642341)) (lf 109963243511860)) (node (node (lf 6644080675) (lf 981894682009878580) (lf 6644080675) (lf 6644080675)) (node (lf 1468229558381068294) (lf 137998104739852) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 16712130791) (lf 882806691967041556) (lf 16712130791) (lf 16712130791)) (lf 1080976070084001868))) (node (node (node (lf 73735) (lf 131948911886360) (lf 73735) (lf 73735)) (node (lf 4228259887) (lf 105560230510656) (lf 4228259887) (lf 4228259887)) (node (lf 1098997070630109380) (lf 138000520839200) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3326247) (lf 7453376411968333201450) (lf 3326247) (lf 3326247))) (node (node (lf 3288604689) (lf 810733698323677212) (lf 3288604689) (lf 3288604689)) (node (lf 12819259559) (lf 8412724216084984234060) (lf 12819259559) (lf 12819259559)) (node (lf 53332690018337) (lf 1130511271360757822) (lf 53332690018337) (lf 53332690018337)) (lf 123151744958475)) (node (node (lf 85231410240267290920763402) (lf 1008911876090232876) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115624304816) (lf 8855473103149164445786) (lf 106115624304816) (lf 106115624304816)) (node (lf 925743) (lf 765688905285763084) (lf 925743) (lf 925743)) (lf 1116991672963498036)) (node (node (lf 55528357404677) (lf 9150539922645040398388) (lf 55528357404677) (lf 55528357404677)) (node (lf 118760746303624) (lf 1130485979774369812) (lf 118760746303624) (lf 118760746303624)) (node (lf 2056429) (lf 891813891356016662) (lf 2056429) (lf 2056429)) (lf 123154362794070)))) (node (node (node (node (lf 548869) (lf 123152416636939) (lf 548869) (lf 548869)) (node (lf 15503515811) (lf 8855473082258443518004) (lf 15503515811) (lf 15503515811)) (node (lf 5167996941) (lf 137998642249748) (lf 5167996941) (lf 5167996941)) (node (lf 3178761) (lf 122052770775066) (lf 3178761) (lf 3178761))) (node (node (lf 614411) (lf 116561655005208) (lf 614411) (lf 614411)) (node (lf 11215908654132681342992) (lf 112163608510540) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332287332377) (lf 1130514568150859812) (lf 53332287332377) (lf 53332287332377)) (lf 3211591)) (node (node (lf 46731190542357) (lf 8043645193033766928412) (lf 46731190542357) (lf 46731190542357)) (node (lf 1531963) (lf 981901274113589332) (lf 1531963) (lf 1531963)) (node (lf 57731139018789) (lf 828743704423596040) (lf 57731139018789) (lf 57731139018789)) (lf 85771235803164)) (node (node (lf 2214846491) (lf 1080980466318344236) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 1117024657037197418) (lf 55531042086981) (lf 55531042086981)) (node (lf 64877763379250) (lf 999876090070286348) (lf 64877763379250) (lf 64877763379250)) (lf 918839886428602432))) (node (node (node (lf 1597575) (lf 126453166194790) (lf 1597575) (lf 1597575)) (node (lf 101166882275464) (lf 102261695627322) (lf 101166882275464) (lf 101166882275464)) (node (lf 7584096333) (lf 1130511268676403222) (lf 7584096333) (lf 7584096333)) (node (lf 3293455) (lf 7010528450110397169700) (lf 3293455) (lf 3293455))) (node (node (lf 918820095354028164) (lf 116555346771992) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12550840499) (lf 136352864600150) (lf 12550840499) (lf 12550840499)) (node (lf 50033349713947) (lf 1103478677137915946) (lf 50033349713947) (lf 50033349713947)) (lf 3342681)) (node (node (lf 954862087049461892) (lf 1008892084881113116) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12685107381) (lf 1008926169741606998) (lf 12685107381) (lf 12685107381)) (node (lf 7986798663) (lf 8191246156226359771144) (lf 7986798663) (lf 7986798663)) (lf 119856096297004)) (node (node (lf 53328528777241) (lf 1080990361923141676) (lf 53328528777241) (lf 53328528777241)) (node (lf 125907571875973) (lf 138001058430984) (lf 125907571875973) (lf 125907571875973)) (node (lf 9224480056518695862450) (lf 101165002129428) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 125357748158475))) (node (node (node (lf 4630683653) (lf 85767678558232) (lf 4630683653) (lf 4630683653)) (node (lf 837765199679471754) (lf 9150666026733141884986) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14698569875) (lf 138001863180314) (lf 14698569875) (lf 14698569875)) (node (lf 3326235) (lf 972878685722574886) (lf 3326235) (lf 3326235))) (node (node (lf 1433759) (lf 1080987063388209176) (lf 1433759) (lf 1433759)) (node (lf 9002857885867424759972) (lf 136352864600170) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6376087639) (lf 1130514568956166192) (lf 6376087639) (lf 6376087639)) (lf 105562176487448)) (node (node (lf 48929945346057) (lf 1116978477548781596) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819325103) (lf 1117019159478976598) (lf 12819325103) (lf 12819325103)) (node (lf 7181459499) (lf 8191020978444014092300) (lf 7181459499) (lf 7181459499)) (lf 1008905281637974068)) (node (node (lf 11208532131) (lf 8043699249423435006004) (lf 11208532131) (lf 11208532131)) (node (lf 127007486189767) (lf 1130494775330652172) (lf 127007486189767) (lf 127007486189767)) (node (lf 66528440295513) (lf 101165002719252) (lf 66528440295513) (lf 66528440295513)) (lf 981901276059746388))) (node (node (node (lf 1122439) (lf 1008905279020367896) (lf 1122439) (lf 1122439)) (node (lf 385067) (lf 8412697187890150195264) (lf 385067) (lf 385067)) (node (lf 52232775721031) (lf 134703328296992) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260715) (lf 101166881767472) (lf 3260715) (lf 3260715))) (node (node (lf 11879456909) (lf 1026906483658686492) (lf 11879456909) (lf 11879456909)) (node (lf 16577454231) (lf 8486529206778466173004) (lf 16577454231) (lf 16577454231)) (node (lf 15101313240) (lf 134702925938750) (lf 15101313240) (lf 15101313240)) (lf 126452897726488)) (node (node (lf 1286173) (lf 126457259802668) (lf 1286173) (lf 1286173)) (node (lf 4765294659) (lf 9150666044325327929434) (lf 4765294659) (lf 4765294659)) (node (lf 1974385) (lf 909804095509102604) (lf 1974385) (lf 1974385)) (lf 918836587893719098)) (node (node (lf 15369281699) (lf 98963160743988) (lf 15369281699) (lf 15369281699)) (node (lf 58829979623499) (lf 1103472078591655956) (lf 58829979623499) (lf 58829979623499)) (node (lf 1941693) (lf 8191327228716233981974) (lf 1941693) (lf 1941693)) (lf 7114244107)))) (node (node (node (node (lf 286739) (lf 1035953267681312868) (lf 286739) (lf 286739)) (node (lf 11208532105) (lf 8043645209526441345082) (lf 11208532105) (lf 11208532105)) (node (lf 112713566560397) (lf 137998775877654) (lf 112713566560397) (lf 112713566560397)) (node (lf 3293449) (lf 855777391849848864) (lf 3293449) (lf 3293449))) (node (node (lf 1155085) (lf 126457259802648) (lf 1155085) (lf 1155085)) (node (lf 16174686383) (lf 1117004871196672076) (lf 16174686383) (lf 16174686383)) (node (lf 12691900407449987498008) (lf 1130496976098770982) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3342663)) (node (node (lf 83418980732527781374738436) (lf 9150449837458353291292) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34088820293674) (lf 1008922871877861460) (lf 34088820293674) (lf 34088820293674)) (node (lf 57181383196708) (lf 765686706262458376) (lf 57181383196708) (lf 57181383196708)) (lf 1035913683047514123)) (node (node (lf 2080595991) (lf 131948912230444) (lf 2080595991) (lf 2080595991)) (node (lf 11953940561512599404548) (lf 1130485978969063432) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 2007251) (lf 828744804740546580) (lf 2007251) (lf 2007251)) (lf 1035933474257109003))) (node (node (node (lf 1335443) (lf 1117019160485757030) (lf 1335443) (lf 1335443)) (node (lf 58827831877675) (lf 8486484160886587736122) (lf 58827831877675) (lf 58827831877675)) (node (lf 184725470445584) (lf 1103500666028621846) (lf 184725470445584) (lf 184725470445584)) (node (lf 3227925) (lf 972878685588357156) (lf 3227925) (lf 3227925))) (node (node (lf 9961448981879765155846) (lf 123151745466392) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 1466531) (lf 1117012567778066522) (lf 1466531) (lf 1466531)) (node (lf 50033282596890) (lf 1130511270018580522) (lf 50033282596890) (lf 50033282596890)) (lf 3309929)) (node (node (lf 47830836387863) (lf 1116978477548617756) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685058205) (lf 1080983764853276758) (lf 12685058205) (lf 12685058205)) (node (lf 135255434215590) (lf 666609712409772044) (lf 135255434215590) (lf 135255434215590)) (lf 7113900043)) (node (node (lf 87045020344130017658339344) (lf 1117024657037197356) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 8412670172896167502018) (lf 1130514566271811592) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2007221) (lf 828752501322055700) (lf 2007221) (lf 2007221)) (lf 136352864723064))) (node (node (node (lf 11074084997) (lf 1080949679992307736) (lf 11074084997) (lf 11074084997)) (node (lf 26941055082509) (lf 1117002671636545600) (lf 26941055082509) (lf 26941055082509)) (node (lf 48384216547396) (lf 16845176858) (lf 48384216547396) (lf 48384216547396)) (node (lf 3277089) (lf 792726999885283370) (lf 3277089) (lf 3277089))) (node (node (lf 1187857) (lf 1080989262411497496) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424645268) (lf 8855392030659290234956) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123160269373646) (lf 138000521297968) (lf 123160269373646) (lf 123160269373646)) (lf 116557292929048)) (node (node (lf 48930482233353) (lf 1026919677798285356) (lf 48930482233353) (lf 48930482233353)) (node (lf 35738356162593) (lf 8412724223781565628506) (lf 35738356162593) (lf 35738356162593)) (node (lf 16175177933) (lf 738667307118837772) (lf 16175177933) (lf 16175177933)) (lf 1035926877187244043)) (node (node (lf 11476983971) (lf 9150503893848021368884) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177349128326) (lf 1130500272888872972) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121024600) (lf 747680004065935382) (lf 8121024600) (lf 8121024600)) (lf 1035944469373550603))) (node (node (node (lf 1122313) (lf 1080962874132037656) (lf 1122313) (lf 1122313)) (node (lf 11879702699) (lf 8412724209487914467392) (lf 11879702699) (lf 11879702699)) (node (lf 52232641372183) (lf 134704670638112) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244337) (lf 104465953521726) (lf 3244337) (lf 3244337))) (node (node (lf 1543675923) (lf 1116978477548273692) (lf 1543675923) (lf 1543675923)) (node (lf 1107986675349635222) (lf 8855473095452583051340) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1859683) (lf 1103500669115629636) (lf 1859683) (lf 1859683)) (lf 9329000472)) (node (node (lf 18143888187405) (lf 981896874993221676) (lf 18143888187405) (lf 18143888187405)) (node (lf 5570650179) (lf 8855473106447699329120) (lf 5570650179) (lf 5570650179)) (node (lf 7584161841) (lf 738667311682322444) (lf 7584161841) (lf 7584161841)) (lf 981886982677020730)) (node (node (lf 15369281669) (lf 8412697181293080428596) (lf 15369281669) (lf 15369281669)) (node (lf 12175328519691929477130) (lf 1103478675661520916) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 778303) (lf 96760244731930) (lf 778303) (lf 778303)) (lf 136348770959446)))) (node (node (node (node (lf 1106053) (lf 125353654567012) (lf 1106053) (lf 1106053)) (node (lf 12416589989) (lf 1117002671233892410) (lf 12416589989) (lf 12416589989)) (node (lf 112713499443340) (lf 1130494776001740822) (lf 112713499443340) (lf 112713499443340)) (node (lf 3244301) (lf 122058139484192) (lf 3244301) (lf 3244301))) (node (node (lf 81000833945388945089052676) (lf 1008918473160097816) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1080969475564880016) (lf 116561655185492) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 136904298930377) (lf 1130507971215212582) (lf 136904298930377) (lf 136904298930377)) (lf 3211601)) (node (node (lf 117110136283283) (lf 8486421093999130017820) (lf 117110136283283) (lf 117110136283283)) (node (lf 105016045559979) (lf 8855464092651374805076) (lf 105016045559979) (lf 105016045559979)) (node (lf 1099004218327990436) (lf 828753600028393480) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 1116978478823964700)) (node (node (lf 6375596055) (lf 1117012562409111596) (lf 6375596055) (lf 6375596055)) (node (lf 125907571876035) (lf 1103472077786349576) (lf 125907571876035) (lf 125907571876035)) (node (lf 2023635) (lf 738671705165348884) (lf 2023635) (lf 2023635)) (lf 1116998268757737483))) (node (node (node (lf 1089541) (lf 131948912394251) (lf 1089541) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 9150593969139103825978) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107603027) (lf 16441933850) (lf 6107603027) (lf 6107603027)) (node (lf 3227927) (lf 828755801064947750) (lf 3227927) (lf 3227927))) (node (node (lf 1433745) (lf 131948912230424) (lf 1433745) (lf 1433745)) (node (lf 1482805) (lf 1117015866312949856) (lf 1482805) (lf 1482805)) (node (lf 137453652033738) (lf 134701583761450) (lf 137453652033738) (lf 137453652033738)) (lf 3309935)) (node (node (lf 10256777031044682629126) (lf 8412724189696705167388) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362592315) (lf 123152416637014) (lf 4362592315) (lf 4362592315)) (node (lf 1108012517094375590) (lf 6272559594774731063308) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 136347495268359)) (node (node (lf 1335331) (lf 9150449850652492824628) (lf 1335331) (lf 1335331)) (node (lf 8412670172896167501956) (lf 137997836943368) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 8121147479) (lf 7453250299084138692628) (lf 8121147479) (lf 8121147479)) (lf 1026932871938015243))) (node (node (node (lf 13221601413) (lf 5771722776) (lf 13221601413) (lf 13221601413)) (node (lf 26391299260428) (lf 9150539929242110165056) (lf 26391299260428) (lf 26391299260428)) (node (lf 119311307530437) (lf 137999849668640) (lf 119311307530437) (lf 119311307530437)) (node (lf 3211559) (lf 101166479114282) (lf 3211559) (lf 3211559))) (node (node (lf 139277) (lf 1117019159478976536) (lf 139277) (lf 139277)) (node (lf 12819308695) (lf 112157300277324) (lf 12819308695) (lf 12819308695)) (node (lf 123160269275294) (lf 138002266783818) (lf 123160269275294) (lf 123160269275294)) (lf 9328836632)) (node (node (lf 50029725442067) (lf 981886979388424236) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115691421873) (lf 9150593986731289870426) (lf 106115691421873) (lf 106115691421873)) (node (lf 925803) (lf 855760899175301132) (lf 925803) (lf 925803)) (lf 1080962874132037643)) (node (node (lf 1351717) (lf 8412670159695316156468) (lf 1351717) (lf 1351717)) (node (lf 119310502109321) (lf 1130514566540247052) (lf 119310502109321) (lf 119310502109321)) (node (lf 1121531563521802424) (lf 999881586956828694) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1080980468130512980))) (node (node (node (lf 1188963496839159814) (lf 102261695397912) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 12819226795) (lf 1026926275271098432) (lf 12819226795) (lf 12819226795)) (node (lf 1777753) (lf 1130494776941264932) (lf 1777753) (lf 1777753)) (node (lf 3277119) (lf 999907981276201030) (lf 3277119) (lf 3277119))) (node (node (lf 12013707411) (lf 8855247889082935050268) (lf 12013707411) (lf 12013707411)) (node (lf 1515701) (lf 981901273039814740) (lf 1515701) (lf 1515701)) (node (lf 7181492323) (lf 1130525565549002822) (lf 7181492323) (lf 7181492323)) (lf 136348770959384)) (node (node (lf 17594132365324) (lf 112157300195372) (lf 17594132365324) (lf 17594132365324)) (node (lf 14161584323) (lf 9150666047623862812768) (lf 14161584323) (lf 14161584323)) (node (lf 1974448) (lf 765688909446594572) (lf 1974448) (lf 1974448)) (lf 1035930178205564986)) (node (node (lf 10847144907794593103878) (lf 8412724202890844700724) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410416439491) (lf 1130507970007253012) (lf 120410416439491) (lf 120410416439491)) (node (lf 3195139) (lf 765702099425329178) (lf 3195139) (lf 3195139)) (lf 1035947770391609434))))) (node (node (node (node (node (lf 90117) (lf 1026943867054456843) (lf 90117) (lf 90117)) (node (lf 15503515811) (lf 1026919678201331764) (lf 15503515811) (lf 15503515811)) (node (lf 981897982089117834) (lf 1103500665894404116) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3293443) (lf 122058139484186) (lf 3293443) (lf 3293443))) (node (node (lf 106507) (lf 1026926274868150296) (lf 106507) (lf 106507)) (node (lf 35737416605713) (lf 1080969471202246720) (lf 35737416605713) (lf 35737416605713)) (node (lf 53332287348761) (lf 134702523777060) (lf 53332287348761) (lf 53332287348761)) (node (lf 3260741) (lf 8191327257303536304202) (lf 3260741) (lf 3260741))) (node (node (lf 1220629) (lf 837755299711893532) (lf 1220629) (lf 1220629)) (node (lf 12953526453) (lf 1080980466318360660) (lf 12953526453) (lf 12953526453)) (node (lf 15504007331) (lf 134704670769240) (lf 15504007331) (lf 15504007331)) (lf 109961632899100)) (node (node (lf 103364630315148) (lf 1026937269984591916) (lf 103364630315148) (lf 103364630315148)) (node (lf 14161633475) (lf 1080990361923174502) (lf 14161633475) (lf 14161633475)) (node (lf 811091) (lf 999900281742016524) (lf 811091) (lf 811091)) (lf 1116994970222805003))) (node (node (node (lf 1138823) (lf 1117018059967332363) (lf 1138823) (lf 1138823)) (node (lf 101166882275492) (lf 9150539925943575281722) (lf 101166882275492) (lf 101166882275492)) (node (lf 14966972619) (lf 134702523662358) (lf 14966972619) (lf 14966972619)) (node (lf 3211535) (lf 122052770775072) (lf 3211535) (lf 3211535))) (node (node (lf 7526974222789667537028) (lf 1008922871206674456) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3959840803) (lf 126457259802710) (lf 3959840803) (lf 3959840803)) (node (lf 1117015867454554312) (lf 1130525563401519142) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3178841)) (node (node (lf 810733704834072708) (lf 954848890023739420) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1126003273486450858) (lf 1080980466318524500) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 7047274535) (lf 101164197412872) (lf 7047274535) (lf 7047274535)) (lf 112159514787884)) (node (node (lf 122058542669974) (lf 125351439925292) (lf 122058542669974) (lf 122058542669974)) (node (lf 112713432342661) (lf 1103478674856214536) (lf 112713432342661) (lf 112713432342661)) (node (lf 1859795) (lf 738671705165398036) (lf 1859795) (lf 1859795)) (lf 119860190306394))) (node (node (node (lf 1409392645) (lf 1117024658312331376) (lf 1409392645) (lf 1409392645)) (node (lf 95668988559498) (lf 9150620990736868098106) (lf 95668988559498) (lf 95668988559498)) (node (lf 14295916739) (lf 138000520839194) (lf 14295916739) (lf 14295916739)) (node (lf 3195163) (lf 882806693175001126) (lf 3195163) (lf 3195163))) (node (node (lf 1302663) (lf 1117012562409111576) (lf 1302663) (lf 1302663)) (node (lf 99517816152213) (lf 1080990367828803686) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510338135) (lf 1103489672657010736) (lf 6510338135) (lf 6510338135)) (lf 9328492568)) (node (node (lf 48929945346069) (lf 1035913683316555804) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953575611) (lf 1117018059967332438) (lf 12953575611) (lf 12953575611)) (node (lf 1621357445551800420) (lf 7305577262904345001996) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 918833289358835764)) (node (node (lf 2886000675) (lf 1080973873812209716) (lf 2886000675) (lf 2886000675)) (node (lf 1468229559387742214) (lf 137998104789004) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 2040055) (lf 891813891221798932) (lf 2040055) (lf 2040055)) (lf 1117004866834595916))) (node (node (node (lf 188423) (lf 136347495268376) (lf 188423) (lf 188423)) (node (lf 401455) (lf 1080969471202082880) (lf 401455) (lf 401455)) (node (lf 1098997070630109332) (lf 16443179040) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3162411) (lf 8191264189316566958122) (lf 3162411) (lf 3162411))) (node (node (lf 270353) (lf 864776894657429532) (lf 270353) (lf 270353)) (node (lf 12819259543) (lf 1008918473831350348) (lf 12819259543) (lf 12819259543)) (node (lf 6510338081) (lf 1130512370872401982) (lf 6510338081) (lf 6510338081)) (lf 123154631229464)) (node (node (lf 85232590831888008332066826) (lf 105560230330412) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115624272048) (lf 9150621008329054142554) (lf 106115624272048) (lf 106115624272048)) (node (lf 876647) (lf 792710503452639244) (lf 876647) (lf 876647)) (lf 864793392365174842)) (node (node (lf 55528894275589) (lf 981883680853770292) (lf 55528894275589) (lf 55528894275589)) (node (lf 118760746287240) (lf 137998641610772) (lf 118760746287240) (lf 118760746287240)) (node (lf 2056381) (lf 972878684648833046) (lf 2056381) (lf 2056381)) (lf 125353654517846)))) (node (node (node (node (lf 155655) (lf 123154631311456) (lf 155655) (lf 155655)) (node (lf 15503581351) (lf 9150620987438333214772) (lf 15503581351) (lf 15503581351)) (node (lf 42336231399437) (lf 134700240945174) (lf 42336231399437) (lf 42336231399437)) (node (lf 3211529) (lf 855774093314916384) (lf 3211529) (lf 3211529))) (node (node (lf 1155211) (lf 13422477336) (lf 1155211) (lf 1155211)) (node (lf 11216124826914795126800) (lf 981896882375311436) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526426865689) (lf 1130525563267301412) (lf 66526426865689) (lf 66526426865689)) (lf 3227975)) (node (node (lf 46732801155093) (lf 8265006121918684200988) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638576115739) (lf 8855419056655101018196) (lf 34638576115739) (lf 34638576115739)) (node (lf 57181383442500) (lf 8191020976244990836744) (lf 57181383442500) (lf 57181383442500)) (lf 981870490002604060)) (node (node (lf 2214846487) (lf 1117009263874179116) (lf 2214846487) (lf 2214846487)) (node (lf 55530505150469) (lf 1103463281693196296) (lf 55530505150469) (lf 55530505150469)) (node (lf 2023669) (lf 675621309711040532) (lf 2023669) (lf 2023669)) (lf 105562176667712))) (node (node (node (lf 1204363) (lf 1080990363466727526) (lf 1204363) (lf 1204363)) (node (lf 101166882259080) (lf 1080966172667199546) (lf 101166882259080) (lf 101166882259080)) (node (lf 184724396539920) (lf 1103490770423824406) (lf 184724396539920) (lf 184724396539920)) (node (lf 3326223) (lf 7231889378995314442276) (lf 3326223) (lf 3326223))) (node (node (lf 139275) (lf 1080980466318344216) (lf 139275) (lf 139275)) (node (lf 12148170915) (lf 1026940575230492762) (lf 12148170915) (lf 12148170915)) (node (lf 51683154083914) (lf 1130500274902138922) (lf 51683154083914) (lf 51683154083914)) (lf 3318163)) (node (node (lf 7822230220957683957892) (lf 1026906483659030556) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12685107357) (lf 1026940568519524438) (lf 12685107357) (lf 12685107357)) (node (lf 7986798631) (lf 8191327221019652587528) (lf 7986798631) (lf 7986798631)) (lf 123154631229484)) (node (node (lf 35736342732817) (lf 1117019159478976556) (lf 35736342732817) (lf 35736342732817)) (node (lf 125908377247941) (lf 1130507969201946632) (lf 125908377247941) (lf 125908377247941)) (node (lf 2040053) (lf 855765297221861396) (lf 2040053) (lf 2040053)) (lf 126457260073062))) (node (node (node (lf 4630814725) (lf 1008892084880637976) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131685) (lf 109964048384064) (lf 26941055131685) (lf 26941055131685)) (node (lf 981901281160872082) (lf 138001997414426) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3178785) (lf 999900283486847014) (lf 3178785) (lf 3178785))) (node (node (lf 1695903) (lf 1117015860944044056) (lf 1695903) (lf 1695903)) (node (lf 9002857885867424759956) (lf 1117024662405972080) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6376054815) (lf 1103500667773452336) (lf 6376054815) (lf 6376054815)) (lf 13422878744)) (node (node (lf 18143619751945) (lf 9150666010240467468316) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819325087) (lf 131948912394326) (lf 12819325087) (lf 12819325087)) (node (lf 7181262891) (lf 666609717644263436) (lf 7181262891) (lf 7181262891)) (lf 1008905281906409524)) (node (node (lf 11476967587) (lf 8265060178308352278580) (lf 11476967587) (lf 11476967587)) (node (lf 927851487757353094) (lf 1103475376589717516) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 66528373178456) (lf 8191246162823429537812) (lf 66528373178456) (lf 66528373178456)) (lf 1008922873824018516))) (node (node (node (lf 1237127) (lf 1026919677798285336) (lf 1237127) (lf 1237127)) (node (lf 4228243495) (lf 981890278997311552) (lf 4228243495) (lf 4228243495)) (node (lf 52232775720983) (lf 134703462531104) (lf 52232775720983) (lf 52232775720983)) (node (lf 3309867) (lf 972874283515314224) (lf 3309867) (lf 3309867))) (node (node (lf 11879456905) (lf 1035913683047645212) (lf 11879456905) (lf 11879456905)) (node (lf 855785096216887446) (lf 8855464088253328293964) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1843422) (lf 138001460822078) (lf 1843422) (lf 1843422)) (lf 126450682494987)) (node (node (lf 18143888236565) (lf 136352864600108) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033730115) (lf 1026943867457142880) (lf 5033730115) (lf 5033730115)) (node (lf 925801) (lf 999876089398689804) (lf 925801) (lf 925801)) (lf 954865384912748602)) (node (node (lf 125906229436579) (lf 1080962874132316212) (lf 125906229436579) (lf 125906229436579)) (node (lf 58829979607107) (lf 1130493676355878932) (lf 58829979607107) (lf 58829979607107)) (node (lf 137455329968316) (lf 90162369658906) (lf 137455329968316) (lf 137455329968316)) (lf 131950724382806)))) (node (node (node (node (lf 548883) (lf 1035953265466703883) (lf 548883) (lf 548883)) (node (lf 12416589991) (lf 864793390150582330) (lf 12416589991) (lf 12416589991)) (node (lf 130305886871693) (lf 1103472078725873686) (lf 130305886871693) (lf 130305886871693)) (node (lf 3326217) (lf 909820588183601184) (lf 3326217) (lf 3326217))) (node (node (lf 42333143932933) (lf 13422641176) (lf 42333143932933) (lf 42333143932933)) (node (lf 12953460881) (lf 116561655021652) (lf 12953460881) (lf 12953460881)) (node (lf 123709622493385) (lf 1130500274633703462) (lf 123709622493385) (lf 123709622493385)) (lf 3162443)) (node (node (lf 83418980840614172431630340) (lf 109961632464924) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34088820293658) (lf 8855446078252865290324) (lf 34088820293658) (lf 34088820293658)) (node (lf 125909316706469) (lf 891787497707880456) (lf 125909316706469) (lf 125909316706469)) (lf 1035913685531148316)) (node (node (lf 4228112411) (lf 136347495612460) (lf 4228112411) (lf 4228112411)) (node (lf 11953940565911115702276) (lf 137997836304392) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 2007219) (lf 7305586274501646270484) (lf 2007219) (lf 2007219)) (lf 105562445267008))) (node (node (node (lf 1597587) (lf 1117019159478976523) (lf 1597587) (lf 1597587)) (node (lf 32438747488291) (lf 981886980462428218) (lf 32438747488291) (lf 32438747488291)) (node (lf 1513271053890715664) (lf 1130525562327777302) (lf 1513271053890715664) (lf 1513271053890715664)) (node (lf 3277077) (lf 999900283352629284) (lf 3277077) (lf 3277077))) (node (node (lf 1187979) (lf 125351037157400) (lf 1187979) (lf 1187979)) (node (lf 1466515) (lf 1026943873765376096) (lf 1466515) (lf 1466515)) (node (lf 122610245066955) (lf 1130512369530224682) (lf 122610245066955) (lf 122610245066955)) (lf 3342697)) (node (node (lf 10256524826167014998022) (lf 8486484144393913319452) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1564735) (lf 1117012562409111638) (lf 1564735) (lf 1564735)) (node (lf 127008761233574) (lf 666609712812425228) (lf 127008761233574) (lf 127008761233574)) (lf 9329000492)) (node (node (lf 87046200935750735069642768) (lf 837768493851426868) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 7822338331541218279556) (lf 1103500665089097736) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2023543) (lf 7453223277486374420500) (lf 2023543) (lf 2023543)) (lf 136352864755832))) (node (node (node (lf 13221568645) (lf 1116978477548142616) (lf 13221568645) (lf 13221568645)) (node (lf 26391299309604) (lf 918839884214009920) (lf 26391299309604) (lf 26391299309604)) (node (lf 48384216547348) (lf 134701180551200) (lf 48384216547348) (lf 48384216547348)) (node (lf 3326241) (lf 909828291207708714) (lf 3326241) (lf 3326241))) (node (node (lf 1140957193) (lf 1117018059967332376) (lf 1140957193) (lf 1140957193)) (node (lf 12819308723) (lf 9150539935839179931724) (lf 12819308723) (lf 12819308723)) (node (lf 1008928926708908190) (lf 138001461477438) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 116557561364504)) (node (node (lf 396334361072549908) (lf 98963160465452) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 4362584112) (lf 8486511200076538052698) (lf 4362584112) (lf 4362584112)) (node (lf 15906676941) (lf 747674506507796492) (lf 15906676941) (lf 15906676941)) (lf 1035926879670681652)) (node (node (lf 12013887651) (lf 954862082821095476) (lf 12013887651) (lf 12013887651)) (node (lf 119310502125765) (lf 138001058463756) (lf 119310502125765) (lf 119310502125765)) (node (lf 136905708437720) (lf 101165136298006) (lf 136905708437720) (lf 136905708437720)) (lf 116557293109332))) (node (node (node (lf 9739988966106397196292) (lf 1116991671687872536) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879702695) (lf 8486511185782886891584) (lf 11879702695) (lf 11879702695)) (node (lf 4353854988144777773126) (lf 138003608223776) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 3309873) (lf 909834889216999492) (lf 3309873) (lf 3309873))) (node (node (lf 1812111379) (lf 7822230220953321111580) (lf 1812111379) (lf 1812111379)) (node (lf 1107989974287171734) (lf 9150621000632472748108) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 6913040483) (lf 134703328591940) (lf 6913040483) (lf 6913040483)) (lf 131950455947288)) (node (node (lf 17594132414484) (lf 1008918473160097836) (lf 17594132414484) (lf 17594132414484)) (node (lf 6644392003) (lf 9150621011627589025888) (lf 6644392003) (lf 6644392003)) (node (lf 1974508) (lf 828753600296828940) (lf 1974508) (lf 1974508)) (lf 1008908580441292858)) (node (node (lf 125906229436549) (lf 981883681927544884) (lf 125906229436549) (lf 125906229436549)) (node (lf 12175328519691862294538) (lf 134702523645972) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7919616062) (lf 12348293146) (lf 7919616062) (lf 7919616062)) (lf 1008926172627337306)))) (node (node (node (node (lf 1138821) (lf 1080989263955099748) (lf 1138821) (lf 1138821)) (node (lf 11879620745) (lf 8265060181606887161914) (lf 11879620745) (lf 11879620745)) (node (lf 129756131049612) (lf 1103475377260806166) (lf 129756131049612) (lf 129756131049612)) (node (lf 3260685) (lf 12348882976) (lf 3260685) (lf 3260685))) (node (node (lf 81000834017446539126980612) (lf 1080976068271767576) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 1117009269243183188) (lf 1466419) (lf 1466419)) (node (lf 123159866671304) (lf 1130511269750145062) (lf 123159866671304) (lf 123159866671304)) (lf 3244369)) (node (node (lf 99516339626117) (lf 918820093004709916) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015911276715) (lf 9150611997831264501844) (lf 105015911276715) (lf 105015911276715)) (node (lf 9003074083391570215076) (lf 7305676339897124077576) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 98965375057964)) (node (node (lf 6375858207) (lf 123152416636972) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289283) (lf 1130493675550572552) (lf 117111747289283) (lf 117111747289283)) (node (lf 2023603) (lf 765693303332225044) (lf 2023603) (lf 2023603)) (lf 1116998270033264704))) (node (node (node (lf 872488965) (lf 131950724382826) (lf 872488965) (lf 872488965)) (node (lf 90068884532267570048622602) (lf 1026922976736215098) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5704933443) (lf 16844587034) (lf 5704933443) (lf 5704933443)) (node (lf 3277079) (lf 7231889380094826070054) (lf 3277079) (lf 3277079))) (node (node (lf 1695889) (lf 136347495612440) (lf 1695889) (lf 1695889)) (node (lf 3557179428) (lf 1035953272043389028) (lf 3557179428) (lf 3557179428)) (node (lf 1126021967331868874) (lf 138000118644778) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3252619)) (node (node (lf 10671546515) (lf 1008892085552283676) (lf 10671546515) (lf 10671546515)) (node (lf 4362592303) (lf 1080987063388209238) (lf 4362592303) (lf 4362592303)) (node (lf 62129454243941) (lf 6493920523659648335884) (lf 62129454243941) (lf 62129454243941)) (lf 136347495268363)) (node (node (lf 2617548835) (lf 918844287226576948) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 1103463281961631756) (lf 1630279) (lf 1630279)) (node (lf 974951) (lf 828759098391920660) (lf 974951) (lf 974951)) (lf 112157300195339))) (node (node (node (lf 11074183301) (lf 123151745122328) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 981890277923536960) (lf 1433647) (lf 1433647)) (node (lf 119311307530389) (lf 134701583253536) (lf 119311307530389) (lf 119311307530389)) (node (lf 3227943) (lf 7453340383171314171946) (lf 3227943) (lf 3227943))) (node (node (lf 2214731785) (lf 131948912394264) (lf 2214731785) (lf 2214731785)) (node (lf 16577454265) (lf 1117004865827684428) (lf 16577454265) (lf 16577454265)) (node (lf 122610177917086) (lf 134704671424600) (lf 122610177917086) (lf 122610177917086)) (lf 119856096296984)) (node (node (lf 50031738724379) (lf 102261695397932) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691389105) (lf 1026940568922259546) (lf 106115691389105) (lf 106115691389105)) (node (lf 7584178223) (lf 891789696731136012) (lf 7584178223) (lf 7584178223)) (lf 1080962875944468532)) (node (node (lf 55528357404707) (lf 8486457135990288580660) (lf 55528357404707) (lf 55528357404707)) (node (lf 118760746303684) (lf 1103500665357533196) (lf 118760746303684) (lf 118760746303684)) (node (lf 136905573990584) (lf 828753600967917590) (lf 136905573990584) (lf 136905573990584)) (lf 1117009264881107028))) (node (node (node (lf 9731907717) (lf 1080966172666970136) (lf 9731907717) (lf 9731907717)) (node (lf 12819226791) (lf 9150611986836148224064) (lf 12819226791) (lf 12819226791)) (node (lf 53332287348821) (lf 1103475378200330276) (lf 53332287348821) (lf 53332287348821)) (node (lf 3350935) (lf 108864000032838) (lf 3350935) (lf 3350935))) (node (node (lf 14161191059) (lf 9150395794262824747036) (lf 14161191059) (lf 14161191059)) (node (lf 16711622837) (lf 1008922871206690900) (lf 16711622837) (lf 16711622837)) (node (lf 15504023779) (lf 134703462809670) (lf 15504023779) (lf 15504023779)) (lf 85771235459100)) (node (node (lf 103914386137229) (lf 1080976068271767596) (lf 103914386137229) (lf 103914386137229)) (node (lf 15235326147) (lf 8855473108646722584676) (lf 15235326147) (lf 15235326147)) (node (lf 16175169712) (lf 792710507210866700) (lf 16175169712) (lf 16175169712)) (lf 102261695397895)) (node (node (lf 1324114368157466630) (lf 1008905279691817012) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8043708269824413548682) (lf 1103489670777962516) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3219847) (lf 101166210138138) (lf 3219847) (lf 3219847)) (lf 119856096428122))))) (node (node (node (node (node (lf 155653) (lf 1035951066443415563) (lf 155653) (lf 155653)) (node (lf 1433767) (lf 8855464075059188760628) (lf 1433767) (lf 1433767)) (node (lf 1679437) (lf 1130525562193559572) (lf 1679437) (lf 1679437)) (node (lf 3318163) (lf 12348882970) (lf 3318163) (lf 3318163))) (node (node (lf 221195) (lf 1116998268757737496) (lf 221195) (lf 221195)) (node (lf 62126769446957) (lf 1116998268758081600) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526426882073) (lf 138001058660388) (lf 66526426882073) (lf 66526426882073)) (lf 3342661)) (node (node (lf 29139004465171) (lf 9150422815860589019164) (lf 29139004465171) (lf 29139004465171)) (node (lf 16711622837) (lf 1117009263874195540) (lf 16711622837) (lf 16711622837)) (node (lf 1035953273856082082) (lf 138003608305758) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 918820095219302428)) (node (node (lf 103364630315148) (lf 1035944469373550636) (lf 103364630315148) (lf 103364630315148)) (node (lf 15235375299) (lf 1117019159479009382) (lf 15235375299) (lf 15235375299)) (node (lf 811059) (lf 101164465848332) (lf 811059) (lf 811059)) (lf 1116994971498381370))) (node (node (node (lf 1204359) (lf 1117018061242564708) (lf 1204359) (lf 1204359)) (node (lf 96768164659336) (lf 981886979388653626) (lf 96768164659336) (lf 96768164659336)) (node (lf 14966972615) (lf 138001058545686) (lf 14966972615) (lf 14966972615)) (node (lf 3244303) (lf 828753601907441700) (lf 3244303) (lf 3244303))) (node (node (lf 918813498284261508) (lf 1026937269984591896) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3959840787) (lf 13422641238) (lf 3959840787) (lf 3959840787)) (node (lf 1794139) (lf 134701315325990) (lf 1794139) (lf 1794139)) (lf 3227993)) (node (node (lf 954848892909928580) (lf 8855392004271011168284) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1126004372998078634) (lf 1117009263874359380) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 57731273252903) (lf 7305766411889671651336) (lf 57731273252903) (lf 57731273252903)) (lf 116553870049291)) (node (node (lf 35736342749213) (lf 1117018059967332396) (lf 35736342749213) (lf 35736342749213)) (node (lf 125908377215173) (lf 1130500272620437512) (lf 125908377215173) (lf 125908377215173)) (node (lf 1859763) (lf 765693303332274196) (lf 1859763) (lf 1859763)) (lf 119860190339162))) (node (node (node (lf 2483134469) (lf 109961631989784) (lf 2483134469) (lf 2483134469)) (node (lf 102266259726474) (lf 1080966172667363386) (lf 102266259726474) (lf 102266259726474)) (node (lf 14295916691) (lf 16845832218) (lf 14295916691) (lf 14295916691)) (node (lf 3244315) (lf 891813892429758502) (lf 3244315) (lf 3244315))) (node (node (lf 1433735) (lf 1026943867054456856) (lf 1433735) (lf 1433735)) (node (lf 101716973625493) (lf 1117019164847833190) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332690001951) (lf 1103490772168654896) (lf 53332690001951) (lf 53332690001951)) (lf 98965375057944)) (node (node (lf 18143619768329) (lf 9150620974244193681436) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953575599) (lf 126450951569494) (lf 12953575599) (lf 12953575599)) (node (lf 1621361844068098150) (lf 7453151215494289850380) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 954862086377865268)) (node (node (lf 3422904355) (lf 1117002670831239220) (lf 3422904355) (lf 3422904355)) (node (lf 113812943986883) (lf 1103472078054785036) (lf 113812943986883) (lf 113812943986883)) (node (lf 2023655) (lf 972878684514615316) (lf 2023655) (lf 2023655)) (lf 1117004867103031372))) (node (node (node (lf 319495) (lf 954862082686615576) (lf 319495) (lf 319495)) (node (lf 3154468903) (lf 1116998268757917760) (lf 3154468903) (lf 3154468903)) (node (lf 1098995421161226388) (lf 16845832224) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195179) (lf 8191327239711350259754) (lf 3195179) (lf 3195179))) (node (node (lf 401425) (lf 85767678689308) (lf 401425) (lf 401425)) (node (lf 12819161239) (lf 8855446073854818779212) (lf 12819161239) (lf 12819161239)) (node (lf 6510288929) (lf 1130514569895690302) (lf 6510288929) (lf 6510288929)) (lf 125353386082328)) (node (node (lf 85232590957989897477251082) (lf 1116998268757737516) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115490054320) (lf 1080983764853407834) (lf 106115490054320) (lf 106115490054320)) (node (lf 876591) (lf 101164465258508) (lf 876591) (lf 876591)) (lf 109963646165050)) (node (node (lf 10773132750418740527108) (lf 1008905279020646452) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1663051) (lf 134700106776596) (lf 1663051) (lf 1663051)) (node (lf 2007277) (lf 999900282413105174) (lf 2007277) (lf 2007277)) (lf 126452897726550)))) (node (node (node (node (lf 286731) (lf 1117015861950873696) (lf 286731) (lf 286731)) (node (lf 11879637157) (lf 1116991671688314932) (lf 11879637157) (lf 11879637157)) (node (lf 5167947789) (lf 137998775828502) (lf 5167947789) (lf 5167947789)) (node (lf 3227913) (lf 101166210138144) (lf 3227913) (lf 3227913))) (node (node (lf 1400971) (lf 123158724870168) (lf 1400971) (lf 1400971)) (node (lf 11216124835161333678096) (lf 112163608674380) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 66526963769369) (lf 134701181108260) (lf 66526963769369) (lf 66526963769369)) (lf 3260743)) (node (node (lf 46732801187861) (lf 8412580074508629049372) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576050203) (lf 9150566961834990714964) (lf 34638576050203) (lf 34638576050203)) (node (lf 57181383442468) (lf 828744803935240200) (lf 57181383442468) (lf 57181383442468)) (lf 1008892087766876188)) (node (node (lf 4228128799) (lf 123151745466412) (lf 4228128799) (lf 4228128799)) (node (lf 55531042021381) (lf 1130484879457419272) (lf 55531042021381) (lf 55531042021381)) (node (lf 2056437) (lf 6272568606372032331796) (lf 2056437) (lf 2056437)) (lf 981890281211904064))) (node (node (node (lf 1335435) (lf 1080990361923141643) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 1116994970223034426) (lf 1400875) (lf 1400875)) (node (lf 184725470281744) (lf 1130512368188047382) (lf 184725470281744) (lf 184725470281744)) (node (lf 3178773) (lf 765702103586127908) (lf 3178773) (lf 3178773))) (node (node (lf 253963) (lf 1117009263874179096) (lf 253963) (lf 253963)) (node (lf 12148170899) (lf 119860190068826) (lf 12148170899) (lf 12148170899)) (node (lf 51683154083866) (lf 138001058709546) (lf 51683154083866) (lf 51683154083866)) (lf 3211625)) (node (node (lf 954862087519248516) (lf 85769021210652) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12953559221) (lf 1035947767908483158) (lf 12953559221) (lf 12953559221)) (node (lf 6912794663) (lf 999873891047030792) (lf 6912794663) (lf 6912794663)) (lf 126450682658823)) (node (node (lf 53330676293661) (lf 131948912394284) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111747289221) (lf 1103490769484300296) (lf 117111747289221) (lf 117111747289221)) (node (lf 2007269) (lf 909808493555613716) (lf 2007269) (lf 2007269)) (lf 13422878826))) (node (node (node (lf 9463472261) (lf 1026906483658555416) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131661) (lf 1008916280579457088) (lf 26941055131661) (lf 26941055131661)) (node (lf 1744981) (lf 138002265882650) (lf 1744981) (lf 1744981)) (node (lf 3211553) (lf 101166210678822) (lf 3211553) (lf 3211553))) (node (node (lf 1695919) (lf 1035953265466703896) (lf 1695919) (lf 1695919)) (node (lf 9002839869819446395028) (lf 8486457149184428113996) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123710025195727) (lf 1130525564072607792) (lf 123710025195727) (lf 123710025195727)) (lf 13422911512)) (node (node (lf 48930482233365) (lf 918833285130780716) (lf 48930482233365) (lf 48930482233365)) (node (lf 864796144299262110) (lf 136347495776342) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 58830449360938) (lf 828744804203675660) (lf 58830449360938) (lf 58830449360938)) (lf 1026919677798285323)) (node (node (lf 12013838499) (lf 8486421107193269551156) (lf 12013838499) (lf 12013838499)) (node (lf 8486430125394151096454) (lf 1130496974353940492) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8121139304) (lf 7969903248337021779988) (lf 8121139304) (lf 8121139304)) (lf 1008922874092453972))) (node (node (node (lf 1368199) (lf 1035926877187244056) (lf 1368199) (lf 1368199)) (node (lf 385063) (lf 8855419045659984740416) (lf 385063) (lf 385063)) (node (lf 48934106488855) (lf 138001997414432) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178801) (lf 999895881279586352) (lf 3178801) (lf 3178801))) (node (node (lf 96766755176584) (lf 85769020866588) (lf 96766755176584) (lf 96766755176584)) (node (lf 1107989974287270054) (lf 9150611993433217990732) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 15101313240) (lf 1103490773510832196) (lf 15101313240) (lf 15101313240)) (lf 126453166161944)) (node (node (lf 18143888236557) (lf 954875276826345516) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033746499) (lf 9150612004428334268512) (lf 5033746499) (lf 5033746499)) (node (lf 7584161841) (lf 7453223273088327909388) (lf 7584161841) (lf 7584161841)) (lf 102263910219834)) (node (node (lf 12148056197) (lf 1116991671688151092) (lf 12148056197) (lf 12148056197)) (node (lf 12175256454401242972170) (lf 1103473178103300116) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 974943) (lf 91262015504410) (lf 974943) (lf 974943)) (lf 136347495612423)))) (node (node (node (node (lf 548899) (lf 1035953267949748324) (lf 548899) (lf 548899)) (node (lf 11879637129) (lf 8855301948771138011194) (lf 11879637129) (lf 11879637129)) (node (lf 130305886822541) (lf 1130493676490096662) (lf 130305886822541) (lf 130305886822541)) (node (lf 3178765) (lf 108863999754272) (lf 3178765) (lf 3178765))) (node (node (lf 42334217805837) (lf 131954818023448) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174817457) (lf 1008922878186094676) (lf 16174817457) (lf 16174817457)) (node (lf 136904298930389) (lf 134702523793446) (lf 136904298930389) (lf 136904298930389)) (lf 3195211)) (node (node (lf 99516339626131) (lf 1117002669220626460) (lf 99516339626131) (lf 99516339626131)) (node (lf 34088820228122) (lf 9150593983432754987092) (lf 34088820228122) (lf 34088820228122)) (node (lf 1099008066820260036) (lf 101164196823048) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 85771235967004)) (node (node (lf 6375596059) (lf 119853881704492) (lf 6375596059) (lf 6375596059)) (node (lf 112713432342723) (lf 134699301470216) (lf 112713432342723) (lf 112713432342723)) (node (lf 2056439) (lf 8191029990041315360788) (lf 2056439) (lf 2056439)) (lf 1080969473014235200))) (node (node (node (lf 1597603) (lf 1117019160754192486) (lf 1597603) (lf 1597603)) (node (lf 58827831894059) (lf 8855419042361449857082) (lf 58827831894059) (lf 58827831894059)) (node (lf 1728595) (lf 134700241584150) (lf 1728595) (lf 1728595)) (node (lf 3326229) (lf 101166076461092) (lf 3326229) (lf 3326229))) (node (node (lf 1187975) (lf 126450683002904) (lf 1187975) (lf 1187975)) (node (lf 12550824099) (lf 1035951073020133472) (lf 12550824099) (lf 12550824099)) (node (lf 137453853434066) (lf 1130514568553513002) (lf 137453853434066) (lf 137453853434066)) (lf 3244399)) (node (node (lf 84023517438318590189256710) (lf 8855419025868775440412) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35738356244527) (lf 1026943867054456918) (lf 35738356244527) (lf 35738356244527)) (node (lf 1108012517094375590) (lf 6051198665889813790732) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 131948911886347)) (node (node (lf 87046201075363972919820304) (lf 9150422829054728552500) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8412670170696942895236) (lf 1130525561388253192) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 991351) (lf 828753600833699860) (lf 991351) (lf 991351)) (lf 981896878281670732))) (node (node (node (lf 10000375941) (lf 112155286667288) (lf 10000375941) (lf 10000375941)) (node (lf 26391299309580) (lf 9150503900445091135552) (lf 26391299309580) (lf 26391299309580)) (node (lf 46734747664404) (lf 137999715434528) (lf 46734747664404) (lf 46734747664404)) (node (lf 3227941) (lf 972878685991010346) (lf 3227941) (lf 3227941))) (node (node (lf 2214731789) (lf 126450951569432) (lf 2214731789) (lf 2214731789)) (node (lf 12416606375) (lf 1008918473160179788) (lf 12416606375) (lf 12416606375)) (node (lf 123160269373598) (lf 134703463465030) (lf 123160269373598) (lf 123160269373598)) (lf 9060401176)) (node (node (lf 396330512580509704) (lf 1116991671687872556) (lf 396330512580509704) (lf 396330512580509704)) (node (lf 4362584096) (lf 1008926170412744794) (lf 4362584096) (lf 4362584096)) (node (lf 131957302001868) (lf 765688905285713932) (lf 131957302001868) (lf 131957302001868)) (lf 98963160465419)) (node (node (lf 15235113123) (lf 8043735278220454035508) (lf 15235113123) (lf 15235113123)) (node (lf 110514274869385) (lf 1130507969470382092) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905708437688) (lf 747680004065984534) (lf 136905708437688) (lf 136905708437688)) (lf 116555346771979))) (node (node (node (lf 9739988966106397196292) (lf 102260353220632) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12819243183) (lf 1008911876761583680) (lf 12819243183) (lf 12819243183)) (node (lf 4353854988144777773078) (lf 16442523680) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 3326257) (lf 999906881764573252) (lf 3326257) (lf 3326257))) (node (node (lf 1812127763) (lf 8412526031313100505116) (lf 1812127763) (lf 1812127763)) (node (lf 1107989973884518550) (lf 1117004865827848268) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 7181475939) (lf 1130514570432561222) (lf 7181475939) (lf 7181475939)) (lf 131950724382744)) (node (node (lf 17594132414476) (lf 1026932871938015276) (lf 17594132414476) (lf 17594132414476)) (node (lf 13356277955) (lf 1080987063388291168) (lf 13356277955) (lf 13356277955)) (node (lf 16175169712) (lf 828755799320117260) (lf 16175169712) (lf 16175169712)) (lf 1026922978950807610)) (node (node (lf 1026919682161262724) (lf 8855419039062914973748) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 120410416455883) (lf 138001058529300) (lf 120410416455883) (lf 120410416455883)) (node (lf 3162371) (lf 104457765650458) (lf 3162371) (lf 3162371)) (lf 1026940571136852058)))) (node (node (node (node (lf 1204357) (lf 1080989262411497483) (lf 1204357) (lf 1204357)) (node (lf 12416491657) (lf 8486421110491804434490) (lf 12416491657) (lf 12416491657)) (node (lf 1062962225558880396) (lf 1130496975025029142) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3293453) (lf 891817184522125344) (lf 3293453) (lf 3293453))) (node (node (lf 112710479126669) (lf 1117004865827602456) (lf 112710479126669) (lf 112710479126669)) (node (lf 3959857203) (lf 119860189937750) (lf 3959857203) (lf 3959857203)) (node (lf 136354476007636) (lf 1103490771497566246) (lf 136354476007636) (lf 136354476007636)) (lf 3260753)) (node (node (lf 117108525670533) (lf 9150503880653881835548) (lf 117108525670533) (lf 117108525670533)) (node (lf 9224227824150620029098) (lf 1035944469642133588) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1099008066820014244) (lf 891813890416492552) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 102263909990444)) (node (node (lf 12819095703) (lf 1080987063388209196) (lf 12819095703) (lf 12819095703)) (node (lf 125908377182403) (lf 1103473177297993736) (lf 125908377182403) (lf 125908377182403)) (node (lf 2056419) (lf 101165002080276) (lf 2056419) (lf 2056419)) (lf 112163608911948))) (node (node (node (lf 1409359877) (lf 136348770959466) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532267569981440010) (lf 9150611983537613340730) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5704933395) (lf 137999715434522) (lf 5704933395) (lf 5704933395)) (node (lf 3293463) (lf 7453250308979743342630) (lf 3293463) (lf 3293463))) (node (node (lf 1302667) (lf 1008926169741606936) (lf 1302667) (lf 1302667)) (node (lf 3557179412) (lf 1080989268317175908) (lf 3557179412) (lf 3557179412)) (node (lf 1826911) (lf 134702523875376) (lf 1826911) (lf 1826911)) (lf 3187075)) (node (node (lf 86871553228934) (lf 9150593952646429409308) (lf 86871553228934) (lf 86871553228934)) (node (lf 4362592287) (lf 1117015860944044118) (lf 4362592287) (lf 4362592287)) (node (lf 66527500755045) (lf 828743704692031500) (lf 66527500755045) (lf 66527500755045)) (lf 136348770959404)) (node (node (lf 2885984291) (lf 954873084245606452) (lf 2885984291) (lf 2885984291)) (node (lf 56630687883331) (lf 1130484879725854732) (lf 56630687883331) (lf 56630687883331)) (node (lf 974935) (lf 7453277320681902964756) (lf 974935) (lf 974935)) (lf 112159515033676))) (node (node (node (lf 13221666949) (lf 126450682658840) (lf 13221666949) (lf 13221666949)) (node (lf 3288719403) (lf 1008911876090413120) (lf 3288719403) (lf 3288719403)) (node (lf 117112149942421) (lf 138000118136864) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260711) (lf 7305793452179133595690) (lf 3260711) (lf 3260711))) (node (node (lf 3288473609) (lf 136347495776280) (lf 3288473609) (lf 3288473609)) (node (lf 12416508055) (lf 981896876067078220) (lf 12416508055) (lf 12416508055)) (node (lf 1843297) (lf 138003608961118) (lf 1843297) (lf 1843297)) (lf 123151744958471)) (node (node (lf 50031738740763) (lf 1116994970222805036) (lf 50031738740763) (lf 50031738740763)) (node (lf 869299194305118384) (lf 9150612001129799385178) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 925799) (lf 909804095509053452) (lf 925799) (lf 925799)) (lf 1116991672695062580)) (node (node (lf 55528894275619) (lf 954862084163272756) (lf 55528894275619) (lf 55528894275619)) (node (lf 110514207752328) (lf 1130525561656688652) (lf 110514207752328) (lf 110514207752328)) (node (lf 2056411) (lf 828755799991205910) (lf 2056411) (lf 2056411)) (lf 1117009265149542484))) (node (node (node (lf 13490004101) (lf 1116994970222805016) (lf 13490004101) (lf 13490004101)) (node (lf 855780697969082534) (lf 1035933474525855808) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 66526426882133) (lf 1130496975964553252) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178821) (lf 999917876880851032) (lf 3178821) (lf 3178821))) (node (node (lf 12013723795) (lf 7084387479601361141788) (lf 12013723795) (lf 12013723795)) (node (lf 1581241) (lf 1026937269984608340) (lf 1581241) (lf 1581241)) (node (lf 15369789635) (lf 138001997692998) (lf 15369789635) (lf 15369789635)) (lf 810733704162213916)) (node (node (lf 10537304204) (lf 1117004865827602476) (lf 10537304204) (lf 10537304204)) (node (lf 13624729795) (lf 9150621013826612281444) (lf 13624729795) (lf 13624729795)) (node (lf 974947) (lf 882806691430170636) (lf 974947) (lf 974947)) (lf 102263910383674)) (node (node (lf 1324114368627269638) (lf 8855446060660679245876) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 927853687049044106) (lf 1103490770289606676) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 3227907) (lf 891806189405683738) (lf 3227907) (lf 3227907)) (lf 1080983766665396314))))) (node (node (node (node (node (lf 286725) (lf 123154362876000) (lf 286725) (lf 286725)) (node (lf 1892519) (lf 9150611980239078457396) (lf 1892519) (lf 1892519)) (node (lf 5167996997) (lf 134700107366420) (lf 5167996997) (lf 5167996997)) (node (lf 3350935) (lf 999917870841004058) (lf 3350935) (lf 3350935))) (node (node (lf 352267) (lf 112163608428568) (lf 352267) (lf 352267)) (node (lf 62126769446929) (lf 9150666030031676768320) (lf 62126769446929) (lf 62126769446929)) (node (lf 66526963769429) (lf 1130507971080994852) (lf 66526963769429) (lf 66526963769429)) (lf 3162439)) (node (node (lf 29139004497941) (lf 864776896133988380) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711688377) (lf 8265123246295321624660) (lf 16711688377) (lf 16711688377)) (node (lf 1876069) (lf 5460866824533992112136) (lf 1876069) (lf 1876069)) (lf 954848892238331932)) (node (node (lf 1302559) (lf 116555346772012) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 9150666050922397696102) (lf 1613893) (lf 1613893)) (node (lf 679987) (lf 8191327223218675843084) (lf 679987) (lf 679987)) (lf 109964048785472))) (node (node (node (lf 1335431) (lf 126450951569419) (lf 1335431) (lf 1335431)) (node (lf 101166211170440) (lf 1008908577555529786) (lf 101166211170440) (lf 101166211170440)) (node (lf 122059683872966) (lf 1130507970141470742) (lf 122059683872966) (lf 122059683872966)) (node (lf 3260687) (lf 828755800930730020) (lf 3260687) (lf 3260687))) (node (node (lf 918820095555379338) (lf 1035944469373550616) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1482931) (lf 131954818023510) (lf 1482931) (lf 1482931)) (node (lf 52232909840411) (lf 137999850209318) (lf 52232909840411) (lf 52232909840411)) (lf 3277145)) (node (node (lf 954862087519248530) (lf 9150539909450900865052) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12953559227) (lf 9150666041026793046100) (lf 12953559227) (lf 12953559227)) (node (lf 6913024071) (lf 7453376393276635529224) (lf 6913024071) (lf 6913024071)) (lf 9328836652)) (node (node (lf 35736342732825) (lf 126450951569452) (lf 35736342732825) (lf 35736342732825)) (node (lf 117111478853765) (lf 134702523547656) (lf 117111478853765) (lf 117111478853765)) (node (lf 1728691) (lf 792714901499150356) (lf 1728691) (lf 1728691)) (lf 123158725189728))) (node (node (node (lf 4630618117) (lf 918820090991050776) (lf 4630618117) (lf 4630618117)) (node (lf 102266058326154) (lf 1116994970223198266) (lf 102266058326154) (lf 102266058326154)) (node (lf 14698569923) (lf 138001460477978) (lf 14698569923) (lf 14698569923)) (node (lf 3277083) (lf 909828290939273254) (lf 3277083) (lf 3277083))) (node (node (lf 1695879) (lf 1035951066443415576) (lf 1695879) (lf 1695879)) (node (lf 103915996881045) (lf 131954818023530) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510338079) (lf 1130512369932877872) (lf 6510338079) (lf 6510338079)) (lf 102263909990424)) (node (node (lf 48930482233367) (lf 1080949679992946716) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953575583) (lf 1080990361923141718) (lf 12953575583) (lf 12953575583)) (node (lf 7181459531) (lf 7969660049559096819724) (lf 7181459531) (lf 7181459531)) (lf 981883684142137396)) (node (node (lf 6644129827) (lf 7822338320538517733428) (lf 6644129827) (lf 6644129827)) (node (lf 127007083520195) (lf 1130493675819008012) (lf 127007083520195) (lf 127007083520195)) (node (lf 2039929) (lf 999900282278887444) (lf 2039929) (lf 2039929)) (lf 116557561380948))) (node (node (node (lf 581639) (lf 98961818288152) (lf 581639) (lf 581639)) (node (lf 4228243499) (lf 8265123235300205346880) (lf 4228243499) (lf 4228243499)) (node (lf 1098997070629994644) (lf 138001460477984) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3244331) (lf 972878686393663536) (lf 3244331) (lf 3244331))) (node (node (lf 9731940489) (lf 981870486713892892) (lf 9731940489) (lf 9731940489)) (node (lf 16577454247) (lf 9150593979034708475980) (lf 16577454247) (lf 16577454247)) (node (lf 53332622901280) (lf 1130525565012131902) (lf 53332622901280) (lf 53332622901280)) (lf 125353654517784)) (node (node (lf 85232590957989897410068490) (lf 112163608428588) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1597507) (lf 1117012562409242714) (lf 1597507) (lf 1597507)) (node (lf 1648379043383132206) (lf 855760899175350284) (lf 1648379043383132206) (lf 1648379043383132206)) (lf 918836583665713159)) (node (node (lf 12148056227) (lf 1026919677798563892) (lf 12148056227) (lf 12148056227)) (node (lf 50032947060803) (lf 137998641659924) (lf 50032947060803) (lf 50032947060803)) (node (lf 2007229) (lf 101165136936982) (lf 2007229) (lf 2007229)) (lf 126450683002891)))) (node (node (node (node (lf 548875) (lf 1117015862219309152) (lf 548875) (lf 548875)) (node (lf 12416508069) (lf 9150666023434607001652) (lf 12416508069) (lf 12416508069)) (node (lf 42336164282380) (lf 134700240994326) (lf 42336164282380) (lf 42336164282380)) (node (lf 3260681) (lf 999890383049900064) (lf 3260681) (lf 3260681))) (node (node (lf 1663115) (lf 125357748158488) (lf 1663115) (lf 1663115)) (node (lf 12953460911) (lf 1080976074177642572) (lf 12953460911) (lf 12953460911)) (node (lf 12691792317210438565912) (lf 137999715991588) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3293511)) (node (node (lf 83417800140907063963435012) (lf 864776897476165660) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 32439015923739) (lf 8486511196778003169364) (lf 32439015923739) (lf 32439015923739)) (node (lf 55531914428452) (lf 8191029983444245594120) (lf 55531914428452) (lf 55531914428452)) (lf 1026906486276390940)) (node (node (lf 6375612447) (lf 7114244140) (lf 6375612447) (lf 6375612447)) (node (lf 11953868503918561476612) (lf 1103464381204840456) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 2007267) (lf 6493929535256949604372) (lf 2007267) (lf 2007267)) (lf 1026926277485690944))) (node (node (node (lf 1597579) (lf 1080990363735162982) (lf 1597579) (lf 1597579)) (node (lf 32438747504683) (lf 8265123232001670463546) (lf 32438747504683) (lf 32438747504683)) (node (lf 1513271053890715664) (lf 1130514567211335702) (lf 1513271053890715664) (lf 1513271053890715664)) (node (lf 3195157) (lf 792723701350400036) (lf 3195157) (lf 3195157))) (node (node (lf 385055) (lf 119852807929880) (lf 385055) (lf 385055)) (node (lf 1532083) (lf 1080983770759037018) (lf 1532083) (lf 1532083)) (node (lf 51683154018330) (lf 1130507971483648042) (lf 51683154018330) (lf 51683154018330)) (lf 3228009)) (node (node (lf 1237015) (lf 1080949679992782876) (lf 1237015) (lf 1237015)) (node (lf 12953559197) (lf 119853881704534) (lf 12953559197) (lf 12953559197)) (node (lf 135255434215622) (lf 5534689831825006821388) (lf 135255434215622) (lf 135255434215622)) (lf 126453166161964)) (node (node (lf 53330676293657) (lf 136347495776300) (lf 53330676293657) (lf 53330676293657)) (node (lf 125908377182341) (lf 1130512367248523272) (lf 125908377182341) (lf 125908377182341)) (node (lf 2007253) (lf 999880487445200916) (lf 2007253) (lf 2007253)) (lf 13422641163))) (node (node (node (lf 10000343173) (lf 85769020735512) (lf 10000343173) (lf 10000343173)) (node (lf 24741897609229) (lf 1035937878343729216) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972254741) (lf 138003608223770) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244321) (lf 828759099868315690) (lf 3244321) (lf 3244321))) (node (node (lf 7600842271574581133446) (lf 125351439925272) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9002857884217955877012) (lf 954875278302806092) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123710025195679) (lf 134701986414640) (lf 123710025195679) (lf 123710025195679)) (lf 112159514787864)) (node (node (lf 48929945329673) (lf 954862082686615596) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581121) (lf 1117024657037197398) (lf 1581121) (lf 1581121)) (node (lf 16175177957) (lf 76967961640972) (lf 16175177957) (lf 16175177957)) (lf 1026919680415924276)) (node (node (lf 15235063971) (lf 918833287144243252) (lf 15235063971) (lf 15235063971)) (node (lf 1035941177416278150) (lf 1103478675124649996) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 8121139288) (lf 8191327227616722354196) (lf 8121139288) (lf 8121139288)) (lf 1026937272601968724))) (node (node (node (lf 1630343) (lf 98963160465432) (lf 1630343) (lf 1630343)) (node (lf 516143) (lf 9150566950839874437184) (lf 516143) (lf 516143)) (node (lf 47834326425623) (lf 138002265882656) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211569) (lf 972881985465417790) (lf 3211569) (lf 3211569))) (node (node (lf 1204243) (lf 1080949679992438812) (lf 1204243) (lf 1204243)) (node (lf 1107989974287270038) (lf 1035940071595622476) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1843416) (lf 1130512371275055172) (lf 1843416) (lf 1843416)) (lf 7113736203)) (node (node (lf 15944730714125) (lf 112155958018092) (lf 15944730714125) (lf 15944730714125)) (node (lf 5570617411) (lf 1035951066711900256) (lf 5570617411) (lf 5570617411)) (node (lf 925745) (lf 8191093036038052151308) (lf 925745) (lf 925745)) (lf 981886979388424199)) (node (node (lf 15369412773) (lf 8265123228703135580212) (lf 15369412773) (lf 15369412773)) (node (lf 12175328511995280900106) (lf 1130496974890811412) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 974911) (lf 93461307195418) (lf 974911) (lf 974911)) (lf 136348502523990)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125351439925259) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416508041) (lf 9150449853951027707962) (lf 12416508041) (lf 12416508041)) (node (lf 129756131049668) (lf 1103473178237517846) (lf 129756131049668) (lf 129756131049668)) (node (lf 3195149) (lf 118759604551712) (lf 3195149) (lf 3195149))) (node (node (lf 80999653353768227677749252) (lf 136352864600088) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16174686353) (lf 1026937276695609428) (lf 16174686353) (lf 16174686353)) (node (lf 136903762026697) (lf 138001058676774) (lf 136903762026697) (lf 136903762026697)) (lf 3178833)) (node (node (lf 117108525670547) (lf 8412634117704157593628) (lf 117108525670547) (lf 117108525670547)) (node (lf 32438948806682) (lf 1026937270387376212) (lf 32438948806682) (lf 32438948806682)) (node (lf 1099008066820260004) (lf 999873890375434248) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 1080949681804935196)) (node (node (lf 4228112407) (lf 1080983764853276716) (lf 4228112407) (lf 4228112407)) (node (lf 117111478853827) (lf 137997836353544) (lf 117111478853827) (lf 117111478853827)) (node (lf 2023651) (lf 81366008152084) (lf 2023651) (lf 2023651)) (lf 1116998269764829248))) (node (node (node (lf 7158066364012550996100) (lf 131948912394247) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90067113590792198824411146) (lf 9150566947541339553850) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5839167571) (lf 137998776467478) (lf 5839167571) (lf 5839167571)) (node (lf 3162391) (lf 7305793448880598712356) (lf 3162391) (lf 3162391))) (node (node (lf 1302673) (lf 7114244120) (lf 1302673) (lf 1302673)) (node (lf 12550824083) (lf 123158724952160) (lf 12550824083) (lf 12550824083)) (node (lf 137453853434058) (lf 1130525563669954602) (lf 137453853434058) (lf 137453853434058)) (lf 3285391)) (node (node (lf 10256777031044749778950) (lf 9150566931048665137180) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 35738356244511) (lf 1035951066443415638) (lf 35738356244511) (lf 35738356244511)) (node (lf 135255433986214) (lf 6124985642184786214924) (lf 135255433986214) (lf 135255433986214)) (lf 131950724382764)) (node (node (lf 87046201075363972919787536) (lf 864790091615698996) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8412670172895966150788) (lf 134699302060040) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8121147495) (lf 828755799856988180) (lf 8121147495) (lf 8121147495)) (lf 1008918476045942860))) (node (node (node (lf 11074117765) (lf 116553870049304) (lf 11074117765) (lf 11074117765)) (node (lf 24741830492172) (lf 954868681233039424) (lf 24741830492172) (lf 24741830492172)) (node (lf 48384216432660) (lf 134701314785312) (lf 48384216432660) (lf 48384216432660)) (node (lf 3162407) (lf 999900283755282474) (lf 3162407) (lf 3162407))) (node (node (lf 3288473613) (lf 1080990361923141656) (lf 3288473613) (lf 3288473613)) (node (lf 12819308711) (lf 1026932871938097228) (lf 12819308711) (lf 12819308711)) (node (lf 1008928926708908190) (lf 138001998348358) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 5771558923)) (node (node (lf 32437539397651) (lf 864793387331960876) (lf 32437539397651) (lf 32437539397651)) (node (lf 4362469408) (lf 8855446081551400173658) (lf 4362469408) (lf 4362469408)) (node (lf 7584178279) (lf 101164465209356) (lf 7584178279) (lf 7584178279)) (lf 98965375500340)) (node (node (lf 8338730055520019054755) (lf 8265096207105371308084) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119310502125705) (lf 1130512367516958732) (lf 119310502125705) (lf 119310502125705)) (node (lf 1121531563521802424) (lf 101165136347158) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 116557561544788))) (node (node (node (lf 1188959098322862084) (lf 1008908577555300376) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11745452199) (lf 9150593972437638709312) (lf 11745452199) (lf 11745452199)) (node (lf 4353854987594686316566) (lf 16845176864) (lf 4353854987594686316566) (lf 4353854987594686316566)) (node (lf 3244351) (lf 107764488405060) (lf 3244351) (lf 3244351))) (node (node (lf 10134659219) (lf 810733701947621404) (lf 10134659219) (lf 10134659219)) (node (lf 12953526453) (lf 9150666036628746534988) (lf 12953526453) (lf 12953526453)) (node (lf 6778806307) (lf 1103500669249847366) (lf 6778806307) (lf 6778806307)) (lf 136348502523928)) (node (node (lf 15944663597068) (lf 1035940071326973996) (lf 15944663597068) (lf 15944663597068)) (node (lf 13624713411) (lf 1117015860944126048) (lf 13624713411) (lf 13624713411)) (node (lf 16175169712) (lf 7453250294686092181516) (lf 16175169712) (lf 16175169712)) (lf 1035930175722176523)) (node (node (lf 1324083581831888902) (lf 9150566944242804670516) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 120410282221763) (lf 1103486372243030036) (lf 120410282221763) (lf 120410282221763)) (node (lf 3187075) (lf 111055640723482) (lf 3187075) (lf 3187075)) (lf 1035947767908483083)))) (node (node (node (node (lf 1335429) (lf 1080989264223535204) (lf 1335429) (lf 1335429)) (node (lf 12416589961) (lf 918836585679126586) (lf 12416589961) (lf 12416589961)) (node (lf 129756131000460) (lf 1103478675795738646) (lf 129756131000460) (lf 129756131000460)) (node (lf 3326221) (lf 999907975236206624) (lf 3326221) (lf 3326221))) (node (node (lf 112710479093893) (lf 116554004594712) (lf 112710479093893) (lf 112710479093893)) (node (lf 3557187619) (lf 123158724870230) (lf 3557187619) (lf 3557187619)) (node (lf 136354006204616) (lf 1130512369261789222) (lf 136354006204616) (lf 136354006204616)) (lf 3293521)) (node (node (lf 117110136348821) (lf 8412670146501176623132) (lf 117110136348821) (lf 117110136348821)) (node (lf 1126004373065261234) (lf 8855473099850629562452) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1892455) (lf 972878683709308936) (lf 1892455) (lf 1892455)) (lf 105562444922924)) (node (node (lf 14966579351) (lf 1117015860944044076) (lf 14966579351) (lf 14966579351)) (node (lf 117111747322053) (lf 1130494775062216712) (lf 117111747322053) (lf 117111747322053)) (node (lf 2056403) (lf 855765297221812244) (lf 2056403) (lf 2056403)) (lf 13422878806))) (node (node (node (lf 2483101701) (lf 1117024658043895920) (lf 2483101701) (lf 2483101701)) (node (lf 102816082649251) (lf 1035930175990972474) (lf 102816082649251) (lf 102816082649251)) (node (lf 6107619411) (lf 137999849668634) (lf 6107619411) (lf 6107619411)) (node (lf 3326231) (lf 828759099599880230) (lf 3326231) (lf 3326231))) (node (node (lf 1433739) (lf 119853881704472) (lf 1433739) (lf 1433739)) (node (lf 29140413874196) (lf 1117018065336205412) (lf 29140413874196) (lf 29140413874196)) (node (lf 53332690034775) (lf 138001058758704) (lf 53332690034775) (lf 53332690034775)) (lf 3219847)) (node (node (lf 18143619768341) (lf 1026906484061798428) (lf 18143619768341) (lf 18143619768341)) (node (lf 4228341791) (lf 125351439925334) (lf 4228341791) (lf 4228341791)) (node (lf 66528037642343) (lf 7010429357724455305228) (lf 66528037642343) (lf 66528037642343)) (lf 837768496066019380)) (node (node (lf 3422855203) (lf 109963243077684) (lf 3422855203) (lf 3422855203)) (node (lf 1468220762288046086) (lf 1130485979237498892) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 7986798679) (lf 855785094202769428) (lf 7986798679) (lf 7986798679)) (lf 1080976068271767563))) (node (node (node (lf 13221798021) (lf 7113900056) (lf 13221798021) (lf 13221798021)) (node (lf 3288719399) (lf 1035933474257289280) (lf 3288719399) (lf 3288719399)) (node (lf 119311307415701) (lf 134701985955872) (lf 119311307415701) (lf 119311307415701)) (node (lf 3309863) (lf 7969876238833885413418) (lf 3309863) (lf 3309863))) (node (node (lf 139273) (lf 1117024657037197336) (lf 139273) (lf 139273)) (node (lf 16577405095) (lf 9150566957436944203852) (lf 16577405095) (lf 16577405095)) (node (lf 6510338137) (lf 16443179112) (lf 6510338137) (lf 6510338137)) (lf 123154362794008)) (node (node (lf 50031738707987) (lf 109964048203820) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115624304824) (lf 1035947768177016922) (lf 106115624304824) (lf 106115624304824)) (node (lf 7584145455) (lf 738667307118886924) (lf 7584145455) (lf 7584145455)) (lf 1116991671687872523)) (node (node (lf 55528894341157) (lf 8855392017465150701620) (lf 55528894341157) (lf 55528894341157)) (node (lf 972888033719779464) (lf 1103464382010146836) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2056379) (lf 828759098526138390) (lf 2056379) (lf 2056379)) (lf 119855827861590))) (node (node (node (lf 13490069641) (lf 105558888153112) (lf 13490069641) (lf 13490069641)) (node (lf 1450033) (lf 8855473088855513284672) (lf 1450033) (lf 1450033)) (node (lf 48934106603545) (lf 1103478676735262756) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195205) (lf 118759604682840) (lf 3195205) (lf 3195205))) (node (node (lf 14161207443) (lf 7527109337371195686940) (lf 14161207443) (lf 14161207443)) (node (lf 16711688377) (lf 1035944469373567060) (lf 16711688377) (lf 16711688377)) (node (lf 15369789603) (lf 1130525565817438282) (lf 15369789603) (lf 15369789603)) (lf 837755301926486044)) (node (node (lf 12617752724) (lf 116554004594732) (lf 12617752724) (lf 12617752724)) (node (lf 14161600707) (lf 1117018059967381604) (lf 14161600707) (lf 14161600707)) (node (lf 974931) (lf 909828289194442764) (lf 974931) (lf 974931)) (lf 1080966174479351866)) (node (node (lf 10847144907794593103878) (lf 9150593965840568942644) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 981897982156300426) (lf 1130512368053829652) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 3252619) (lf 909820588183601178) (lf 3252619) (lf 3252619)) (lf 1117012563415990362))))))
set_option maxRecDepth 524288 in
private def p28470 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14b46598ebb196a00542b183f29e03015c0504837997e098c5cd85dd1e023aec41b8f0d1922310465a808901ca01940ce8f791ee53e0605886250bfe196c0fe4837833a3c0465f8b9b106d3d46043806503863d4411c86591efb1afc33248378ade3de41318f7d0a96159c35a85ff0cb620dc6518f7f80ca3d4241bc5e10aea177441b8b651ea2129c61f4f7d810e3de42ee8ebb04c631346508cff00ca3d440ca865b0bfe18947bdc0e501613de62128bd29eef177c7ab8b829eeb269c2ac8f4a9ed301640524f65811601340504f5f8bbe156451f4f3d8bc6013402781829e032e6c7b185950b3a14e465f82630bc2177c2ee8f011e1a308479e8bcd01ae15dc2b78b6114823d7c16c8f688d0f00ec302807703f2182400a85f70d0e0f0279ecb9b197e03947b246078d2202c4303862a8c0b195c32f85f70c0a18243478f3c9ee707f465b865b032a3dc62ff8f6f8c4a02c27b6c0e504c6177c2ee8c21188232cc5d0856f16c229040ae8f5d8162188431285f70bfe18243458f3d9e7a01da780cb9b197e3d747b28f009ed71aec3454f6984f232b27afc19d0bbe0d341a7828d0cda17dc3108657016207f47af4f018116177c16c8f0119593d9e32f86ab0d1d3d967b185950b3a14e42f085771ec13d8e0328067193d3d8604382630bbe17742b78b8316c22904118828b0cda17dc310865701623d447afc15d187d3d760728cbe9eb706e41244f5985b233727a8c1c303f132fe5cd8cbf1ea2324c65581c304da01942f085df0b3a16542ba853119a2148c0fc865b0bfe1ad42b589a90ace3d5e1188a409eab038c6304f538b4216541784f518116177c7804f4f80ca177c0fb8eff03723b1c6554cbf973632fa7a6c0cf005604f27a4c0f702793cc62a5836d094e0fca65fcc931e1a32ac0e1826d00ca07dc32d85ff0c4a2f4404180d90162310c0ca8ccd00ca020c136865b0bfe189406c80b1030e19642fd869517a6108c2128cc9198e152c204836d07dd2f4e2ee84da9737177c13d8b9b1e923cc40c3834d05fa081c65f8bd3049a17842bb856f1e9726a42b189ac9e633d245cd82d705ca32fc134808717a6093406b8c2500c602c431085f70cda3cc27a4cf0d1e5d3cd607a8c409deb01cc00281328cdf1afc3374b9b9736083c5cd827b01163cac77a8187033a08446128cbf18423cd27a0cf4101613d1e35d863894ff2a0c2b18a7e9e8b17842ba4f438c721aec3124f359752018c13180dd18ca311479a814501ea3d063138eaf02653bd613d85e30bbe3bd2339c6050ce53cfe0c8819518653cf600483c09e67152c6174c21810a021c6204b9b84f6022c79585df17360d341a782d705ca30846568c25197e31141348191010a018c0728efc990b31040c88c1c984332fc642824b1959305635e8636973709ec0458f2b016e061c0d0819d1e5e021c1348c211902305461e8c55191603845f58f17028a321410b8b9a97d7022c0b4816b014201545f54c2184f6022c7958f2f04d2021c0ce81871e6631846108f3b1e7a2e9278bc0631e2d3cf610b8cbe9e77018c01f80db028a3ce60398ef981623be43044f3384f6022c7958f2f033a061c12582d701ca3cca79bc47102713cce13480871e6619b42fb86211e6b309403180b09e6709a4798c56f05153cbe16b8cac9e5b1adc3234f2b8bbe3a5a75aceb505113ca605886250bfe196c77f4f2784be0194783cf0701613c4678886569e4b06440994f238d7a195a790c6bf0c853c7e21184da9e3b1af43434f1b8d7e188a78cc64b03653c1e78386289e2f03d405886210c4618942fb85fb0bfe192c32186390366058c25f81349e2b04cc0398f138c6e3c4635e86089e1f1934317c6bf0c5d3c362ef8f0b811a3c02784c0cd09b53c1e0fb8f058c0a197a781c65f016218143144f0184f2091277fc1c303ed3bf61448efb816219b477cc6bd0c413bde02a80a09deb0d941a64ef3840e14c2778c42509b53bbe2da85cc9ddb0a542bd4eeb8b5e0e7c23045d38b56125c2e94ee98352139a773c15b02e53b962da85f29db716c476d4ee384fe0d4a770c4810b9d3b7e21b84529dbb170c2d582ff0ba93b6e15382ca9db306841a680cd09b10c1e2e183069daf16ac2ea4ed5835e139a769c1cf006d3b460d783548baf06b41aa43078b560c1c2eb4ecf8b56174a766c5df063e0c8415a82429d9700c401985049d9302740c04ec784f20902762c27704853b0e2a983ab082d3b0600e8033076507360e681cb06453afe18f8323011a072c13c82429d7b072c1204ea186fa3a8275dc08f08420df42014eb98b620c0c19682c89d6f03dc0914aeb95d63adc29d854115e53ade57b853d15e12bae5768aeb0a7e2ba275ac6571d671af433643238bbe0c8a758c0b70176134a1e5c06f07953abe35b863a9d5b0ca415482c89d5703040638036839f07340e785a89d5301bc21083ca9b9f03ec2254dcb9b9e36542368dca8bb317042ec4ea781ee04922edc4990bb53a962d585da9d471af434b4ea1811e10841fd4e9f9762129c5da44d58b6207bc28e44d189aa032c2684e9d83e607ac01b4e9b865e17aa74cc3e909553a5e0e882409d2b0fa42584e938b723a4624285ce9d1f3a3c589847d16753a3e240848716053a362218445006d3a2e2e7858105753a2625f8e87887e12aa525ca4b09022932742c28504a5) (ReplayFast.packedGroup 6 0x188c0584ea3816210c475186209e9732ac1868cc09e8f023451d4f3b811a091a79bc5fb03613cd618681609e5717dc30c4f2781ea04ca11bc30d046d3c0621f84bf09593bde13a834c9d67021c11b4e9f86720d4a51dc5df1475321e03080db031606c40998c519e8e193a334c6b70cd130f6350867b0c3d19ae335861d8d56187253cc08b01d23c0251dc1d104ee0922301c66b002e1aac30149b38be230ca4d6c4390916114a4b1c6290161256e14e82bc90f3092465746638cc63acc14445d5853a0c5a117c8790baa08bc62385e30bbe256c19c896305fa0d724d3c5a10b2a0bd243cc5d5190a310a42fc35b1889175611788790b1a165442f835b052a3c344d68c411366081c2ea8c51134e14fc4d749b3987e09942ae8f5090bf08bc43c8c3b19fa16842ca85df069a067460689b305e2087c5c9814510bd26ce2ef8cfd069a06746068187017a30ec10682151e5630f45c98c41184209a479d4879988e21e42c685a10b3a16542f0833912c60a5417e89ad05da08341038c510a2e269c29d89a290f3177c4ad422f90f208bc2c6859d0bc2177c6228219187a145c51d81df05f226ca4dbc20d05d921e6621822f10f2177c2f18f45148a0a141b08a1290f3177c7868c41188a0b6477b8879187630340a28b928caf16f426185f2854b334c1078213190e092c66042a38372091a117c2a5045e0c5c15185dd0bbe31040468247048a00d40e880cd04b609c42018c3f1886313403281f70112197c355862901ca0cfc058422f845e0ce44db8c451dee083c10c8b93187e3144621806101ba3bfc32b86bd0cda15c414649b7987a31142c6859d0bc2145c17e82f9136e077c53c42a586260c54152822f1d3e2e4c6228ef7843e0874621824b18793a7e6238061010e177c67e8e9f069a061c0ce8c0d1876036c0a28f408c4f189c0584e9f85fa311267ec2750a5532fe620854b189932c674f8b92994f018c65b8cb31e6a066479b4c8f81ce3d925f3c0b7017a3bda5f1cbe717c62ef40b58bc097c705c40b68be297cf2f9c61d816f1785321613f852a98fb3e4c6068189182131e662e8189188131de0588f1b0cc930de35e86628bff17fc7c38bcc9707177465a8ebb196507fe0e1852d03fd183635d865a8bff09441268c7c8bf7193c2fbc6bb0c1904e603180b11e8604e2295cb9b0bba16742ca8cbf0a5631dc2fb8ca11832039475d8539193e3d4c5c18c9118b2021c03182630bc2062c2ba8ca70ada14847bb8efa8bef14ac5cd85a10b2a0bc42fd8c770a5632fc5cd85e10b3a16542ff821d0aea14c42fb8c2f176234042b6852311ae051463745f7843a177475d8f830bee3dd253ec29d057517de2ee8ebb1f062e0c07282630bee15b47af8231197517de4168f77174230742fb8c5c8bff17ec63b8cbf173617842ce85950aea14c42ff8c89191e2e0c2b6852318fa3ddc7ba45ff8b3a16342f08517044a29f42ff8b83186e15b42ab8cbb04963dd261bc08f1e96092c1288cb3179a32ec29680e7009a2dec0528509082232c25c1c08f0bbe177413c8249006a100c06582fd069917fe41b85ff1ee929f62ee8ebb1a0217fc2b68f4a8d6b0f5404045ff84963c3465a45fb8a5632fc5cd85fb186e30622fdcb9b197e31dc2ca85dd0b3a1ad475d85390bf617842ba8c788bf72e6c2ca859d0bba32fc63b8f890a5617fc03186b51d7614e4043826303863bfc32c85fb0cca08e42f085751f2e3e341428cfd0a5a2e0a35ac5e10b3a165465085750a623e3468045ff8bbe3e542ff8cb51942023413c8249069a06e4637818701c231340428f268bff018c13185dd0b3a165475d85391f2209e46488cb30a5a29f441381fd190a196c2ff86250d6a02c414385669f23177475d808f0bbe0d3406581a1080600d41248f9119213e562ef85dd185e3074047827904920d3401a80cb08053e262958b9b1f113e466598cb70a5a11c45a24f8985fa3d4a63cc5dd1942329c75d856d193e14845c14c77997e2e6c63c8f890a963e440708c769f233e242a58f9118f2022465f8b9b1f2a062c63b4f9794fa157453f4c778bc216742ca85750a623e3463b4f9583863c9a7c4cf911f1231e40328089197e098c78680e518ba062c05886250bfe196c2fb8ba1043a32ec63e8523037607e22fbc065031602c431285ff0cb618842fb8609028a01cc0038cbb0a4607e27c9c18b032230ea7c8cc79011214ac65f8b9b0bbe3e4460e808d04f209240dc8c1101c230340c48f269f23152c61b4f8f8cca19bc1454c378bc216742ca85750a6230dc7c6c56d0a462e0a7c4cb9b0a563d4a7c3c24b178d31e65cd8c97173631645cd8cbf0a563c34648854b1832018c04482630bc203840c58575194e15b477d824b18f208745cf814511b514ae786852a906f32842968cf48a5720dc5cd852b1f0e3e246504f8b8d7e185a77dcefb05153e265cd85dd1d76327c2908ca69f0f20dc29585dd0a463e0c75d8d009f0714b42918cfc9ee7177461f8c4d0a5a3aec625452b906e2e6c2958c3f0a463142295cf73033a20dc5cd83330a56152c7c18ca31ef2327c7c2c5290be514ae41b83330a5617cc41b8f730a963e0e2f085dd094e15742ba8b649ee706746108837197e098c5cd85dd19223104032852d19663aec7bc80e5196a32dc0ca84a70162188c31285fb0bfe1a5432d81f70bba)) (q (ReplayFast.packedGroup 6 0x17c467c8ebb1f2518ee0b48157033a18ec518cc7302d605b46028be717b918ee2f881c78bba338c6738ebb094e33920d1cb83094e32da0abc3731e8e30840c3806102ae310462482690161055e2ee81570bbe068c51983bb0b3a16542b1852f1461068e0ab8f31038e061c62a81a30342197c7cd8c2683473cc41b98f471842061c03081a3016209a431d80f518393156798815918aa068431d8fc482af055c79881c706e63d1c610818700c23e347ae80b11f6e17747e34f5d9e62071c1b98f471842061c31186bf0c86058c07a8f5d184d3e360ab8f31038e0dcc7a38c21030e01840af8f8d016218ec7dbc1a11f5f09a4657463b86e63d1c0c380cb017a01842ee826918ba307465b8471094e2f1c65a863b08061adc1b3868d077d3e360e381870bba188435e864b034612f40d08c298cbe3ebc0a28f8c8347189435d86391e620dcc0c3806103460b5c6328fb11e62032c05e85dd1866129c61784031f6e0ddc6144f31838e0dcc7a38c21030e0184097819d1f5e32bc13480b10c461afc34a8fc91e6233927e4c3731e8e30840c38061038e32bc13480b1019602f42ee8ce188063edc1bb8ce082af056c0ab8c55034231540ce83731e8e17747e28fc784d2307465b84710aca2cba7e2cc55033a0dcc16b8f471842061c03080b10c4a1aec31c8c65184a2f1c2388cdc98ab05a40e38c6702d605b45fc8be717a9071e1b98f471842061c030826f0162071c62449b3984231540b380f5136531561868fb29893032c05e85dd1f86100c7db83771891071e1b98f471842061c030826f0162189435d8639038e3ef25f7c40507fd2fae62e816b17dd071e18681c6977f2f9c5df4bc780c2051409a41c786e63d1c610818700c209bc05886230d7e190c31086bd0c12071c05b820d00ee001401d803f02c231545f58bc69f7301847dc4fc386e63d1c7e0ccbf045d3efe2a583f29f770dcc7a38c41030e01847dd4fbd98ba31040c380610be232dc7ddc19f1f6230727dcc0b11f6f188435e860900c2010403b4f9b828a3e6a7dac4e31d453e0e16b8cdc9ebb0b5c6124cd18bee1a6a0e3c373038e33445cd8cc099a30dcc7a381c71956099c621830d1842061c03085dd0bbe02c431186bf0cca33446638ebb1992152c51981c5847a17bc25481c487d7099c1868013002a059c1f5823c99a30dcc7a38c21038e32ac133818700c202c431286bb0d16032c05e85dd19a214841e0836706da3e0a152c0611eb9071e15283731736319c0e383731e8e2e6c7d582a51842061c03085e30bbe02c43128c3b18ba0d8435d830d14261a2c2a58fb4838f01841b982a517363d1c7d58c671842061c0e38c5d0a9602c431286bb0d163ed606580bd00c217742b18c6f1d76100c63683670781071e610822f038e31727d9c5f1196d071e0c3830d18ee071a7a2c6bf1ea5071e2f085df04760a142ba8a44838b071c0e28588854b15bc2f183731e8a2e6c1b08f470bba177c7d982a514da28545418231188232bc2f8815f02b632dc0cf8c1d190f051464342a59e8e0d441528cae9f670dcc7a38b9b1f560dcc7a38c21030e018477d4fb1828a3c9a7d7cce7033e309a7d6c6210161255e1a8830d12ad3eae7ca8261195d18de1228cae86e70dcc0ce863710f309b41378c988c6f037c1b9819d0c6e21e46518ce7189e3eac65b830d1f5632dc0e18c4f010a061c06580bd00c2177405886230c4a1afc35d86650d1608f42a58cff1d76100c67c83670bd93eae6278085030e032405e80610bbe09240e58fa999163c0e01f8ef58162188435e8ef490f3037c1b9819d1e0621e47d2c5f1193121e67d2819d0be221e27d2c1871e0f01840428f069e070dcc0ce85f1188d3bd630480768bdb14b41e04371861e17b41b846298bba177c3148c669823152c519462998de0c342a584a714650dce31480bd0bbe03241b982451839269e78181f886e718a460c82650c6e30cc6068085030e01842ee85df134e30bc253854b146617b41878c1101b602c431186bf0d2a0fcc1b8c37106e616224d3cc0d010a061c06580bd00c2177475d8403185a0d9c29683c10d161aec31280b101b6304231bc19f0342269a314c6370c5230ea32fc1a118cd18a609785a10b2a0bd47d286370c5209947868c5c8c53018404281871dea197c355862901be02c27d3c33305e9187604b861d0cbd3e9631b8c589f3b01847ce4fa384d618f27d0c30d06813e6e07a80851f36058243cc0c9017a177c0dc81c310f13e7e06d807980c201e27cdc5dd0c861afc3268f8d8366326e26e84d08c6f05140c3806119363e3461f8f270c6e1af43048f9a9f3b00fc0394f9b81b602dc05e806100e600e401d80a117913e660a280db04be18f264dcc9b1f1b051406d818704da18f264dc5e3030205a40a280db025e061c06580bd00c2177461f808501ea3c9c31b86390d7a1aec304864502c63e6465083ff08223e3464d4f998b4216542538ca303420bd27cbc0611e713e56133825d19813e4e2a58cfe9f2301847c6c04100e93d6e1a8828c9e2b138c2184ef5819202f42ef8eff03ee3d6c62e463d80c218f4355865f03ee00440038f148c7b0184308863d1de919e635b86789e37005c0588f1b0bf13af60468ebc9f1303dc7c3c06b033e04f27c1c40319911a0635d86808d2319ec3484f7781163dd62ef82449ea7) (ReplayFast.packedGroup 6 0x714042819300c202c431286bb0d16188435e86091e2e30a45ff4f1780c2002403b41c5861a099c04281c49e1313742184c9b8bba326c2154a2982b228a42ee81571e3d28a6137819302b202140ab80610bba02c431286bb0d1628a47a38cb518923c5a5e9c15717a531267a38c49180928a60ac8a291e653bc67788cf486e73c241b94f3580c23cc2799c26f010a064c03080b10c4a1aec34581570bba32d46488bf91e2f3bc46594bf98a5a3012514c08d02ae17742ef84db019a0912152c26104d6324a0acc5dd02b228a475d8cf9054a037c51d8ce717f23c5c134808500c2070c798c52d134d28ee06f808503260c342ee8ebb19f209a403080b10c421af431286bb0d16188c35f86650d2e28ec5ff85211a0928ee134808f0bba0d9c00a8401047a10142ac842c854b05642ee8a291d7633e40478085196e28ec651826d0a5a037c7868ce70326177475d82a519f128a606f8a289e5314b451f4be784e23dda514c15919fe28a45f38ce69e2f3e0c6514be782b214ac5dfc1570bbe09d45f3834c945305640428061032609bc05886230d7e19945148f47177e32da514c159010a064c030826f0162188c35f8665194628a465b854b061a070c11e4a2982b2328c042819300c217b22a3c5470b1117b6046826f048f02c431286bb0cb6177c12381b903ed071e04685df034709c4122415981be068c0ac85ed0be209a40ca808500c202c431086250d7a1aec34b868b1e2e2e6c51481c69e2f02140ca81a302b217b42f8826900c202c431286bb0d16188435e869704e63c5a293c5290a4e16222f6c0df02b23ca42f8808f0bba0334201836704b6065404280610162189435d868b19fa01840e385ed19313ca606f81a30be217740ac8ebb1e523cc4042819504d2018405886250d76196c0ff852b19313cc62958ce29e5302140ca81a30be209a403080b10c4a1aec34586210d7a1a5c0ac8f178bba3aec0ab85df14523406671834d06b6335a65dc1570bbe322664c8d0106993076074841e9453018404785dd099213041df842b06ce101420041a3832a02140ab85df0be232247a381a3195e09ec1a680df05ca0d3c60e8c5d01ea11c4643813902b615945144c898be206540428c891976096c13c8271038e3264660852d1e0703741524cbb991232ec0ac4d0186b6325a65dc08f1ee9329e2ac855d1ebe056c4a14c898be217740ac8ebb032a02140308c91195e09b406f8f710c72329c60e82d9195931562968f809893148465d4c338a5a0a92614c5211a01056625381590be233f46724159894e037c0ca808500c2056465a82690162189435d86390cb630a42f88ce505ca08ec7d88c6e985309a46148ca082b301842ef808d1476092465081cb04da0562616c2d719b130a60308efe984f06246394c0580c20db41e04bff80c20f025fccf591e7d2f9e1ad8cdc946301842ef8a3b0492328c0e5826b1f51255e05886210d7a1a5c216463b848a32d21f8c24d12ad0fae0428373196e099479443738bbe023412241599e0632220abc0df0bba055c0ac8c4b1d763f0a0acc15906e63d1c610818700c20fc40d0819f17060fac31d8a311e8a190a518c16302ca03d41868c268c7718ec1b943eb97ce0dcc0ab83f103422e0c0cf81591e8e30840c380610bba02c431086230d7a1afc30486430cca1a545188ebb07d603d40b3830d18ce33940a28bff1f7d0fae6138c2f07d63efa5f3c37307e218ee0d08b830c750fc61b98f4707e22e0c1348f2e87e30dcc0ab81591e8e30840c3806101620fc416b819d17f22f9c63285dd1d760dcc7a38c21030e018405886230d7e1a5431086bd0c120564612814518023efc66c4c0180c22ffe004807497f3055c66b4be786e63d1c65643f18c461afc34a86431842061c2ee83f102ca058c0098be7061a338c75d8fbf19c90fc605b80bd0bba05a45f38bff19c6319c75d816b02da33945fc8bd50a9601541f8840501452ffe2ee85df061a28c45198ebb0be23e4a5f3cfb3195d18ae31580b097c317c467f4bbf861a07162a581c4847730cc2538c2e82b30dcc0ac81a104762e0e1348f4704de32ba11dc23b02b2067c0d0815706e63d1c610818700c2177405886230d7e190c3328b831d762efc5f08161002203d4799823c97c3056411d8bbf0c421af432581a1097a061c2ee830d18512efe31286bb0c720dcc7a38fbb18b92e0e6168cb319c603d479a423b82b206841b98f470476197e1378fae847705640d0815b02d2055c1b98f471842061c05b80bd00c2177405886230c4a1afc35d86430cca1a5431c863b14623aec5c1865f18de0fac2a583ef0476101404a80a717852e0e0b4819f030e01840b5816d1f622efc5f04a3182d231b40b5816d17fe2f9c5eb463b86e63d1c610818700c202c431286bb0c723ef4657415982ae0dcc7a38c21030e01840d1863b04d202c431286bb0c7205646198fb118e505660ac83731e8e055c0d1863b04d230840c385dd094e2e0c75d8c6f146230ba5c1c15706e63d1c610818718da30b4518c1451e2d05660b48a3102d20dcc7a38c2102ae061c03081a30c7609a405886250d7618e42ee84a702b23aec637816b02da30045f38bd882b305640c38c6d185a13245e3463b86e6055c7a381a31842061c03085dd033a071c1868267016218ec31186bf0c8619940b08011047a))) (q (q (ReplayFast.packedGroup 6 0xfcc7a381570bba136c0ac8085196e28ec5178cfe984f2f541f98f4702b2021403085dd0cbe02c431186bf0d2a17c46578a2f19ca023c6704c25872a0f725eac3f31e8e2f5419982d7147e0b9431cc08500c232b413480b10c4a1aec31c8c251e4e05146324beb98a206da517c36d1f7d28962ee85df145e130c5124bd597d62f540c98be1084a338a5eacbeb07e63d1c32f8159010a01842ee85df0162188c35f8695184e32bc6718ebb084a339467383718a962f541b88a32984f0fcc7a38beb02b217742f085df0be2309c1868a330ab215cc51a4c27996e10946594beb87e6309c0c98bea984f0fcc7a3865f02b2021403080b1184e188c35f8695185a339c2118ce506da2f52616c3f31e8e197c04280610162188c35f86430c421af43048c2702b230b41868c2f82ce001403b4c2d9e8e32dc21186250d761a2c7a38c491969309e1f985f117d7084c6694be1832606546734bbf8ab22d5a1f9c15717c20fcc0c48c6d14890fce5f083f30bbe09d40ab834d06b6325c2ef827502ae0d341ad8bbf1ef2335a5dfcc2709d62fac5df4c2782ae09d42ef834d06b631925f5c08500c209b40ac85dd09c62d542b18f8097c30fcc0ab82750bbe0d341ad8be1031231925f0c3f30bbe09d40ab834d06b6325c042806104da3152522c195184d100e1328efe87e7100c64c83f302ae177426d8159010a10942118ce319ca14b41b68c0517aa1a24518c6bf0d29100e1f981570bba100c26d49b3811a09c406743ff811e0ffa201c19307e605640428061084a108c43c80b10c42188c35e86bf0d2e1a544d98c9f19420db42018c9a936702140c980610162188c35f86950c421af43048425084605645188cf513663c5c1f64a31810a064c61943f382b2021403085dd07e628c46738ce3032a3aec67288790162188431186bd0d7e182434a8f1717a928c61f98879146202140c980610162177475d86230d7e1a540ac8085148a2f842ee8ebb0c461afc34a8159010a2faa60cc4c308612fe603080b10c421af43048077000e269a5eacfbf07da32bc2048be717a92f867df8be097d717c467f8cb707da2f9c2048bdc97af17c46514a458c421af43048f16946317c467c49b3817603042028407081233bc7b48bd687e7056404280610bba16742ca83bb136621e429c83f319ce32640ca852d01622d7c31086250ab21af435d86970d1610c42618a3087e726cc43c808500c2064c1f980b088073efc2048c9117ce2f221f9c0610776189435d868b1462188c35f86950c86188435e86970c12064c2ca859d0a7217741f9808f07fe100c2028367085a15745ff43f389d60eec0ac8085148a2ffc41b852d07e6328c62c85571e2929160ac808500c21774004801306da0ef403a816318de06a45a94a3187760efc1e1836706da28a441b49b38776056404280610bba16742ca89b319ce32640ca88790a7214b40588b5f0c4218942ac86bd0d761a5c345843109860f0a4d9c3bb010a01840c98879084e02c431186bf0c862fac4d980c702b2055c52249b3810a064c03080b10c461afc32180cd018205642ef89b31462092423881b91e6a30625f5c6250d761a2c31186bf0c86188435e86970c12064c0608159010a01842ee83bf07860d9c0048013080201d40b18405085606a42968c58948b04f40c980cd018202142ef803101de03dc124816702c60c345f5415981be05620aec0b11e8604d20acc1590bba055c0ae84da947f062463e82e518cd28a62ee8617811e100a0afc5690aba287a0aeca2902b210940ae8ce30a56055c06685df145205642128d0102bb28a40ac8423097a021403085e10bbe185c134815f0aee28fc5cd8ce51982152c2b78a4502ba02c431286bb0d163e146024a3f82b217840af85770c2e09a42118425010a01842ce85950bbe14e451f854b0a4e02c40ae8a41943e15745224a3f80c2332441b8f608a4f189435d868b0c421af434b85dd180a14b464984d10ade3c220afca2902b2108c520815f185a33920afc15f02b2185c21285e10bbe152c2938a3f0aba15cc52245278b3a1654297415f9482056421180cd1452055c2ef815b02be149c672834d05ca0d3c6378c87185d149e042861704d201840ae80b10c4a1aec345830f0952149c6024a419452056430b8423019a055c2ef8a4117f233941a6835b19b12fe60ac8595084a167429c8a29019a055c2ef854b147e14b46444a419452185c13480cd010a01840ae80b10c4a1aec32d81ff1975185e514861714823d1c5cd8cae948305642f086170aee109406680c10b3a16542ef8539048a18ea50fc5df1ebe290250ec26304da324a31dc06100e232ac648852d1ed9185e51486171e8e3cbc657461782b2108c21280cd01820214030859d0b2a14e430b863b143a3ccc5f38c9104da2fe463c8606943b178404884090836287231dc5df0c7528762ef8a1f0ac6287230bca2902b2033404281570bbe056c77886171e662f9c657834d06b632b2799c1c717993bc60ac8423038e32d230bc03b0812026430b86bf0d32326a514c0df145131b67bc8c6c838b19940e24a298bba05640ab8f1f1451307604785dd08060ddc01483ff0bc209cc60e80ce98530d445094a299452099c0c98159010a055c03085dd0162188c35f8665185207147784c299452099c042819300c202c431186bf0cca) (ReplayFast.packedGroup 6 0x7fc11d830f00d20fc404580e7019e10942bb8f630a72151c1868f7b0c461afc32186650c6600440e281668c67152c11e454798ba0d442b78a7e87e3071c2f1836103fe177c0c0863307e2071c2f1836103fe0604319830d0d1601941528193010a071435f86230a8d18ce2ee85df18ba2f341a8816d121223f4185890e861f055c2ef8ba1172e152c1868c288477071c2f183610c660c3c152823b17ad07fe15285dd0bbe1a546498cab1e961dec51985f1038a333435f86591ef207fc6634837833e0bd21f8cc5907e22f2231cc5e3038e0d8412246338bc6177c0c08633061a18e434584a718e60fc45ee468b8bba177c508895906a209345e146398bba177c6308bd1199a05b425389008c6717746558bcd18ba32dc0b68351094e2422187c1570bba177c5d08ba5172e32c4186830e8477039c0328193010a091418685470c461afc3218f650a4e05a40b2816101ea08ea2a3c0b101ca3d52293c0e700d2178c7b28f4902fd091627585dd1956317465b8351094e138c53341c78bbe071c05e80c90a4e09147e045278a4e16842ca854705e917be27784d08a9301947c04547838e032405e85df048a071c0cf84eb0b421654176821f02ae32c45da8ba1061a2892293c1570a4d068e04681a2848f10fc74c41c7838e091a293c52717550c2e18584a90bde151a293c21f19a5091e1238fc086df0a3c0674247848e0dbc0ab85dd0b3a16542ef8b9f17562ec4186854b146632c47bc85391e522eba1b7c5a10b2a087c176433f82ae038c5cb424782ae2e8410f8cac82b31adc319415782ae14ac1234157848e05640ab85df04ea217c1a6424782b2311c293815902ae1774123854900da3d1c343836f0bba3aec0ac8c4b0c720cfa312c56f08590cfe0ac815700c217746218c0d1842037405886250d761a2c19f8a2906ce0efc23884db189d18e60ab833f145200cc09e45498bba091c0ac81570a920dbe78f836e8a9317741238ebb02b2312c2938247054a0f940ac8061188630fc7b980dd17f2181400681f8867f108c2a44247906e21e4293833f02b2055c31c8c43189a312c61f8089048e3de41b7424781ba02340308246867f0cfc41bcf470c711a56664854b19550cfe2938879077616542ce853902b217846268c3f0a5a1a542bb833f143d1a56296808902b23c0c62146879f2a3eac655452782b2311c29381570bba136c2a4463982b23f02293c527019a03040ac822f0bba177c6258ebb048a32fa31bc4c31659149e0ac822f0c6e3d1c293463782b209bc06f822f187e14b431b8527997e108c293463782b201845f38687178115260ac85278be2313a1b8cf1d0c110dbe0cd8c4e82b3037c0ac430f86a228420acc3710a560dc42f08577061e05640ab85dd0a4e18dc2a48f4706de17c460845498c6e055c2ee863910f2149c1b885e10aee0c3c0ac808500c2177c34a8c9906de1524046851f05470a8c4d3469590f2021403080b10c421af4336852706e217842bb81590bba177c2b78a3506720a3231bc52706e217842bb830f02b218dc7a3869506df17746718caf0ade3aec1b746959e8e0dc42f08577061e056434a8425106d1a562ee85df196615bc1868a348c6f149c1b885e10aee056434a842517c217740ac83710bc215dc29386951d7621e406680c10bbe2874672856f16ca152c31b4a1d82b20dc42f085770d2a109406680c10bbe287412481b91e0e2f5a50ec30f02b220de2f88b828d2b16742ca85390a91149e1b8830f1982331c2938bd307e5149e1b8842507e50c3e1b881590bba16742ca85e1077615dc1878b9b0a72152431d8c930a5a15645af430f861e055c2ee86390a4e3d1c32f815906e217842bb8837061e021403085dd0162188431186bd0d7e1a5c34a8a1d195e15bc51787fd085a2fbc6724a1d8a4e3d1c32f808500c202c431186bf0c86188435e86970c1205641b885e10aee20dc187815714760c3450e4a3b8bba15bc21885f109ba135c65b452786e20c3c0ac83bb0b2a167429c85e10aee055c2ee84db0a4e15262b7863a8a4f33041f9c5f119990c3e1b881590bba17841f98f47173615dc41b830f03262f8465784230ade0dbe672854b16c90c3e0ac837107e63d1c5cd85e10aee20dc32f808500c2177405886210c46189435e86bf0d761824321868b0a4e2874187856f16ca15242b18bff078616f41b78588943b05640428061185d20de2ee85df1e9628cc2ac8a348a4f17842bb85dd195e32ac2b78b650be2158c65b8c05084632d21f9c3bb06e205642ce85950bc215dc29c8a1d0a4e064c31d856f07e6330231dc5dd16ca158c5b043f380c2324c1f9852d0c09149e1b8852b06e2287431d808500c202c41dd85950b3a14e42f08577147e28ec6518c9908460c342938837143d28fe1b88a1d1f4a28ee0428c328c770dc406680c10bbe09141dd85950b3a14e42f085770c750fce0608f4f19250dc61f98371032628fa31cc4db17c10dc61b883f305ca0b5c7a3863886e32f541f9815714760dc460e8ce71ef2338a60ecf4702b2055c2ee8c1189b62e0e2ee85df19f232dc75d830d182233fa1b8c08500c20fcc51d8b830162188c35f86951e8e05642ee85df0be232bc6718ebb06e2339251dcbd507e63d1c0ac808502ae0184613865f0162188c35f8695147632bc5178c1d19c928ee31186bf0d2a)) (q (ReplayFast.packedGroup 6 0x1ca1bdc169191d0de61bd83790b51199e02b8415014919560ca86768c8301d4789864083cb079432a86668d6b03dc09e46b38cce183420146b1828a1902179cf050c2201da175c2eb0b360bca357c40501491aae7b383c08d5317dc03b424580ca0912293c25d0a4d07fe04181fe8477020c11d46a780ca269a302c0670c090a9613382a4846f021c11b46a581be10aa350c2611eb51a562ef8ebe8d27292c52841c583160712345c18b178d1a1e0c58f988d0b09947a8415782ae32c22edc5ab0bb501de030807680eb018403a4161810a05820fbc06503ed026e041809a8473021c11c4163810a058a0b3c08502cd0f0603383c0812f020c04b43ef81120fba1dfc067077d0f0e03383c282cb02140b241fb80ca07ea0fec06503f904d60318134826f018c09b413380c604ca1f6c08907d902660418098847b021c11e45fd8d7617f233fc6bb0d5d19ee35d86a48cab1aec32a46318d7618c233bc6bd1f5917d635e85f48cdf1af434946698cf61aca332c67b0d51198e33d86a08cbf19ec342465b8d561ae2328c6ab0d61191e35b86a68c871adc32845f98d7e17e2300c6bf0cfd005e30080168bfb17f400b45f98bf2005a2fac5f5002d01ce06d806100e50d06186819304ce0d02201c0650805190607a80631e490f460c483d08ba717042e9463b811a3b1231cc08d1d8d17662d585d887f7023c1fd40a9811602a2052c08b0149145e2d68516859b16c416642cf8b620b3a1fec08f07f910060478400848302341204243811a090a319c08d1d2d0c7e2ef831e88c716bc23144b58bba12d225bc5dd096d12e62ee84b8879b01bc1e6408180d20202051c08b0145029e04580a6827b01ac09e45158b5a145228ec5ad0a3914662d685188a3716b428d44678b5e119a230c5af08c111962d78464859716c416542d18b620b42164c5b105910c962ef83248643177c190431d8bbe0c7225dc5dd09750f3e03783ce81630f9405846298b823b3a311c5b11d5918861be8ea88c3b055c5da45ff82ae2eba2f7c157174917b60ab8b908b43055c5c6454782ae2ee2293c663047112a62a985ea87d705440d940739e6e01ca1e8c08501e605ac0b040a1811602821b0c36102da05ac6a243619ad205bc6d642a5810e064c18682a502c10c3e3378664861701bc1e842a5847a19a4323427d84d601940c98fa11dfe196c35d86768163004478680b10bbe004413a85950b4209f4178819d069a178c2ce830b03020a94117830f1ef214e414a85dd06c20fac0ad8ca7128d0fae2ef8a40861f08bc2ef8275033a0d342ee859d0b2a0a5410d8531061e129c1b0c63b067f15745af430f994632dc5ee8c8b1a0a099412785231ea10c2e2ca85a105e200440ce8526854b00442ca85a104fa0bc40ce85e30bba16742f08181054a3de429c8fc10a96324462e8bcd196605b4296893307d2106c48c42a58bbe17841528c3b189e31045e0841b09d6138c2048a1b046225ca152c2a50a963172152c0110bbe09d42ca85a104fa0bc40ce834d0b3a0a9414a85310ab218ea152c275148a129c6518bdd00ca03541f540b1816209f610f827d0022177c13a835b069a068413f833302ae1774658835314d509f60088f0d04f90a8e35e864084fb087c0ab854b1741091677f82311d6907fe12f80d71dfe093430e41c581e204fc099415f80660eda058c157175100460ab801101622e4c10b8c44816302c400881571756085c66940b18bc607141b080111e8e17842ef80b1199231bc65a835103fd02c600881c50bc60d8415181931e8e1a1c036824504fa0c3415282170422057c05880e70bc2022c05286b5082d02c60088f47038a178c1b0827d061a17742f085df083602c43b7877b07d21d9a058c5e300223d1c0e283610546084413e830d03261a1c61082070161057e2ca82a518421674297830f0162039c04585dd0bc2029420b808107b217ba058c15f016109f62f085770bba177c6558c5d06a215bc5418a6d06162852122c2450be20c346668c7306a209f2058c0b1067e318406b8bc2867f038406a8bd0861f019c66b40b18162188435e8615061e31846408bd102da01141278096861f17fc77d42a58bba17842ef804f009a3cf40298be3083a240448183e911fd0a8e7a38157061e2e920e2c01102ae0a940088157054600447a38c21042a064c7a3865f02ae17742ef8ba10a960c34519877b038a1afc311833f01610a9610a8baa854708545d841c798ee08f2008c011187e01946268089038e311c1528c43045e177c61d818d01c23f0404680b10c421af43368f5b0aae0a8a008c011038e319c66080e10312326412f8065010a33ac2918f8087e715c421843f1895216221b9c4250a7108ee12880d71df900462d08595002208ec2f8883719fd08ee00885a10b2a20dc0e3837304760fca1b9c5e3038e0d8431c830d04fa0dcc3148c7286e70d441f9427d8bbe152c5094011838e1774008827d0be20dcc67f427d999231bc1a885e306c217842ef8cb503ff0c3450985590aee2852008c1c70bba00440ff8373047509262848b7a8477092411d8bd6849317c4639423b81c201940c980850bd907fe1528193010a177464985f1199a07fc26d41f980ca07e20ffc06518c202342ef80cd084a092466381b901c63cc2008c5e3038e0d841528193010a16742ca85e104fa) (ReplayFast.packedGroup 6 0x4fc6864f2b80d63ca40348d149e533ca40a2814b1b213ca66d481411bad345e0a28e189a1701ac0348d0f1a2e04fc6854f27860204b270ac06f00d601a46f08d1d028a3852792c06d00d60a9c1784f1f89f614d2600c60f0d1a30041df4f1984be1a9a302c60503f13c5e495848112711aa6354869a9e1b013407380809e130ddc1fd4f0781423c0e19585ea93b3018c0cc8962923f0e142d448f587ca12da388c3270e2121ae43588f5109a042c48f48f5820e0434452486b90d623d408489d89dff01ac7a64efd812a05e2778c5df064e17aa763c5411ddd3b1624b8eea9d7f13d42854eb58a8215f6286857d0b993ab62da85ca9d5317a40c0817f1d2f01540524e9589f614526fac4c1095536b61cc83a9006d057e00e815e9b5738e42a58e468cf319e403b4da59cb236141268e689b3f04246634d7584a235d2541c1891505366e2e08ed68dc71b6c25f86e29ab3122c3784d058a9e17aa680c1df14f933fe0f7851699c715446714cf98206334a67ac49308c133be74987e299d70cbc65f4ce78206060a672cda302da34d21f3c3e71e35338e047808b0835338627a850c99af08c4658c08d1962335c0b6816f1b49335e658808b011a34e40b58d6099a7121c6234ccd811e32ea664ccc9199a1b1408686d2999b0424083874499931b0437e810b0e0d331e21b847f08a5330627a823107d2153265fc08b030132ee22084b8996f10fc74a4cb1811602346aa8def02e2366a657ccb1195e36ac0b78d66996332c46fa4cb5811637cc6ab81711b39209e2d8882686270a741894cb38872114a658cd9f02e23562657c16b02da34fa656cf13026532ae02c80a4862308c418841d383a607542d44ca78a5a0f0a651c26b03363dba650c2711d79327e0288080993715045614abd8a7e14f455e4c998aba2b2a649c4f50a1d324663c8322991710242038d4099130a141a94bc397860efa640cd47029234ba11cc54b04710fb625383ec98fb016c094461b9e5a186c04c49198092246263cc08d04f2033a63bc0dd00e931ce07880f51a6117e62fc860a82bb018c0ae4c6f849a070c7594c6d80be00da633c1bd049e3aca619c501182317142d4430f84ba0a241878eb2906714841e048058ade0a321dcc42107711f9e153833105951f4607480a48e230d0c19046eb886e11ec22944af89e61432096c5c31dad049e096801d024d0c5618a8c1109de201218ac083095e1c44042817502ee0c543758804862b12bc3888315106612543f387d0982312bc388808501061bac0ba44af862a20cc257882d8b863b3a3fbc38708a11d462d18514895f1d443fb8085011220b42578804905b0c5441987510fee021404484951821204e2208eea8f2313341fe4777888211823a8c791010a021c198832b0ea217543bb47918bba0c5441985ab0f2220b440985ea8dd706a437543b986fa0f321d8c3b100420ee23f3c1090dd50c5618a87e70fa2313c23c8c3308c5319622084628fcf16d43f385ce98c30aa41914c4588821192606c3a508cd2f8e2da8c2c8fcf11f43f34827865a17aa258c2a705990c5e1d5851a862b0c543fb8103010a02240418be3096205dc3e88587188a1c4218ac3150f22303218ac8270206021404181770e220c543bb83171dca317625e84b498b311e42744c558a821732413c103086a11043e887e708fa114a3c8c559104d0c5e19985dd06560c7c2c985ea862b02140438317062a0a7419983390ea21e4417b833106bd31462f48572895f13042574c33810a022421a84411865313e2da85ce98970a541b24c4984f20d32623c4530afe173a622c11f057a1d42621c11d08c930fe27f84fd006d30ee22084ba986712c43fb4c2f8b72173a616c4790b9d30a61428254984f04340bb4c2183de0b2260ec33306a930465f187d0981b204c4164c058396090a5ffc089010e2f9a5f7c5b30b9d204e04480870a9e204c4138be789ea15325f1c43909612f86032868f1ed63c147b7800d03f12f762f4841697af0dd41e983ca97ab01640514bd39f161a221b8c3c106e201da0e2c04300c603545e981c5182a18525e9c171012d2f460208bc981ba01da5e3c04107822f0e1b88074978301340514bb98ad614842b341cf8b52073c01b84fd03e908e612581bd04712ed62d785ea9763162c2f54baf833a04f25d5c27505310e061c0837f0b512ea619882c8838f021c133830d038d19e678881f8868319e41a04ba5854e0b225d0c3d701012e7e01d840d00ea2e6e7958098972f0d341958b90972715442f54b91855e0c8a5c6c4e508552e0e1b483be96f7147c1e64b61827a00cc1e54b5f836602647c5864c950700ec0b6807294ff07e400a83c085c70ba417185a894cf10941854a4b884a0f3a522c07919a210aa520c19d0d6928fe2728a3b80f228d62fd81b294670dd4517c4250795289614e8310943f103404c4a1d8aa6106a50dc03b0c81285627281b2942700241df4a118b5617aa4d3c4e108d606cc628813492e719dc78c4959806207d2499c11503ce00da48cc44f0221243e1ba830a9207182403c490180aa028247fc51f061523f6184816090f3073c0fa485f80ee3c442014837807e01da3bdc6091e4607da3b7c5250ecf0da41e046bf873e105a11cc25d1f1e08e235ec03101fa0b2c0fa46bb8bee01e235cc5f700e91ade0c4816b007a)))) (q (q (q (ReplayFast.packedGroup 6 0x177c1578c32a04306b480fc4c309cd40761be842107f9296e32b8a5aa03706b40d388c4a03302041125017811e3a34230846306ee405608b8036a027117c0c15011899212aa4e1c5411385403e2de84c90be540362608ee4a007023c80180369107220c486500b891a223a804c4c31655400e1bb9002a00f0eb4621500585fa0baa801c12308c9400606686169fff040c4ad4ffd8206114a7fdc5b51ff3122c2e74fe980523fa27fbc27f06ad3fd623e8b349fe7161c15d4ff18ab2283a7f7c12903053fb610385329fd700cc01081289fd3031c30b4fe7886e2cc27efc3851fbd3ef60ea8fbc9fcb11f459c4fe387423a527f0c4bf09cd3f7e1bb85149fbb11f44964fdb9f9e2d9a7eccfcf16c93f5627d8fd49faf06b40bc450b89e614ec2854fd58b8214ba7e9c947021a2c8a561c5590ac62b0a58fc5590ac62c7a7e8c4c109862be26ffc4891bfd3f3e21c8df49f9b132459b4fcb835a139a7e4c0e512ad3f1e24384569f8b12046174fc38b7e16227e0c33914793efe0e5851a9f2b3e545634cd3821a334a7dec1cb0a2d3eee23e8c2e9f6f15645c04fb388f62a921d1c3a3083d3eae32b89e89eef36fc2f88dc69ee7115c228810d086e24b27aec1d905813c56278854c9e0f11ec5a64eb5821a0b02731c5b70b9d220e0d488829c27121c23d8aa89bff11ec445489f8902227a6fec4531bf3161c15e4d5b8bbe3c1a499c1ed1265269e0c789a6947f037c51f41c78326071a35ec0f70d7907fe03281fe8a4f021c29341138092044a6a9c53d1ee52d7e06a8b5e9803037c600480581ca2012651c06519450fae06d83ea993714f464d4a1f81b2287a688c5510af52e7e06c8b9e8d6f052c35b423784ce08da41cc0e31e291a8607086a0903b03a47bb480980863d722ffc53b095d055e061806900de17fc2ee80c702ae136c30e480385523eaa18cc279063118ce13b86328fab15443df87d50176029440b802108011f562a887bf102e0ffa3dfc7bf0e6a0292377c05703e902ae0558085010602243778d5c8e9b0ffc1fe844106ee1192377c6ef01561d323aac21f0af11d360418087010a355239ac01f00421cc612180cd07f91bbe3a686ef0c761cc43aa84050faa03341fe837d0e691f5631d8755080a090c01a83fd08421cd604480870a661fa418a47258a5a1812055c74d0dde02ac3988755080a1c9439a87d509d603a43988089010e153c4048e631c26138c5ff8802901302e431d8243039620223eac755010a02240438dff080a029400f863b048609c420280a5009a015c11247258e9a1bbc0558755080a1c9405d83ff07fa0e0c25a47258e621d542028cab014a007c010804d00ae1f541fe80cd0842090c3928734902f17a43d4c4b50b4e0c8a392c755010a021c2a788171bf20f743d481df0e49205e0448083081d1cc604180870e61175604280870ba91f560108055188a10023dfc0b90176090c01a83fc81571bbc3a68083010e02ac398c8390e62153c7d88816815702ac3df80850112021c6ff47bf81561d3437787bf0c761f5405c824303960a5c404c0850112020c6ae80e704491f563a680ab0faa020c04480851ab91f5631d8755080a029400f804d00ae090c138822481571d343aa84050bd202ac0078003010a0224041808708460ff401a8021070a0df43ea8d551bfa02940738d1100ee182478e83c10fd313e42a647d5810a020c31d8f3b048602e413c80a5063e356c6a9859b0a5a14e418a47bf8eaa101439ac7350aaa0224041808704ae103c2a681d9070e13c428c47bb884a2f5a377c74d0ab21d5421488090dde13ba392c3890e491ebe0ef8eb48ddf15643d787d50dde1d643f447af8ab2124c3d747b982060b023aac7550a9e154c3dd85590f7d1d563aa87b90aa220742ac88168eab1d5404380831f63077c12b4faf855e0bb23acc10b198d1d565ff87308e9b3ebc3ac854f0eaa2ffc3a64faf8ab21d527d6c49708c216647674f438b823d0a7d5c3290639044e227811286e30dc40fd4fa98b4a14d27d1c1451f453e962d382f08c0b0dc43024fa18712324a369c6f90da611f436c4f9b8992091a7ccc0e905313e562ae855915813e4e590838915e52af629d854115892aee55f8abd15753e3e0dd826b03ed2f060738bc09f1b013c7534f85888212d27c1c5a906f23e0628180368c77074431d4f7f809614241c84c77807a31da7bdcdbb1a12086c6d84f7984c20394751c5711d453dde02c80a09eeb11fc241848516293dce2db85cc9ee314b40fd4f6d887211427b4c4b50c2d2d7e0218b5e86330c6475e4f679e4e1bda7b2c19908e204d27b1cc6507653d8614283569ebf062c0394f5b8316036c7ad46b98d72193a7aec17101aa02625afc17116bd28a62d184648bdb12f42754157897a031c0358069005217742f68a2908e2055c3ef4f5b828a28d403a4f598a9e3a527aac1c30d4d3d460ef82c09e9f09947bf4f4d804a00642d885af02513d2e157831e9e93160415e453789f6145a299c5370b2e14ca6f6c18b1bd93d1e0dd8f189e8b0ce47724371802a001c1b84f4386023b5a79fc32b02fd3cf62a785149e6f010403a83910c02182a79ac4f30a153cae03580691e553cce2de85f297a72f4c04c4bc786d22f1a687c06f00d601a46958d0f08da34a2798cd1f028e3432795cf291e56342403580691e5f) (ReplayFast.packedGroup 6 0x161c6fa42038e6a024c570895f11c613ac4858fe91d761a4c1d68411073e35bc6a98203149d1a4e2da8ebb12123aec2b18693208e3b8452f46938d26173a485cfe90b5e023c1f28be7045a354c485900718ce0e1c208839f1ade324c0ef898512d1242e1958ee29213158c5398a4d073e411a471c4f5012613ac1f28be7045a2484485890911c6296c6fa81df139b161c4e6473589d6024c4af8ae10e6a280c19583e5156629a453884c11dca0ccc6fa858315560c82559c551075616d47814a0391da243239acae112be280c0498b910e6a0e7c559900b189d1cd675d83e5184e2d4439a8c66972316d41958551075638dc5c88ee38b4e3b8a781c7511721280e4768a029c6f3f7c80088468413166410485389adf0cac8099016930b177c01882b513092e466168460955708b42a6495f95c2257c4b0c40106ee0e0c633809292bf13ac0498aab15c20f9427a854d045a05a475d892112c2296c5c88387073e257c2874b918aa22e4420f4a5b87ca10d46b78df50666296a5c8c46500aa3fbc05049618aa225840ef8c93070e2e44526492187ca13d42a6822d12422532715c333064135be2d3832498cf118462cc46508f2040c5744aab95c22aaa623c1ad06ad2aae5558401006a0ffc06682430155309e2da85cf08f212041ed8aa08e6b10d439a4b91883e323c1ee4aab812613ac75d83e511da2aac1cf8acc95572acc5558e891541273615f89cd0a1d2d6e27f81e90a2d2ba67a485ce95c33e140494a97870e324a101c2030a65257e0ef895e94073c5c62749cd870e040c23249bd88f211824d0c56316e526162e28f829307016c23249798a9e3f7a4a9c40107060e144a8c5ab0bbe0abc2e185a8908f211c121494f881a35ba4a6d04906a524fe7448b0492570abc19249218666314419048a1989e123445049178b6e16e45a248f78aa215ca479c439086e2cca476c54f0ae523ae6278b7e84d3077c71b8e2b0a2209a44198bb90cb61a3a474cae31f9e2b72049c0930ae6154420083ff019a00d412185e91721211e27f8fbe902f2d9c8128b548fab177c78147a9845a0c8a39ac4ab0e5b132459a4711840e40ea301c1df1d1510f60858c46887726547e7899a83cb2d6c7e78b6a8257162c2c7852e815731445c84093812615cc2a8854f0bd2205c055812b159e248c4c38095162e077c21d8256825715cc2a88817012604ac8398563124104ae09580ab0ae6024c2a7843d03ca077c20785511e4e2b4a21ecf27163504ae05580930ae615442a7812b03c9103e04a904a825704ac80e83e50b6a173429e8a9683cb154480e8fed130904ae80e83e5130616d42b18a96815715cc2a888170126253c4e388f3012a27742a889c7203a0f942b1840f13b60e1c4de40938ae615442a783e5102e024c055893f11ee23b47ee891a815715442a780ab12a604347a8810d12f102ae501810d167e1bac838409387ca024c21e90450ae6153c2a8881701560794049905707ca24aa055c43d03ca024c2b98551102e1f5405585e902551596328868e82570254086902b07ca309c0bc87a90312038c116863b0e6a1fa412a825702563d1c69b443d812607942b98551102e10f42a78551122e077c160810b108d10f60f280930ae615442a79053021a158c57485b515c1024e04985730bd20f945f3843b845a1ea2049c5730aa2205c0f280930a9e23a40868c59205a2692049c0ab129a2544049856311d5024e1c4830907ca0434207809307122f9c2b285630e5a3e8422a81dd18ce10ec21e860285ff0abc38883430b860bfc31d82ec92a315442b18976929b153c2b189a091c30a542bc41e583ca41cc2b941e5939a15cc2a888170ae60f94184854f0aa223844a881e51299205e3988816939b0f942b985510a9e158c4e69045140141ce2a8901d1fd941c62758b6aa0df0d5c83782589dc70c742bc83331dc541be0b882c0930b158c4c2506d852a0d72835c32b096a168c2d386950a3610440c050698a2a147419585a50d29419e15790658b8a0bc2819c45308ae161c1c39033057d418e23e8a9ea0c313ec81ac5c52069417e4ff865713d941762d385bd0986416e18f9059866617ca82bcf271281415614a8d10852f0a5c2bc4fef81d215e204ec09d1fdd414e0ef8eb4a0a32ddc827c6eb16993fd620f809102f1334e199832498b304346698c59188d334e0868cd31fea311a826cf2714193b3e24c8ece959b16d42e7847907b52a5e5668095081e41341c385cf08f20f6c54b4acd9fda2b32826c1df20970964824c27f0af126f64de90478af214cc10a83dc9fbb077c1c48fdd1292143c2c184f308a2250c23c86289fbb143c2c18fdd08a124ae82390451256313a823c91703be3d44627844f192541161c48be7081e093c7d0504386561ea24d1c4791dbd247e1c1891e92f325e44d1838908aa10dc4c7504183b214da574caed205a2ba2570d041021a334c16081df15c1410662c85ce83cb2f9c1c48269081e3e8404a8093037a079463347318e621cd43df832b1fdd40fe193903d855e0d0c18f503b8b8a3eba81cc09504ad1cc601880330e61254e4a98a03139e0e2481bc095081d40d61038534a067076428e5031821a40a2817c4c31dc940b631484791bf93c5678a851aa057112425a492b88fa24aa814cdf908a9409e21b838908a140962438c4ea047)) (q (ReplayFast.packedGroup 6 0x174c2bf856307d2156457884fb0a32076444945d3930e15742148a8d15ea174c57749879696250e18e865692370cac2d685df1a0922fe26b891b128622fc2ac89869343123445749879f8a2cc245fc8bf12c31234627494389820cac77283331285251e2e2820709f614c24a1cc670b4e0c7a49dc54f20d1224e34a829b05751cc62a78a1089af224c39884d7177d248e28a85a309fe13f480a84648e63248c44984d70ab20eac39849239126135c491855915ca0fa41348b3a9247154c834473195ca0fa4398489396aa2ce42de84c9063a17ca26bc32b09ae224a48dc5b50a9e3c0a26bc5df0a9e284426b88e91341135e26b83a511d2158c55a48e9855e153c34a853689af153c26b48938bbe0cac2a78a1116ee135c1d28ab689af1d4463341cf8656023c0e7842309ae205e06481a11d99073e15c81ce8e6b154c7f1431d866608220e7c817063a073a2bfc4c11bea160c2bf854d0be608b4715463786561cd218ecf85055e0cac2d685df0bd6154c1ff8401019a00d41c183850486408c2d4831d0b660ccc2b185f3098218da40bc203102e073a39ac7af0e69205e1f28f850ab21cc62d68b570ac62dc427d85df055e17142d48b3b086a4042104c2af03cb0cac18f41cf840608240e781e50e62205c8128f2714b5205e4cd893b20a62daa398cb23130e248c58b81df0e620bfc7638b248e63295c21dc28520dd02760478421203a027406742bf857e095c19fc09119cd07961048893123610ec3988383096a080c0e7820907ca293c19f81e5071223a221dc209065610ec81583f5096a169c18f890b003e009c04e834b192110ee1f282030412224c48d894308763f3c40b894705fe29aa4a3cfcf050a0d5c0d788be867f073c10483e508763aec1f281e503be143c19f84f12069250e1958a4f096a41745a5491b94e60cac25a905d1601224e10181cf16d625845bb899b03be0f944498b75123617fc5b7491b8b82410c25a863b0b4614c20e7ca4d039e0e1c104820307ca294c52f892d1286251c0868fc71235297e4cd893b206e2b8a529ca4d039e0e1c10483a114a62a647d983871ee5294e5889031127529360e7837704121cc44f9c5ad0aa61f52398c4010e62410a4c7c285188d1a4e0ec8518839f297c1048203039e1a4c4968943204a246e48d82ff13e5246e48d810d0dd6263c2148a52931f06b40bc898f012a2b6248dc4291235250e526892d964610a4567491788f6407a349c2030412297c0e785530d26245c2ef892d064e28444a4810d209d24b60e782030412297c48b8553149a3a544a186eb125a29840d68ff4928704342ae894294b725240869050949b3f4c3758b4a922f154c5918e9514b51a4e2a98917090e29342a98ead206614fc349810d1fc6250a526cfd32065245e5268b22839f245c52f8209011e2c4449d810d039e407455b83db08f2114c21b8b38839f154c8158aa516ee154c40385ad0bbe0abc2e1841f0a2a147402b85a3039d2a960868fe5206529ce1f28b091d122c02534c4fb0a31297e104891712a3410c398855320d5245e1018209122e254475d83e5149e297c7ed8fd5067d297e5928fd514b50cfe52d8fcf067d296e2ae8b1c949f3f645914a4d8aa63bbc627853f0d26121c7f18b1c92a3254448b42099f0a08224a3c91b0852251a4fcc4c31dd1265612882c092c32dd47638b6a8d2714fc28a84fb1581082610183e50412224c3498b6512a710a456e469392c237d421f842915b10826349839f070e080c104895307ca2adc5568df50b0610fc59f898f03be143a349c2030412254c48b899508ca1a4c5b38ec515591a4e08183e50d263b141f28df5087e2a92349c9af16fe077c34982be932b080c1f284430c2e033405d89f916ca2d9c4ca8b2f09860bfc14c8a6b050a15ac73649f9886a37d24a9c95307560ddc20049539d760f9448b895313f22d945b38fd5067d27e64b08e8913e63f542ae8b4493e710a457a49619bea10fc5a54953922e154c4a98b651d2a0cfa4a9c95308ca040c1f28df91be9254e2a98750922f0f94449cb55167209a621f9010841309a44a88377080208244498c4e841325441bb8401073e0eb47f48ebb011e3a344a98209122e173a4a8cebb189e2b344a9494f8a2a1ebe2d284ff121509a61018b7504d2266c3d78b6a91c716e42e647358756154c28a426991c60eac2a9841f04d21cd430b42698756154c2d780bb04d20c5c2d18c6684d3015c6ad420389d609a41018ae113f60f944fc89f284d32b8447b8401004200d4101897903ea25841ff840107060e145268035019a090c05d8021014a0ddc1b38ebb12a22d9c4d78b7f15ea077c13484c1129d29364a88b76940713042f9496191ee2b844b049f99d1227a2449c479091a3bac449484f929224b4749884e93e3173c4a9c4811549080e570820311ee254a4f3c4c12011080e2758202930b085429949218b8a140c2d4420384060f94490496981d202824afc4c909822cf2101c20315c20f944768b5d16da3a245a142098b460822485c323063e09e4121420387ca080c57084eb11da242c490cbe7045a02aa485c9f113f23a244f3420395c2024c1018909080200d41bb838300423fa44858c59202d242e4848401006a0e0c01080331fd2400a484c5af0aa23bc2101cae104062582471c40106ee1cd61c18c668d27) (ReplayFast.packedGroup 6 0x1efe1c3850e8f5f120c27347ad8982130c59842bf83be0afa398c4c1098622ba190c32b096a12e419087308f473fcc256444b8656112c48543af87020c2a1d4c17f03020ade02a812884f32a4c2418888805309e447482b700510bfe54f847f11190ade19582a9064616b42ef85eb114212dc3df818083e71cc425c41cd89b212da0c1c2f90c4500a619582ff0b8e073415488470052060c17f85b503e60adc58841f383060bfc2ac85b51d1e173a014c9f305fe171c0e688bf030600a40f987ad204a1f4a0f9d025125900a60c1832b05fe171c0e682a903e607ac45f83a90f5a009c01483af10060ccc80690250f910ea60c183a905fd1d2617c82ca87530cac81285590f462b4217fc8bf0f5e0ea43a489fb16ee201c3d682ff12a60ccc3e188028e9327cc1d48f2703062c945b38f07127d0ea63d7832b07521d244f7895116b11d264f983a9117e1d240e68adf0ffe10a43d68b688e931ebc4bc89c9085223b44fa43a9875222fc3a481cd101a1eb42ac8b788e9322fc3d7832b12f21d223e1c63b0b860bec7d743a993e622fc0c183a9039a1f0c3ed85590f5a2c9a3e1c3a9039a130445f84390ab2266c3d68e990f85266e21c8e9915ed0ea60c183a892f30cac4a8c2a912a11eb619582a903d61eb24a8c3051841253e0f7851887530cac1d448e986560aa42a9899a83e7046c0f982ce8f5f0ae413c47a38ba62c2a13ccf2704f11d2e1c085348897007c01887a287530abc2e1890b006a112a15ac10b057909e60c189f3039a09e415a83a913a227fc2148a0e87531d2c0c1832b039a27cc13c82b507521eba450c32b06423aa440bc0bb09b11ebe4ee855913bd1d2e0c182b50e950ea667c817e856f3f942e742b5856e0ad44f98183039a09e419582af063e0ccc1d484290ab22bd21d4c657169d0ad615b818313e6073413c8b790ab22dda13cc32b0a9e0ad445082790b4e12e44bc839988460ff213cc323063e09e440b42b7839a060c45084bd06563b94199831f0536297a15ac7af0a9e3cf44cd83a90732169c15a82b71d560ff425c48a192a212da0e6c1cd114227dc0c189d51f76278a450c183039a22844f089f313a227fc21c8a0d11d23a62450c9f3039a060c450832b129e271c243832b030627cc0e689cb138f174c4e3494fa04a2772450c1830e97275c7dd89e48e9327ec3a4874b0ab227f43d6c54f1336253c15a82b71b5907364f981cd11422b7c5ac8183161a1eb423d8b328f5b2d9c2ef82af0ac62d8c3d6843508a20e1c7ac842916d1228645089f114d610e4545847b15b60fa47e74a8b95ce257c74c4a6b9e0e2dda4f8c9cb114124fe7b68b7715ea101c7ed48a183062c545928ad307d224fa0e6c1cd13e240944504a4f84220f7a4c3c1cb130d22860c188a113e110f6245843c93e3060c5838fbb165107364f988bf039a27c424389ca93e30abc4f8832b149e0fa4191822d0a9a16145354a758a9e14da535c32b14bf26fc15e4a4f989e11f456a49f19fca313a4e7c54f0a3907360e6832b055e1f362da84c120b51f2e199831e839b060c58887cd0f960cac2ac856316262c3c2a78f590a6e0ea41cc81cc93970cac4e0c43908a626fe081817e917f27cc45f49238216225a45fc183055e0cac3d786951216007c01a83b30a31211e2a7899a902f211c121801f006a0eca3d6c5ad09f630423d3c1f10a3907360e68a4e8f4704a479f479d964a158c59044d78a5a3c62190c0bd102d008e0118320889700c422584d68c6f18dc7098a53115a3dd45824637952a418c55c43af94ea293a0f5c02d1215073e09e82ea830718dc45f83af074a0e741d5832b039e0aa408f8183059e07ac527879d0f5a1e9c3d183e91d121e7a0e7c63707560e942ef832b117e250c0e78922917f11047c284b9084622fa4cdc90b1f7a0c8a49dc9f70902278a474c4bf13d918de19588e90c6d1cc621184d88c6f0cac31b87310552047c2328183059e110c22281f31d3a02d44f8473192763eb449d81cf0bbe0cac39886371247272c4cd8923139d26ee26184c113c5266e4dd89bf133627024e5c9ef13ca272c7cd89fa9277073c535811f1276297c544c869189d29d6062824290d329d4434848513c929d6246848110cd29ae23384a108ca111422185a30656060c49d81cf0a3229ac74e8a7380d201bc1ee4a6b97c6297a530c9eb1d2621c252fcff1141927c6052818486430c7c190808d13e1296e43184831325295e46184831665294e24684811115293e19589f1121529364468485153d27c615a82b7006d060e045818293370fa4744498784e2090a4a9cb751336322453a49438b5a34120e7c32b039e23a62208ccd1f0a12e4211881709b122fe1d5889386ee0ff22e9c3e90afd135e2d685df056a13fc2d441cf839e0e941d584d70ba6224c45f88e912860e942148aae92870e941d58a8a91d30cac2bf83e90ab20e941d58a8e917f0cac2ef8731156215fc2b183e911d22bca449c5d3039e0e9426b8893074a22fc491c429158d22fe1d283ab1519224e19585df0e622b222e9c1cf074a0eac26b85d311263f1454e4893865615fc1f48c4f09022a222e9c5b513e1073e2e988bf09ae224c0e789230ab2254a491c9431661073e0e78553083a027c793808b0ffe248a449c32b0bbe3d643988b630ac62d9a2e9c8bf09ae073c48d832b1d86))) (q (q (ReplayFast.packedGroup 6 0x1bdc0d78e0e90632fbc7938830965f3c9c3f745c397de1b7c2e187e096573c9c3cb4b299bca345c69046ab83761aaa58ecb1d0dbd2c4e36f8b1317de2c762408b17891a1b52418c52d0b8a20c23efc6df098613043ef4b139e4e0bf4589883f0b8a2c562ae8830962701b4034829504511f8626187ee8dbf1b7c3f04b1180da01ac406c5a50b2e0bc236fcf27101a1b7c24285b91e4e173c40645f98bf201da587c5c51e492c2e1d28e94900b098c40245d3865a174a18bc553062d0f9e04483e6848b018c7a04235846a0912355c52d0d563dc2345c14518023abc3458013000a2f0a4cac99506ad2c2661684ee960f017476081249603013c0404af98a2a2d6c6d64af180ba0eca577c10705792b9621c8ae38212114a570c4fb19fd2b766e28d1f0282378a20ec08b011e107256cc08f09712b5e148857895ab153c77640238656023405e80bf172e008a568c5c51de52b3e07380a4959b0cbc6254ac78a3a145c27e83b2956f16942cb82ee8f4312143d04ab59e42182a1a5c5b506952ace1978184955b11e42774aab893e13ba552c1a106992a7e2e28534953b01740944a9986620602547c2a718652a361188252951738d46c2824f1cb129ae52d899e94bf3ca468a8f2f1a1117be64285ee94a70e742218464949b092c5124a3f9c9e35d471349fb811e27ea510c5990a61287e1388240941b011c50f49fd83963cea4fdc377006d0e0e1c183fa93e30bc45d782ec93c7257c59984c316b1075605b81d4869716f41a549dd86720d524ebc3f7082d275622489cd896a272e1cc84b893930ce451049c78b8a22dc2d449a194a629324cdc2f112ff03fc2d44979817202dc1a64953822a00da156c2ab055a00da45bc2b112a5031603680c5116d254e1598036927f054451f48bd9fa222f249dca470ac6290a47ace8d006e045c23148eb8b4e0bb245ecafb09922c1a398c731117a132445842799bfe09e2474c05d076604a4153837881f303e407d85a8917f0acc17648b780d6030c1a682ea8d2b1a5416448a9884a0f82225c44b08fa122c45b4803890a22aa3eaca9b112e11fc5544791964e237c23f8b4e8b7716ec23e848b10b116ee4bf848510ad112e5808485115108fe356823e864714f42a08a08847f00a42778f3f08960c8c11f434b8b762d22191c45b06560abc2ef80290b5e17ac3ea831f12160d2c01a832310063aa2191cf850f2212e211fc2af0bbe00a422585af065617ac2aa849306561a5448583231d92007c11f863b05324062434c229193e088a401c1d509d51f4e2de88028e9310e47f346ad865640f22e9c303189517063d482c88aff0e24548444b855e112a1c6c9b103be283a190c4bd09d10a6e2e08ece83ab02ec26d4093890a2cd2014c09303aa00a414d8f2716da2cd424288c48537024c0ea80291e4e313c5b641d581263c9c01481d516fe0a6c2408b3e853700a4793809303aa23aa0f2c48103c9075635688e903aa024c014832b1f8a2cac2bf85d30ab20f9456b8b410d7e2a820f2c48d11650756157838d01270abc04981e503aa23a45aa832b0e922ce20f2c1e501260a6c4c68e9310b50a6e0f2829b03aa0c8462747cd8a023e0235fc5510d7d0796793809303aa23a45ac80931e4e257c59e81e50f9716f482c47498f96403a0eac74903aa024c3e94749989e075214dc749053621a43e64803887e132423a85f3025e3e9a3a4c32b0e920a6c04987cd0fa7201c57d848511451f36627829a859f0e6c232429b81263c9c4ff80931e4e0cac0ea811f059e20343e981eb1005024e14d809306561f321a4c48d09022162190c47903be0b046498103127d0afe3318652813b0bf48364093812623a414d88af189d024e14d85b511ea024c2e78481090e2be2049c29b117e1f4c1958321063e242c19185990b460ccc1a4834b003e009c116863b0126313c240848712fd024e0ef85b506560afc2f98585097a130c28684b70a7a1504049809d0a722d1a47ac29b117e3c9c47a893b189d23d614d88bf06560c8c116831f06663b9425e8fab11ea2f9a4a8c1df125b0b0415d81030b0a1efc232429b925a3c9c45f832b05361304191822d12a110d60ef84350b0627324a8c32b063e0ccc80785f31326160415f493f870e119a14dca0d13da13d414d8e88925b0754793832b063e24b4474c441064122fe45f86ad83aa409435648bf86561d2608f8748915f12044d0480383da079c3d48e8d08ca118c1cb84a08f53079c0f68036878f17141038501078e14d2356c1d51006313a0eac2af03aa0e36793802916da0cac18f83330cae2d0a0eac2af207e3c9c45f899f115e27fc0ef8b7703aa0cac0b48a7719c23e842b18c93071a1ea435648bf9e4e0cac45f88e9135e266427a857f0536264a474c2af11d124b6199865716651ab60ef8fb11d0a094c2a280d701323e2c35648e99e4e22bc45f832b064608b418f83330cae2ccc26085f30b020afc82f48bf8896169c190444b889622be195818385521a540c141d59e4e0cac59282af0646242c2b1863b03aa2c842e28530914330f4215466f8cde1852423c0e50ade098c77d4807891611f44584803891a227a3eac5510fa91f4e195803112151f2625e85f28f5f016c4ac43f188f6409a14dc5bd0cae3c041f8833305360c7a25fc4bf0f5d0bee2e182fb1dad1f0e244810b1bf9) (ReplayFast.packedGroup 6 0x2c240fa8a7d0df21e14011871902462ce268ecf270cd1346e1958cbe99cf069c6d38d6302de37c2672cce51b312e5e6af8deb02de368a59cc1a7020e368a3fdc77104621fea412c2310ee20fa43b447dd907a20d42ab884283d73c9c0f58669967220f20f5d06103d5166e2cd8fa8892b19a433041eb9e4e07aa20dc82f0ab220a20f5c82503d6210c29d8fed106907ae046883d092a07ac49587850672106c17c87dd040e2ce23eec0bd0056073a20dc08d12561e1400d802d03ea023439e8b09046238a20f5c34f104a02fc05e808f0116006c046802d069a2e5c41d82af0e3207ac2f4873d161207d420d808f011602546b68fa107d235343ee4495907a006c016879b052a12540fa8be11673158c41a44958f3640fc3c2873d046212541968b39042241543e28ce70a6620d2689ceff05e1339e6898d5719cd344e047808d1cc2149471e4ce7880a2094017801b011a1f741db83891cba149471d44959fda339c290849499cf3c9c41a4c6182da06ca41dc08d065231823d9c737107608c43bf44958f663d0c68e849519ce2b6406080bd09b5339e2cc85a30b4e14d416b8d13011a346c692832519cd1256689808f0929339e18687848837106c3e247b399ce3c9c0478d27104a14ec3d98843107a0f74047808b1ab6154420d4d5b805e006c3e283b71aaf0fa46a6cccd1001125625b84951001339e41a83011a392dc62cb859b16e128a61d58a29062d0fd61fa84cd097504161508105057928162d585af0b62283c6738b26940317942bd43238646280429f8a0483f706ec0fd45858b0a0aea694c48b10cd2f4e06c8a1b08122f4a68bc0df1f212cce0e58b329a1f14fc4684d0b90e6077c4694d05924e042c47d4cff928a14ec4a54291852208141144cf9891622ca673c10b11bd1f7e02487de9923171417a4c858b5e266e17682f1033a266c09e457d83be15f2633c055015131662f48180980317742f54acf809a2b3a5e1c05d08c12efe6008bbf178530b62a9851c984f03ec25a4c2185f22e92608c5e702fd30060b88bc288ff2d2446c847f16412fae13581fc91d7166447549718a4a25c25f3c18d01c618aa5f0c2fd040e088a5e1cd6502d6355a5dfc16f1be52c26412873d03be1d82559cf3102a205146f141ff83fe285622f84ee922703d409a485581ea058a422c32f0301074e0e98240892b34a42538d2683ff07fc2778493092a13bc23c80911566244c61789148d73108c78445a1849a097414445138d7206da26bc03b00e907fe06a81ff0b5e13bc249849508be116426b85a10a262b222d0c55112d6025454845138ab22b2a26bc1710b423bc44138171138a256c50c44598b6a2c220ffc5af142a02dc07581ff027a0bf4159803106ca0d8c2f1832d05d20b944cd82230a2621520ffc2fd03fd0c3e0de824b061d07fe50a84ef01ce117c26e81ff069e35345c88c73175d07fe50a80e701d613bc22c845f00a613ac3dd8493177e020c1b2832706c62acc059806903fe18e431981b9108a377c6e98de11bb6062426b48458106062c4228dbb1b86135c6da41ff86ee020c45b810113f608040ff8063031621146dd8bc31b6d07fe04181ff1b26363c6c58d8d00ce06245e1c24d108d07fe0b880431bbe37740ff8dda977f13ac25c81d4975f062c5d74845827e05c44224baf97d604ca5c8c13f1a792dde12e828c942b014c04089ad87b213ba32fc65f0c3d25f60718a1492f7013c75b4977809e04a24bac42106fa0c2a4b8cbe10782003c00a86a6920f241c0d781ad1091241e43f81a9120d25be1bb839892db17a42bd4967899a13a2391c97d189e25bc793872312f9215602f81f48e47121442a47218e420bec4be4721854e0be4390897712da2152390c2f9054e16c439087230b8a081c17682f1066606745ba89750a8225ec4b383c7135a07b43d486bd01fe178c4b785a9070a403c4b849ad9d7226b25bac1ef09f62dc616485e90a2d26b6311822305220d324b6c53d0a7e25d44b3897b03de153c16685170a3a040c1d2896d070a26b44b84b6f823e1f9a1c2c5a3096a12e41c283989303260442d848710ad2dae4c5899f0912218a4c0c48d09162602547c5b1151d2d96746846096ab0d1c1b14b45865a2ce25a0c32d03de2ce259fc2f71db52ce617b8ba49667017c4fd4b2f8a5a148c73d462581ca1892595c0611de92ad601e80f302d6036c0b18ab500e92c762038f7e962f11b45c14a1b86da0efa3ffc0f30312058a270c4e1031e0faa3f0c19102691f7e1b487d3889e0e3a3c0c06d00d2089a2e1c10318890cd619a835282831f7c5f18b2f0b863d9c06380c309b21b7c79387e100d6342c0a08daf028a36520a0c141029637622e1c7df004a0064094810308f2031c06184d90b863c9c3ae878100da3e1415787d30ffd1e064ad87808fbf1f7c6278b1d0fbf1b7c3ef8b2f09063d9a3efc7df018e030c26c8b2f0dbe01bc03584c31e4e343c6f48dcb02821bda3efc02500321f7c094483181a6286a3efc6df1e4e1f7c3f78b17189d1f7e41887df1626031c06184d91a1e3c9c36f806b0dee120c6f481451c412c4e7e286de9063031c06184d91f09170e79385c3163a170c3f786df09061bda2e1c83116262fbc2e180c7018613647938b2b0dbe01bc70f81af0ded20c65898bef0b86031c06184d91e4e2cac36f806d1062)) (q (ReplayFast.packedGroup 6 0x8bc01180c1017e02f405984d30dda20ec33486c5105e1b6c2a086f50dce1c5c0ad86f1020605cc3ca8303054e17141038d1282e7069c0b946f1845e1b1441786ed107619a401186db0a821b9c38b815b05f232d2373c29b0dd91b6e0118cef0dcd1b1611786ed107619a4011808b199a129c0be86c5039a1d8437885410e1e1b6c37346f18116129c0be86f50db61c5a376c22f0156008c3ad85410e9d1b66045817d0e2e1ecc65846c580461f642a087ce89a7008c269881f0a7e2052269c4d3004508be117808b1532022c117817d094e3164055802b00361d1c65f81290e360cac39f875704621b143a78b3f0e860fa43f489470ea51b163ab808f19821d0435f8742845f08bc36c80ab0d8a008c6668ffb0e891b6e0d3834f094e32c418487048db308bc25386d90dda1b6c38086fb0d8608c437846fb8116069c37d82f9177d1bee25386fa8e0b129c05f80bd011604246cb830d069a32ba380c83b094e33343b586c70212069c37dc2f91b511b6e36d822e8ddb08bc2538cb10db7333438380231f761c2236cc1cd0e0232c441d87630db608c43c946c18f261e343c486cd0ec508be671822f0d821b6441d86db0ba61e4c3c687890f1e33043b146db8ba61c7a36ccce3045e1b0441d808f0df61b6c39087330e521b0c36c871c8db71bb436d870c8ddb02343da87690d9e1bb40ad81a71bdd1b6e04580950db61c14378877d034e056c6a746db8116023436d87fb034e3582382c095011e022c66083e90d8e069c6b446fb8e161bfc38787050e2a330437d470d811e1fd43ba86e710321b660ad81a707d237da366c2310da51b0667180ab0056006c360422f99c602ac015801b045e1b060918602845f1b042a78ce310761b3411786ff0e0a1c5437d823107d21b64386854d0b0637d236cc54f0ea21c0a117c83b011e08bc39087330d861c741f4815b189a37dc0d388270e3d08be41d808f01161b643768095045e1b1c3be83e91ad22f640d388270ec508be045815b046208bc6a786f1034e209c3c946ed8ed208c43de46d99076023436987690d9e056c6208def034e209c3c446d3811e022c04680951aee35541f4815b0ef91b3641d808b011a1b6c38587b50e5202543fd8d61179a069c413878c8d83338c055802b00360494301883b0d821c2c39487fb19611b060558ce3003600ac09286031076023c04686c10dfe1c1438a86fb07d208c417c8e528d8320ec0458cb106c21b0436687d70f7a1df43998109012a056c69846cd907620941f487208c071d1c37e87430eae0fa41b040ab81560ae4047802b00361b64666860302d2048c1b086d30d821afc36646d38c06041c01180ab0db2006c01582b902d2048c1b08ae9199a008c67186c1091a2ab43f9880b07d21eda360c6db0d9e0fa43784361811e022c1b086d31bee05c46ae46038046022c30186c102fa32fc081832b0dda256c36346ed8046180c3608cbf0656022c0be810308f21234277895b0ee51b0636084850e11180e05580230116180c376817d1d16398c0ec8a750e25180e04586030dda05f23e3c49309dd1bb60818b388c07008c38786030df51b6636c80230572006c0158129011605f466486ed0dc61b0424587068ddb35643eb46e38da6152c65846d98db2008a369c08f01160d846d040ab804602ac36986d98572006c0158129011605f46648ae88da7008c3f8853f01561b4c4078ccd057200ac00d81230fc62ba460681070de21b3437687350f8e1b6436786e3048d303638187150e261cd43e387050e1a0fa474487088fc71c2c36d810715d11d461d2875119e91b4e05580230fe215043738ae90116040c083817d0e1d02ae01185c70fc602ac36947e380461fc42a082b90056006c4078123181a1b9c24287e2981b11e460687a18f421b3259fc3ab0839203e01187f10a7e022c62c817d197e040c19582bd053a0b043bc90410cd11fc601186f5101e2ce4045810302fa1fc259ccae90045210e011875b0a8214fc3a787410e6a1d4a417c0230ffa15043fa480f890a1faa3f8c6f5020e1c5a3e3c49318191e6e24984628ec3008c3c785410f2919a601187750a821dfa269c53d0a8220ba0e6c32d167d02ae242848b0f8d008e0118f27039a02ac40044a7999a022c015801b03d7049454c8128839b3c9c0e6871903d60a6e1988cbe83d73c9c01181cd03d61e1438c880f0df2022c3b0817d197e040c197873d0f3606bc7688995167107ae68d8718839b3c9c41e8f270df2008c40781a9011a07346f781eb10761e14118873c83d705a437c802b00361d8409181071b2d073637c880f035202f40b481cd094a0304015801b094e056c3c2883b0ec2048c08384d31b5d07360b4808f011600ac00d8df702b60d843c2883b024502ae06080bd011e0732011c023018200bc05583cb05360c2a055c1eb0e7a2384334808d015519a63cd8ce30f8a20f43c282310cd220041f487850f3602fc05e808f011a0d3419c8e5a8cd3023c25b87f1097a0ce479941eb907a15644214023804607ac17d86689673022c0468d4f061a35820f5c02303d61f761828d9a83d7008c0f5807110761e1417c82070452089c39e827f03b22a3441e40239fda07ac79380230f360bf4038801b005a1f7414a822b15aa07d23eecf270fb9008e1a78f270ec200bc015801b005a34742e282071e3e) (ReplayFast.packedGroup 6 0xd44378830f042234d218dc0650de21a9c69880850e6a258c339831b1a7e1d0e69986a10e8315b46a5431b8de20c6c6a546a79a62062469944c78d4e131c69f4737894a185c6a246a78d621a9c69b87370e7f148c6a547379a62064c3538d370e6a00c412186751a711cbe099872f1a651cd639b87211a76098439a473784b600c469b8265048634e2383c1951a611c1609b813c8c831ac42b786028773036c0dbc15100e905761eb8620826f1ac43208d37030e0ee469981b71a0e19443828d3f033a06846978c731a921cdc09b8d4708d609b40ae4137836e341c09b8d4307ae032c05b87068e6f194435881371a86190469b8187016e051c5c88d4707ae327c10f8d351e8e34ea382c6b107721c12399c3d70e0f0f2c01080808e0b190469b86b10ca2061c13585488dfb051c6a341b78ca234cc35883b90c8234dc0c3873717f23524135825f09c634fc3a180790c1e190c1a981b68d9f198c21546b181c634ca1dcc51f026e350c1dc8d071a661ac41ea83d71a9635046a384e50dfa04dc6a189750c8234dc032818701923514367836b08561a6c34b86810cee2c741328d35180a34e2358c1371a86032c1e743b98a3e04dc6a1818701961ac438283cd07720dd46a28d4101123ee2358c6411a6e09ac69f87430e8a1ac2382c51f0e0a351c399874100061cfa382c1371a86061c1e98d4100822cac37ec0890e0d04de3208d37026e34bc0ce8d3f04d634cc07186fd0e4a341a37ec6411a6e019409b8d2f1a66038c6988085030e067469f826b1ede183438281371a5e34c404281870c8234dc0328d3301c6067469f826b1ede3dac0cf8d490e8e351c2348ca6826f190469b8065030e04dc6a38d3301c61bf42388d49034234fc6988c7304d602147b782451ed618340a28d070e0a1d1e1ec8d4b0ede3502382c6411a6e02dc64f87468dfb34cc07186411a6e01940c38d31010a1c1437e8f6f1ed60f0a37ec6411a6e097c69d8d3301c61a2c37e47058c821c1469b41379a6611b43208d37026e18fc3488ca6826f051c09b46fd8dfa341a3a3cf8f1a691d1678980788e87067469981451a5d1d063208d370e6e352403c86090bee30546518d3f033a34bc698846b18e61f8239fc7330c8234dc03281870ca23ce239bc6411a6e061c0cf81a11a5e34fc394cfa31a651c1e4ba8d448c8334cc3958641028a1c1a378c0e11a6519063788d350e521c74683803f01ba34f416e8d2f0c8234c2358c19d1a661ac469747358cf234fa399cd4702a234ca397c1450e571c7468347298e4234ea358c6b11a611c861098d3c8e3f037c59543718a4a0dc21f7c36b07dd1c7610b8d3c8e3703942b884388acb15942a247178ade3f2238ac7151a5d03f607e897e8e2b0b9469f471380d203ac067470f831a098433b470d810e099c7b7470b9e2207f2384c37918d91c1e69e82dd1a5d1c162928d4a8e0700fc380c0df00ed150e2a183c08dff34ec37ec21f1a790fce07283f28df7003c6a546a785ba34f22a1c5650a851a3e1d78d428cf30b5c69e4675810e3d5218dc523063619460428d308637097c3538f470372070c69a8d39063218e418d890a8c4b087469e44c785b234f2262c003001a19e21b3c08917f10056202901c801f0d9c402852104c615bc0728067001e0f043478f6b0ca2196c34d85430a8a2ee42188bff098a3dba007c56f04c603942908067001e00541e1868f1ed6194434d8f6f0a8a10c4262c33d098e3b9200ac00f0ade098c0728067002a1a6c7b78431098a16f419e85f2802b0054004856f04c603941b3828b0a4217dc306807703f2341c69b82111a6a092c31d8d3886cf14842b780e50ce219d47b5866310660f0c312843106ce0db426184051a8a0e646a446f1841e34f2376cf711a851b9e2a88ea88dc70b2476d805b02491b6e7e08a7a8db3385c68a81491bad1b4e4c08b6a8d9f10342038d448d53037c35484388d8b0da441946c19f262df209bc18b08da04da301c4e5086114de078824489a733ec2968ca4894f101c21c854b0d3228c41f74439880e10b21b0c0df0862334403a429b8a46148464e422f987a10b20ffc013077d05f621c84aa82ef209c197812682e703ac02980808157081c1144023811602ac0b9829b00461d1c3ab84a702fa1bf465882310e35008e0b984d3045e008c045802b003605dc25381ff0ffa14fc3d287f90a6e29a462c83a5024905de269829b061205da14dc17306c220ec3b884a70536073437f87010ec50d860b980ab0e8e1cfc3ab8ccd094e3cfc66486e30df905ce055802b003612940b983610e7e180c68d812286c305cc269822f0046022c015801b10761dfc3be853f0eca1de40f787350a6e29a43b48c59074a0fa437f812506c105ce25281730d82180e045817d045e02ac42186028d8305cc18484d302ef08bc01186d90a7e05dc57085e903d707bc6104177811605f4389882919ae1cba0b9c22f0156022c0b981770eb62a6438b417782e6134c0558023011600ac00d853f02ee07aa0ffc1ef09a505de04581770dfa1d4c3a08c59161505de08f87030e2607bc1d28a6882e7040c18484d3045e008c015801b02d2056c09181250cd21b1429f8ee702ee05cc36780950d8505ce33484a502e606a40ff8b410d8107fe397872b0e3e13ec0ff894e8d8b1cdc3d986d30f8119a62a98b3e89a7))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bf233ace9310dd19863308b870ac62e22330c5590aba2e1232fc09504b10bfe17f848509162a4a17fc88908fa222a13cc27905fe2a5232cc32b121519467068ddb028a3462320c047071e197c04c463d8b0a143218ac0670629189609885308c370a4c1b2460780b6089a302c7b10d96313c242879e8a5b062c0d94517828a3d7a267c14b1569131e13b85051d96007c09143a1874230b2262c091049a28fa243c38107950f3600f803102490eb61628c7c86e313842fd83b886cf05344be8f0f12310d460c0805502fd0cde02a80a28637133c25a43158c0e1b12186c04701aa05b430d816285ef30fc28c42f395f22d6c61f8dad0f4d0b7e1d6846485b7069c1aa42d58a2e17a45d242899ce239641868e0484f70cb41538b4505ee26dc1ae427780660084091427184e2042408588f884e3249408389de847b3dd411e848b091a2bea007c00f1af635c41258d7884d7252c0838a0e848b17a41ae423d9eea2cf47ba84891609082e2b5856f1cd907ee59684c316a507e63d68b5683ef0c9c1af414f83ee232c456847b1175052656e81491b22053c68641498292050c68441f783ee201c45141f7890e227a0e8c5990b4e0bba0e4c32f06bd070e132867483772acc36c419b8bbe33f41a64167873e119a09bc1a109b104c62d2859705d902ce0938a5e815b03840fc4039809e2e82007c00f1ca2093c717400f84a20934716400d81c619da003cabb19362af45654003800e08f469e80031a96059c69781c31a0e34cc0a2800f01a2003469a8f9d0c123c8c1358d3f01762ef45dd82db05a607ec1b8851f0d1d0036001825f043234ea003c00f038603b2001c0031a6e19e40594003800634d40dd877b000634d40e187031a0d000e00780b50386341c00180ad001a18240988d41000e19843068f050d2200e404380891a722ccc6a240398386341c00781671a5e04c46a08c8101a201847b789d9007235243dd8d4314261c02003c00d0c1207dc0e18d07000e1c02006c1c31a0e059c697800f01a20184791800d04e219da006c00d03ed02b60b38d2f015a09c400780d10386341c0308677120502b60b38d2f001e03440e18d07015a18f2059cd3f026e34dc32881671a5e065c00780d10386341c03086770c1202cc0988d408167059c69781970386341c00780d1016a02cc0018bbd177634f416a82df033634d401f8b2a83370724384413782ce34bc69f8197001e03440e187291a0d003e3538245001e34dc12f81c31a0e1bc403081371ede066c28f84c48337003c69b873f062904de0e18d07048a003c1878d36826301043804039800604dc098831a801f003c122856f04ee34e4043827b1a7e096c05f806d0de2070c68381d11a6a072437d8d430072352410583508073070c68380610006066c595867700721a5c26341d1810e018401f824b037a01dc3048611186e19cc7598289066e19da007c06d048a09fc09b8d4b0046033c0e8800f1a85091669d8d4b047a148c12281c31a0e01b469b86b105e634d410c8d3c85e707ec01f82f2848b008c0e18d07026e0f3469b826d06ce033c35882751a7e059c697819704890f36103823d0386341c09b826d06ce26cc69c86b11e9e3c8c30483cd0c0a350a1e6c1c31a0e01e403b804102ce3504640837507a60f321b3c26d0386341c35886051a8610942108d491a8a1c1c1b344c7806e0dd41be8d41087235120fcc2631edd070e37f81c3000604dc0fc831a8473097c29283f30d363dac3068a7e83f3097c3788d4b1a66062c0fc89711a8507e611c81f91a66062c6a586f104be019475141f984be352c044800d1a8a0df421083f30d36183447f81f884731944699818b0c4a34cc2728d4709c6352426e86f11a9634d40dd82391a861eec21283d70796126c1bf84648473149478c41d19a7615c437884211a8a131c0e481d11a6a08e469c44c7884235142128d490de2000c29684c70e5514b60cc819b0e29131e030808904c61c5c5958c8b00720dd475543518e42109469d830b06ea3504020837d1a8a1d04354430f84be17dc306830e863704f469741678e0a000e69880031a860c6c69b852d02ce34bc0c880850e6a1ac42a4431b8d6202140b38d2f03221cd403186271d5e03bc39741c38e3a34da09cc60f00f1000e00184251a92059c69781990d6203bc39a84211a8a022409c80630c56198c6a5856b1831000e01983cb02ce070c757860f0636341c0018d3b06a232041e98bd11a810d4637880788637070c31f866307ae34cc6a38641000634ea187cbc9000e07da0e1c1671a5e070c138c1911a61070e0b38d2f01de04cc0e18d07028a34ca122c4c50a91070e1eb86fd1a65000e0b38d2f00c61cd4019800304e609d41388d371a7e34e40cb808703861ac47b7400382ce34bc39a80ef004a00ac09b80cf0e2603446838d33028a062c09982451d5e000c3078074847b1c8469b41c38c1a23fc7a74167898e0c3c69d827104e634e469b81670cb2070c28f8f4e8387059c32c84c7061e34ec1398d3704e234e40e186ed098e0334019830a82cf34c4263830f1a7609d469f82711a720c341398d3703861a9c066873501de00cc7be8f21047a059c2a58736861f0c6c69b830f1a0e018469884c704f634fc37886a7010a1cd44b186730e850c3e69884c7063634dc13d8d3f04ee34e41868d3f1a66) (ReplayFast.packedGroup 6 0x3a4c58143df87020f7a3d9c119006d1ec617e829306c507de1a181f68f5717742838a8e8f53121423e88a48d8b10fc26486c48f4f13243e582ec8c4b1714312479f8bba16bc249881318ca1c1c1c280f88c4b09d4312445988b21e7a3cbc5af0bba11043cb871d023a09b23d2c4cd09d51e7e0f2877e8f2f16bc2ee84410e3a11941d3839f072e275401b4795868e04f20f2c1e5189d1e2e1ec84648e230d0c17e87108c0f181c091474b8c4607b419485b1055e177c01185c5040e0bc435e806f0c0a1d2a3c3c2a7039a1e0407b82f08f0305dc5a2477f966a3a4c462477d924627123aec03f1eb51d5e0d68efc8ea311044a847458b5e3a6a392ca7d14311c564ca81788a170e1c2854709959622547498aa686430c84362415b82b632da37dc6fb0812101c6be46fb9ce610346bf46f7911e121455046f3844e1bcc1114173844e05cc11146f381d60202374c5a315a1121e2d185a7090d1b966708ac88dbf2afc36ac88f1d262a82365c11f0ea50dbe149836e8d9303a4053401980321dfa359c0190ef9111e00c84468cd7006438a466780321bea17bc01905ed181600c87cc8c07006438445c18032271a2bfc019187d0dbe00c836e860300645b242f380320bca156c01913f509b600c88f4846f006415641bd803222da0bbc0190f51055e00c8c78819f00640674037803200da0a0c0191d1903f60d38356818f077c31e40c5870e0f945ee40c3887e3f0a05ac3890a15025e54d857f157d01be00c85c080db1d5c3a8406b8bd205da022c045049e06f404b866b046d01a63598602804f006408d8952804b03f409e40199e4e00640638069018a3d3436480c302ae02d403587010cce316200cc019004e030c01280c502520c0c3c0406b818601b4035900480d329cc30240278c0a031c0378069004e09b43c5814084db009c30280c300de01a4181814182820f7a013c0c305fa18141d2806d00d2006401386cb0186031c08f81cc818f009400c80c7024603161808f2b06022c44061806d0d920a540378a9f0189031e0618303161e031c36480c3052a2c5441f40c781860c0c3648b45161e031c00c80b50d92030c0508295018a01a436a8e151b0a09b469146d580da01ac034865084db09b439246d186d20e3a355c3690d551b2e0fa8226818f07bc06182950da21b2c06386d18a7a150441546cb81860a540f7881a8d9301b40348301045118a617e8228860b15445da430185fa030a096c32f06c90316379855d0dd1030e18080c30c52031423c812c8603031436480c38d96031406186d101860c0437b83050fb6042c17c875c860b1b2c06280c3060a1f6c06289a30fdd1b4617c81408d9718a43d580c51e4e1ec4364c4791cc50c1618287448c5301b40378532825b30bc3f240c5825a18a406286048c5318a406287aa825b04b4180c301018504b6096806900de0f843d844d9870e3cd2096c12d018a1b2a096c0c50b6e3a443cf40c78a7e2042062c06f00d20f82061c79700de01a406180c70da2136424983df025a030c37b8797018e1b441d286e51aa61ba4036806b20ce031226cc6df018604b437b806b00da0bac199902f0da9031e061812d0dee3eec36a40c380d601a401280190186031c226812914bd031e0618797025a1b240358069018e1f6c0a08ab30f0d031e061879700d601a406381bb0283124c0a040c780d601a4012801902522f8c0a440c380d201ac3ca812d01861f6c7958103198e1fba061c797025a1b2406380c300d601a40dd8e1509261b7c0d78dd70f4a1fbc23884d916511e960358069037611e45f78f248f2f04b43d886cb00d601a43cacbe303751e2e08f833108ca169c165478780da01ac60e82ea8e8b12640a046c98f0e1d143cb85b50f161e5424286c88f2b1d142e787968f0f3c9c3cb8b130f151d163c3806909321d123c9c033004a1d4c4998c208f1f33945cb817102d635423b4c9bb0ed227ba3c6c095000512ce1ba83d501760f2a1c1c4b308460e0a3c4c0bd10760d3204dc409085630f404d477f9d1a11920a7c23d029d1df62ee85a9088f112422380368ef715bc73347798ade10c23bacb79169e11ec59347738ee606240c88dd48ee737b46e847718c663c2c176476f88fa200a32ac0850ca91dae23587048e4b034c3924769899227923b2c9b10aba26aa293c24d0a4d1d8e1388851021a21c23b0c9ab136214ec4d24395872a275a3adc03d01b6052c03a475793422ae424188968ea70be43f3475193422aa229cc4b91f0a108c3a64487890e14e23a7c201044d12262448ae48e8f00ac091474580de0f843c34743800e39fa084c7431a0a042408389e08e8722b4429810d10e51d064e189c4856b0a7415a473f8bd20e1428d4737887e1324239471383121c4a39ac1af13b9180e12f8c6e899f0624267437180820dc22d0c0e30c05035e06b85a08a0f168c510423f8a0e08fa1f7c40707dd135e06984d68e5f11a45c1472b82d61ffa394cec111d11c864578a568d7b007435e42ff85fe1f5238ec2b112411c5602d8ed28e27035463047078246049c02e87768e0b0644489470186b217aa37fc147134d1bf62cc8fa48df7047408b87cc8de3125c41646ed865e186a36cc3e3121e0f8233ac67520991b160ad84ac8ceb19d44f446b185fa0722354c20720091a9e19c900e8d1f10dc57146798212)) (q (ReplayFast.packedGroup 6 0x6bc49c4445997615241fe43b780ba0eda190c2ff093e39fa16fc5a7088a110c0bb82cc85a713fc67a42c78346088a05fc0bf0f110aae16982a70b8a0be410382ed05e2067401282ab065a0c82155c2a70b8a0be410382ed05e20674155832906410aae15385c505f2081c17682f1033a066c2d88ef712f20d3406682ab0642121c16385d10b8e11e423182fe85570be42588b01044108de15582b905be08da169c0250b8e0b4c15385c505f2081c17682f1033a0c8419683291dee02ac7f683d71cfe14fe23c84ef029d14660a7849d1cfd0b4e16983030b8a0a9c10381cd05da0bc408c87948a070c0c19685a7088a110c03744ff874e0e5c15c81410f350b4e01285d108f21714153820705f20bb4178819d03363214281813d00560b4a246c0250b99122e24987771026259c65d839707f912063b78b03091622e2049c481091a024a240c8b30902231225bc39f083d11f64f385a48407080c25b44518a7a22ca0fdc1fb09823f3221eca970eed0b5e0ea84ea83e3049c00141e984560b5c112402583e2009421e83a517c6008c27f81e908c110f6228843d0a7e14642e44451887a00944a3853f0ab2235221ec721087a11442da85cf090a158c5a544518e4210f428c8e93168d10f628c872111b6158c46b42d5892633d427f81e9888611140f441f188fa10f401281f10a7e0b5422882f9054e2dd47498afe88a3251c4ed42d59ff611f20f8c43d0e42009416a89df05f20a9c5ba81f085ab1c8423e802509161cb417c82a7168207bc31184b1175207ac16a8b710bd2168c26a838700ba049407b8ab705e2081455284b50e921142396c0250e4210f44a38a090ac619d223ec7210a3211f4455853f114d11f628c8025087a11f429f886d0dba22d417c81ef096210dc7fe443d887a14fc28c86dd189d14664a38024887b10f439087b508f910f621e847d8e4222ac3908c4f08fa22e20f8cb1f164507a60f881e9006d13fe28c85a308c113f627e84ff05711c864768024837706ec3988d871a5637a44188e06816302c466c46e18732080a36acd1f1b8a052c70b41e59d9603e2012c02503ca1b843e386d4804b14f437081e5004a16d43e38aa31d222242370c6e10b6a173c38ac7a919f22bf236ec6dd15fe121445346e18a7a00942da86e115fe3a4445346e18b6a14f42e786dd891611f445a46d784fe25b20f2c6d70efe079436bc53d004a175c29e8025189e199e2468481116909b61cb826c8baf231c6278485166d027619383430139140614a85008b933a4c55145a58e5a2d422a4cf85084632ea1a8c351014a2112280c96d06b911ce19082f088b302dc40b43258b5e177422085a886430a9c16c813d01ee0b2a169c5a30a02118c15cc1210f6508265e18462834b0694432848513a5069623e8d28804b00946274051820e069c38a4025804a014455681a480a3081c2e282fd052a2f8405580510642174c0fa41a5834a009454482070b8a0a9c17c874b05e20ae417641a5834a082443f896114b908260d28fc51d2622020d2c1a51342313a0d2c5c7040e008c1e38c4f0b92053c0d282091162199c4948107034e1c544c642098b8e053c23c848d04120ccc2eb8a0310921e5c3904209891a1b5c2e3814f08f2171428f8209120e21242eb835706720cf419d8875055e1b7442c84d10e620a0c2a48e0e8413123423c85c704121e5c43a87210672280a0d2cc4f0b8e053c23c8459004a17142b48481090a2314192833305a6169442581a508e61b762ef85af0882204c1c285a8834b0ccc242848110ee0d542408485034916961e380230f2e11ce3988ee4864b15a4239884b0b4a21dc157885b03be0c94116903911ee22622d2c33906aa069637086dd034a06ac74f8f4504c63ed2239c3c7004608243cb88770e623d1222cc5c7040e17146278479029e116417682f1033a04f407b80ff08c511661e38023037a01f41d383e2864300c415882ed0f2a0bc215cc19d15ae0d32012c4590a7a15040128b471d26235a062c4cd019d00962e284590a821edc2da82070572009455389eb117203147fc8b02804b0ae410385c508b215042e38023004a0bf419088950e8212143c384730f562aba190c2b908b21504011802505fa171410383c70f0e21c424287cd02d21edc190879f08e627d2190c02305fa171410383c70f0e05a44ef82711dbd009622c85410f9e3a4c01240c5854e0be417682f1033a04f407b80ff0f35009615c87cd040e17143db84590a8221c42d882a705f21d2c17682f110c221ec0ce819b027a009407b80ff09e20b3476d88db03b208c481c889b0f361dbc455843708a203142a642b98f9a11642a083210e220ae4515829d15de22e2239c43f0b8a1e9c26485a508e50c863e684590a820ae453188b9020e069c38a8990857311642a087cf08b215043db87cd057205a42e285b5189e11e43b784850f3e2304190887b055e132421f82070be60ccc7f68c91077604bc23b4321887e1f3419087b68f9b11642a087cd125e2a9c45c8c4f0916199c58147cd88b215043e68e9310a11f3622c85410f9a1f3e74988948f9b150461786670edd1f2e4ba83dc8f83169c0de87bd874e310a239c5b5153e0eec23947b788b215043db8c4e8ccf081c2e280231fda14c42d1866708c60f4c23247b78f6e2cec24288c88f6f123424088b88f6b) (ReplayFast.packedGroup 6 0x268475641bb87b2118a0d1c7a70e61067e26881ba818303040e782eb0263067c7c240c1954a12d2046c2ab189e009417c80110182023441d8617017e0a22060c0c103da079c0ec8c4f034611e4012814108c626f41c382b90a221bda060cc4f00220be40d18479054e12c4311812102320ab40988481017a030416480bf027a136c0e884e908c2024c285841a89030be46278479034612c428c82b9142a2682156c4410eee12e41bb82ad088a08041cf86f286f3199c2eb42c98fd6121437a41d7823204842d8803706f214620d1c2ab090104c610082230592068c77b813103ad120662785c70e2a120423f85b718a919e60d781a712790fd61fa85ef035e24f230dcb7f0ac62df2301cac90ac62b122f7c88507ea24422e9c551096d095604a825485730e5c15c454791ba156446f432d865a214a283c50708c514ae4e58c268a33048418043af947a08c44d2438187023aac1d7450395b63b7c56944ff83b21432244cc9308b5121e5c0855d16f9116e5928af5204e2d321fcc2cf09720fe43a6445391be157446c444390ba15744304419969e2c9c347894a87eb06a40d38a7687bf14ec46f42d382820b4a196c8cb035a2212185c48716da407c5a1430396e6130c5a442c9819202dc14c42c391ba230c43e88d3113a3304431427b91e6114a0fdc53b135507364d8850311bd057e43088ef13122674244899680df07ec0fc4011865a0c0c6258010804f237444e88ad1f42234a008c1cd065a0c0c30d82370b622d140f382c3002204540e4812d19d6009c1a38345041a086c09e80cf05e20f142ca83dd184a3a6c6558c58802301bc277832d0606004436e802b00de186c5a282c3059213fc1a28347019e03ec0af83f51dba40fc3bc810308f2313c13d8419070e110a13dc42309d5057e196830300221b74015823700de2d1416182c909fe0d141a3861b019e07bc0af8519168a07bc2aa8303065a0b0c00882c909fe09ec295882684f72d140ec81ef00220c0c19682c3059213fc11b827b207e11e436e815f00560d141a3861b019e1de476e827f04360f74210845b0d8e313c3b28a8d10f900460378b4503ce07b40f7832d046e0c0c1ef808f004600444138555073e1db2008c30b002114661ed842509d1140e57b8b270cf2252a27fc35d041a0baa260c47f0f51116e3d386fb15d506660cc8e028887115c5828927161a1b1451143df846e13fc2818cf480df01bc0e642cb893a1edc00c406f865a0c0c625806f004a0b2a1bec4d10f65047e76e866080df01bc1818edd023e1462185c52b0436151a037cb4500de0cb418182c305921b7407d830b068e3b740a7849d04f607cc3d6878686170c0c2e98b4480df0c0c13d8b45058608dc2d8837d07be0e7c775806f0b32167c2d184430182266c1858a4e87bf04641be83df0b6608dc1838303065a116c01180250f020e5c3bb835f13c6416222dc11906fa2d140f680a907be1664181832d06be0d1c17481f30f990f7e181827b168a0b0c11b8789068e04f4178820d042217bc1ef80c10db10f7e0f382370b621e0430183de86fb0464181827b046e11e422f849708b613041be85b30f9e172c330437d86062d14161832d046e1e241a3813d03e60bc410887d500461e043da837d18491f5626883031d5a278c74044c1846e125c22d811906062d140f6832d015213042d9835f06660d1c17481f30f9a00944f185f28f9b0d941a7821b0f99174e2e982ea8f9f009433044c1968a07b4054830304f60b0c1a78789068e04f40f982f109a208443e6802505a3130416847cd89a21e9c3988d891a5a388c5418e088f5b00943d6879e8f6f0f6411441f383e612d23dac77908311ece4f18e7c8f5b15744a288d916422b945b144c18aba13023d5c389164d1ea65b18cb3164113065b188d909822dca3d3cd231c3605146f341fb8f4e07ec29d89e68f4f07ec29d85a48f3f252c5938b6911be12245bc43f787ee12e2260c4c116511db620b876d06c91e2617685d3841a0d8a022c16d0089152e741854b1cc908de1818789065a174c30d823685a3237c1688b288f2f22ec26488c28ef329e41b245d3968a174c3cb80ab041a1de23cbcac31f291e5629185211c891e4e6c18e33049e395a3c4c5d30f111b1e46d86c711a91e2616585c705fe127c0128787860639fa3bfc033004204923bcc32d054e1714176834708e70a9c2e284728edf00f401d80028edb15544b4841887372d0c2648b5c85a32d3c2648b68846f327c040812105a101be196850308c2118c1cd8119046e01ba3b1c56b0ade39aa0fcc7ad03f11d2e7ab89a885970c0c76e866104f70cb415385c504f60d1c103847283f32cec26481f885930b24165805b1d4d1b1e2ff88ce85ab0e9416a46178eda121436343ab94520eac2a98a53083e015c05080bb0c2e3b0a302c441088a0ddc25c45c1986618142e04749804a3bba3a0cc5d1f951cde1d58c448e5b16e4246457f823a045c2bf41e583ca0492138c76304e222aa334c1ef074118962a784d489fb0c5c33484fd1451121e243901b110629c211bc5a7046d09ce13986248e430cc43c9471781ca1de2387c5bd0e6d01ae2f1806a8dc7038c5c6468b81b61a2a167c443059d17e603085f88dbb0a9c37145cf84c61c5a262c27f09891726070870e801b063c006447f8dba11fa243c90d109a))) (q (q (ReplayFast.packedGroup 6 0x45c062803683cb1ba42e281cd040e141c0f2846103a227c401b83750b35079e10385c5003a01f41d389f1044e169c4c141d1856603dc0e841e5803a08242d389f083af283c29d8a0a83a3081c83241cf98ca311425083a7072e0f643a7803680b7016c0fa4011802241920b9c173044e1bcc0278464839b00c4158820113e1069613683008337334403c41998f96105a0cac09f0745060e650822682ef05dc0cc8dd282ef06440ca8de482bf16545d8413b81ee0ea2092c05b12b2048a08dc1df04a5046617e82070d5222fc7c341158ba216ec38a857d034903fe0078878819b0dac25340c983120c3204dc0d9013502fe22081f2816b168c2bf8464812f0cbc1a8408d890627e2013c02714d500ce46183e9113900ae39b83aa804f0d2442d84851319003e013800f06520aa417c85c50055003e01387dd001d00ae10390651db6004607b89f0801f009c17c802b001e081c15390650b8a0bb40ce813d089207ca007c02b05f2009c007801109a2278c15385c5040e419417689f1033a02fc77b8031003a00cc39080f701fe0d3462480cd1ed2025c046814f0a9602d204bc2cb094100ae04b8011004e171415382f9040e0bb4832819d001e27c423986b50056007439085e912f23bdc050857b022a032454241158a8e15643c88418819326bc5c488dd12920a1467340978022009c2e282a705f2081c1769065033a066c2d8899b13e21ad42d1801d09621e6c77b80970155009e17d8026818b111c1fb4027875e23dc01340b592922d9c5928ae511b9009e17c80270552188c05a81e70cb1009e7938026812f08440eb8080804f02d4365833103d6003c61081d9004e1d4c0818097047a11541f8856308b5025e04b84ee818322a436c4097816a16c400782f9054e0cc40f586cb0ea6040c61081d903ce27f404b8115023611e40608297019215cc2f0811905720f7414889750702166418d8ad9018a12ea08cc27b0f3903260ec841a818302d400786cb066230840ec81eb0799025e1d882ff012e127c72f82ad06f102d605a8329030502d67938119016a177415385b101820c8415581ef0191030608c80b50b3227343bf817703b2165c0608119016a166425c89cd06ee253c010803512ea2b642d9800f0206004416987770276074423c815f0cf204941858e1d0be60c0c29084ae82ef02d408c8599139a1dfc08c80b50b66003c633810301820044245844503a200d40af8f3b0cf2049409d8e0b1c22359c2f9824f0606158c4d7413b9db23e12092c3391275046617c8edb0962003c0ec81ef016a030408c8c51079904861a585f28233003c25880110882333404684650f3611e41ec839702ee046452f888510a622ec81088ca823304ec0f940c983da0792060cf27001e030417f80c9012e046408184571535046606082f9001e032404b83b1093e0bfc25881d913fa12241bc8e5e8193030405a85dd05f20a9c0f781eb059a17a45838288818302d42ee801105f20a9c00785b10242046409283210b660aac0ec8abf018208342bc80070dc9030622080c10192073c25a83330f91049605a81ef03d611141ce873e824302d42208538816b3c9c17c8121016a07bc007848103b2040c301841b039a319c3bf8401024a0ae610d8578824b0f8c37d84790a0502d66108c510022003c2408103024202d417c8c210bd2048400782df0902040c00882a7024a0bcc26a80f716e20bbc4bc8c5105722eac4d6822a824b30842f4812109020ebc09286248513146c2cb82c88243003c16f848118ce040c00881210556079c0f782c308ba0b4c144445d801e180a155c45d18410a264f184d102be19e41558d6b051202541a585f313922952240cf2705f23b6c22ecc51075d106e1c382ad0c350f361e68486875f003c33041cd890e0ebc20d40b5816a07342ae84c087e32d245908af307e22dca22acb4316361bac5b6444b8f562bda20dc50f0b0613cc22a8b20879b0ab41d7c6c10bfe2e2457b8fa1164d0de61d78b7e8643111448f8cba8573053c15c879e85bf20f438c87850e7a1f143668800859307ac2f485b10e5213520e6c1cd11bd0ae613d8b250aae2c82156c50f192613cc5c242ab8cf224c449e84bf126d0a264c98999133e081652d8fe083a3074444240b5816a2a1a0e6c94b034e07320e8c863113a214c3ab88ca82bf057c4b240b594f62a0452a80b514b1057e4888a550bde3bf2017c3a71889003e017800f004a171c17c81ef09fa19a4190400f805e07ac2f4800f09a9049602e8ac6801f00bc0f782f9096201741538ba918ce07ac2f48623004a171c00881d10efe2c1c1e681251e7603ec07b852b16e20bbc1788979040a15cc14c822b001e26b41ec86d30ec6057a0e8c02f03de0be4258845f074a009427781d0805f0aac17c802f054e0ca434a41d792f20bb2046c2df08c500be04688f7189e0a2423c81d70f8e1e8437b8025005e079c0f68141055900be627828908f2075c3e386f7004a00bc2cc82ad88c20e1c79a8ebf1581075e627802501260de427984ff0512313c23c837901260094017859909b21182017cc210bc60a2417c84b10232313c153877113e211e410082f916de009415385b10962319c0eb802f0f4214142d4845d07c6085400786c3090a1c9a144c025051207642da85cb0896338438a4289984217a42b9808c83a3) (ReplayFast.packedGroup 6 0x17141e382df039a06f41a3823d0d6501be00885791dba053c17e849d0cc2009473f406d89a201b473e401180ca011403e82fd00de0f1c10381bd002201e2037c5af00ca011403e8edd05fa01e406b8295042a40fc03d806f05d60d1c38080bf02ee0dbc2d7870106b213441368eeb03020f5c2098426817f0d1c199821b0246323c01880bf0c72134409080251d0238146c28e1b151605b4164406f843625ec09880f71f0e2114567839f1dd611e41eb80dd13c601bc75640dd9c9638cc73c86ab1ce9035e47080dd01ae0bf40328edd0b5e01ec07f85b3091a198206ec0d705fa01940228edd0b5e01e41b183470d6a2034199807d024603e405f85b3091a048206bc2fd00ca011403c85af00fa08040a080ab05c20b9c2d484c7065e06a476e80938e92198203cc5af00fa01e4100807b051101e60a081bb003101160328edd05fa01142e28207039a089c02d81f503ce01e2022cedd05fa0d3c022814f093a347c03c812702d2024c1a386b51c2e0b346f1409380d60d7a03cc14f093a347c1a78dc51c021adc70b404585fa011403c829500ca024c06e83470d6a04943a280d702ef07ac2aa40d782d20a5476e82fd069e134413681c302ee0e7c06b4125824a089a06ec2fd05d61ad407b81ef05fa181a049c2fd069e024c1a38359044e061405f82d281270a5476e82fd05d604c4049404580f20a5476e82fd041a03740818045029e127473f8e31004a115408ec1fb03be075a022d03f01ba01e4106820100ca18cc02282fd03de04740d2845f022e00dc1b783c507b901161498edd05fa240402283470345011614989011dba0a5417e8661004a39c470d8d231cb238d46c28e0501b601120d1c36f0a921d2426889e30f260a5a06ec079041a3b7417e80dd029e127473f8e31004a1b540a4cd0b10c50406197817e81bb01e410682951dba0bf40498131039e1104159810081270bf42688661004a386c6918e811b92052c398407985fa01e4114407b8b3207b203cc0ab1dba0bf41a782e50126053c24e8d1f1bc601e40938169059a385a03ccd1f1cce037403d8149015e01e430886730ef60a3206bc02503460ab2049c2fd0126080406b41c389a20b42049c0ab05fa09ec77682e505ce0b8476e82fd14be0d3c169832509e208ac0ec8453004a143404940d780b608aa055c2fd06c501ee6f18d1f0292371463b80f1195901b63988769021622f2032c2fd01ae0d1c0328207015601b41498081003a04f44068ad080db02ac06b82fd00ca01b410383471dba070c83286fd15560bf40968869056601ec16b81bd02460fe20e1c2fd0b8a073409e801d03ea2f82055c0d705fa01942e2806d040e0d1c055836f038620341b984ea83870bf4032820701ae0d1c0558359027a007435e86f281570bf4055406581ae0d0c1a3806d1dba0bf40328f0d03860a54149821b000e020470d8d85003e00740278639027a372454581c51bcd070e03281c305fa0d0c1b2896d1e1a001c4348e4d044639a405d8319079e39646d28b2f0ade1d2c342406583860d0c17e8229052a001c72682271a46386c0328ca101b63964043840304ca18347b781891c09070e17e8343069e0b9431981c31e1a0854108827b0aee001c6c28e1b1cb239a46f38e3504ba018c0c5823a83870bf417284dd03860d3c14a820d000e386c6918de70f4e38d406d803f0316144a0e1c34305fa18cc172820104f615dc003822b0f4e1bbc6d2844281af01b406b84ee833f088409e8173806200740fa40d780da3b7406b85c5023213aa06bc2fd06c60a540fb849f0f62001c70d80d7193e0854475817281af0bf4738828f069e035c1138e4d1d7a381413e8e5881af063406b41858d7a04f206bcd230c66083472c8e35010e099c01f871e80db3b7417e84a100da035c197819f068e0d0c17687430a3e171410381cd03863c341549065056606140f2897683870bf470b82ef1c92347c09680db143e070c72a42ef83123802176c32f03530bf4625419f85fa0b7c836874281af3b7403684a105fa067c7868d8105de0d141a18e1705da147c2e28207039a392417e834f048239547a7860d0ce2035c733821b1c6239fc127802503510bb6250806d05d90bbe17e806d09420b7c2808742833f3b7403684a105fa067c176c2910e85067e17e85c50e22073416f819f0c7239520cfc2df068e0bf41038e491a3e100c79186091c2e1d6c6e281d10d6a048c3838055033d0b7e17e82071c9217140e687110a3e0d3c737836317d6287c32e8e0106823952156cd211cea386459482ac85a7134452f87311a42386470186b71b8d0b3e36d900e8127024c75640b5874a02d428a42cd990e001428b42cb8aae2dfa164c8e709922392161c9751875047e4a3811e85631d6459340a790c622740938109014e1e3442942ad808201ca155c6b502fd00462e2801085531ad40c2402d8116006c0168b0903ea1e3a153c8f1020e218a14bc297133107ee0fd89b0852f23c44ae86c5132509de13b82ce85230a5413d857a85131e2c23141a9933e218c0d488f08243278c090427b8bd20d9207fc7bd0b5e03fc111426d8b5e0a4c754870084a707d4111423d8b4607ca0f5c39f088207ac10082eb068e07ca104c12d03de1e941b741ef865e0d1c1af402f823a00ba0f6c5a30b4e266a098c131017d07ae6228441200e)) (q (ReplayFast.packedGroup 6 0x2dc371869b0d323dac7c588091b6a011c00483bf08da1ad46ed404781ce35cc09b8e0c801b38340738d7301a2103402386e30d361a647b586811f162c5c36887df0132376c2268db502d23e32002c0d101d235cc04d80eb1c7e38340028e43081a011c7268571085a1a647c58136800b026c70680eb1c7e03a46b9800d1c8a034405d805307b2001420284091c8e0ddc1d98dfb08be06240908db4800b03a46b980011c1a034422c81d509ba129421586991e423e2c09b8809000a36d40d48f891bf61dcc0b1409b81d2003472280011c1a35cc68c809b01da02bc322864f04fe135c304816502ef1c4c6fd41658106019c06884dd1d6212946fd816d031206c40b283350ced04de06881a9013103a600080e71a3238340578f9f000238340748e3f01a202ec30886130ce6198c0bb843109ba1a8409b8e4082ef03a40cf40af9c1a069468c400d801a01fe0578d72801b000472687bb1c860344206800d1c7e03ac68c80ff1c1a1a6c34c85f71f1601fc0bb400d8122393413f8571001a0f5c076400d8af202aa000c0011c96138c70640019c96000472280af001a35ca0cfc1b71c7d026e03880b7033d003604d8e3f01d634647068067016e00342b088390d36067e2fb819e801b383404180b7001a18240d1409b80ce0344131809b0e2d06de2b88e4c815f03a40738228800300040578d7301d206da057ce4b000202bc68c80eb036f098c71f40af815e034470681b71b6a052c0b88a3509ad06de06880bb1c1a01fc30786130c86198c215840d1c862f5c72481a909c101fe03880b709ae1ad432840019c9600046b980e701d238fc03f8d1900c2034404dc6970caa37ea000c0011c1901fe1f98e4c8003020c72580b9036e003403080011a3203ac71f807f1c8e026c128824d1c4a301471c407f80c2346403f8620836f034405d86090d2e10ac20684091c86391c5eb86211c920f5468c803b036d06e60c48dfa835305b46fd41a58ca2052c7c48db483473464706819f89ae060e328814b0d6a36d20bbc8091b6905066048c070bd504060808a811356067c1428b8704fe34444d5800f141604045408177028225145798095030605e20bbc14102ed067e0808a81028225141ab8183834e23620a0c1410306290c18e81011502067c5c38c891355067e0c18a430656177c4a189ab16fa077c3dc8f3e8307050453e810115020ce45128183049626aa0c1c1011d3e2a020bbc183128904060a0810102ee256c5214185865e26fa080c103020225140078a0b030605dc521800f12b6282a0c1c10711b105de00785df106a000a0a0c00f141504960078674824305bc02180f3010a019c13186271ea63cb47c581630132129420283fa823f0dac20583ed0cde026208ec45f153904560eb8a0681ff15ac21640f98c9a3c8407a816301e3129426840d7801e000a05fc5cd0b7201f2059c4c900f902ae7938708812f3264562407d9e4e1d2455440798ede01d2037c06701123dba035c5ad095101a6431823110f9019620386a480b703944ab8405159d011660a8f1d08e207fc7b2401193fa0b1a001c74900062b5408f400385fa3b74008804500b6000c093806b159a04b40f786ed012e0aac422836f056e015427580310566074421281f505e2057c20a8661004a38d47268e770d5639ea001c05b008a0044037807900060d640bf807900ca004417e804500b601bc1a2834700060a5476e80b304fe01fc067807102123dec6e4806907922612034cdb500d23714276847f084a1e52034c3d907ae37046e185090a4a2df2001c2fd207e137476e812d0e92042417e8dbb01ca36d41a2834f191e000c11180d71d7a06e46db8069046a149a03cc06f05fa016c81f804500ca3b741a781c900f2037417580f1143e00c47c38f7680f301f417e82eb16aa04f4018825280df0bf402d804500223b74037834700f20a541ac836f015614fc27582ab084a297c7f68c4f08a502ae022805b00de0d1c03c8359052a0d1417e903f1dba02ac059c025017d02ae0848bf31b6a34246d4807b01f202cc05540f997e60ba409e86bd1b3a074c6d88085031236dc01f82650e3d01e602d862880df0bf476e834f039201bc03c80dd01e336d46df8d9d04fa36da03cc2fd207e060a037c2fd05d62d540cf405b808a004426e82fd0402081c03781271fd601ac0b48209025a07240f7805b1b9e085415582e105ce211415b8ecb0b52320c5d38c630eba308a037c20105fa137476e834f00de085409680790686035c06ec7490211035e6dd8dc901ca15c41f9869f0ce62ddc31c8db680f30bf40378215025a084476e824506ba01e4647857b064e042400186331b7637242628571136102ae084887d12b621ca037c06f05fa0b9410384dd1dba0d3c05580251b92348c6f38a5f1c3603c406f8bae817f37244358ec704e102ae17280ab052a297c22940ab825a15e40848dbb1b9215c42298a0f05622d3a037c06f09dd01e6012811480df11e462782fd03923b740848d09015608346e48db109ba037c381806d8c26198c2b58430808b01943e380119dba0bf40228011029e1274036897701f603dc03c82eb068e01ba03cc2fd042a2d54037ce7f004a07cc1be406d85fa019476e8011093a053c6e2804500fa01b40378295043638c473f8025023a121a036c2fd1dba053c24e806d19b6) (ReplayFast.packedGroup 6 0x2bc46b9837709ae391c30984090d9d034e01c8493016f00140734073800a00e426e801d00e6345c66886a4801b2c0424980e6800b00e426e801d000205a40068d7300aa38346fd8189000a390c07181b30c9e17dc68b8d1901d6392406980b71bb503ae5568038800b38346fd818902d200e426e801d01c606cc32785f7000a03e47228e0d0072137400e816901c600040688e4909da03ac0b240f9801a35cc02a800101f204860408d1881f338346fd81890072137400e816901c628ea03fc4050855003601c84dd00fe34640068e0c80ff00e403f8e430002034427740eb831614b423681210c9502061ea808080ff03640b4803909ba01fa069cb010926026a060cdfb0072137400e84d70c1e190c3898e0c815f135c0698b9a807302bc01c81511c9102be0758e4b0182383407c809b015e376a090cf1d182a0efc009813481f3383468c80f9027e04846b9413f81c6007400083370273101452240f981f23832006c01d001a135a07cc1691a3200e47248dfb031224fa075c0391c920304075816901f2376c04d8d191c1a063c49f40f9807203e472440eb8072392426f80eb1c860174060801d1d4e376c23588b0824300740d4884a823f038c00e819a81d700e472480c1003a03ac72584df1c1a047c6ed809b1a32345c1b8861302d2198c03986a4823f038c26f801d1bf603d43b586ff0c7e05a43318073085503e623584df003a22c2075ce0d070e00e408f80c1015e376c1f1809b81ee013c04d40af831600e472480c1003a003c093816912fa03e46fd40719a32007435d4039818200040578e4300e2346401c8e451c9a0da424e85c701d502de071801d0a5a01fc3298d730cc602dc215407180e204fa039c001080a103419b8d7280e300740578e431a2e184c331860f0c8618241518c1500e2383407180c10002325c0b48b9f1ae605ec6fd8085031206cc2718e4b1f1212746ed81210e0a215403984391d1102be706813f0272376c00780ae8273047c1e98e4507b23464071801d0d1611c4725813909a212940c581691e5a21546fd413f8182039a039c0e3003a346403080411a2e01cc304834f0cee096c1408f991c7d04863738a10823f047c06082791c91047e24d80c1803a0304446811f1c8a04fc1ba81211c92030426f8a2f1c9504fe09f8d1902423924060811f1c8a390c0a88137803a345c309866300ca04da09fc0c100022c0208fc1211c9203040b6807c818339340908e49003a04fc0aa817707aa03040a88025119503062ec811f01820b0a0bbce4d0242392400e8e4502da3a9401288ba82db11a42368e4b02cb3e246ed41559c920074721877707b63a847238407113205462728e0c827f0484409811e8243000422f8e430242101409f8d190072391472681510f2a1d9a0a8c3690d123dac300869b1efe389410d8e3f01ca15c4216414d829a343c469414d8a7a0f7a09fc01d01be345c309866301fe393209bc6211c8d048609b8121003a125c44e813d804a3932090c45f1c860004090413788be390c00e8001110e04862068e971ae5047e00e84d10e62392a08ec451117503b6093812301f61182064c0250a8902be07b811c80f73a3c7528774809703641178098803b383400080af1a3200746ed8147027e39246da803901a23914721836901c639346fd80f500f635cc0b6840d00fe283407480c90096138c30f817d1c7e198c38d407b803a376c09f8db5015e346402780e31bf603d40c58063016e012c1bd807a809700746ed813f1b6a02bc68c8001028e39240688e43007239141b48dfb01ea02147268063043638940258f7f0cfa3c742fa8b830ece06fc0e085bf08de162205bc0010d5d01ee0428e4d1c7e088c2b8805b085a098412e86991c8238e479081cb11fa18e200ec0af1a32000405b8db5029a39240688e4300f6007404083d71c9a39141b4802501d739143ca88330ad6159206ac00100f6007404083d71c8a019c0718e4d01a2390c6fd8db502d606240428e4b09c601fc6b980d51c7e15c4131805a81ab392c0008e4d01a2390c10d8e250a120074040902b04362b3c1d084eb0b4901ee00080d11c8637ec6da816b0312021464a8c971f0e392c06a83d71c9a391407184e30046019c03f8d73009a04f40ce807b1c823de471f821b1c4a0bdc25a850909d611f206acf871c9636d400080d11c8601246fd816b1e1a02046b9802101aa047c7238f87192a325c09e80cb00f63da2068c3d900a61bcc10d8868816f03dc7c38c97192a02bc68c8001009e020400780f712ee02dc7228e4b01a20f647268e4909da138c23486f1004a2cf2068c0f7015e34640078977020604bc52088eb08c211e40aa40b787ae0f5403d8460815f01c4057865101a202da074c40d0c81039e007812681a3392c0ce85f11c8102de03881828137003c094407f881a22845064047899e37ea002cf9f1a31000603f8e0d0002346401d80051c9213941dc8151001b183c004c64302ed00060738d731c1a06a40738d730002390c20680051c92383427280eb1c7e0344506861f0cc606dc2194001800212cc722400181ce35cc0418e0d01d638fc0028e49000203440068e43001210142048e470d7212946fd816d0312011c0b180ef01ea3e1c6ed404780ce13943248f2d0546198c313864b0b420a040da40099c1a039c6b980051c92)))) (q (q (q (ReplayFast.packedGroup 6 0x172433640139c96011401c8d7300b20054722801d000a36d40258d19007a036c03a86090c26198c2fb81b90012391c1b68f1d0782019c0448677015a38fc2af80130859012e00080d1008b00547218e45008739346fd80091c8e101c07180051b6a007407f816b031203cc203804906da019c044869b0d323dac31886810bfa3c8450d8767021e0e4414f84f70186058a00ac0091c8e02240028db5003a1eec721804906d6038c203801507ae34647268d171e6e182430985090546198c712871b1bf638fc4c380f303120f447cb85f9046638e200ac0050f7610941e5837f002a119402740159496366c250400d89721342004c0051b6a383400480151ae500260048e451c1a00340028db50c420f5c6fd8d19099e129475d4009800a36d47068dfb02d6062407980850086012c02284050012390c047801d0002013412d80cf034209bc720404d86d2019c07180490cee3dbc4ab8f1b0c5a19f47b5810f0722034c3b340439c1a038c0028db5003a010a025ce0d01c600146da801d0846010e7258043031e138c060404782d637ea022ce0d0012390c00e80e3008a10842118e451c96010c0c784e3036605a45e08d19178e047c2ae8838808b383400680051b6a01147228ea10c4212941eb8dfb099e3462022c045159e3462022c0091c86011425e8e0d000a36d41f2801d1a2e182478e82a3170637ec079818902d63a1c0b140459c1a038c00e80011c96063c2718043036605a4051802107f9010e0048e43001a007432785f71a2e3464021815d1c89010e325801d0012390c32785f71a2e34647258e0d001a001402280d51bb5004e20287d0801300146da8013001235ca009c001082232aa006c005008635cc009804d008e0034721841107aa01b2006c005070e119c0064047808e392c7248e4508d2007472687950a6622d2009c0471c960f940094047800a36d40218d73009610447218467080a37ec079800100a602840b480471c19014e0028db51c92113c024801d009a015c68c8e251a2e182c300862f0726044c0ef88568097012c0108398809725bc7218383084600146da8dfb01e6010c6b98e49003a000464a8c97014605a448c862d05460ffc1c284a502c606440c98ddb05c63902023c0051b6a39246fd80f303120d9a009cd1901be004a021c0051b6a00266fd816f001100e60028db5002b05c400440139c92391c0028db51a3200f400e84df00ea0d84304860f1e3a191c00a80131c861cbc01c8e44802b3c7426f8e47003a108472284690ad60f0c29485cd0921004e72484df1a3200740028db5007a01d430986630856101478484a51a3200146da80471c1900260028db5016e004c0028db500860074025805306ee002468c80af09ae1014305862f0222113400a822700be0f841d94015800a36d4021801d00a6002468c8015015d0026009805300ca0022036c3771ec63a82004c0130096392402980051b6a010c00e8e4500da101400481110c6a19944b78e4b08d2137c247400980da10147228013009639240298377001211a41cc8e4a80130024025806d00f239342b5804b1c92036400e84310d3619ec012849080f3113472484dd085201ea036c04b1c9203640028db50086026430f86630dc63832029c04b01b200146da8043003a391c20480990c3218c40888013003a00146da80431c92391c20480af1a32014c22680d90132187c3318091085611ec5e98e4506ea0f541da8a1d0765012e0258d1908f203640028db50086024400e80790c12182c151862f022238340028db500260e1c7b6872b1bf5012e03680139c86283430c8631003a2e7c68c80051b6a010c0408e4900261134065810f009639141eb804f0935012e50686190d023dac30a840d0106019c02583690ece0e442fa80d383ba17fa065c0051b6a02de0798dfa8027283430c863101b2010c07480130221020650686190c6203642278919002603a2032c3d50c4100260328e490ad2383400e84e50b42002434e40658ad200146da804300ca390c025c40d00950196032806d80020342032c569000a36d4021801d1a322e7c72184d7015e1824309840508120a8c3318e4700ca392c35c8dfb094a1cac706406590723832027c001009e0194029808080cb346406f80051b6a00f426e801d00ea01b4726404f89ba00146da801d1c86013c0328187016e346468b80df0c1e190c70680c19bf605ac0d940b7819600043994065809e390c26e801d000238340328d1900ba391c047842112ea033c139822880cb00141eb8621016e376c032842501a902de7218e47080e022407184dd000a36d400e806303162d7c6b98c8f02d214b44b9864d0ca628c433183ef0ab610ba032c3d716c1017668b8cd100c9013e0068e4280730f8c09b400d9c9200146da844f003a3a9409e88ac800b0014006803901f6118405b4005800a00040278d19018224046b9404f809e003c091404180820ee201cc05d016e1134722800d1c9200e426e801d02da01f424785db074a1a8c7268f1d023a0f0a02ec05d0002048406980c11ae5034e00e80e71a32037c0cd80d281cf0174000808081a7001400083370072137406f807e80e700741ea8d1901be04e2006c001007200140068d1909ba034c06f80731c86117c0738405085601c434d40e780e6390c06f80050072137400e800117aa) (ReplayFast.packedGroup 6 0x234c005804f11ba003c0a48033014a10f2019c04f1196007402b88ba804300cc56a8884803b002c0198885001e1be403d804d1dd6167c001400b801e002c084804f115a0454465400b809e003c0198885065e002c1f288ad003a230c0a789c0803b12e422483a88017013c46e800f0016218c00e806b00d2093c010406b91ba003c02788ad014e01ac0a4854d0b0613e40808a69029e1fda035c00f001601ac06540a7801e002c02781d90042076406c401d90c6237400e81d9014e01a412b40a783b201ae007800b009e0086014801f82120b0200ec01d0a8e003c00588dd10c6013c01480691f6223b4469401d90c6003c0848127003a007c03580a701521b2405d802107fa36cc1258dbc80d7003c084806b082202bc6168148803f003c00e8863003e01ac209841104ae23740078f15029101ae00781270212013c6d981490742128c31b8dcc803f003c0938109014e02a405c80bb003e008412183fd1b71013e027811101fd013e007800b009e218c03588d3047e0482035c033110a047c027832f0b5a01ac2a98c010b3a230c18b851b115a0e1c5568f6c809f048c05685df00662214193806b021e013a091c10f001e256c005410f8206003c084810f00f5047e0ec800f0016032c019903f110902be00782c1001500ce08f88df025a2274019885311da218c0078149081d00ce019811f11be23b411f88d280670444096803311ba047c46f800f001602bc034812314fa1fa446981d914ea0402096c11f11ee237a091c863001e002c090cd01015d047e46e800f0016047c469886302920a140388a8d10a608fc056411f91ba155c08ec94702010366057800f01b1045637588ba822304442a34113845a24aa088c8ed10c623dc469800f0016077c44e88dd1f4222b4220892c821f01340b340ff9176237444e88c30f2e091a07cc9d111f602544aa40838e92020a076d05300e9021e0d3800a81073c9c39d80ed0f32020c0438c29108223b44118fb101f103ee17e812c81db3b74007875f207e03b207cc00f0ebd03b62ea878281d715bc5f8401b80361d1a008c63b002103a648e8a55035a2b9a073c74901a9036653e800a81ab0fd419640d3950e2de47eb894a81a329f451140cf97e62fd42f540cd854e2552065ca7d015d031600780968187234c08389408183009408180bf001e001408380c101862e040bf832b071a29f452440c3820214ec16540c199fe250205fc14d11ae233405bc541020102d62c2850e8167042c81440af9e4e02b643e872d10e9029602684a0814703b4233407b9e4e01ec44b40a191ee1b8204bca61141d00d601a80c4811709447eb408980ea01fe793807b11da01fa042c56302010206528828512d501fe4a3809680f7009405f4079a0520e1c34982c080eb3c9c36f407393ca1cb479389fe80e3077c21d406d80da00944718a2680db3c9c51c4065804a040202fc29d0c0a170c15e405d83b2077c1d08b5c80b326547eb4053820e24f2026cbe3092e237424b8be3001e014c0a488d3092622ec46584f5009a1efc02c404d91ee013202cc00b00ae1ee46224057918600cc744405391da0132027c00f00160524160404d97c6125c2a3404b8a9e02d2023c499060d002e005802511c6219a022c0b3156100ce01988dc8087003c4e2404192ba0ce44b240398b7a130c21b847b203e3b7c2f9818d01c609bc29b8474803b04240f8401386661ac2005cf2710e5002601a802103e9001619181148003383401c8d730086390c0008005080a32aa002c0391ae6004c00280610081001600584e301c60024723818f011200146da801d008a011c4b94045807235cc0218e430016138c071818f003a098c71f8045103a15a40b4842f057e06ca022c25b007235cc0218e4300b2000464a8c9704de39043e884150e020a62021c0391ae6002c27180091c8e063c00e840700ba3464071842b0d3a190c1bd81b28027002c27180e30012391c0028db5003a010c72280131c8601241b5840700ba10ac68c869b07ae1a043e98e488027010c72280391ae6002c271818f000a36d400083d307aa392468c801300e60112021c0391ae6002c27180e3031e0024723801d00020db40218e43009a392423483bf0d1a3dac321869b009625f2026c0391ae6002c27180e3031e007400083d900e2193c34d804b036501160b48bd480833c3468c4013807a0ee42fd83ea8017002c01c8d7280170114720826f031a004c72480091c8e02240028db500163464030803d01b63be41dc400b8016390c0228e4104de004c7248e4b00823914033818d0012391c044801d0002038c2728be712e6198c025c16900fe2f52020c3d51465002e0098e490012391c0028db5089e010400584070012391c1b580051b6a012400e838f0d06056402381108083004c72480451c82038c0048e470112063413780411a320dac0028db5089e01247b78681071e10142058acf1ae5010603080db1df20102022c0131c92002472380051b6a0074000803901c613946b980451a3200f402e83b91c86184c02c866300fe0292022c0131c92392c01c8d7301c613940228e450012391c1b68e4d0ad620cc7b5869b0b410116000808b034200247238425008a033c0ab825b04ea38e471f87170ade1a7c066865b1c86159c1ba83d516f5011600480010342055c6d540158d42)) (q (ReplayFast.packedGroup 6 0x3c4fb800516ba001e5b38947010900160ef85ff14fa04043888a36800316ac2d7853f000217942ba8009000a16b42c7858b0b5616bc00380251a06026c66d8c03042e14c40604025800a00c410e8024806300141eb812b0b5a179c2d585af0bca337c060809b019d009600283d707b2009400283d702560f6400085ad0b5616bc0608217013600fc0758be904922fea012c00519f633cc64682170d563292003c5ab0b5e127c00285ad0b1e162c2d58006801300142d6858f0b1616ac01880250012001e68180070a62085c66d4025806231c401880011996340c2b68c3100c6098c002818b004a0f5467880d9081a016c5ed40259a0616ac67b812b004900c600280010bca00cc2ba812b00560f6402f84dd007a015c2b68031007631a202bc0010b563314012c0250a420402018c0050062308c61582170472305a018c5ab0b5a0304012803102021484676403d800230d46678c7500c6062c131871701ca198c05c403b800a31ac63183690a42087403585428063018c2b68263000a179c2d785b101c2062c07f8bfd00b600c2019c0050b5616bc1eb849e806306040934005800a00260008a00800b0024030803b000a16ac2b88030800b0024030803b000a015c2f385af0bca16c42b88c750282329463e80f70d0e30d2010c749150d00260008005044a019400285ad0b5e00246528033004a28145f6400980c2037c01d825f00120a2c1878670801300ec12f806500c2002401285230a8a12540fe40098b5a16c40b980090b56025c0ec858b0bce16342d785e50b2200842be8b19103e01a4468810b028100862d585b1012e16b45c08077004200f47a840778b5a16ac2578b8080cb0004002822880c3015c2d685b102e600ec2d785b118fa2e2c5db8571004a281202bc00500ad00ee0008ba301be0204030860b1f16000401d8bf10296317a01dc0010b5a16bc2d88feb024e05a40328bcf0076283404c8cc3080a0eda032c5af0b62000415b80f701b5018600085ad0b5e20dc03b8c7f007a2fc40198cbc800b000404482070b26179c05380ab00c2001431981e9063d001603280b7000a16b42d585af0b6202fc0608be900aa04a462980f7028a304a002c0250b6216b42d5800503be2e042b882dd01da02fa05bc001199e32341258cb880c302ac05380010112081c0f482dd016e0182076c00101b7307c0a28c5e80c300040308ccf19d230d40cb80ba816f16b42d580250ec102ae05380010455029e103820f19be16ac3e740898112083c5d34089976e00942d585ad00022e8c2b88b810b620e345cc40758a7602da035c50918a50196000806b179e2f141258bca80bf16ac2d7849c80af0004112403f8536134a018c74918ea052c00e402184be1c2c5e44001805616ac2d785b10002084c10c821f0102015c018812700422fa45f68be5171600fc06d814500ee017c30482d91e463e3c5fb40318002087c1098031173a2e5404080570b1e162c2d585af0b6230447f58075171e051c5d9849d09d614c42d58a6700ca2eb2018c1690002086410985e70b5e16c40448c5318ae304403a8c0f18720ea401880df014d01962928064814f03d40c8803f106e182415181610612217c50f8c5a8113179c0bf80010102051406d8219042601d4609803f106e18241518c1701b605a42c585930bce16bc2d883a9181600c4077818902c20c2417a885f04ea090460d40758bce16bc2d8813a80af179c2d785e50b6231d45db8075029630d402b8140810316ac022c749003900062d58cdf000202045d38c630bce16bc2f285b1008a052c067805781ee015a000c5ab19be163c2c582150002022466a85250a6a0192044c5ab0b5e0f5c29f8cda8103009400e407f94921564523407d8d2202e2022c045184501d60a2821f176d017e2d585af0b6230d40108bde808b2e9c0a28c6280870e34160402b9e4e1d24021807f008a00ac055805f122a01f450c832b00ea25ac04081df05820cfc12c407d92d629f40ef808880bf25ac0158a51008a02ac0388088805708dc4e280a7122a25ac0158a9b00fe03b2015c96b046e27140888a19022a08dc4e281111432029c48a8ac900562a4402f8ab102b601f202fc237138a044402f8a1880573ffc0154111811208dc4e28045015625ac06387111579029e11b89c50d5a2864564896b00270a740098310808b003c4e288ed00ea25ac0ef8045122a029c16040458222011408f832b12d623b403a800f138a177c0888ab102422a6c1828a91159210d474c412191da01d400789c512d6077c3be82c0823f25ac0078a1900fe271408acd0100e90446021811100fe01d411f896b00fe01d40ef8724822301fc48a896b00ea414c3a88a9a81530394054410f94fa291a036c06d127a014c7738b5880a7014c0394109947a077c4da408b81160b02068c7490201020e3a48f2714b1007e041800f13c2076400f408383b2003c4f0891b01a1005604180148073020c01c405b8106016a07fc0830629036604185ce8197020c78d40bb8106211a00bc083002d02e6041862a815f020c31340ad810617f2054c0831df5029e083801c814b2d646238a6e80f726646808a3680d701ac1278251195101ae63d824d18fd01a61d685af0cd5015e1d4812680670eb416287ae80430094084401d809e232c00e889d001610a446f400b8042) (ReplayFast.packedGroup 6 0x6e00d80bd05fa0d1c06b85e306bd006e08780ed06b6006c675836f09d6108c10380b101ad006e08785c5040e011c007894700360dbc27580d70b3a0dca00dc0c3003600b2076c4eb01da043e02382950125011e023802a8213002c0c2800f1e4e0372083c52f01a1040600084f50a1e0c4406d40f9820600cc23140f7814a031c39140e981d2022200ec0330039021e025808701f203dc04b40f981f20d54199833901160abc18f86d706ad03e6043804a81ef3d84027400589720012077c4cd0009007e793801e81db171408c40eb80960114074cd9f015d037e80780ae8007000c01540858ab20042038c051008901ae04c81ad00d9005e757801680c302940ef8722807b3afc008403b897a13240094037834e0112008c03d010a01ac01b801100c2213c01d800100e20492030c06b007a021401b8011050a0d4c01e808506720c74030403781be213c01e808500d601140d382db006e0ccc1ab806104fe25b47a540e1847e000206fc8ed000201ac06f8037807a021419c8353001e00dc33a4059835a016206fc23f00c100063a4800080331d2400c407f8e9201fa00fc749003d036e3a4810881b31d2407c40cd8e92033206ac74901d101063a48040805b1d2401640d38e92112a067c74912bd030e3a4871881831d2439c40bf8e921fb205cc749169d02de3a48a2c815f1d244f640ab8e92285a053c74914ed02963a489d081471d2456d40a18e92295204fc749123902763a4893c81371d244a540998e9223c2048c7491371022e3a489b481131d244f040858e922a12040c749131501ee3a489b080ef1d244cf406d8e922592035c749135d01a63a4873c80cb1d245bc40618e92291a02fc74912b901763a48a4880b71d2451140578e92244202ac7491209014e3a48992809f1d244aa404b8e9223ea021c749126100fe3a48926807b1d240078675135e00ec00081df207e043a01dc74911da2e242ae811c806b1d2411f89f30001001e0038096806711040024031988a001200ec4bb0009004e7c280048003004c000803a802700c400e80351686000453d8b7f008600141cd801d0066004c4a04033887e3a64576800114f6367c58d85590065000601880011282269402888d2800300fc0028b43087e0e6c01e832b0bbe2dfc74c8aed00023eda01ec03f000a0d3c01e40359282041c01a4043807e40fc53d403f807e250402181a711a5010e018803f1282010c0bc89951349010e061803f968616f401f8a3d063a17cc25e800f16fe080c7db403f8b7a004c53d83390be6132c0098a7b0672003c503882106aa0d4c0708263015e3cb4189800f140e1294395895a807b0b3c5a1403b94f6004e00789a5140e2dfc3568013147900de5268a7c806b256c51e403392122e02018c00f140d00be3a48b2680231d245c440099e4e1d24532400180022e4a001c749073e00c420e86f1001e1f1c00884d113c6002417e8cdd0005002600780090f8e1bc400889e309a200741cf80d5005e119c6d7847909ce014a017c00f00121f1c378801101aa0e7c018841f007a007402a80a308f2278c00784e700d9004600780090f8e0e7c018841d0bba000c37880d5188a00442e9890108b23e12008c6f1001e00ea004c00100621bc41cf841d0f8e00640048195007a00442ee8c45088204c41ca81170f8200dc7c285c104023b640cc875505d50046378839f006210743e3800900961afc01e84d113c63aec1ee87550022395c7408e7506f2142415c8e328033003c17e80030bba13444f18cdc80130004378839f0062107400485dd188a11040178117006a00dc38e866080131bc41cf8031083a00fc04f800908ca00642cc85a3040214c433040098f8e1bc426889e3001e00c401f8043013e0e7c20e8103022e05ec1798037176a057c00481cd0c3a00cc10f820a80871bc41e38660807f00c425b403d8f8e1bc401e8005001e177c1cf8031083a000c0148277083e024401f80a10d7d00fe06a801d007e010c7b0826b01a5010e4cf8205132500fe53284bf14ed00f6378800f0bbe0e7c018841d0006204c47b84930052035401dc03b12aa01cc04b89b9131e23ea01dc6f11026124c1cf8c45020611e4220803d00762a1c4ca80d2807b267c4b2874111e100ee37889511ec229ec7ae83a080631bc43a485530aa200243a486f10062040c0078551006600ec01e81df0ab226ba01ec00f000d00ee00782c1000d00ce021809680631bc43a48551073e11942cc85a31de61982004cfb716fd001e2ac8674800b3c9c3a48009000a00a400789f7000e01ec5ae400980162c344cc800716ba002456f8389001e27dc012c1df0169002e3e3802a8013002c5b4800911da2d72005c55916cd00260058009146d002e002823f13e62d72002c00500161d24793804e800b1d247938005001e27dc49b802b001626643e3805d1d6a2c32002c00f13ee00145378937020e069c56f8179012a2662005cf27000a002c3a48a6e8017002c3a48b588017003c3a48937000a02944fb80251332022c083800a804b1d240128f27126d00963a4802500623c9c4cc4031800a3c9c537898f16b100963a48b690056003c4fa89351182041c0028a6d16ae06b40fc84d1166236bc2418127092e3882002cedd0e9200145b4809d000a2da451b800915aa2d72004c999001e34044fb40059332))) (q (q (ReplayFast.packedGroup 5 0xd40ba81790326040c0188269005a2e0c19d8357050601f201bc407002900d600380e6802b15a40118067000200d40c680e3002a0954386867f007a148406440358046000404a8067000e40dc1b6817502f2064c079803503c2076c0ef80ad006e0d5c023403784c203940374035a072197c2878c9301ca13dc0e340238046001c00880350012195c00580a6806b000400880370086403c007803312a2012a011c00700da00dc04c401d8022008c05c900f0039008e003801119120024807803312a2011a00ec03300f1006607e80448007000c008400d8c7a07740f1805f020a032a003c0070022008c0198019001a007200cc08f0031008e17e80cf01e2337406b80231d0100be05280610169006e019892c802701dc26180528023021400882fd0025004600982910022006c01a809b005e016c05c401b805e017400d8065001e025c15a80390171006e008801b00250046007802f00220004069807f012d0046008856301d1004e009803f010a026c062807b00e2008202fc28703560d5a01fc0110ab2004c0628013005e00fc076805c807f02cc022401f801e022a009c01f0102007c007808911da00040098024803f00fc009800f003e017c045833911da024c02c804480bf23b407080ea80b7367c022403f801e0244041801f80fe004e00780130122020c061800880270e1c007803f010e004c044808100b602c42a7801f0a39004e01f8013001e021c04583391299016619c87350be617b40394013807e016402f8012810f0cac077405f91da0004022810b1ea1004e0098a7d00bd01661c381d9139e00041c481df11ee1c8a01fc03f01ba0e1c04e805900d6245c0294059801e027404387c300b202f206ec03f11da00041c4800f008a037407d8aad1bf903ee052804b1a22069c7fb409d801e01cc04e807720a63ad400081d9139d00fe0078081007e01c404440ef8bbe250c0704059821a0162076c2b5008903a64a380d081bf091c00840c38eb2011205ec039008500de01b83548167042c00880e101660b041c381d90ac629a406840298052004203cc00f00f102c668080008127013c2c08101002101fe059804480f3254404b406983be037a023c00f0121004e00880130053158c0684013805200aa002c0330026001423080ef112500a6014800f009e01a419580e109f60b540bf8081020601e2016c0a71d120022003d03f000e011c470807e800f011c00788e1000d006e023801b01620114007802d000603a2016c04705fa0a4401680928037006c07d40b1808e003c02580b1207e0152058c10912b501fe084895b00fd00b6084895b128e00047a8871100bd) (ReplayFast.packedGroup 4 0x6c03b80c100d602ec1ab401b800200440198951001e0044019802b0012000c000804b003202bc06c808d1fae013407c4019803601ca00ac0090002006400e40098002001c036800901c202ac0078d0101210026007800700da024400081df0022001c02b8003014240e41168951000e004400485a70066403c669801480430ce405b401b8022254403b4015800e002402b86c5015500360008015001a00440ef83bb12a218f42cc85a30a42041a006c007001a0384008804100a616f401d85f2802b003c0068045015e16f4070808b000e0164048400d800600040038023002a003400c8057004202840078091018e077c2b6865e8033003c19980010032026c0258339050a0154089811a803301140d38f6100a2025a006c007002a008c199800100da0104029807b01320cec19e82af001e013c006820719220114066812f034e02340a98aad00ed003603380d100ea0ef400640158046001c00a806d06760cf4003809900da15a400c80670151005601180030002004400a8043013e003c02581df00360aec012826909923e6c150829f08161e8c1528fb0802b000c0008015005a003c017402d8006008c00380a1067a0cec008802d00160352016c001000e02841ab8283001e03fc07b40158046001c0338011012a00541c3800b006e)) (q (ReplayFast.packedGroup 3 0x2e007800301c2001400480010042014c05b80af00d229f2001c00f0016001426480030026037c3914013800a000400584c9001210fc25685bd001a11dc07a870f1d0e008c19e833906660054008808b055e314418f401180c6077c7a880b50576050c024836b053e005c099400b8012008c19d833d000200140018011017e028c0298043001e02bc0ef8105004a197c15d838b00160a0c2c3829f019e0f9c2554005802200ac0048003008a001400c802700ee004c76a40058926001200cc011006600ac00d804501c200240008951003a06bc3e3800f0031007600489dd003d006e008802b0f8e001c0048023067a) (ReplayFast.packedGroup 1 0x3c9c0148947000a002c264843f0b7a003c003800301c200240068001201e1a9c25584ad067a010404580db05821c3c23b80f30021))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28470 : (runProg 6 (evenMask 217) (s28470,get4 s28470 0) p28470).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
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
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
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
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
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
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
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
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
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
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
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
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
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
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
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
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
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
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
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
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h36 h40 h46 h54 h55 h58 h61 h63 h64 h76 h77 h80 h84 h86 h91 h104 h107 h110 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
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
  have u39 := (R u55 (R u40 (R u7 Z1987 7) 40) 55)
  have u119 := (R u55 Z2825 55)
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
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s28470 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4644,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 (R u84 Z945 84) 91),Z5403,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨(R Z1922 u117 117),Z6148,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3323,(R (R Z7358 u28 28) u77 77),Z3323,Z3323⟩⟩,⟨⟨(R Z189 u76 76),(R Z4831 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1191,Z5645,Z1191,Z1191⟩,⟨Z2248,Z6360,Z2248,Z2248⟩,⟨Z3635,(R (R Z7766 u28 28) u116 116),Z3635,Z3635⟩⟩,⟨⟨(R Z436 u77 77),Z4971,(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R u91 (R u84 Z1429 84) 91),(R (R Z5757 u107 107) u117 117),(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨(R u121 Z2547 121),(R Z6668 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4072⟩,⟨⟨(R (R (R Z702 u77 77) u80 80) u110 110),(R Z5270 u86 86),(R (R (R Z702 u77 77) u80 80) u110 110),(R (R (R Z702 u77 77) u80 80) u110 110)⟩,⟨(R u65 Z1701 65),Z5860,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2941 57),(R Z6997 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4414⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4685,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1017 84),Z5540,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2016 71),Z6192,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3382,(R Z7483 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R Z294 u86 86),(R Z4860 u76 76),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u57 Z1245 57),(R (R Z5674 u36 36) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6428,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3696⟩,⟨⟨Z486,Z5016,Z486,Z486⟩,⟨(R Z1497 u77 77),Z5781,(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R u55 Z2619 55),(R Z6845 u28 28),(R u55 Z2619 55),(R u55 Z2619 55)⟩,(R Z4210 u86 86)⟩,⟨⟨(R u71 Z751 71),(R Z5298 u86 86),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1750,Z5984,Z1750,Z1750⟩,⟨(R u121 Z2960 121),(R Z7062 u77 77),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4480 u36 36) u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4723,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1070 u86 86),Z5578,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u121 Z2115 121),(R Z6248 u77 77),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3441,(R Z7588 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z326 71),(R Z4880 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z5698 u36 36) u117 117),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u63 Z2404 63),Z6500,(R u63 Z2404 63),(R u63 Z2404 63)⟩,(R Z3976 u76 76)⟩,⟨⟨Z548,Z5045,Z548,Z548⟩,⟨(R Z1574 u27 27),(R Z5804 u107 107),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2677,Z6893,Z2677,Z2677⟩,(R Z4268 u36 36)⟩,⟨⟨(R u1 Z821 1),(R Z5355 u36 36),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R Z1788 u36 36) u39 39),(R Z6040 u77 77),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u121 Z3046 121),(R Z7129 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4544⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4781 u76 76) u86 86),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5621 u107 107) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2183 u110 110),(R Z6308 u80 80),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3506,Z7667,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z342 7),(R Z4921 u86 86),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1378 91),Z5732,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2461,Z6572,Z2461,Z2461⟩,(R Z4023 u76 76)⟩,⟨⟨Z620,(R Z5240 u86 86),Z620,Z620⟩,⟨(R (R Z1656 u80 80) u128 128),Z5829,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u63 (R u55 Z2834 55) 63),(R Z6934 u80 80),(R u63 (R u55 Z2834 55) 63),(R u63 (R u55 Z2834 55) 63)⟩,Z4308⟩,⟨⟨Z883,Z5380,Z883,Z883⟩,⟨(R (R Z1869 u104 104) u116 116),Z6104,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u126 Z3197 126),(R Z7250 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4594 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4659 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z958 91),Z5409,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u40 Z1928 40),(R Z6164 u116 116),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z3351,(R (R Z7395 u77 77) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4839 u36 36) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1203 u20 20),(R (R Z5654 u36 36) u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2255,Z6380,Z2255,Z2255⟩,Z3644⟩,⟨⟨Z453,Z4983,Z453,Z453⟩,⟨Z1447,(R Z5764 u117 117),Z1447,Z1447⟩,⟨Z2576,(R Z6738 u28 28),Z2576,Z2576⟩,(R Z4088 u107 107)⟩,⟨⟨(R u7 Z707 7),(R Z5274 u86 86),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,(R Z5869 u117 117),Z1729,Z1729⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7034 u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,Z4428⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4696 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5555 u107 107) u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u40 Z2044 40),Z6204,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z3388,Z7503,Z3388,Z3388⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z4864 u76 76) u117 117),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u121 Z1268 121),(R (R Z5678 u36 36) u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2313,Z6450,Z2313,Z2313⟩,Z3732⟩,⟨⟨(R Z490 u76 76),(R Z5022 u107 107),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u126 Z1533 126),(R Z5789 u107 107),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u55 Z2630 55),Z6866,(R u55 Z2630 55),(R u55 Z2630 55)⟩,(R Z4224 u86 86)⟩,⟨⟨Z771,(R Z5304 u86 86),Z771,Z771⟩,⟨Z1754,(R Z5992 u28 28),Z1754,Z1754⟩,⟨(R u121 Z2964 121),(R (R Z7072 u28 28) u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4491 u36 36)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4742 u76 76) u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1075 u117 117),Z5584,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u121 Z2128 121),(R Z6264 u77 77),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3449,(R Z7593 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z330 71),(R Z4886 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1336,(R (R Z5703 u36 36) u117 117),Z1336,Z1336⟩,⟨(R u63 Z2413 63),Z6512,(R u63 Z2413 63),(R u63 Z2413 63)⟩,(R Z3998 u76 76)⟩,⟨⟨Z555,(R Z5052 u117 117),Z555,Z555⟩,⟨(R u91 Z1590 91),(R Z5809 u107 107),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u55 Z2732 55),Z6898,(R u55 Z2732 55),(R u55 Z2732 55)⟩,Z4286⟩,⟨⟨(R u65 Z840 65),Z5365,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1797,Z6052,Z1797,Z1797⟩,⟨Z3079,(R (R Z7135 u28 28) u116 116),Z3079,Z3079⟩,Z4558⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4792 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u55 (R u7 Z1145 7) 55),Z5626,(R u55 (R u7 Z1145 7) 55),(R u55 (R u7 Z1145 7) 55)⟩,⟨Z2194,(R Z6318 u80 80),Z2194,Z2194⟩,⟨Z3522,(R (R Z7695 u28 28) u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z363 71),(R Z4931 u86 86),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1386 91),Z5738,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z6594 u116 116),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,(R Z4030 u76 76)⟩,⟨⟨Z652,(R (R Z5253 u36 36) u86 86),Z652,Z652⟩,⟨(R u1 Z1663 1),Z5835,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2878,(R Z6940 u80 80),Z2878,Z2878⟩,Z4380⟩,⟨⟨(R u84 Z894 84),(R (R Z5386 u107 107) u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1879,Z6114,Z1879,Z1879⟩,⟨(R u126 Z3208 126),Z7287,(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R (R Z4607 u107 107) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4674,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z999 84),Z5513,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1957,(R Z6176 u80 80),Z1957,Z1957⟩,⟨Z3357,(R Z7425 u80 80),Z3357,Z3357⟩⟩,⟨⟨Z247,(R (R Z4844 u36 36) u76 76),Z247,Z247⟩,⟨(R u84 Z1215 84),(R Z5661 u36 36),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2267 u36 36),Z6404,(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3651⟩,⟨⟨Z462,Z4989,Z462,Z462⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5770 u117 117),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6767 u77 77),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z4103⟩,⟨⟨(R u7 Z716 7),(R (R Z5282 u86 86) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1735 u36 36),Z5964,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u121 Z2952 121),(R Z7043 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4451⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4702,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1032,Z5561,Z1032,Z1032⟩,⟨(R u40 (R (R Z2055 u36 36) u39 39) 40),Z6218,(R u40 (R (R Z2055 u36 36) u39 39) 40),(R u40 (R (R Z2055 u36 36) u39 39) 40)⟩,⟨Z3415,(R Z7527 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R (R u7 Z317 7) u39 39),(R (R Z4869 u76 76) u107 107),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5685 u36 36),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6464,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3799⟩,⟨⟨Z500,(R Z5027 u107 107),Z500,Z500⟩,⟨(R u126 Z1545 126),(R Z5793 u107 107),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2661 u116 116) u119 119),(R Z6885 u77 77),(R (R Z2661 u116 116) u119 119),(R (R Z2661 u116 116) u119 119)⟩,(R (R Z4239 u86 86) u117 117)⟩,⟨⟨Z779,(R Z5310 u86 86),Z779,Z779⟩,⟨Z1759,Z6008,Z1759,Z1759⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7085 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4506 u36 36)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4748 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1088,(R Z5596 u36 36),Z1088,Z1088⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z6288 u77 77) u116 116),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3472,(R Z7641 u116 116),Z3472,Z3472⟩⟩,⟨⟨Z334,(R Z4891 u76 76),Z334,Z334⟩,⟨Z1340,Z5714,Z1340,Z1340⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6528 u116 116),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,(R Z4010 u76 76)⟩,⟨⟨Z564,(R Z5202 u86 86),Z564,Z564⟩,⟨Z1614,Z5817,Z1614,Z1614⟩,⟨(R u126 Z2812 126),(R Z6918 u77 77),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4295⟩,⟨⟨(R u65 Z849 65),Z5371,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1817 u107 107),Z6060,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7175 u77 77),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,Z4571⟩⟩,⟨⟨⟨Z141,(R Z4796 u76 76),Z141,Z141⟩,⟨(R u71 Z1158 71),Z5632,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2207,(R Z6334 u80 80),Z2207,Z2207⟩,⟨Z3547,(R (R Z7739 u28 28) u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u1 Z389 1),(R Z4935 u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1391 91),Z5744,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2507,Z6614,Z2507,Z2507⟩,(R (R Z4036 u76 76) u117 117)⟩,⟨⟨Z663,(R Z5260 u86 86),Z663,Z663⟩,⟨(R u1 Z1677 1),Z5844,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u40 Z2897 40),(R Z6957 u116 116),(R u40 Z2897 40),(R u40 Z2897 40)⟩,Z4392⟩,⟨⟨(R u84 Z906 84),Z5391,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1895 u39 39),Z6126,(R Z1895 u39 39),(R Z1895 u39 39)⟩,⟨(R u63 (R u55 Z3231 55) 63),(R (R Z7296 u77 77) u80 80),(R u63 (R u55 Z3231 55) 63),(R u63 (R u55 Z3231 55) 63)⟩,(R Z4616 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4680 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1007 84),(R Z5530 u36 36),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6184,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3375,(R (R Z7450 u28 28) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z269,(R Z4852 u76 76),Z269,Z269⟩,⟨(R Z1232 u86 86),(R (R Z5668 u36 36) u117 117),(R Z1232 u86 86),(R Z1232 u86 86)⟩,⟨Z2285,Z6416,Z2285,Z2285⟩,Z3690⟩,⟨⟨Z476,Z5007,Z476,Z476⟩,⟨Z1475,Z5776,Z1475,Z1475⟩,⟨(R Z2610 u116 116),(R Z6808 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4116⟩,⟨⟨(R u7 Z723 7),(R Z5290 u86 86),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1741,Z5974,Z1741,Z1741⟩,⟨(R u121 Z2956 121),(R Z7054 u77 77),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4463⟩⟩,⟨⟨⟨Z35,(R Z4711 u117 117),Z35,Z35⟩,⟨Z1046,Z5570,Z1046,Z1046⟩,⟨(R u57 Z2089 57),(R (R Z6234 u77 77) u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3425,(R Z7568 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4873 u76 76) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1288,(R Z5691 u36 36),Z1288,Z1288⟩,⟨(R (R Z2346 u77 77) u110 110),(R Z6486 u116 116),(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,Z3824⟩,⟨⟨(R Z519 u27 27),Z5036,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u63 Z1557 63),(R (R Z5798 u107 107) u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2665 u119 119),Z6889,(R Z2665 u119 119),(R Z2665 u119 119)⟩,(R Z4245 u86 86)⟩,⟨⟨Z811,Z5350,Z811,Z811⟩,⟨Z1764,(R Z6024 u116 116),Z1764,Z1764⟩,⟨(R u57 Z3021 57),Z7112,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4531⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4775 u76 76) u86 86) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5615,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2164,(R Z6300 u80 80),Z2164,Z2164⟩,⟨Z3500,(R (R Z7650 u28 28) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4896 u76 76),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u91 Z1373 91),(R (R Z5721 u107 107) u117 117),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6548 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,(R (R Z4016 u76 76) u107 107)⟩,⟨⟨Z606,(R Z5227 u86 86),Z606,Z606⟩,⟨Z1634,Z5821,Z1634,Z1634⟩,⟨(R u63 (R u55 Z2827 55) 63),(R Z6923 u77 77),(R u63 (R u55 Z2827 55) 63),(R u63 (R u55 Z2827 55) 63)⟩,Z4303⟩,⟨⟨Z864,Z5376,Z864,Z864⟩,⟨Z1859,Z6080,Z1859,Z1859⟩,⟨(R Z3121 u116 116),(R Z7199 u80 80),(R Z3121 u116 116),(R Z3121 u116 116)⟩,Z4580⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4822 u76 76) u117 117),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u71 Z1169 71),(R Z5639 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2242,Z6352,Z2242,Z2242⟩,⟨Z3610,(R Z7751 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z421 65),Z4949,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 (R u84 Z1422 84) 91),(R Z5753 u107 107),(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨(R u57 Z2518 57),Z6644,(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4044 u76 76)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z5264 u86 86) u117 117),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1694 65),Z5850,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R (R Z2929 u104 104) u116 116) u119 119) u128 128),(R Z6980 u116 116),(R (R (R (R Z2929 u104 104) u116 116) u119 119) u128 128),(R (R (R (R Z2929 u104 104) u116 116) u119 119) u128 128)⟩,Z4404⟩,⟨⟨(R Z940 u20 20),Z5397,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1908,Z6136,Z1908,Z1908⟩,⟨Z3319,(R Z7308 u77 77),Z3319,Z3319⟩,Z4632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4651,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z947 84),(R Z5404 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1923 u117 117),Z6154,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3325,(R (R Z7359 u28 28) u77 77),Z3325,Z3325⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4832 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1196,(R Z5647 u117 117),Z1196,Z1196⟩,⟨Z2249,(R Z6362 u28 28),Z2249,Z2249⟩,⟨Z3637,Z7837,Z3637,Z3637⟩⟩,⟨⟨Z440,(R Z4975 u117 117),Z440,Z440⟩,⟨(R u84 Z1431 84),(R Z5758 u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2548 121),(R Z6694 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4076 u36 36)⟩,⟨⟨(R (R Z703 u77 77) u110 110),(R Z5271 u86 86),(R (R Z703 u77 77) u110 110),(R (R Z703 u77 77) u110 110)⟩,⟨(R u65 Z1703 65),(R Z5863 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2945 57),(R Z6998 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4415⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4687,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5549,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u71 Z2018 71),(R Z6194 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3384,(R (R Z7486 u80 80) u116 116),Z3384,Z3384⟩⟩,⟨⟨Z295,(R Z4861 u76 76),Z295,Z295⟩,⟨(R u57 Z1253 57),(R (R Z5675 u36 36) u107 107),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2294 u76 76),Z6440,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3725⟩,⟨⟨(R Z487 u76 76),(R Z5017 u117 117),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1498 u77 77),(R Z5783 u117 117),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R u55 Z2620 55),(R (R Z6846 u28 28) u116 116),(R u55 Z2620 55),(R u55 Z2620 55)⟩,(R Z4212 u86 86)⟩,⟨⟨(R (R Z754 u77 77) u80 80),(R (R Z5299 u86 86) u117 117),(R (R Z754 u77 77) u80 80),(R (R Z754 u77 77) u80 80)⟩,⟨Z1751,Z5986,Z1751,Z1751⟩,⟨(R u121 Z2961 121),(R Z7068 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4482 u36 36)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4724,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1072 u86 86) u117 117),Z5579,(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,⟨(R u121 Z2117 121),(R Z6252 u77 77),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3443,(R Z7589 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z327 71),(R Z4881 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1322,(R Z5699 u36 36),Z1322,Z1322⟩,⟨(R u63 Z2407 63),Z6502,(R u63 Z2407 63),(R u63 Z2407 63)⟩,(R (R Z3984 u76 76) u86 86)⟩,⟨⟨Z550,(R Z5047 u117 117),Z550,Z550⟩,⟨(R u91 Z1580 91),(R Z5805 u107 107),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6894,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z4272⟩,⟨⟨(R u1 Z823 1),(R Z5360 u36 36),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1790 u36 36) u39 39),(R Z6044 u80 80),(R (R Z1790 u36 36) u39 39),(R (R Z1790 u36 36) u39 39)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7130 u28 28),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩,Z4546⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4782 u76 76) u86 86),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u55 (R u7 Z1139 7) 55),(R Z5622 u107 107),(R u55 (R u7 Z1139 7) 55),(R u55 (R u7 Z1139 7) 55)⟩,⟨(R Z2185 u110 110),(R (R Z6310 u28 28) u80 80),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3517,Z7675,Z3517,Z3517⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4924 u86 86),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u91 Z1379 91),(R Z5734 u117 117),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u40 Z2463 40),Z6576,(R u40 Z2463 40),(R u40 Z2463 40)⟩,(R Z4024 u76 76)⟩,⟨⟨Z621,(R (R Z5243 u86 86) u117 117),Z621,Z621⟩,⟨(R (R Z1657 u80 80) u128 128),Z5830,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u63 (R u55 Z2836 55) 63),(R Z6935 u80 80),(R u63 (R u55 Z2836 55) 63),(R u63 (R u55 Z2836 55) 63)⟩,Z4372⟩,⟨⟨Z884,(R Z5382 u107 107),Z884,Z884⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6108 u77 77),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u126 Z3199 126),(R Z7253 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4600 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4660 u117 117),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z961 91),Z5410,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1931,(R Z6170 u77 77),Z1931,Z1931⟩,⟨Z3352,(R Z7402 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4840 u36 36) u76 76) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1205 u20 20),(R Z5655 u36 36),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2258,Z6392,Z2258,Z2258⟩,Z3645⟩,⟨⟨Z456,Z4984,Z456,Z456⟩,⟨Z1459,Z5765,Z1459,Z1459⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6745,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4092⟩,⟨⟨(R u7 Z710 7),(R Z5275 u86 86),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1731,Z5958,Z1731,Z1731⟩,⟨(R u121 Z2949 121),(R Z7037 u77 77),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4698,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5556 u107 107),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u40 (R (R Z2052 u36 36) u39 39) 40),Z6206,(R u40 (R (R Z2052 u36 36) u39 39) 40),(R u40 (R (R Z2052 u36 36) u39 39) 40)⟩,⟨Z3390,Z7504,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z302 7),(R Z4865 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 Z1270 121),(R Z5681 u36 36),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6452,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3756⟩,⟨⟨Z491,(R Z5023 u107 107),Z491,Z491⟩,⟨(R u126 Z1536 126),(R Z5790 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u55 Z2631 55),Z6878,(R u55 Z2631 55),(R u55 Z2631 55)⟩,(R Z4228 u86 86)⟩,⟨⟨Z772,(R Z5305 u86 86),Z772,Z772⟩,⟨Z1755,Z5996,Z1755,Z1755⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7073 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4494 u36 36)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4744 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1077,(R (R Z5589 u36 36) u107 107),Z1077,Z1077⟩,⟨(R Z2131 u107 107),(R Z6268 u77 77),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3469,(R Z7594 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z331 71),(R Z4887 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1337,(R Z5705 u36 36),Z1337,Z1337⟩,⟨(R u63 Z2420 63),Z6518,(R u63 Z2420 63),(R u63 Z2420 63)⟩,(R (R Z4002 u36 36) u76 76)⟩,⟨⟨Z557,Z5054,Z557,Z557⟩,⟨(R u91 Z1591 91),(R (R Z5811 u107 107) u117 117),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u55 Z2735 55),(R Z6899 u116 116),(R u55 Z2735 55),(R u55 Z2735 55)⟩,Z4288⟩,⟨⟨(R u65 Z843 65),Z5366,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1813 u107 107),Z6054,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z7155,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,Z4562⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4793 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5628 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2196,(R Z6322 u80 80),Z2196,Z2196⟩,⟨Z3524,(R Z7728 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z366 71),(R Z4932 u86 86),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 Z1388 91),Z5740,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R Z6596 u116 116),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128)⟩,(R Z4031 u76 76)⟩,⟨⟨Z653,(R (R Z5256 u36 36) u86 86),Z653,Z653⟩,⟨(R u1 Z1666 1),(R Z5839 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u55 (R u40 Z2884 40) 55),(R Z6943 u80 80),(R u55 (R u40 Z2884 40) 55),(R u55 (R u40 Z2884 40) 55)⟩,Z4384⟩,⟨⟨Z899,(R Z5387 u107 107),Z899,Z899⟩,⟨Z1888,Z6116,Z1888,Z1888⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R Z7293 u77 77) u80 80),(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩,(R Z4612 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4675,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1001 84),(R Z5517 u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1960,Z6178,Z1960,Z1960⟩,⟨Z3359,(R Z7428 u80 80),Z3359,Z3359⟩⟩,⟨⟨Z265,(R (R (R Z4845 u36 36) u76 76) u117 117),Z265,Z265⟩,⟨(R u84 Z1225 84),(R (R Z5663 u36 36) u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2279,Z6408,Z2279,Z2279⟩,Z3661⟩,⟨⟨Z464,(R (R Z4993 u36 36) u107 107),Z464,Z464⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5771,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2596,(R Z6772 u77 77),Z2596,Z2596⟩,Z4104⟩,⟨⟨(R u7 Z719 7),(R (R Z5283 u86 86) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1738 u36 36),(R Z5968 u77 77),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u121 Z2953 121),Z7046,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4456 u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4703,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1034,(R Z5562 u117 117),Z1034,Z1034⟩,⟨(R u40 (R Z2056 u36 36) 40),Z6224,(R u40 (R Z2056 u36 36) 40),(R u40 (R Z2056 u36 36) 40)⟩,⟨Z3417,(R Z7528 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4870 u76 76) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5687 u36 36),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2332,Z6468,Z2332,Z2332⟩,Z3800⟩,⟨⟨(R Z514 u27 27),Z5031,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1553,(R Z5794 u107 107),Z1553,Z1553⟩,⟨(R (R Z2662 u116 116) u119 119),(R Z6886 u80 80),(R (R Z2662 u116 116) u119 119),(R (R Z2662 u116 116) u119 119)⟩,(R (R Z4240 u86 86) u117 117)⟩,⟨⟨Z780,(R Z5336 u117 117),Z780,Z780⟩,⟨Z1760,Z6014,Z1760,Z1760⟩,⟨Z3018,Z7089,Z3018,Z3018⟩,(R Z4508 u36 36)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4749 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5604 u117 117),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6294 u80 80),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3475,(R Z7646 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u7 Z335 7),(R Z4892 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 Z1368 91),Z5715,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2449 u107 107),(R Z6536 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,(R Z4012 u76 76)⟩,⟨⟨(R (R Z569 u28 28) u140 140),(R (R Z5204 u86 86) u117 117),(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5818,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u126 Z2815 126),(R Z6919 u77 77),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4296⟩,⟨⟨(R u65 Z854 65),(R Z5373 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1846,(R Z6064 u28 28),Z1846,Z1846⟩,⟨(R (R Z3118 u116 116) u128 128),(R (R Z7178 u28 28) u77 77),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R Z4574 u117 117)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4797 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1161 71),Z5633,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2210 u171 171),(R Z6340 u80 80),(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨Z3550,(R Z7742 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u1 Z392 1),Z4942,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1392 91),Z5745,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u57 Z2509 57),(R Z6622 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4038 u76 76)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5261 u86 86),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1678 1),Z5845,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R (R (R Z2925 u104 104) u116 116) u119 119) u128 128),(R Z6961 u28 28),(R (R (R (R Z2925 u104 104) u116 116) u119 119) u128 128),(R (R (R (R Z2925 u104 104) u116 116) u119 119) u128 128)⟩,Z4396⟩,⟨⟨Z910,(R Z5393 u117 117),Z910,Z910⟩,⟨(R Z1897 u39 39),(R Z6130 u28 28),(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R Z7297 u28 28) u77 77) u80 80),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,Z4624⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4682,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1008 84),Z5535,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1974 u104 104) u110 110),Z6186,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z3376,(R (R (R Z7451 u28 28) u80 80) u116 116),Z3376,Z3376⟩⟩,⟨⟨Z270,(R Z4856 u76 76),Z270,Z270⟩,⟨Z1235,(R Z5670 u36 36),Z1235,Z1235⟩,⟨(R (R Z2290 u76 76) u107 107),Z6420,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3691⟩,⟨⟨Z483,(R Z5008 u117 117),Z483,Z483⟩,⟨Z1484,Z5777,Z1484,Z1484⟩,⟨Z2611,Z6822,Z2611,Z2611⟩,(R Z4192 u86 86)⟩,⟨⟨(R u7 Z725 7),(R (R Z5294 u86 86) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1743,Z5976,Z1743,Z1743⟩,⟨(R u121 Z2957 121),(R Z7056 u77 77),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4464⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4712 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1047,(R Z5573 u117 117),Z1047,Z1047⟩,⟨(R u57 Z2091 57),(R (R Z6236 u77 77) u80 80),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3427,Z7570,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4874 u76 76) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5693 u36 36),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2347 u77 77),(R Z6488 u116 116),(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3854⟩,⟨⟨(R u91 Z531 91),(R Z5038 u117 117),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u63 Z1562 63),(R Z5799 u107 107),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2667,Z6890,Z2667,Z2667⟩,(R Z4247 u86 86)⟩,⟨⟨(R u1 Z814 1),(R Z5352 u36 36),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,Z6030,Z1765,Z1765⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7118 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4777 u76 76) u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1129,(R Z5617 u107 107),Z1129,Z1129⟩,⟨Z2166,(R Z6302 u80 80),Z2166,Z2166⟩,⟨Z3501,Z7654,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4898 u76 76) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u91 Z1374 91),(R Z5723 u107 107),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6554 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,(R Z4020 u76 76)⟩,⟨⟨Z609,(R (R Z5231 u86 86) u117 117),Z609,Z609⟩,⟨Z1637,(R Z5824 u117 117),Z1637,Z1637⟩,⟨(R u55 Z2829 55),(R Z6925 u77 77),(R u55 Z2829 55),(R u55 Z2829 55)⟩,Z4304⟩,⟨⟨Z871,Z5377,Z871,Z871⟩,⟨(R (R Z1865 u104 104) u116 116),Z6086,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7217 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,Z4582⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4823 u76 76),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u71 Z1172 71),Z5641,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2243,Z6354,Z2243,Z2243⟩,⟨Z3613,(R (R Z7752 u28 28) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z422 65),Z4950,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1424 91),(R Z5754 u107 107),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u121 Z2535 121),(R Z6646 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4056 u86 86)⟩,⟨⟨Z695,(R Z5265 u86 86),Z695,Z695⟩,⟨(R u65 Z1695 65),Z5854,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z6990 u116 116),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,(R Z4405 u117 117)⟩,⟨⟨(R (R Z941 u20 20) u27 27),(R Z5399 u117 117),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1919,Z6138,Z1919,Z1919⟩,⟨Z3320,(R (R Z7322 u28 28) u77 77),Z3320,Z3320⟩,(R Z4636 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4655,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 (R u84 Z948 84) 91),Z5405,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1924,Z6160,Z1924,Z1924⟩,⟨Z3326,(R (R (R Z7360 u28 28) u77 77) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4836 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1197,(R Z5648 u117 117),Z1197,Z1197⟩,⟨Z2252,(R Z6364 u28 28),Z2252,Z2252⟩,Z3641⟩,⟨⟨Z446,Z4977,Z446,Z446⟩,⟨(R u84 Z1435 84),(R Z5759 u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2556 u117 117),(R Z6704 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4080⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z5272 u86 86),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R u65 Z1704 65),(R Z5864 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2946 57),(R (R Z6999 u28 28) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4416⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4688,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5551 u107 107),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u71 Z2021 71),(R Z6196 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3385,(R Z7491 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R Z296 u86 86),(R Z4862 u76 76),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u57 Z1254 57),(R (R (R Z5676 u36 36) u107 107) u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2295,(R Z6442 u116 116),Z2295,Z2295⟩,Z3727⟩,⟨⟨(R Z488 u76 76),Z5018,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1499 u77 77),(R Z5784 u117 117),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨Z2623,Z6849,Z2623,Z2623⟩,(R Z4215 u86 86)⟩,⟨⟨Z761,(R Z5301 u86 86),Z761,Z761⟩,⟨Z1752,Z5988,Z1752,Z1752⟩,⟨(R u121 Z2962 121),(R Z7070 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4484 u36 36)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4739 u36 36) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1073 u86 86) u117 117),(R Z5581 u117 117),(R (R Z1073 u86 86) u117 117),(R (R Z1073 u86 86) u117 117)⟩,⟨(R u121 Z2119 121),(R (R Z6256 u28 28) u77 77),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3445,(R Z7590 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z328 71),(R Z4883 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1328,(R Z5700 u36 36),Z1328,Z1328⟩,⟨Z2408,Z6506,Z2408,Z2408⟩,(R Z3988 u76 76)⟩,⟨⟨Z551,Z5049,Z551,Z551⟩,⟨(R u91 Z1584 91),(R (R Z5807 u107 107) u117 117),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2691 u20 20) u36 36),Z6895,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z4276⟩,⟨⟨(R u1 Z828 1),(R Z5361 u36 36),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1792,Z6046,Z1792,Z1792⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7133 u28 28),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩,Z4548⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4789 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5623 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2187 u110 110),(R (R Z6312 u28 28) u80 80),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3519,Z7682,Z3519,Z3519⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R Z4928 u86 86) u107 107),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u91 Z1384 91),Z5735,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u40 Z2472 40),Z6580,(R u40 Z2472 40),(R u40 Z2472 40)⟩,(R Z4026 u76 76)⟩,⟨⟨Z623,(R Z5245 u86 86),Z623,Z623⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5832 u117 117),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u63 (R u55 Z2840 55) 63),(R (R Z6936 u28 28) u80 80),(R u63 (R u55 Z2840 55) 63),(R u63 (R u55 Z2840 55) 63)⟩,(R Z4376 u36 36)⟩,⟨⟨(R Z885 u20 20),(R Z5383 u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1871,(R Z6110 u80 80),Z1871,Z1871⟩,⟨(R u126 Z3204 126),(R Z7254 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4602 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4666,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z997 84),(R Z5413 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u40 Z1937 40),(R Z6172 u77 77),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z3353,(R (R Z7413 u28 28) u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4842 u36 36) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1207 u20 20),(R (R Z5659 u36 36) u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2261,(R Z6394 u116 116),Z2261,Z2261⟩,Z3647⟩,⟨⟨Z459,Z4985,Z459,Z459⟩,⟨Z1461,Z5766,Z1461,Z1461⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6754 u28 28),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4096⟩,⟨⟨(R u7 Z713 7),(R (R Z5278 u86 86) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1732,Z5960,Z1732,Z1732⟩,⟨(R u121 Z2950 121),Z7041,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4440⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4699,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R Z5557 u107 107),Z1023,Z1023⟩,⟨(R u40 (R (R Z2053 u36 36) u39 39) 40),Z6208,(R u40 (R (R Z2053 u36 36) u39 39) 40),(R u40 (R (R Z2053 u36 36) u39 39) 40)⟩,⟨Z3412,(R Z7510 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z308 7),(R Z4866 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1271 121),(R (R Z5683 u36 36) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6456 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3794⟩,⟨⟨(R Z492 u76 76),(R (R Z5025 u107 107) u117 117),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u126 Z1539 126),(R Z5791 u107 107),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u55 Z2632 55),(R Z6881 u116 116),(R u55 Z2632 55),(R u55 Z2632 55)⟩,(R Z4233 u86 86)⟩,⟨⟨Z774,(R (R Z5307 u86 86) u117 117),Z774,Z774⟩,⟨Z1756,Z6002,Z1756,Z1756⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7076 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4498 u36 36) u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4745 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1079,(R Z5591 u36 36),Z1079,Z1079⟩,⟨Z2136,(R Z6272 u77 77),Z2136,Z2136⟩,⟨Z3470,(R (R Z7595 u28 28) u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z332 71),(R Z4889 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1338,Z5712,Z1338,Z1338⟩,⟨Z2429,Z6524,Z2429,Z2429⟩,(R (R Z4004 u36 36) u76 76)⟩,⟨⟨Z559,(R Z5197 u86 86),Z559,Z559⟩,⟨(R Z1603 u127 127),(R (R Z5812 u107 107) u117 117),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6907 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,Z4291⟩,⟨⟨(R u65 Z845 65),Z5368,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1814,Z6056,Z1814,Z1814⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7159,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,Z4564⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4794 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u55 (R u7 Z1148 7) 55),Z5629,(R u55 (R u7 Z1148 7) 55),(R u55 (R u7 Z1148 7) 55)⟩,⟨Z2198,(R Z6324 u80 80),Z2198,Z2198⟩,⟨Z3545,(R Z7730 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z4933 u86 86) u117 117),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u91 Z1389 91),Z5741,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z6602,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,(R Z4032 u76 76)⟩,⟨⟨Z654,(R Z5258 u86 86),Z654,Z654⟩,⟨(R u1 Z1672 1),Z5841,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u55 Z2885 55),Z6953,(R u55 Z2885 55),(R u55 Z2885 55)⟩,(R Z4388 u107 107)⟩,⟨⟨(R u84 Z904 84),(R Z5388 u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1893 u39 39),Z6118,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u63 (R u55 Z3228 55) 63),(R (R Z7294 u77 77) u80 80),(R u63 (R u55 Z3228 55) 63),(R u63 (R u55 Z3228 55) 63)⟩,(R Z4613 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4676,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1002 84),Z5518,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1969,Z6180,Z1969,Z1969⟩,⟨Z3372,(R (R Z7446 u28 28) u80 80),Z3372,Z3372⟩⟩,⟨⟨Z267,(R (R Z4846 u36 36) u76 76),Z267,Z267⟩,⟨(R u84 Z1226 84),(R Z5665 u36 36),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2280,(R Z6410 u28 28),Z2280,Z2280⟩,Z3663⟩,⟨⟨Z472,(R Z5000 u36 36),Z472,Z472⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5772,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R Z2607 u116 116),(R (R Z6783 u28 28) u80 80),(R Z2607 u116 116),(R Z2607 u116 116)⟩,(R Z4108 u117 117)⟩,⟨⟨(R u7 Z720 7),(R (R Z5288 u86 86) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1739,(R Z5970 u80 80),Z1739,Z1739⟩,⟨(R u121 Z2954 121),Z7050,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4460⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4704,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1038,Z5563,Z1038,Z1038⟩,⟨Z2083,(R Z6226 u116 116),Z2083,Z2083⟩,⟨Z3420,(R (R Z7529 u28 28) u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4871 u76 76) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1279 121),(R Z5688 u36 36),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2344 u77 77) u110 110),Z6472,(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,Z3821⟩,⟨⟨Z515,Z5033,Z515,Z515⟩,⟨Z1555,(R Z5796 u107 107),Z1555,Z1555⟩,⟨(R Z2663 u116 116),Z6887,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4243 u86 86)⟩,⟨⟨Z782,Z5338,Z782,Z782⟩,⟨Z1762,Z6020,Z1762,Z1762⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7097 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,Z4524⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4773 u76 76) u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5606,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6296 u80 80),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3491,(R Z7648 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4894 u76 76) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 Z1369 91),(R Z5718 u107 107),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6542 u28 28),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R (R Z570 u28 28) u140 140),(R Z5206 u86 86),(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5819 u117 117),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2821 u86 86) u117 117),(R Z6920 u77 77),(R (R Z2821 u86 86) u117 117),(R (R Z2821 u86 86) u117 117)⟩,(R Z4299 u117 117)⟩,⟨⟨(R u65 Z856 65),Z5374,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1848,Z6068,Z1848,Z1848⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7189 u80 80),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R Z4575 u117 117)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4817 u76 76) u107 107),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u71 Z1163 71),(R Z5634 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2212 u171 171),(R (R Z6342 u80 80) u116 116),(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨Z3551,(R Z7745 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R u1 Z398 1),Z4946,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1393 91),(R Z5748 u117 117),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u57 Z2512 57),Z6632,(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4040 u76 76)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5262 u86 86),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1689 65),(R Z5847 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2926 u116 116) u119 119) u128 128),(R Z6972 u28 28),(R (R (R Z2926 u116 116) u119 119) u128 128),(R (R (R Z2926 u116 116) u119 119) u128 128)⟩,Z4400⟩,⟨⟨(R Z915 u86 86),Z5394,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1899,(R Z6132 u28 28),Z1899,Z1899⟩,⟨Z3317,(R (R Z7298 u77 77) u80 80),Z3317,Z3317⟩,Z4628⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4683,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1010 84),Z5537,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1975 u110 110),Z6188,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3378,(R Z7454 u80 80),Z3378,Z3378⟩⟩,⟨⟨Z288,(R Z4857 u76 76),Z288,Z288⟩,⟨(R u57 Z1242 57),(R (R Z5672 u36 36) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6422,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3692⟩,⟨⟨Z484,Z5010,Z484,Z484⟩,⟨Z1495,(R Z5779 u117 117),Z1495,Z1495⟩,⟨(R Z2612 u116 116),(R Z6841 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R Z4200 u86 86)⟩,⟨⟨(R u71 Z748 71),(R Z5295 u86 86),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1746,Z5978,Z1746,Z1746⟩,⟨(R u121 Z2958 121),(R (R Z7058 u28 28) u77 77),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4470 u36 36)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4716 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1049,Z5575,Z1049,Z1049⟩,⟨(R u57 Z2093 57),(R Z6240 u77 77),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3428,Z7572,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z324 71),(R Z4876 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5695 u36 36),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2401,(R Z6494 u28 28),Z2401,Z2401⟩,Z3866⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5040,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u63 Z1563 63),(R Z5800 u107 107),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2668,(R Z6891 u28 28),Z2668,Z2668⟩,(R Z4248 u86 86)⟩,⟨⟨(R u1 Z817 1),(R Z5353 u36 36),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1779,Z6032,Z1779,Z1779⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7122,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R Z4540 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4779 u76 76) u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1132 7),(R Z5618 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2171,(R Z6304 u80 80),Z2171,Z2171⟩,⟨Z3503,Z7660,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4899 u76 76) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u91 Z1375 91),(R Z5728 u117 117),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2454,(R Z6560 u28 28),Z2454,Z2454⟩,(R Z4021 u76 76)⟩,⟨⟨Z615,(R Z5233 u86 86),Z615,Z615⟩,⟨(R Z1654 u128 128),Z5826,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u63 (R u55 Z2830 55) 63),(R Z6926 u77 77),(R u63 (R u55 Z2830 55) 63),(R u63 (R u55 Z2830 55) 63)⟩,Z4306⟩,⟨⟨Z873,(R Z5378 u117 117),Z873,Z873⟩,⟨(R (R Z1867 u104 104) u116 116),Z6092,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7228 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4584⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4824 u76 76),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1177 u119 119),(R Z5643 u117 117),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨Z2245,Z6356,Z2245,Z2245⟩,⟨Z3632,(R Z7763 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z427 65),Z4966,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 (R u84 Z1425 84) 91),(R Z5755 u107 107),(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R u121 Z2541 121),(R Z6648 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4060⟩,⟨⟨(R (R (R Z700 u77 77) u80 80) u110 110),(R Z5266 u86 86),(R (R (R Z700 u77 77) u80 80) u110 110),(R (R (R Z700 u77 77) u80 80) u110 110)⟩,⟨(R u65 Z1698 65),Z5855,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2939 57),(R Z6993 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4408 u117 117)⟩,⟨⟨(R (R Z942 u20 20) u27 27),Z5400,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R Z1920 u117 117),Z6142,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3321,(R Z7336 u77 77),Z3321,Z3321⟩,Z4640⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4658 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 (R u84 Z952 84) 91),Z5406,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨(R u40 Z1925 40),(R Z6162 u116 116),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z3328,(R Z7392 u77 77),Z3328,Z3328⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4838 u36 36) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1202,Z5650,Z1202,Z1202⟩,⟨Z2254,Z6368,Z2254,Z2254⟩,Z3642⟩,⟨⟨Z452,(R Z4982 u107 107),Z452,Z452⟩,⟨(R u84 Z1438 84),Z5761,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2560,Z6713,Z2560,Z2560⟩,Z4084⟩,⟨⟨Z705,(R (R Z5273 u86 86) u117 117),Z705,Z705⟩,⟨Z1712,Z5866,Z1712,Z1712⟩,⟨(R u57 Z2947 57),Z7031,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4422 u36 36)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4695 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5552 u107 107),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z2024 u104 104) u119 119),Z6200,(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,⟨Z3386,(R Z7502 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z297 u86 86),(R Z4863 u76 76),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5677 u36 36) u107 107),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2310,(R Z6444 u116 116),Z2310,Z2310⟩,Z3729⟩,⟨⟨(R Z489 u76 76),Z5019,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u126 Z1530 126),Z5786,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u55 Z2625 55),Z6863,(R u55 Z2625 55),(R u55 Z2625 55)⟩,(R (R Z4220 u86 86) u107 107)⟩,⟨⟨Z770,(R (R Z5303 u86 86) u117 117),Z770,Z770⟩,⟨Z1753,(R Z5990 u28 28),Z1753,Z1753⟩,⟨(R u121 Z2963 121),(R Z7071 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4486 u36 36)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4740 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1074 u86 86) u117 117),(R Z5582 u117 117),(R (R Z1074 u86 86) u117 117),(R (R Z1074 u86 86) u117 117)⟩,⟨(R u121 Z2126 121),(R Z6260 u77 77),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3446,(R Z7591 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z329 71),(R Z4884 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1331,(R (R Z5702 u36 36) u117 117),Z1331,Z1331⟩,⟨(R u63 Z2411 63),Z6508,(R u63 Z2411 63),(R u63 Z2411 63)⟩,(R Z3996 u76 76)⟩,⟨⟨Z553,(R Z5051 u117 117),Z553,Z553⟩,⟨(R u91 Z1585 91),(R Z5808 u107 107),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u55 Z2731 55),Z6897,(R u55 Z2731 55),(R u55 Z2731 55)⟩,Z4284⟩,⟨⟨(R u1 Z830 1),Z5363,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1794,Z6048,Z1794,Z1794⟩,⟨Z3071,(R Z7134 u28 28),Z3071,Z3071⟩,(R Z4556 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4790 u76 76) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1143 7),Z5625,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2188 u110 110),(R Z6316 u80 80),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3521,(R Z7693 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z361 71),(R Z4929 u86 86),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1385 91),Z5736,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6592,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,(R Z4028 u76 76)⟩,⟨⟨Z625,(R (R Z5247 u36 36) u86 86),Z625,Z625⟩,⟨Z1659,(R Z5833 u117 117),Z1659,Z1659⟩,⟨(R u55 (R Z2848 u39 39) 55),(R Z6937 u80 80),(R u55 (R Z2848 u39 39) 55),(R u55 (R Z2848 u39 39) 55)⟩,Z4377⟩,⟨⟨(R u84 Z892 84),(R Z5384 u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1876,(R Z6112 u80 80),Z1876,Z1876⟩,⟨(R u126 Z3206 126),(R (R Z7255 u28 28) u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4603 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4668,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z998 84),Z5415,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6174 u80 80),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z3355,(R Z7420 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4843 u36 36) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1213 84),(R Z5660 u36 36),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2264 u36 36),(R Z6396 u116 116),(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3649⟩,⟨⟨Z461,(R Z4987 u117 117),Z461,Z461⟩,⟨Z1464,Z5769,Z1464,Z1464⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6761,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4100⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5281 u86 86) u107 107) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1734 u36 36),Z5962,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u121 Z2951 121),Z7042,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4448⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4700,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1025,Z5559,Z1025,Z1025⟩,⟨(R u40 (R Z2054 u39 39) 40),Z6212,(R u40 (R Z2054 u39 39) 40),(R u40 (R Z2054 u39 39) 40)⟩,⟨Z3413,(R Z7520 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4868 u76 76) u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5684 u36 36),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6460,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3795⟩,⟨⟨Z493,(R Z5026 u107 107),Z493,Z493⟩,⟨(R u126 Z1542 126),(R (R Z5792 u107 107) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2660 u116 116) u119 119),Z6884,(R (R Z2660 u116 116) u119 119),(R (R Z2660 u116 116) u119 119)⟩,(R Z4236 u86 86)⟩,⟨⟨Z777,(R (R Z5308 u86 86) u117 117),Z777,Z777⟩,⟨Z1758,Z6004,Z1758,Z1758⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7079 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4499 u36 36) u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4747 u76 76) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1082,(R Z5593 u36 36),Z1082,Z1082⟩,⟨Z2151,(R Z6284 u77 77),Z2151,Z2151⟩,⟨Z3471,(R Z7633 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4890 u76 76) u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1339,(R Z5713 u117 117),Z1339,Z1339⟩,⟨Z2431,(R Z6526 u116 116),Z2431,Z2431⟩,(R Z4008 u76 76)⟩,⟨⟨Z561,(R Z5198 u86 86),Z561,Z561⟩,⟨Z1606,(R Z5814 u107 107),Z1606,Z1606⟩,⟨(R u126 Z2809 126),(R (R Z6917 u77 77) u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4292⟩,⟨⟨(R u65 Z847 65),(R Z5369 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1816 u107 107),Z6058,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7167,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,Z4568⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4795 u76 76) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u55 (R u7 Z1149 7) 55),Z5630,(R u55 (R u7 Z1149 7) 55),(R u55 (R u7 Z1149 7) 55)⟩,⟨Z2204,(R Z6328 u80 80),Z2204,Z2204⟩,⟨Z3546,(R Z7737 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z387,(R Z4934 u86 86),Z387,Z387⟩,⟨(R u91 Z1390 91),(R Z5743 u117 117),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),Z6604,(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128)⟩,(R (R Z4035 u76 76) u117 117)⟩,⟨⟨Z657,(R (R Z5259 u86 86) u107 107),Z657,Z657⟩,⟨(R u1 Z1674 1),(R Z5843 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u55 (R u40 Z2888 40) 55),Z6956,(R u55 (R u40 Z2888 40) 55),(R u55 (R u40 Z2888 40) 55)⟩,Z4389⟩,⟨⟨(R u84 Z905 84),Z5390,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1894 u39 39),Z6124,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u63 (R u55 Z3229 55) 63),(R (R Z7295 u77 77) u80 80),(R u63 (R u55 Z3229 55) 63),(R u63 (R u55 Z3229 55) 63)⟩,(R Z4614 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4679 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1004 84),Z5519,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1971 u104 104) u110 110),Z6182,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z3373,(R (R Z7449 u28 28) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z268,(R (R Z4847 u36 36) u76 76),Z268,Z268⟩,⟨(R u84 Z1227 84),(R Z5666 u36 36),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2282,(R Z6412 u28 28),Z2282,Z2282⟩,Z3689⟩,⟨⟨Z473,Z5006,Z473,Z473⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5775 u117 117),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R Z2608 u116 116),(R Z6790 u80 80),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z4112⟩,⟨⟨(R u7 Z722 7),(R Z5289 u86 86),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1740,(R Z5972 u80 80),Z1740,Z1740⟩,⟨(R u121 Z2955 121),(R (R Z7053 u77 77) u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4462⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4709 u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1044,Z5564,Z1044,Z1044⟩,⟨(R u57 Z2086 57),(R Z6228 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3422,Z7539,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1280 121),(R (R Z5689 u36 36) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2345 u77 77) u110 110),Z6484,(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,Z3823⟩,⟨⟨(R Z518 u27 27),Z5034,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1556,(R Z5797 u107 107),Z1556,Z1556⟩,⟨(R (R Z2664 u116 116) u119 119),Z6888,(R (R Z2664 u116 116) u119 119),(R (R Z2664 u116 116) u119 119)⟩,(R Z4244 u86 86)⟩,⟨⟨Z783,(R Z5348 u117 117),Z783,Z783⟩,⟨Z1763,(R Z6022 u116 116),Z1763,Z1763⟩,⟨(R u57 Z3020 57),(R Z7108 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4528⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4774 u76 76) u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5613 u117 117),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6298 u80 80),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3498,(R Z7649 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z337 7),(R Z4895 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 Z1372 91),(R Z5719 u107 107),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2451 u127 127),(R Z6544 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,(R (R Z4015 u76 76) u107 107)⟩,⟨⟨Z605,(R Z5222 u86 86),Z605,Z605⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5820,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u55 Z2826 55),(R (R Z6922 u28 28) u77 77),(R u55 Z2826 55),(R u55 Z2826 55)⟩,(R Z4300 u117 117)⟩,⟨⟨Z859,Z5375,Z859,Z859⟩,⟨Z1853,Z6076,Z1853,Z1853⟩,⟨(R Z3120 u128 128),(R (R Z7192 u28 28) u80 80),(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4576 u117 117)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4819 u76 76),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u71 Z1167 71),Z5636,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2215 u171 171),(R (R Z6344 u80 80) u116 116),(R Z2215 u171 171),(R Z2215 u171 171)⟩,⟨Z3609,(R (R Z7746 u28 28) u116 116),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z415 65),(R Z4948 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1421 91),Z5750,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u57 Z2516 57),Z6638,(R u57 Z2516 57),(R u57 Z2516 57)⟩,(R Z4042 u76 76)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5263 u86 86),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1692 65),(R Z5848 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2928 u104 104) u119 119) u128 128),Z6976,(R (R (R Z2928 u104 104) u119 119) u128 128),(R (R (R Z2928 u104 104) u119 119) u128 128)⟩,Z4403⟩,⟨⟨(R (R Z938 u20 20) u27 27),Z5395,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1902,Z6134,Z1902,Z1902⟩,⟨Z3318,(R (R Z7301 u77 77) u80 80),Z3318,Z3318⟩,Z4631⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4684,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1013 84),(R Z5538 u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1976 u104 104) u110 110),Z6190,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3380,(R Z7471 u80 80),Z3380,Z3380⟩⟩,⟨⟨Z291,(R (R Z4859 u76 76) u107 107),Z291,Z291⟩,⟨(R u57 Z1244 57),(R (R Z5673 u36 36) u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6424,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3694⟩,⟨⟨Z485,Z5015,Z485,Z485⟩,⟨(R Z1496 u77 77),Z5780,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2613,(R Z6844 u28 28),Z2613,Z2613⟩,(R Z4204 u86 86)⟩,⟨⟨(R u71 Z749 71),(R Z5296 u86 86),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1749,Z5980,Z1749,Z1749⟩,⟨(R u121 Z2959 121),(R Z7059 u77 77),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4478 u36 36) u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4722,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1060,(R Z5577 u117 117),Z1060,Z1060⟩,⟨(R u57 Z2095 57),(R Z6244 u77 77),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3430,(R Z7578 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4879 u76 76) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5696 u36 36),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2402,(R Z6496 u28 28),Z2402,Z2402⟩,Z3868⟩,⟨⟨Z547,(R Z5043 u117 117),Z547,Z547⟩,⟨(R u63 Z1569 63),(R (R Z5803 u107 107) u117 117),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2671,Z6892,Z2671,Z2671⟩,Z4260⟩,⟨⟨(R u1 Z819 1),(R (R Z5354 u36 36) u107 107),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1787 u36 36) u39 39),Z6036,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R u57 Z3032 57),(R Z7128 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4543⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4780 u76 76) u86 86) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1135 7),(R Z5620 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2177,(R Z6306 u80 80),Z2177,Z2177⟩,⟨Z3505,Z7663,Z3505,Z3505⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4901 u76 76),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u91 Z1376 91),Z5730,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u40 Z2459 40),(R (R Z6562 u28 28) u116 116),(R u40 Z2459 40),(R u40 Z2459 40)⟩,(R Z4022 u76 76)⟩,⟨⟨Z618,(R (R Z5235 u36 36) u86 86),Z618,Z618⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5828 u117 117),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u55 Z2832 55),(R Z6932 u80 80),(R u55 Z2832 55),(R u55 Z2832 55)⟩,Z4307⟩,⟨⟨Z882,Z5379,Z882,Z882⟩,⟨(R Z1868 u116 116),Z6102,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7238 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4590 u107 107)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4829 u76 76) u107 107),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1182,Z5644,Z1182,Z1182⟩,⟨Z2246,Z6358,Z2246,Z2246⟩,⟨Z3633,(R (R Z7764 u28 28) u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z428 65),Z4968,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1427 91),(R Z5756 u107 107),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2542 121),Z6664,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4068⟩,⟨⟨(R (R (R Z701 u77 77) u80 80) u110 110),(R (R Z5268 u86 86) u107 107),(R (R (R Z701 u77 77) u80 80) u110 110),(R (R (R Z701 u77 77) u80 80) u110 110)⟩,⟨(R u65 Z1700 65),(R Z5858 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2940 57),(R Z6995 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4412⟩,⟨⟨(R Z943 u27 27),Z5401,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1921 u117 117),Z6144,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z3322,(R Z7337 u77 77),Z3322,Z3322⟩,Z4642⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28470 ok28470)
