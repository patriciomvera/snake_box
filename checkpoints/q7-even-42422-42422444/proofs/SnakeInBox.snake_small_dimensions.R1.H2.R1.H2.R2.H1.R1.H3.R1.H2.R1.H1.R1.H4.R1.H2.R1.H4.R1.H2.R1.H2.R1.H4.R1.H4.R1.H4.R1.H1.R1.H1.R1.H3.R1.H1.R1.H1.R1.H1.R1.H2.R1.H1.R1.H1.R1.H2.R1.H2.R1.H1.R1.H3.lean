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
private def s40903 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109963646165050) (lf 1071957878195994672) (lf 57349)) (node (lf 125906229436549) (lf 1080949679992946716) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027736550504854511622) (lf 1117009263874195540) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1080995317645164718) (lf 1130534361642156102) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 13490004101) (lf 1026937269984591879) (lf 13490004101) (lf 13490004101)) (node (lf 7449600047) (lf 954873084245606452) (lf 7449600047) (lf 7449600047)) (node (lf 16040714443) (lf 1117018059967381604) (lf 16040714443) (lf 16040714443)) (node (lf 2056429) (lf 909801898499457032) (lf 2056429) (lf 2056429))) (node (node (lf 1543675923) (lf 5771722776) (lf 1543675923) (lf 1543675923)) (node (lf 16577405095) (lf 8855392020763685584954) (lf 16577405095) (lf 16577405095)) (node (lf 12691900407449987481624) (lf 1130525562193559572) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3260711) (lf 8781415872393642328084) (lf 3260711) (lf 3260711))) (node (node (lf 1946320908) (lf 1117012562409111576) (lf 1946320908) (lf 1946320908)) (node (lf 4362584112) (lf 1035944475950366804) (lf 4362584112) (lf 4362584112)) (node (lf 57181383442468) (lf 134701315325990) (lf 57181383442468) (lf 57181383442468)) (node (lf 105562176487448) (lf 765702103586127908) (lf 105562176487448) (lf 105562176487448)))) (node (node (node (lf 1335429) (lf 109964048785472) (lf 104465953521726) (lf 1335429)) (node (lf 11208532105) (lf 105560230330412) (lf 11208532105) (lf 11208532105)) (node (lf 118760746303624) (lf 9150621005030519259220) (lf 118760746303624) (lf 118760746303624)) (node (lf 974899) (lf 6272523563778688778248) (lf 974899) (lf 974899))) (node (node (lf 81000834017446539126980612) (lf 136348502523990) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62126769446929) (lf 8043735278220454035508) (lf 62126769446929) (lf 62126769446929)) (node (lf 5839167571) (lf 1130500272620437512) (lf 5839167571) (lf 5839167571)) (node (lf 3195139) (lf 666609717644263436) (lf 3195139) (lf 3195139))) (node (node (lf 46731190542357) (lf 954865381221548056) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622837) (lf 9150611983537613340730) (lf 16711622837) (lf 16711622837)) (node (lf 51683154018330) (lf 1130514567211335702) (lf 51683154018330) (lf 51683154018330)) (node (lf 3244351) (lf 909809593067192342) (lf 3244351) (lf 3244351))) (node (node (lf 12819095703) (lf 918820090991181852) (lf 12819095703) (lf 12819095703)) (node (lf 5570650179) (lf 1035951073020133472) (lf 5570650179) (lf 5570650179)) (node (lf 65428391780423) (lf 134702523875376) (lf 65428391780423) (lf 65428391780423)) (node (lf 136348770959384) (lf 828755801064947750) (lf 136348770959384) (lf 136348770959384)))) (node (node (node (lf 2483101701) (lf 116561655423060) (lf 1071975470918910040) (lf 2483101701)) (node (lf 58827026571307) (lf 116555346772012) (lf 58827026571307) (lf 58827026571307)) (node (lf 927853687049044106) (lf 125351439925334) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056371) (lf 909801896485797896) (lf 2056371) (lf 2056371))) (node (node (lf 647199) (lf 1117015861950873696) (lf 647199) (lf 647199)) (node (lf 3557187603) (lf 981883681927544884) (lf 3557187603) (lf 3557187603)) (node (lf 46734747664404) (lf 1130484879725854732) (lf 46734747664404) (lf 46734747664404)) (node (lf 3244301) (lf 828755799320117260) (lf 3244301) (lf 3244301))) (node (node (lf 810733704834072708) (lf 119860189937688) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 32438948806682) (lf 9150539929242110165056) (lf 32438948806682) (lf 32438948806682)) (node (lf 6376087639) (lf 138003608223770) (lf 6376087639) (lf 6376087639)) (node (lf 3195211) (lf 8191264178321450680342) (lf 3195211) (lf 3195211))) (node (node (lf 1335331) (lf 8043645193033766928412) (lf 1335331) (lf 1335331)) (node (lf 55531042021381) (lf 8486457149184428113996) (lf 55531042021381) (lf 55531042021381)) (node (lf 66528037642343) (lf 134703463465030) (lf 66528037642343) (lf 66528037642343)) (node (lf 9328836652) (lf 7453367402570055188518) (lf 9328836652) (lf 9328836652)))) (node (node (node (lf 13221666949) (lf 954875280517398604) (lf 8191327257303536304202) (lf 13221666949)) (node (lf 24741897609229) (lf 1035953265466703916) (lf 24741897609229) (lf 24741897609229)) (node (lf 129756131049612) (lf 1035947768177016922) (lf 129756131049612) (lf 129756131049612)) (node (lf 16712130791) (lf 7969786148149640167432) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695919) (lf 131948912394247) (lf 1695919) (lf 1695919)) (node (lf 29140413874196) (lf 864793390150582330) (lf 29140413874196) (lf 29140413874196)) (node (lf 4353854988144777773126) (lf 1130514566540247052) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 3162391) (lf 7969903243938975268876) (lf 3162391) (lf 3162391))) (node (node (lf 48929945329673) (lf 1035944469373550616) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362592303) (lf 9150611986836148224064) (lf 4362592303) (lf 4362592303)) (node (lf 1859683) (lf 134701181108260) (lf 1859683) (lf 1859683)) (node (lf 3228009) (lf 12348882970) (lf 3228009) (lf 3228009))) (node (node (lf 1351717) (lf 8855392004271011168284) (lf 1351717) (lf 1351717)) (node (lf 125907571875973) (lf 9150593979034708475980) (lf 125907571875973) (lf 125907571875973)) (node (lf 1957999) (lf 138001460822078) (lf 1957999) (lf 1957999)) (node (lf 1008905281637974068) (lf 1071957877793341482) (lf 1008905281637974068) (lf 1008905281637974068))))) (node (node (node (node (lf 548869) (lf 981886982677020730) (lf 8191264192615101841456) (lf 548869)) (node (lf 1324114368157466630) (lf 954862082686615596) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 927851487757353094) (lf 9150566961834990714964) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 62129856913457) (lf 1130534361910591562) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 106507) (lf 116557293109332) (lf 106507) (lf 106507)) (node (lf 16040468655) (lf 1026930678283665460) (lf 16040468655) (lf 16040468655)) (node (lf 1071978770998051014) (lf 9150666050922397696102) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1941693) (lf 666609712409772044) (lf 1941693) (lf 1941693))) (node (node (lf 3422773267) (lf 7113900056) (lf 3422773267) (lf 3422773267)) (node (lf 12819161239) (lf 1026922976333447226) (lf 12819161239) (lf 12819161239)) (node (lf 136904298930377) (lf 1130534358286712852) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195179) (lf 909828289731313684) (lf 3195179) (lf 3195179))) (node (node (lf 103914386137229) (lf 1117015860944044056) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691389105) (lf 123158724870230) (lf 106115691389105) (lf 106115691389105)) (node (lf 130307497435301) (lf 1103478677137915946) (lf 130307497435301) (lf 130307497435301)) (node (lf 112159514787864) (lf 8781442902787499622436) (lf 112159514787864) (lf 112159514787864)))) (node (node (node (lf 1335431) (lf 105562176667712) (lf 107764488405060) (lf 1335431)) (node (lf 12416589989) (lf 126457259802668) (lf 12416589989) (lf 12416589989)) (node (lf 50032947060803) (lf 1008926169741606998) (lf 50032947060803) (lf 50032947060803)) (node (lf 64877763379250) (lf 7969624018563054534664) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 7526974222789667537028) (lf 1035947770391609434) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11216124835161333678096) (lf 954862084163272756) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6107619411) (lf 1130511267736879112) (lf 6107619411) (lf 6107619411)) (node (lf 3260675) (lf 747674506507796492) (lf 3260675) (lf 3260675))) (node (node (lf 46732801187861) (lf 1035930175722176536) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526453) (lf 1080966172667363386) (lf 12953526453) (lf 12953526453)) (node (lf 137453853434058) (lf 137998776467478) (lf 137453853434058) (lf 137453853434058)) (node (lf 3178821) (lf 7453232285785140805654) (lf 3178821) (lf 3178821))) (node (node (lf 15100797085) (lf 85769020866588) (lf 15100797085) (lf 15100797085)) (node (lf 14161584323) (lf 125357748207716) (lf 14161584323) (lf 14161584323)) (node (lf 131407143526567) (lf 1103489672657010736) (lf 131407143526567) (lf 131407143526567)) (node (lf 1026906486276390940) (lf 828759099599880230) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 4630618117) (lf 119860190306394) (lf 7453367415764194721854) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 123151745466412) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1679437) (lf 1080990361923141718) (lf 1679437) (lf 1679437)) (node (lf 9224480056518695862450) (lf 7453223270889304653832) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1187975) (lf 125351439925259) (lf 1187975) (lf 1187975)) (node (lf 12550840499) (lf 8486511179185817124916) (lf 12550840499) (lf 12550840499)) (node (lf 117112149942421) (lf 1130493675819008012) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162383) (lf 8781415867995595816972) (lf 3162383) (lf 3162383))) (node (node (lf 954862087519248516) (lf 13422641176) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1126003273486450858) (lf 1035933474257289280) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 123710025195679) (lf 1103473179177041956) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211601) (lf 909817289648668698) (lf 3211601) (lf 3211601))) (node (node (lf 3422871587) (lf 954873082634993692) (lf 3422871587) (lf 3422871587)) (node (lf 11953940565911115702276) (lf 981896874993303628) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1621361844068098148) (lf 134704671424600) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 7113900043) (lf 909818391173873702) (lf 7113900043) (lf 7113900043)))) (node (node (node (lf 319495) (lf 1035940073810214988) (lf 1071978764487688286) (lf 319495)) (node (lf 24741830492172) (lf 1080990361923141676) (lf 24741830492172) (lf 24741830492172)) (node (lf 647243) (lf 1117012562409242714) (lf 647243) (lf 647243)) (node (lf 66528440295513) (lf 972878683709308936) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 3288473613) (lf 1117024658043895920) (lf 3288473613) (lf 3288473613)) (node (lf 103915996881045) (lf 981894682412531770) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287348821) (lf 1130485979774369812) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326231) (lf 828744804740546580) (lf 3326231) (lf 3326231))) (node (node (lf 50029859659795) (lf 119852807929880) (lf 50029859659795) (lf 50029859659795)) (node (lf 11732417495893935505438) (lf 1080969471202246720) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 7181492323) (lf 1130496976098770982) (lf 7181492323) (lf 7181492323)) (node (lf 3285391) (lf 972888576092618778) (lf 3285391) (lf 3285391))) (node (node (lf 55528894341157) (lf 85769021210652) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182341) (lf 9150611993433217990732) (lf 125908377182341) (lf 125908377182341)) (node (lf 7584211047) (lf 1130514570298343492) (lf 7584211047) (lf 7584211047)) (node (lf 1035926877187244043) (lf 7969876238833885413418) (lf 1035926877187244043) (lf 1035926877187244043))))) (node (node (node (node (lf 548875) (lf 102261695397899) (lf 972874283515314224) (lf 548875)) (node (lf 15503515811) (lf 109963645501484) (lf 15503515811) (lf 15503515811)) (node (lf 1035941177349128326) (lf 8855446078252865290324) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132507192107185) (lf 134705073422430) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1155211) (lf 1117009265149542484) (lf 1155211) (lf 1155211)) (node (lf 12819226791) (lf 7822338320538517733428) (lf 12819226791) (lf 12819226791)) (node (lf 6510190609) (lf 1130484879457419272) (lf 6510190609) (lf 6510190609)) (node (lf 7986733119) (lf 6493920523659648335884) (lf 7986733119) (lf 7986733119))) (node (node (lf 14161191059) (lf 954862082686615576) (lf 14161191059) (lf 14161191059)) (node (lf 855785096216887446) (lf 1116994970223034426) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 136354476007624) (lf 1130496975025029142) (lf 136354476007624) (lf 136354476007624)) (node (lf 3178801) (lf 1071957876316946452) (lf 3178801) (lf 3178801))) (node (node (lf 4228112411) (lf 126450951569432) (lf 4228112411) (lf 4228112411)) (node (lf 12953559217) (lf 131954818023510) (lf 12953559217) (lf 12953559217)) (node (lf 9003074083391570215076) (lf 1130511270018580522) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 119856096296984) (lf 101166076461092) (lf 119856096296984) (lf 119856096296984)))) (node (node (node (lf 1597579) (lf 105560230330379) (lf 108864000032838) (lf 1597579)) (node (lf 828759099600830600) (lf 981896874993221676) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 99740291179273090748661770) (lf 1080983764853276758) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007251) (lf 828744803935240200) (lf 2007251) (lf 2007251))) (node (node (lf 139275) (lf 1117012563684425818) (lf 139275) (lf 139275)) (node (lf 12953460881) (lf 1008905279020646452) (lf 12953460881) (lf 12953460881)) (node (lf 14698569923) (lf 1130514566271811592) (lf 14698569923) (lf 14698569923)) (node (lf 3178761) (lf 1071933684510310412) (lf 3178761) (lf 3178761))) (node (node (lf 83418980840616371454885892) (lf 105558888153112) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1531963) (lf 981894682815184960) (lf 1531963) (lf 1531963)) (node (lf 53332690034775) (lf 138000118136858) (lf 53332690034775) (lf 53332690034775)) (node (lf 3342661) (lf 909828289865531414) (lf 3342661) (lf 3342661))) (node (node (lf 15101075613) (lf 7822230220953321111580) (lf 15101075613) (lf 15101075613)) (node (lf 15235342531) (lf 1080990367828803686) (lf 15235342531) (lf 15235342531)) (node (lf 1108016365720846534) (lf 1103500667773452336) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 1116978477548142603) (lf 882806693175001126) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 9463472261) (lf 125357748478052) (lf 909831585313407038) (lf 9463472261)) (node (lf 102816082649251) (lf 131948912230444) (lf 102816082649251) (lf 102816082649251)) (node (lf 5167947789) (lf 1117024657037197398) (lf 5167947789) (lf 5167947789)) (node (lf 2007221) (lf 8781397851398063046664) (lf 2007221) (lf 2007221))) (node (node (lf 1302667) (lf 1117018061242564708) (lf 1302667) (lf 1302667)) (node (lf 1466531) (lf 8486529193584326639668) (lf 1466531) (lf 1466531)) (node (lf 9002984002601856041108) (lf 1103478675124649996) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3293455) (lf 882806691430170636) (lf 3293455) (lf 3293455))) (node (node (lf 84023517438318590189256710) (lf 1008918473160097816) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12685107357) (lf 981890278997311552) (lf 12685107357) (lf 12685107357)) (node (lf 1008928926708908190) (lf 1130500274499485732) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178841) (lf 891806189405683738) (lf 3178841) (lf 3178841))) (node (node (lf 11208532131) (lf 1117002669220626460) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289283) (lf 112157300277324) (lf 117111747289283) (lf 117111747289283)) (node (lf 60480320979018) (lf 134706147819630) (lf 60480320979018) (lf 60480320979018)) (node (lf 136347495268359) (lf 8191147095726255112234) (lf 136347495268359) (lf 136347495268359)))) (node (node (node (lf 1368199) (lf 1117004865827602439) (lf 1368199) (lf 1368199)) (node (lf 3288719399) (lf 1117024657037197356) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 1035951066711900256) (lf 5302214727) (lf 5302214727)) (node (lf 8121024600) (lf 7305766411889671651336) (lf 8121024600) (lf 8121024600))) (node (node (lf 401425) (lf 918820090991050776) (lf 401425) (lf 401425)) (node (lf 9002857884217955877012) (lf 1117002671233892410) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348761) (lf 1103478675661520916) (lf 53332287348761) (lf 53332287348761)) (node (lf 3277083) (lf 909808493555564564) (lf 3277083) (lf 3277083))) (node (node (lf 85232590831888008332066826) (lf 7114244120) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953575599) (lf 981896882375311436) (lf 12953575599) (lf 12953575599)) (node (lf 15504007363) (lf 138001058676774) (lf 15504007363) (lf 15504007363)) (node (lf 3187075) (lf 130849266532378) (lf 3187075) (lf 3187075))) (node (node (lf 10773348923200854310916) (lf 9150566931048665137180) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670170696942895236) (lf 1117004865827848268) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449960495) (lf 1130534361507938372) (lf 7449960495) (lf 7449960495)) (node (lf 1080962874132037639) (lf 8191264189316566958122) (lf 1080962874132037639) (lf 1080962874132037639))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116994970222804999) (lf 1071953475720249392) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 1116994970222805036) (lf 15503515811) (lf 15503515811)) (node (lf 119310502109321) (lf 8855464092651374805076) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175186096) (lf 138004682096744) (lf 16175186096) (lf 16175186096))) (node (node (lf 42333143932933) (lf 126452897726550) (lf 42333143932933) (lf 42333143932933)) (node (lf 35737416622125) (lf 918833287144243252) (lf 35737416622125) (lf 35737416622125)) (node (lf 12396716473472877428752) (lf 1103473177297993736) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 7919616062) (lf 7305577262904345001996) (lf 7919616062) (lf 7919616062))) (node (node (lf 1220629) (lf 1035926877187244056) (lf 1220629) (lf 1220629)) (node (lf 1107989974287171734) (lf 8855419042361449857082) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 52232909840411) (lf 138001058545686) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326257) (lf 7969903248337021779988) (lf 3326257) (lf 3326257))) (node (node (lf 6375858207) (lf 136347495776280) (lf 6375858207) (lf 6375858207)) (node (lf 4765294659) (lf 119860190068826) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616103) (lf 1130525563669954602) (lf 61029942616103) (lf 61029942616103)) (node (lf 126453166161944) (lf 8781532974780047196196) (lf 126453166161944) (lf 126453166161944)))) (node (node (node (lf 7158066364012550996100) (lf 1116998268757737483) (lf 111063023288394) (lf 7158066364012550996100)) (node (lf 101166882275464) (lf 116554004594732) (lf 101166882275464) (lf 101166882275464)) (node (lf 120410416455883) (lf 123152416637014) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023635) (lf 7969669054559328321544) (lf 2023635) (lf 2023635))) (node (node (lf 253963) (lf 123154362876000) (lf 253963) (lf 253963)) (node (lf 1080969475564880016) (lf 1080962874132316212) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 48933972369429) (lf 137997836943368) (lf 48933972369429) (lf 48933972369429)) (node (lf 3293449) (lf 8191093036038052151308) (lf 3293449) (lf 3293449))) (node (node (lf 99516339626117) (lf 1116998268757737496) (lf 99516339626117) (lf 99516339626117)) (node (lf 32439015923739) (lf 9150503900445091135552) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690001951) (lf 138001460477978) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260743) (lf 7453340372176197894166) (lf 3260743) (lf 3260743))) (node (node (lf 123158188507292) (lf 8855247889082935050268) (lf 123158188507292) (lf 123158188507292)) (node (lf 46734412128323) (lf 1117024662405972080) (lf 46734412128323) (lf 46734412128323)) (node (lf 1108016365720617126) (lf 138000521297968) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 105562444922924) (lf 999900283486847014) (lf 105562444922924) (lf 105562444922924)))) (node (node (node (lf 10000375941) (lf 13422911594) (lf 1071964470836527172) (lf 10000375941)) (node (lf 102266058326154) (lf 1117012562409111596) (lf 102266058326154) (lf 102266058326154)) (node (lf 130305886871693) (lf 8855446081551400173658) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121147479) (lf 7453250292487068925960) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433735) (lf 1080990363735162982) (lf 1433735) (lf 1433735)) (node (lf 1482805) (lf 8855473082258443518004) (lf 1482805) (lf 1482805)) (node (lf 52232775720983) (lf 1130507969470382092) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227925) (lf 999900281742016524) (lf 3227925) (lf 3227925))) (node (node (lf 86871553228934) (lf 116554004594712) (lf 86871553228934) (lf 86871553228934)) (node (lf 864795044787683484) (lf 1008911876761583680) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 6510338137) (lf 1103490771363348516) (lf 6510338137) (lf 6510338137)) (node (lf 3211615) (lf 1071953475719790618) (lf 3211615) (lf 3211615))) (node (node (lf 11476983971) (lf 954848888681562140) (lf 11476983971) (lf 11476983971)) (node (lf 125907840344261) (lf 9150566957436944203852) (lf 125907840344261) (lf 125907840344261)) (node (lf 16175177957) (lf 1103492972131467326) (lf 16175177957) (lf 16175177957)) (node (lf 109963243511860) (lf 909828291207708714) (lf 109963243511860) (lf 109963243511860)))) (node (node (node (lf 9739988966106397196292) (lf 981901276059746388) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4228243499) (lf 8412580087702768582708) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 1117015860944126048) (lf 7449731143) (lf 7449731143)) (node (lf 1121531563521802424) (lf 8191246156226359771144) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1187977) (lf 1116978477548142616) (lf 1187977) (lf 1187977)) (node (lf 12819308711) (lf 9150503897146556252218) (lf 12819308711) (lf 12819308711)) (node (lf 66526426865689) (lf 1103490770289606676) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227941) (lf 828753600833699860) (lf 3227941) (lf 3227941))) (node (node (lf 15944730714125) (lf 1026940568519524376) (lf 15944730714125) (lf 15944730714125)) (node (lf 864796144299262110) (lf 1117004871196672076) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 57731139264549) (lf 1103492970520854566) (lf 57731139264549) (lf 57731139264549)) (node (lf 85771235328024) (lf 7010528450110397169700) (lf 85771235328024) (lf 85771235328024))) (node (node (lf 125906229436579) (lf 1026906484061798428) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687883331) (lf 1026937269984608340) (lf 56630687883331) (lf 56630687883331)) (node (lf 131957436235982) (lf 1130525565549002822) (lf 131957436235982) (lf 131957436235982)) (node (lf 1116991671687872523) (lf 1071950177185366058) (lf 1116991671687872523) (lf 1116991671687872523)))))) (node (node (node (node (node (lf 90117) (lf 918836587893719098) (lf 7453340386469849055280) (lf 90117)) (node (lf 1026919682161262724) (lf 1116978477548781596) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 113812943986883) (lf 8265123246295321624660) (lf 113812943986883) (lf 113812943986883)) (node (lf 131407076245678) (lf 1130525565817438282) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 13490069641) (lf 1026937269984591883) (lf 13490069641) (lf 13490069641)) (node (lf 11879702699) (lf 109963243077684) (lf 11879702699) (lf 11879702699)) (node (lf 14966972615) (lf 9150666049822886068324) (lf 14966972615) (lf 14966972615)) (node (lf 2056381) (lf 8191327221019652587528) (lf 2056381) (lf 2056381))) (node (node (lf 1812111379) (lf 123151745122328) (lf 1812111379) (lf 1812111379)) (node (lf 16577405079) (lf 9150539925943575281722) (lf 16577405079) (lf 16577405079)) (node (lf 123709622493385) (lf 134700107366420) (lf 123709622493385) (lf 123709622493385)) (node (lf 3309863) (lf 828759098391920660) (lf 3309863) (lf 3309863))) (node (node (lf 10537312397) (lf 1026943867054456856) (lf 10537312397) (lf 10537312397)) (node (lf 4362584112) (lf 116561655185492) (lf 4362584112) (lf 4362584112)) (node (lf 55531914428452) (lf 137999850209318) (lf 55531914428452) (lf 55531914428452)) (node (lf 105562444922904) (lf 8781415881189735350308) (lf 105562444922904) (lf 105562444922904)))) (node (node (node (lf 1597573) (lf 109964048818240) (lf 909834889216999492) (lf 1597573)) (node (lf 12416589991) (lf 1116998268757737516) (lf 12416589991) (lf 12416589991)) (node (lf 118760746287240) (lf 1080980466318524500) (lf 118760746287240) (lf 118760746287240)) (node (lf 811091) (lf 6493884492663606050824) (lf 811091) (lf 811091))) (node (node (lf 112710479126669) (lf 136348770959446) (lf 112710479126669) (lf 112710479126669)) (node (lf 11215908654132681342992) (lf 8265096207105371308084) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107603027) (lf 134702523547656) (lf 6107603027) (lf 6107603027)) (node (lf 3219847) (lf 8781316788803793485836) (lf 3219847) (lf 3219847))) (node (node (lf 29138736029701) (lf 102260353220632) (lf 29138736029701) (lf 29138736029701)) (node (lf 1581241) (lf 1035930175990972474) (lf 1581241) (lf 1581241)) (node (lf 50033282596890) (lf 1103500666028621846) (lf 50033282596890) (lf 50033282596890)) (node (lf 3277119) (lf 7453223278585886048278) (lf 3277119) (lf 3277119))) (node (node (lf 14966579351) (lf 954848888547016732) (lf 14966579351) (lf 14966579351)) (node (lf 6644392003) (lf 123158724952160) (lf 6644392003) (lf 6644392003)) (node (lf 65428391780391) (lf 138001058758704) (lf 65428391780391) (lf 65428391780391)) (node (lf 810733704162213916) (lf 7231889380094826070054) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 4630585349) (lf 116561655455828) (lf 122058139566174) (lf 4630585349)) (node (lf 58826892337187) (lf 1080980466318344236) (lf 58826892337187) (lf 58826892337187)) (node (lf 981897982156300426) (lf 1080989262411497558) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1859795) (lf 972852292208508936) (lf 1859795) (lf 1859795))) (node (node (lf 647215) (lf 1117015862219309152) (lf 647215) (lf 647215)) (node (lf 3959840803) (lf 8855419039062914973748) (lf 3959840803) (lf 3959840803)) (node (lf 48384216432660) (lf 1130485979237498892) (lf 48384216432660) (lf 48384216432660)) (node (lf 3260685) (lf 7453250294686092181516) (lf 3260685) (lf 3260685))) (node (node (lf 954848892909928580) (lf 123158724870168) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227824150620029098) (lf 981890277923536960) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6376087631) (lf 16442523674) (lf 6376087631) (lf 6376087631)) (node (lf 3244363) (lf 8191327228716233981974) (lf 3244363) (lf 3244363))) (node (node (lf 2617548835) (lf 8265006121918684200988) (lf 2617548835) (lf 2617548835)) (node (lf 11953868503918561476612) (lf 954875278302806092) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 66528037642341) (lf 138001998348358) (lf 66528037642341) (lf 66528037642341)) (node (lf 119856096297004) (lf 7453376409769309945894) (lf 119856096297004) (lf 119856096297004)))) (node (node (node (lf 13221798021) (lf 981896878281670732) (lf 999917871512141912) (lf 13221798021)) (node (lf 26941055082509) (lf 125351439925292) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062962225558880396) (lf 8855473103149164445786) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2040055) (lf 8781442887394336833544) (lf 2040055) (lf 2040055))) (node (node (lf 7600842271574581133446) (lf 131948912394251) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3557064724) (lf 9150449853951027707962) (lf 3557064724) (lf 3557064724)) (node (lf 4353854988144777773078) (lf 1130525561656688652) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 3227927) (lf 8191264172823892541452) (lf 3227927) (lf 3227927))) (node (node (lf 48380189523988) (lf 116555346771992) (lf 48380189523988) (lf 48380189523988)) (node (lf 4362592287) (lf 1035933474525855808) (lf 4362592287) (lf 4362592287)) (node (lf 6913040483) (lf 137999715991588) (lf 6913040483) (lf 6913040483)) (node (lf 3309929) (lf 909831583300042778) (lf 3309929) (lf 3309929))) (node (node (lf 29140078338083) (lf 9150539909450900865052) (lf 29140078338083) (lf 29140078338083)) (node (lf 125908377247941) (lf 8486529206778466173004) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129856929895) (lf 1130534361105285182) (lf 62129856929895) (lf 62129856929895)) (node (lf 1008905281906409524) (lf 7453340383171314171946) (lf 1008905281906409524) (lf 1008905281906409524))))) (node (node (node (node (lf 286727) (lf 1026922978950807610) (lf 909823888732012592) (lf 286727)) (node (lf 1324114368627269638) (lf 1026919677798285356) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 8486430125394151096454) (lf 8412724220483030745172) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584210993) (lf 1103503968992739416) (lf 7584210993) (lf 7584210993))) (node (node (lf 221195) (lf 1080980468130512980) (lf 221195) (lf 221195)) (node (lf 11745452199) (lf 1035937877538422836) (lf 11745452199) (lf 11745452199)) (node (lf 6510207053) (lf 1117024657037197418) (lf 6510207053) (lf 6510207053)) (node (lf 137455329968316) (lf 6051198665889813790732) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 5570256915) (lf 131948911886360) (lf 5570256915) (lf 5570256915)) (node (lf 16577454247) (lf 1035930175722405946) (lf 16577454247) (lf 16577454247)) (node (lf 123159866671304) (lf 137998775828502) (lf 123159866671304) (lf 123159866671304)) (node (lf 3244331) (lf 972878684514615316) (lf 3244331) (lf 3244331))) (node (node (lf 103364630315148) (lf 1035953265466703896) (lf 103364630315148) (lf 103364630315148)) (node (lf 12953575609) (lf 125357748158550) (lf 12953575609) (lf 12953575609)) (node (lf 1099008066820260036) (lf 1130500274902138922) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 116557561364504) (lf 909828290805055524) (lf 116557561364504) (lf 116557561364504)))) (node (node (node (lf 1597575) (lf 981890281211904064) (lf 909835988728627270) (lf 1597575)) (node (lf 11879620745) (lf 131954818023468) (lf 11879620745) (lf 11879620745)) (node (lf 58829979623499) (lf 1026940568519524438) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023669) (lf 828743704423596040) (lf 2023669) (lf 2023669))) (node (node (lf 918813498284261508) (lf 119856096428122) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12953460911) (lf 8855392017465150701620) (lf 12953460911) (lf 12953460911)) (node (lf 14698586323) (lf 1103490769484300296) (lf 14698586323) (lf 14698586323)) (node (lf 3293443) (lf 765688905285713932) (lf 3293443) (lf 3293443))) (node (node (lf 83417800140907063963435012) (lf 1080966172666970136) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 136902151184565) (lf 1116994970223198266) (lf 136902151184565) (lf 136902151184565)) (node (lf 137453652033738) (lf 1130534358420930582) (lf 137453652033738) (lf 137453652033738)) (node (lf 3195205) (lf 7453250300183650320406) (lf 3195205) (lf 3195205))) (node (node (lf 15101075615) (lf 1080949679992438812) (lf 15101075615) (lf 15101075615)) (node (lf 15235326147) (lf 1080989268317175908) (lf 15235326147) (lf 15235326147)) (node (lf 135805726941383) (lf 1103490772168654896) (lf 135805726941383) (lf 135805726941383)) (node (lf 1035913683047514123) (lf 7453277330577507614758) (lf 1035913683047514123) (lf 1035913683047514123)))) (node (node (node (lf 2483200005) (lf 119860190339162) (lf 7453376422963449479230) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 125351037157420) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5167996997) (lf 1117019159478976598) (lf 5167996997) (lf 5167996997)) (node (lf 2040053) (lf 6272640657369000624136) (lf 2040053) (lf 2040053))) (node (node (lf 1302673) (lf 125353654567012) (lf 1302673) (lf 1302673)) (node (lf 12148170915) (lf 1008905279691817012) (lf 12148170915) (lf 12148170915)) (node (lf 119311307415701) (lf 1130494775330652172) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211535) (lf 7453277316283856453644) (lf 3211535) (lf 3211535))) (node (node (lf 1237015) (lf 131954818023448) (lf 1237015) (lf 1237015)) (node (lf 1126004372998078634) (lf 1080969471202082880) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123160269373646) (lf 1103475378200330276) (lf 123160269373646) (lf 123160269373646)) (node (lf 3244369) (lf 972867685371379738) (lf 3244369) (lf 3244369))) (node (node (lf 6644097059) (lf 1008916278163537948) (lf 6644097059) (lf 6644097059)) (node (lf 112713432342723) (lf 1008918473160179788) (lf 112713432342723) (lf 112713432342723)) (node (lf 61030076801067) (lf 134705074077790) (lf 61030076801067) (lf 61030076801067)) (node (lf 9329000492) (lf 8781559997477323096102) (lf 9329000492) (lf 9329000492)))) (node (node (node (lf 581639) (lf 112157300195339) (lf 581639) (lf 581639)) (node (lf 26391299260428) (lf 1117019159478976556) (lf 26391299260428) (lf 26391299260428)) (node (lf 647239) (lf 9150666044325327929434) (lf 647239) (lf 647239)) (node (lf 66528373178456) (lf 999900281473581064) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 139277) (lf 1117024658312331376) (lf 139277) (lf 139277)) (node (lf 9002857885867424759972) (lf 1008916280176803898) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426882133) (lf 1103472078591655956) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162395) (lf 7453160227091591118868) (lf 3162395) (lf 3162395))) (node (node (lf 50031738740763) (lf 123151745466392) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953575611) (lf 1116998268758081600) (lf 12953575611) (lf 12953575611)) (node (lf 15504023779) (lf 1103478676869480486) (lf 15504023779) (lf 15504023779)) (node (lf 3309935) (lf 999910174259494938) (lf 3309935) (lf 3309935))) (node (node (lf 55528357404677) (lf 1080949679992782876) (lf 55528357404677) (lf 55528357404677)) (node (lf 8412670172896167502018) (lf 1035940071595622476) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 62129856897071) (lf 1103500669115629636) (lf 62129856897071) (lf 62129856897071)) (node (lf 1035926879670681652) (lf 7453376411968333201450) (lf 1035926879670681652) (lf 1035926879670681652))))) (node (node (node (node (lf 286739) (lf 102263910383674) (lf 8781623053369664536624) (lf 286739)) (node (lf 1433767) (lf 918836583665713196) (lf 1433767) (lf 1433767)) (node (lf 119310502125765) (lf 9150593983432754987092) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175186156) (lf 138003608305758) (lf 16175186156) (lf 16175186156))) (node (node (lf 1400971) (lf 119855827861590) (lf 1400971) (lf 1400971)) (node (lf 16040452263) (lf 8043699249423435006004) (lf 16040452263) (lf 16040452263)) (node (lf 1513271053890732108) (lf 137997836304392) (lf 1513271053890732108) (lf 1513271053890732108)) (node (lf 7449862207) (lf 828743704692031500) (lf 7449862207) (lf 7449862207))) (node (node (lf 12013723795) (lf 98961818288152) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974287270054) (lf 8265123232001670463546) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1117015867454554312) (lf 1103478675795738646) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3211569) (lf 7453340371076686266388) (lf 3211569) (lf 3211569))) (node (node (lf 6375596059) (lf 1080990361923141656) (lf 6375596059) (lf 6375596059)) (node (lf 12953526449) (lf 136352864600150) (lf 12953526449) (lf 12953526449)) (node (lf 1099008066820014244) (lf 1130512369530224682) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 123154362794008) (lf 1071957877390688292) (lf 123154362794008) (lf 123154362794008)))) (node (node (node (lf 1335443) (lf 105562445267008) (lf 1071965575314260038) (lf 1335443)) (node (lf 101166882275492) (lf 1035940071326973996) (lf 101166882275492) (lf 101166882275492)) (node (lf 99740291233317385855918090) (lf 1117012562409111638) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007219) (lf 7231799291609604079624) (lf 2007219) (lf 2007219))) (node (node (lf 253969) (lf 1026943869671735392) (lf 253969) (lf 253969)) (node (lf 16174817457) (lf 1026919677798563892) (lf 16174817457) (lf 16174817457)) (node (lf 14698569875) (lf 1130522262853320712) (lf 14698569875) (lf 14698569875)) (node (lf 3211529) (lf 6272631652368769122316) (lf 3211529) (lf 3211529))) (node (node (lf 99516339626131) (lf 1008911876090232856) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638576115755) (lf 1008916280579457088) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510338139) (lf 138000520839194) (lf 6510338139) (lf 6510338139)) (node (lf 3162439) (lf 972878684648833046) (lf 3162439) (lf 3162439))) (node (node (lf 15101075601) (lf 8264952078723155656732) (lf 15101075601) (lf 15101075601)) (node (lf 14161633475) (lf 1117019164847833190) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365720846502) (lf 1103503966308384816) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 1116978478823964700) (lf 891813892429758502) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 10000343173) (lf 126457260073062) (lf 8781560010671462629438) (lf 10000343173)) (node (lf 837765199679471754) (lf 136347495612460) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 42336164282380) (lf 8412724223781565628506) (lf 42336164282380) (lf 42336164282380)) (node (lf 2023543) (lf 6494019600652427411464) (lf 2023543) (lf 2023543))) (node (node (lf 1433739) (lf 126450951569419) (lf 1433739) (lf 1433739)) (node (lf 1466515) (lf 1026919678201331764) (lf 1466515) (lf 1466515)) (node (lf 1098995421161226388) (lf 1130500272888872972) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3326223) (lf 891813890684928012) (lf 3326223) (lf 3326223))) (node (node (lf 10256777027746147745798) (lf 1035940071326973976) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12953559221) (lf 9150566950839874437184) (lf 12953559221) (lf 12953559221)) (node (lf 123160269275294) (lf 134702523777060) (lf 123160269275294) (lf 123160269275294)) (node (lf 3227993) (lf 909820588183601178) (lf 3227993) (lf 3227993))) (node (node (lf 11476967587) (lf 8412634117704157593628) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311491) (lf 1080976068271849548) (lf 125907840311491) (lf 125907840311491)) (node (lf 60480320978986) (lf 138004682702958) (lf 60480320978986) (lf 60480320978986)) (node (lf 136348770959404) (lf 792726999885283370) (lf 136348770959404) (lf 136348770959404)))) (node (node (node (lf 1630343) (lf 1117004867103031372) (lf 1630343) (lf 1630343)) (node (lf 4228259887) (lf 837768493851426868) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 8855473106447699329120) (lf 6375989323) (lf 6375989323)) (node (lf 136905708437720) (lf 7453340364479616499720) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 9731940489) (lf 1008892084880637976) (lf 9731940489) (lf 9731940489)) (node (lf 9002857885867424645268) (lf 8043699252721969889338) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526426882073) (lf 134702523645972) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293467) (lf 6493992585651732906004) (lf 3293467) (lf 3293467))) (node (node (lf 85232590957989897477251082) (lf 131948912230424) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953575583) (lf 1008918480139583564) (lf 12953575583) (lf 12953575583)) (node (lf 15504007331) (lf 1130507971215212582) (lf 15504007331) (lf 15504007331)) (node (lf 3219847) (lf 828753601907441700) (lf 3219847) (lf 3219847))) (node (node (lf 10773348927598900822020) (lf 8412724189696705167388) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412670172895966150788) (lf 9150666036628746534988) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 110620845065368920025317422) (lf 1130514570432561222) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 1080962874132037643) (lf 909820590197129258) (lf 1080962874132037643) (lf 1080962874132037643))))) (node (node (node (node (lf 1106053) (lf 1116994971229945914) (lf 891817192172601406) (lf 1106053)) (node (lf 15503581351) (lf 109964048203820) (lf 15503581351) (lf 15503581351)) (node (lf 118760746303684) (lf 9150611997831264501844) (lf 118760746303684) (lf 118760746303684)) (node (lf 16175169712) (lf 5460866824533992112136) (lf 16175169712) (lf 16175169712))) (node (node (lf 42334217805837) (lf 126450683002891) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737416605713) (lf 8855355988668131672116) (lf 35737416605713) (lf 35737416605713)) (node (lf 1513271053890732048) (lf 1130494775062216712) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 7382745150) (lf 7453151215494289850380) (lf 7382745150) (lf 7382745150))) (node (node (lf 29138736029715) (lf 98963160465432) (lf 29138736029715) (lf 29138736029715)) (node (lf 1107989973884518550) (lf 9150566947541339553850) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 50033349713947) (lf 1130507970141470742) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277107) (lf 8191264177221939052564) (lf 3277107) (lf 3277107))) (node (node (lf 1302679) (lf 1117024657037197336) (lf 1302679) (lf 1302679)) (node (lf 5033730115) (lf 1080983770759037018) (lf 5033730115) (lf 5033730115)) (node (lf 65427989127207) (lf 134701583761450) (lf 65427989127207) (lf 65427989127207)) (node (lf 9329000472) (lf 7969903257133114802212) (lf 9329000472) (lf 9329000472)))) (node (node (node (lf 1089541) (lf 1116998270033264704) (lf 1071967774337515594) (lf 1089541)) (node (lf 101166882259080) (lf 1008922871206674476) (lf 101166882259080) (lf 101166882259080)) (node (lf 120410282221763) (lf 1080987063388209238) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023603) (lf 8191029983444245594120) (lf 2023603) (lf 2023603))) (node (node (lf 647179) (lf 123152416636939) (lf 647179) (lf 647179)) (node (lf 1466419) (lf 1116991671688151092) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 1103512759717183496) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326217) (lf 738667311682322444) (lf 3326217) (lf 3326217))) (node (node (lf 117108525670533) (lf 112163608428568) (lf 117108525670533) (lf 117108525670533)) (node (lf 34088820293674) (lf 954868679890862144) (lf 34088820293674) (lf 34088820293674)) (node (lf 6510338127) (lf 138001863180314) (lf 6510338127) (lf 6510338127)) (node (lf 3293511) (lf 7453367393773962166294) (lf 3293511) (lf 3293511))) (node (node (lf 1008911880251736208) (lf 9150395794262824747036) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 55530505150531) (lf 8043735291414593568844) (lf 55530505150531) (lf 55530505150531)) (node (lf 9076870067985174806694) (lf 1130534360165761072) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 13422911532) (lf 101166210678822) (lf 13422911532) (lf 13422911532)))) (node (node (node (lf 11074117765) (lf 136352864600071) (lf 8781560015069509140550) (lf 11074117765)) (node (lf 837765199679471754) (lf 123152416636972) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 130305886822541) (lf 9150593986731289870426) (lf 130305886822541) (lf 130305886822541)) (node (lf 974951) (lf 7969759126551875895304) (lf 974951) (lf 974951))) (node (node (lf 1695879) (lf 1117019160485757030) (lf 1695879) (lf 1695879)) (node (lf 29140480991253) (lf 9150620987438333214772) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106488855) (lf 1130511268005314572) (lf 48934106488855) (lf 48934106488855)) (node (lf 3277077) (lf 101164465848332) (lf 3277077) (lf 3277077))) (node (node (lf 13745439023113) (lf 981901273039798296) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564735) (lf 9150593972437638709312) (lf 1564735) (lf 1564735)) (node (lf 6510329944) (lf 1130514568150859812) (lf 6510329944) (lf 6510329944)) (node (lf 3318163) (lf 111063023042586) (lf 3318163) (lf 3318163))) (node (node (lf 12013887651) (lf 8412670146501176623132) (lf 12013887651) (lf 12013887651)) (node (lf 112713432342661) (lf 8412724216084984234060) (lf 112713432342661) (lf 112713432342661)) (node (lf 16175177933) (lf 1130514569895690302) (lf 16175177933) (lf 16175177933)) (node (lf 918833289358835764) (lf 972878685991010346) (lf 918833289358835764) (lf 918833289358835764)))) (node (node (node (lf 1188959098322862084) (lf 981901276328181844) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 7449468971) (lf 864790091615698996) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 9150666047623862812768) (lf 7449862223) (lf 7449862223)) (node (lf 136905573990584) (lf 8781541966586139164680) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 11879456905) (lf 98959536521240) (lf 11879456905) (lf 11879456905)) (node (lf 12819308695) (lf 954865381355978810) (lf 12819308695) (lf 12819308695)) (node (lf 66526963769369) (lf 1103492969312894996) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162407) (lf 7453232284685629177876) (lf 3162407) (lf 3162407))) (node (node (lf 1946370068) (lf 1035947767908483096) (lf 1946370068) (lf 1946370068)) (node (lf 1581121) (lf 116561655021652) (lf 1581121) (lf 1581121)) (node (lf 55531981545509) (lf 1130514568285077542) (lf 55531981545509) (lf 55531981545509)) (node (lf 9328492568) (lf 7231889378995314442276) (lf 9328492568) (lf 9328492568))) (node (node (lf 12148056197) (lf 9150611967044938924060) (lf 12148056197) (lf 12148056197)) (node (lf 56630687948871) (lf 1035944469373567060) (lf 56630687948871) (lf 56630687948871)) (node (lf 131957436235950) (lf 134703462809670) (lf 131957436235950) (lf 131957436235950)) (node (lf 1116991672963498036) (lf 909828291610361904) (lf 1116991672963498036) (lf 1116991672963498036)))))) (node (node (node (node (node (lf 155653) (lf 954865384912748602) (lf 7453376415266868084784) (lf 155653)) (node (lf 1324083581831888902) (lf 9150666010240467468316) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 127007083520195) (lf 981901274113589332) (lf 127007083520195) (lf 127007083520195)) (node (lf 1974385) (lf 134703731245130) (lf 1974385) (lf 1974385))) (node (node (lf 900799099506311300) (lf 1026937272601968724) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879702695) (lf 981894682009878580) (lf 11879702695) (lf 11879702695)) (node (lf 16040714439) (lf 1080990361923174502) (lf 16040714439) (lf 16040714439)) (node (lf 2007277) (lf 1071931485487693832) (lf 2007277) (lf 2007277))) (node (node (lf 3422724115) (lf 125351036813336) (lf 3422724115) (lf 3422724115)) (node (lf 12819259559) (lf 981886979388653626) (lf 12819259559) (lf 12819259559)) (node (lf 136904298930389) (lf 137998642249748) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326247) (lf 7453277320681902964756) (lf 3326247) (lf 3326247))) (node (node (lf 12684861589) (lf 1035951066443415576) (lf 12684861589) (lf 12684861589)) (node (lf 532528) (lf 1117009269243183188) (lf 532528) (lf 532528)) (node (lf 57181383196708) (lf 1103512761730449446) (lf 57181383196708) (lf 57181383196708)) (node (lf 13422878744) (lf 7453277329477995986980) (lf 13422878744) (lf 13422878744)))) (node (node (node (lf 1138823) (lf 918839886428602432) (lf 972885284000301124) (lf 1138823)) (node (lf 11879637129) (lf 13422477356) (lf 11879637129) (lf 11879637129)) (node (lf 1663051) (lf 1117009263874359380) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 7231754255613330292744) (lf 811059) (lf 811059))) (node (node (lf 112710479093893) (lf 1026940571136852058) (lf 112710479093893) (lf 112710479093893)) (node (lf 11216124826914795126800) (lf 8412670159695316156468) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5704933443) (lf 138001058430984) (lf 5704933443) (lf 5704933443)) (node (lf 3227907) (lf 7231799293808627335180) (lf 3227907) (lf 3227907))) (node (node (lf 46732801155093) (lf 1008908577555300376) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711688377) (lf 8855473085556978401338) (lf 16711688377) (lf 16711688377)) (node (lf 122610245066955) (lf 1130525562327777302) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309887) (lf 7969732112650693017622) (lf 3309887) (lf 3309887))) (node (node (lf 14966841503) (lf 1026906483658686492) (lf 14966841503) (lf 14966841503)) (node (lf 13356277955) (lf 1117015866312949856) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 1103486374122078256) (lf 61029808136231) (lf 61029808136231)) (node (lf 109961632899100) (lf 7453250308979743342630) (lf 109961632899100) (lf 109961632899100)))) (node (node (node (lf 1409392645) (lf 13422878806) (lf 1071978769453793374) (lf 1409392645)) (node (lf 58827831877675) (lf 1117009263874179116) (lf 58827831877675) (lf 58827831877675)) (node (lf 981896882577490058) (lf 1117018059967332438) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1859763) (lf 6272631650169745866760) (lf 1859763) (lf 1859763))) (node (node (lf 81605370723245044590002182) (lf 1035953265466703883) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11289668610479358230546) (lf 9150566944242804670516) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 119311307530437) (lf 137998104739852) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293453) (lf 8191120057635816423436) (lf 3293453) (lf 3293453))) (node (node (lf 954862087519248530) (lf 125357748158488) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1126004373065261234) (lf 1008911876090413120) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 105784551419033653416149022) (lf 16845176858) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3342667) (lf 1071939182069088278) (lf 3342667) (lf 3342667))) (node (node (lf 2885984291) (lf 8412580074508629049372) (lf 2885984291) (lf 2885984291)) (node (lf 11953940561512599404548) (lf 8855392030659290234956) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1621357445551800420) (lf 134703731900490) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 125353654517804) (lf 7969903258232626429990) (lf 125353654517804) (lf 125353654517804)))) (node (node (node (lf 73735) (lf 1008918476045942860) (lf 8781650096957661364312) (lf 73735)) (node (lf 26391299309604) (lf 1117018059967332396) (lf 26391299309604) (lf 26391299309604)) (node (lf 129756131000460) (lf 9150621008329054142554) (lf 129756131000460) (lf 129756131000460)) (node (lf 2023655) (lf 891813890416492552) (lf 2023655) (lf 2023655))) (node (node (lf 1187857) (lf 131950724382826) (lf 1187857) (lf 1187857)) (node (lf 99517816152213) (lf 918844287629230138) (lf 99517816152213) (lf 99517816152213)) (node (lf 4353854987594686316566) (lf 134699570495500) (lf 4353854987594686316566) (lf 4353854987594686316566)) (node (lf 3277079) (lf 8191327223218675843084) (lf 3277079) (lf 3277079))) (node (node (lf 48380189507592) (lf 1080980466318344216) (lf 48380189507592) (lf 48380189507592)) (node (lf 4228341807) (lf 8855473088855513284672) (lf 4228341807) (lf 4228341807)) (node (lf 7181475939) (lf 1103512761596231716) (lf 7181475939) (lf 7181475939)) (node (lf 3342697) (lf 909834881834975258) (lf 3342697) (lf 3342697))) (node (node (lf 55528357404707) (lf 1008892084881113116) (lf 55528357404707) (lf 55528357404707)) (node (lf 117111747289221) (lf 1026932872340865100) (lf 117111747289221) (lf 117111747289221)) (node (lf 7584211051) (lf 1103490773510832196) (lf 7584211051) (lf 7584211051)) (node (lf 1026919677798285323) (lf 8781505956480817807402) (lf 1026919677798285323) (lf 1026919677798285323))))) (node (node (node (node (lf 155659) (lf 1035930175722176523) (lf 8781560002974881234992) (lf 155659)) (node (lf 10847144907794593103878) (lf 98963160465452) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1035937878814244998) (lf 8486511196778003169364) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7584161841) (lf 134704670769240) (lf 7584161841) (lf 7584161841))) (node (node (lf 352267) (lf 1117009263874179079) (lf 352267) (lf 352267)) (node (lf 12819226795) (lf 1080973873812209716) (lf 12819226795) (lf 12819226795)) (node (lf 7583948877) (lf 1130480481410842632) (lf 7583948877) (lf 7583948877)) (node (lf 7986864223) (lf 6124985642184786214924) (lf 7986864223) (lf 7986864223))) (node (node (lf 10134659219) (lf 136347495268376) (lf 10134659219) (lf 10134659219)) (node (lf 16577454231) (lf 102261695627322) (lf 16577454231) (lf 16577454231)) (node (lf 136354476007636) (lf 1130493676490096662) (lf 136354476007636) (lf 136354476007636)) (node (lf 3260715) (lf 999900282278887444) (lf 3260715) (lf 3260715))) (node (node (lf 1302559) (lf 1080989262411497496) (lf 1302559) (lf 1302559)) (node (lf 12953575601) (lf 126457259802710) (lf 12953575601) (lf 12953575601)) (node (lf 1099008066820260004) (lf 138001058709546) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 9060401176) (lf 972878685588357156) (lf 9060401176) (lf 9060401176)))) (node (node (node (lf 1204363) (lf 1026926277485690944) (lf 972886383511928902) (lf 1204363)) (node (lf 12416491657) (lf 136352864600108) (lf 12416491657) (lf 12416491657)) (node (lf 58829979607107) (lf 1035947767908483158) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056437) (lf 7453151213295266594824) (lf 2056437) (lf 2056437))) (node (node (lf 918820095555379338) (lf 1080983766665396314) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16174686383) (lf 9150539922645040398388) (lf 16174686383) (lf 16174686383)) (node (lf 14295916739) (lf 1130512367248523272) (lf 14295916739) (lf 14295916739)) (node (lf 3318163) (lf 891789696731136012) (lf 3318163) (lf 3318163))) (node (node (lf 83418980732527781374738436) (lf 1116994970222805016) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16711622837) (lf 9150666026733141884986) (lf 16711622837) (lf 16711622837)) (node (lf 1126021967331868874) (lf 137999715434522) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3227973) (lf 7453277321781414592534) (lf 3227973) (lf 3227973))) (node (node (lf 12953297041) (lf 1116978477548273692) (lf 12953297041) (lf 12953297041)) (node (lf 13624729795) (lf 1117018065336205412) (lf 13624729795) (lf 13624729795)) (node (lf 135805726941351) (lf 1130512369932877872) (lf 135805726941351) (lf 135805726941351)) (node (lf 85769020735499) (lf 8781442903887011250214) (lf 85769020735499) (lf 85769020735499)))) (node (node (node (lf 4630683653) (lf 123158725189728) (lf 7969903271426765963326) (lf 4630683653)) (node (lf 90068884532267570048622602) (lf 126450683002924) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5167996941) (lf 131948912394326) (lf 5167996941) (lf 5167996941)) (node (lf 2007269) (lf 828753600028393480) (lf 2007269) (lf 2007269))) (node (node (lf 1433745) (lf 1080989262411497483) (lf 1433745) (lf 1433745)) (node (lf 12148170899) (lf 8855446060660679245876) (lf 12148170899) (lf 12148170899)) (node (lf 1098997070630109380) (lf 1103475376589717516) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3244303) (lf 792710507210866700) (lf 3244303) (lf 3244303))) (node (node (lf 47830836387863) (lf 136352864600088) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953559227) (lf 1116998268757917760) (lf 12953559227) (lf 12953559227)) (node (lf 1008928926708908190) (lf 1130496975964553252) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3293521) (lf 101166210138138) (lf 3293521) (lf 3293521))) (node (node (lf 3422904355) (lf 1026930676673052700) (lf 3422904355) (lf 3422904355)) (node (lf 117111478853827) (lf 1026932871938097228) (lf 117111478853827) (lf 117111478853827)) (node (lf 61030076604459) (lf 138003608961118) (lf 61030076604459) (lf 61030076604459)) (node (lf 131948911886347) (lf 828759099868315690) (lf 131948911886347) (lf 131948911886347)))) (node (node (node (lf 1122439) (lf 1080976068271767563) (lf 1122439) (lf 1122439)) (node (lf 1433647) (lf 131948912394284) (lf 1433647) (lf 1433647)) (node (lf 778319) (lf 1026943867457142880) (lf 778319) (lf 778319)) (node (lf 8121139304) (lf 101164197412872) (lf 8121139304) (lf 8121139304))) (node (node (lf 3288473609) (lf 85764859985944) (lf 3288473609) (lf 3288473609)) (node (lf 9002857885867424759956) (lf 1026930678686318650) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106603545) (lf 1103473178103300116) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195163) (lf 8191029990041315360788) (lf 3195163) (lf 3195163))) (node (node (lf 50031738707987) (lf 125351037157400) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115691405487) (lf 9150666030031676768320) (lf 106115691405487) (lf 106115691405487)) (node (lf 15369789635) (lf 1130500274633703462) (lf 15369789635) (lf 15369789635)) (node (lf 3342703) (lf 111057654333466) (lf 3342703) (lf 3342703))) (node (node (lf 55528894275589) (lf 1116978477548617756) (lf 55528894275589) (lf 55528894275589)) (node (lf 7822338331541218279556) (lf 8855473095452583051340) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449960551) (lf 1130525565414785092) (lf 7449960551) (lf 7449960551)) (node (lf 98963160465419) (lf 8781541985277836836906) (lf 98963160465419) (lf 98963160465419))))) (node (node (node (node (lf 548883) (lf 1080966172666970119) (lf 999895881279586352) (lf 548883)) (node (lf 15503581351) (lf 981886979388424236) (lf 15503581351) (lf 15503581351)) (node (lf 110514274869385) (lf 8486529211176512684116) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507124990128) (lf 1130534363252768862) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1663115) (lf 123154362794070) (lf 1663115) (lf 1663115)) (node (lf 16040583343) (lf 8265060178308352278580) (lf 16040583343) (lf 16040583343)) (node (lf 1513262256589733904) (lf 1103472077786349576) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 7919747166) (lf 7010429357724455305228) (lf 7919747166) (lf 7919747166))) (node (node (lf 14161207443) (lf 1008905279020367896) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974287270038) (lf 8486484160886587736122) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1794139) (lf 1130500273559961622) (lf 1794139) (lf 1794139)) (node (lf 3244337) (lf 7453367392674450538516) (lf 3244337) (lf 3244337))) (node (node (lf 4228112407) (lf 1117019159478976536) (lf 4228112407) (lf 4228112407)) (node (lf 869299194305118384) (lf 1008926176720978010) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892455) (lf 1103492970789290026) (lf 1892455) (lf 1892455)) (node (lf 123154631229464) (lf 7453340379872779288612) (lf 123154631229464) (lf 123154631229464)))) (node (node (node (lf 1597587) (lf 1080969473014235200) (lf 972888582535184458) (lf 1597587)) (node (lf 96768164659336) (lf 112157300195372) (lf 96768164659336) (lf 96768164659336)) (node (lf 99740291233317385788735498) (lf 1026943867054456918) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056439) (lf 7305586267904576503816) (lf 2056439) (lf 2056439))) (node (node (lf 385041) (lf 1035951066443415563) (lf 385041) (lf 385041)) (node (lf 16174686353) (lf 1035926877187522612) (lf 16174686353) (lf 16174686353)) (node (lf 981901281160872082) (lf 1130525561388253192) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3227913) (lf 7453223273088327909388) (lf 3227913) (lf 3227913))) (node (node (lf 117108525670547) (lf 1026926274868150296) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638576115739) (lf 1035937878343729216) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332690034719) (lf 16443179034) (lf 53332690034719) (lf 53332690034719)) (node (lf 3211591) (lf 999900282413105174) (lf 3211591) (lf 3211591))) (node (node (lf 105563720745104) (lf 8412526031313100505116) (lf 105563720745104) (lf 105563720745104)) (node (lf 15235375299) (lf 131954818023530) (lf 15235375299) (lf 15235375299)) (node (lf 1071983720075411622) (lf 1130525564072607792) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 98965375057964) (lf 909828290939273254) (lf 98965375057964) (lf 98965375057964)))) (node (node (node (lf 11074084997) (lf 126457260105830) (lf 1071961172301643838) (lf 11074084997)) (node (lf 95668988559498) (lf 119853881704492) (lf 95668988559498) (lf 95668988559498)) (node (lf 130305886871749) (lf 8486511200076538052698) (lf 130305886871749) (lf 130305886871749)) (node (lf 991351) (lf 828755799051681800) (lf 991351) (lf 991351))) (node (node (lf 1695883) (lf 126453166194790) (lf 1695883) (lf 1695883)) (node (lf 12550824099) (lf 8855464075059188760628) (lf 12550824099) (lf 12550824099)) (node (lf 1098997070629994644) (lf 134702523580428) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3178773) (lf 909828289194442764) (lf 3178773) (lf 3178773))) (node (node (lf 10256777031044682629126) (lf 1080976068271767576) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953559197) (lf 8412724209487914467392) (lf 12953559197) (lf 12953559197)) (node (lf 122610177917086) (lf 138001058660388) (lf 122610177917086) (lf 122610177917086)) (node (lf 3277145) (lf 1071950177184858138) (lf 3277145) (lf 3277145))) (node (node (lf 12013838499) (lf 918820093004709916) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182403) (lf 1117004865827684428) (lf 125908377182403) (lf 125908377182403)) (node (lf 60480320782378) (lf 1130511271360757822) (lf 60480320782378) (lf 60480320782378)) (node (lf 837768496066019380) (lf 8781442906086034505770) (lf 837768496066019380) (lf 837768496066019380)))) (node (node (node (lf 1122313) (lf 116557292945492) (lf 1122313) (lf 1122313)) (node (lf 7449485359) (lf 9150422829054728552500) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 9150621011627589025888) (lf 7449731147) (lf 7449731147)) (node (lf 136905708437688) (lf 7453367386077380771848) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1187981) (lf 1026906483658555416) (lf 1187981) (lf 1187981)) (node (lf 12416606375) (lf 8486421110491804434490) (lf 12416606375) (lf 12416606375)) (node (lf 66526963769429) (lf 138001058529300) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326235) (lf 828752501322055700) (lf 3326235) (lf 3326235))) (node (node (lf 85232590957989897410068490) (lf 136347495612440) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819325103) (lf 112163608674380) (lf 12819325103) (lf 12819325103)) (node (lf 1035953273856082082) (lf 1103490771497566246) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 131950724382727) (lf 7453232293481722200100) (lf 131950724382727) (lf 131950724382727))) (node (node (lf 12148056227) (lf 1008892085552283676) (lf 12148056227) (lf 12148056227)) (node (lf 8412670172896167501956) (lf 981901273039814740) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 132507192058063) (lf 1103500669249847366) (lf 132507192058063) (lf 132507192058063)) (node (lf 1080962875944468532) (lf 8781559999676346351658) (lf 1080962875944468532) (lf 1080962875944468532))))) (node (node (node (node (lf 1138821) (lf 1116994970222805003) (lf 909831590682116158) (lf 1138821)) (node (lf 11879637157) (lf 954868679756480556) (lf 11879637157) (lf 11879637157)) (node (lf 110514207752328) (lf 1035944469642133588) (lf 110514207752328) (lf 110514207752328)) (node (lf 974947) (lf 5534653800828964536328) (lf 974947) (lf 974947))) (node (node (lf 80999653353768227677749252) (lf 131950724382806) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62126769446957) (lf 9150503893848021368884) (lf 62126769446957) (lf 62126769446957)) (node (lf 1513271053890715664) (lf 1130496974085505032) (lf 1513271053890715664) (lf 1513271053890715664)) (node (lf 3162371) (lf 7969660049559096819724) (lf 3162371) (lf 3162371))) (node (node (lf 29139004465171) (lf 1080962874132037656) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953526453) (lf 9150593969139103825978) (lf 12953526453) (lf 12953526453)) (node (lf 51683154083914) (lf 1103490770423824406) (lf 51683154083914) (lf 51683154083914)) (node (lf 3162431) (lf 8781559987581718446100) (lf 3162431) (lf 3162431))) (node (node (lf 1564831) (lf 810733698323677212) (lf 1564831) (lf 1564831)) (node (lf 5033746499) (lf 1117012567778066522) (lf 5033746499) (lf 5033746499)) (node (lf 57731273252903) (lf 138000118644778) (lf 57731273252903) (lf 57731273252903)) (node (lf 131950724382744) (lf 909817291662245924) (lf 131950724382744) (lf 131950724382744)))) (node (node (node (lf 872488965) (lf 112163608911948) (lf 999917876880851032) (lf 872488965)) (node (lf 1400875) (lf 1026937269984591916) (lf 1400875) (lf 1400875)) (node (lf 120410416439491) (lf 1117015860944044118) (lf 120410416439491) (lf 120410416439491)) (node (lf 2056419) (lf 765686706262458376) (lf 2056419) (lf 2056419))) (node (node (lf 253959) (lf 123154631311456) (lf 253959) (lf 253959)) (node (lf 3959857203) (lf 8265123228703135580212) (lf 3959857203) (lf 3959857203)) (node (lf 48384216547396) (lf 1130534357481406472) (lf 48384216547396) (lf 48384216547396)) (node (lf 3178765) (lf 828753600296828940) (lf 3178765) (lf 3178765))) (node (node (lf 117110136348821) (lf 116561655005208) (lf 117110136348821) (lf 117110136348821)) (node (lf 34088820293658) (lf 8412670166292385923136) (lf 34088820293658) (lf 34088820293658)) (node (lf 6510338079) (lf 138001997414426) (lf 6510338079) (lf 6510338079)) (node (lf 3342663) (lf 7453376400973216923670) (lf 3342663) (lf 3342663))) (node (node (lf 123158188507280) (lf 8412553052910864777244) (lf 123158188507280) (lf 123158188507280)) (node (lf 55531042086981) (lf 8265096220299510841420) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243941) (lf 138001461477438) (lf 62129454243941) (lf 62129454243941)) (node (lf 116553870049291) (lf 1071957877524906022) (lf 116553870049291) (lf 116553870049291)))) (node (node (node (lf 13221601413) (lf 136352864723064) (lf 8781650087062056714310) (lf 13221601413)) (node (lf 26941055131685) (lf 1080987063388209196) (lf 26941055131685) (lf 26941055131685)) (node (lf 129756131049668) (lf 1026940568922259546) (lf 129756131049668) (lf 129756131049668)) (node (lf 974935) (lf 8781415865796572561416) (lf 974935) (lf 974935))) (node (node (lf 1433759) (lf 1117019159478976523) (lf 1433759) (lf 1433759)) (node (lf 3557179428) (lf 1116991671688314932) (lf 3557179428) (lf 3557179428)) (node (lf 52232641470487) (lf 1103490769752735756) (lf 52232641470487) (lf 52232641470487)) (node (lf 3293461) (lf 1071957875780075532) (lf 3293461) (lf 3293461))) (node (node (lf 48929945346069) (lf 1008922871206674456) (lf 48929945346069) (lf 48929945346069)) (node (lf 35738356244511) (lf 8486529200181396406336) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101321433) (lf 1103500666968145956) (lf 15101321433) (lf 15101321433)) (node (lf 3178857) (lf 118759604551706) (lf 3178857) (lf 3178857))) (node (node (lf 15235113123) (lf 8486457122796149047324) (lf 15235113123) (lf 15235113123)) (node (lf 125908377215173) (lf 1008918473831350348) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676941) (lf 1130525565012131902) (lf 15906676941) (lf 15906676941)) (node (lf 954862086377865268) (lf 999900283755282474) (lf 954862086377865268) (lf 954862086377865268)))) (node (node (node (lf 1188963496369373188) (lf 1008922873824018516) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 4228243495) (lf 9150449850652492824628) (lf 4228243495) (lf 4228243495)) (node (lf 13893198023) (lf 8855473108646722584676) (lf 13893198023) (lf 13893198023)) (node (lf 2056411) (lf 7969903241739952013320) (lf 2056411) (lf 2056411))) (node (node (lf 1450129) (lf 112155286667288) (lf 1450129) (lf 1450129)) (node (lf 16577454265) (lf 8043735281518988918842) (lf 16577454265) (lf 16577454265)) (node (lf 12691792317210438565912) (lf 1130514567077117972) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3211559) (lf 828755799856988180) (lf 3211559) (lf 3211559))) (node (node (lf 1946370060) (lf 119853881704472) (lf 1946370060) (lf 1946370060)) (node (lf 4362584112) (lf 1008922878186094676) (lf 4362584112) (lf 4362584112)) (node (lf 57731139018789) (lf 1103500667102363686) (lf 57731139018789) (lf 57731139018789)) (node (lf 98965375057944) (lf 7305676355290286866468) (lf 98965375057944) (lf 98965375057944))) (node (node (lf 15369412773) (lf 1035913683316555804) (lf 15369412773) (lf 15369412773)) (node (lf 12027664488512300269574) (lf 116555346788436) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1080995317645164718) (lf 138001997692998) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 864793392365174842) (lf 972878686393663536) (lf 864793392365174842) (lf 864793392365174842)))))) (node (node (node (node (node (lf 286725) (lf 102263910219834) (lf 8781541988576371720240) (lf 286725)) (node (lf 10847144907794593103878) (lf 918833285130780716) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127007486189767) (lf 8855419056655101018196) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584211049) (lf 138002266128458) (lf 7584211049) (lf 7584211049))) (node (node (lf 1138699) (lf 1035944469373550603) (lf 1138699) (lf 1138699)) (node (lf 12819243183) (lf 1008916279774150708) (lf 12819243183) (lf 12819243183)) (node (lf 16040845519) (lf 1117019159479009382) (lf 16040845519) (lf 16040845519)) (node (lf 2007229) (lf 5534689831825006821388) (lf 2007229) (lf 2007229))) (node (node (lf 1812127763) (lf 126450682658840) (lf 1812127763) (lf 1812127763)) (node (lf 12819259543) (lf 1008908577555529786) (lf 12819259543) (lf 12819259543)) (node (lf 136903762026697) (lf 1103512760522489876) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162411) (lf 855785094202769428) (lf 3162411) (lf 3162411))) (node (node (lf 12684861581) (lf 1080987063388209176) (lf 12684861581) (lf 12684861581)) (node (lf 12953575613) (lf 119860189937750) (lf 12953575613) (lf 12953575613)) (node (lf 125909316706469) (lf 1130534359494672422) (lf 125909316706469) (lf 125909316706469)) (node (lf 13422911512) (lf 792723701350400036) (lf 13422911512) (lf 13422911512)))) (node (node (node (lf 1204359) (lf 954868683447631936) (lf 999906881764573252) (lf 1204359)) (node (lf 12416508041) (lf 119860189937708) (lf 12416508041) (lf 12416508041)) (node (lf 50033081294923) (lf 9150666041026793046100) (lf 50033081294923) (lf 50033081294923)) (node (lf 679987) (lf 7453115184498247565320) (lf 679987) (lf 679987))) (node (node (lf 702640716170477700) (lf 1035947767908483083) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 91882494649641645491191824) (lf 8486457135990288580660) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5704933395) (lf 1130507969201946632) (lf 5704933395) (lf 5704933395)) (node (lf 3252619) (lf 7453160222693544607756) (lf 3252619) (lf 3252619))) (node (node (lf 29139004465157) (lf 1026922976333217816) (lf 29139004465157) (lf 29139004465157)) (node (lf 2039993) (lf 9150620990736868098106) (lf 2039993) (lf 2039993)) (node (lf 137453853434066) (lf 134700241584150) (lf 137453853434066) (lf 137453853434066)) (node (lf 3350935) (lf 828753600967917590) (lf 3350935) (lf 3350935))) (node (node (lf 12953313437) (lf 1035913683047645212) (lf 12953313437) (lf 12953313437)) (node (lf 13624713411) (lf 1035953272043389028) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526599) (lf 1130507971886301232) (lf 131407143526599) (lf 131407143526599)) (node (lf 954848892238331932) (lf 8781415882289246978086) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 2483134469) (lf 13422911574) (lf 130854232637544) (lf 2483134469)) (node (lf 58827831894059) (lf 119852807929900) (lf 58827831894059) (lf 58827831894059)) (node (lf 981897982089117834) (lf 126450951569494) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1728691) (lf 6493992579054663139336) (lf 1728691) (lf 1728691))) (node (node (lf 1187979) (lf 1035953267949748324) (lf 1187979) (lf 1187979)) (node (lf 1482931) (lf 8412724202890844700724) (lf 1482931) (lf 1482931)) (node (lf 119311307530389) (lf 1103472078054785036) (lf 119311307530389) (lf 119311307530389)) (node (lf 3326221) (lf 765688909446594572) (lf 3326221) (lf 3326221))) (node (node (lf 954862087049461892) (lf 126457259802648) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1126004373065261226) (lf 1026926274868330560) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 123710025195727) (lf 138004682096666) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178833) (lf 765702099425329178) (lf 3178833) (lf 3178833))) (node (node (lf 2886000675) (lf 9150449837458353291292) (lf 2886000675) (lf 2886000675)) (node (lf 11953940565910645915652) (lf 9150539935839179931724) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1621361844068098150) (lf 138002266783818) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 126450682658823) (lf 8191264187117543702566) (lf 126450682658823) (lf 126450682658823)))) (node (node (node (lf 188423) (lf 1026932871938015243) (lf 1071975465952804952) (lf 188423)) (node (lf 26391299309580) (lf 126450951569452) (lf 26391299309580) (lf 26391299309580)) (node (lf 1695823) (lf 1080983764853407834) (lf 1695823) (lf 1695823)) (node (lf 2039929) (lf 909828288926007304) (lf 2039929) (lf 2039929))) (node (node (lf 1140957193) (lf 136348770959466) (lf 1140957193) (lf 1140957193)) (node (lf 101716973625493) (lf 954873084648259642) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 1130534357749841932) (lf 1777753) (lf 1777753)) (node (lf 3293463) (lf 1071933684510949388) (lf 3293463) (lf 3293463))) (node (node (lf 50031738724379) (lf 1117009263874179096) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341791) (lf 9150620994035402981440) (lf 4228341791) (lf 4228341791)) (node (lf 6778806307) (lf 1130534359360454692) (lf 6778806307) (lf 6778806307)) (node (lf 3244399) (lf 909835981346619418) (lf 3244399) (lf 3244399))) (node (node (lf 55528894275619) (lf 1026906483659030556) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907840311429) (lf 8855464088253328293964) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129856929871) (lf 1130512371275055172) (lf 62129856929871) (lf 62129856929871)) (node (lf 1026919680415924276) (lf 7305793452179133595690) (lf 1026919680415924276) (lf 1026919680415924276))))) (node (node (node (node (lf 286731) (lf 102261695397895) (lf 8191327243009885143088) (lf 286731)) (node (lf 1368227) (lf 1116991671687872556) (lf 1368227) (lf 1368227)) (node (lf 1035941177416278150) (lf 1008922871877861460) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 62129789796400) (lf 1103512765085892696) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 614411) (lf 1117009264881107028) (lf 614411) (lf 614411)) (node (lf 16040452267) (lf 1117002670831239220) (lf 16040452267) (lf 16040452267)) (node (lf 7584096333) (lf 1103463281693196296) (lf 7584096333) (lf 7584096333)) (node (lf 7986864191) (lf 6272559594774731063308) (lf 7986864191) (lf 7986864191))) (node (node (lf 12013707411) (lf 109963242799128) (lf 12013707411) (lf 12013707411)) (node (lf 16577257623) (lf 1080966172667199546) (lf 16577257623) (lf 16577257623)) (node (lf 136354006204616) (lf 1130494776001740822) (lf 136354006204616) (lf 136354006204616)) (node (lf 3309867) (lf 101165002719252) (lf 3309867) (lf 3309867))) (node (node (lf 2080595991) (lf 1117018059967332376) (lf 2080595991) (lf 2080595991)) (node (lf 12953559225) (lf 13422641238) (lf 12953559225) (lf 12953559225)) (node (lf 1099004218327990436) (lf 1130507971483648042) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 9328836632) (lf 999900283352629284) (lf 9328836632) (lf 9328836632)))) (node (node (node (lf 1335435) (lf 1035933474257109003) (lf 999907981276201030) (lf 1335435)) (node (lf 12416589961) (lf 112155958018092) (lf 12416589961) (lf 12416589961)) (node (lf 99739700883462732043010058) (lf 119853881704534) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007267) (lf 675614712641273864) (lf 2007267) (lf 2007267))) (node (node (lf 918820095354028164) (lf 1117012563415990362) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 132504104607919) (lf 981883680853770292) (lf 132504104607919) (lf 132504104607919)) (node (lf 14295916691) (lf 1103492968507588616) (lf 14295916691) (lf 14295916691)) (node (lf 3350935) (lf 909804095509053452) (lf 3350935) (lf 3350935))) (node (node (lf 83418980840614172431630340) (lf 954868679756480536) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16711688377) (lf 109964048384064) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 137999849668634) (lf 1826911) (lf 1826911)) (node (lf 3260741) (lf 8781442895090918227990) (lf 3260741) (lf 3260741))) (node (node (lf 15100780689) (lf 900818891990007836) (lf 15100780689) (lf 15100780689)) (node (lf 14161600707) (lf 126457259835494) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 1130514568956166192) (lf 131407143297191) (lf 131407143297191)) (node (lf 1080949681804935196) (lf 855785095410728998) (lf 1080949681804935196) (lf 1080949681804935196)))) (node (node (node (lf 4630814725) (lf 125357748158475) (lf 8191264200311683235902) (lf 4630814725)) (node (lf 90068884532267569981440010) (lf 7114244140) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 42336231399437) (lf 136347495776342) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007253) (lf 7453232278088559411208) (lf 2007253) (lf 2007253))) (node (node (lf 1695889) (lf 1080989264223535204) (lf 1695889) (lf 1695889)) (node (lf 1532083) (lf 9150593965840568942644) (lf 1532083) (lf 1532083)) (node (lf 1098997070630109332) (lf 1130496974353940492) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3260687) (lf 8781442889593360089100) (lf 3260687) (lf 3260687))) (node (node (lf 10256524826167014998022) (lf 112155958018072) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12685107381) (lf 8412697187890150195264) (lf 12685107381) (lf 12685107381)) (node (lf 123160269373598) (lf 1103478676735262756) (lf 123160269373598) (lf 123160269373598)) (node (lf 3342673) (lf 909818389160312858) (lf 3342673) (lf 3342673))) (node (node (lf 6644129827) (lf 109961632628764) (lf 6644129827) (lf 6644129827)) (node (lf 125907571876035) (lf 1035940071327055948) (lf 125907571876035) (lf 125907571876035)) (node (lf 58830516477995) (lf 16443179112) (lf 58830516477995) (lf 58830516477995)) (node (lf 131950724382764) (lf 7453277332776530870314) (lf 131950724382764) (lf 131950724382764)))) (node (node (node (lf 1237127) (lf 1080976070084001868) (lf 1237127) (lf 1237127)) (node (lf 3288719403) (lf 136347495776300) (lf 3288719403) (lf 3288719403)) (node (lf 909391) (lf 9150612004428334268512) (lf 909391) (lf 909391)) (node (lf 8121139288) (lf 1071957875511640072) (lf 8121139288) (lf 8121139288))) (node (node (lf 139273) (lf 109961631989784) (lf 139273) (lf 139273)) (node (lf 9002839869819446395028) (lf 1080973874214862906) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526963769431) (lf 1130496974890811412) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244315) (lf 101165002080276) (lf 3244315) (lf 3244315))) (node (node (lf 85231410240267290920763402) (lf 126450683002904) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691405471) (lf 112163608510540) (lf 106115691405471) (lf 106115691405471)) (node (lf 15369789603) (lf 134702523793446) (lf 15369789603) (lf 15369789603)) (node (lf 3252619) (lf 999917870841004058) (lf 3252619) (lf 3252619))) (node (node (lf 10773132750418740527108) (lf 8412697168098940895260) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8412634141899923931268) (lf 9150621000632472748108) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449960527) (lf 134703328591940) (lf 7449960527) (lf 7449960527)) (node (lf 98965375500340) (lf 7969903260431649685546) (lf 98965375500340) (lf 98965375500340))))) (node (node (node (node (lf 548899) (lf 1080966174479351866) (lf 8781650074967428808752) (lf 548899)) (node (lf 1892519) (lf 102261695397932) (lf 1892519) (lf 1892519)) (node (lf 119310502125705) (lf 1026937270387376212) (lf 119310502125705) (lf 119310502125705)) (node (lf 132507124990128) (lf 134706147213416) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1155085) (lf 123154631229526) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 8486421107193269551156) (lf 1450033) (lf 1450033)) (node (lf 1513271052682756112) (lf 1130493675550572552) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 7919747134) (lf 7231790286609372577804) (lf 7919747134) (lf 7919747134))) (node (node (lf 945853788350218387) (lf 1026919677798285336) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1107986675349635222) (lf 981886980462428218) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 52232909905947) (lf 134702523662358) (lf 52232909905947) (lf 52232909905947)) (node (lf 3309873) (lf 8191246162823429537812) (lf 3309873) (lf 3309873))) (node (node (lf 6375596055) (lf 131948912394264) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 1026940575230492762) (lf 1597507) (lf 1597507)) (node (lf 61029942616135) (lf 1130514568553513002) (lf 61029942616135) (lf 61029942616135)) (node (lf 125353654517784) (lf 7305793448880598712356) (lf 125353654517784) (lf 125353654517784)))) (node (node (node (lf 1597603) (lf 1116998269764829248) (lf 999910180299456586) (lf 1597603)) (node (lf 101166211170440) (lf 1117004865827602476) (lf 101166211170440) (lf 101166211170440)) (node (lf 113813212455107) (lf 1035951066443415638) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023651) (lf 7453160220494521352200) (lf 2023651) (lf 2023651))) (node (node (lf 647185) (lf 1035951068926492768) (lf 647185) (lf 647185)) (node (lf 132504104607889) (lf 98963160743988) (lf 132504104607889) (lf 132504104607889)) (node (lf 1744981) (lf 134699302060040) (lf 1744981) (lf 1744981)) (node (lf 3260681) (lf 7969732107153134878732) (lf 3260681) (lf 3260681))) (node (node (lf 117110136283283) (lf 105560230330392) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638576050203) (lf 1117002671636545600) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510338135) (lf 16845832218) (lf 6510338135) (lf 6510338135)) (node (lf 3227975) (lf 101165136936982) (lf 3227975) (lf 3227975))) (node (node (lf 123155906789520) (lf 810733701947621404) (lf 123155906789520) (lf 123155906789520)) (node (lf 1613893) (lf 136352864600170) (lf 1613893) (lf 1613893)) (node (lf 1108012517094375590) (lf 134701986414640) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 102263909990444) (lf 972878685722574886) (lf 102263909990444) (lf 102263909990444)))) (node (node (node (lf 13221568645) (lf 13422878826) (lf 8191327254005001420868) (lf 13221568645)) (node (lf 102266259726474) (lf 1080983764853276716) (lf 102266259726474) (lf 102266259726474)) (node (lf 112713566560397) (lf 1008926170412744794) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147495) (lf 7305676339897124077576) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302663) (lf 1080990361923141643) (lf 1302663) (lf 1302663)) (node (lf 12550824083) (lf 9150611980239078457396) (lf 12550824083) (lf 12550824083)) (node (lf 52232775721031) (lf 138001058463756) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195157) (lf 972878683977744396) (lf 3195157) (lf 3195157))) (node (node (lf 10671546515) (lf 1117004865827602456) (lf 10671546515) (lf 10671546515)) (node (lf 12685058205) (lf 8486511185782886891584) (lf 12685058205) (lf 12685058205)) (node (lf 1843297) (lf 1130507971080994852) (lf 1843297) (lf 1843297)) (node (lf 3342681) (lf 909823886718533658) (lf 3342681) (lf 3342681))) (node (node (lf 15235063971) (lf 9150503880653881835548) (lf 15235063971) (lf 15235063971)) (node (lf 117111747322053) (lf 981896876067078220) (lf 117111747322053) (lf 117111747322053)) (node (lf 58830449360938) (lf 1130512370872401982) (lf 58830449360938) (lf 58830449360938)) (node (lf 864790093830291508) (lf 891813892698193962) (lf 864790093830291508) (lf 864790093830291508)))) (node (node (node (lf 9739988966106397196292) (lf 116557561380948) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3154468903) (lf 7822284277342989189172) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 1080987063388291168) (lf 6375989319) (lf 6375989319)) (node (lf 1121531563521802424) (lf 7453376393276635529224) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 11879456909) (lf 1080949679992307736) (lf 11879456909) (lf 11879456909)) (node (lf 12416606359) (lf 918836585679126586) (lf 12416606359) (lf 12416606359)) (node (lf 53332287332377) (lf 1103489670777962516) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195173) (lf 7453223277486374420500) (lf 3195173) (lf 3195173))) (node (node (lf 1286173) (lf 1008926169741606936) (lf 1286173) (lf 1286173)) (node (lf 12819325087) (lf 1080976074177642572) (lf 12819325087) (lf 12819325087)) (node (lf 1876069) (lf 1130512369261789222) (lf 1876069) (lf 1876069)) (node (lf 136348770959367) (lf 828755800930730020) (lf 136348770959367) (lf 136348770959367))) (node (node (lf 15369281699) (lf 9150593952646429409308) (lf 15369281699) (lf 15369281699)) (node (lf 1630279) (lf 1008922871206690900) (lf 1630279) (lf 1630279)) (node (lf 132507192058031) (lf 1103503967784779846) (lf 132507192058031) (lf 132507192058031)) (node (lf 1116991672695062580) (lf 8191327239711350259754) (lf 1116991672695062580) (lf 1116991672695062580))))) (node (node (node (node (lf 1204357) (lf 1116994971498381370) (lf 972881985465417790) (lf 1204357)) (node (lf 12416508069) (lf 1008911876090232876) (lf 12416508069) (lf 12416508069)) (node (lf 972888033719779464) (lf 8855473099850629562452) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 974931) (lf 6051162634893771505672) (lf 974931) (lf 974931))) (node (node (lf 81000833945388945089052676) (lf 136347495612423) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 62125695672337) (lf 954862082821095476) (lf 62125695672337) (lf 62125695672337)) (node (lf 1728595) (lf 1103478674856214536) (lf 1728595) (lf 1728595)) (node (lf 3187075) (lf 8191020978444014092300) (lf 3187075) (lf 3187075))) (node (node (lf 29139004497941) (lf 1116991671687872536) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515701) (lf 1026922976736215098) (lf 1515701) (lf 1515701)) (node (lf 51683154083866) (lf 1130512368188047382) (lf 51683154083866) (lf 51683154083866)) (node (lf 3211583) (lf 8191327227616722354196) (lf 3211583) (lf 3211583))) (node (node (lf 1826975) (lf 864776894657429532) (lf 1826975) (lf 1826975)) (node (lf 5570617411) (lf 1026943873765376096) (lf 5570617411) (lf 5570617411)) (node (lf 61029808365639) (lf 1130534359763107882) (lf 61029808365639) (lf 61029808365639)) (node (lf 136348502523928) (lf 1071946878650482724) (lf 136348502523928) (lf 136348502523928)))) (node (node (node (lf 1409359877) (lf 112163608944716) (lf 118759604682840) (lf 1409359877)) (node (lf 32438747504683) (lf 1035944469373550636) (lf 32438747504683) (lf 32438747504683)) (node (lf 8043708269824413548682) (lf 1035953265466703958) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056403) (lf 891787497707880456) (lf 2056403) (lf 2056403))) (node (node (lf 385055) (lf 1080987065200279648) (lf 385055) (lf 385055)) (node (lf 3557187619) (lf 8412697181293080428596) (lf 3557187619) (lf 3557187619)) (node (lf 48384216547348) (lf 1103463281961631756) (lf 48384216547348) (lf 48384216547348)) (node (lf 3195149) (lf 7453232280287582666764) (lf 3195149) (lf 3195149))) (node (node (lf 117110136283269) (lf 13422477336) (lf 117110136283269) (lf 117110136283269)) (node (lf 34088820228122) (lf 954868681233039424) (lf 34088820228122) (lf 34088820228122)) (node (lf 52232909938767) (lf 138002265882650) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162443) (lf 7969903249436533407766) (lf 3162443) (lf 3162443))) (node (node (lf 123158188490896) (lf 9150422815860589019164) (lf 123158188490896) (lf 123158188490896)) (node (lf 55530505150469) (lf 8412670172889455689804) (lf 55530505150469) (lf 55530505150469)) (node (lf 66527500755045) (lf 134703329247300) (lf 66527500755045) (lf 66527500755045)) (node (lf 116557561364524) (lf 7453340380972290916390) (lf 116557561364524) (lf 116557561364524)))) (node (node (node (lf 11074183301) (lf 136352864755832) (lf 1071965570348154950) (lf 11074183301)) (node (lf 26941055131661) (lf 1117015860944044076) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713499443340) (lf 9150612001129799385178) (lf 112713499443340) (lf 112713499443340)) (node (lf 7986798679) (lf 7453277314084833198088) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695903) (lf 1117019160754192486) (lf 1695903) (lf 1695903)) (node (lf 3557179412) (lf 9150666023434607001652) (lf 3557179412) (lf 3557179412)) (node (lf 52232641372183) (lf 1130512367516958732) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326229) (lf 7453340366678639755276) (lf 3326229) (lf 3326229))) (node (node (lf 48929945346057) (lf 1026937269984591896) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362592315) (lf 1026926275271098432) (lf 4362592315) (lf 4362592315)) (node (lf 15101313240) (lf 1130525563267301412) (lf 15101313240) (lf 15101313240)) (node (lf 3211625) (lf 122058139484186) (lf 3211625) (lf 3211625))) (node (node (lf 8338730055520019054755) (lf 954848890023739420) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111478853765) (lf 8855446073854818779212) (lf 117111478853765) (lf 117111478853765)) (node (lf 131957302001868) (lf 134702925938750) (lf 131957302001868) (lf 131957302001868)) (node (lf 981883684142137396) (lf 101166479114282) (lf 981883684142137396) (lf 981883684142137396)))) (node (node (node (lf 1188963496839159814) (lf 1008922874092453972) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 7449468967) (lf 918844287226576948) (lf 7449468967) (lf 7449468967)) (node (lf 14966972619) (lf 9150621013826612281444) (lf 14966972619) (lf 14966972619)) (node (lf 2056379) (lf 8191264170624869285896) (lf 2056379) (lf 2056379))) (node (node (lf 1204243) (lf 116553870049304) (lf 1204243) (lf 1204243)) (node (lf 12416508055) (lf 8412670162993851039802) (lf 12416508055) (lf 12416508055)) (node (lf 12691900407449987498008) (lf 1103500665894404116) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3227943) (lf 7453250299084138692628) (lf 3227943) (lf 3227943))) (node (node (lf 15944663597068) (lf 1080983764853276696) (lf 15944663597068) (lf 15944663597068)) (node (lf 532542) (lf 1026937276695609428) (lf 532542) (lf 532542)) (node (lf 57181383442500) (lf 1130525563401519142) (lf 57181383442500) (lf 57181383442500)) (node (lf 102263909990424) (lf 7453250307880231714852) (lf 102263909990424) (lf 102263909990424))) (node (node (lf 15369281669) (lf 9150620974244193681436) (lf 15369281669) (lf 15369281669)) (node (lf 12027736546106338197510) (lf 1080980466318360660) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131957436039342) (lf 1103512763877933126) (lf 131957436039342) (lf 131957436039342)) (node (lf 109963646132282) (lf 101166881767472) (lf 109963646132282) (lf 109963646132282)))))))
set_option maxRecDepth 524288 in
private def p40903 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45f60488051014d45de33f85e51645441e005917b0c6a18f42dd90e9086209d4340867f0cfa441c88b914b22fa333c6c980e908f2185c3058c63164a45dc17d91808d3f00f4356807b040e1ac400b869f0e660ffa8bec00b21d210c4078917ca2a311d423c8df28d5f1cf406286af0da51ab637d87030d3e1ab4358873b22a1462e1058d990dfe064c8c4c6a7230f1b34062518581e209d433f867d229634c46c98c9d08f2182c6318b2502d645d606286c90d9a1a7c35386b10e6e45468a8807aa20f002c874843122ea45f488351838ede1cda8c0c28d1b1945de0d0867f06f20dec15487110d3e1b2437d80c5041645da883c0910cfe0bec8838d8ca2ff1c0c3ad873aa2fb45ec31a863d0b761a0430b9178a2f701a40358d76a2f3023413a867f0cfa11bc3058c8518c62c9412282a50e221a7c36486fb018a45b48bbc16b1a5d45d60788430a2e70bec6e6516d838e081a534c183036910c600590e9086245b46b68d8b038e45a413f80690d0219fc31e86350c2a16cc6dc8599040e1bfc35387670c0e29a42f99171848a2c928b7c6410c6a0c5a8b6c0910cfe441a8b5c0690cfe081488281c1218e362a218c00b086243a28b4c67d08ea11e46d790b51b59458e071802d02b134662e6839d0a3210d2218cd6d222e362c0e3827f00d2081437f86a70d9a334c04480eb08de031469981931b6a01a4044846f04fe1bfc35386cd01d603140c686fd0d461d0466b847f090636bc6d685cd089a0e742184cd78cfa1552005d0e90cfe0a4468c9163001606341bc8323042e368c66b825f0d02185c305916794d217b4536400ba1d2458c68c9117052219fc0ce911f06f20c246d18cd706f611bc046825f01d2002a8b2d0b51bf1458e88b9144a2c3041c698515f80ee00140a742a7854e03128aec09d05461afc8a0c7730e25346668c821f033a45028adc76f0dc52d965b485ed16c945663408614a2af1b8c3b786cca2830a4407a8d19012201c4071830922810a9e36882a70e2f1ab438b5155a2a635040cb8d0aa2a7063c0c98d24a2a300241ff400b84ea19f415191010e22002c033806b0d3e344468f8707216a092c2e68d20a297022c0468d30a283074402d80910d061a04320863f0c7a18b4055914d05da045c10190a307a6162a68cc2910122450403890e90cfe06741bc837b05f20c2407a80e32296363468c8da31a6e09ec0c7808b08ce019c0789100a29f34c40c78d10a297368c8a58d54a29b02440c190faa29709746c651498ee21b8287ec077018a43f4358514789be05528a2c2f91b19450e3b486f0a28319fc83e513fa1620a8a89ec0c522771b3489cc6a70dfe441289bc271226b01a4887d10f0189440e88186faa267063c0a751318ee21bea897c7730dd944b623f8554a2571dc4399512988d601ac0c980c50d921b3434f86a70e8e1cdc24a853107f9449e37691258ee61b2a891c19d0cfe0a1c890c38d06f1443e88786d0a23f19fc0ce911d87160de288dc6e50ed21c02889c14f00ee444637091038ee21ac236bc7730dad43a6874819d2226440c88b8d9f06b634ac88891198cba1a5a88bc67f222b024c8835111a222041c6a3509f812a427a889c3231ba54446033867f06f209b414881551b0e1b9c0e3910f840a44363568702a21715942e851098e06031435686d0a20f0a3412b51039a8e063c88140bd817e02f4882c1c70409440e8748d2aa2030a8c87fc0c50e2243f63b886c8a1f7016405350f98cfa11dc23990f79c0242d470450f5842e16ca879c54114a543c632d8696a1df120c2aa50ed8caa19b2875c6550d2d43a617d8dd2a1cf19fc14a860301be0de2872c68121c70acc30d50e18c9e0f5c26646738c96141c33950df876e11920bdc16702f5437632a8698a1a7194486950db852e0df286cc4ef0cdd435e25084bea1ab198c33ac64b064a19d2869c2c705d943460d2837901c2154a197c663065d433e3258674a19b075c01c46778952147a197c64b065e19da865c64b0ce50ade33f8345068e0b5412a42af856e0abc07150c9806600d42ba50c7851a094a862c28b04a9430e2ee83e308b9430632684cca17f128425e50bd803e00d41f641d583aa074c1a450bb868a0d2404981d3051a095285cc1d304a542de241854ca1130eb484450b5812a11f41d6844697cf2f9c85a85bd0b862fba85acbf30b7e2fb25f3cbe917ce17045f150b3854a42c637d90af8ee21c421a4c67f06911c763b8871ca15b033c06f81b6881301cc20450ab80da03e4042400180120014000846b09b60ff40a890a98e72429e3b486e4a14b0d3c16482eaa147035406d803883af07540eb8648a14301cc23e8408a13f11fc223509d85ce050284dc0f92133066c0da4f1f8c26186c1448f17890e038a776cf1f1dda136c78b454d833e153233cc6610cf1425e2348498a12b03e403684190109424e1738148837f04340a141b9837e032c0dc467b8a1219ea848c64b0cf5423e399908d8ee21d1a845c2890c01422604a847d087d421e65885191969153e32881fd0b25152e2a780df0a95421610081f90071420e1aa868aa10310ac28e507f851e095a83ec1d904a541ee21585d4a0f310ac29150778cb241d6279866ea0e741cc60884eb187541ce27784f517fd41c625684af007141be298906d89521472597cb2f09de2cca835c29d04c9) (ReplayFast.packedGroup 6 0x203e11f91710cfe204c10f918d1a5e34e469982730cfe204440791b11a6146ce139867f047e2044409880f04ae34c412e8d2d043e34bc8d8c1c72372093a8d6c65d0a6e1a628d1cddb08ea378a8c6c1d304b10b0e0e08258847f463411f8341058619f433f8d310126096412b803703b203841368283051e111c6978d331a8e34fc0348205011e11d4381875b0da203c41b380c4847f08fc1af91ad1a6e468c10f8229192634bc6a28d3300ca03b488286fb0ee246be388860d055146b66968d370c5a18f4340858d06460c7c53d81e916bd469e10f831aa34708bc1168d3304ba34b28c6cd3922e319fc8b79171033a0de28c5c46d018945c61918d36a2df0a548b3c287053d458607a914ca1e734c42e68d3ea10f421c64950e5a1e629626fec681090e453a6c8d1171b2237f414b829f052a190431a86810cfe0c5c0d0837906f64394242914f8c3617fa872d11d01e2439289bc5b70c05447613782711ad143968bd82a30e2a1dbc37f90e5220a35c2872d17b1ad2364c105859d1b3937f614b829f052a37f410b90e50bf543ee0338d991b2645840cb9146a1670e7400c4dfd842e439a6c8c297053e0a5488f4d8381e645f26b1c0cb01a243ea153c5fb0c06181423382a69a9b0e2c07c81b49a530314892870899931dc438346a78d4e33246674b698cfa365c85a8d9296c7024c146867f04b6070489b476786f60aa2106c1c70b4a083235ac76f0dfd1a9e131825f1a991a8e3b786b48b4701a48d3443180ce03148ab8154853f002c874867d086209d42d1829f0d4635ec68780f1216a019c6bb847922de2da46b4808d033a447c0708d2f031e041c06286cd0d4e1b8c0aa84df0aaa35fa351c5a30016190431a831700d21a8c14f85a321d210c413a800b0d0218f431a8767045a18542d98b631c0e18242cc911f051a365c8b890b296c708b433e90b5233e2d8c8c64c85857a0b725b1c67d216a467c5b480f104ea2d8c3049177048a36725b1c069132645c42f78c9d1b2634440ad8cef0d3e067488f838b199e033453447678d460a7c218800b21d21a0431e86350c2a16cc3b38d5b1ac62da430485991a9a45c48c647678c7a18b4340858d046a2d8c3b38b69190a18242f18d9d04ba4632642c09522ce09741318d93199e36742d280f300a231f4055857d08ae36425b4c0950cfe19f4146825b006e111c06f911c8ecf23843b3918c96c719f485a8e070ece18248b3476784ba445c6cb46a38b4643a4218800b0d4634a468746a3801610c414f863521d219f431e8b63216a16ec35186810c2a2da2351c00b0c6a18f433e90e908620a7c6c185a30ece019c5b190b50b76023413a81c7220a1bf4351870904961a0430a91bd235e0a746fe85a519092d8e340863d0c6a35ec30a85b3235e381a3b3d1a30ece46cc6cb476780ce43a413a867d0c7a18d485a85bb23160a346b48d9308f216945b188d30416453c37f86a70d9a1d9c06282a10be5462e33e90b5012a19fc1bc80df034a111c01b825b231635a28d1c67f0cfa34846888095051a096c1bc803701be111a6c1c5a30016360a8c5cd931b32169426f8c469b070c8c8b74b698cfa35ec6c190b50c1235dc2cb8c84853f46b41c5918b234646d40e390e90b9a01a4047843104ea1a0488286fd0d461c24125829b053e18545b4518ba1d246d42e691b1235a468c23a808f086209d400591b7031e46ec1c586810c7a18d430a85b3237a0a748c58c84a37b2d8c2f48b64a377071c034824b23731c2435186fd220946de0e39136a36b43a421885a308ea468c8d691b101e2445c8b0806904ea067488f838b019a03840da8177011e19f48a78d31018a1b2c35186ed02e214642aa8d98a363468c87485a30862002c8d88d1123670a348d051b18b9a34a28a0c70922820a92694c6810c7a18d430a85b31a5246be3048599190946b600585a322dd46ae0bb81709993097466451a980a642aa8d1c00b234635c28d3c03f00ed468e874800b08620d6c1c586810c7a18d430a85b31b0618241bf8b64a343190431a911f062d168e88b85a291c335ec2d28df28b47238400585a32342468c6bd51a58ee61afa87fd0ff0549468e00590e90cfa42d46bb85971b05468687488e10b4619f42cc91a1216a381a8d0d0e9233f16942cc8dfca33719f46978d3f0b4a42d469e45a391c2002c87485a31a5e462e2cc8d448b4743a48c581a111c2002c1ad85a30b9a466c6bf918f1aee46762d086988b4743a4470835b0b461a6447090e9231617348cdc6810cfa14642f4861518cd462e0d0914b11c243a42188275001619f46b48d3100d216946c990b5231e03c46cb8d9908ea064c28c80c50d961b3435186a70e821bfc102867d0b4a364c85a8d9708ea005c2f68434a20f016c05348e1834243a42188275001619f488390b5231e238488b8d691b3234c46cb847b011e03c403481a1231e462a8ccc0c50d9a1a9c37f820a91c3068488390e90862002c4705197811a01a40e3916d04961bf48c9c7730e112386305918f04ea464c23a85cd0be61d9c35386ff11c235fc8cac06922d9238634086150cfa2384633916d0a3234ba8c9c08d231e19f485a82751a7e35ec701806922da11ec0c986ff0d4e1b348c8c0f10189463e2418cd6a2e319fc8b88c84a16735ec658916d01da42ca8c6ca670bca459a8c0c05d0155)) (q (ReplayFast.packedGroup 6 0x473c39991f908d6452c0c6806100b2489466d5247874e111a912c06524494916032803b00f5490e6928d0119c6041c0bc816ea483137c690523d95c2473c91bc23f21e6351a919c5cd086947e613c91f8a44b0314901c6c90ee21ac40329147808601ea399c46b0e66037c06e86030b2a2b848e780d100ca19f4901914708020ffc26f8397073a111c0cd8d20a28f452c0c687370e721dbc3b486cd0dca031413c8d31033634440839146a407019406880df031a2b848e7914b01ba180c2ca8733240617fc302819f1b3209e424d80c50aae1b4c39e80650cfa0ffc1ce854b2481480e33e874b0e9e1dbc39387370da60ffc0628397073a09e48d5c4471b2d1cce57087331a720be469b4733a1f2037c06e85ff0c0a180c2ca8ae1239e452c0c680d100ca19f48fb819d0336346c08384df08021ccc39a87710ee61d1c3768497093611242ab84431b7a376c1c98519235606e28fbc19f033a37728f0c2f91b9945a6351874aa1f343e48b4819d1b4d45a687c80df01ba1a048f09169229e36ea8f0cae1239e43e46c582791a660cdc8a5818d01be0374032867d0cfe031436587730e1247846d690b51b5e47f46dd85cd162e073e127868f0a36073a216c279066e005400b8175085a093a8f0cae1239e452c87c8d8b04f2063403280c50d9a1dbc39b80df01a219f46dc91f707fe0e5c1ce91e0a3ef037c06e85950b2e480a87cc0df01ba1a048a790f8a2eb01948ba50f995c2473c8a5818d00ca002c915922524662b848e7800b245643e48fb8475247947de0cf8ae10016473c915923321f2452c0c68065018a1b243b887110d2636646e6821f246e357a87ccae1239e452c0c680651b3e067c70a90f9018a1b243b8871123ee48de12e82a2a4672b848e7800b2456452c0c680df01a2019433e9233246e351c8f1819b033e34ac70a810721f2031436586cd0ee61dbc376873702ea146470490b5088e38041cb84df07f948de0328ae10016473c91592332296063491b923f0b9a48f406286cd0ede1cdc91e86930bda067c920c0df01a2019433e8e03216a111c6fc839707fd48f633e847b247948de8a5823f246e48fe0cf92398d26366291bc18d0cfa0cdc3478693246e48e438487730d96031491ec479033e459291dd0b51c0548e6340867f049a0a7430a8b28a46f19f433f8b1708ea146c06286cb0ee61c2412781cf839e07343145233a39e452c0c69225833e34e46f18d8f1bba066c9128d1b018a041c36587730dda1d0491985cd0a3210d41d08175074648d634683390c5148ce0c692250cfa376c85a8dd709be10c28a8d1511c0211c470452319bba068c68d522f8d920312916c00700f548ae90082731b1d2b860cd8ae0a453452c6989227838e4422912c67d08e611dc6ed90b51bad488e12b8d8ea443095c6b4521fa43e09fc1408d72a43f361c13e8de2a43b095c6cf5165a2ca380a90dc0c5242f1b243b89216a4330194045910ea42f1ac403d52138b4a0ffa907c33923e71a3490c51a18b9a2c5a570d20f01a219fc06e8ae104ae3442884d109040d2b869078ae11a4a47cc68792171a16022c0c680df01ba019413b91a11a56180c2ca9213040d46869078ae11a4a037434991a11a3548661d083a30c512b860d181a515c1485e06e80d10cfe07040e3825b1a2148562cc8de0a4271c0c3ad86d1242303bc062520f82960374320863523420c6a84ec05f2139481e0329206a41b0cdc1b4520b8d461c5203fc06500fd48262ab854aa40f010403b52058b2a180a8e6cd9f239a359a901c6031b75480613c826f1b4d47fe06f80dd08e211d46fc8e1523fb16bc30151fb80ca010c03c51f98502367a8fbcd67043e374a889c06522be1d6c38182050026001c889515f80ca1ae4373915ea3eb11ec87c47238ed21c8a8f9c67d08e611dc69090b51a3d47c6083818f011a0cdc0b791c523df456c37751258032031489286a0a3db1d6c38751eb83420c4a85cc093217147a608691e4a3cf0a2430151e3a3c6351a8e6c1d32399479603781a302b1478e19b8d9ea3c3111c6d751d98322022c8ec51df8ede1cb239ec7270e79477604891db8cfe095a8ecc36902de1c948ebc75b0de5475636580c4a24f0cdc062912702dd4236062849b211a1b228e9c2890c2547466c583371b4d473e04991b0a39b19fc8e5c09304b147261c98314901f18f431a880ea38f1a8c36051c5820e053a8e1c3370491470625485310a3d46fe1438378a37b023412451bb86be0df28d8c67f236146e63b4870ca36f1d3c39386c6a36b1c3c3ad86c4a367024407b9106a3630764145825aa31b1c3c00c875b0d5545c669286931a55456625184f9097d42be2f085b294e71b440624a67857a0b7a510c681229d1c1e38390af0545285e3058b2886830af41a0423f94e6299c11f8d390d0619fc50b835f14422c7e191839495c3190431a831a94e7299c11f8d911a6529b61c48d3694cf08fc8918d3914e618b4320863d0c6a1a041af8a2105660c8c5368313043a085c6a2858d14ce16f45314a738cfe285a407c5b30b6e12142ff423f901e08fc316863d0d0219fc69b82291a5a163458f81e9063e29ca408c21d0625203e69b8d33047e45c469c867f102619f48d980cd01ba03844078d2d04ba098c6988cc504b20a3c0108d47014e1a4c6a0855122b22ca414e81b115c1) (q (ReplayFast.packedGroup 6 0x11a406286c90ee21d1c8594d5f9c0611a4077808b00ca1cdc3b786cd018a09bc8918db482d319fc077808b00ca46c412d8d7f0382074c6af804100f61ac43b8869d003205a491e50f782da12146fc839d019e035423480ef011601940c882af1b3209e406286c90d9a1dc43b787470e6e0ffc2ca85fb0c0a42ce24b8449089611346f6918119c50abe032867f2362096c6bf81d304fa346c6af416d82da0a5413680e101a6146433e82af19d2376c221844708920e5c89442af82da0a4c13680e101a614640c9808b0cfa0abc85990b50886111c224839721ee16542fc86050326022c03280ef08da47ce06286c90ee2447e3a38496a1ef064c045806501de11b489492271aed42ce0328d7b01de2886236913c855f05b414780d90a32064c859416d8e6619f434082af02da0254510416d855e17fc0b685191bb6448c692c6810c350abe0b682af0a32064c0458467090a12046f98ddb23e63494077810709be10c413791231b5d0abe28c87330cfa1a0433f90f70bfe447c04a9239088e363c0158379055e186a88fc67f242e365a87bc67f01aa1204661c2571b2d05b6399867d0d0205b404a84811443110c223802b144105b66618279248614640c9816d01160194692810701de11b406286c90d961b343b887730ede1ac43a386ed0e121cdc37f816f249203bc06a80cf245a447c1244cc38a32064c045867d198643dc04a84810056111a921c06f02da1ccc33e868121ee09e492180950902110c2238a2181c60e9c5108464a48714640c9808b00ca03bc23680c50d921b343b8876f0e8e1cdc37f9243249317fc30186050b2a491c6f991fd22da35ea923c46d01de019424d85310801490e045851901de064c032846d018a1b2c3b987090dda1b243b887470d6201bc39980d5019e48b4124911f02de48fe07f8158a45b0194916511f82ee1a0488f80a7015a017422e511f88da338404d8533092943de28c81930116330c91c90b3a1ee2da2661c46d1ab505b60b5816d1986447c14a90b31bb9447e8598ddd223e37328d5c605055143e601580e29987330c045867d235602542408443088e11241cb923f04da0a5487c8ce8a47f1a048d580950cfa12042218447074e1194015873301c6288607b8a20a357330c28c8ddb052a447c6e34cc38a3219f433f8337198600a4012802b01b2036c12d91aaa47b022c234923b1b3209dc89e523b8cfe485e0498256a167022c33f83371b32024c8d8828f2472096c6bf8e030382074c13e8d5f008201940778469221203142ca86cb0c061dcc24286a1216637e28f9cddb05f6371a661c51902d6022c33f833723e6330c04991b1051e096c0e09217247319fc049828f04b600dc33e8481088d485e0328df31af61214077846d04fa180c8fcc595221147ce19b816b21ef11dc28c808b0e6619f434090f71ab7019433f8d97012646c414780ef1ab543de04a84810886111c2248037072e0e9c23290f72253022c87cc0ef225143de33f826d04e6038c12d80f71b15356e12d8d7b03a609f468fcd5b1a37031402092168e6703bc3994ae19c2a137c695473395c2037c06e867d0e66346c69e90b523fa48f268dc73315c2473c8a5818d01be037403290f9033606740cf917121ee031436587730dda1c243a08d1f23fa19f468f90b523f248e468d810702ea0cdc19c8ddd1bb647cc91952399a5648e46f14d1f9a3e364c6eb9239820e0cdc0ba4d1b9a3634842169232a3ff01940048078a3f3494c6c751f78da6031287cc73321f22b848e7914b031a037c06e80650cfa06740cf8ce922e2330c87b80c50d961dcc38491f723f242d48ff920324631a4c7015203866e073e2e681ce9a4b349428c8d20a3ff385428c8d0ca3f3088c6e151f795c2473c8a580dd01be1ccc0ce9171031a01940cf90f7018a1b243b8874701a219f42ff91fd0c0a37e428c8497249e37ca8b8d17104f209ec6eb91fd1bc545c68e78d8f1b2647f48fc4d19a3f2346287bc0df01ba19f487b91f51bf247fc91d50f7a3fa11b46fc4d0d8cfa43da674c67d1bae377485a85191bb5330e5b485191b311cce57091cf22960634032873308d6330c6a38d3124a209ec0624cc39a1a330c3998ae1239e19f40ce91f71b1e378c6748d1b09be376c2e68519185d34666c7827b1bc53436661846b0e662b848e7914b031a01940a581a12462363c6f1827b018a1b2c3b9874119d234646ed4ce995c2473c8a5846b031a019466187331bc6363c13d80c501be034433e8cdb888e480c1d38dd4998711ac39990f915c2473c8a5818d00ca47e406286cb0ee61bb438492510336067c6b18cdb22e205bc92980130206041c1248ce9043a45846868261198545c657091cf23c60cdc91f4d63a296358c0ba810722e1358e8f183372471336e0bb8ae1239e452c235818d00ca1ccc8fc80c524a2067c0cd86cb0ee61bb40b38cdb1ac6490c06f80cb01a219f434080a7015a008c02e844708b9490e921869319cd358e04b817924861a4c6844cdb831a2b848e7914b08d61ccc8fc8065018a49440cf922501be034433e868124aa49249258d6319b6491c2305255807a2b848e7914b08d60634032873323f2486a929d2391b3d494639980df01a219f491e844724060e9c69d524f8892110a926c4490929492e06f80cb01a219f422180a919c21464671524995c2) (ReplayFast.packedGroup 6 0x1ccc2a88557052637f414285ff0c0a126a8fcc06523f116860c8808b0b41381e24184871c0137b68e682790116064403280c50d961dcc3848e07039e022c0c88065018a1b343b787370d921dc435892451bda42ca922c065001201ea0e7c33704f2022c0e74e0782d21a049268e07248a3824243924b8526453a703d1cd04f2022c0c88065018a1b343b786ff249635ec8b6859d1c0d49368e682790116064403280c50d921dc43a381690e6619f49268285248a382424385ff0aa2181492dc557093549168e682790116064403280c50d921dc43a386b1066e05a4399867d0cfe4824224842b089a49144098555019e121c0558ce6a49b0fdc0b4863d0c6a492c7048487226f0a2489b524ba39a09e4045819100ca031436587730e121b243b88747066e05a4399867d241210ac1278555038e121c6c352098cfa482424a51cd82d2473433e8733225947360b48733225249349258281032205a4045873300ca19f406286cd0ede1cdc8e691cf1b2e494c9304cd78e66335a929d1cf24a648f28e6d24b02d2473492d5263a1de37ca901c0652405496e140808b0322019406286cd0ede1cdc399867d1b2e35a492d9261a1de364a92dc5a52479492e0b49129249549368c79150a497367c8e6c0930e6619f433f855501c2095a8d8c6cd0ede1bfc6cf80932362361c1ad921f00ca4734909c1c304094776139827d1ad945ce340828f229d44a633e87332251459e33e9129890e15522d0c107086105a633e81690b4244a485a8df923ba03bc8f08ddd22e638548b3827b08f2022c03281c72407169488451e181de022c0c8833723c147d6340867f0c16185c2f68b28a3c319f485a8e151bf211e413d8065018a1b243b886cd0ede1cdc36587730e121d1c8f090b30b2e384a8f0c27b012a19f41cb8017088a093c22485e5092d47760b485a11c2a19f489490b51bf211e404a808b1b3246c46bf827f0b4a03bc88b8ddd032219f485a91751bf144a60779128a3131694591514785064772894c5a11c06451c8948ddca2cf47846bf512982d2168414f87330cfe0a1c8948378a28f05a42d08e1508ea022c03281910502031436587730e12451c8e792031b31451e0b485a11c2a11d4045819100ca0a0406286cb0ee61c246bf91471b32173419b81c7049d451e2d08d7f02d2385423a808b03220194049828104b30314366876f0dfe19fc12c81c10409347e049867f19d30a0c12b45a181de451c0b48d1f22ce492c6f1827b23ea064c0458065018a1b2436687710ede1d1c39b85a10016462467445a182d247d40458193228e347c8b3924b1bc609ec03280c50d9a1dbc39b86c90ee21d1c14292608b3f16842cf8628a4234934222516781de05a468f925b2422025433e80e1088e0e5c13691f50326022c03280c50d9a1dbc39b916702d2378c0328ce9242635ca908c0950cfa0384223839704da42d48fa81930116019490886930d9a1dbc39b91f500ca38042a083fca4b703bc8a3816924b619f468f90b524c649948fa808b0326378c13d8065018a1b343b786ff041a0a7c6b95265853e375a931c16923ea022c0c9914724b6378c13d8065018a1b343b787370d921dc43a38d1f24c319f485a87330cfe462492fcdd706f20e246e1525d8e6619fc92acd7324aa0de292dc1691a3e451c925c19301161a4c925525981ee1192925c0ef04f247d403280c50d921b343b8876f0e8e1cdc33e90b51c0247d48c450f9a1f2111a8c4c065231148762ce8e18a313025433e85410a660ff424a8397089211128a3c169228e46248e7924b1b1d46260b491471bc647d40c9808b23124874136828d050633a46b98da70b4a495e0769174a43b462490e8d1ea4ab0e246b8521d812a476a6f1d0e91bc546268a3867d1a3e42d40b491f50326022c0328d9f1ad2363c13f80ef23121b8c87d8d1105f636328a3d21d01c209b407781690cfa347c04a8447074e47d40c9808b00ca031436487710d621a4c03291471be1494e2cb8d9ca43b05a468f86932439494601e80a0a49316948ba521d812a19fc90e4ded8b2e381a68fc1690a32347c6f6916f1bb5347e28c80ef02d238248fa81930116019468f8d9704f60314366876f0dfe49240b68ddb2497448c005524984f6423e8478d7a9a3f019433f80932362096c6bd81d304fe347a921c2f91b8d423e03291049bdb14640b6c6931c1105a633e816d02d2025485a84810886111c6fc8449072e0e9c6f68043211d489e351870aa11f022c03280ef08d6423c13682951bba064490d508f88d603bc2ff86030c0a165424b908f2165357e2ce8e1282d305b4701808b00ca03bc234816904da0a4c14a828f1afe37746cc8191227905a60b680ef0e66019433f81690bfe181491d8d991abe02fc0c891531bba0de4891830906f636d46bf90b1855242c48824d5f8c0616540b68e0308d203bc045806521ee37746af923d1bf247f46bf8277244d48f62348065073a0ffa87bc6030b2a11a4077808b00ca09e406286cb0d9a1dcc3b786ed0e121cdc37f842d216637e48fe916d1afd42ce03283fe82d305b470180d5019e12146fc839d21ee37740b48d99216645ce8b99152a45b441437d86ad23571dc42ca8711235617ea859c67f0e660de40b68e03073a11a4077808b00ca357c1ff85950bf61814859826f1b6a44a61c48dcca167)))) (q (q (ReplayFast.packedGroup 6 0x5d458a80ff020e16940ac8d2a95c3022c0c88065018a49248d842af82d2022c032867d15c20abc6b18ce71bba35cc6eb8193216a376c8a7921f1bc6031436486cb0ee21dcc3588741248a46728a7c2890c0648ec2ca8d8f04ee0e8a6b1c67d08da11a48b24ce7855e2b84908921f19ce358a687c0fd01c5339e045819100ca031433e90b50d961dcc3a086ed032205a4045914f19ce0cdc0b981771a1e1ccc9108dd299cf19f485a86cb0ee61d040b4808b19ce46c2910c0fd1bcd48460c881690116019433e867f051217fc30186050b2a48ec9088d7f1ad209e419b80c50d921dc45828747243b14dc24d52118322480e045827d0747019406286c90ee21ac403d800722110e8607e81b6855f2b840b4808b00ca19f406a80e108ce0abc6ee8dd7032642d42428ddb243e378c06286cb0ee61bb43a0919d002a0e841d1817523b648d46c7519da46610bc6c7844d228e3362687d2332461339e3498e031b3210bc8a3844d19c50abe570806502d2343c233808b0322487c06282af1ac510b636587730e121bb40c8808b1a1a46c42168ce6a30b35fc8abc6931b0d0abe33e90b50d961dcc3a0914f19ce1a4c0c8846701c203540b4808b055d339e36587730e821bb40c88467019e03540b4808b1a1a46c421783370892112c22681731be2339c0bb805d01510abe1578e03246636628a7c6c90ee21ac49224de7872606d26b1cdf90d263802687c19108ce038406a808b0cfe12042428df31aee09f406286cb0ee61bb4384874119be10bc21682571b25337e06780d50892112c2268de72302337a570c1690116019433e863d0c6a0fdc2358ae1226e487c2dd8d631bba35cc6f181930b4a031463086c90d9a17943b8876f0e8e1cdc24d85371a1d358e1fb8ae1226e487c235816901161ccc032867d0322031436587730dda03f48a78095088e00ac01a80e3050605646b1514f8d9a1dbc39b86cb0ee61d041fb846b02d2022c8a790b322ae23842d2842f22f348cc2268d69228e332a8abc6cd0ede1cdc235914f216648746c3514f873a05b60b68e029a1f0fdc1fe8401072e0e742cf88e11c112b8623583f702d2022c032867d0c7a18d45708ddd1ae6064c6878de3243e16ec2d280c518c21b2436685e50ee21dbc3a38737093614dc2004d0f88d605a404580650902376c1ce8d0f247a16746f04d0f8e6a1cdc3b9876f0e821b3421780c5089a09dc66c91471b1d2b8623583f701161ccc0328191229e487c24480c50d921dc43a3917915c2036c06a867d02b2455c01a855724212b86045819100ca031436587730dda038406a81690cfe358c57082af04b6137c0e092031a1d45e6366876f0e6e1b2c3b986ed0d921dc43a38191019e0354235816901161ccc032867d07fa0e5c00a844502e211240bb849522ef155c0db514f8322038406d80d508d6022c39980650cfe453c8bb80c504f209f46bf8d6909be096c687803302b145de24080e108d61ccc36486cb0d9a1dc43b9876f0e8e1bb439b8d5b216616542fd86050936155c8abc0cf0c8218d40de83930625453e240819101c20354235808b00ca19fc8a280c504f209f4910514580ca1b2c36687730ede1bb439b83fd1ab706440b4808b002a0e740ba83371ab505a60778168998703148ab81508d7f1a040e7c295229d05a60b4867d0e66073c2aa459f8cfa083604a8446839f073c0b48483090e08346eb829f0e66038433f81cf02d2120c92f820d839e05a42438de308fe119c297808b00ca1a0433f86bf04f6083430b859f0016376c6d385cd0c162ca40b580c50d9a1dbc39b919d2479167e0b484870d02083430b81cf1bc61afc13d847f0906119c04580650c7a18d433f85bb0b3e17341c480c502d62c942f48b288b3f01946d788e122f10e26366876f0e6e1b243b887470cfa48f42d28d6d0a96182c92d420d839e05a423f820d0712490c6ed43898712073c0b484871bc61afc24186810cfe17342cf8b230bd2184c594459f8c7a18d42d8438982d211fc0e783892246376a1c4c4670116073c0b484871bc61afc13d806502d60314366876f0e6e0ce428d859f247908360e781690d7e11fc07087330cfe08346618ddb06f20e246e34cc382d2121c31a84830c7a16ec0e78de301c21ccc33f85cd1646169492a420d839e05a42438de30d7e09ec23380e1011601940b580c50d9a1dbc37f820d24b91afe0b48487039e1afc66191cf0016363a661c169090e1a0435f8617039e378c24180e101aa18f431a867f0b76095c57a4b258cfe45dc5924af784ea09fc6b64af580ca01d46c58d690b4a461235fc1cf0d7e473c8a28d8e8d7f073c0b484871bc611fc24180e101aa18f431a85bb0d7e2bdc57a9259228e448c6c74af58d02025c226846115e92bde33f8cc295eb19fc57b85ed15e91afe0e7816908ce038404587330cfe059c92686bf24b2451c6c783790712363292ccd1f199d49360b4847f1a3e365a35fc03d089a027c35f87730e9248220e7c0ef039d47f6038828501c544de31e8635226d073e33e81690e6644b40e751cd812a19f422383a70056110c340828524b2038a0e7c1690e6619f40e784670aa9381e14991fc9bdb18f431a82890c06463c2db41cfa39a09e40c8816901161ccc032867d018a1b2c3b987091bda381c0e792629c0f37b40b487330cfa381c2aa4dfd8cfa) (q (ReplayFast.packedGroup 6 0x19fc216837906f60be41848435054e09bc2218c2f048e2c12153c2af0116019406286cd0ede1cdc3718b13088637341539240888736d426f8d14886b0fdc6cc8d971a220e7487d84df0dd21cf41fe442d89020384157808b00ca1a04216920119dd10b62408389239e0384157808b00ca1a046c78d8b04e633ba1c4c3f7055e05a431e86350d0210b430b85bb08860e240c88de311c2182c21a8da691c319f463385ed18c510d60328d6d1a3616943564389855e10b414f82af085a110c21a823d0116019406283f70c6a18f42dd86810c2e2bdc57a8d7f1ae6361c23f8337071223845924af7847a0abc2218af522ae35ca57ac08b00ca031436587730dda1b243b886b102d20e8c03d85a5000a378c8f181748887487c57b90e8886b0abc07080d50cfe10b412b83f70c6a18f42dd86810c2e2bd46cf442d81c20abc39980650cfe121c21680bf032648446bf8db506f20dec21a922d1b3110d607080d523b510b624382af0116019421684351afe36d413880c52276357a21ac2af088608f421a911d04ee35b221ac4430e66038433f842d06f20dec24082af0116019406286cd0ede1cdc37f90f7211e0a9e0458065018a1b343b787370d961dcc3a086c90ee21d1c0b4839d247a10d42ca85fb054e1814122849b0aae173a87bc0651b5e0e741fe8da309be0bec68a44438cfe0384399842d06f20dec06a82af0116110a6afc0e101aa19fc399837906f6110e12b84429a3703548b58d6c888701946c58d6904e203141d191ab0d9110b6243808b085a35fc6ee827d1abe0e8a216c48101c20354157808b00ca19fc221842d04b6074c6ea8d731b4e355c1388d1a9bab0abc04580650d024774677c0c51ab6165466dc61b0bf5110e24080cf01c20354157808b00ca480406286c91ab61dc42ca87470bf6181424d8497228a11246ed844d089633648c08dd4885b033c157808b00ca362c6c78273018a1b243b886b100f600f401f8ccf229a33ba157c733055e10b4233846b08de11a46868e07239a37ca084c337021110b6399867d085a110c89184478aaa4842221d123085a0abc142808b0e6601942219171018a1b243b88747088e336c87b8ddd231e375a87bd1cf02d21ccc33e8dfd8aaa342633e867f1bf2366470a90b5066e46847014cdb9c0e37f46fc44478116019421682af050a110c8b880c50d961dcc3a091cf02d219f433f84472412363c6f18dd7216a34246ed4447885a0abc14291cf00e205a4399867d0cfe381c6eb8d93066e20246874443885a0abc8e7816901161ccc03284470886346406286cb0ee61d0466d8d8f1bc634848e68dda99b71b2c3b98741055e473c399867d0aaa05a40458e151b3247846908e0288870fdc1578285239e335c6ee816900ea19f433f8d9921ee0cdc2218e02888f10b415791cf02d2022c032867d088e346406286cb0ee61d049048d8f1bc634846ed809519b5482621682af050a473c03881690e6619f433f80fd01c6202434991e2888f10b4157828500e205a4399867d0d02111c07e80e30122025466c84611bb646762268862888f0abc142842d0c061654038816901161ccc032867d0cfe03f407180951012356c1b280c4888720245748443088e37c61e5841c885b448c2164dc3890a370a690c39d24652c4e1fe8015073a055469046918a6e30ba2e7c67d0cfe2c4c29b8b04885b1a4421681912422120c6eb442d8d220abc8e785cf1a3205a404580650cfa19fc06286cb0ee61d042168d8f1bae378c85a84831bb63774684c5cd233a483c58b442d855e473c2e78d1901160194062869102d219f4340867f085a1a4c6848337162e17943098b189a1336642418d928d230abc34881911a111a4615791cf0b9e34640b4808b00ca031434886cb0ee61d046f88ddd1bc611fc6ed839d233937c615791cf0b9e34640458065018a1b2c3b986ed0d921dc4358869102d237c419b91b182ea001403d4df1a39e366423f86cd0ede1cdc8e791b124a6365a348c5cf055e1a44684c2231b791a460458065018a1b2c3b986ed07ee14bc24480d502d219f433f8691066e4894574817302ea1a4c6f8817701fe040c1d38d09088a01841eb81428d231a4c8d845cf855e473c0b4808b00ca19f433f84870902121490892091bae364c6fc8df3066e09e4084cb17018a173c34886cb0ee61bb40848174a42306440c98ddca413022c0329211018a482491082791b79488615791cf24123632908d2090902121c15782850d92356c3b885950e8e17ec302849b1b9a12046de91458a6e4512904c223055d356e366876f0e6e1b2c3b986ed247a42cc6ad8ddaa2f30acc2ff4077800e01da157d123055d2b8613b9104821705d42e786910213042c0848628855f0abc570846719ad2b865708d73055e1ccc33e855502d2022c241848708fe375c6f18ddb0b4a0e7491e919d22cb1cd48a7c7730e812b86157873315c2119c235846f08d237b46864ae1855e1ccc33e8ae10aa934ae049828301c5339e04a844299bf0cdc4044ae183220abc0b4808b00ca120c243847f243e031436486cb0ee21dcc3a3874115c235dc6bd8d87073a45e49044ae18116064403280c50d961dcc3a086c90ee21ac431a84870c7a120c2dd847f01b605a45708df319be49142174ae18116064403280c50d961dcc37681690e6619f433f8ae1066e) (ReplayFast.packedGroup 6 0x351c14080ef08ce08fc69785a5073e0b0e879847f05850e7e0848065228e1a7c66243398212351c161c6931a81096e0848d3904b60b0c0848733073e10d419c91370886463c6b1433985120ce42ff44438512096c301859501de04243998065226e463c91d82af1a5e09f49144435851217fc1fb8339226d0e7e33e8681012202546628461233a34fa19cc733056a47f212dc25b090a0e7a12dc4810672096c8e78109090e0abc23380cf01aa03bc1448d3104f20a9e15384490896113469d91811989096e240825b067110ce13e8d6884b7042424382af08ce03bc697827d04b60e262ce8d448587042469c80ef0586042421983891c0e34f21c4c67d01de0b0c89b90b508660a242ff86030b2a0e2413c808d02121ccc0328ded055e358c06286c90ee21d1c21a83a31af510d630280ef021208fc215849688670a2407782c30bfe18143018595071209e4046810900ca11ac66b82af018a1b2436687710ede1d1c39b92471a810b0e0848487055e12142408467071209e4144839f02120b0c69f438982120e248e78d30885b44ac358438981de0a240848733071244dc30183f70b2a48ec5b48d69011e11a413e918f055e0e8a1c4c0ef02121204243848507120e7c19c82af04fa119c14482c2873f042469e4389821234ba19cc1091a7d0b0e084823f08560a9a157c1991a810a9e047806504b603142ca86c90bf61dc4302911e84b7019404786af247904260778108839f35cc6f1867d0c7a18d42dd8dd70b4a31820b9c065216105a60bb81b482130424235846f08d2358c8948d0c82130abc084829f055e1a040848617039e05a4399867d02e6096c15391cf07120b0c3498dfc8587042415391cf1a32022c0328169039e0abc340861702e60e240c880c50d961dcc37686c90ee21ac419c42a784b61ccc33e84470212487c0b982af0d02185c0e781690116019433f82a71bc635cc1c48b05012616541619108854f042490f808b00ca031436487710e2205cc15786810c2e05a433e867f054e182c58c835f05510a9e084921f0116019406286c90ee21ac46c3807b000e486212dc173055e1a040848617039e05a412d91cf1a320e240c882a6871319f46f18dd71b1e182c85a839e854f022c03280c50d961dcc37686c90ee21ac48e782af0d02042430b81cf02d20a9c2418388854f19f433f8e011b26182c19b8b1884b705cc15786810212185c0e78169054e120c908867d02d2073c08482af0d02185c0b982a7216a487c07080d50cfe096c6f18ddb0c16319c2e6922284b705a40e78109055e1a0430b82a70906038406a867f085a096c0e09219230910b60458065018a1b2c3b986ed0d921dc43588109039e05a41c4cd090d260ce68f18442854f18f431a8e010b762c120b9c2af0212073c6d38dad1b7605cc66b833882e70abc24183388213073c157810902e6172c17c8dc282e70abc0b986bf0116019424384851aee37e4138819316c6031489d8d9282e736b424286be8213073c15781690116019433e867f054e05cc8e785cb2456121c2408485242237cc6fc8dd70212364a0b9c1cf0e6619f41c48447039e0a9c1c482af02d2022c032867d085a375c6b990b522e609c46ed8d8f018a071c36591f90ee6180c2fc86ed0e82034c066860521fe097c12e8cd91aae016c05580a7089205dc219824502e510b615786810c36022c03281cf054e09cc06286cb0ee61bb436487710d622c4c0e783890bfe0a3c21643898116019433f80d501c2121c24292111aee375c13e80c50d9a1dbc37f8257220a364a153c2af01161a046d38dad032212148b98e071b1635b48ee81c723f2186c2fc41cf855e05a433e863d0c6a1a041fb81cf0c2e0a9c00590e90b762c144708d6d0b4a179463042a7854e1ccc33e8447039e0e248e78d1902d20abc3408617086a0a9c04580650cfa031436486cb0ee21dcc3a3874115ee378c6c7860b1a4222b424b924f1bb52bde0e78389239e34640458065018a1b2c3b986ed0d921dc43a386b102d20abc3408617086a0a9c3998af716270cdc2214af78cfa367c305849b0d26155c2a88d9887130abc34081cf0c2e0a9c1fb81690116019431e8635243e16ec1c480c50322378c5828da687130fdc31a863d0b76487c34086170e6619f436486cd0ee21dbc35886ff0aaa2bdc1c48b058c1623821c4c0650712361a57bcda715eb36ec19cc6931b69073e15382af0d02073c15782a70b961ccc33e84470671172e340924a86730abc04580650672480406286c90d961b343b887730ede1ac437686ff08860cdc8828d7286730abc19c85cb23ba09c46b945cb854e022c03280c5085a48e414792051ab510b60458065018a1b343b786ff0d921dc43588d69071301ec003820486730abc6d38d8b24720a3c6ea42a7855e05a433e86810712473c153800b0c2e10d419c81912422378c6c7847f0c160e7e6ed85cd18cd0ce60b482af0712473c153800b0d02185c21a8d190116019433e80c50d921b2c36687710ee61dbc35886ed0e6e10b422183370672378c3058c670b9617b485984010cba0e7c314444382d2022c03291b0886b19f433f91d11b762c5c2f28b18885b1a0430b867d1b1e362c6cf860b18ce1a4c2f68d99247a11fc6cb42a78712121c15392110612454a153c481090e0e248e780e1055e05a439980650cfa))) (q (ReplayFast.packedGroup 6 0x3c430580c50d921dc438887470672167e07c8475a4b606f219cc7671b5d0cd6085824902da067c34f868f066a11d4340861723ba0644045800b0cfe0ce43208c9b01e203e430581bd0aae126c3a787270da6167c1af88148c83042c124816d0d02185c34f819f0d1e0cd419c863d0c6a16cc8c7919f0c810ce631e86350b660ce219ac3351b451a3e8ee8191011636ec6c3806908d203c406286c90ee21d1c078800b197a03e40de8e190aae15e6306849a866b1a0430b800b0c5a18f431a8ca11ada08b46a885b30b1a36e42cc8607164a31f447083350d1e15e4353c51b0c5110d6005867f193a0cdc2e68a1682db09240b686a70492042c21a8af50d2635fc31e86350d0218542d98e130c1216645b2864186be2c9221ad1dd0322022c00586410c6a32f46c38e1500da01a428c8435045a0c6c6b3819b2136070c0bb82050e061d6c379923f02e11a9e085869f8d062c7a221c25d142910ce2be8c7c840f01a410343398c162d92124c67f0492024c83f42498492037c06e85ff02163492124c10b23ba0644045800b067232c46bd8d9700d2071c19b82490886121c2194443866e35ec0348daf23ba06440458e0308861dcc36585cf81e2462a221c00b196203e404586ed22fa45840bb844319f909266cb8daf001632c4340867f19c2097c07482490e121dcc36580c508c211ac5098df308a2284420a8de887131b3c062433982160ce41c48d69066e173c24384331ada35a4340867f08c2332c226825f1425173e6b483370b9e35fa1c4c10b0672459c1c4459f88d24642219c051012203e4036863d0c6a1a04055845d010a105430d85b70bf10e2603491dd03220e2421983370b9e11a42cf45cf8712014404880f90d021464055845d212a157c2e7459f81f2022c6da80f1018a1b2c3b986ed22fa45840bb8d010887040c0b7443380a2024407c91dd0322022c6c58d9901e211cc06286c90ee21d1c0558d9d0892183424b43898d0211841c48337086619f433f8cd319c6146450a86a7045a10d63208635062510ce33e867f089a284c579825f0a3236d21c4c67d0c8218d46c58ccf1b3214642268a310d4e08b41894339a3ba0644045800b19363274650806901e211a419b81c7018a1b2c3b986ed0e12092412f825d191a325c048805b22c203d464880a7020605dc0b742a780d247c2085c6410c6a042c18d428180d24662085c19b021508fe0498ce8839f12a4840410b9a3e18f431a867f021608fc91b81912422376c6b98d8f1bc6463c2e685bb1bae073c2d2816b164508fe1408d39047e0aba140d211047f463c19c410b8c8218d418d810b047e48da12dc2ab01c5095e15680e2847f042c12b8281001619f431e86350cfe326c6538cb1197a0cdc2e68b17210e463c2dd91891959042e12b806f00160a2407e810b226e038c8c782811926002c33e867f210e337c653410b8016042c1408c928217121c005823f02160a0465a423f80160a04658410b84ae08fc8a5810b0ee61bf412d82818c8218d4117831284b712148bd800b220a326a085c519090a119c06a80fd0e82096c0858dd7073a10bc224844d19b20144055410b8dda146433e867f066e042c58b425b8e121bb428c800b1936329c0e383370216093a12bc00b193a08bc6c6423f847e09e413b8d72847f10cc6c740bd901e17ea005c23f2246095c05e800b047d095e11f80bd0612473c153915504ae448c12c40bd84b602f2084c7690db502f6140823f021234bc6999117021234fc15380b3017e08fc399867f04ae34c414a837906f605cc05e86050e0617fc2fd875b090a165439d923d1a790ce62439136801710d400542a7847e0ce4153825b850208fc0848d2f1a6609c412d829e854f08fc153833985f2042469b42a781de0a9c33f823f0e6609b41bc81091a5e09c45368d32854f0a040848d331a7e34bc23481091a7e023c11f8065018a2d8c36691391a610a0611f81090e6619fc1438a6d06f108fe084823f1a71096624385ca847f08fc08487330cfa096419c8071239e0a0421a83890cfa42d40848d3d08860a9a223c60b092d0a9e084873300ca19f46998d0b2296351c0768479018a1b343b78737054e167c1cb83fd09be15546a044438e660a9c2cf803502b110d624085ca867319f412c81090e660ce41c4d12d055d0ce633e8259216a042469e823f04b2477412d8425021201946a38d331a5e466c23c80ed07461ab40078206854f11fc19c425b8cfa42d40848065090248e42cf83a71a7634cc69e8d2f1a62010c076807b0d621dc437d838922d9096612d843504b6487c11f82a702121ccc6a382571a6634fc69e8d2f011e11d412c918f055d0966076809300ca0962153c25b054e10d68e78256873f36bc6c585cd1b750a9e12d823f243e0fdc31a863d0b76454408486811a8e34fc69785a5054e185c1b3c36716490a9e2d2808f0212495c699425b847e096c2e5823f04b6477408487330cfa34fc6978555021245cc698808f1a6603b403282af1442350212dc23f04b50a06900922b1b15096e0848487055e03bc2428467019e038406a8d331a7e34f413982a6847f042469c823f0e6619f42aa825b0671095e0849236847f0a0412d80e101aa042411f867d0cfe34f46a390b504ae43ca140c25b05010b0e29b8c2c8503042411f8d470502473c16142818212) (q (ReplayFast.packedGroup 6 0x465a3b2c05f212519ee325867a80f7019403d407d80ca01f203cc06500f105be045816e840b01a410240a181120282125c08d049505c6045817082eb022c0ba43ff80d60ffa04ec08901390ff603583fc880301ac200420980d20822105c06904150556033815482a3019c0a8415380ce054a0a7c067029d10be047842e813f022404f424f811a093a126c08d04991a963b786a48ec31dbc3b047538ede1d4a37cc76f0df11b663b786d88ec71dc4917469d8ee21a7239fc7710e7d1c9e393876c8eb71c9c3b247578e4e1d5a3a7c7270e9d1cc639387308eab1d6c3b5472b8eb61d8a162c76905891c6e3b487548d431dcc35046f78ee61caa355c7730ded0b1638d82c480331aac00c46a98d520062352c6a500311a8635080188d3b1a7400c4af7866e064413c836895c301a45704af5820e019c8994af3833a3532536c6610ce528c604990c49443024c8634a178aba42da33cc64b0cf110fe04a843e815f024405740ab812202aa2c6c64d0b190bbe32882ee85e319441784441812a1102222c0950889094e049825284ab024c12a4a15812641f21a2c67f0689133e32784ce8a4f19f429345298cfa14a2295c67d0a55102e039840a810b01b404240a9812202a2056c0910159056603781588b1719342c545938c9a164a2c7c64d0b1d1646326859089ab193c26a44d18c9e1342266c64f0999134e32784d285db194417642f38ca20bca175c65105d50d2e33f834a868f19fc1a343438cfe0d0a296c67d0a591036039840c881f01cc2074a138cc2432a508c651214923861d690a0902b015c84a480f801632d23b3c00b19651d160058cb08e83002c654473780163282399c00b19391cb60058c8c8e4b002c65c472180a2060c381470f88de3f2a383c70704951c262ee868a8b9f03c42e7901c8b4703b42d140a781ea02442cf8177014d1c0e07a86fb8122029a378c08d066e093c387875b0d8a167c002809c8dcb092c384870f0ee61d6c38986c5054602741bd81688dc7097c12e8eb48b3f02340c883370b3e05ba368c0f9011a35e40bb818702de1bbc378876f0ed21cb4386824f002e001c0e28f75015608b422482ed040615dc1ec83c51f811b2e7ca822d2039173e0e38271045a3e54828825d04961c243b987130e4112367bf822d1fb1031607480690386098c02382050e061bec3ad87710da21b1438880c501421234152454d84e63e947a78f291d7e02340c8833700ce041c074825f049a1c2438787730eb61b2c38986f302de05dc07c82a306f606d40cf85cf1f8d14fe13986db0dc63d4c79581910dca3f640788107011601a437f87030eb61b4437386f3018a05542338d8302ee060c0b88eff0a2a14fc0ae8ff11fde15742a647218c1a0a92372c6e10dca1da438082731fb21bfe034822d24263dfa371c2730dc6071c0468069220a1bfc3b7870b04960974376cf49045a3d6a371c1c7011a09cc19b824f0e161dbc37f86e28dd7167479e46e380d209cc88246e1832201a48e246db9e9e3ca408381911f4a0cdc04682731b0605dc0b786f10ed21c3412781c51eea1b4e1168fb48d7f022c35f4543811a024412781c5220e3dd203bc107032203b419b808d04e61b4c0ba816f02ee150c7e3807701ea1b6a03bc19101da019419b8273238a1b843b886b100ca02348af875b0e1e01dc12746db82be1b3c7e245438a82150c21846d380ca1bbc3b786e3238a056c8b08efa8d9f067c2ae81b68d9b15740dc441180e61042364c19f0aa91afe0ba859f8b3e093a34fc55d0d1f067c2a94641a15a154a2cfd1b90de111ce3ad8724886b09f40348191241a10d48824443a3ae1c0a21ac6ff0ede1c821cfc7270e890d9e3b886ea855f4414122913e84b300d41f9424980163292085c00b0216092464982271a6d0926085800b0492042c8e78681055e0d9c19b8435044e08846e384430c3609641cf86810c36067c31a863d231e16c46e991f516490e7e33f8db9073e36ec3038b2888870cdc33e867f1b46373428c8a1504ba355221ac367066e0abc08591cf001610d42398443043e3292221c00b194219f433f8443192d11ce0058259210d10d60058ca119621a0465e861708690d9e08591cf001632741138d8c855f042c11282ae8673066c0714335806e0fca157c00b04463292124cca7044e36f20b6cd29049d042e340810b02da34e469f8d3323ba023c124846901e20ce430b8d371a8e34bc034800b192618f431a822d1a5a16cc6a281c30b320d9c884424982da34fc047810b1a72350412486931a8d09266a0846d1a720abc697806923ba34cc0058c930d0203c42e786c90ee21d1c1248d37045a34b430d8d4503861834884859f0b2a03742fd42499a720abc69980691a82173c36487710e2203c41bd82a90c1a35120b6c10b0d02022c0b68ddb1ae6369c19a8de3234609240cf861701e219042398dbc8c83378c6b9863d0c6a463c2dd8dd7160a16940b58b2488e7002c653822d1aae070c1388069242a4422124c249066b0cd419cc19f22cd0cd66b9808b242237742398dbd1b4e002c653822d1aae070c13880690d0203c48848595066a0a3c66d43359b4e03c46ab8d8f04ba43fc3068de08493377428c8de31b4e18f431a86810c2a16cc6f0860911c105b6045810b001606448ee824902da067c19a8cb11af636bc704806908de) (ReplayFast.packedGroup 6 0x64c236921a999703d477580ab0892155c0c7815f1e32157478d846d0ec633163a38770997b063c0af91d51e3211b42ae8f1a9927071c1378cb9033a03d41c581b5030632f40ad8c9304ba0bec7914cbd81da3bdc58bc04100f51b8e37181c704de458465e8f08921303b4137825d162d1b8e07a819d038e09bc1c581b503061b8c65c80f5121206d40c381830016168c67d868a8dc7071c13786e304ba3bdc65ec5a319731ac4654d13104091b8e07681c704de2c5c1258ef70e161a8c2d14517818a01dc28b80f10dc52d8e2ce86db2329145e07885168dff40e42ce902a8a2f03d403b86ff018a145c8b08e2d0a7e392402d80ab1cce112407a819d071606f45b182fb1c6d2d8e2ab806904de02340c7815d1cfa157473f846d0ec61d1c65484988a2f01dc0628b6300a203d48b0822d010a09bc64e805122c232bc116819d1b8e371428b4c9d838e023478490391e62063c0ae9035082e40ac2ce846b16092d8e11981c704de32745b14c6387320ffa37fc0f1018a01dc37f86e29627097c58946e3838e09bc3718c631c4d1b8e1ad86e3045a3b5412f81c7011a2c4a65ac2951967121407146e3838e09bc3718b6299630f5c22e4c9784de4504125453f838e09bc12e853e8dff031403b86ff192e399a657c05b195b03d40c386fa992f03d41c58c9304ba392402d86fb030e325a654c60d1d01325e657874501ea242434546ff992e01dc062825d1b06061c64e86fe8a2f0c1c1768517194f00cc0ac4ca58066044c17682028dff03d46e38f8b1b8a40e430686ff0d153286570911b15e9327602880f50156112412e819d038e09bc1c5822d1f3a06f42ab860d1937127418c874a992f0314649c1c704de14fe12581c704de14fa648c6a300fd3236351807898fb0e941f84b17838a0104125922700f11b4e02381c5013a46d412540c580ee0314369476585f63ca40ad8af48da73afc074825f06b62c5c7ba87651df605e4022809d0d821a8c3698e4f00f2056c7da82fb1e511d967da835b1d7e2c5c7ba80e904be06741c582fb045a3ca4727803d191a033c2e7815f1f8a31f475f909d0eca06e401a84cb0a0615747e0845f08123f1c2288fc309be2dba646c03d01d2097c0da8c7d82ee2cbe04e86d10d812c5e074825f011a0714589c37f0e0d031603b80c51f6924de1d583a90c91242637f8909053a24da37fc05b0156176c4cb40c585f645847948efb018a393c076815b007e173e03c911115e9145e07a80ab0e12080a0f7c1ef091b1be438540c584de08b47ba8fc904ba0714306824b23261c4c07882a480ef01dc06286fe85ef0cdc2e741cb82f21c820e4c271026303a402382631625031603b8b171ea60bdc76180c51fc6123472c8fd9007a03a4591819b032209c4102820b0026072c0e481c31efe145c0988eff0b3704340ac4131807a03a403d86b10d660d9c36b816f02e2321459781308a2f05dc0bc8c8d1dfd123624680e904e2011c0e18263040a1bf489891a50e220274151817706f6426a062cfe306223cac0458191018a396401e80e904e231f407482710322022c08380c51cb2444c0ad8eff007a2c940e18f7f02be3fbc0e481cb0b2a0c8c6488ff302ee16742cd8feb0da21bbc0b88515142e3fc428b8628992342740dc8765006a2d94281855d081a10c47f884df1fd50316138822d018a3dfa646c10d21392c5e03b81c704e20bdc58b8eaf18c7097c5b1c24b163f1c2c35a8ae0962f071c138853f049e092c19b825f1dbd0bde03b86ff05ee01dc58b8f53163e3962594c1770df52c7e13880ed163e3f8c0c8808b00d2458477f803f1652072c0e481c31efe016c381817716c605847ec8c631fdd31f6591820a98c703d4076921b03362d945b4c32303792d962ae846d1fe12d8e01f81031fc6064413885a30d621acc1b391310dae05c4105812d165f128c314859b1fe52ca68b08eff007e03b41388b25840a2c8e88686b900f52c7e7f181911e56444c0ad8b19a2c23bfa58bc07705ee2c5a38fc24f23261c7a58bcb191ce603b4570910d0d72458458b8f129633071c1388ae10dfa44348c986b9049e0cdc720916101da3bc458bc03f00f51c86081859e85ef01dc17b86ffa0063d5c7e786f184f20cdc0e385cf849e14fe38583198d6a0812188c3110c760c6217bc05101e601dc13882f71fc614fc0cd80f10b9e0dec7ec81bd0dfe155c3828ff30e9e183424e86ed889202aa36dd17f07fd173e7ec82710dfe44c48d78ff285ef01dc13881c715c21bf48c9824f0496097417b83370dd90bde04685ce80ef3d3c7df8fa51f560cdc13c80771d7e097c074824d0e161c34351872315ee0dec7da82f71c9e153601e807a85ef3afc0748fa504be3d3c2a6822d21363dd40bb81c50de101de7df8fa51f560bdc7278f4f00ee3ca40cd8191066e1c8436d81831df51b6e7a78337032201dc794819b0db61c8607a8279036a150c1bd870d0e460da236dc03f1e9e040c0768191066e05dc0b786ef0da31a8c03d42f781223d3c7df81911f4a09e419b8fab01e61b6c0288d830e42021477d8103014e070436882f71f690abe03482ae8e0f09bc38346f184f21bc2589c08922b92c16034910882e709c40b946ad80d61ab22cfc2790b3d1dce04691c28ee303bc24a45a184fa16823b7c67f21751db65978b368ed70224928476984ee))))) (q (q (q (ReplayFast.packedGroup 6 0x1c8611785cf9ce61c84716416980ee05a46998d3b1fb23d4c17d8f2b04523dfc02085ce9a7705a47ec8169049a34cc03b8d3b1fc534f607e8d209a7709f41148f7f038632e49034d39858e0baa69bc417010934ce0b480771cb2332e1178fd882d309340b48ccb00fd34c603781a101c534be01e845100f234b68e3809e9a531aec3a7849a854f0a9c76a4d218336379a0e5ceb503963bda391cea703963baa153c1cb1e1105a61268077054e1b2c07e81690dc3328471b82fb1ccd11d68ad8af482d311d413b838d045e05a484d81770da608ac7c54169833a0e3413b81690da63284370447588ea1c8c6904d1586f20d446854723833a0e3484d8287030e0c1c1a483788e3b09dc0e3808d226911d66508474854f01dc07e8077054e1b2e3658e408e1f0e4c7ad46cb845e3d6a153c24d00ee1b2c15346e184563c8a365c277038e1b84365870d85ee39ca365c2770da61bc436546e184ee071c0bb870f1ce60cdc127870b0e1a456c39186e11a3e426471b470f8de2345223ac22f1e610a9e387824d04ee071c23a8e731c4e0cdc2cf82a7049e040c71b870d1c5a066c39181831a3e06d223ac24d04ee071c23a82f71dbd11d6387824d00ee08bc23a8d290e3911d603b822f0e1e093423a8d298306349680e81c70b3e040c7844d21845e3b5268ac22f20391c3e3878177049a09dc0e3808d00d21c747398e27066e0644048824f0e16464c8ad91d50dc2119c71b833980de0ce238ec24d04ee071c046806900ee01b46c18edf066e0644127870b2326456c8ea86e108ce3a9c0cd909b01c61dfc1c883468e1f05dc23ac07708ea150e06e81b488eb0e4c76a8d831ccd093603b85171c9e150c75f824d050e039c01e80fd071a067438780c300f21aec3a782b90c0a11d2387c0771f4a145c2a18ebf049a393c38780e70da63dd41148fb48e1f05dc07e8d10849b145c72785431d7e039c7d28f4f1f7e34547a78fa50a2e393c2a18ebf01ce00f403b807901fa05dc7df8191066e09e4073806501161ac435d8cc90e3a1d8c3a7824d01361c3c68f82b90c0a11b424e8fc70aae067c0dd4d1f86f62bda387c2890e1d345668a86b100f20014003859e9a2b0cdc13c836719923464009824e8a87150c7da47658bb61a2a2a1cd150a2e393c2a181831df600fc3b286b100f9346e1148f748ecb3d3c0818fa522920d9c68c87651f7d346619b819102dd34560bb854380ee03dc7a78fa50a2e150c7df8d11871a34360ce81b48a87393c8d98f75008203dc13c83370a861c2c351807c9a170b3c1a445178a2e3ed21b7c36f01c534260d28af2891b0714125848d03e134061cc83fc8a2f08bc03bc0770a2e3fea67ec159006a102228bc0770a2e3f6267dc207002e0ffa677c30d060e1922674c4830821338e13885990c1217ca579c2951e2d1b16241840e8a2f01dc28b8f5a89270e94062c483081101de03b8493018a1b147d546d384c21b4a362cfcf1d961b1472f890981ce00f466746c59f9e09dc765822d15e63e140bb826101d61b4a2d1c2bd06751536228809e818b0314138849300ee168c7a98eaf038e097c074824b0e161a8c362854d1c811b161168af31e9205dc36945a3818a09c4034849300ee145c76180e90b46396436289091633022c0c7815f1fde3b0c01e8b19243533862ee8460963306742338b6508da154c7f846c58b46396407486c512130bec79546c5807a173a2d1c0e904e208b45798f7f02ee070c1318047013a1b0436286f90d6a1c5c0f88207054a16f47f940c59e9e03147d2449380ee124c2d18fab1cbe3f3c17d91611e5a3c140ad803f01de09dc48480788b47124c03b85a31cb22c6401f8f5301da0bec795815b0b9d168e07a85a299b7242403d4ca9874a0fb264dc03707dd242665486b08e0300241fe46e58c961a2a2d1c6e5038e09bc24980770a2e39040ce838b036a45840bb8ef105f600fc790815b020224242d186b10d66332436b824f190a04aa372c0c51e9d124e03b86e51f5603cc028900b1f9e09dc7ab806d012206741c58af3037a060c2ab82fb1e0a3cb4081818f1936465438087050156429c3a7844919b6124c303900d052a038c24384852012401466fc4df02a9336e233846f01c60a548064c9b8b3216748068cb520091b9603b86e51f4a0144079822d1fe63dfc0558449038618340788271033a0e2c0de855719351b9628b8f4f038e03c41168f6d1e9218343724cd98066080a589c4bb02591b9612e8c968a7f0e9420845178a7e145c06280770dca033407681c704de33645898ed504be00f412586d10e152c4e07681c704de02341ad838b05f62c4c0ce81c700d23a9c0c7810702be3b8466d833106f1336e046824f0e1a464c8a191d502de11b40bb86cd1dc53366076826f1952335e358807e9953071c65446e58a7e145c0628077033a03b40e3826f0dca335c76a819d038e01a4046838b05f606f4753818f02be3b842ae8ee308da443a66bc1c7033a1b9476a82fb19423a9a372c0ed04de023412f803d0dc9324e02c86fa8dc70cc40b7453f8a2e031403b86e3192645840058f0902b63cc46e2853f1f16067402d8caf01ea1a2c05585dd194a0562669c1d70405333e03d8ccba2062b82649c0f5033a03b4034826f011a0e2c0de81b50306324c17d8ccf00b6332a667c03f02b6058479f855d1e82) (q (ReplayFast.packedGroup 6 0x184a290c5330a41351e045808f093e12ac6a34d678caa19ba6b1c4bf0c3e19ba6afc13d05be1fa26adc13b09a5355e2b7856d00713556277889a9aa3437c25e4d4d895614b26a3c523114d34ee32c866e9a6706bc0d480e29a4b139c3374d21827a0bc268fc29d04cd346e094817e9a2307f41754cdb8a060f742664ccf86b60dfa665cb25110d32f646288d6993b074c12a4c97811e02345974b658ca619ba462c08f011a176446288d3165f15942eb4b258946148a58cc09101ea038a534c68908b91da61d2841308111c8602e80a88e1b339c10683a708c91c2e8d287348dff0e74216c3ff085a01ea378c0430be703b403d41cb8c0e165c2f941698c92075c01c856d040502d6075804908a2028203bc25d038a325a005c077016a002c7d28fd9199639640b481cb01ce458476141cb82d2332c72c91611d8600f40e58f2b05f63f8c13e82291efe070c59241cb999639647a9816922c23b0c01e839301fa01a46cb8d950de21bfc7f18287033a2c640da827f030a3fd40e5868a8dff09f459246f1838608a47bf41699996396477f815b02c23cac7f78f5301fa0e4c0cd81bd0aba3fc40c980ef16ca3bfc01f808b00d20bec7f1827d2435002e00580ef02d11afe0cd838d0379173e327868a8a2f18ac345416980161bc40b4916101d63aba0b4c0770a2e1bc435f85cf033a166c0b446f18d7e3d6c005807702d21bc4072819b071a333a378c00b0d7e1bc435f8e671b0605dc69246bf8a2e09dc0e380771a9a05a417d822f0e1905a60b487690016039428b8077193a02cc072822f072638dc08380eb1c4e060c53486cf0d7d05a63b4800b01ca145c03b870b0dfe399c07286f100a2021420b81688e1702cc5978cbd02061c840ce819f045e1afe13b81c71ce639fc19b824f0d7e1c2c8ad854102a91c861c980e50e42333e69981b48ed3002c28b80b500ee1da40728ccf193b173c1c6819d036a060c378c0eb1da9173e733822b193a46a40c186f10b9d333e11780eb22c2389a662c4d902a91da63b48b2f197a05741178e7c997b08bc71b4b2f845e38b2390c0e5038e1c823b4d0351e1205747984721872606d40bb87208e1f06840ac46d3806a043c0888411054f169c2d58648814f14542aa400b854e145c05a80770016029c77882770e1e1da47b1819d0da51da638782770ed21b4e3698f5a8ed3067c7b5846d0ed2066c790476984ee01a4046819522791b4e07e81b502ee060c1148eaf0da63d22053c0fd02b600fc0b08f5b1e423da41c9819b037a15747b580a705f63d8a053c46d04ee01a404681992435002e03b80b50a2e0a9c00580fd0dfe029a38fc5750c91072e30882b8814f1c7c0538277038e01a404681cb031a067c378904f08da29cc8f6824b22c23b7c11482611f29072e07e8277036a05dc0c186f103951c7e13b81c707261c7c80e47238e46056c0b08f3e8e473bac0af8f18801703f400586ff850e0e340ce8d150369002e00580a78de24072005c0fd0726002c0ce81bd04ee0bec0538eeb007e336a053c18f02b6057c78c855d0e3a11b478d400b84ee071c034800b014e3c4c76f8179039708a468d40a7872603f419b824f2326029c3918d2102ee08a40e540a7811a056c37f8177197a06e2005c00b0076333a005c39301fa002c13b81c700d2029c3788f131bb2056c79c8d21030e1a2c59780aa814f03f404680dd051206f42ab80a71e26414c0b0846f209a1574827819301561d8c2248cc4814f06440b680a7020611bc78e46ff820e056c2cf8f1282d309dc0e386ff203a465419b81690df9123614382b8854f01dc07e851704ee071c03482a7091a39046a38769036a05dc0c18e270da639241148e668ed30e34739871f866e1c7c68f448d8a2e09dc03b822b235234447a48f6d22c23abc0238261091a1da42be859d1eca10547b34d1180ee08bc115851704ee32740bb81831daa1b4c7c54c9da35208ac07e91610de234442e7c2771dbe3e54828804704c212343b4857d0b3a412420a904a854f01dc28b80b50b9e399c03b80b50a2e173c7ad8077016a145c2e78d51193a34ec1534c9d80ee02d428b85cf1aa205dc07e827700a2021464e819b1a4a0a1c1c68d149a4b349428b4d5181fa360c68882a68b9f173c6a6c22f1c81173e1c980fd038e01a41178e2d1a8e06d40de81770b9e0bec71b818f02ba39f42ae8e7f08da1c726a3c18d033a067c7398d4d1cfd346e76f86d31f29072e2cf81cb02061b4c74d4b2f8bb60ae21d7c3b1075e192228bc5171c9e03bc7da85171c9e01dc05a8f4f00ca351c77d91611d7e0e4c07e8d51033a06d40bb8d1b007a09845974d51a2c23afc1c980fd1f7e346c0c88279038a1b4c0b6817708da06d40cf8fc69a9b11b40b64d4781fa01947a7810302b605847da8f291f8a0e4c0cd8d21037a05dc2ae8fc7032611b46a282fb1f7d35160468279224d34fe1ab82ea82db023413c833702d905a68c9824e816b05a405a8d3f01de39626a0d103040d34fe03b8ccb016b05a407780b48dc324dc1f646cb87221a2a126c1870d1502d603b86cb049a01dc37080b494d306745344ca18312360a370c6e1045e0a1c1c6819d1942345484d4ca199423cc269dc38d033a34ce1438d1485ef3c7c2af40b5849a05a405a807705ee071c38642f7845e40740e380b505ed0a9e80e81c7054d) (ReplayFast.packedGroup 6 0x35dc3f646758cc219d28cac507099a18e486551918cc244128c7c34f068504be25d812ea31710b4104518985920d3c1a251858902460614785fc8d5b10b4356517fa072411c2e68fde8f1f0ef46f9478b8f421e2c275878ea2fb1994206517b8a82073a8b9c5e90bca2eba8b8cc21077a2fba8b6c5bd0b862eca5d3cbad17562e9a579c06d01e62bca8b5c053037d26864d089a5077a268a8b3c4ab0a4d458e324893722bf15cc01c515d8736112c2174a3183b228c26ebc04f0afa0f122fdc03f1bad17e62fc80e10bf5423613980f10c1a42328adc05d0df5455e0458107031e44928aac4ed09e213cc60951538cae19b283cc5a520f1454625184bca29b149c106514ba14a1e7a8a3c19709be05428a2cd9307d9450614e8384a27f08a42c6513d8c86134a89dc3e30fd2134a89cc263014144de2ec8f6aa26b070c1025133838e2c12896c1e905c544a613b91948e271aac3895127859e0d1288fc62105bd003639c9183214e461c0068150a13b15ac2c645b98ca242722dac5b90c6e16d288ec6550d2944461af90dca20f036c0159106a21f0e74217510981ae03240de51078bb61102216c017000e10b2882c327219d43ee2ec858aa1ef010c03c83c521e71bdc35950e98ac615fa86fc65d0d31431e385809ea18b482c1524e8380e601bc0368e831c76136c73c50bb8bfe16e2859c65b0bd21a52858c1bd06aa06da852c327029142861a7868aa13b0d5c345509980e201bc1638316a12b01cc03890938ad616da847c6b70e7247fc1fe508784e22c12356c6ad040d41fe4f384ef13e541f60e1907984fe081a829c4950da31b443a5505180a203cc042504f88d2112c21783c323be1d0a826c4850815412e06f80cf0379412606780cd0c05377622b8773874e10fa379c33704be1bcc0b7800500263772379c6f3228647b43618773000e0272815c6fb203b0d44345500b8a3205d26eec26f1bb940260c7810702a94016033819714e5400e1da86489ff701841f783f3099610827fac4250a51332e1a68cca9fe710942e84fef9fde3fcc47a812513b53fce08f812912bd3fbe48b89b502422a927ecc06f22c53f2604d81809f8f19fc1a6868a9f8b170c8764fc18a0e43827dfc5650afd3eae2e18f9d8b023e5630e866c9f1706746ec4f859ed2188c2e84f758caa19aa7b6c05901553dae2b5858a910f16342c58063110d3da6299851c9ecf178c7b2c5690ba13d8e1e783e10071096600f82589ebf01740574d419a8201ea7adcfdf1db6097c7ff4f5782423c6a760c2631d813d3e04a85289d4b11342258ea49e9319848674f41873a449279fc5d90d153cf60f48c849e7314cc7af4f318bc21a5a796c5db1e453cae28184cc885304640c54427884e10a48924f23812a02442304f218aca160278ec4f51ac51f7621585d08f4f13dc765477d812a3bc23bcc7790f4e1df4094878a8f4f048408f87dc8ef31de43d181250f4d3c6e25084ed097d3c5e122842b1efd3c4e2b282450856175a77dc125097d3bc6255852a9dd712a483c4ee3891e21ca770c03d0dff11c437f482f8ca220ba19ec2bd06793b7e01e8079238e1daa430c86509ea2182765c4a3097d3afe7858f5d02f23b5a740d1fb1cfb44440a74e7380ba02aa733c5ed21e1397e122833a9c9f076c0ee86489c9319240ee83489c8309f40cc91869c5b03f470cc19d01c5384e07e8e09833e038a703c485081d380e14190b89c0301540424dfd8b862ec25d5c5c10b7e2eaa6fcc5e9177137ce2b285829bdb11342258e969bd30a741be4de79d3a057c74340778b9a01da6f1c03d089a027a6eec25f1bb9378602f81469bbb02748da91bc9bb7063c083816e991b32343604b13809a2c4a6ecc093051a038a6ebc0ed00f1375608081071d111a8635086b29987019c6614dc784be071c8de4dc380c600e26dec1c504c246f26ddc5711b7319943244db5819e03342ff424b84de071412e824a9b5f11e42cb83fe9b5b182c1544d9788fa365a6d3c2c706ae0bb26d1c5d306b6367e11e83429b3b187434a4d9981ee02aa665c36b068d237625084e9097d235e2b185808293198c86741458292007c0a247ab8bca1a5a0bfc17f0f561486045808902f905fe0bf88dd0a4222d633190ca914f0edc25e47e98c86162a290c7e9114e022c04788d70a4222d246bc17f11ba1fa4453808b011e141466548d389564382462c5470881203625584cc8fd32314045808d06ae0d443f483411019231633e817f11ba192c46988d7118a1a2a6cbc3ad08153656196909087eb176430d43eb87d6008c1fa4d478c7a1a2a44dc05d08ae221e1d383ec82ff05fc44d88871ace139c6a384ce9b2712ac267489b8caa226c3374d8f85920d226c6c4ab09a5347e044808d1a3d35ee15986149abf0f7426a4d558caa349265ec0fd0abe067c78f4b2583ee00e244dc4eb113520be1a9868a8a470b1c177433f87c616420bfc33f114e0464045808f01122c94291817f110e189c6af87aa867f0cfc4698cbc867f35ec6aa88b50232022c044817f0f560cfc406882f21ba362e297852691a7023c04688d29b0f139c2af4d7f8b8619b26bdc119093e12ac443889b1af313ac25f48d391a635de2f285d4905f0d6c33e8351068a18cc345433f8116023419f835f036220ba6aacd551acd35ce15d82de9adb15bc01c4d698d12))) (q (ReplayFast.packedGroup 6 0xef4597845304c21e3a971c3511d514b8627390d6a0070ecc8014a35946a298c1de84c10942293a96fd09d0b6a087430c52dd893e149a5f1cbe925722f8a5edd2db02523c7417181e917b54b6e6c3866ea5b315a42f685d0a5af12046b441ef83de2cba96ac5e11af507be1de910b04f6114c3c7809b013207140f78dbca5a31094757d2bd22151eb63d687e51d5e4b42969c5270c621a2a968c35124c127ce95289f2a59f120407152cd869a0b3c1b58344a59719948cd51c5a38a0952964c09b04d14ade29383b3256d1eb601980350f5928365068ad315320ef4963c09b08a54b1602d80a8a5574aac5fe52c3842e16da960c1e10b254afe09492aca57b178430952bb8bda442a95cca1309ce46ba95bc441256b120430951d7a3ae1642959d24708814ac62598526a55f13ac4f352ada3561302955c4e709de157c60752a989ce22d2953c4a1077a12f2952c4f51acd4a8e33f82cf1b754a8629b855aa53f0eb423e8440a53b12043014b43a35a2d0a94dc2950c2d4a660428234a52f025483884cd099e0e9c94ac13500714a4e265818aa523150428e528f8b862a32946c65d0a821a62945c53321b949f604a927d00714a2627d8944a50f120430c52858b862eda93ec3a724f94a0e1f28d5aa5030c8c188527f851e186293ec14109a549ee070820ca4f3046453352778a822ada93ac4eb09ea30d2939c119097d49c64be926f8caa49b627c866ea4b700ac92d526b852e0e12934c4ef17f1499e11e8b2ea4cb13ac61a52638c4e0b7291fcadf247e2b3a930c1470315497e10b85b4a4bb00d40118146a4b7036c1065259876a083292bc4a1186149560948a66a48f0ed492351c585064712907c1dd241d494e2758b8ea4a313ac61c524f86b61a5a926c3d91ed5492e2f490eaa49314c42ad5247874e162a922c4eb13d1490e9178c68a48348bc633523f9f0a2b1291bc56b246d48ee28e8541187148e62b185bd0afd48de33085b0a46b182c7884a01940204a46114bb18bca17b45d852338bca17b460f52318a6614dc5fa51b989ee46e2917c4a31ed148b607891f2a4570a346994d79894235e2914c35f0d2d489e06e81bca44713bc69d522186be2c3a90fc5e5223948661af8b20a42b074c2c85213a2e62ed2908c5090abd3c760948f1ca41f074c2c6520d89d634ea905cd77190548262748b8ea40f0f6c2325201a35a2ada8ffcf071e221a4c78651f9898612f409484a113d147d61ec841ca3e3189416f51e38bd243c28f0c3e708c947760f082e2a3b704a416f51d78ac2175a8e8c4e9189d473e09482e2a39b195c33751c789d22a0a8e2c28f0c29470e27a84e9172546e6274893ea36b142c86551b189de25628d7c4bf2357189c16f51a3851e17fa8d0c4f5151d467e27a84f7123d414e07790528de709cc379502b8cfe40aa6a2c1911a8905b60c8816c994b04346524707811a1c1a097c04d025d454e2df9152a11f03bc847504f8736413a6d6c0f11b5939060348e40839711e40e546d3890a1b4a0b9c0ed02e52bce0488af28d7f03f435f5139808e44e27c2c5e51f09402e0c9900a998b065c6624dfd8b7e37f22a6c0eb0a9938b61438e2ca32f176c30d4d2f81d634ba8aec46922b9463e0cd81589f5716f446b476b81ce1daa50ac2c9231d220e1458a148f7b220c044808d04d21ef2441c7bd03d2220a757c8bb0fca02aa05dc05b040502c6058808b0112023c05d8eae9ea7074c7a8c255051e0a0c30c4f4799ce110425583a709a502ee05d80b110cd2326117861890cf0224046808b1d551f9601080230f5b0954070844081771f943d68a310176219c2248f4701c20a3c22083ad11913d1e51888670892095401b8441090211f4464c08f011a16d4756817e8f9b169435640b18fca02c407a88670116023c0468f53089202ac0108a3104aa0a0c22480ab00a2016c11a40b18fca1eb4058886708921f34067884f99ce11041d985268f9b02ec43384491ce602ac010802300a2016c464844101c211f412a884f0f993ac63448ea98a4e191c1a4484f90ce022c04685d91d523d1c20e884f03d23eaa754c08f0112114a05dc089011a02ea471c08b011a0d02464c02300b2363422248bb819a033c12a87c9806e1102058c7ad0fca022404680b10177238c3e485d9233a2322058c0b10176022c047808d1ea502ee05887e50f5a22ec51880bb019a09540e982b50116023c0448eaf01e608d205dc7e5016202ec044808f01163aba71ec487051e038a05dca3110ce1124055802100a2016c12a8283046902c63f2886708921a240588011000602ec045808f0112023423f8441006e008c1da83ad1d523aac7a880ab01e638f403d86b122560ffc756c5690bad3aa604580891462472c12a80cd051a0a3c05583451d623ab4754863b0b4a16ec0bf48bb90ce11243e6c7cd0bbe023c044808d04d2114c2eb81e1076e15842c7483189061da23d6c7e5233e022c41888670112123c45d81b102fa1eb27d5c3bd0f79347e0f48faa906320c48cf8d1f0f9120c68cf8830919b0ef4229486d82320b8a435c5030abd219e047808d10ce17642ee886b1aee21b2433d19710ce176c46688c9233f023c0468d76a32f465c0468089233b07a4134519b859e0c4a8ccc1251e35465e64b87c88fdb197434a47e5a32e1fcc2ec87ed192e1f928cbc08f011a) (q (ReplayFast.packedGroup 6 0x4bcc3de44a5a53e109451e865525b22dfa0f7c53b0bb627cc04c8a09152226c404d85d9154a2aa42ed8a91253e109488585e10bda114c55383b725d5026629d85db0bb210944f9809903de27e44db89a9248a27520f7c5db0bb207bc5068129225a04a451a41ef97ca2b4c2538a628133109404c84a525ca14ec2ec85db13e61f1c0f780992616109495747c7894a07bc25380988be31cac39d44a7813604a40c044a5813207bc29d85db13e612942ec85db13a607a4171812511e112960f780990a76176c2ec930d0252109496c8be30caa2f6a04cc0990a761a242128b2f016308f475440998a76176c4f981ef013217644d28129220a4ae45324099816210945038a0b01324b644d34099877a0cc4212812908a602641de910b165e17c42f687c70f1e13040f38dbd094a129c8c64325859e332c1b58663064a28c41894a0b8bb64aec5194a078bb24b6453049cb856618620f7c1ef0a76176c16791070d1221047548345090222ec1bb8dd883df272c29d85db13e614ec21283310bb2176c4ce8a0b03de281a51fc5370d2927ce3d68eb0939714ec2ed85d9084a272c212853b13e610947b249f38bb617642f689cb952e4b9456848418bb64a7c92f453ba56e4ac404a89cb0a7621044f991c71391210629d89cb084a499c4ef8eaf13b514ee29d89cb1081223629b8bfc9083025495b92b113e610ec420888d02ee186c8d98b2508c922362c9858d07ce35b2440c3430c320d6c86d453b939614ec852855f09ce10948f38d671d5e306a29dd0a50a751ef651e92bb147d14ee21292b7139614ec3de842511022cf453b8425111a4aaa59ecd6714ef4c5c5a04a1d85660e52446c88d03d2442c6f985e1076e4c7430c488da61e2cf2440ca3d14822efc50e47bd884a4adc4e5853b262e29da29dcf1d111a14ec9558c248a77223496084e702ee1ef429d8c1b03d237cc1db931b170914ee32a866d25b218141bf838506c20d8c14b829b0c321784885911d1102302c2e2853b0ec2461a960ca45147613bc51c488d8892181444691e79ace3092446d1e70f7a359c60d888d18262cbc885855b048217bc29e869323e60a6c1c051e79ace291278ecaa9154a2a8c556910b1e3a474e2778a9e9e3b17842ad8693139f436c30c49cba56e273c04a92b113e63c744e551b5a3a6186a4e5d2b7139e025495889f3236a272a564c61323ce186a4e5d2b7139e471c04a92b113e62b244e88d6709ea272a78ecf1d0abd471e1a892b108724b8c29386430c8e1dbc1a28591051a0f9c981825493e719fc1ec89f3227f162c2c983510c8a1dba564d2b71592157c4e78177012a19fc95889f31e3b143c30d85270c72190c89f90ce9aa3199418b4ac9959219fc95b8f1d012a4ac44e7817713e635448da8ba49aa304a433f92b7012a4ac40bb89f31aa24aa48e34d51a38635428dac6632369471e0948d51a5ba12fa564c67f256e3c7404a92b1139e05dc4f9864d087610946a88acf15961f8496c8ac9213a284c3308f6b09ce0edc1f384bd0072127c0eb4d51a38e4be40bb8439084a184c30d85e1051217443018623213a46cc6a851f5897e130c31383b725820b8278ed1f50252025433f92b72562273c0bb89f31e3a358c98fc4eb171147d604a867f256e4ac44e7817713e64a9454349f387b211942c58d830c8a47d403989f2964b0f9c592531b88ca360c21152e78ad629ee33292c293e719341ec84650b16164c321863700b605a24e7ca7b13e64b9c933842526163abc5019211139d4c5e7e386310a4d4b9e4f98a7b256e19fc98b931b25ce0d443728527189e4c5463c52e7936e26a450181e925ce0edc8cb931d88ca0a5c04b826aa63719fc64089f906a21b9298bc9f314f64b4498b5319959e46b455d48ef824a23ba98bc67f26160d443728527188a31bc98ac6470cba14dc989c34526230d6c34c530ba14a27ea4f9ca7b256e10e44f992d326154c3e1599196a6174ac4985930ea60f4b8c2938647260d4c3e95289f493e729ec95b89f325a735542af52678cfe4b4a4f9c439084a27cc987926725c54c3e6b384eb09ea27924f9d2b113e64c2e97185270c8e0d44983c345051a095401093038052028c7c552d386a24b4a97dc2b50c31498607b86188147028c9304a7ba56e29ec97d9303260e4c2c986c1e9239d4c2e8528a6ea61331e446e8c4ea60f429464053059462466a981c1291e3a358c27384eb0abe30e297fc465012e060297dd2b714f64bec2128eaf25fe4b348528b60a5ff0b3c21292ff02520b8c16f86250bae08f412e837d26030d6c1a552ffa14a299297dd2b714f604a497d92fd85c60b7c3138621098215f433652fba56e29ec882c129220a49966c38d62a20b04a478e92651ac529ee8828a7aa5f3429456e4a7ba32e0a5c1c292cd14f5095e15a8256a20b10947579104a5ef13ac5585105884a4b64568866525ee441456b52f78cce195496d8ad7254a2b1a97ac50921954bc61db92d597062f0632a866f09ce106a5dfd2d522152dfe5df809b08a64bc41db866f09ce106c5bf4bbf977e2f0488592f38bc2497a978c1e925df442c13592ed8bc20a5c30c52eb95024ba630c85b5044a1072922c1e9077a491450192e78b06188c2b184bd13fa139c50952458b06188c92284bca55f4b9c97292af1acd4b9e4e981e9225a359c25d8df2a5cb) (ReplayFast.packedGroup 6 0xd4416789b786920d1414682548423109404c899f04223abc4ee81ef136e270e597823d22160b3c2f08a1e936f2afc563906f156508467578099136e08424e0c1b124f926de4cf8445006e0e9c1d9802324b626dc83f9296936f267c22280370766008c01a925b24f9267e32785db1f8d22061a88255136d0846757821116791db622283a70a770ecc88244b98c4e3da2108c4b901323abc50d899f13ba14ec92d90b50eda0f941d3845707ae458c106848122a6084459a476d8caa109485a89c10aca42d421292d90ba217843b692e921b22d223b6c76d0cdd14ee92d864f012a10948858b2f0bc208f48a98881250644141db845707ae458c6f981e90a7628a2440c351110127062b292d916ae2ccc1eb841d0ba217842da82250c31267e2b2809913ba1094597823d139e270c4e0899f16863da40f48b4f8c4e342a25cc0991d5e12e44eec5db0c9e27cc4ee44b98132286c75784b9173e0d442128d87169e2d5429990dd06b63da43118f65068d361e2ed83e318a719548d94b9f83de271225cceaf1436361c04c910709720f5c5cf92891acd12e685a84251f2e314c25c9104a20f19541a885db07c64634923820d220e1204440c647110146ce3f491069b0f07bc6c3518da48e49ec50642198c7208642dd516386a24a4c94b453b8cfe00cc16a853aa20f34942664f65847a175a50dceaf14362cf622283a70766441404c4a1f9ad20d2250dc1771d5e277404c8f651d5e109488585e10aca175c11e8177216a273c50f8b43167a0edc1eb8a1b0b052cf62ed8b3d08c92d0e212849f220e3da41ad8b42967b134c02c92610df5287e2ed8a1f03d237cc1db8f7b1665273e212910b0bc215942eb823d167a273a88fc35b068d441e323834aa20b133483fc4d309ce0464758501d9b0611927b2ceaf1eca3e66222803719ce038412a848109493e5e32a866f09ce13bc20d8b8a8973127c25c4f7b88ca360c20e4f65813205dc4ee90b5084a07bc7b283d717813d965cf8b9720de2e2a4eec5db13ba35b606f8d6c9a170b8468585829e3b12ac2668d93074e01841f74eb98ade07dc2c64eb1a23e19ba757d16701313aa61db8df2842308442da4a1b83d2286a6c3d07f1acd35ce02c84649adb033c0da4d0b876e04642694c5d89ce13325f1d2d918e9210608c8d728a7719948b140b180be134a04cc09903de2f8c2ed80990a7602c44208c171552309404c8a4103d242d416e862525e2160a605c5d9248d2f8e0588841013211141da83b317c62e046124be3908202c404c8445074e42d496a484197c6210404c85db0a752f962ec861297c702644208bdb888a2efe1d983b51703192c33f82cf0cc61922506ca0d04a92b4e2288eb8908302640f78840952f1764923844490832a5c04c80b115a62e042128ce70902442c2f68c211082184a569c09901622a5c5698b818bb64b42569d0b5084a339c2228481074e4b6492f8bc117012a5e54b80b125a6306a54bc0b101322a5c2128ad31812304c5bfd06f18012c96167834a95a72c9421290b515a615942eb910b047a17845bf8d6709ce2df430c85b5044a10825bfc5e10a66437459ec35b1ad20d1a592cc0312b7359c27d895a95a7454c60686550cde13bc5fd4a978162306c605865524d219ba53bc4a91801298e32b8659188d29862ed8612947b128c51ac4a1186507be2ec81ee9467359c640427b83d23e647cb8f7b0b0a09ec6d781cb0eaa1cea505cbdd245e2f5a058c0990162176c2228ce701c200dc12a86891a1502c604c853b013202c45058a3309464b4c56e855f09ce3bec4cc4a33a4e231a2505c0b10132282a506c56f2429282e21289f9094648bc91d4a07a57a1a524fccc69254a315a058c0b1013214ee33f853a93e719fc80e40b18162026495a89dda4b60254106870d004603d4656902b0df618cc1a4922b068902c604c81ef016126ce11e8348934b17b4346c65b0d2912e628e85411869129e10b92ca816302c404c8425136612e425189dd134a15948858b2f047a48bc28e89f70d1a0d44253862893bb128c32a89dd0aca4bf44f98d6693bb49d46b344b9a16a109425c89a5221617842f6925f18c912e632a89dd0aca4bf46b384b913e718a425d82db1be527769528c52936727744d9922f159d26ce2518655245e26cc56383510aca175c31489df847a129a4eecabd254a2b124dbcd15056d26c60928d62816302640f780b1013219fc4d8853b025210944db8c690946490c63c8d87097d26de0948425136e499489689d394aa48bc52d49b7a4ca26a24d8c4251582128c93b851c935331749178c6c816302c409484250c2617844d3d1f10ba12696637922f18bd14ee32592b5041a1c3429d868a91e318ac31785b08f7b46d494e453b804632b2253c2bb069102c62128eaf016112966b48d0a8163026421280b103df491c95a820c81632afc251851d0a822aca04cc0990a76176c2ec868913e607bc2528bc313be290404d8c1703d202c413444a58a76176c4f98099094a17644ed84252216129c2f689dc894f17644ed842511e2442a252c4a503de14ec04c85d9084a129c3de81e90f8e176c8528bc68f7b1764212910b0f7a23c62f08840894f429460d44a583de026429d85db0bb2129425347c781364bba252c4a5253e109432a866d0b7e2dfa253c5d90bb6129494f84252216)))) (q (q (ReplayFast.packedGroup 6 0x2e8c4be8bc30bca447429b8d6717a313ec4b44bc3a44630c24bec97d178313ec6b34bbfa06e409c2278ed8974714cc1a890dd06b62e8a5d4c665042e15ac2d94ba3a20a191c1a24ba189ce13525cfc42b25b12e3e2ec913e967f1dbc15d82dc9417176437247ad967e1eb45058c590bca30a432e8b81a49e1a425aac58b0c8615bc2b6929509a51eb65aa83e3167e282c1a88b8107c61eb25aacb3f14162d441a88b55170317945ab8bcb16e715043f64b578bca10ac83d89f504312d565ef842b129230ea5a8c5dd227d26a62158d77047a26a41a147ad97be10ac3d64b438a82447259fcc571872290632e854105861a62505c351141629041ee8b94966b174c1678d9e948319fc2ec86e518a6316a505c16921860d44520867f0bb21b94505842b17c22b4c1ee8b7295a719542ec91b2941719fc2ec86e5141629ec5f14a0b94160f7453d92d9174129ee16785d90ede4272531c5b70b66293e2428408941717645054a418cfe0d442ec86e518f2282c1ee8ba294171fa4882416986a202540b4847f0aa227e606e81a5056d05a616c816893a7177492642c386b61a420b4c9d3058605a230fc5331ed2188c30f85d70d3227d611e911e91030d4444042c3a2ce0b3c1a8864d0cfe109434585dd19ce1114070803707660ed412a92a30c920d0c329835b25b21a6429982c293a709ec4e9816893ab150434a4881943e22024e9c42522ce1eb4212869113530d6c10c47ad8c9a316496c8c730ad619fc16786650c9230ec24f92908d230b3c25cc351068910a62ee83e31ed508662f285d10c3a1a5a0b4c27b043205a425c84290d224a948528a628d23296c4fa930d18d910a66118a41182e10a41928fc5184910a68a08b3e8147025423e929f0146038a170c2e104d2025c21444b9843212e44ea89d30f5a0ecc293827b02d208642128b430d2226a41de8a0a93a708641a889d3256210e498349d3884a09ec10c84b913aa293c4e9922f13f245041928b508d2305a410c842513a642d421289a903d2160c348856114f5293e1a88b430a4e4c5462649d596aa0d44293931517f9270e1ad91ac897309ec0b4821918da12e463c89c3177e1eb24e1ca5b03d210944e18c7713aa3eac63849d58cc24b8c21c85271462468c32185b282d3293c0b483b7043209ec2128ad313aa296c4fa92c717b92b4e5278169076e08641ec8ad3170648241db91f895a7303c95f89f4949f05a41d382190f5a280632685dd13e51eb622287ad25c522360f0858e82d32cd410c827b02d222344eac9fd1402275409488dd0302293c04d8bd093ab123c4ea4a01940227f6611848f178527a627492a0911b05a413d8219166a22342ee8a011ed627f446e92ff13d127f609489fd15a642ca531ca0302524c22500ca0111ba3132446c5dd18463dac60e888d216505a65318b350432025460789f5025205a494f8ba30836139c25f84a1187105a62ee92b116ae31e42ee88b90c9a19fc167866308ca162c2c9805b0c8605a25abc12924a247d25aac425180a41bc5fe4b498ad6163a59ac21914c62b0697187ad0bba471a531c27b0432298c5608b4919ce120485a842516862cd492192370d212cd6612923716692d2653185dd084a3dac5a18691966a48bc3484b35980a2cd460e4b43a482308a560cac114c508668b38218967b332c1b5930495a714dc4f44ac784c60b8a25ccc771f8a31b210cc27b084a08644e184b918ce29562478bd689732b4c7b484a9091e2f4210cc4b907ae0edc13d8219158e10945d18b991ed2188c2548c41149e07a42c144b984f608645638a6314aa134c25c8c691f822e6225cc119084a12e47e084251ed212a45c744b994de32040f484b905c1295613d8425095a083407080cf09022cf46338c6914aa30bc29b832505722d4414e90170c0e405259ec49f1ed12b1e56383e316670e9c2224ac7a16a10945318ac719ce12045998c6718d248dc3484a3f8cb617a451f4b3395a641bc5999237188e2cd629990b29667123c5f84ad39ed212a46264ac794c617745638c671ed61a46630865b0bd21a4434a4ac7958e134c08c842523563da2563c5dd0fd1298e21289c398ae30e44a4c4a9252114ee5da85c31751086629d8ac1074e111410c89491acd086656083a7088a0f5c1f2820d0902496c85a809520e2270c10c8a630cdd2b0685a8d671782270a514c58b143f19142b789b68a7709ec63b853b14b6347c63649c18cb219b2440c3e30edb17742c5453b8eda0f8c2ee8465110214ec106488187c6177432780cf11020cfc32191049103016c815427b812a0264757925b110209ec0f78eaf1596109450f8ac084f73abc4e08445004600dc0f78c0b040628a4673844507660ed4563803701c20954067802301560e9c1cb8481216a2e046348a6f19022fc40f4827b0a662b4a563cb8118f12afe2998698945327047578b3c943f41bc55b49c181323abc4e0494989ce13ec870894893bb19bc4e1c4ef171d07be757809903de2f6c4e0d25b0c9e176c4f992b5041a00dc01a8023076649f20f7c099012a3abc92d81ef1103270c673844501c2037c01b803500460ecc4e0888124f9270e4cf89dc8ae719942b9864883df07bc21289c29437016407b86fa842315042998c3c83df0844757842503de317c637906f1889084675782111f3108663218218939f) (q (ReplayFast.packedGroup 6 0x25f40ea8bd9115e123c4ad8c6a92fb2b346dc8a93091e2b0c2ec8a07155d1f86500897d18e21f840ea8be11182256c1a882c9135231ea3f0cc71159a0d446dc87e09d5f28c43318321233525f65008c7102d225f40ea8eaf178e223c2158f8512b6309a757c97d0a663da42ad497d82d225f26dcc3511a230b24688495b86a20b2441e895a9a230cb4688497d86a225f25aac351059217745aa4d1f8dae1cd25e5c54121012e3e09c820105e12d5e0a38c6c940f197429b8a06959b0b6416a4ac193ba301a554cc6d00ba062a550cf630b150b5685282d495330ebc2db4a9188563d9a514c29d0c1d287e0108033171d0f861f0858e92fb0b3c33189b7006e25f216bc12505bd0b560b48a0103aa0b5416b8a1f153a2b3c2478ade943f287c0b481d514020b5416b8a910a5e28a427a855a952b033c2a94a299552487c5554a1f82d20b5c51447e58bca1a5230ed2510cdd0b5e16b861d140205a40ea82d515220d4429782cf068a0d6c3f2848f17e2179434d47e5a35a314230ec2d702d228040ea82d518f631e41a88a910a5e187216ac3510bb20b5454887e50c8e14ac6058a0d88fe11023f2c349068a0a3450642d783aa28040b48a910a5e0d4486e835b068e0d1432382bb0a561f946dc42d5943e176487d8b5507c20f3c32382d505ae428c220852a95232b0429441d583aa2a445628169154248345574a9182d207545488aad14022a7456784a315ba2a648404a91940207540b48a9506a22b3454884f5059e0d440b48a0103aa347c548c9dd15212b369528aa8952b05a4514caa3241a2ac23f0cacb0fc22a543f18b57159a256e2ec8b5514520b5416b8f6283ab28040ea895b17b2316c0b48c09179613a46194bcb98d20d4433f82cf14aa319460b849f097a0edc89b848f18d5256e4ad8bcb1d5e128c7b28f6989d22f54215922e9ecb2f8410890809d5f474463c4bcb9d5e256a5bfd15118f22fc4225924292b705a46098c25178e10ac5bf41d583aa2f2c952895a9b3f088420f4c2983a62dc24adc16912b62f2a4d8c4f913612f2e0b48c03241a30a20eaca0118e207546cf8bca9d5f0b3c68f4d9f859e13d468f4c7786a231da5e5c2cf1b3e0d445e5842b069208f42eb86251d5d3cfe2ec909c9d5f0d444db80211b730b7c6d1c11918d92f2e6b384eb1795367e9288d669b0f17642c941d583aa0d441678c0d8caa14cc989487d86b60d120eac169177a05a4607842b10fe21f41a88b5725b2304460685d9226e42741f083cf03a935de8a186a89a3f0d4425184bf023231de4db802118d931c65008c7098e704944a64c7182d20b3c1a88a1f0ede26dc010803707da163a636c18b01ea02aa630c5d916a92836506825518a7008401b83ec982f19342b58db897b707fc2c941d583aa2f6a5f6cbed129930162ee80a523c12fb627b8ba4971f051c60b4b77984a399c6104a87950e46845404a7b85f229ea4fcc0d113f129fe21c845c804b00945f6497d806612d44be4a7b80e228c45e48342910300a40ef825101c5213642691c317be259c8aa8c00909b2df498f8ba4909331845ed483d805e26da0fcc159062105a64408a7b07d20f741ea83e306a205a4164813d17860bc40fc8bdb107a215c4268849085641bc422416991020f8c1ee867f06a229ec5b7816914fd29ee25591670a5611fc53d4b55936e483c1a44b51958a13bc5574b3f8ad2178c2e94a998a622aea440c35116aa2202505c47f0aa522061a88b5111020b2409e82ed09a62f0c178832b095a12bc884908491032d448ca8b5102d219fc1a88a0b110229fe5c78a7f167e2a62542c5370a662aba53fca7f15062ddc5424b8f957a2ac454a917b15952d460b48c53027a2e3c5a88c0518cf24546b34c6181b2095248acc61122a13cc5584c6189f613bc4894c5389aa144426984af095a190c1a88bc316a22e3c0b4858f18a6421403680730839314e6aa8c04983b2ae483b891c982f0d445da819d0689301656e8ac5153a10ac91f4bed868a0d1c0498bc897d724342788a5297c726042788c3297bf13ec277893e97bb031c06881bc97b70d445e489b697af250c2798b8897930b5416b8038978702440c54bb5831603d40de4ba3804202aa5bbc42b20dd2dc6141825496b307fc2c74a5b98ee296c6f48b5896df193479f416986a205a45aac4ab0efa459c295847f13f2154a53dc3e314db0e9c22049dd8856187a4bec64d0cfe0b542b786488f5b10ac7c2416982d20f741f187ad12fa27745368a7b16aa0f742478b9a96ab0f741f18b7094f714cc1a8861f085618741ee83e316ed29b61a8867f14162e74299861f134a10ac53d8bee93bb25f40b483dd0f5a27741ee8a6d167f123c5da4a6d87ba0f8c5ba49dd86a219fc5058bb692fb05a41ee83e30f5a25f44ee9223170d29562b485ed1b4643c24eec3510c3e10ac6b384ef16dd25f632a89dc82d329b44be87ad167e05a45aa8a550bca2e8c3f6c5370fd92e8e2478bc896ab2e8c618416982d2177423180a5214a02444578b54967f0d4433f9137141631946348b358ad217b459a8e6694db25f43d6816915a614cc1a890c314da187c4d2842b167e18762f286950d36187459ac35b16692cfe5f6856b0b1e078459f4a6d978614cc859848f16ea2fc45368bea978731345d1c2c323592b4e1a8864d0cfe3cfa4bec7ad15a6) (ReplayFast.packedGroup 6 0x27740f7867f0bb616e45e6897d18562cc46004c2b979a0d4448a4bcd812e0d4452c8ac503d20d2411e82689663176c25e83b71a2127762ed809906a22cc401489b68c1f0d444ee8b9916aa25f4307891518a1183e2f28b7314a6183c5a64b5586a230cc635865d0bca1a5c1ad8343047a287a307cb55097a15f43074b9986a20d141a4828d10f127766008c270cba277460485410fc907be2ed846103de11fc3864b3186a2499c1a28349035e151c2a48dd893bb02641a88345069208f414689dd0a9240aa53bc5e516e5291e8a787489467198497a487986ee2772372c6e50cc61454325835110f11b9604c81b10dc9282e06785548dcb19fc1a880990dca198c348835b06ea0ddc4ee8a0b146630bc32e86990a5e48445cc4a339466291c52b85e522310b1616286a8946737a4618865d0d3214bc9088b9a9417432c2848b3093bb0d4441e8099136e06bc01480e30872151c294497d894629da30fc5bd0bc6183a0b4c4f31869026604c861f02d225f48528c6f186a13cc4c1497d8132187c0b490a51ace31ba30fc099214a05a430f8c8112fa13bc620497d82d2429404c861f14651d7e2b485d28d4f13bc3af461f92fa3e64353809902d20d449118c2b0a66187c4ee921f084a2f346218cb117151d7e27d896c8d4f0b3c04c875e8783040c8ec4099859e026435383c11f32315c1a8891518711a9e68580990d4e292483b89028d4f342c35383c11416359a6dcc57122bd32c62ed8cb09a17429404c83c11f32316c04c90a5042230f425c8c0d8cba4c4248ac87d251922be0f48d0a878322bc1e080991b7122be6b383c08d4f22bc3538915181922be1a888af0d4e02646068db999b22fdc279895c981b359c3534bf587a2134a353c099214a2b3c04c90a506a20f0409e82f11182315441e8f6481331a9c04c835118192d4627d84ef1201282e27381e905c637cc2ddc1191f810b862f28db881470c8c50e409981323e643538bd11acd0266353865516a2026433784ef09ea2fd204cc6a71f2e31541a88a0b068a26dc1a486390c860d6c1ba8377004200a411e8a310132359c27784f5147102660f4865506a20b8434c86250a5e14dc2c086970a5216fc2e185e10132028c2dd8c4896a31a9c7cb90a5206e2d446b350378d4e3e5c1a88349047a0d141ad90dd0a5e4804815cff5165d405e0f48f8585c60b7408c8625159a134a607c1e9181e18a2353cf85214a3e5c1a886a70a660d2411e9016969f07a424f8623169d405e1a8834506b64a3434c8a530c420b827e0c3b709a91a9e56e8abb0aca1a9c8374f85878242941a883451f0a3e662558a0a9f2f3da44bec3c1254a25f27b4c351115f04f44574bd189de2f427b2c1fb03ea392483884d3099e0f342884e4983ea07ec01c49b38cca085c2b884050b6d25f61e08cb31acd0f0616783c10ebf42940b48c6f06a20d141ad91ad18890f0616792cd214a25f452f8f65159e07a463c8e4906a205dc5ad8f210f1e29546f983c113661d7a4bed2cd214a0d444be8f6914de29642b2861f0d4e294a7b4c2cf1ed13e161ad91ad18651d7e0f4919d20d609942e380e9013e46943af4f69a14a3d944be8351069208f41a2835b235a30cc29986990c420b8498c497d92fa191c505497d9eca25f27b3c5db08c907561a881d49ecb0d44757c2c903ab1dbc0ea4e49a14a0d4461282cf069226dc52a823d146207746108a1f0cca42ba6dcc5c30c1f3c84307825d143d3676078860b04ea43fa688d2d108b9342e6f984bb05c5336627c84eb12d532ce27d91b098e3176c4f94c6186b64a325aacb55221531561a88033136d304604a90f8981f127c6854c078a5e1a625e2c05f19b12ef627492a6977736742e946a78cba46b48e086a706b60aec1a24b8f88564b92565c53115950c863318321219d2dfe27b8125235d2d5e09282e296ab109414e826b012e37cc1db845e959b0edc2c14acb89e2156a560c5330a6e30c2557c65d0fc90b860f482e092d314cc29b89688dcb176c3724a938cfe39244db4a0b86a2149c29589f91415296e931851e943f15942e949fd8a5e156a4bec351143e26da4adc4812006083245dc073196521e633f89b7069200cc43c48b98c3608ac20e4889875e104243cc037096a393a427c3b721f51f86010803316ad0b565bd84f1127905a616a8b550fc205a2424cb8909da250a3f0c35105921dbc508834923120e2c3f089f9152a06f23f0c529109e22ec06f81bc8c3b282c29543258aa614a20eac31f142105a65008351064a199c0ea82c918c21f84192866703aa0d440b48c5718b2179432a82c90d2e29541ad8c550cca085c18f919a82d31f840b483250caa212430e8c0e90931f84192866703aa0b240b4835110922ef44d48c1090931f840b483250cce07541a888490caa0b2433784f913522542424c65520e619ba3f0ca01064a199c0ea8c7102d21f84424895b254a2222424d2a513f91f860b48351064a199c0ea82c9171e20f463887e112b600a40158849142a0d6c94592a510f11f860b483250fc222e4952848f177522e69528c068fc305a43f08324915f0c7c17647e186a24a94299921f15822f12192cc71159a1f844578acb18f222e44ad832514b60d6c7578a14915f28043f090a502d2309463491d116fd1f8656683510fc222bc55e8d1118b522be50087e118e2))) (q (ReplayFast.packedGroup 6 0x2bec09a885717fa221c01c48579042215c3ff8c0310a5466e1f483d501aa036c5fe888701b60f541f480d50a2228aa8cac6031ad14626188821d0b1a32a6322863706292bee1f48c6c910f15bc0fb820f03bd211e27988468057176430d85d90056162c31b86450b262b4c15982ad043a08a457d46e1a25e1aca015c5d90056186a2d6c6551ed10bde2d68648805700ac6548ad32312139c443868305ed00ae00d802b07d90bde15682b50566176432681a906f246542c686450c6e1b8400e82f6a32b06a485e821d045207e28c4c2b315a60a5c6b38af123762cda443c5d90c9a1a2c31e888715f932a62ec861b2312176484e856b042e457c0ff8ca8a31b06941bc5189855a0acc2ec861322c7412c301515f8cca16da8a9c6450c6e2bea89fc0cd244d448e0308146a23f380c93f825298c315bc7bb42018402318288bc2c71b75442e12282649b232fac52f47378e6e3644396510787aa12b42694fcd84ba168a7bbc5d90b193b067e68ec11eed44167ed8ffd04be3b5a87cd0490c312bae04a8aea9817302c873d2870419436631c8a62a197302c22050af8506094a84bd0490c2941fe7c68ed704c63ff2835c0630b15364688b8d9104be1cca2a6c0490a9940de0e991caa05709141a04aeb874e00e2573caeb09ea2b9a7e0c10102a13e6e56e8a0e98b70ecc21f470f862e1c3c1894c33842230cc29b8c5a9f33190c2954a0b8196282a7b4c65d1ed10f0613c83c098c30d5c63043c1866e0f027cbc2950c053d961af837e9e9710ec22e4f2589663ade2938a35941a14aa4bec97d146a3022698c35f15f1318684282cd18c13446698831698ef19945fe864898c304cc1764bdf963a14dc5884bd797be2f5a62bcb4106be2c0a62ac317185f04543244c2b819a032c1bc4c0386be399a56eca75048a2b72166c2cb059a00e25fec2d105a600e25f6d0e702152e660cf8bb492ef48c44bb4b5597da2e1257dc31315f60c5a57ed12302152bee0d083788c1f2cac2f68b2685c30b843074a2ba0e200e409a84ce944f191c189433b86be0cea4bbcbf70a82300a4b4c96912ee15044b542d5a3720b52512c06107da051c1638936925f2bec2a08afc8cc7198c3b7410f821e0444324476f85a60c4a1b7c35f23c50db61b6836e8e1b1dbc175460f8e1a2d02170c92f09d624bc27c893080532cc40ea84e701320d44167883d05c2176c2af81af035226dc0148f1e85c3075427380990c1e07741708a250a7643b2512c1d509ce0b84307809903ba22d45db42e183aa139c307809903ba2e645aa82e1145628945138541243d0b861708b9109e6252a5aac09903aa139c30781dd16aa2ff45dc4b5581320754273860f03ba2e641678bfd16aa17945b98b9290fb0d6c3d5460f83aa2e64167835110fa2ff44b1860e90fb075443e8c2b12012456241842090fb07545cc82cf06a221f49548b55122a294a43ec1d517fa21f24b1c96309d613e44b84b99859e2e62615cc2b09d613e4170897298570b845ff8b3b89e62592497cb3b09e624ba43ec2cf06a22e6430782cf17322d5461582cf06a229ec386829d10fa0df2615cc2714ee30025fed2a903a92e0e5c2894d09da2e4a53dcc27133613b4628470d969a13b449c443788c21c3421b909e947300b43f04901947213ac27c8900947328e427988fe92c72ff4279896293bb494c5c141dd91a607724d4ca4514a613b448641d59662359c0ea48c58b7e170c56c41dd87ae438426a84ad0abe060c84f845e83ab0b3c0ea864f01320774638831918aa0d4462b8c2b03520564852860f1eca159463088c5159a1352462c0990c0a155c1a881770662060c3b789b71e963adc79280371bb6111437a8f9b0e9e03ac226909683bb0b3c63b81d506a2077418c860f03aa0b3c0ee831918ee30ac62b8351135231844628ea909a923161a88c2b18ee077416781d5063226a4630886c863302641a884ab136e00dc46241dd83aa31dc62b81dd059e315404c81a902b206bc79982cf06a205dc1988345136e0d247ae8375038228c46ed82b91f6e1bbc7fe82710631077604c81a9035e0b3c4ee8351107a077426784d50c72190c25683e507ae12e453d808506ea0ae42af90ef0b6e30ba0eec099035206bc167864f06a219fc0c1876f068a26dc1a481dd05fa393c264845f08fe157a4eec09906a2459c1a289b7069206bc4ee8547005237624d4cadf158a26a454e4c77916a315e0ea864f18ae31c41678c7703aa344462b4f698cb6312a7b2cabb158a150455d8ac5039e2a72688c4c706a20b3c41e80990c9e31c42828503068a26dc1a48a9306ea00a401b823d22fa231430784450aba34cc2448d0b8bc2287a462d167118a14aa62bc2cf18ad31860f48a53122a296262bc09903aa140c62b4c41841e0c5a617cc4105f208d40f08c2e98af02641a8876f136e0d240d7802104a228c415c9298988331a46308c4e982312046084c39847238041194c2f985e2ee2615cc2b03a930be8b68f2098570b247b44bcd8946495a598c1b1013107566b381d493f339241754881877a2de20eac2cf03a91f8600e814717851b9653881e915bd077641e8345136e0d2417c81dd110107be297855e83ab07bc1a889b703aa1f820f7c6e503dd27761a889f88c1f313c48a8c6883df4b341a881ef189e24545cc8c6883df19fc30785db0b72) (q (ReplayFast.packedGroup 6 0x3f2a82dc59d0b32416a90dc8d10fa607a43fd5215852a17fa908c0330281027601e809ca41f041c0b84e4f9c9e094a73cce790a3239da904c515240311fc3b951f984be09bc15151f5865642428f3c03d00f14786282832ea3b3109429651d1813624328e3c0d50efa15528e1c26f0551470639886c6a37303e40cd81bc976b066c5da51b380a6051a8d5c0f90379469e23e83ad082141f62cc907d0e0a1d6c2e251a3876a14ac293858f23430e9c506519b8bb235ea8cac6890c3528562a3855e86db0d341b68a151a560e52862c0ed218a01ea517d0a511fb28dc47e8d66866b018c19a820291fb28bc85288fd146d46262348496a2c7018c10148fd89e623f28a9c1fd0ad6452e17586890b1944e609e8da6876b190c293852b076a283221fc47f087d28ee51d890309ea23fa88bca4514be13dc4864a3b89f613e451d49a9920226a23acc651222d15162a28171225e1d62890c0f9036d442683884cca1330d4c816508f86a607f48165035863a434a816c31d1a713f06078846d22013cd60318aea856f0d441a38093056d3bb636581b496532ca468c444781e2111a741c39b009e1aa2735c19d2241337e032921a8dc305c4370807896d3065c26c8fc0938711dc68048e988e20e741fe48db831e054244ac3870d15224e0cb8cde90370e6425d83c285b7080c11a40db85b618a206cc1191b19035e0f082368037006c6aa903511b6452c06d80d70aa603643c9806f214a2254884881b11260c8c79a489380da056c1918e6a903701c4037889307160c6c1678a671035224e038806f13860c4200dc01b1ace40b400dc793003640d4278914a8037006c06d80d70aa640d43c9807300de14dc8528e831e863bb40ad879e8037009c00d81470f26429444988a111d2359a449d08f1126036c06b855301922da4039806f1e6a40f426d902ea12b488c3c9508f81b6035c2a9916681b303648845035a14a228236dc47903861b6a816d02d0f2503663c980d916ca40b627788e989f61e3246dd0a50fed224e3c985370a66224a06cd0a506461e4c06d80d901ae40b44748553112a199446d86010bd24112816c07100da0acc11c4f6b87ba43ea44ac53711411e4e3c988949ed3199418f90989183191431b83168f274294460879309e61964852866f11811a86350807a9e3f1764709c3dd1ed536b6235908e995b09d46d6433f8bba0cfa579c1a515e531c60749138884f04348c742af811e109a123c247055d0036033800c8db7169436d9078958f2b1c1c24c0b80c242f40a145718b6a16cc2b8840896b3014c0424b55842a16ca58ac58b1d723d8a57dc06107d92a1e15e8a7f823e0b7a251c4a3024212fa44dc2891c251ffe16982d10cca42542b589b31ec62d645fe44639e1639a40ad8f3287cf037406f85fe83933ff47c68ed703923eda17ec64d0bb20bf41ab81fd1a8d0bf601585d90c9a27cc77086130bc20f9c23183e305f9118e410885d0ffe195491443e78bb246d43099137253a117217ec5d900560bf4796861b056a143c2af81a91e3d0bf601583e70bb23ae46388ee105fa0f8c57e85930b16190c322863709a604d4181803900de035c06c837915cd0c0e048809508c50bf67709109005631c477083e70bb23ae417e85930b16190c32286370ada0c0c1868039256229fc2a981a321a22b9a186c0950a550c0e2ec802b05fa31c4770845d0bb2162c92c8c0b01c22bea17ec02b1dc20f9c2ec8eb907a63da417e864306064ac429584390d1d0c0e32286431ed20c0c186810d02ae2ed46568460861b045c0c184608607412c92c42fd98e20bf401585d91d720f9c77083d31ed212cc2958439256203cc2ec858d0aa6434406e81570c06454a17ec5d90b1a07846388a8700560f4c0798c710bb23ae48e5802b07ce3b841e98f690a2619342a5840d05fa045408681131136055c5da86830c920c0c186830f1eba40fc7ed903d205a407c81a8fb7066e14642ce8b1485fb00ac1e9840d18e2176475c91cb0b1a0f9c7708f69005a19345fe82fd0c7218fc5738b550452087462a4b55a536345406f86030c292b9e8d3831485fb152c2ec858d0a2619345738c2b1c021d9c324830b05fa3edc81f8f33207a40b42ce84df17192b9e2ec858d23122b9c824922695cf458c8c44a87950e2d546428ae6a31317648a9c61921c708a48c44f6997ba00e244dc89b1ed2062a865c221062d17de15685f70c313da696b820c87cf17641f38bda9dc317648714c7180561934638402586a2024c06880d31a2a00926a3cd470b19300e2b580f38cca085c53140ab81e602aa57ec56d07aa162a379c0e90de52a5e2c9858d0ada0fb242bc0e71dc100ae2ec861b0bb2215c84e821d226e00ac1ea856b0cca298a42bcad3047e215c2b781f7041e0b440ef48578bb22b4c15982ad15f600ac1f483d50c9a215c09a90a32196061457e868a90af176456982b3055a2bec42b802b07d20f5454b8c0309ce454c016802705a63c9469985d905660ab414b80df06f23da410e82290626194c6b3838516d62d9c2b491949ed30a5c2c685611ace3da41c2919596a62d3453e8ae309520af43145153a1464652601c4cf0c72190c323858d03520874114837906252a5e2ec864d0d1619f454b8afc95f7164c2c5821d0452454a42bcad3047e0ab4159802b07aa0fa48cd919517ba) (ReplayFast.packedGroup 6 0x2440498d0b0bfa23ac2f1829d1faa3b3c731826104423e22685c1bb0e861f4c4738e210bb2388c40f82451c5e342c10f8e769c5f024404982271c5d388e06a8093164a3e5c30a4e1f8fa6239c04992cd0646207c1228e5503761d0c3e988e7259a207c1228e2111be035406980910126387c11083f50bfa23ac2f18fd51d92098c7c14e1f83761d0c3e988e7259a1e2e40f824507ea388446f88e701aa034c04985fd11d6178c3c58fec8e87388406a80d301261d0c86a92cd0566239c46f881f0bfa23ac3e982450bc639747f682250f1716747d347439c4206ec04990a511ce237c71985d90fa61d0c2c6878b0c8a0d2440f82451c3e08941178e229c3f035406980931cae165c3018e5c8e87429471087d311be239c06a8095012608741158e1f048a207c5928f971f8617b43a1859d1cf51e2e0dd90a51c4238cc3e988e70bb2237c326858d0c860c344588f2d10e610ac3c58245103e363c4f98e468f1702540498e59044a1e2a723c09306b238ee592835b1ccd38ce06980c70571388e7d0859d1fad388697381ba9c3f395c2ce8e4a9a1702440498e211a16387c12e8e229a17097c1308e4691b3089c2db48b79f5a167480348a98eb61c12434c25d1d211eb6745857d1d2d06ee85281ba8ce7236445b88d511521eb443441bb91a206ec47585bd11be199433941bb81aa034c04988e70376342c592881f06be38cc18f87d3048a38ec10b88df0c0638fe2f68fe49c77034401681f89c67024c592881f003a00bc10180930fa6486c1228f789a170dec46880d301a20254048801d012600bc1bc8d151b1e0b3c3d9883d0d121f4c90d8203252e0254048809b1d6a19863c7842b253222420ddc8e701aa034c00e8093005e20ec96682b3103e1f4c12281bb2436080c90f88df0c0617b47c141bb90764b3440f87d3048a06ec4688353205a088498788730cc2237c68585b49c5f08847604e1d91a216f4475866110e6176c68586128cc31e2c94d86608f1702540498feb0b3a3e92330c44911a200c400e809311220fcc1de8fe70b3a3e8a0ddc6611c3a06ec71f801d005e165c71785bd214a23ac71982b3064608ec10183530f162872719c81f10760d7c87841bb81a603440498b251b1e332c68a81ba9c5f429446841bb81a2031c8528e5310be49340dd4e1da14a237a3a1ce4b0b9a3942330c6650cc219ce10b80d501a642ea330c6731ce2198471f90a5012a22c447388a309be39fc2158f2d10e519ce04a852b0c72190c96146619cca165471f80d501a202540488031003a19843a18e1d1c6e39c428a877d0aa614ac31c86430b6219cc71983f1249a48ea339c39d08e2113c33947439cca035406880950aaa0c247cc915e8cc31984068802d02b119862ca8e3f012a38bc71d8e370a3211dc1ce86610ce710bc3a1918307fd198671d80951c6e38bc28c86611e9e22c2330c661012a38dc0488e1d00620074224844f1c660fbc33983f29cef024c72a4e6581aa034c06880c70cca3992722c0931c89399610b85b70c8a3f6418d4e53907623ac06980c7003a00bc15c87d30406486c14e8e469c8b0d341a34d8f81260d3c6c74e219c4239141318e529c7f39dc8c88e651cf238fc1868e7181aa03442aa4e3f8c72190c32385b705f238fc0498e571ce20d2c94e4e799c7e025473c529d866e207a94bc46110e539de94b90a5012a39dc46885bd10be23ac473841d012a024494e85db08c14a76018801d10e60fcc94dc42b25331df4458524d806200747968421249a107273cc5291cf222c294bc8df064e39928a5c6370c76452a89ec3e3227a0cfa94ac4b10a554a4e160811d05bd4a464c4848f12ad499e325864f0ca22b7c9338c26a51703e47004ad58c96193c2874ad18d0a186a462c8c515a2170456a5289a3fa16ca0a9c10102a549fe0e182089f2b189416e478b86b643c22bfd27f0f1612ec9448125251619344b68f950afd4a2e3258974a513192c3288abb0ca24a0e27c8912a4ff193c3288a9f0f161934325864f18022fe492c8900a4fb44ac39450c781d623a422690c6a3f703bc8fd527b83a63cd293bc64d0c96193c60a52718b82263265ec91f03d2263a659c9e3024a26ea60fc1190d0e193c3288bc30ef1305660d8c270b7a308243ac64d0c9e21d42e085c3182921d6326864f183216fc60f478d93fe16f4502478b8c96193c328878b157649c460042ad855a084c11c478b90ea13e4326878b12da170c4b9478b90ea13e427a84e70c96193c4b5878b0f1a32f243ac4e70c9a193c5fc887710ea170c5ff8cbd19662fda65ec685197949d644d8612997b32f430d5271824a25d2934c4f912d9499e092899a9037013440d52658cca0c6a931c32914390ece1d9852504194986327925b86260c5c0d08c5502b149660f48f9c9937008464d525780b202ba929c56b0bba162c1e989d301e549461f184cc9137121c44d424d8c9a0934927c45b1ce549361f9850307dd491601e8cde9c6b019471a5243857e0b7a71ac06700d638d2920c64f0cfa1a2a055c051015548fe03084cca477121c90a52378bba164a918c1110a4d48be18f8d38a037406c2ce8faea457312c4ca84ed18412ba613e820a944f18e451347cd88f21f32572c24515ca10ac574522781ce01ea910c28f04a5487e191905b842e08ca7e5d22116953f0e82d8fc30b2e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd5400e84fb1b463ac2192c7e30fea123c3ed402b817a009406880c71e5a00ac19281b50aa20a5c3d3838106a21ddc1c2878b10491dde1c287d6870302f419285511e5a034406381b500561e9c14b8025003a024c636811907020d1c3bb878b0f321ed23c5c09501260e14415882d0f721ff441981e91e2d0e0606880c7064a06d405e8551003a00ac7968c6d02320a5c3a1835b07020dfc3eb43818f160e043dc47a7803a00bc101455181a2031c19281b5005602f42a88119030a1d0c3cc87b514ce1eda3ccc78b0fae3d943ea478b85be0af417181e910151dde3ed8a671005154679680d1018e0c940da801d232a31b21c5c503099d0c96159802b003a00bc05e8203064900ae77085d901a2031c0da8f2d017a0094043866701aa00ac30d8ac9052e44dc1db83dd070a1e0c415882706cb13e48a840bd804a034406380bd036a0d5c5e1813d0232021c1b28783105645644134365804a02f406880c7036a0d5c5e18119027a3d946c78087100a1dfc8ac8808817b426400e908f03c20d4c81a831d004a021c06a80d1018e00c41b281b7027a02f42a8838b0bb60fcc3bb87990f1621ec455878f10c51e6643f88bd0f1e21923c5c087012a02442998d67177e21823bbc797178222ca1c5c353206a03440638365036e04f48478119004a021c1c585c30f3a22b445f87a7111502f605e909887171e5c45288b30f4e22121b2c353206a426418e802d003a06c40a1838b211e0d921c5c0d1005a0e3410e81f886cb031c1ca835b06ca30e410b838b1196399c463438b810e16fc42a436581a2471c435416b810e1f3c2e187c4817b034c04a8091105e042c1c6873704420a7c30d80bc804b0344063802d003a1df401281b5028605ac0ddc353206905ae01280d1018e06d404a852b0c8e18e4318802d02b2007433e802f02d606ec2ec8203064a0e348e4432581aa034c30c921f0c0506ee06880c7004a06d419180c7004a034404a8529005a056429586390c8e1df43bc86cf003a050c0438315062e0d6c10b81bb1e1613cc27c887683771e64925879c82d71a2c44a838f062900963be808701aa034c0688095012200c4016801d1e9e14ac0ac86390c86191c19281b10aba00941bc816b0fc21a24230831b062a2b9c10b82270b1a104456483f3083e2eac42a416b81a6034419281b1006200740128379012a14ac3238639005a056418f8314810f06ec8528087064a22c2043c1bb01a2031c0de90a5010e14540dd88c301aa03440b58e450716154479c416ba14a207c0dd88c30f4220ec3d9808702d61fec3e9902b11cd05ae1aa816a810f429441d87b30f4206ec461808706ae2f740b5d035023204f43d38890810f42940dd883b1146207c46180d1018e06f44e58087052e1f4c885921b05661e2c77188ea810f272c85280d103761fec28a80d50aa242940dd883b1146207c3e98245057a05ac4618777012a024404380930a66397c7f88ec51fa20d94075844d08d218348f949cba14a239a451c7b306a21d0a41dc1bb01a2031c0bb81b68bfb025404883d908bd0c9606a80d1012a0c92252c245143d0906130825f1de506ee0dd80d5006209042048a330821090612087d30bfa272c41d8093094920ee41d8f2d10e6239c40f8245114622c4215881f1076034c068809501260de41af8fe29147025429488a30a5e0d7c86f4661869a20f22fec2410bc23cb443988e7114619742fe917b116117f604a852905b714bc34a42418fa6024c1208ccb103e239c0d887b311d603540698091005a007404982450bca17fc7aa8ec902ce05e44588f010efa050a120c8eb107609041ad8de90fa5090641d8093164a207c47388eb06be1eac32e88a28377090419081bb04820c7c16d88df1076423c1a988d10b7a23ac50e835b1cce239a0ddc241063e0b6c6c781bb00ea0c8440f88df0fa6387c1ad85fd11a216f447588e7048a387471181e1043a465c43986611d59388e86d823a8bfb06ec120837b0642363c40f831f0fa601d42bb81fd11ce08ec12282971c66099c30285fc9c3f090416d83210fa6237c6c7881f01aa034c049835f11ce180c1228e3e85b7090416d832d1e910b6e12081bb00ea363c40f831f042e08e411b87d3052e078488588e6848306ec03a80d501a64294120883b1c3e085c16d91790b69387e0dd90a50fa6024c120883b1996207c1918075003a00bc46f8e1f056608ec101919b11ce1784710c5690485387e85288df0fa6024c120883b1996207c47588e70bc715a42f18243848a174a120c37b214a1fec06880c7006200741208665042e424c90d8c85103e00940da4241837642943e982410c0a237c71085770486239c14b8e1f103e09142fe82669c43429400e802f11a2486c10188e7214a1f4c0498e1f103e09147be8597143d387e0498e3a8bfb00f42e492270eb61aea121c3f504830dec0dd90a500ca01d406a80d3018e0254048809311d61f4c15c829d05b6237c47385fd0bc640348038fd51eb23b3c45b8471073a0914120824301ce00f48ab881f1e5e0c2459242db803a00bc332821721260b6a685c4711e811e2e2ee8f22837742940dd4743859e20f20ddc1bb0e86239c3e98e1f1076342c3c58e2111be239c3a180d501262c941678f9706921a242f68e23116e0a744754d0b9c3e20ec3a187d31c42237c47380d501a6) (q (ReplayFast.packedGroup 6 0x41f22f8c5f10b8d1b9e24280f900da024c7c5828f1d2a038c19c827d033e3a1c74f8dd50fb21b9c88691350f851f666628e9d082e42ac0118a4e8faf002c2ce85991d3232d475147d5840e446c80447cf8c1648b23e2c7c51d0d1f2e0898c2e8f8b0c2474a47c38b4e3a2a183c08d04f2461a05bc0b7018211ac234846d08de3a6474d8e9f1d4602548d3889b060e3a423dfd10304151ed649b8dc28d8b3a4c17f8e868ceb01b407c8815033e157474b91ab0cea3a641cc846b1d42002c3da848701c609b414782931d1e2d8c7464675882e1b1433a85108f73167475047b780821ebe077807a8f47002c07c806d08d601ac3d78011002e0e7474d87b50f4612043db859d1d1a0a4c071818d033e067474f8e950ab242343d447b781f201b4235840109b6135c7438e9f03363f6444d8d091d120a4c7488e9503223a3407890868f5f1ebc3dacea303961ea23d7c0f908d61e8c1ff83fd0b3a136c26b8e8d1d0e3a7c149819b090e3f623d1c00b01f201b4235873b230644343a587af0f4e3a443d185788f5f460c3a5846b090e3a7c2ac85790f533a443d3c22f1d2515e607885788f47156474f819f01c609b414782931d1e3a340e3859d040d1d560e58ea08e570974152472785fe3a4a1d9c47f07651bc617c8e928b8b0234899453d8b3244a438287270b8a173429e8e9a8b8b11bc67145af81163a222d3c22d1d2514f60e58e99216a072c74c83ad00e61664060818d001609c46608cbf1d12063c0c98e871d3e14948d38159003e31dc1058705076a1d3c22484468a730bec74944b58b2a09c420283a308d611bc2368e991d460c1c74f44058006003c6a043078b2a067c24180730b5e3a347508271001612d407180f91c360f6c74d830711c10f6e047846907450c1e75080f91c3616bc7468595033e330465f83071d2a10141ed8e9715d2440c3784405880a002c2d3859500e62ba489886b100f600ec0ac811518ed0c1e07c8483198232fc34f8a0b084614941ed8307054d12d675085af1d1a09c42ca828f1d1e02340e39129160a1c143a7819f0906154c2ab860d08d2127474d845588924a7a1edc3a51d0e28342d78e8d00e63a84005889b1d2209c42d385ab198232fc22a80f1096a3a540ca83da896b067c14a889506f20b3c324852521dd0f6e2d78e8d10620e9c23f8cc1197e12d41ed8a0c896b14e470d841508110f6e24985a700e60e9c04a83db07ae31dc08a8525096914e67438de72225072e3d18cad0b2e09d430580f108d601ac29c83ff0e76460c39587550e9617142e381cb0936325c29e91868a73182c13a80f10b2e11ac03580110a72100439d91830e561d2c8c385c7093614f61b1853d21b914e6008860b04ea03c4235806b0f4e1d2c8c3849b0a7219741b186988f4f005c004860b04ea03c43d182a50b2e1a8c35a807b040e386c74682211d1609745188e8e8f47165c30580f108d61c5438c91830e9e36bc200844709360e5c1ce853708923a6c5068e9e8f3741e474c47999a12157a3cbd00923de376a3cac2eb21a6017c0a14791a4322d823c5ca3b222d1e263c4878b134604944ce478b823e0484504478991fe23b409488fa8f0f11442258e9a8da303bc36887428f070e646d74779a2e231fa3bbce171bf616946c0477581ce3b7a3a1c44b23111986077849b0bfb45a403c45518aa216642ce8dfe8aa336142cb8d7486cb46dc24b434799860034192c01507f90a6607d80570109078e159823a82f7085c11c416b83fa48ba091c3dd169100962ee80248237091404a80910126026c7618eab0856059c40940bd823e3ac2043c3dd0fd23caa015c8470f0d00961f18302801700ac00580870f3a41dc44e400b817a00ac005811b004a021c04a80910b861704091879710a205ac44283d708bd05ae4d88086824717f43c38855109615ac3b683b707c60d94421411b810e1fd42e185c10fce1f644e987ea801700ac05e8025010e0254048802d003a0c9400587f50fbe1f6c2e187e70fb21fbc21587b5023606c40a087a30702026c3bc8e9a82371f5c14e877680170c940158025010e0344063817b036a002c08c8bc306a2046c2e1812322821e0c4168823024a0e04413412382321dec0b587bb024a0e043df411b812a02440498775106a1e74456886f102e1f3c1c281230236321414c829b06fe097413181e306ba0abc761400b805605ec012800b068e1544412886f228228ba2a8c42b106623941c2829d0f950d1e41588ad22821f0a005c34702f6021c015809501261544472800b0b82085c46a4551810e00ac2a88eb109e622722a8c02b01a2031c0da80d3012a024c2a8838505721ee47828fcf030a09143a187fc8aa318244d34347805605ec01287830f3a1e443c4879b08560b7c1c286250c1217420bdc325036205ec1a3801d005a02f40a0877907021e1c08f87a48703140c6af4347803a00b405e832503620504012809501260c8c7778efd1e120e041c68391068e3c1c19b8809100610ac409438181223a4c04a8f0901263bf4781825f0f961f0c2158a2e82f7007401680bd064a06c40a0802b012a02440bd879d10de1ebc08f83231e121134749417b864a06c401280870b861e5c3d488a5023e0b7c0bd82bb0cc2202a192c02b010e034406381b7037a02f419283810f2a41dc44b438187021e7424787888703) (ReplayFast.packedGroup 6 0x23c13a84670f9e337c6f6803b074a428a10ac7a309063a4420883a51d2e010c1d68e9b0da21834750417584e21a8c35a82a682df1f5c25a415582b23a1a059c7df004f3a2410a8e9908d6022c0aa8e8d01663a1c0c780271d221f5c0b7859504ee0a02013c3891d46009c016801305121e9c68783891d4602cc743818f0116085474c806704ee119c240848723ee3a6c74f873d073a137c1fe416f842a3a642358e9102de3a543eb83891d4602cc743818f0116085474c827701fe009c016843109be3a7c8248d0882df05d43eb803306d2110c0b782531d1d05d63eb83891d46055474680b31d0e063c10a8e9904ee03fc01a80e1052a0a3c74a8e8f066e05d440484428713085474c847902aa3a342d280b31d0e063c04582770f4e0a020aac7a706d202cc743818f0116085474c827702aa3a8c74982271d42386c2cb917482ab022c0598e87031e09dc03383690712429c10a8e9901fe224c74f848702a90da610a87ee82df085474c80b31d0e022c0c780ff04ee10c426d8e9d09be3a7c0338a7308e647548978369074605ba221c2151d3202cc743808b031e03fc13b843109b63a7426f8e9f00ce29cc23991d5225e346457b83a382ee0dec3664215842a120c74f80b31d0e119c0cb87a701fe09dc23e8e9b011e10c403391f70e9e12147518ea10c0e4872153c5f30507001c102421581663a1c10a824f831e3a2210ac2151d2a09dc01a80270b4e104470d85951d261e9c05b820705f23a3210ac0b31d0e09dc01a8027032a10442ca85a71c3602dc3d38207042e3a32103c4050501071e3d18e8c82eb1bbc35a81c7040902ce01a81751d4608543fa853902ea3a8c1498e8d051e3a3c0e3827701661ee410340b38a7205d475182931d1a01a474482951d2a0a3c747833705123a443eb80b301c2022c13b80ff006a1bf435a912f1012461a10ac53902ea3a8c1498e8d051e3a3c0e382891d221f5c14a8e9501c23a2408a811304ee330465f8595054e3a642e28443040d05d629c82151d220a0c1428e8f1d1a05d437e824f0b2a44a2127c1750dfa14e410a8e91050a3a341418e8f038e1e6c29c80e1006a10420bace890a72085474882871d2a0a0c7478337050a3a340e380b301c209dc07f8035232644bc12781750b9a201210ac53d1d320e8c746853901c200d410a84108a7b0e8c74685a71c360194744853905223a541458e8f0fae02cc066808b04ee03fc009847914e6351438b81770a7a0dec0da453d8fae1c4c75043a388de1f5c3ea80b31d12022c13b853901c200d41d18e990b4a0a021d1c4110b2a0e8a059c53901c203347448277004e00b405980c10326064474f8e951a12169c1488ea31c363a3429e87cd1d3114f6009853d1d4114e639385391d291c9e74480ff00661f0c3f591430e4e121c24087fd1d3d1c9e3f591430f861e9c74487271d1a04540898033198232fc4018595054e3a643f185c5832209dc07f8035066e1714404c17508e2201628a820d1d35200e30187c28ffb3a6c80583370fc51fd63558e988fdf11ac74c47eb8f861e9c74481910e4e3a34034808b022a044c13b8cc1197e0e2423584691d323a6c15391a68f871e9c75187271d1a1f0c3f4c5991d411f0e74481910e4e3a3413b803304aa3a3c23785c484a70cc412941558026224c0aa8e9f09b6154c2ae8e9c84ef09dc3d18e9104e61f0a2d4c155215223a217bc5a905ed1f9e518834a84ef09b40198e8d04ee1f8e12a8e8e8fc3064c74447df80260562006c00d07f9004e009846d033e3a7a3ecc023010916863a7849480271e9c2d087d91d1a0634009819d1c363a249018e948f4f03bc3ea45a18faa16542d08e99031a037c3ef87a70816365c1d28e9b1d2e023c91247df8fb23a3413e819d1d291e9e2ca87df1d3a1e9c3f180030fc11f7e2d08e99031a104c74b804319be023c3ef45a18b42066c74345a188d61f647468013033e067470d8e891d3e3a5407784df0b411f8e3ec8e8d033e3a7c03f86b10d4645247208e9503423a1c74484d91baa236a3f0c7a70fb23a34034818d0b5e43f23efd1a71d351f660c685a7033e067470d8e891d3e3a540458e930446087c7488e8b01da09cc02087a88faf03b43eac5a71c351c4e13a87128f871bc474a47ad81de1ea62368cde8dd31ba439e84008f4f066c6f341f183e2386a3d1c2231d251c4e30482a88a7b01cc00580e31bb20a441438e8f1d1a3a4404681c70fae03b429e90868dcf03bc66f46ab890a104233ac59d2315169e00981f1844e3a4a009cea101f23a343d481f11d3a20540098e99082e1b9c8558e011d1e008c01d8e8b0f5a071c355401383e23a7433a8e9f102a3a5c3d48e8d1d42002c07c859d073211dc1ff873b230644343a591291d1e0a3c0098e870672120474d87a71d220826078860d0e85004e7468ea10b3a07c474e88151d2e0e6433a8e9f08ee0ffc39d910d0e72429c1048013112507c63e187a91d1a3a8400580f900da1e8c74c84850dce3a3c13b81c703e2038c19c819f1d0e3a7c74484d9240a1f520f8c7a91d1a3a841448e9101e218342d381c704ee3a5c74587ad009e0974395871303e11aae826859522521bf43558e9303e208bc43447a98f521f0e40a8e9d00ae3a8407c8085082a1e8c74c47a99d423a3475187a90b4e1f0a3d4cea10c121ea23e1ce8b0f5a))) (q (ReplayFast.packedGroup 6 0x495a40bc6350c7a17e42db84850cfa42d490a810a902742f4512481183a6447a405c2d318a920262378d9c900b019c8ab4803896243623fecbd117c51fd600f8ca48e0b1c145c1457385a215ca3f7cb870a6e2e523f5c8e108c11fa602f90cc8fc705040a280611019027612f809c8fc30d4485747df851e32723ebc5d90bea101c96f47d58c6e191431e840a8f9b04ec09a8db88f8b17741ec845c8f87127c321884f09791ee628388b48a7f108c29f84208c83067c320472b8e564be23d4c45914191e9e0b3851e8e571cac55b47a3890e17fa3cdc21725011d561af928c8e8704846bc473b82423f22395d07712351c9e7f08edd04be400238ec71d191217b4645471d8bca17a4643426b813609aa382c70509e613e45bd4705927a13ac49f4701a4ea186a16ac2d510922df237ec31f02891bd607e81bc8de30d444db46ef88d6125a368d0a514a51b3602483c32382027a362cf950b011b0e2f6875e8d5f10946a643fd80d60ff2356c0770b6519d602f82368c2321743c28d6709e621122f3c4871f2d1736308868a8b8b191416982d11ec643ea2d7c2f50aea432401081408b5303f477645a787b248da2d2c44d1ce9150e7528f3a8a7b025c12f8ec08a730ebc20444b5804200cc0a14479819a150a239c2e71bc1118e07a80ac838b022c0e28d771a310f1e2be807d21e60f1a221c05f00b6062a218c08f1a1510be02c80a888170ebc20644058a92149a1fec78308f21aba1f2c4ad01e50f8658a8eb91aae3d8c5ed42f18b1e164c322868905e10f6e1f284d2874715ac1f0439f86a6426402f9034871316343448d3886d340847ef83371ec10c761a982c721320c74408839486bb0e9c10643018c92499408a815885eb00d40118140854f0a9c090812513710a9e4f0811f15550a465388a5f091e28da127d155049e13e427d8bf6851702540388293259d0a0e04a847f1c11001e0038ecd1d7609747634277940a047c56f42538d120e52127d155187a455427b8c008497181c3059014842b2b0462c420589a614320e3c1c71312259c27489748397118c0e58ee902c238c20e5c15f02ba38aa0e3c1c719b225720e3c4f5236105fe31c8647062905be044826f04be43fa0a6c67f22de0de2072c3d709a903261ee84d10c8643ea060c3571a4102e636c812c816f06942a940b398661a5203bc6450c6e0c4a01dc46d03321d8a013c2951c31004e03684191455003e0298d36801311b4075844d0a3205c437a9143073e1b0c2178009013d001e0038fd304c23e1a003c26304be3e02002cba71bfa45b45dc4003800a03f4748800304e63a5413886f11d19000e0018005019202da001c0071d1a1bc40014007800e3a2c0e18cb9000e3a2c2d387b71c35001e00280c90b4e386c0138013001e1ac40aa8e97000e1c1435a910d0e7a00ec046808f1d1e49ec74d403b8b4e386c00280b31d0e055474b8de701ca01948c39005029a3a7c4188e990e021eba003c00f0d6208142d38e1b000e1eba007c5a71c3602cc743800501ca0194898800f049e1d8a007c00f0409004e0598e870026093c00280e50b4e386c032876319ad004e0598e87000a03942d38e1b0172444a001ce9500063a342d780b31d0e065400280e50b4e386c03287630d62004c0aa8e96802702cc74381950b4e386c00280e50192031c0138cc1197e3a4c17a830100263a2c0208cde802707443da400381663a1c74a8195000a03942d38e1b01fa3a4401d8003001e32e42f94005800a02cc1278e86800b072c7478093018201dc74c8073038e001474682710b4e386c3eb8065002605bc8c3808f1d3611f4071828f1d4605fc2ca840482ff001474687e902fd072e06081c7000a3a343eb871c82df169c70d81c7000a05d4746415580861eba060c5a71c36030403b8e99038e001474684691d3605bc8d3414d804e004c0a6815480ef071c0028e8d04e2169c70d87d708d61ee4356403b80ca461c66f86b50505001600282931d46071c305846f05163a3c04682911d2a09b406980710fae169c70d80771d1607443aa8e9900763a7c10d82148077169c70d8065004e06643d4876300761d1c1294077811a0194020825d038a01ec35886b919921c5c12591bd054e0a8c1ae85e70ec5001603881c7052e169c70d80131d42002c07180771d32072c751848709023a7c74d82770d8a137c2d488e9000a1cf435d87ae854f09bc395428180861b420e3ce91038e3a82103cd290f5d071e0e382070016004c2cc859d1d463a6413fc2891175081e10385a71c3601c474687a704fe3a2c1148e9284ff49fc0208b22840f0a04751800b0b4e386c00983691d1a09fc15380e30f4e0a1c74a80b31d0e0654237820686d3085c0e382811d46169c70d801304fe0a9c6958e8f0f4e44a489886b106d23a6423c86ac86d3169c70d807f00f6010c0598e971bce0e94209840a854f09fc2d38e1b08ce1e9c3568e99090611f474f8e9b0fc20f6a140c00b0b4e386c009828901c61e9c233848509023a6474d923d0e76443437f80411d16087474685a70cea386a129c039074a0eb474b87431d3507c6138846b0b3a15e43a591830d6a33ea0ecc46b18c501de748860d0fae121423e8ea31d3607c40e881d91d1601dc74741f188fa3a6c2418e9f090a3a8c3eb802704ee094c0f84277832e06643e2425380ca) (q (ReplayFast.packedGroup 6 0x2bfa47ac9db136a23d416b89bc8f4f12a42a087a680db01b45a39141149524162a08c0d062501b65208c3f120a271453c806d1269241669d84f32282241261fc2170cca0b1c18f8a99062630fc18b46ad8cca1ab23f1c67d0c9e140c4698d930fc60ed40874c3f985606840da46ad850e0a243564a41948230bc2e08bab987e170483b898a948330bc62181b1188631545208bab20ee2d1a5d5cc4318aa290432a8c590d220d6c5d5837c98b3359c2798f6516112906005895f128a25b449a8503136630d44bc87551482249a61ac64f0cfa12ac61a85730276284a62ad26f241a25b2621c6a7179130d6327867d095615cc26983df07ae0f347928038985f263483b8c4297fb0dcc0ac46a78d4e359a5f1c41909a5129e1b58323094d19d633a8140953328440fd834f0ca20b3c33f800b0cca085c18b87f50f262bb454c4bdb858e06ec49f810d062d2f4629b911c95672acc15e8a7f12d924fe49f9098979330d483b89829787214c3c04bbf98e62a3a5c4c35324c51fbe3f785330a822e225d5c6090d2d1f9e16781a30fce0c6a5d3c4ab202d2e866428af0972b2b1c0c04b8783d2047c1714b83876e48e25bec3b702322e825bdcbb912962da683b8b9083df07bc3d3416782ce3baa5b1d2310fc52cee5bc87dd17392c8e327864912b6131422e46ff81de1bfa05ad0311db6410c79b80b52051210e28c8842963f2c7c226844b1da12c7e81184511da901be037844b08a2389a541cf1d1de1243e547890f09e62a0a58cc94509e62e2a07dc23701f608ca14cc237053208ca07dc0fb010920864108af087cb190c1f24b159e422eda582cbad15ef251483b8b8a95df04f445f48ef824223ba12dc2b104b5289607b80ac8037006c512491b8036246a504c01b141112c600d84b08fd3006c3f44869803621a23e6c01b0f991c0600d870084af006c12b45c580361712141c01b05052bb600d8db88f6b006c3da4aeb80363cd2013c01b004d1e6600d879895d3006c63b4abd8036355a12dc01b04b52a8600d910886db006c1b6489b8036226a1f0c01b07c128ae00d8aea8403006c1004a13803628aa166c01b059927e600d8bfc927f006c72448c780362f2245ec01b1f15228600d8d2a9133006c716488f80362c62440c01b1a6521fe00d8d0890bb006c84240e38036038a01cc01b0071214e00d9070909f483449f41218252048448745398ca20b1c29c484583d21b12410caed0b862bba3fbc3b7084a29a23e5c3bd24711e7e5c2888117591e4e00d89f88f0b231c45e478187a213322d2c823030605040a2811121c102f658f884e816b137c05a40718f960562037c5a51c4901b627980bc8037006c038806f25020e3403646db87320f0a196c3990db501b6038806d065a08e2308c323047112462ed85ce865b0c8c00d40c1827a030432384ce864f429c6d640738922449200dc32700e6006c30884e70f090c9e308832d00e71e4c308878110421e04193879f00e6223c092831f0fed01ce3c986110f0201cc447861125c22282410c31f10fd1e4e00d88530c22429442e832d89ce473200dc89900362112039c32d1041006e3c08a1300360cb43c9807100e622642da85e10fda2282509c8990c22139c28485031142223c2508f69111e1e7c77d87f69133355430847859a762262308c78514262a843084a1394262a8442947858f0a0c9e19387808f0b1e1403680730842217255bc3b721d12116852885c8f0b21145508784908b2a8432b907510892a86039806d084121fe281801a906f04f41ab882989a6191c176478180de01c4188835b06fe1e02410c50900351e0643f8821106e19544148aa109e61e02550c8210cde20da43fd0a5106e42544144821904201b4284887e950b1c7482a4a738bba44ea47dc6070c1a404a29dc53b19024a1464546e9950a23ec55e43478136000a008c5dd213900361a3801100191496292847f18b505463748150949f03446c78378947711a42268495236e0282519c08d0112023c7614a2f8a061352512d07109a5071e12781c6941319f432484b1896612c401c49e1a082182c7fe45439d4a150c2288ea6939703f41c682b89387067c2af49b9a0e6269e63d8c5109d2309a4d1c1971f8126764419115062525762758b3a8e1712cc08b40b590761c2c05a491b812638f247dc541156123b622585d091cb015c1f948db94e2478c535470784be1c1a46ac2a711ee04a448e47cf88de1f3a120c2410005232e5358a710b7a29921e5c3cb1e95231e5eb8ba509e22532421c84322ca23a2461c61b08c203dc45948bf863e369a45ecbd7172522ee31d86450b6522ce230915b08b922b606f81b4915712043b948a58a56459c23f8f46914712042204897895e0502448d2510c860cfa445c4f709452216016814090ff01cc210882090f7001481f41c58732071243bc8771966048408f8aac90ef259c47c8129123d21d613b899a90df4a3c54742d7857a0b5a434c64505a62a82432c689076a1642430c27d04f23e8242ac5ed22390cf61af833c90a312a42a084e0909f09c46e3484988764a52423c0e923f1111e23784469007190c40140298aee00a20eec50303b91bce0c886f2908711c488747d58c5e1f5241dc46b1a0120d643a92769067039c8f3482d807a489a415c2871cd5209e0ae8b68904b135c4e148238306) (ReplayFast.packedGroup 6 0x2c24279892690ab2d7442a8b5e9253241c57b4917920e1a9c4b8806d11ea05344bf8af6920f1a9c4b8806d029a16fc4de8aef0caa245c43585030a5e1d64483866f09e62ad45268bcf188e07a46428b0b059e0c6461690810c4e2562483c9531232241c4b7899103d2321449482cf0632073c4bd49bd8b7e25c435388f5029a01b432a897f171a41d44a3497f8016140c4e18d6d04ae186423c860292e325c432a866f12bf257c9348bf892b7256c5fd84f312c125c62df814d0caa25c45fd907512c125c632a85bf0cde256e27c84eb12dd1ef653085db0f7a230a4acc565181d25568d38f7a926717847f94931852e4652353c93117921a9c498c5bf029a24842df814d1ace24ae27d84ef12dd24961e68a12924326146b384f3186d028e1a6836b014523d603688f5056618642f0835b21d5247633381c71acd23d60368323056623d248bc5bf128e244683b8b8c921f459c23f8ef0920b109c18848f5a32a0e5245dc7e3062d22be89191b308451ff60658a948437199418983150436055c7ec47f78c9e19f4255864885ef0bdc30c45cb8d1218521bac37506ee038a17bc5cb15a20bda3f1c2c705f6056408682ec8e8704fc3a147cda47e133a3acc00b0bb616a6380855e8ae31fa4269414d80da199c3fb814d0ae216a44878d668b53085c332875885c3085c297911d0bc216d424182e08ae30b640a6806d0fee1ff43338d6709ce15c4382864f07ca133c26682f500c203cc1f7863d0bb616a22b8c4e7042e002c38283e5099e13343e689bc85c3085c3328570829b01b43fb87fd0cca085c005814d0bee24141708d6711021f8c334c669122213cc54f466989d64a0a170c06d042e24143fb87fd0bee05343328667001619a46b382e111021f8a334c06d0fee1ff410b89050bee0534332800b1ace22043f18901117622bc334895917f22e1c4ec466986b6002c036866909e6257c0f48c8512420ddc0718f3125f522be27588ae917701b43fb87fd1ace19940a68217120a002c2fb88810fc6240447a88bb115e25644ec88f7823e2e52457c4f912e222bc4b648bb80da19943fb87fd029a085c482800b0bee139c44087e30caa13ac27988f71176108c84d92648b53465c4e185a891ef01b433287f70ffa053410b8905001617dc44087e30caa22ec93289c31a7a05648cb825891770b3c45d88f712411f8e43587e30d9123d60368217120a17dc4d98665001623d448b889902f5245e040808313f23442482c5f5080e16d247ac665042e1dbc8c783108fef002c19182b3243e05ec94580550646085c33289b317b61fdc1014759858e0c7c3ac47fd8ffa01b4633814d842e1994163831f15320c5c0a683128ffb1ff447a893117822d1247ac7fd244641dc49947fd8ffa23ce5eb8d668ffb199c00589b31ace19a40e388f30ffa333c4b588f513ca047c5ca8a4891eb1a4447a8b0711ef178491447fd999e199c0e381b909f6139c3338691186a248c3fe835f157d23ce6b38667038e139c03684ef09e6260c66786650c9e23dc4798f65124a19fc167890303d20d2c11e92c912a232c4469895b14c123de4d9800b0d2230d44928969222121be04083df08451fde01982d106262ff418b475995320c4c18b8c2b034246fc61c414d834217dc1bc406d80da16fc2e1814d189241dc4c944e18366038a0f7c54701c50536332806d0b86245c32a821703de05345c88ab912e61fdc9368bfe829b07bc10b866500da170c333800b029a0c8c47b894b10de13cc5ed84e10eb22e6a47bc1ef00da170c005814d0646199410b89b317b6247427988f702ee245c48287e309c22b0a482c00b0646199410b89b317b605dc55582a721ad053603685c3138a41dc0a647f7858e0c7c1898317034205640868115071505360f788f7042e199448b806d0b86247432882c7063e2a641898317121624ac0d0814d02b201c408681150ac20bbc869899703c209149648955071625744b284a1097a1fdc2eb41ef91ee01b42e1897f094e07bc58782bd14fe25ca270c4a90cca24142a0864509c125fe47b806d0b8607bc5a58973023e2e5452841ef80da170c4e2806d0b86245c47b82d902ee199432a8d6709ce257427987e312fe07bc49582cf0a8212a410b8b430d3217841ad925f24ca0fdc0a584e483df12a447b81ef122d26f607983a522bd23de48b806d0b8626f447b81b113d526f603685c311ee27ac5c889731ace13e45ff88f50bc219545c085c31f961a5a47bc06d0b8626f483b88f6937b01b42e189bd138b41dc4a549bd8b86002c4d98d3b09ce25742798c3511ea25fc2f08b42936b121c14480e292f3469c20e49458c8e27e449ac3df1ab5138632a915f07ee138248bc06d0b8620846b348f5842e1994005925f0b66190c3e684cf0826134a410c821187613cc4c3482189f613bc4b94803a0ee2ffa036c06d185d107e1d7841e8e8704dc01c406d8b822eac3328a41001601b43a189e71716085c19184a713662c245ed8ab28e8701b43328a411886199c00582170646129c3a189cd104225145438a89058e2f6c3ac8905172d1d6633e88030eb11d0e19182170e8623d42538d6709e625e43d3892691eb19944f78541120a44742f088ba8e87002c1918665042e26cc5ed84a70fc63fbc47a8935122e1d0c5524935926a257e27984eb12bd24d62538d6314ce)))) (q (q (ReplayFast.packedGroup 6 0x40cc7de859d208d23be38e88ee900f2c7c5ba433387ba0cca3bfc80709e61dfa4c3d13d07c61774883846500b61bec067820d21852616435841b138643ba19fc3d7067d10de21b855e930712ac4bfc959074e14aa4bdcdbb15da2ba2493cd93124e36321ddc06d21d901ce1dd807292e7362c2ad497187c636324b6c659109d259684f827a91ab04ec09a8abc87070e0c0a142a791aa0a9c4b248ef8bf241023f3c12111de26ba356c1fd0b4d13462ec854e867f3cac53483b310d5009619f802509a244f2165c64705950a1614286ac86ef0ddc3f348518cba214204ec0e7013918f6264863c92c30a1c4e546a1895a2fd2218c0650d410f1e02083c682df01ac21840e981d205ba3cac2c70f29004e02b80128f9f09d43e7436d9b1e0db22a2c1930a8914f614b853c8013064c004495b92b648aa126c0f5049914e60478e828403080429c495d8aaa157a4accef1121e11024a9c06107e5252e382850f207d16a62ed8f2d0b51251e4798f2a85ef42b40db80f905ee08e249ec50309f624ce2af8d6d0d9124a611f8232924f0f5c288491981a6293a1edc2c70cca0c7c10b8313062e06841a987e2859b133c38242cb85961d0c1ed82cc922f0b1c332831f042e0c4c18b81a10fc60d4c1a78357185606d2488c1c70a1a40fa46cc8d90839241e19483530c8e12bc256879291e70f7c1e6874310a60e2a427c06d0cd921062f287ec89f7140c40688d3142a3bc41e68440874707fc1d144f592ba2ffc27c897289df13d42778aa289eb13d48e944ef89ea4bda0b4c4ef09f605a2277c96d09de260a410c3dd1b0d200e1eb84648fe7017c26a47f1828200e41e6801a8eb309ec29445c58b7e25b22e0d04925f515c62ec864d210514e61ab8d3f05e604e416644eb9d5220321c4c3e307110f962e983b98bc2466a17cc11f12790bc60a2800285c301dc03841cd851208e20abc10f02850416674855e81e715ac84983a514c5021e11d82f9046901b60368157020a073407983dd05c20c0432a80870b822ad483a891881e70734082815700da0ee417883e518060f5407943b9863e07f429182e10eb2132c44842f1951a170454542e183fa0bc20e6c10500da07341ee8d550016171417084cc839b073404385c1020a01b41dc83d5180624421dcc1cd010e1704488806d020a055c10b8ba907ca205c60b884109a5073604385c1020a055c03681cd060225bc2e083dd132217943f689850a062d0c406897a839b021c2e0810500da07341ea8c03128d073604385c1128e01b408283e501e73554860408782ae0ee40368105039a03cc1ee8655010e19bc27384f3101a31345e98b9f1861021e2ee8087104219ba1dcc1cd02ae2da2079c157039a03cc83b8c48871317745399237026a15c20e6c0f3020a055c036800b039a0f744cb899312e617b45e889870667140c79585c505c312b4162c4af118507360ab894a81e704140ab806d0ad60c041f2865501e60f5469290c0820b0734170815700da04142e082c506660c7c163915320ee2fea199caa706022a02162d26f03990416170815700da0414555831f058e07f48a9914b11e504160ab81cd00da13e4082831f058e423c0fe8a110a4634fc0b5838922961a24321854f076e01840a1810d19520c5c109918d0a4e2f3425e410580da055c17081cd058a195455c8a8d094213e445384a115b21cac2f684f9122e0412162c665042e2ea41809093102e121429c8a8c839b055c40181cd12ca17044b041cd900601b417084eb0b8224644ad896f063e07f429184a124e5041639585690fe21fcc54d84bf0c52174c25e8e67009a0ccc0e6810507720b12401c2e102ae01b4332821717520c048498817090a14e44278a8085c3200c2e082e1120d24761228ff50ba9245e3b687c50ac23fca483c95b1acd0b860ab806d0c9a199c332856b042e2ea41809093102e36d41f3850f090a01c490a9281037a0b842af484f82ae01b442783019752085c40b800b0ffe0c02401c90702ae200c2754907936213ae0ab896502ae359c275897291eb12c429648f38bf22aac6119233063e0b1c0fe8a111486267458082451fc11d663ac8689245d230e0ff81f700711f5e96c852f23b10c062b586650c9a424c2d98407060118f608891228b8b163c32184cc85e3002c2c782f109a315b42b78742860319941f3921506010fa66b68ac882af01b42ec83e909a2186c309800b0b8a46d40ab86551592121c96d4157856a17641f086651e7e1f5c10b822902ae038a268c4d10cce01b417e85d90c363b8415a88ad0bb22b242ec8afd180515c657e864d0016162c321863d0c6e15c20abc157062d134633386550e0a19ba1f4c06d0bb2002c4798eb907c2007c48e83dd10a60fa409a84d287d32474479806d0bb2002c1f0801f1d72214c1ee88c30a9e0fa46aa84d091872474479806d001617141ee8d551b0e108c11685d90b16361c2118637219521be355861290ab105411090928eb33ae4005831f058e07f42a7858d05de15b43a18afa87d304340a0805f07d11a9e506827a87d3002c2c9858d07d22af21c1d0c9021d053653085db1266230a036c14d11ea241c4b889170d4e01b4494886b0a5e002c42a85030eb221bc4e186550cde249c16783190aaa120c243841b084218641e680131192089414b803303f20d6c1c149279eca) (q (ReplayFast.packedGroup 6 0x28741fa867b06b618642f0909903c204f43ca802d10fe157c27390d30222149c87582cb065726644ab89670f1e263a165c2cb03c61594172878f086e275a172cc090fba2f1a165ca6f1406309439d8bf0827b031c19483530216287406082b30c3221ac48b85e6821706ec06381b121aa426417281fd03ea07841a98329018e06cc8b0836d02161e54175802d075a0d6c1b9837101c60cac2af838d0f46120c92f813d05950cae1a983290216426417282eb075a0d6c86a81f506da458427389b11ace236c38e85f9071a1c9a14fcc27133628142518c6a827b0cac6b3410b818e42640fa81fd018204f41ed80950016042c41785df07ae0a02085c29f021514ee5f98c270e76281221bc4a317b10eb61ca821d06210c764ad831c8657256c27a8fab12bd0b2e19588da827b030447989071e55031e0dd909903ea0d4c060832921aa031c30282b3143a45841b5837306e2288416581b7026604f428681c702b240fc005806d01c618642338481090e14a46198ff71e863dbc772900f00ce1cb2165c08302f61702063c0c7027a435428681c7059601b41d6441f8a9610da1d6c32913620bce86a88ee8597031c19490d5027a244214fc5f9053e08ac39240c7818e0d4c1948795022243540e3850d065226c432085f90a4e40fc036841e818f0ca44d8909905ca030432882f3018e0f5c87082cb0c7218fc32184ad01aa496c2088d9e818f0bcc09b909903f602bc1d68639026e0304063893f079a1332063c0c701a206da20fcc330e3a41921d6c3291362426417280c10a760dcc0ac8317043a088439b83ad01aa14fa1d6c1f50182194449f87b5083d0bce09b83291362030427384cb0a0e131c17983ad0ca61d043a2861c8e831df4424893e8c3b152c3358c330bf21d021d6c32921320b94060853b06e6056421d831704421874005893f05020eb46f8461d8a960ca47ba8c3320850bce06085070996139c09b83291362187432985f907de1904179874580da30cc38e869485e719ac17947418e3a41a230ed09903f602bc19489b105ca0304328853b06e6056418b821d04421cdc8568889083914ee21383148a0b106411c443b8c3a149a21bcc3320790fbe3209166873f0ef4613432b8e3a1c9a18ecc651d96308217bca05184e31ac4cd888b18f50bce38e8c3320d10bb6055828b887614aa140d16108bd078e4fd8c5f0946306a0abc7871bda3c52060c157065203041a9928b05e5055e8d480c1a1aa0a048fa835302d6055c0d880c107b621620e8cbb916f2123c5d240c183c6055c060828105160cac17640c1a3ea078c0ab835305fa0bdc09e80c103a2133a17bc15705fa078c38283eb0ece176c41741e383c6055c140832b106e0a2e0d8850a8503055c0d8851083c70ca40f182b31362381c30c41e382ae0ca40d891f5106e1c1404c81e3102218140dd82b313620ab411c81a7035a45842138619051638d43018467090e14ec29487ef20ae0a0483041578652055a0e8c63f095a018c24883ee82af055c1a981d101f21e4a176c353219e424431d84cb05d9074684c81d102ae0bdc1a9865103760e7c163813722c20c7426484cb086e14141f78b8905660eac39b8649061608e229dce431cb638a4730872d1c7114165b783d50e4a002c42e44378bb6490421b431d83a206ec8b08f6702ae1414266880d0c720c741b587a5120d14160e882f7037645847b38157058e19442738505098e2e2415981b30356157439b91670472186418585e10516192440385610a7601b459d453b963e14ea396c18f01d114ee7ba8b7883a307440ab81bb026e14ec2c483d510ba20bc00587248a77055c0e881bb099204dc17b80630a7636540fa8aeb0a5626c40028725105e177c1e8855f21461b2229dc4cb037507460ab82f70a76133431c84ad0c8618fc406835310520b9409b813f0ca2496c18e81d106e6428c4ae436d84aa472c06680dd01c20db229dc15706a60bdc414916103fa14141a98829026e155c328886711c2117c2ef8fc7105e490481b87250e821cb439987450a7601240758ae51475219e2ab8867117600142fc884b20be41647738e8508a211ac024905290cf0dec10e8a31042e00142fc884b0aba463c7738ff9203241a471a8f4510ce09bc12f89a2937b25d42a0898085ef42640ab89bd21aa14445c482b3139a42b40ce81b7018e241c30c84cf0c060b9417b49bd93ce26f486a81fd10b3001442c49e782f6087445d49bda1aa144242cc7850bf2419c425cbb1242520fe7db815f1e4d200640085990b3a40ca400cfb30b2e3ef23ddced91f1e09847ee415786a6055c3dd832923520bca3ddc157137a078e19481e282af4a2c19487bb23ea1c143b389bd06a619445c482b303fa07ec11c81bb0f2a05ec18590c902ad1eee86a850e8f4b216441f88010f761e9408d884a93cb3dcc75e82611f4127764ee8bb693b7130c61249bd937a199c382850f00da0ca481f49d9806a008c0a149cd819a03740db48bb86a60b1c332831306e60b1c33288ba939700fc01e8002938b31142a08c5e8f273804042813f05e50b2e1a98907099a133c1e8813705961e4a47dc8fb20ce182c8084215958208524dec9bd09ce47d438249bd8652435428788ef13630d4c1638665063a0dcc10b88ba932f091452242159876150410a42eb85d60bb402f81be9323) (ReplayFast.packedGroup 6 0xb1c0038651027a04dc778823f0a862564329843d02d207845d682e5042608743018619000a2c52172c4ab0b0a03740fc852706b6301a0b4c11b1de20c7c09f8959087a194433e82c70a8608fc00380c7245e03ec109830b0c0605a454184cb24ae001438e872d0e4a3b9c22883ac847f046c0fe816b12b20f54432413d823612ac452411ba14a031c18f836d023607f4003870d03c204642bd87cb0caa0ba492b82c713b20bac22285ad027a088411583110c320d6c798413d88462c7c27387948237031c91783e9018e001c386811906da17a418f922f0d120db4003811b0e1a046406382c7027a0f842a7810d22960c5411f8c2b04260de406f86031ad20bdc2468829047504f6917868906da1c34172813d09a10b9691786830d12001c1b6870d02320b941db85918b2218dc33542e58e3a1d144ee873705c91d1638e835305ca276a1b6c00702361c34063813f06da07d43bc80070af50db6063922f07d20db22bdc5ad11b61eca1d6cd31167105a634481690e8a35a21b6c31f0e1a04fc003811b02320b1c063880706da15ec0ef83ac8af7241c08c925706da1c742fc800501f624cc7cf8ee71462132c7fc905904c215ec5378a370fba2962403c0c7245e1a2409f8137000e046c55e8591099624cc0dc470da14a0c7c86980c707d21c323e5c3b70f8316044834745915a180a386c31f0a4607f40f080c7000e1d1429dc70d0a751d160638007063e148c0fe811b03f607d40f0801b0e8a1de61d681b88e8b0edc00287448cab14ec32a87788bd314ec15c82cb063a0dbc2f485bd145228623d9cb9313aa2e723cecc4b18422fbc5de8c748ef7311460d88dd18dd0e7e1cf8bf28ef3160c311856309823082386c5810cab1de47d58c8b17e61e3c6134575900e3202172cc210ad20b922a1c95920063bc217bc1c70caa0bda1b6c36d0aea150c0c0809b17e62fbc57c85e317e1046e47387b3103e1f4c439811b116119ae0b586890ca2204c2a741e3988a263c0f1866789da306a32bc957132a1f2c4b3465586a630246128bc7152230822c0c5831be6158c643457593da27dc56589f08a87294c52c8a5f09932fac92442b985722db225ac9ff0b7a27ea18bcb6d16c2150c5b342b996c22d9c59c87cb168100ae1ef8d8c800f245c015800700da199c18f81fd004a1ab44a54007805605ac34480070a9d04f60308a96800f00ac0fe831f0a4601841638d3f24ae05ac3448a1100da199c06384c913b2302c25a814323960444086882f22960c5418b8c2b04260de406f860315920ae411d8007105210643c588fb0279132601581fd063e148c1638d3f018e0f5426583dd12b201b4499879c8057245c18f802b058e0d3c38642b584ae465a068c13f17861d0a015c0d10056176c06386130f7a2b242dc848117d905a615a90968057359c18f865509ce031c89c8169127a00ac58c806d099207d40fd88530ae913266b3831f0caa139c063913902d224f458c806d099218e42bac4cd076e43a47df8bae82d3359c0368169113a158c2c086551ace139c44e816900da132431c8ab70999132691786830caa0c7c29181371ace0b1c4ce870f09ce083c18f913900da0b1c328852324ae195c018802b0aea19242648423044a001c3bd84f30f811956036883703c2195433589631e42257a1f4c68907d120de9178689058e0c7c69f80d1018e0fa2408c06d12211e765eb8f748eff10642674673906e184a11fc2c71a7e0c5c8f5823e8b0b13d40fc83110aab068c8b344f5a31a149a068c9171ace01b418f80c701a2024c6c7877f12320da2068c0d103f607d40f08d6709ea139c0368853099e31741db88670b0a2c62068cd67018e0c7c27a84e7058e148c508813f026e242c0ef881101a20354015879d123205642aa817f0abe13348708169170619ca408c31f1ace139c27a8523027e04dc48580c71022219c5eb80fb2352084c11d82b91416157a485c4ab101a14ac1d38a2b12b2083c1eb80fa913b24ac490479d913a13cc3ce4657826e04fc3288039126e204227ac91709e908fe1638313018e148c50891bf1215077e1078233019608fc8df807703bd13d66b3866712be13d44ad86571afd242e18b916b04611ed680e87b487a31a0c34483d10aea00e432484c906050f461e8900314d1241e6408be918fe2e7c62f48f3890e157a46dcbb70bda2eca45dc5db1005222e59f8c248c3f2edc5bc842b1739150e5b5861f1445055e4c78c1b188a3d5c4fd406f82ae01bc0ad854290cf0f343a1485d89ea29ea0f1c1e3131d21664cc85e5133520de45c8485159120a60418419105120be51a92309053270c0da4811827e2a823dac7b50475201e590824514c91ed650d84648f4b46848b343af875e428c44447a39e9e12c4293479597aa435c5e34793a122071a3c3cc25132e2c0a2c0c1e10b011bfe02086fe8ecf033406786008e8b161429d474185120ae239dc5e5184d1cde51e84c08e5b001438e85f920b11c960028a848c3b37cc25f453b9642320c5b0836f18fd12fe6128bf1254e313a21bc99b23c626521edc5bd13350eb642989468197037406582b886db26644c0892d131e255c789890c86a728f425f43298b7a29aa165ca710a76266a09ec90b1356290c52e888b14ad02ce2d680b282171c7482240c786a6030419480c70366042c0d8930f0566))) (q (ReplayFast.packedGroup 6 0x138e5678a5f131231e49668b1d048a31ec2f28c3d0cba1a548cc85d50a5e30cc3578c1289a31e1c44543018a62138a08dc6650ffe085c2b58ba9102e496a059c0b3038e143408d864d0cca0e8c3ff83010ad60fa450484d082374b3438e85550fda046c52940b3a59a02cc33287ff1c26085c2b5868124c102ce38e85ad0fda1a540598a53189e2c44297891c81e7199407991368af7016c38140f3842e03ca2aacc8914e2322c966871d0ad2090c596431d8ad62ea410b915f090a0c7415585fe863b085c2b586650c9a2ea440b880b22be121482d88c3074a162c90a8252858b0c7444882c524a102c6101916301610a2e10180bb05150096332802485a7291409489ac85a3191c16882d30f9a133c1ea81408a9f08fc0fc4443a14a253408f89d0887b26b408f890c884715dc21e8007214a283c0518443084510f621e833e8a2f145c52c4543923e26ec7ab8aba86530ca45384517935a28643d38a528a0b01c4864815889f70bd435041fd8a8607f2221c2b3042e05ec07c8c3883fb0acc2bb829f06e607f430c843d209206da0fec57703fa110a14fc2b3080a28744e690ad0c06172a0fec2b3000e0a7c0fe84fb0a0a106410785168a87069c1aa8a1d06b60acc1638c330c32178434d443d936619941f48217000e12c44298039040610f411b853b97c6133a291c55b18f642cc63a42e598660b9228bd163047513ee2888a82861b24d4327830d046507e633181f889eb080c11944f38c8610ea268c54b1866418a015c13b0055130e321864724b512fe2aa82c6896b1c0443544b1842e199400f808107be1c3c11b8647016110f6169810d0879128e56f85bd15b51236567919f1559110e5c989d1173a1e9c57844238e562b6c56e8422887b085c6a844238bda287a012c0251aa10a6614c823701f6014c2694405842e19943cd876f231d0fae06e80df0c050fa601982d1041e1c3a1eac92515410f46870889701c90ece8b4807e875b25e422e43a9814a481a1c1ce03046d0c7e18f903e86db18d428b428187ae21ac7958a2f07660a021abc3b705b7140c16d43539936458a03ec6b300f90d3e0f48264867f0acc30c886b0c36179c129432b863e19c2190c2b3243d0c7e480895f24b219a20d0c1a10fc50c762568780862f1fdc591421b85a6086a186c00719a5016602c85a485ef0b444344013879a004a177cb631b250ba6255897f03f90b6e4068984849f289487c80ac8247048c12742cb84f60d62163c4ab08750ae632188d509a50ab62f68e20853f3bc43d2880c851704ec0c5424f8cca085c0798b48847f066c18841fd83c636320fdc64d1a8d07d62a587ef2079078e17a895883bf13c495041d795f210ac58d4031806236420b5c9810856255a0b4cf5b016904f60eb871e8273110c63640d183de21aa063c971130d00c65a8890309e62922003c917000d0096086870e800f0c8409e8031004a0d5c00380c702d648bc0f080d103c504ce258828a81a3176c45f813306ae48bc163831f0b72034431a870e804b00943de803081a308748cb4025800e031c0fd8025047e00c4003922f0d1204e42d6871d03ea034209cc02503be08fc08c80070e3a031c18b8169063a04e4514836f1431077e0128007063e00c435687050a1e23ba068c14305b648c2012c0d103c200c40128007018e078a09fce150b9d0346018823f058e0c7c06380d110921df40ef874281a348bc11f80070e3a00c4068833f016504de2d6869481a348bc3448031004a04fc09b80070e3a17e4163831f0ca2001407d8f71041e220c1e887b51ff20c2c2658725253a0342012c1fd004908fe063831f000e148c0fdc1e103fa078e38e831703c616b491441f580c235ca0f1cb2716423eac596416994f60a7a09cc1e3096a16f46108c6512b6128c4ca411b98962c442f18c4e80630c7c01882c91422046c0fa86f08063429408d8aef06ae05ac0638007245e078419581f5117e04e408c8031049e08fc16584b10ef61e7425f87d7134900c60638007063e046c1ab816b15de22fc91781e1206e07ec01881690b82157c21381ef044208ac188861912321e620f7c9150a7d05a60f0853a8063046c32880c7000e0c7c163835702d62bbc45f8119245e07840fa903703f604cc09c84e70572170401886730d020b2c0f78221045605a44828619052a13d20f7c41d055a469c1d78639080a0c340f7852c85970d4c62b8b76806317040f083b712a60ea457584190f8200c4202852d055a07ba15cc11b000e2bbc1ab922f03c205ac063853a847f031c5ee41fb87d61c143cf850f1fd216042ba415784be28b208dc11b027b0d3c757411ba14a08fc08d867d058e19441748543027a07f40fd413d800e194408d867d058e08fc1748543027a031c917868905de04641f485ad05721c7416581570d2e195c1af8c571e362c42177c54f0b1a0f3c3218eb685d3046c11f86391d6e0ba44ec42eb941a149a174c11b027a031c27d81b8847f0c7c8698523018e001c0f081fd023604f411f83e90a750b962d68698847f031c255838b037107ee0fd8382827b429409e416989622464513413d800e04f438281690f3e08fc08c84c3170908fe09e831f000e05a43cf83eb0a1e1c1429181e1206e18742ba8fe882d304f408d867d063e0b1c0fe816b05de1a246058590827b046c33e80c7063e) (q (ReplayFast.packedGroup 6 0x4d40098039075e400c441813121aa0c8c987861910460b1c243806f00da0b92098c17721aa0c8c1bd85f90912152c176813102770eec38e4131a0023f8476e8f9304de04c2080c20f01024354191842702020d540d3801307aa060c50e8417259a0b1c441854b021601b40b44101884e0204107885305ea19048568527259a0c8c10990d511060a7c96684110646180408040b78c9e020405b820f016a14ea05bc8530efe006a03fc05f21aa0c8c03f8665042e05ec1f48237040612c40b9407fa1aa0c8c03f80b7027605ca0bfc38d120905ce0e3850d259a0dec1c68fb70622407c7ae84351fb642bc0cd8ca682770c8c05b807f0c9e02d409d838d06460c442cd810d034e0c8c33a413b871a0c8c188819b02b2134c0199163046d02de03f82b321aa0c8c10e80b7023204ec0e3850d207e3e34036877b027b0ca40f484a282774b3405b807f043a083c02f8883027a069c09d83d5099604d401c825b0806107209ec2b121aa0c8c649813d06e605ca09ed0d5027905ce12d890f0776152c61987bb0a2d04f617a82b3064642b4320842707de422c2088101817e01b4106817e816f01fc10e82ab21aa0c8c1bd80b7038e14346e4903f1f1a3c2c036887702ee03b40e5838d034e0c3c0ac901f1eba04541e092cd1c9e3f6a076ccbd121902de966807f071a01fc441821d0566435419180b7034e096c16384670a96042c03690211cda410c7ef8f911e1e0664046827900961b9a05bc0b700fd02fe191810a816f0acc86a832307de0eec085407f864601fc11c40b58c72130a03fc0b506d60dcc1b8805f21aa0c8c1bd820f061204f40e3850d1ffa39a4799807f028a03b402c81ad1eba3b5c071808b031e00f42338cdf04ea09bc82092211fb501fe7348ffd01da3ccc08081cb017e065c03f903d0d7202dc243871713c20aa2085c5f90a9630cc085413d816a0e1c185830500be0c8c09e820f06460a2c11d413d8c9e42b4444823b0a7e107426283cd027902d619182390646017c86a8213016a05cc0e3850d203e3ff47348f3301da09cc0ca8101028a06b47ae81a701c601640458467248a3b5a080cf331cd2072c78585fb020239f20bfd03120863cdc1b4917f09be2c320b9c323016a05fc10780b1047502ee4b486e9024a25da05ac3230336056400f820f040608ea02fc05f042e05cc05d832303660e3461c405f82e602ec19181b3071a30e40b9838d017606cc0d890d50646017c828928b2352021402b8023081a02d426a870510f641fc8128ebf1ece268205ac36b06120e340d883230a1e15746c6806f00da001444181c90aea28b42118443048101be7ff8f911db6098c05a405f817605cc1b983710366038c19190d5071a083c02f82ef11e6186202fc17306d60c241858305041e0e1c1c680bb036606c41b9837121aa0c8c287855d15aa102c0fa876508c60ba488a823b0c320d4c1018c1102d2017c0368b7900de25320fac0050476410c79b903103c2137c5c58f9d172505ce05d8323035605cc33282170f361dbc0ac4173817606ac0b981b321aa0c8c0fa91a9010a007c0ac831102fe084c11284cf01c6094c38288f31af621ea0fac0bb035605cc19190d50aaa0acc1c8800520420a8c966825b08ce07d40c88f608aab0c8c0d982530aaa0c44118c23102b2179e019801f04051556191820f0426038c479861305df21ec382823b0406458c3f942e19f6611dc7dc4173a1aa143c32780bb03660c8c0d5855d05de05cc332821705c21e6a177d1a9010a205400f855482e702ec0d5832321aa05cc159825b0722001423390212086066415192cd03e90a8e18882370fea05620face6d110608747ef8f91011a09e402086e682e702ec19181b1036643541bd8395069a46540b941c99fba3b048724173800a40847ff8c390476410c736827301da220c2bd819908da01947ef8f5b011a440205dd0d5064614443c281f502ee0d54177817310f61654332821707d20c8c7db836b06e20dec1c68ffd04e2082c35a87150176414494581c881773edc7fe82711cd208c407682a3217202ec882417386e60dc40bb832306f60acc0d68ffd01c605cc734905125163b5c7c681310bce09bc7ed417388ce3ff4302837b02e63f6c2f3c36b222905ce0768065011a05cc13791c31f6e1c4418487631e66063c7ae42ef8646101450e887a83eb43540fa82ef06e64482177c3230f0a144420285e883eb43543c2851106460dec2f3887b05663ff42f4835b06e20dcc28887851cd242b4320888f1dae07d401e82ef0f5e051435c8f0b0e2e21dc65690ea8bd3407c4e690ad0c8240f434986032081179e1918665094e0fa420285e714423f6a2f3c40506e60c8c10b8fb706f62b8435a8715074206dc07a8ffd108e3b5a202c323080917060d881c68b731e4494645a598de31fc6228a3f19051646948899a85730f7415c858a8aab463c0bf84d289a3469c6a6411b8666046c0d884d08237193408d44d18b22435496684d118a2266c56f8543a332309a268c877028a15540d980ad000613442a183472332294c04d89ec868f0d1c48644d189a230822c8c7c50bba0f644aa4585a14a16b4516871d0d2a14bc2c28c4b164e321c2a0891d18c9161657885e3176d16061f180c70bba06cc6498464868f255c0a28877015a0d1c47c4555953a2f1c4ab919917a9) (ReplayFast.packedGroup 6 0x149c25988c282ff14948d1817f03461764871417f88fe025412b417380d6023c238918682d316f41e241578132485a09ec86f083904c60e980070405046e1ec82fc8203179410c869b0a320cf2068c64d0e1102fe28180e4817b2434122892c816702b4523915c815b11a42258770811b03c48f98449015502068a4912b09be11dc192914680bf103c20680cf0fb10096012805f01660eec19180ac80ff40dc494405f877600947708323004a193402f80b501024354046807f0aae0c7414c8e010456033c3b3840f0e3a0342046c50f0e0a06c40a288771e15020686a85110f0a3b8486a8323063a23ba03fc323004a017c86a807f047208dc15982b103fe0c740d886fb0b02020417a840d03c617e438e84451cde3ef48238edd206640ec2ce88568103193405a84d30b121b2a02fc025041e085c02f8221017a02041dd808d0b4e0eec86a83230666208442991a3021502f6112821720a228c419192cd21aa0eec77085f90e3a1c9c2c28a7080bf009486a832300be02f40808145017e01b40d88910817f0c8c05690d50b82143477080be82030ccc059cee10776435419180b309c502f602f802521aa0c8c05e850f0e0a05140d882fd102202fe191821705e502f61dd802500fe06c4191802500fe4b3444190d500be085c05e82b3043a286c2c081e30bf21c747f08f931dba098428b40bd804a017c1078323047607fc42980bd0bb246542e740bd864601fc96682f51106435410b858108c63adc2fc80be80ff435428882c51dc2074202fc217004a017c03f83bb011b0c8c04680ad9dc2046a046d0d50646071c2868ee111dd01fe012805f07760f746c68333042e4354191807f0566042a03fc20f064608ec0ff801a80bf009486a832300be143c3828f0b00fe0c8c098407fa1aa1c142878217064621dc17e88ee80bf0eec02f81b1064600949668883042e435403f82b3043a29cc23185f90e3a3e4c76e8fe104c228b203fc323004a4b34441821721aa01fc11d857b07ea21d42fc8a2d22e61c9a03fc323259a220c86a8efd1e0608ec2bd81570005017e86a83230a221e146c98100804b01bc012808d00fe0094037805f027a020c0b4837106e6038c1c68467259a155c86a81b1077621dc1918f0301e23be41b8837b1b06000c11980ad2172070477e80bd048e1c1a0b4c13d064601fc966802500de017c86a837b036205a4159810f0622289c6798173215e00cc2b9815923ca037c84591fe82d3020419183110356056401984f4827b01fc012806f027a0e3403f8610827b0c8c86a837b036204f40b4810f02e73be47838eef086a3bf20b4c323259a0e0a09ec323062206ac118407f804a01bc02f807f011b06c40a2407f8426083c191855721aa0dec03f8083044a06ac0d880e308ce02341b580ad021f0eec43b40ad9e063c3c078860d0af21d3438b91c314423bf2046c32300fe08940d8822121aa094c1ca810f1b06186c1a688770006220c7818f0f0a7a1834538407f842601fc1918217041e4354056806d071a06c409e930f1ea23c3c127808c827b3c3c7f78fc5054d02b61c681b1015a1864301823b22c6121420e40ad90ee3c0c1ad8f0f0c1a10dc56f854318a101fe191807f015a01b418f410f80da0caa056c3230362085c10990d510ee3c2c4ad80ad0566087453d8f0f1dea16f407680bb8cce3112056c3231e1643540d582531e06138430d88f3246a29ea03fc4e71ace01fa046cf5b0f1101fe19181b10366435443b8e2b00fe08747878ef5035601042ab825b08ce03bc3db90530d7611243a780ad0936000c303844d1e221204784407f80ca0c8c7838cf30366084c2ab81ab04a63c0c0718fc70aba119c4418f0d1dfa0664046908d1e1d0096191806f0aae017c86a864f0a0606c4168807f017602d401287cd067e0504086831106e20dcc270838d10d623cc241813b01a340047de904703e240ca05dc32300be01bc28181b100fe43541098217067e02ec040822507a206ac96688230776138444188f3121e02fe38e87270a2d02ee037805f042e140c068407f871628bc31c84af07be0fa43f8406fa1aa01fc03781c70a1a02ec8d98145022202fa080c131083d02fe19181a7207e01b421d841e81770c8c02f90d500de14340e38f0b00fe020405d80bf056608ac7c6903f00da04f42d240bb864643540e3850d0176372433289b3080a0fa44fc837309e6282205fc32300be4354037850d038e01fc04180bf02020dc41b980e3021e4c3c30c8233066a121420d410fa1aa071c191850d021e04c6036903e821f0c8c0e3850d11dd02ee2a580bb207904066e480b5062201dc0cd843b00e22d9420f40bf8646017c86a806f0a1a071c7858dc900fe0204107903f00da21dc05f830506160c2420f870b14120ebc01c83ab083502fe1aa81c706462874291852f0f4630ca037c05f00fe0204191806f1366085c4fc8025016d01be02f807f064602dc037822502fd01be191805f00fe435405b806f259a24141b980bf261e0b1c1dd832303fa241a05fc10100de0c8c02f807f21aa193c05a80b7120a0dcc1868653058e213c05f410180de0c8c02f807f21aa193c05b890506e6166c460835b0102050408782c70ca6213c172406f8646017c03f8083016e193c040820f04260884429810106b60dcc1b5830506160c2407186490b5e))))) (q (q (q (ReplayFast.packedGroup 6 0x35bc20d8047830e1a2c126845b11c9004e0048d6f1ae2004c8288417000e3edc02c8ef902ba3c9c0cd8047030e02848dc8159016a00d42af84830d161b243d4852a814300246b8801320a2105c00380591df23edc0ae8f27008e105426a81b10f25011e0038091004a426a009c0090026458477c401790c21eb2009ce4d00263ec4077815b1e4e463c01a8f4d1f76005c67491a70d563ee47da8fbd0a32112c8ae8a4704a5005e726815b1e4e066c0098fb1231e005c004809105ea101c10d8033913208e200bcf4d11c233f40e08fb509063ee428c85370165004e0048d6f1ae20e948b08ef902c23edc2098831016a23848be8fb91e9a14b47da85191f7601b48678b9c8013005c7d880090066037c0238e4d107e1da475e80331e9a067c7dc8fb3008e002479384df028e3ed400b8fb11c9a20fc0ad8ef9099601840ce8faf0026037c6b78d71014205240c281a70b9a032a0a4c14313b204448a640478066067c7dc8f4d01be00247938013002e3ec475e82f5102a015c11580851f6e001c7b9841502ba13647d98ef90c7a011c0a283d722ce1dcc7da8147889a210a023c04701be05dc29390c706ba3ed2019c0090026005c0198fb081431a4c7de403385ea0c441c681b502ee3c9c415833100663edc41f815d1c9a3be48d484151e9a3ecc26d879680670bd41c681b5000e0a1c07d8e4d02b63be41458d1500662dc2004c0171f62004c0e98e4d028e002475e819b02b200b419282f51f7601b40508fb501d220042da81491765074e0cd8159005a00cc6b78d71016a109c17a881504563edc00388b5004a06d4267818b0fc227944d4414780123af4009819b02b200b419282f51f7601b40508fb501d220042da81bb0cf61afc0fc40a1889a0282004c4271df23af47a681790336056407f80171f6200242098415028e3eda004c49311c23ee40048fb4828f058472640e98512120419c40b1821a0a2a009cfa9002e3ec417a80070472205402b8fb7187208cc0a38f2702ba3be431e80130282051401983dd0161004e00b8fb1102a3edc20a8fb308d601ac7dd860d00163af47a6818f01d23e840e980131ea6055433d885c82ab41cc84889a6828f005c7d8823905ea30e47d48fbb0c1a20547db814707ba055484883f5137105561ee867b07ea21720a3c19b002e3ec411c82f5187210547d9846b1f523eec306823300ae3af40758147036e06d42ab837b0af21d3438b91c302623e820a3cebd002e3ec411c82f518723eec00584271df201140cd84151f6611ac7d4860d02ee035c22481590066004c12c40d781d60d9404f40a1807a1ebc35991a501d6027c829817722ed005e75e845100920edc00b80a103e6035c04a8fb508be0e6c1e18007096e00b400e87db028e049477c40d7852e39340328451009203ac192815520a61acc35d86a30aae46943a7854d0ed6125c0bb8605074225840c68faf060e035c13241f3802e393475e87310609028600b8e4d1f523af417984510d821d2c3b58c71088e097c7b982ed1f79005e75e801700aa014c7b98ef91f7615f4228804901421be48ef8dd7051e0f22050c6c10a9a05e47a6401785ea021475e8451009203ac7dd80a104563dcc2be80171f7a181c129874b2306477c3b08783079217247d984f9082e3eda00bcfbb00160bd404280a1064a3af41158f731e9a15f4003807508a201246b78d7111363ee419486f923be375c1e48017073212dc0f98fb3024a105c77c86d3115d0ca622880eb0d821d2c2a6849502f215640b2432588de11b47de889b1f710a3e00b812503e502867dd80071d7a3ea41198f4d0c1a002c22880eb05ea02841048447093a125c7da8fbd0aae119c23680271f723ebc14189cd051e05dc3798fa08143114402480eb0e961d248ef91a50a9a02840bb817904be3be47d08145026212dc2bb83c8863f0bd4376431d81163eec7d482330c1a023424b827304de1d247d78fa1225e074c3718a20861f3ecc7de88011b5e181c2f840fb8832015c07d822b18710c3622886cc8617001c0a24309800e051a182c6bb10590be62348fb484a711bc12942f581f203f411c42f38d4620b2177c77518e2097c7b982ed8fbe3e82175cd051a061a2a174c32306390b964e982fc858b095c8ca41179ada11e419c811682030d7c080429f9622300492a8aba8533127c295897c837706ec5b38a6b058a0a746448297232e29ac0038adb053e0a644ff8fc917dd0a7e14c829e85a321b400d42c583760e145b342a389ce075214cc299164e0b0c0dd837f16cd0a6614c8c8503762d9c1af85a30546097453542a3837646ec5b3429f858a27fa0ddc29903760a8c5338b26837726541688c75037631945658c4a837704640dd867d053d0b460d889ff000e2b6c16282a3164e001c5338ada858b047c4ca42b18b5a1a5a153d1f10ba50a8e003867f053f237c0124299800e2b6a090c299135e048454042998fce0be44e4428b8996448a13cc4a315ad096e010921084a7181c24b424f8a2a152a123c03913f23102120d039089a3b6a118c0070049084e7a98f7683fb19b432c81c083eb15040e041e3a14a2dea0e4cdf91765070685283bb172506ce59b835f15e105fe2ec9247088a05fc1fa41ad8f0a3dac0e34199939601e20bfc5d9035a16342ec9247012a05fc0cc41ad8bb2491c32182ea8333) (q (ReplayFast.packedGroup 6 0x47ec8b480ac80273ec4007cfb700023be425d80092122051c4b34001800203140078111099a05a2000c00f1f62000417a80b1002639340738c931d79004e02980070281003e0248169096e3ecc0628fb708d6003c2ab8009034e070427e867b07ba1d447dd912b00261002030c47f087e37742248ebd01d61252024c06105ea02740248ebd01ce112422680ca81cf002441986bb0e9e1acc8d280e7001e155c24a846f08d23ef47da809505de0c947d44049801204e472680ef0766012209cc06105ea050a024c00105ea10bc007855701de0122062c0c5037e061c09c8fb100c2132c1d28c7d15f617743f54139830e031417a800f000204e4726815108d205220dfc2f50002324a062c2f5001e000409c8e4d0aae3ecc0c3846b01de05447d884cb037e112424a80c50e9506fe0a88fb101de0004007855700120bd43908afb1d7a0e9c4198fb50d7611342d04187801e140c0b4c00106150546000800f0aae002405891fb22d21dc209ccb590a060c2a000c00103063af204ec1431c990126224845705f21252006cfa1013a3ea2000c00100923ec40bb800f1e9a061c72685571f76063c01e80e70012012c4198449089a1ac435d8fb506ce1d3c90785150ee622ac2338fbd0c0e126a000c0491f6205dc007800905ea03ec7db80eb23523d3420a8fbb1f66002c23584271e4e136c0c78107001a00040a8826d218e200409c888082871054042404981d6061c7a6804902ee0024228809f08ea1b02025c83301ce34b2021c4ef0919003e0078fb7037e012c0b48fb9033e010c17a81430841071624380e2837f05a47dc84830d1d05a60b48187884e3c9a0b4c00f1f6e13642ac800912d5050e89081bd065e170207fc10d00a60c22062ce4d00123242058c2f5089211442178ebc801f012c021800905ea003c7d880610832104c7268fb301621b3c0a181bf1f7203fc79384df064e451a058cfbb001639340778fb3001205dc0c18ebd1e9a00f441986b10d660d9c8d2809f1bc611247da83a71ff6080414580b101fe3c9c0c7808102e248247dc400f80860bd40628e4d001e3ecc7dd8007073211ac0a2817703063af402484510a9a035c0d086c103b2477c0b440c580120bd48fd86b1229203140db819b1e4e2bd47a640c5801205dc0c18d2f1d79012e025804305aa3eda025c50b008700240258943030e3ecc0e283a500863edc0258559018a3ee20e2c1c51c9a010c7db804b030e3ecc7d8880d016e00248fd86bb0e9e02b40a441c580960bd45ac418780863edc02581a7038102ce6c1845e80973eec0218fb7001202cc0c383dd038a10540e9804b080e07bc2ac868f1f7107be036898880973eec7db80090a7e07bc02580df1f72166c26c8f2683a719e405081ef09a107167dd80431f6e00247d981a7212201b44ba41a789ae136c7dc91e91e4d061e7db80091f62203420d90891f6a112c4a880b78ab242dc7dc40b38086234c0504043896e002417a8d6f1ae2132c2638fb1016e141c0598449008639340078fb31f76061c0d081d9100206147b381a7046632842e641a785ea12dc26384cb1f6202dc0598449008639340078fbb1f6606840ec80090a0e061c0c285db117106861cc873523061bdc3a58dd71ee608ac7d480f10c1a1bba0c2c18524e2263a0c3c5dd071240720c2c5bf07b5010e0048d6f1ae203bc02191fb0d661aec37b874f0db60f0c1e48fb3072e0e6c7da8fbb012a469c129857d1f7a3dcc36985ab0fd102de0c28449016d06162658fb1096e002417a8b591c9a010c8fd86b30dee1b6c1e18fb3073605264708fb4816702dc05980090a0e255c0a3c06d1f7502ce2658fb105ea02ca065d29f1f6902de2658fb100120bd449d80b388a23db475e40a18012152c4b48fb8809725bc009c5c512e9002600980090142360c0258e4c8143067411f404ba2c21c0c77c801f02b60564793401380263ecc235800905ea35bc6b881831df23d340258e4d02b6058401f8f271f6e066c05081bd016e02cc06580b50a9e081209cc4811f69032e0c380910342009205bc19b03263ee48f281150876152a059ce4d011635bc6b880b3112a1b2c7d78fa904e61b9a059c2f5249d0286004818705ea35bc6b8868b0142493c7d840a180123d340c18ef9009639340b08fb70aba3ee40c9855702b63c9c0cd803f0026040c0458fb3073203bc235807b19be414c21886bb04da112c216874f111e3ed424d84810bd63ef2025c00903063be47a68103030e05dc0098fb308d60bd46b78d7100a2012c0508f2702ba3edc07d8fb11f7602cc2ab855d1f721a2c26f883b0a8a460c28c874b1f6a15e422c8d991f5102ce0098fb305ea00240c18ef900960284793815d1f6e03ec7d88f4d0206061c5cc8fb909be20ec39c90a71125012e004805103063be47a6810302ee004c7d9806b1ade35c405986cb071a08ac1558d991f5e3dcc15b845b0096485c7d881c51f4102ce7dd837b1f6611ac0358fa901e218340598fbd10021c4c38c875b00da171a059c187030608cc7d480f11df23d340818177072a04e457984491f72064c18e40a1801201440c18ef91e9a040c0c3817700263ecc235806b05ea35bc6b891b9014203ec2ae8fb11f763ee41cc806d03260c3c18f80b31f5203c418e40b38b9a1d02050c19b02b200d4004809120a2060c6b880b70026) (ReplayFast.packedGroup 6 0x3e82022c09d0671003e00480131f62005472691fb0d761d3c358912b0d4603bc03280451d7a003c0ec804b1e4e463c0cd801f1e9a022c02881931f7211fc34f405188d6025417a918704da038c2408fbd0bd609d43778fa908923662025c46b01ce00240098fb1002a39348fd86b122921a8c077806505ea451c7dc82831e9a09b4045818f230d00560228ebd00263ec4007809505ea014404284171f663eec035839908d600540d080e707fe2004240802700963ebc8a480571f5203c46c18f4d02ee064418e4057812a002417a80e911363c9c8a38fb880970e640008ef9009a1ca43a38dd7078a3dcc2de822b0dde03c47d44015808a3af4028831e8027000477c8013002a3af2009c2f508ae39ca007c001008a3af400980510096003c7d88457082a0182007c001076e1354007404b808a3af4009805100963ee47db80011df20bd47d984d700ae02a422484571f6220ec93e881a80af012c7dc8fb71f66135c17080011df23d3408180451d7a00240bb805f1f62115c2ac85450a2a3eec45588010b6a25ba009c04b1f721094009404b80023be47db80451d7a012c22b8fb10976013426a84491e9a040c00482f500ae1bec0bb8b130daa1b7436f810906ce1c5c39886b705060f248fd826d0aee393402d822b02623ea47d08fbb01e22ca4306837f0551016e00080451d7a012c22b84d51f620bd477c8f4d0206112402b86fb02ee00247db8b13009a12ec36f873107923dcc2be8fba80af000477c8fb709760134004805100b639347b991fb0d661bdc36b83c9025e07a447f404b8096008c506404ba3423ec4292847f00023be47a68103008a3af47db800905ea35bc6b880a902ee2c4c36a836719ce0ed428a8171031e06447938cef1f5d004e72680ef002501160008ef9002b3d340bc800c80273ed47db85591c9a00240008ef9007e01e435b871b002623847d983bb09ae13fa009ce4d1f6e000477c8009007e01e43589149104e3c9c0cd86bb0e9e15642368421015a3eea006c0011df2031400980011df20114004800d002a0e9c02b8e4d009620cc22486b30dae04b425b8081046e018c21083ec8103000477c80450012005402b8e4d08aa012a02bc013002a04e402b4061874e45148444057802600347db801500023be402280091f66015c2248061025a1b7c3ab91a11f72135c2ac84fc80c3015c2248fb3002600347db8015074e018426b8a0d1f710186040800d002a004c1d38057089201847dd80890c0e228c7de40899f6611ac0068fb701d6002424d874b0ea601b427f4061896e3edc2ab848f02a9015e7d9846b001a3edc00a80eb00023be4022800905ea027c06b86c10d8e460c36c874f025a12542ac84e91f7210041418fbb0c1a20041448fa8802b003407580011df201140048fb5089a027c36086d9025a004c00480011df201147db8fb5089a012c7268057096e03ac04f86c70e9e11a404b849509d2431c7d983a5082a0fc467083ec801b03ac0008ef9008a002400a8e4d001a3ed46468de2801b0054726801301d6000477c8045012e002406f8fb30332012c35886bb089245243a78089001a3ee48a38f27231e04542938b32801b000400480eb012e037c7d981990d761d3c23583a7012a0034030408981be3ecc273848f0196156a00ac0fb00273ec42a686c10db200246978e4d00023be402280b91f6e005425b80e7025602247d984170026142a044c54d0d82477c8c186bd08a202240358111073207641e2869d03ce3eaa073c0011df203160818f4c802b153436086d901d601141868015025902e62a686c10db203ac25d8b13002a0c32040c0eb00023be4022800901ce3edc0408fb10976153418686c1002a02e2040c60500023be402280811f6a113423480d6810302041d280e71f6e18140008ef9008a00240628fb90ab211b406b8661089239348448057082a451209cc41511c1031604082f50506031472684150bee365a062c09500023be402280091066012c224800d21110206073860501d6000477c80451f6611ac06b8449089a3ed404a83a7141a3ecc2358fb70c0a00246b88fb90ab2198424d8e4d0e8e0204793855f01890446235813881cf039c30280eb00023be4022809702223ecc20b88e11f6a1134234809f0d7a1b1c39f874f093220542ab841711c23ed40048fb108be457428a854b1f7214c44a741118c0a000477c804508d604447d8813988a2035a088c0e701f70bd407d40e78c0a000477c8045001239346978fb11066012c35886bb089211343a78fb5012a037c7d980cb1f724804006cf4d0a2a0032065c0eb08d6126c004808101963c9a06fc41311c100360008ef902f2040c35886b306ce46940b880011df205e417a819303223ee47d7847f117a226400640cb8892155c0cd800105ea056485881b7003e31b2062c2312371017e4128d1f1625004e17a801300be02c602b814280bf004c1d2855700023be40048e4d007e03bc02f840901be119c7dd85fd0159017e72680ef00023be401f855700120bd420980791f761ac435d800b22921d3c02f80ad08ce11bc07181cd1f7902b600582f5093615e43038fa904fe3ef202fcfb700023be40cf8fb9104e066c793401380263ec42ab855d1f7211b40568e4d082e143c7a4805e815b00248fd80490d763ed43a784550ee1027614282388093))) (q (ReplayFast.packedGroup 6 0x4afc5c28d4d095614bc60b89a50375007e05880c5059e007c2c7858b03ee1a2441e86f10b1e07dc0ff81e105a20b6409082e2803f429406282cf0c9a190c31b801f01aa164c3448a92803f0b6417e8d8703c20b8c08c801f024103562b585f9109618dc85280c5059e19fc32680d501ae411c800806d043a06ec3ea899081af08a410f901900da06ec20588b681ab17e442581e301ae0c8c1dd80d481af411c59e806d01ab2cdc14e8a2c819717845d481c8818b429406580c501a701b40fe40c5818a2bc406989d103c632140f080d5213a06ec1b781b1166d035657882bd10be0b643408a2d176e00940d98e5e81a7299c08f894c819703140f183bb176e02e62f280b91749031685280c503c232141dd8af0818b176485282fd05b23b841ac81fa81731fb40e040b78252473c95681e1076e48da05ad2ad076e223417140b1a14a2c12056c5d905720bf2054cab112da429456740a1814201b44e08b068143429458e408f80da0054045808f037502764868a0f024a2912047c1250309022e0368c14810b0af44c180d905bd01f60f081e90b4e317a019cd550a0e26642838d55000e00cc076898f0a0625d44c4856500fa2b34045407d8a0e35540038033131e021403e8cb109f6109403b80bd165d022e01a808910da3632044c98100c241ba019c07d10423c7c1ee8032810b140c2838d5500fa001c3d08079006a03b4642809912590206003803501da0b8a03ecd550a0e140c4c4899b12ea21044cc40798bb20ae203bc04912c901a6284832e806b00d403689c11225018e0fa8b9c80c305ac4cc405f800e2a3a02ed06b0b19012e2ec80630c3603f402e855d214a001c11482b3045609245b78caf0096017c08d8f6680971764309804b09024aca025c05d03fe176475c807900c6157447a85d90c360174114822b04922dbc61482b3000e01e407e806106b2012c2ec861b056635b2030c07900ba018c2ec861b045208ac1248b6f195e08741598c290c2646d42ae84e7214a19342bb860513e606a44408d1505fa12142fa807705ee496c329866f1466000403480610376172480d859d0eba21848178ed301d600ea03cc5d900c6186c2ae805d1e5a3d3c114800b012a024482190391ec2090428c886280c701742ec855f0e02186c0498091001608a410e822b1cda3b6c7ef8909000101861b4903903ae2caa02ed0a500b9017e16588b280bb2f942ec83f51b0e0edc2f08ee101fa3cfc32683eb1592016c0da8487090227cc17e811b0abe14a425a83bb09ce06ec14c865b00ba3d9434a84bd125d01765b58b53169a45ec59c405b81a60354301405792ae474447c405194320d7c511404b86ea2c92024c049009619f42ed80510872015c345805b04f6025431d834b034a0b1202dc5db009619f4028827b00ae1a2c21c809506ee0b1202bc6870c660d22028c6512141012e2ed80490872024c02580510a920ad2028c0490bb6012c8e284391592076c5188553034a068c932404b8cfa149c13d8631214101262ed84610bb601244f988b30bb6012433e868b01ee4652024c6310a55011e25084c0808b21dc1784035a14a247a019c3f50456176487d88b9076204f200fc6430b0e134a00bc0370046080a00ac8c504f1003e8528c1300da19b432c8bf6801b14340e38e0c8013033414492888003005422480331f6200340078fb5089a3af47af8d71074a0174004801f1c9a000477c803f01de01e435986d702ee3d34081812d096e09341f940158012007c72680011df200fc07780790d761d3c0078fb508d23eec00b8fb7092a125c2ac8fb9033e0052019c0011df2007c726803f001201f40008ef9002e3edc25d8009003e39340078fb5073600fc7dd83c71ee60bd437b86d7078611242278ebd258a05dc0628b12802f00cc0008ef9003e393401f800d001e3ed4047800905ea104c7dd8fb101de47ec024844b00160e6c87b86b10d7615f439f874f1ee6457410482530a2a3ea47de8c29142e12140138fb91f5e14d400b4033801e3ed401a8fb1003e393400491fb00921ac435985570e7e00cc8ae85331f7100d600683a50812120c7dc800f1f6a00246b78d71016a3d3429685191281007e00682f50162007c7db800d001e3ed40008ef900123ec4026839b089612ec1e1904f0e5e145438d8fbb00da14042ab80b6803f00340078009082e20548288b1f08be24ea006c00d008a000417a8d71231e00b408a81130462045a006c0450336003c7da80011df200240bb800d1c9a00fc00f918f01ce04547a680350aba3ee40c9851901de1b8200fcfb7000235bc6b8801f016a424416640358876028200fc421001b05dc022819b001e000417a8d6f1ae2056405a8da71e9a00b400f8035010a00948dc867b071614ac025841b001a011c75e404b801e3ed4004855d1f723eec28c806d130101167d982f51ae23c9c02284df09b63ee47db819f0aba1b3c0de817700960244118404b801a3af2022cfb3001e3ed479388e900023be40048739214e054a019d14f049e457200ac00b05ea18343038fa9136a3ef2009c52b0a95003e0098fb1012a002417a80151c9a03bc073800f1f6611f48d380451e4e00cc071818d1d0100ce17a8009012a00540078fb308fa469c0228f2700263ec472691fb0d46037472680ef00ca0bd40198faf032a08e419288a1060e) (q (ReplayFast.packedGroup 6 0x33652c8f3d163502f6236846f20b902de05b826104c6362205bcd4b04be353a057c4730c9e1fa2044c47305ce2f12030c06d10ed015e303860d200100d650285e5140500860408989006a255c010848f1335008602b898f004202044cc800701da018406c84ea80c302044c48035011225d202bc02100ae15847b580d280af00d44cc85d900ae24e401080af017a0d34920806107721742057c99900ae0f9449c40358042015c49c80070f42034c01990e10c7e0092010c007004221dc040896702822622010c007006a02044cc809901ce02f44c483410042109405789810a32071c2ad40af8a52071c4fe4021810226640038035121a008405b80bd04c202ba05bc999000e02044b380cd016e03b42eb86230ad206ec5a481c7114d02de0038035016e0442066c007006a02040f080af03c204b2010c90d133200840f080cd017a09a2066c1e1016f001c01a8081015f0264022c87705c5008604089990042026405e8045015e21642ea40af800e00d44cc890d0102026405e919d131e176c08d80d1121901164cc80810042026405e89671312015c49c8957008a02dc05780ab0e66123c4cd8571119a263a057c081016e266404c80bd000e02bc75940b78132055c8e580e10f9101164cc80810042026405e8007008a3ad476180ed239631842c84045933202040108099017a01147bf8007015f03b4040805712723b842c840458132055c8e580cd17450086486800710ee05140228021016e0d1c0578a25019e008c2208ef704ba3c1205bc00710ee02dc22b80d7246e03b2010c007008a243401080b708b2115c068c2691332001c8eb80ec816f001c0a2887701023bdc07685a70a26213478c4021800e051443b8347015e03340678021004609542208efe81030204098867d016d020602b89390362042c06f867f00ae24e41a680d101ca0202085c0e5000e299c01a40e58232001c43b80e501a5035e00382e3006902de02b8939000e1e840124057827a266c4cc805706f602dc4ab806101ae23e4085804b0371042e4868007131e03b43e340d781ae015c05b89571332243409e899b1302001c01a80990096263c0768565171e0754171858316fa259a06bc057016e01844cc813d1336001c01a80e7017a050c6428ead131e078479f81ba816f2664486813d1336001c01a85db028e263c32680b713e6039c15e835f1cbd02de0038035027a266c0a3898f0bb623e405b896701ae29cc08c810a828f266409e899b0aca050c014814c8287243400380351e7a039a096c0e7000e04b20a0c8dd12e9015e02b899b027b45044864139847a2c9202bc13d01be001c1bd804902822b4c47c8057027206041ad8877095605fc2954141921a04f406f8049131e001c01a81e912ae26643c7896709563e1209ec90d06be001c01a82bd1cbe266209cc37f1271039601980e48267099c22685d4826325d44cc8957130226f40e7412f953a26ec04d8a0e80ff0eec03f40dba61a02c203fd0a500fe14843d8407fa14a036c40e869106b601fc1bf883881b7429447180da80ff435400387f9259a01fa06dc0070ff101fe471881c80b733c43058d06803b009400e888480ab016c03f8ee10642015433280da80ff016c159817a80b70acc30d86190d02016c012402f946201fa00fc01f151d00b6017802d17ba00e2096cc85006904ae0c08a0482433214581411799e633d43454115887a283a089c19f0389044664280e6821700d453380e68213001c06540db84060c8c1f440bf931e047c4fd408b800a046407d8007002a0494045811f00da04240dd800b017e052c0ae80db0b7a042c5b08111071628bc28186390c8e12b41ef8117142504460dd85bd188a31bc08989270221044e08a8c6e81b703ec08c8007002a047c092806d017e05740a5808b021231440898c7b01b636349248c6a81b731ec0dd8c510cbe320c2b18007002a0edc06d410b8646042a06dc55b0b06137406d411381160014005838b145e140c0d886390c8e12b41ef8a13022e2db205fc0050116042441a800b017e044c637838b145e140c0d481b10c7218fc3218647095a0f7c509807116c2045e1078ccf0635044e62280fb09e2044c6c68115a492317a089c00519060f5c088c48f17cd02fe002808b021206ec41a80fb0b7a314432f8113064602fc63d904b09e2044408a8c6b07ae29b44fe8d4c817f322c002808b037620d407d800b017e0e2c517850303522f9c31c863f0c8612b425583df1666284c0388c6b041e10ac3918e371e521054375411598f631446c6811118d5044e002810901f6002c0dd8c510cbe044c1c58a2f035218e431f84ad095e0f7c28282468227314463d811118d636344938982822313c4298906f0cee146c180410b800e06c4037867d021504263c689fa817f001405f808a81f706144c9898b01ef170c0dd40eb9f2a160a074c1252559039e85280df925a25b449140d98066144206bc4fb07c601dc22e40d3a14a034c4a6407780ee1a9a06ac18f241d032e60e8ade80e7122c03940c5806e04ca00fc0b1018a429400f80cb076e03541f183bb13a24afc5c240cb818a429406a80d701a60bf40658b9d16e6070206bc2cf0de212e4443825110f1035606a83bb16f22edc16786f118a60c645ce917b038103561db83bb059e19fc51689d116f22edc96384250c3e) (ReplayFast.packedGroup 6 0x193c0e34001803e373c0048da1002a155c006864d0c96183401d8417083237046df81f1000208846a9857d01c100ee005800d0c5618cc2af80f910fe044c1498312804f0eec600400d801a00560048ad0801b0224020801f007a0054004862f0c561a1c32786850ca2183401d85950b6616dc203800d046a360401f82eb028a28e40d78027011d00fe01f8090807700f4044860b0c1a018402080ef002a1a1c32786850ca2360470b803b0d6220b403d8ce5007e021c175403b84e2019404f8e1108da00ec06c8ddf032e0bec693409fa262121c57091811b35023e31586330c9e19446f0810d15cd02361dd8b6c8113002400a823500c20054326864f011a3604044806d24ce33b2046c04101de00f4138808d054a05d438a408d807a09c4030864b0ca2032c020864d0c5618b43278631002e179c046800b00da309c057802124ce2dfc0f88cf9011e171c454820a811f16542cc86ab1a0d023632686510bce005c32580cb03c218ac343862d0c9e1a14318808d24b2306446780af131a0494175408d8c961944065864d19060234048803f22590236326864b11ae320a030c009002a08e2020c0410c9a19442f3803d0c9e19446f08c8f196e183403692668083005406a403d8012327c00a8d6b01de023402086b3234a1ac403280090d0e368401e8cf102c2056c6d88d1300c203d417d8da504fa00ec6d986cf0aba0c8c5da4061801233c4343864b0c9e19440c580611b6d00f6004864d0c9e194492e814502ee023c668803d0a9a027c6d4844912a5023e3278651010f060c0a24041801219343278b1700f6353c01f8cf10112368200ac009042e18cc34380c70236010400a8883010e0d1200ac0b701fa0054326864b01164584675401580da1944326864b002a193c0f48c830c1a023c08540fd801236dc6b0825d1b35010608d80c7001203f410b8127010e0bfc08e8040821700243278cf103061bf2020c00901de01946db8d611bbe349c0208273032a03b470b91851c0a11a408541278012085c063811d1b6e366c13780fd1ac20104862860b0bf2385a08ec64d0c9601b4465411b818e002411d40c7842e087c6e7864b00da031a07ec0fd043e328a07eccb700da192c3268009193e183464186510dca325207bc5bd01ed03860368c82816f002405b8cd1198e097466640df8c96193c28640d5801208d2061c5510eed03062ce81ba812733e42ce8cec812309c43df85f28013007c04880090016373a048c0090126002c0488223045e360465b8d9b1212339205ccc8501410236325808587760082004c62f0c5603f40048085011a02e42ca84071b8216dc478821d044a12046a98ca30dfe371205cc0fd0012192c0428dcf00da0234233802103760304000821d044a354c65180c3056606f42ab87b701de45a405c40c38c9a1a1c325864f0d0a19440458835022e4584213814519aa34d468b8177105a057c35883671d960352060c59d0b3237042428dd0811b038c8fe80c0810b18ac319819d03360c52004c2230726002407e862b0c661bd489f8143033a0c6a004c22301be18bc31581a9010a00242db84071101021632583bb0376088c06f81a90aae00841178229010a03840618c990b3a16640468cbb04ae422a070cd490b3a16646ac80e11ac9030e07787b70d621aec898874f0185038614484850c05030e05c8467018611bc12b908b226a361205cc64b03761934328849b0c0a16f400a883523323112042c085196e02e4020860504ae119c077820681bf0e4c07e862b0c6634f4686831a801b192c327800c81b72cb42f28b2a819f1cf406f40098c5e18ac0708008818f17e438e8dd0818318ac3198287062502e632585f90e3a385a058c6e505c502366558485197502166b082291b9d018e3498a28803f429400f405f84e603c4073401f877628b400f8b3700be45040f1401f81822a3c03189d1145a02145c280db0aee007a042ca2d01822a3c0468af102a20304547808d15e2018c4e88bb701622de40428b9d02ce0702042c0c1151e02340428af0816349e4063408d811a007e060801e811b0304547805f03c628b442284a722d901ce15e82df190a04640f085e3037642745a485dd1551018e5db805f03c606c405c405f811a028c0038a8f00e6012c0588a2d03d2017c4e880cf05c5017e02f806300e602341a88a2d009602c40038a8f0cfe017c5ce811b170a12445bc8bb7169e420208dc073009602c40038a8f145a07a45df82e280e728b459b8ba502a6274402f8b9d000e2a3c42d8533003e07a41bf82e305ba0d8c1b08127023a189431082bf070a160c34a80730235054e04c808d945a001c578808d151e054679e80b080bf017c0a88153016205540ac870503a9056602482a3150505565168153016207a45d0415182a2054e2bb82d9003d05464e88a2d01624c345d38b8481a703c4069414d990a2caa0a4cb2103d229d20a3d29f0835050e82583388283429409ec3bb037504c621285d482430eec8528b40808b04840038aad03c20112090c1e1000e2ab45698120811b15dc00f407f80fe0232039c07f00e504b603f83fc807701fc01d411b80fe1f3a088c07f2249042e03f8cde81db01fc40440e780fe47ca072c07f0d51037e03f91f681b301fc3b1401980fe006206bc07f0d49034e03f90fe81a3299c067c11f0041)))) (q (q (ReplayFast.packedGroup 6 0x46427384ab00b201045b68ac7025501664b98a5e80831ee480b914116c247742d3403d800e1ee42ed8281077600f402086810efa0094344805900b7283c065914114f90166003877d004a015c167809904b626da02bc11914ce2cb457191411431014e5328c8322822d82020c7b905020eec2ee85db005a0eec3dc803d0232001c2ed803f00a6010400181e90da229dc53740418006001c02040538006001c1718041957629dc395403f8162032a01ec7b905020eec2ee85db0d120f5c26a8d8d09a6139c24f86390c86191c619802d007e00f42ad8c7a807f178487a871c807b30cc001851f007a313c3f68c78807b287c11e83490d3629dc19b8b10805b30cc6408c83155e3112006c3e70bf2014c2cd8227136600b44fc9265242a0a541bc8481013202ca004d1bb04ba0cea002c5e50e55000e85283bb000a000c04c8007158a00240668c5e800b00346048a590012317c0028bd9077a001c562803b83d203aa006c01f0012317c6348565000e2b1452c81e9001900561db82db003d00260018a59001231ac00a8b1b18d2001c56282bd1cbe0d7c5a9835500e500560048c6b14b2000c00a8b311bd22d4a00ac00316620d6c0048c6b18d21794001835114b200145ec8b53053a0b3c1a1823d0265002600080030bb227cc000804b0bb229644588003163600240dd856b226e3cfc109805d05fa02b41e78c0918d2091433288550e662ba40d687c2801329640048b1a800b000c01d8c6b002a2c6c0028c5f05ca31a452c82ad037500ee4588003000a317c2ee8c05007e0f4c01d88c71d721bc201dcc6914b22c6c01d909d03c200f201fcc690bca000c0028c5f14b200fc2b086450ade1bc41218b1a807f00143b68c5e800b00540028b1a807b001c6428ac48077178c0dd4015800600a45008c5e801b0d5c2c14003801a000c1dd90a5010100361dd90a5001a001c56289f1003e000c52c828100fa473c604400d800e2b144f8811f17b2060404d8a58800706e486a83bb000631ac051800318d62c6c0028ee118bd00261568c68800b29640038f3d1589000e52c86051162001c562800318be31a417481bb0bc62c6c167834d14a9000e0f48fab190a06ec2538b1a8003007c002800309ce1a1c325864f0ca200040a28a3908360024203803f1102071a004c0050006139c00f864f0002106c328925d0c9604140e34001801a007c00080090c96193c34286170006217402d8c1f09ce071c2af89c301060014326841b0906038c01f808b1c2e182c6db4005801a007c000841511e2002434286150006192c327885d12b6030c11380571b9d000e00080090d0a18540018001001a1934317862b0c96193c00280151c1a03fc6e48cff044e16cc0454015801a00ec116801480770004006841711e21934343864b0c9e1a146e7808b01fe045a00ac00d082e1064000803b002a385a01dc001001a105c478841900121934325864f0116089c07f80c300b633ac2198cf6802b00346fd8def1ac2089c1968d80800b192c327850f00020034326862f0c56192c70680050b66089c6e44003800200243428615007a0004707864b1c1a00ec001803d033e003407c864b1c1a002c03a864d0906038c00a803f800218bc3158b54807737d4478803a807b000c2ae80de807701b42cb81ba8007000c01d8ad5000200240068419082e37946fd8dab1bfe34746fb80bd0c1209d4033819701e2039c228807f19b900ee001800100121a1430b800d0c62383c6d88d230abe382c6fa827508f6019c0cb860b01e2085429688e1082a039c2248146800700041fb88f10006383c70685970281000e0068ad50832000c1fb800111e2003411380c30281000e00080091ba2345c6e58dcf1b7e368413a819701e204b2000c00d000208b400f800d00760024342861b0832105c000800307761934317862b0c96193c32888d9011636dc6b0809d01fa4614131845d0156339201dc003007a15fc01d83bb0c9a192c3278651004213b45568c1b1ac207a404e403d9c1a00ee001803b00020024326862f0c56192c342861b007a16dc045403d844e003201dc003003e0eec0068415007600fc00486850c36192c32784bb007a309c3068d4e807f0024342861b077636a43069266807b1934325864f097615f460d403b80121a1430d864d0c9636c401f8d5c8007007c1dd8001001a0024326864b0d0a000c113803b1b623574706803d082a186c01fcdeb0c1a15f4641403d9afa3834317862b0c9637d42db80c08077000c000803d001a193c00f80ff044e002420b8419007637bc6db8d611b02349c6a18dfb009e03c413881c3073211ac402403b8002000c01d801e807b00340008227003e0eec317862b0d0e192c34282eb19fe105c20c88d9012606ea001c4e7003e0034325864f0ca200f400181450106071c4d481a9016e246c2af4003807a192c3278003135100f632583bb00421934327803d007e010402c8ceb0afa02ea02cc4e7003e194402c404189ce007c34386850ca2010201ec4e7003e1a1c3428651007a010602c82ea807f139c00f865100b233da01ec00d0002089c273801f077618bc315864b0ca210542db81bb00b2024a001c00919d633c413180028077003440a800d00ea0024326862f0c56192c34284170c36236400ac08b02ca03ea000c64b0c9e00042868dc90c96) (q (ReplayFast.packedGroup 6 0x532002c11301f603fc1228125014213dc8d7400180d206c400e800500024b340af400580d2001c03680a7259a001200ec069036205840428007003a039c045401d80d206c400380010646015403c813b0bf23c446e9801c80f34b34003800105c6299c03f807905d2047a0b0c069000e01940b092cd00e105860008a6682bf299c03f80811f9201c20adc1e1000e4ab41db8b4900420ef402f4159800a01b207dc09700da0b5c03f406980d2007a000c0010362001c852810e80030004053c32300a90006000801e801b179405e4001801a04641c580490c8618fc31c91e1145e140c0d880070356000404280fb039610542af852f014e42cc24380258b6204f2006c00d02320e2c31f8381071e177c01241578bca00e20aac11902a7012426741438186211447e408b8286027a002c005011500fe024803e82a3054c0a880ca82a70dfc1ad835f01460b3c1a28931070905468a0806c8007149c001414d8a52000a0a4c52b0005051e2a38002808b42940224055800e0152056d0a501590516032808502873d5c06840178ad6199400b4137a51a0342073c00d003d022e0898039011604da008ca1f04ca1d7c01081e1002204f2045c0a30072050c052811301ce0ba40454143a4520d7c3108e5e8283123c0614137800a1d7c09e411b809603cc08d80f5026d04fe06180b3172a02fa09ac841007104be47b808481cb001c03240b7800e030a04ed0a701c9022e50f80208107025c042919900dd017e06181e911f9016e05b80bb017e03043f691ad070a17bc1b1805e80af14bc2a0802c8073022c02d809d0072016c04e808b06fe015c1ad838501060a5c8ca9126825707a417185bb01d500e68a0803880af016c04e835f06fa001c02b872a824f494c010c3bb0041006e1dd801a81b70eec06d40458776011208fc3bb029101ce1dd8072823b0eec097411b87762f7a08ac3bb022900d61dd803480a30eec028411787760a7a089c3bb1f3504361dd82d282170eec0e8410587760e7a07fc3bb0f0d03f61dd873a81f70eec43a40f987760a4207ac3bb0c1d03be1dd821081cf0eec3fd40e387761f42070c3bb113d037e1dd88ea81bb0eec62840d987762c4206ac3bb187903461dd8aba819b0eec57140c787762d6a062c3bb178d030e1dd8a9c81830eec5ea40bf87762ce205ec3bb17e502ee1dd8be0816f0eec43840b38776275a058c3bb13ed02be1dd8a0481570eec4d640a5877629f2051c3bb14e9027e1dd8aac813b0eec5b5409787762912049c3bb14e102461dd8a5e811f0eec511408b877629ba044c3bb0fa5021e1dd8c7a81070eec595408187762be203fc3bb143101f61dd8b2c80f70eec58140798776207a03bc3bb103101d61dd89c680e30eec4df406f8776294a036c3bb141d01961dd89ba80c30eec4f6405d8776278a02dc3bb000e1cac537805b004207a4966814c80b701740d8805a80bb0eec6278c7911ce01746458a3f05d206ea02ec3bb189e31e42ec8a0680b70eec50192cd1656001c068872a80b30eec0148a010041014e1dd8a710bca29ba002c005019501262558002802f19fc167801680833634001403f8a5a000a016d167000500860208021005a0162010c021007d0106016805316c100860108049188a00b45b08c8100c2000c4e2802100822cc44fd4041895242045f4865d005a2d847ab869518361794020402d807e00b44fd8a6511ee263a016c05d0006311425489c500b60d4433f8c8121022fa40168a771905016e02e800306f6016a024c9fb023e0122030c05d259a2d8202ec03f00ba27ec0308181158e2992030c0bf00bb311432e805d16420b0c34c852f0a521094971823d000e32043ac920a80bb01747b28b6080bb06c4003867d11a201ba02dc5b9188901660d88b6080af3f34642405391a2006a024ca67164101064cf8c82807f001c56b403d8776309a01cc3bb191500be85283bb169900060008070805b00043b2402b800227ca012c0010d15005e0008648801b0eec1eb803d06061ee40038281002e152c619800d06463734012400d801a0a040dc4017800e003414083d7007a0c0c33e80251b1a005c45d8c930ffa459a00bc7b9000e0102006c001007a1ee41eb830303ba006c00683a90092005c33e8d8d095612fc1e58135128a00e48b382c712f6083c86883eb075a232418840178f720f5c01e830303ba006c0068079000e32c4024854b186642d420e802b005e3f7482190270aea15f47c7822b002e439a015cc33045e232494385e1041a26cc34681ba8037001c19180250cfa152c6198dcc801b00043dc81dd00920f5c01e8303000e003433e8d8d095600ac09a80c507c200e416380530ae603741f380570e3a055c7cd84a31ff100360ee87b907ae00f4181854b18660164052805b128a003426a84d3003618e431f8643041e0c5c2d981bb0e3a1a32006c1dd0f72152c6198007007a016402d80a507ae0c0c08c813503120f8401c85cf06da00b41f4880f007e08bc006824b1c29016e01e87b913661a842fc871d031204fa02cc03d1005012614087b90092000c003867f07ae00f41818025013213ec232809700b201dc65840598042016402d914104ee04aa02dca5f0992294a02ccb4d15962d6a024c7b9000e19fc1eb803d0606009446980490a060264020c05b0f72234c28183d71b1a) (ReplayFast.packedGroup 6 0x46b404d8699018e14bc00a803f084a114a013c00106fe023a00ec005004e0374946801c804f00040028de9005e4a34024901701fd007602481368037039c00240138d8a079c0f6806925260442000c001000a0074024801b002600fa00dc0950035007619180ef049e3734118800b20850066061805f01d500460248f84801f01240014009812214dc03740058012001c00080430106006400280110072009c00788410161003e0138029003a07840f48021001e00241a68047076e2d240534027800a003c00c806102520622007c0190022003c09a8026803b00a400c8011001200740078027147e129c09e402980520064050807b000a05940c74029800a0b640878a66803b2d5c04240058012000400f809905b20044302801d00120d5401481e10b4e00e404280fb000a01cc0a0807b024a056a01ac0a1091e0202014c09900510076011801d005302145ab8c8500f500760048001004207a404b81970121004600883230011006600080088023002402a803d0022021c4f480dc8023004400e80088023001c01e8011004204140b080ca802300e406f8009030a024c361823d048a332c03e4009801200a400880af0212024c097808c8023004402e8009005200440298019000e054200cc039006a179409482e300b20d7c1b0807723b64afc9499243054e189402785d1073614e400c914323da36f43108d1b20161a52034c2a10709016634b862123b500d601c8071006a0d7c08080590431014e0148053228202aa029c007002200e40ab8151025205c2008c0530072031400480fd00d2009c32e8121012e0a7434b801106b604e2029c009007200a402980fd00d2001c04f810f02e101a603d8f650241014e01c80290bca014c0348071000e028c8ed81650c4e02e2034c05d007201a43d5865d028d01a602e80390bca001c03481508173130416f862511d901a61ad802900d204340b58b2480d30d6c14e813902650176014807502ee00ba029c02900a601d492a80fe80a700a401c833106be1eac32e8061000e045a014c00700a600a407d808480b302e434d405380d20164029802f0cba0172029c05900a602fc03480cd00721794122907b0baa2eec05cc425029901668a0806880a700e405c806900a601640748565024d03a605c80690bca090a02cc1670071014e01c80590012014402982b10172025c003806d057a494c0378021094219742b28628817301640668069228201fa034c0090212002401e8069030e01f2034c0e90109017601c85e500b20d4405f802f22f61a5c4fa8068808b001c0514009800e017402180b900ba044c02282bd190a05140048096828b321415e8145217e00243c54145801201ba089c05d0226063403d818b0141044e05c805d008a051400780270cba14dc0898694828b4afc0bc80b080bb017404b805d000e027c0258021008a00ea02ec0b9000e01740a28f65014505160258023028905de7ab80848173001c052812100bb0584022c007008a0294090817b005d01161db800700ba063405c809f012e01ec0b485d9008a164a05cc05d031a001c1db80b901460d7c0c983bd02ed064e003818d01460d7c0c98177804244dc0bb4193800e063403680a306be0df414b819a817301740c9818d032a02e40cc418d86a2063205cc19d009602e20cec021010a0494896419b8c32465c01c85e1094a02020ccc029190a01fa0cac05d076e07846c3802100460ef40f488fd00a229842f0911900dd064e0cb855701320edc0c981e103d2361c0104193990a062e4f480d880bb01740ca83b70326062c0cbc9e900dd062e003819302a2062c0bc419580ba012c01083bd000e043c0ca804b004246bc17184e70b52017a0cac0c324d6465a0c9c007015202c4048930d239e00840f08d8680bb001c04b805d025e027a0c7c8dd01b1063633f8b6f0045011e0948046831704a45ca4189838e46ba0c3c2d701090616174813c8307073c01c417fa10200e20bdd199010900b6297802c80070524506800282f327a403040e9824a00e41a8802305be03a417182bb076e078452a8b49027905de01c8e670279029e053803882eb02bc5ca808c82e30b7c31082a7047a21f4592416b847a0a9a0a6c52f029904de003813682d33cf40104141828204f20b3c5e302790596038812900f505860748084826304c4054415f805e03740a3cde900dd050601c813b0ebd010e05480d100864a8209bd0170195008e01180988263050406540b7812a0522011c059004502d60f48136804700841a881d509ce02d403c80b70c8e0b240018149141a008c92e8c6c816f0d4441e834506920a3444081470abd02d605a80b7005200840ea80b503d204c406282e3097603aa098c02903d200e400f8df3076e28bc08c912c82274bb41c240b5804200e40148351085602d40f48b2f13be0b7205ac02b016903fe00380a4816b001c068402ba2f600e2014c02b007201bc25480b5004200a45e588fc816b00ac03780390132012c53b809280570d4401c802b014f2cd409e402b8056007a03cc049005a0524266814714d900ae02c8099000e01b40448351005615ac1d1833318da025c08c80b4805700ac02c8099011200842ef81d509ce157c2fb80788117031c837802e80d31754212806902920d443238349068a0a3441e809900f3051c44040698262))) (q (ReplayFast.packedGroup 5 0x740c188fc803b002401080150a82004c254851f0cba0044272810716e61784428906d00520d8c1af835b003a006405182cf1ad20d1200cc06703d244b407582dd02ba01341cd82bf013a053a00ac01300520d841b180210012006c00280e1018201bc030800701a207a4949803b04d60b741df80150536189c15f80ef055e1472004c005003e006c013801900620244004855a804f140c03c4019800a012400c80230042405c0098f650089006601a80050092004c00f801b00420064281838b1e561f3408c83cd004e0d6c1af8385052e00cc80b803d0302039201ec007023900ce00f800510d614bc037808900fe197446386950bc2172c1a240198026006c013836300320244071806f0fda03b41c24019804200140249017000e0014024801f00360084032801901a204740ef81810066055201ac035007a007400d80f8806b00d47b28012806b008c00f802100fe01f401a80070086028a01ac01b006900f6002801f00923cac1e6801b001d006600c80a8803b004c010803d0039004e0108001011e004c01180cd000e3cf40524013800e000404780a5004207a4002800100ea006c05f92c9047a405c0008005005e191c024928d2602004a012c35f01b1006600290170121004e000802f00ea1e9c0664011804200440118013003200fc00f800501b207a41fb80430142405c3f686c50c72190c2f085970049010e0028503025500fe00c816900250066000801100460014028806f0cba015c34c4013800e004401180a300023d94052401180360084000800500520064009803d005e01d404680bf000e029442281e9002209ac3048b72807b001c1ad8021007a02bc032835f053a01c409c834e807b02148a088f70195004e000801900520d6c0108005011e0144037809301560d841b182cf00d2001c03692930026085c9328085022a052c171924302c607b40b784e7084e25240a9401380d604f407b83fb07f2004a00cc02900020064047836106c600040478605070a01ac23580d2803300a400d8021000a006403080b3000e01940f4801105ba00ec4a4854122f60b0415f844f14b6167c8ce40198036008401e803f000e006201fc01b0052000405f836306c200840008005018202fc1c2829b000e050c061805f025a2dcc008403d805200040358005013600f41db8015007e11ac0be8181032204640208949011620ec1b083850536033a01fc44b007b00a4010809b00d60004963846b073a05f40c08191020600f40f581e503d2035c01f838501fd00fe13980f102e500f6964826b0b0637cc078856702d900a600d8027804e0004002837f005e01d405f865d251a) (q (ReplayFast.packedGroup 4 0xc002800b0092336c00f40038016004c001800f803e00140048f6b0ada003a001c003002600140058001001204c407c810b07ba010408c914102e9000e01c800b0006001400480490292109409180108007000c01b89cf000a002c02480090006441c08c80b7015a078417181588007001400580490006004e00480050016012401c8149084a10a4008d2d90279002e00d8013002200540a8800b001b002402580010c0a003402d80388017002c0028009015a04bc030400d8012012c0778b73001a005a00ac01b0026450406e802b0179004600d8013002a04f432d8011003203742a0813b0d29006609d8a288023004400d80130012001402580ef0132007406880d500c22e5400c855a803b0044004804b0132006c00980150002001400b80bb027e492400cc119003e139c0644017827a2e7c01c40158036004400480150182005c24f817f0002006c009800901de012c0af806301b900562a08b73001b00240028039039e003478f80f2802701bc01588fc802300240028f6501b219742a0869501b603d478f811a8013002400e8541095219740038001002a008c009801100424a343aa851d0a3e0d8c02880a3023e0b8c42884e50206006200ec007002a008c00480130042009403780d901a202d46424015800e005400485410036) (ReplayFast.packedGroup 1 0x214a001c00080050006002407380be80130004001802f08920024006800e801300e40018001011a0014017865d0fca45ec01640038012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40903 : (runProg 6 (evenMask 217) (s40903,get4 s40903 0) p40903).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3962 := (m.poolC true [55] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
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
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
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
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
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
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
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
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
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
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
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
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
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
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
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
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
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
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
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
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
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
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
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
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h40 h46 h54 h58 h61 h63 h64 h76 h77 h80 h84 h86 h91 h104 h107 h110 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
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
  have u16 := (R u80 Z758 80)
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
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s40903 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4376 u36 36),(R Z7696 u28 28),(R u1 Z3 1)⟩,⟨Z910,(R Z5051 u117 117),Z910,Z910⟩,⟨(R Z1790 u36 36),(R Z5759 u107 107),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2876 u127 127),Z6652,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u84 Z183 84),Z4565,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u7 Z1149 7),(R Z5353 u36 36),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2019 71),(R Z5858 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3197 126),(R Z6872 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4775 u76 76) u86 86) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1376 91),Z5548,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2268 u36 36),Z6160,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3503,Z7117,Z3503,Z3503⟩⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R Z4881 u76 76),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R Z5667 u36 36),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6442 u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨(R Z3998 u76 76),(R Z7510 u116 116),(R Z3998 u76 76),(R Z3998 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4422 u36 36),(R (R Z7739 u28 28) u116 116),(R u65 Z22 65)⟩,⟨(R u84 Z999 84),(R (R Z5243 u86 86) u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5781,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u57 Z2941 57),Z6719,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z270,(R Z4614 u107 107),Z270,Z270⟩,⟨Z1202,Z5374,Z1202,Z1202⟩,⟨(R u57 Z2086 57),Z5988,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3319,(R Z6899 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z453,(R Z4816 u76 76),Z453,Z453⟩,⟨(R u91 Z1424 91),Z5575,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6212,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3609,(R Z7182 u77 77),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z748 71),(R Z4926 u86 86),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1677 1),(R Z5688 u36 36),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2630,(R Z6494 u28 28),Z2630,Z2630⟩,⟨(R Z4044 u76 76),(R Z7568 u28 28),(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4474 u36 36),(R Z7765 u28 28),(R u1 Z38 1)⟩,⟨Z1027,(R (R Z5273 u86 86) u117 117),Z1027,Z1027⟩,⟨(R Z1920 u117 117),(R (R Z5803 u107 107) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2960 121),(R Z6773 u77 77),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4666,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1245 57),(R Z5393 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6032,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3375,(R Z6972 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4841 u36 36) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5615,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u63 Z2413 63),(R Z6284 u77 77),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3663,Z7280,Z3663,Z3663⟩⟩,⟨⟨Z811,Z4983,Z811,Z811⟩,⟨Z1732,Z5712,Z1732,Z1732⟩,⟨Z2671,(R Z6542 u28 28),Z2671,Z2671⟩,⟨(R (R Z4220 u86 86) u107 107),Z7606,(R (R Z4220 u86 86) u107 107),(R (R Z4220 u86 86) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4516,Z7837,(R u65 Z70 65)⟩,⟨Z1082,(R Z5298 u86 86),Z1082,Z1082⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z5828 u117 117),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u121 Z3046 121),Z6835,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4709 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5517 u117 117),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R Z2210 u171 171),Z6080,(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨Z3422,Z7023,Z3422,Z3422⟩⟩,⟨⟨Z561,(R Z4863 u76 76),Z561,Z561⟩,⟨(R u63 Z1562 63),Z5641,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2507,(R Z6394 u116 116),Z2507,Z2507⟩,⟨Z3795,(R (R (R Z7360 u28 28) u77 77) u116 116),Z3795,Z3795⟩⟩,⟨⟨Z864,Z5018,Z864,Z864⟩,⟨Z1754,Z5736,Z1754,Z1754⟩,⟨Z2825,(R Z6596 u116 116),Z2825,Z2825⟩,⟨Z4286,(R Z7651 u28 28),Z4286,Z4286⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4392,Z7720,(R u1 Z7 1)⟩,⟨(R (R Z941 u20 20) u27 27),(R Z5198 u86 86),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R Z1813 u107 107),Z5766,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2885,Z6672,Z2885,Z2885⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4574 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5357 u36 36),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2024 u104 104),Z5866,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 Z3208 126),(R Z6885 u77 77),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4780 u76 76) u86 86) u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u91 Z1384 91),(R Z5553 u107 107),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2285,Z6168,Z2285,Z2285⟩,⟨Z3519,(R Z7131 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z695,(R Z4887 u76 76),Z695,Z695⟩,⟨Z1637,(R (R Z5673 u36 36) u107 107),Z1637,Z1637⟩,⟨Z2605,Z6450,Z2605,Z2605⟩,⟨(R Z4008 u76 76),Z7521,(R Z4008 u76 76),(R Z4008 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4434 u107 107),(R (R Z7746 u28 28) u116 116),(R u65 Z26 65)⟩,⟨(R u84 Z1007 84),(R (R Z5253 u36 36) u86 86),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1876,(R Z5789 u107 107),Z1876,Z1876⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z6727,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z295,Z4632,Z295,Z295⟩,⟨(R Z1207 u20 20),(R Z5378 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u57 Z2095 57),Z6000,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3323,(R Z6919 u77 77),Z3323,Z3323⟩⟩,⟨⟨Z459,(R Z4821 u76 76),Z459,Z459⟩,⟨(R u84 Z1431 84),(R Z5581 u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2345 u77 77) u110 110),(R Z6228 u116 116),(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,⟨Z3632,Z7221,Z3632,Z3632⟩⟩,⟨⟨(R u80 Z788 80),(R (R Z4933 u86 86) u117 117),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u65 Z1694 65),(R (R Z5694 u36 36) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2652,Z6502,Z2652,Z2652⟩,⟨Z4100,(R Z7578 u28 28),Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4482 u36 36),Z7770,(R u1 Z42 1)⟩,⟨Z1044,(R (R Z5278 u86 86) u107 107),Z1044,Z1044⟩,⟨Z1924,(R Z5808 u107 107),Z1924,Z1924⟩,⟨(R u121 Z2964 121),Z6800,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4679 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1268 121),Z5398,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2171,Z6048,Z2171,Z2171⟩,⟨Z3382,Z6981,Z3382,Z3382⟩⟩,⟨⟨(R Z492 u76 76),(R (R (R Z4845 u36 36) u76 76) u117 117),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1498 u77 77),(R Z5620 u107 107),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2431,Z6350,Z2431,Z2431⟩,⟨Z3690,(R Z7314 u77 77),Z3690,Z3690⟩⟩,⟨⟨(R u1 Z825 1),(R Z4992 u36 36),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1738 u36 36),(R Z5717 u107 107),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R (R Z2692 u20 20) u36 36),(R Z6554 u28 28),(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,⟨(R (R Z4239 u86 86) u117 117),(R Z7621 u116 116),(R (R Z4239 u86 86) u117 117),(R (R Z4239 u86 86) u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4536,(R Z7852 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5304 u86 86),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5833 u117 117),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z3079,(R Z6844 u28 28),Z3079,Z3079⟩⟩,⟨⟨(R u7 Z337 7),Z4722,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1331,(R Z5524 u36 36),Z1331,Z1331⟩,⟨Z2243,Z6104,Z2243,Z2243⟩,⟨Z3430,(R Z7043 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z612,(R (R Z4868 u76 76) u107 107),Z612,Z612⟩,⟨(R Z1574 u27 27),(R Z5647 u117 117),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u57 Z2518 57),Z6404,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3823,(R Z7384 u77 77),Z3823,Z3823⟩⟩,⟨⟨Z882,(R (R Z5025 u107 107) u117 117),Z882,Z882⟩,⟨Z1758,Z5741,Z1758,Z1758⟩,⟨(R u63 Z2830 63),Z6608,(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z4295,Z7663,Z4295,Z4295⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4407 u117 117),(R Z7728 u116 116),(R u1 Z14 1)⟩,⟨(R u84 Z947 84),(R (R Z5223 u36 36) u86 86),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1817 u107 107),Z5771,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2908,(R Z6702 u116 116),Z2908,Z2908⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4584,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1172 71),Z5363,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u40 Z2045 40),Z5960,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u63 Z3230 63),Z6890,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4789 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1388 91),(R Z5557 u107 107),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6188,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3545,(R Z7136 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4894 u76 76) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u80 Z1646 80),(R (R Z5677 u36 36) u107 107),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2611,Z6464,Z2611,Z2611⟩,⟨(R Z4020 u76 76),(R (R Z7529 u28 28) u116 116),(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4455 u117 117),(R (R Z7752 u28 28) u116 116),(R u65 Z30 65)⟩,⟨(R u84 Z1017 84),(R Z5260 u86 86),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1894,(R Z5793 u107 107),Z1894,Z1894⟩,⟨(R u121 Z2952 121),(R Z6754 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4644,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1225 84),(R Z5383 u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2126 121),Z6008,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3351,(R Z6931 u77 77),Z3351,Z3351⟩⟩,⟨⟨Z465,(R (R Z4829 u76 76) u107 107),Z465,Z465⟩,⟨Z1447,(R Z5590 u36 36),Z1447,Z1447⟩,⟨Z2402,(R Z6248 u77 77),Z2402,Z2402⟩,⟨Z3641,(R Z7251 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u80 Z800 80),Z4942,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u65 Z1701 65),(R Z5699 u36 36),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2660 u116 116),Z6518,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z4115,(R Z7589 u28 28),Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4492 u36 36),(R Z7785 u116 116),(R u65 Z62 65)⟩,⟨Z1060,(R (R Z5282 u86 86) u107 107),Z1060,Z1060⟩,⟨(R u40 Z1937 40),(R Z5814 u107 107),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6817,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4688,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5403,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2186,Z6058,Z2186,Z2186⟩,⟨Z3388,(R Z6993 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z515,(R Z4852 u76 76),Z515,Z515⟩,⟨(R u126 Z1536 126),(R Z5628 u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2451 u127 127),Z6360,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3725,(R Z7336 u77 77),Z3725,Z3725⟩⟩,⟨⟨(R u65 Z840 65),(R Z5000 u36 36),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1743,(R (R Z5721 u107 107) u117 117),Z1743,Z1743⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6566 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨(R Z4245 u86 86),Z7640,(R Z4245 u86 86),(R Z4245 u86 86)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4545,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5310 u86 86),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),(R Z5843 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z6849,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4740 u76 76),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1339,(R Z5530 u36 36),Z1339,Z1339⟩,⟨Z2249,Z6126,Z2249,Z2249⟩,⟨Z3446,(R Z7062 u77 77),Z3446,Z3446⟩⟩,⟨⟨Z621,(R (R (R Z4872 u76 76) u107 107) u117 117),Z621,Z621⟩,⟨(R u91 Z1584 91),(R Z5655 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2547 121),(R Z6412 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3866,(R (R Z7397 u77 77) u116 116),Z3866,Z3866⟩⟩,⟨⟨(R Z887 u20 20),Z5034,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1762,(R Z5748 u117 117),Z1762,Z1762⟩,⟨(R u63 Z2840 63),Z6628,(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z4301,Z7675,Z4301,Z4301⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4413,(R Z7732 u116 116),(R u1 Z18 1)⟩,⟨(R u91 Z958 91),(R Z5233 u86 86),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1859,Z5776,Z1859,Z1859⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z6712 u116 116),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z265,(R Z4602 u107 107),Z265,Z265⟩,⟨Z1184,(R Z5369 u117 117),Z1184,Z1184⟩,⟨(R u40 Z2054 40),Z5978,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),Z6894,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z440,(R Z4794 u76 76),Z440,Z440⟩,⟨(R u91 Z1392 91),Z5563,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2310,(R Z6196 u28 28),Z2310,Z2310⟩,⟨Z3551,Z7159,Z3551,Z3551⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4899 u76 76) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),(R (R Z5683 u36 36) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2620,Z6484,Z2620,Z2620⟩,⟨(R Z4032 u76 76),Z7545,(R Z4032 u76 76),(R Z4032 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4463,(R (R Z7757 u28 28) u116 116),(R u65 Z34 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5268 u86 86) u107 107),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1899,(R (R Z5798 u107 107) u117 117),Z1899,Z1899⟩,⟨(R u121 Z2956 121),Z6760,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4658 u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1232 u86 86),(R Z5387 u107 107),(R Z1232 u86 86),(R Z1232 u86 86)⟩,⟨Z2140,(R Z6024 u116 116),Z2140,Z2140⟩,⟨Z3357,Z6956,Z3357,Z3357⟩⟩,⟨⟨Z483,(R Z4836 u76 76),Z483,Z483⟩,⟨Z1464,Z5606,Z1464,Z1464⟩,⟨Z2408,(R Z6260 u77 77),Z2408,Z2408⟩,⟨Z3647,Z7259,Z3647,Z3647⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),Z4949,(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1717,(R Z5705 u36 36),Z1717,Z1717⟩,⟨(R Z2664 u116 116),(R Z6528 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨(R Z4204 u86 86),(R Z7594 u28 28),(R Z4204 u86 86),(R Z4204 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4500 u36 36) u117 117),(R Z7817 u116 116),(R u65 Z66 65)⟩,⟨(R (R Z1074 u86 86) u117 117),(R Z5290 u86 86),(R (R Z1074 u86 86) u117 117),(R (R Z1074 u86 86) u117 117)⟩,⟨Z1960,Z5820,Z1960,Z1960⟩,⟨(R u57 Z3021 57),Z6823,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4700,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1288,Z5409,Z1288,Z1288⟩,⟨Z2196,Z6068,Z2196,Z2196⟩,⟨Z3415,(R Z6998 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4859 u76 76) u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1547 u86 86),(R Z5634 u117 117),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u40 Z2459 40),Z6374,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3752,(R Z7352 u77 77),Z3752,Z3752⟩⟩,⟨⟨(R u65 Z849 65),(R Z5012 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1750,Z5730,Z1750,Z1750⟩,⟨(R u126 Z2809 126),Z6578,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R Z4268 u36 36),(R Z7646 u28 28),(R Z4268 u36 36),(R Z4268 u36 36)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4558,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u7 Z1143 7),Z5346,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),(R Z5848 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3121 u116 116),Z6866,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4749 u76 76),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u91 Z1372 91),Z5540,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2258,Z6142,Z2258,Z2258⟩,⟨Z3491,(R Z7097 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z657,(R Z4877 u76 76),Z657,Z657⟩,⟨(R Z1603 u127 127),(R Z5661 u36 36),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2564,Z6426,Z2564,Z2564⟩,⟨(R Z3976 u76 76),Z7503,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩,⟨⟨Z899,(R Z5043 u117 117),Z899,Z899⟩,⟨Z1779,(R Z5755 u107 107),Z1779,Z1779⟩,⟨(R (R Z2872 u117 117) u127 127),Z6644,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨Z4307,(R Z7687 u116 116),Z4307,Z4307⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4380,Z7699,(R u1 Z4 1)⟩,⟨(R Z915 u86 86),(R Z5052 u117 117),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1792,Z5761,Z1792,Z1792⟩,⟨(R (R Z2877 u117 117) u127 127),Z6664,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u84 Z186 84),Z4567,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u71 Z1158 71),(R (R Z5354 u36 36) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2021 71),Z5860,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3199 126),Z6878,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4777 u76 76) u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1377 91),Z5549,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2279,(R Z6162 u116 116),Z2279,Z2279⟩,⟨Z3505,(R Z7118 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u80 Z689 80),(R Z4883 u76 76),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),(R (R Z5668 u36 36) u117 117),(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6444 u116 116),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨(R Z4000 u76 76),Z7511,(R Z4000 u76 76),(R Z4000 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4424 u36 36),(R Z7742 u28 28),(R u65 Z23 65)⟩,⟨(R u84 Z1001 84),(R Z5245 u86 86),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5783 u117 117),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u57 Z2945 57),Z6720,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z288,(R Z4616 u107 107),Z288,Z288⟩,⟨(R Z1203 u20 20),Z5375,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2089 57),(R Z5990 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3320,Z6900,Z3320,Z3320⟩⟩,⟨⟨Z454,(R (R Z4817 u76 76) u107 107),Z454,Z454⟩,⟨(R u91 (R u84 Z1425 84) 91),(R Z5577 u117 117),(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6218,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3610,Z7209,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z749 71),(R Z4927 u86 86),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1678 1),(R (R Z5689 u36 36) u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2631,(R Z6496 u28 28),Z2631,Z2631⟩,⟨Z4060,Z7570,Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4476 u36 36),(R (R Z7766 u28 28) u116 116),(R u1 Z39 1)⟩,⟨Z1030,(R Z5274 u86 86),Z1030,Z1030⟩,⟨(R Z1921 u117 117),(R Z5804 u107 107),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2961 121),(R Z6775 u77 77),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4668,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1253 57),Z5394,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6036,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3376,Z6976,Z3376,Z3376⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4842 u36 36) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1495,(R Z5617 u107 107),Z1495,Z1495⟩,⟨(R u63 Z2415 63),(R (R Z6286 u77 77) u116 116),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3665,Z7287,Z3665,Z3665⟩⟩,⟨⟨(R u1 Z814 1),Z4984,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1734 u36 36),(R Z5713 u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2677,(R Z6544 u28 28),Z2677,Z2677⟩,⟨(R Z4224 u86 86),Z7612,(R Z4224 u86 86),(R Z4224 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4524,(R Z7849 u116 116),(R u65 Z71 65)⟩,⟨Z1088,(R (R Z5299 u86 86) u117 117),Z1088,Z1088⟩,⟨(R Z1975 u110 110),Z5829,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6838,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4711 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5519,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2212 u171 171),Z6092,(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨Z3425,Z7024,Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u140 140),(R (R Z4864 u76 76) u117 117),(R (R (R Z569 u16 16) u28 28) u140 140),(R (R (R Z569 u16 16) u28 28) u140 140)⟩,⟨(R u63 Z1563 63),(R Z5643 u117 117),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u57 Z2509 57),(R Z6396 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3799,(R Z7364 u77 77),Z3799,Z3799⟩⟩,⟨⟨Z869,Z5019,Z869,Z869⟩,⟨Z1755,Z5738,Z1755,Z1755⟩,⟨Z2826,Z6600,Z2826,Z2826⟩,⟨Z4288,Z7654,Z4288,Z4288⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4400,(R Z7721 u116 116),(R u1 Z10 1)⟩,⟨(R (R Z942 u20 20) u27 27),(R Z5202 u86 86),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1814,Z5768,Z1814,Z1814⟩,⟨(R u40 Z2888 40),Z6690,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4580,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5358 u36 36),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u40 Z2032 40),(R Z5869 u117 117),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),Z6887,(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4781 u76 76) u86 86),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u91 Z1385 91),(R Z5554 u107 107),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6172 u77 77),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3521,(R Z7133 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R (R Z703 u77 77) u110 110),(R Z4889 u76 76),(R (R Z703 u77 77) u110 110),(R (R Z703 u77 77) u110 110)⟩,⟨(R u80 Z1638 80),(R (R Z5674 u36 36) u107 107),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2607 u116 116),Z6452,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨(R Z4012 u76 76),(R Z7525 u28 28),(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4440,(R Z7748 u28 28),(R u65 Z27 65)⟩,⟨(R u84 Z1008 84),(R (R Z5255 u36 36) u86 86),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1879,(R Z5790 u107 107),Z1879,Z1879⟩,⟨(R u121 Z2949 121),(R Z6738 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4636 u117 117),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u84 Z1213 84),Z5379,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 Z2115 121),Z6002,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3325,(R Z6920 u77 77),Z3325,Z3325⟩⟩,⟨⟨Z461,(R Z4823 u76 76),Z461,Z461⟩,⟨Z1433,(R Z5582 u117 117),Z1433,Z1433⟩,⟨(R (R Z2346 u77 77) u110 110),Z6232,(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,⟨Z3633,Z7232,Z3633,Z3633⟩⟩,⟨⟨(R u80 Z794 80),(R Z4934 u86 86),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u65 Z1695 65),(R Z5695 u36 36),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2656,Z6506,Z2656,Z2656⟩,⟨Z4103,Z7582,Z4103,Z4103⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4484 u36 36),Z7776,(R u1 Z43 1)⟩,⟨Z1046,(R (R Z5279 u86 86) u107 107),Z1046,Z1046⟩,⟨(R u40 Z1925 40),(R Z5809 u107 107),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6806,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4680 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1270 121),(R Z5399 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2177,Z6052,Z2177,Z2177⟩,⟨Z3384,Z6986,Z3384,Z3384⟩⟩,⟨⟨Z493,(R (R Z4846 u36 36) u76 76),Z493,Z493⟩,⟨(R Z1499 u77 77),(R Z5622 u107 107),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6354,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3691,(R Z7316 u77 77),Z3691,Z3691⟩⟩,⟨⟨(R u1 Z827 1),(R Z4995 u36 36),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1739,(R Z5718 u107 107),Z1739,Z1739⟩,⟨Z2732,(R Z6558 u28 28),Z2732,Z2732⟩,⟨(R (R Z4240 u86 86) u117 117),Z7622,(R (R Z4240 u86 86) u117 117),(R (R Z4240 u86 86) u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4539 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5305 u86 86),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z5835,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z6845 u28 28),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4724,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1336,(R Z5525 u36 36),Z1336,Z1336⟩,⟨Z2245,Z6114,Z2245,Z2245⟩,⟨Z3441,Z7047,Z3441,Z3441⟩⟩,⟨⟨Z615,(R (R Z4869 u76 76) u107 107),Z615,Z615⟩,⟨(R u91 Z1580 91),(R Z5648 u117 117),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2535 121),Z6406,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3824,(R Z7385 u77 77),Z3824,Z3824⟩⟩,⟨⟨Z883,(R Z5026 u107 107),Z883,Z883⟩,⟨Z1759,(R Z5743 u117 117),Z1759,Z1759⟩,⟨Z2832,Z6614,Z2832,Z2832⟩,⟨Z4296,Z7667,Z4296,Z4296⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4408 u117 117),Z7729,(R u1 Z15 1)⟩,⟨(R u91 (R u84 Z948 84) 91),(R Z5224 u86 86),(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1846,Z5772,Z1846,Z1846⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z6704 u116 116),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4590 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1174 71),Z5365,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u40 (R Z2051 u36 36) 40),(R Z5968 u77 77),(R u40 (R Z2051 u36 36) 40),(R u40 (R Z2051 u36 36) 40)⟩,⟨(R u63 Z3231 63),(R Z6891 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4790 u76 76) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1389 91),Z5559,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2294 u76 76),Z6190,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3546,Z7139,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z720 7),(R Z4895 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u80 Z1649 80),(R (R Z5678 u36 36) u107 107),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2612 u116 116),Z6468,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨(R Z4022 u76 76),(R Z7530 u28 28),(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4456 u117 117),(R Z7753 u28 28),(R u65 Z31 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5263 u86 86),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1895,(R Z5794 u107 107),Z1895,Z1895⟩,⟨(R u121 Z2953 121),Z6756,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4652,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1226 84),(R Z5384 u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 Z2128 121),Z6016,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3352,Z6947,Z3352,Z3352⟩⟩,⟨⟨Z472,(R Z4831 u76 76),Z472,Z472⟩,⟨Z1458,(R Z5591 u36 36),Z1458,Z1458⟩,⟨(R u63 Z2404 63),(R Z6252 u77 77),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3642,(R Z7253 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u80 Z804 80),Z4945,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u65 Z1703 65),(R Z5700 u36 36),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2661 u116 116),Z6522,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4116,(R Z7590 u28 28),Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4494 u36 36),Z7786,(R u65 Z63 65)⟩,⟨(R Z1070 u86 86),(R (R Z5283 u86 86) u107 107),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z5817,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z3018,Z6818,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z325 71),(R Z4695 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5404 u117 117),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2187 u110 110),Z6060,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3390,(R Z6994 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z517 u27 27),(R Z4854 u76 76),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u126 Z1539 126),Z5630,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6362 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3727,(R Z7337 u77 77),Z3727,Z3727⟩⟩,⟨⟨(R u65 Z843 65),Z5006,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1744,(R Z5722 u107 107),Z1744,Z1744⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6568 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨(R Z4248 u86 86),(R Z7641 u116 116),(R Z4248 u86 86),(R Z4248 u86 86)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4548,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5336 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),Z5844,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6850,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4744 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1340,Z5534,Z1340,Z1340⟩,⟨Z2252,(R Z6130 u28 28),Z2252,Z2252⟩,⟨Z3447,Z7084,Z3447,Z3447⟩⟩,⟨⟨Z623,(R (R Z4873 u76 76) u107 107),Z623,Z623⟩,⟨(R u91 Z1585 91),(R Z5656 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2548 121),Z6416,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3868,(R Z7491 u28 28),Z3868,Z3868⟩⟩,⟨⟨(R Z888 u20 20),Z5036,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1763,Z5750,Z1763,Z1763⟩,⟨Z2848,Z6632,Z2848,Z2848⟩,⟨Z4303,(R Z7676 u116 116),Z4303,Z4303⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4414,(R Z7734 u28 28),(R u65 Z19 65)⟩,⟨(R u91 Z961 91),(R (R Z5235 u36 36) u86 86),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5777,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z6713,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z267,(R Z4603 u107 107),Z267,Z267⟩,⟨Z1196,Z5370,Z1196,Z1196⟩,⟨(R u40 (R Z2055 u36 36) 40),Z5980,(R u40 (R Z2055 u36 36) 40),(R u40 (R Z2055 u36 36) 40)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z6895,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z443,(R (R Z4795 u76 76) u117 117),Z443,Z443⟩,⟨(R u91 Z1393 91),Z5564,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2313,Z6200,Z2313,Z2313⟩,⟨Z3559,Z7160,Z3559,Z3559⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4901 u76 76),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u1 Z1666 1),(R Z5684 u36 36),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2622,(R Z6486 u116 116),Z2622,Z2622⟩,⟨(R (R Z4036 u76 76) u117 117),Z7553,(R (R Z4036 u76 76) u117 117),(R (R Z4036 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨Z35,Z4464,(R Z7758 u28 28),Z35⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5270 u86 86),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1902,(R Z5799 u107 107),Z1902,Z1902⟩,⟨(R u121 Z2957 121),Z6761,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4659 u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1235,(R Z5388 u107 107),Z1235,Z1235⟩,⟨Z2151,Z6026,Z2151,Z2151⟩,⟨Z3359,(R Z6957 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z484,(R (R Z4838 u36 36) u76 76),Z484,Z484⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5608 u107 107),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u63 Z2409 63),(R Z6264 u77 77),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3649,Z7266,Z3649,Z3649⟩⟩,⟨⟨(R u80 Z808 80),Z4950,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1718,Z5709,Z1718,Z1718⟩,⟨Z2665,Z6532,Z2665,Z2665⟩,⟨(R (R Z4208 u36 36) u86 86),(R (R Z7595 u28 28) u116 116),(R (R Z4208 u36 36) u86 86),(R (R Z4208 u36 36) u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4505 u36 36),Z7822,(R u65 Z67 65)⟩,⟨(R Z1075 u117 117),(R (R Z5294 u86 86) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1969,Z5821,Z1969,Z1969⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6825,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z329 71),Z4702,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1296,Z5410,Z1296,Z1296⟩,⟨Z2198,Z6072,Z2198,Z2198⟩,⟨Z3417,(R (R Z6999 u28 28) u116 116),Z3417,Z3417⟩⟩,⟨⟨Z548,(R Z4860 u76 76),Z548,Z548⟩,⟨Z1553,Z5636,Z1553,Z1553⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),Z6380,(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176)⟩,⟨Z3756,(R (R Z7356 u28 28) u77 77),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z854 65),Z5015,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1751,Z5732,Z1751,Z1751⟩,⟨(R u126 Z2812 126),Z6580,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z4272,(R Z7648 u28 28),Z4272,Z4272⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4560,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u7 Z1145 7),(R Z5348 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),Z5850,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6868,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4768 u76 76) u86 86),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 Z1373 91),(R Z5542 u107 107),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2261,Z6146,Z2261,Z2261⟩,⟨Z3498,Z7101,Z3498,Z3498⟩⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R Z4878 u76 76),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1606,(R (R Z5663 u36 36) u107 107),Z1606,Z1606⟩,⟨Z2570,Z6428,Z2570,Z2570⟩,⟨(R (R Z3984 u76 76) u86 86),Z7504,(R (R Z3984 u76 76) u86 86),(R (R Z3984 u76 76) u86 86)⟩⟩,⟨⟨(R u84 Z904 84),Z5045,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1782,(R Z5756 u107 107),Z1782,Z1782⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6646 u116 116),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨Z4308,(R Z7691 u28 28),Z4308,Z4308⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4384,Z7712,(R u1 Z5 1)⟩,⟨(R (R Z938 u20 20) u27 27),Z5054,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1794,(R Z5764 u117 117),Z1794,Z1794⟩,⟨Z2878,(R Z6666 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R Z189 u76 76),Z4568,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1161 71),(R Z5355 u36 36),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2022 71),(R Z5863 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3204 126),(R Z6883 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4778 u76 76) u86 86),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u91 Z1378 91),(R Z5551 u107 107),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2280,(R Z6164 u116 116),Z2280,Z2280⟩,⟨Z3506,Z7122,Z3506,Z3506⟩⟩,⟨⟨(R u80 Z690 80),(R Z4884 u76 76),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R Z5670 u36 36),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6446,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨(R (R Z4002 u36 36) u76 76),Z7516,(R (R Z4002 u36 36) u76 76),(R (R Z4002 u36 36) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4428,(R Z7744 u28 28),(R u65 Z24 65)⟩,⟨(R u84 Z1002 84),(R (R (R Z5249 u36 36) u86 86) u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1871,(R Z5784 u117 117),Z1871,Z1871⟩,⟨(R u57 Z2946 57),Z6723,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z291,Z4628,Z291,Z291⟩,⟨(R Z1205 u20 20),Z5376,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 Z2091 57),(R Z5992 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3321,Z6909,Z3321,Z3321⟩⟩,⟨⟨Z456,(R Z4819 u76 76),Z456,Z456⟩,⟨(R u91 Z1427 91),Z5578,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2332,Z6224,Z2332,Z2332⟩,⟨Z3611,Z7211,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z751 71),(R Z4931 u86 86),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1689 65),(R Z5691 u36 36),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,Z6498,Z2632,Z2632⟩,⟨(R Z4076 u36 36),Z7572,(R Z4076 u36 36),(R Z4076 u36 36)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4478 u36 36) u107 107),(R Z7767 u28 28),(R u1 Z40 1)⟩,⟨Z1032,(R Z5275 u86 86),Z1032,Z1032⟩,⟨(R Z1922 u117 117),(R Z5805 u107 107),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2962 121),Z6794,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4675,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1256 u27 27),Z5395,(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2164,(R Z6040 u77 77),Z2164,Z2164⟩,⟨Z3378,Z6979,Z3378,Z3378⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4843 u36 36) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R Z1496 u77 77),(R Z5618 u107 107),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2423,(R (R Z6288 u77 77) u116 116),Z2423,Z2423⟩,⟨Z3670,(R Z7292 u116 116),Z3670,Z3670⟩⟩,⟨⟨(R u1 Z817 1),Z4985,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1735 u36 36),Z5714,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z6546 u28 28),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,⟨(R Z4232 u86 86),Z7619,(R Z4232 u86 86),(R Z4232 u86 86)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4528,Z7850,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5301 u86 86),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1976 u104 104) u110 110),Z5830,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z6841 u28 28),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z334,(R Z4712 u117 117),Z334,Z334⟩,⟨Z1322,(R Z5521 u36 36),Z1322,Z1322⟩,⟨(R Z2215 u171 171),(R Z6094 u116 116),(R Z2215 u171 171),(R Z2215 u171 171)⟩,⟨Z3427,Z7031,Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u140 140),(R Z4865 u76 76),(R (R (R Z572 u16 16) u28 28) u140 140),(R (R (R Z572 u16 16) u28 28) u140 140)⟩,⟨(R u63 Z1568 63),Z5644,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u57 Z2512 57),Z6398,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3800,(R Z7371 u77 77),Z3800,Z3800⟩⟩,⟨⟨Z871,(R Z5022 u107 107),Z871,Z871⟩,⟨Z1756,(R Z5739 u117 117),Z1756,Z1756⟩,⟨(R u63 Z2827 63),Z6602,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z4291,Z7659,Z4291,Z4291⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4403,Z7722,(R u1 Z12 1)⟩,⟨(R Z943 u27 27),(R (R Z5204 u86 86) u117 117),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1815 u107 107),Z5769,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u40 Z2897 40),(R Z6694 u116 116),(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4581,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5360 u36 36),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u40 Z2033 40),Z5956,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u63 Z3228 63),Z6888,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4782 u76 76) u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1386 91),(R (R Z5555 u107 107) u117 117),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6180,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3522,(R Z7134 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z705,(R Z4891 u76 76),Z705,Z705⟩,⟨(R u80 Z1640 80),(R (R Z5675 u36 36) u107 107),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2608 u116 116),(R Z6456 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨(R (R Z4014 u76 76) u107 107),(R Z7527 u28 28),(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4448,(R Z7750 u28 28),(R u65 Z28 65)⟩,⟨(R u84 Z1010 84),(R (R Z5256 u36 36) u86 86),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1888,(R Z5791 u107 107),Z1888,Z1888⟩,⟨(R u121 Z2950 121),Z6742,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z297 u86 86),Z4640,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u84 Z1215 84),Z5380,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 Z2117 121),Z6004,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3326,(R Z6925 u77 77),Z3326,Z3326⟩⟩,⟨⟨Z462,(R Z4824 u76 76),Z462,Z462⟩,⟨(R u84 Z1435 84),Z5584,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2347 u77 77),(R Z6240 u77 77),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3635,Z7242,Z3635,Z3635⟩⟩,⟨⟨(R u80 Z798 80),(R Z4935 u86 86),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u65 Z1698 65),(R Z5696 u36 36),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2657,Z6508,Z2657,Z2657⟩,⟨(R Z4107 u117 117),Z7587,(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4486 u36 36),Z7783,(R u1 Z44 1)⟩,⟨Z1047,(R (R Z5280 u86 86) u107 107),Z1047,Z1047⟩,⟨(R u40 Z1928 40),(R (R Z5811 u107 107) u117 117),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6808 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4683,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1271 121),Z5400,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2183 u110 110),Z6054,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3385,(R Z6990 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z500,(R (R Z4847 u36 36) u76 76),Z500,Z500⟩,⟨(R u126 Z1530 126),(R Z5623 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2449 u107 107),Z6356,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3694,(R (R Z7322 u28 28) u77 77),Z3694,Z3694⟩⟩,⟨⟨(R u1 Z828 1),(R Z4996 u36 36),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1740,(R Z5719 u107 107),Z1740,Z1740⟩,⟨Z2735,(R Z6560 u28 28),Z2735,Z2735⟩,⟨(R Z4243 u86 86),(R Z7633 u28 28),(R Z4243 u86 86),(R Z4243 u86 86)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4543,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1129,(R (R Z5307 u86 86) u117 117),Z1129,Z1129⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z5839 u117 117),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R Z6846 u28 28) u116 116),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4734 u76 76) u86 86),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1337,(R Z5526 u36 36),Z1337,Z1337⟩,⟨Z2246,Z6118,Z2246,Z2246⟩,⟨Z3443,Z7050,Z3443,Z3443⟩⟩,⟨⟨Z618,(R (R Z4870 u76 76) u107 107),Z618,Z618⟩,⟨Z1581,Z5650,Z1581,Z1581⟩,⟨(R u121 Z2541 121),Z6408,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3825,(R (R Z7386 u77 77) u116 116),Z3825,Z3825⟩⟩,⟨⟨Z884,(R Z5027 u107 107),Z884,Z884⟩,⟨Z1760,Z5744,Z1760,Z1760⟩,⟨(R u63 Z2836 63),Z6620,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨(R Z4299 u117 117),Z7672,(R Z4299 u117 117),(R Z4299 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4409,(R Z7730 u116 116),(R u1 Z16 1)⟩,⟨(R u84 Z950 84),(R Z5227 u86 86),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1848,Z5774,Z1848,Z1848⟩,⟨(R (R Z2926 u116 116) u128 128),Z6708,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4594 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1175 71),Z5366,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u40 (R Z2052 u36 36) 40),Z5974,(R u40 (R Z2052 u36 36) 40),(R u40 (R Z2052 u36 36) 40)⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),Z6892,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4792 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1390 91),Z5561,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2295,Z6192,Z2295,Z2295⟩,⟨Z3547,Z7146,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z722 7),(R Z4896 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1654 u128 128),(R Z5680 u36 36),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2613,Z6470,Z2613,Z2613⟩,⟨(R Z4024 u76 76),Z7533,(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4460,(R Z7755 u28 28),(R u65 Z32 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5264 u86 86) u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1897,(R Z5796 u107 107),Z1897,Z1897⟩,⟨(R u121 Z2954 121),Z6757,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4655,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1227 84),(R Z5385 u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2131 u107 107),Z6020,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3353,Z6953,Z3353,Z3353⟩⟩,⟨⟨Z473,(R Z4832 u76 76),Z473,Z473⟩,⟨Z1459,(R Z5593 u36 36),Z1459,Z1459⟩,⟨Z2405,(R (R Z6254 u28 28) u77 77),Z2405,Z2405⟩,⟨Z3644,(R Z7254 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),Z4946,(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R u65 Z1704 65),(R (R Z5702 u36 36) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2662 u116 116),Z6524,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨(R Z4192 u86 86),(R Z7591 u28 28),(R Z4192 u86 86),(R Z4192 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4496 u36 36),(R Z7796 u116 116),(R u65 Z64 65)⟩,⟨(R (R Z1072 u86 86) u117 117),(R (R Z5288 u86 86) u117 117),(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,⟨Z1956,Z5818,Z1956,Z1956⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6819 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4696 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1279 121),Z5405,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2188 u110 110),(R Z6062 u28 28),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3412,(R Z6995 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R Z519 u27 27),(R Z4856 u76 76),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u126 Z1542 126),Z5632,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6364 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3729,(R Z7342 u77 77),Z3729,Z3729⟩⟩,⟨⟨(R u65 Z845 65),(R Z5008 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1746,(R Z5723 u107 107),Z1746,Z1746⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6572,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨Z4260,Z7642,Z4260,Z4260⟩⟩⟩,⟨⟨⟨Z141,(R Z4554 u107 107),Z141,Z141⟩,⟨(R u7 Z1139 7),Z5338,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),Z5845,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6857,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4745 u76 76),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u91 Z1369 91),Z5537,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2254,(R Z6132 u28 28),Z2254,Z2254⟩,⟨Z3449,(R Z7085 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z625,(R (R Z4874 u76 76) u107 107),Z625,Z625⟩,⟨(R u91 Z1590 91),(R (R Z5659 u36 36) u117 117),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2556 u117 117),Z6422,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3962,Z7495,Z3962,Z3962⟩⟩,⟨⟨(R u84 Z892 84),(R Z5038 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1764,(R Z5753 u107 107),Z1764,Z1764⟩,⟨Z2857,Z6638,Z2857,Z2857⟩,⟨Z4304,Z7677,Z4304,Z4304⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4415,(R Z7735 u28 28),(R u65 Z20 65)⟩,⟨(R u84 Z997 84),(R Z5237 u86 86),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5779 u117 117),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u57 Z2939 57),Z6714,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z268,(R Z4612 u107 107),Z268,Z268⟩,⟨Z1197,Z5371,Z1197,Z1197⟩,⟨(R u40 (R Z2056 u36 36) 40),Z5984,(R u40 (R Z2056 u36 36) 40),(R u40 (R Z2056 u36 36) 40)⟩,⟨Z3317,Z6897,Z3317,Z3317⟩⟩,⟨⟨Z446,(R Z4796 u76 76),Z446,Z446⟩,⟨(R u91 Z1421 91),Z5570,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6206,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3606,Z7162,Z3606,Z3606⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4921 u86 86),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u1 Z1672 1),(R Z5685 u36 36),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2623,(R Z6488 u116 116),Z2623,Z2623⟩,⟨(R Z4040 u76 76),(R Z7555 u116 116),(R Z4040 u76 76),(R Z4040 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4470 u36 36),(R Z7763 u28 28),(R u1 Z36 1)⟩,⟨Z1023,(R Z5271 u86 86),Z1023,Z1023⟩,⟨Z1908,(R Z5800 u107 107),Z1908,Z1908⟩,⟨(R u121 Z2958 121),(R Z6767 u77 77),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4660 u117 117),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u57 Z1242 57),Z5390,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6028,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3372,(R Z6961 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z485,(R (R Z4839 u36 36) u76 76),Z485,Z485⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5611,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u63 Z2411 63),(R Z6268 u77 77),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3651,Z7272,Z3651,Z3651⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),Z4973,(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1729,Z5710,Z1729,Z1729⟩,⟨Z2667,(R Z6536 u28 28),Z2667,Z2667⟩,⟨(R Z4215 u86 86),(R Z7596 u28 28),(R Z4215 u86 86),(R Z4215 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4506 u36 36),Z7831,(R u65 Z68 65)⟩,⟨Z1077,(R Z5295 u86 86),Z1077,Z1077⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z5824 u117 117),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6828,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z330 71),Z4703,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5413 u117 117),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2202,Z6074,Z2202,Z2202⟩,⟨Z3418,(R Z7000 u28 28),Z3418,Z3418⟩⟩,⟨⟨Z550,(R Z4861 u76 76),Z550,Z550⟩,⟨Z1556,Z5638,Z1556,Z1556⟩,⟨(R u80 Z2487 80),Z6386,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3793,(R (R Z7358 u28 28) u77 77),Z3793,Z3793⟩⟩,⟨⟨(R u65 Z856 65),Z5016,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1752,(R Z5734 u117 117),Z1752,Z1752⟩,⟨(R u126 Z2815 126),Z6592,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4276,(R Z7649 u28 28),Z4276,Z4276⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4562,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u7 Z1146 7),Z5350,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2016 71),Z5854,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6870,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4773 u76 76) u86 86),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u91 Z1374 91),Z5543,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2264 u36 36),Z6148,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3500,(R Z7108 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R Z4879 u76 76) u117 117),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5665 u36 36),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2576,Z6434,Z2576,Z2576⟩,⟨(R Z3988 u76 76),Z7505,(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩,⟨⟨(R u84 Z905 84),(R Z5047 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1787 u36 36),(R (R Z5757 u107 107) u117 117),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2874 u117 117),(R Z6648 u116 116),(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨Z4372,(R Z7693 u28 28),Z4372,Z4372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4388 u107 107),Z7717,(R u1 Z6 1)⟩,⟨(R Z940 u20 20),(R Z5197 u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1797,Z5765,Z1797,Z1797⟩,⟨(R u40 Z2884 40),(R Z6668 u116 116),(R u40 Z2884 40),(R u40 Z2884 40)⟩⟩,⟨⟨Z194,Z4571,Z194,Z194⟩,⟨(R u71 Z1163 71),(R Z5356 u36 36),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2023 71),(R Z5864 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3206 126),Z6884,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4779 u76 76) u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1379 91),(R Z5552 u107 107),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2282,Z6166,Z2282,Z2282⟩,⟨Z3517,(R Z7128 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u80 Z692 80),(R Z4886 u76 76),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u80 Z1635 80),(R (R Z5672 u36 36) u107 107),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2596,Z6448,Z2596,Z2596⟩,⟨(R (R Z4004 u36 36) u76 76),(R Z7520 u116 116),(R (R Z4004 u36 36) u76 76),(R (R Z4004 u36 36) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4432,(R Z7745 u28 28),(R u65 Z25 65)⟩,⟨(R u84 Z1004 84),(R (R Z5250 u36 36) u86 86),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1873,Z5786,Z1873,Z1873⟩,⟨(R u57 Z2947 57),Z6725,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z294 u86 86),Z4631,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1206,Z5377,Z1206,Z1206⟩,⟨(R u57 Z2093 57),Z5996,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3322,Z6911,Z3322,Z3322⟩⟩,⟨⟨Z457,(R Z4820 u76 76),Z457,Z457⟩,⟨(R u91 (R u84 Z1429 84) 91),Z5579,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨(R (R Z2344 u77 77) u110 110),(R Z6226 u116 116),(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,⟨Z3613,(R Z7217 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u80 Z787 80),(R Z4932 u86 86),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u65 Z1692 65),(R Z5693 u36 36),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2651,Z6500,Z2651,Z2651⟩,⟨Z4084,Z7577,Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4480 u36 36) u107 107),(R (R Z7768 u28 28) u116 116),(R u1 Z41 1)⟩,⟨Z1038,(R (R Z5277 u86 86) u107 107),Z1038,Z1038⟩,⟨(R Z1923 u117 117),(R (R Z5807 u107 107) u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2963 121),Z6795,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4676,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5397,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2166,Z6046,Z2166,Z2166⟩,⟨Z3380,(R Z6980 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4844 u36 36) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1497 u77 77),(R Z5619 u107 107),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨Z2429,(R Z6292 u77 77),Z2429,Z2429⟩,⟨Z3689,(R Z7308 u77 77),Z3689,Z3689⟩⟩,⟨⟨(R u1 Z823 1),Z4989,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1736 u36 36),Z5715,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z6548 u28 28),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,⟨(R Z4233 u86 86),Z7620,(R Z4233 u86 86),(R Z4233 u86 86)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4531,(R Z7851 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z5303 u86 86) u117 117),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1977,(R Z5832 u117 117),Z1977,Z1977⟩,⟨Z3071,(R Z6842 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z335 7),(R Z4716 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1328,(R Z5522 u36 36),Z1328,Z1328⟩,⟨Z2242,Z6100,Z2242,Z2242⟩,⟨Z3428,(R Z7036 u116 116),Z3428,Z3428⟩⟩,⟨⟨Z609,(R Z4866 u76 76),Z609,Z609⟩,⟨(R u63 Z1569 63),Z5645,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u57 Z2516 57),Z6400,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3821,(R Z7377 u77 77),Z3821,Z3821⟩⟩,⟨⟨Z873,(R Z5023 u107 107),Z873,Z873⟩,⟨Z1757,Z5740,Z1757,Z1757⟩,⟨Z2828,Z6604,Z2828,Z2828⟩,⟨Z4292,Z7660,Z4292,Z4292⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4405 u117 117),Z7727,(R u1 Z13 1)⟩,⟨(R u91 (R u84 Z945 84) 91),(R Z5206 u86 86),(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨(R Z1816 u107 107),(R Z5770 u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z6698,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4582,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5361 u36 36),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u40 Z2044 40),Z5958,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u63 Z3229 63),Z6889,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4787 u36 36) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1387 91),(R Z5556 u107 107),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6184,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3524,(R (R Z7135 u28 28) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z716 7),(R Z4892 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u80 Z1644 80),(R (R (R Z5676 u36 36) u107 107) u117 117),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2610 u116 116),Z6460,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨(R (R Z4016 u76 76) u107 107),(R Z7528 u28 28),(R (R Z4016 u76 76) u107 107),(R (R Z4016 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4451,(R Z7751 u28 28),(R u65 Z29 65)⟩,⟨(R u84 Z1013 84),(R (R Z5259 u86 86) u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1893,(R (R Z5792 u107 107) u117 117),Z1893,Z1893⟩,⟨(R u121 Z2951 121),(R Z6748 u77 77),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z298 u86 86),Z4642,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1217,(R Z5382 u107 107),Z1217,Z1217⟩,⟨(R u121 Z2119 121),Z6006,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3328,(R Z6926 u77 77),Z3328,Z3328⟩⟩,⟨⟨Z464,(R Z4828 u76 76),Z464,Z464⟩,⟨(R u84 Z1438 84),(R (R Z5589 u36 36) u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2401,(R Z6244 u77 77),Z2401,Z2401⟩,⟨Z3637,Z7247,Z3637,Z3637⟩⟩,⟨⟨(R u80 Z799 80),(R Z4940 u36 36),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u65 Z1700 65),(R (R Z5698 u36 36) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,Z6512,Z2658,Z2658⟩,⟨Z4112,(R Z7588 u28 28),Z4112,Z4112⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4491 u36 36),Z7784,(R u1 Z45 1)⟩,⟨Z1049,(R (R (R Z5281 u86 86) u107 107) u117 117),Z1049,Z1049⟩,⟨Z1931,(R (R Z5812 u107 107) u117 117),Z1931,Z1931⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6812,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4684,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5401,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2185 u110 110),Z6056,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3386,Z6991,Z3386,Z3386⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4850 u76 76) u107 107),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u126 Z1533 126),Z5626,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6358,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3696,(R Z7326 u77 77),Z3696,Z3696⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4998 u36 36) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1741,(R Z5720 u107 107),Z1741,Z1741⟩,⟨Z2738,(R (R Z6562 u28 28) u116 116),Z2738,Z2738⟩,⟨(R Z4244 u86 86),Z7637,(R Z4244 u86 86),(R Z4244 u86 86)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4544,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5308 u86 86) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5841,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z6847 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z4739 u36 36) u76 76),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1338,(R Z5529 u36 36),Z1338,Z1338⟩,⟨Z2248,Z6124,Z2248,Z2248⟩,⟨Z3445,(R (R Z7058 u28 28) u77 77),Z3445,Z3445⟩⟩,⟨⟨Z620,(R (R Z4871 u76 76) u107 107),Z620,Z620⟩,⟨Z1582,(R (R Z5654 u36 36) u107 107),Z1582,Z1582⟩,⟨(R u121 Z2542 121),(R Z6410 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3854,(R Z7392 u77 77),Z3854,Z3854⟩⟩,⟨⟨(R Z885 u20 20),Z5030,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1761,Z5745,Z1761,Z1761⟩,⟨(R u63 Z2839 63),(R Z6622 u116 116),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨(R Z4300 u117 117),Z7674,(R Z4300 u117 117),(R Z4300 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4412,Z7731,(R u1 Z17 1)⟩,⟨(R u91 (R u84 Z952 84) 91),(R (R Z5231 u86 86) u117 117),(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1853,(R Z5775 u117 117),Z1853,Z1853⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6710 u116 116),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z247,(R Z4596 u107 107),Z247,Z247⟩,⟨Z1182,Z5368,Z1182,Z1182⟩,⟨(R u40 (R Z2053 u36 36) 40),Z5976,(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),Z6893,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R Z436 u77 77),(R Z4793 u76 76),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R u91 Z1391 91),(R Z5562 u117 117),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2308,(R Z6194 u28 28),Z2308,Z2308⟩,⟨Z3550,Z7155,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4898 u76 76) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,(R Z5681 u36 36),Z1659,Z1659⟩,⟨Z2619,Z6472,Z2619,Z2619⟩,⟨(R Z4028 u76 76),Z7539,(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4462,(R Z7756 u28 28),(R u65 Z33 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5266 u86 86),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1898,(R Z5797 u107 107),Z1898,Z1898⟩,⟨(R u121 Z2955 121),Z6758,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4656,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1228,(R (R Z5386 u107 107) u117 117),Z1228,Z1228⟩,⟨Z2136,(R Z6022 u116 116),Z2136,Z2136⟩,⟨Z3355,Z6955,Z3355,Z3355⟩⟩,⟨⟨Z476,(R (R Z4834 u76 76) u117 117),Z476,Z476⟩,⟨Z1461,(R Z5596 u36 36),Z1461,Z1461⟩,⟨(R u63 Z2407 63),(R (R Z6256 u28 28) u77 77),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3645,(R (R Z7255 u28 28) u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z4948 u117 117),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1712,(R (R Z5703 u36 36) u117 117),Z1712,Z1712⟩,⟨(R Z2663 u116 116),(R Z6526 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨(R Z4200 u86 86),(R Z7593 u28 28),(R Z4200 u86 86),(R Z4200 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4498 u36 36) u117 117),Z7812,(R u65 Z65 65)⟩,⟨(R (R Z1073 u86 86) u117 117),(R Z5289 u86 86),(R (R Z1073 u86 86) u117 117),(R (R Z1073 u86 86) u117 117)⟩,⟨Z1957,(R Z5819 u117 117),Z1957,Z1957⟩,⟨(R u57 Z3020 57),Z6822,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4699,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1280 121),Z5406,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2194,(R Z6064 u28 28),Z2194,Z2194⟩,⟨Z3413,(R Z6997 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u91 Z531 91),(R Z4857 u76 76),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u126 Z1545 126),Z5633,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2454,Z6368,Z2454,Z2454⟩,⟨Z3732,(R Z7347 u77 77),Z3732,Z3732⟩⟩,⟨⟨(R u65 Z847 65),Z5010,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1749,(R Z5728 u117 117),Z1749,Z1749⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6576,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨Z4264,(R Z7645 u28 28),Z4264,Z4264⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4556 u107 107),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1141 7),Z5342,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),(R Z5847 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3120 u128 128),Z6863,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4748 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1370 91),(R Z5538 u117 117),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2255,Z6138,Z2255,Z2255⟩,⟨Z3489,Z7089,Z3489,Z3489⟩⟩,⟨⟨Z652,(R Z4876 u76 76),Z652,Z652⟩,⟨(R u91 Z1591 91),(R Z5660 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2560,Z6424,Z2560,Z2560⟩,⟨Z3966,(R Z7502 u28 28),Z3966,Z3966⟩⟩,⟨⟨(R u84 Z894 84),Z5040,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1765,(R Z5754 u107 107),Z1765,Z1765⟩,⟨Z2858,Z6642,Z2858,Z2858⟩,⟨Z4306,Z7682,Z4306,Z4306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4416,(R Z7737 u28 28),(R u65 Z21 65)⟩,⟨(R u84 Z998 84),(R Z5240 u86 86),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1868 u116 116),Z5780,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u57 Z2940 57),Z6717,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z269,(R Z4613 u107 107),Z269,Z269⟩,⟨Z1198,(R Z5373 u107 107),Z1198,Z1198⟩,⟨Z2083,Z5986,Z2083,Z2083⟩,⟨Z3318,Z6898,Z3318,Z3318⟩⟩,⟨⟨Z452,(R Z4797 u76 76),Z452,Z452⟩,⟨(R u91 (R u84 Z1422 84) 91),(R Z5573 u117 117),(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6208,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3608,Z7167,Z3608,Z3608⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4924 u86 86),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u1 Z1674 1),(R Z5687 u36 36),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2625,Z6492,Z2625,Z2625⟩,⟨(R Z4042 u76 76),(R Z7566 u116 116),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4472 u36 36),(R (R Z7764 u28 28) u116 116),(R u1 Z37 1)⟩,⟨Z1025,(R Z5272 u86 86),Z1025,Z1025⟩,⟨Z1919,(R Z5802 u107 107),Z1919,Z1919⟩,⟨(R u121 Z2959 121),(R Z6772 u77 77),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4664,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1244 57),Z5391,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6030,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3373,Z6965,Z3373,Z3373⟩⟩,⟨⟨Z486,(R (R (R Z4840 u36 36) u76 76) u107 107),Z486,Z486⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5613 u117 117),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2412,(R Z6272 u77 77),Z2412,Z2412⟩,⟨Z3661,Z7279,Z3661,Z3661⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),Z4977,(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1731,Z5711,Z1731,Z1731⟩,⟨Z2668,(R Z6538 u28 28),Z2668,Z2668⟩,⟨(R Z4216 u86 86),Z7599,(R Z4216 u86 86),(R Z4216 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4508 u36 36),(R Z7832 u116 116),(R u65 Z69 65)⟩,⟨Z1079,(R Z5296 u86 86),Z1079,Z1079⟩,⟨(R (R Z1972 u104 104) u110 110),Z5826,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u57 Z3032 57),Z6833,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4704,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5415,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2207,Z6076,Z2207,Z2207⟩,⟨Z3420,Z7003,Z3420,Z3420⟩⟩,⟨⟨Z555,(R Z4862 u76 76),Z555,Z555⟩,⟨(R u63 Z1557 63),(R Z5639 u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6392,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3794,(R (R Z7359 u28 28) u77 77),Z3794,Z3794⟩⟩,⟨⟨Z859,(R Z5017 u117 117),Z859,Z859⟩,⟨Z1753,Z5735,Z1753,Z1753⟩,⟨(R (R Z2821 u86 86) u117 117),(R Z6594 u116 116),(R (R Z2821 u86 86) u117 117),(R (R Z2821 u86 86) u117 117)⟩,⟨Z4284,(R (R Z7650 u28 28) u116 116),Z4284,Z4284⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4564,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u7 Z1148 7),(R Z5352 u36 36),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2018 71),Z5855,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6871,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z387,(R (R Z4774 u76 76) u86 86),Z387,Z387⟩,⟨(R u91 Z1375 91),Z5545,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2267 u36 36),Z6154,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3501,Z7112,Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z4880 u76 76),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R Z5666 u36 36),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6440,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨(R Z3996 u76 76),Z7506,(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩,⟨⟨(R u84 Z906 84),Z5049,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1788 u36 36),(R Z5758 u107 107),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6650,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨(R Z4374 u36 36),(R (R Z7695 u28 28) u116 116),(R Z4374 u36 36),(R Z4374 u36 36)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40903 ok40903)
