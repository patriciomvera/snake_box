import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s31847 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506553) (lf 155653) (lf 155653)) (node (lf 1026915284114751620) (lf 1026930672914726936) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979623499) (lf 123151745466452) (lf 58829979623499) (lf 58829979623499)) (node (lf 128108608659657) (lf 6272613637970259607564) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 112710479093893) (lf 1035913683047514123) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449485359) (lf 1035913683047972892) (lf 7449485359) (lf 7449485359)) (node (lf 5436448841) (lf 693631316683603980) (lf 5436448841) (lf 5436448841)) (node (lf 1153058410180968664) (lf 8560027923010472411158) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 85771907383428) (lf 1035933476740448320) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015911276699) (lf 8412724198492798189612) (lf 105015911276699) (lf 105015911276699)) (node (lf 999919527894007962) (lf 12349243412) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3375389) (lf 8560199070791429079082) (lf 3375389) (lf 3375389))) (node (node (lf 6375596059) (lf 1117015860944044043) (lf 6375596059) (lf 6375596059)) (node (lf 13356277955) (lf 981890277923536960) (lf 13356277955) (lf 13356277955)) (node (lf 15369789603) (lf 130853024677926) (lf 15369789603) (lf 15369789603)) (lf 3440973))) (node (node (node (lf 1597575) (lf 85770966892568) (lf 1597575) (lf 1597575)) (node (lf 1333122667527847972) (lf 119852807929880) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 1679437) (lf 1008926169741606998) (lf 1679437) (lf 1679437)) (node (lf 15906676909) (lf 909828289194442764) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695883) (lf 1008900883859898412) (lf 1695883) (lf 1695883)) (node (lf 16040583343) (lf 1008892085552283676) (lf 16040583343) (lf 16040583343)) (node (lf 1008921229322190992) (lf 134704671178778) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1810621) (lf 7305631313796454940698) (lf 1810621) (lf 1810621))) (node (node (lf 102815008792731) (lf 1026932871938015243) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738356244527) (lf 8043681238323460374586) (lf 35738356244527) (lf 35738356244527)) (node (lf 123710025195727) (lf 12349259798) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162411) (lf 1044943977549987910) (lf 3162411) (lf 3162411))) (node (node (lf 53328528777241) (lf 864776894657298456) (lf 53328528777241) (lf 53328528777241)) (node (lf 112713432342723) (lf 9150620994035402981440) (lf 112713432342723) (lf 112713432342723)) (node (lf 128108474179749) (lf 13154844740) (lf 128108474179749) (lf 128108474179749)) (lf 3391835))) (node (node (node (lf 13221601413) (lf 9060384792) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 136347495776280) (lf 1417261) (lf 1417261)) (node (lf 121510062301325) (lf 1026940568922259546) (lf 121510062301325) (lf 121510062301325)) (node (lf 202317119488048) (lf 6272613642368306118676) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 11879456909) (lf 918836583665713163) (lf 11879456909) (lf 11879456909)) (node (lf 483379) (lf 864785692227010604) (lf 483379) (lf 483379)) (node (lf 1531270608053633044) (lf 134705745166440) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17248821441) (lf 1044953871544025120) (lf 17248821441) (lf 17248821441))) (node (node (lf 10477894764999764770828) (lf 136347495596039) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12819325103) (lf 1116994970223034426) (lf 12819325103) (lf 12819325103)) (node (lf 123710025212113) (lf 91270202834976) (lf 123710025212113) (lf 123710025212113)) (node (lf 3391803) (lf 8560289163674697580624) (lf 3391803) (lf 3391803))) (node (node (lf 8265006124671624773776) (lf 94563771711512) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 56630687883331) (lf 1026930672914841672) (lf 56630687883331) (lf 56630687883331)) (node (lf 108203214782563847118569510) (lf 111063962566726) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3539297))) (node (node (node (lf 614411) (lf 774704906874748956) (lf 614411) (lf 614411)) (node (lf 103915728511141) (lf 864776897476165660) (lf 103915728511141) (lf 103915728511141)) (node (lf 6375989323) (lf 16442982432) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 828755799856988180) (lf 1859763) (lf 1859763))) (node (node (lf 12013723795) (lf 1116994970222805003) (lf 12013723795) (lf 12013723795)) (node (lf 12819259559) (lf 9150503889449974857772) (lf 12819259559) (lf 12819259559)) (node (lf 52232909840411) (lf 93467883945996) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162383) (lf 7305703377987562766374) (lf 3162383) (lf 3162383))) (node (node (lf 103914654638221) (lf 1008926169741606923) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557171361) (lf 8043681241621995257920) (lf 106115557171361) (lf 106115557171361)) (node (lf 8302034753247350751392) (lf 114360215797796) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3547567)) (node (node (lf 15235113123) (lf 1116994970222805016) (lf 15235113123) (lf 15235113123)) (node (lf 1477237857751474246) (lf 1117002666804592712) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 7047274597) (lf 828743704692031500) (lf 7047274597) (lf 7047274597)) (lf 3285391)))) (node (node (node (node (lf 286739) (lf 3375485) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 112155823800344) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 1026940568519524436) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136355080093924) (lf 972865489837752332) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 7526974222789667537028) (lf 1116978478555529244) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243495) (lf 1008892084881113116) (lf 4228243495) (lf 4228243495)) (node (lf 53331750363153) (lf 1103466581033435156) (lf 53331750363153) (lf 53331750363153)) (node (lf 1007707) (lf 909828289865531414) (lf 1007707) (lf 1007707))) (node (node (lf 84023517438318590189256710) (lf 1116998268757737483) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 855787295844221082) (lf 1116987273641803820) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101305037) (lf 111060607123476) (lf 15101305037) (lf 15101305037)) (node (lf 3490077) (lf 936849889374634032) (lf 3490077) (lf 3490077))) (node (node (lf 10805829783) (lf 125351439925259) (lf 10805829783) (lf 10805829783)) (node (lf 13624729795) (lf 105560230510656) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 108863060230186) (lf 1876069) (lf 1876069)) (lf 3178833))) (node (node (node (lf 1335443) (lf 94560952975371) (lf 1335443) (lf 1335443)) (node (lf 58827831894059) (lf 1008926169741606936) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535388872717) (lf 1035951066443415638) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960551) (lf 8560181039900245147660) (lf 7449960551) (lf 7449960551))) (node (node (lf 1433759) (lf 1035922481355735084) (lf 1433759) (lf 1433759)) (node (lf 401453) (lf 9150620974244193681436) (lf 401453) (lf 401453)) (node (lf 5839167571) (lf 1044923082735419424) (lf 5839167571) (lf 5839167571)) (node (lf 17248805055) (lf 7305658335394219212826) (lf 17248805055) (lf 17248805055))) (node (node (lf 120409073885339) (lf 1117004865827602439) (lf 120409073885339) (lf 120409073885339)) (node (lf 1432179320012783646) (lf 8412634134196832010298) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 15101321375) (lf 114359276273686) (lf 15101321375) (lf 15101321375)) (node (lf 3391789) (lf 127557845844072) (lf 3391789) (lf 3391789))) (node (node (lf 87045020344130017658339344) (lf 85767678558232) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 112713432342661) (lf 8486421118188385828936) (lf 112713432342661) (lf 112713432342661)) (node (lf 9003056068993060733092) (lf 1769656) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3539291))) (node (node (node (lf 882795696851353733) (lf 119855827861528) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 26941055082509) (lf 8412490002516081475612) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132676) (lf 1026943867457142880) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974899) (lf 7453205263087864905748) (lf 974899) (lf 974899))) (node (node (lf 14027202705) (lf 102263641784378) (lf 14027202705) (lf 14027202705)) (node (lf 12550824099) (lf 9150449846254446313516) (lf 12550824099) (lf 12550824099)) (node (lf 65426780905495) (lf 118760812798026) (lf 65426780905495) (lf 65426780905495)) (node (lf 3260675) (lf 828759099465662500) (lf 3260675) (lf 3260675))) (node (node (lf 1279038238836817932) (lf 119855827861590) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1581121) (lf 981886980462428218) (lf 1581121) (lf 1581121)) (node (lf 123710025179297) (lf 108862389141536) (lf 123710025179297) (lf 123710025179297)) (lf 3522875)) (node (node (lf 2885984291) (lf 94565113888792) (lf 2885984291) (lf 2885984291)) (node (lf 127007486189767) (lf 8265123239698251857992) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407277777095) (lf 127556637229126) (lf 131407277777095) (lf 131407277777095)) (lf 3424613))) (node (node (node (lf 1663115) (lf 837755296490422283) (lf 1663115) (lf 1663115)) (node (lf 130304007577741) (lf 8043681221830785957916) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448523) (lf 16443113520) (lf 14027448523) (lf 14027448523)) (node (lf 2007269) (lf 972874286467776532) (lf 2007269) (lf 2007269))) (node (node (lf 7748434236364146507923) (lf 105562176651328) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 104465954029718) (lf 1026915279752036396) (lf 104465954029718) (lf 104465954029718)) (node (lf 12765696388194831515674) (lf 108861046964236) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3293455) (lf 8781541983078813581350) (lf 3293455) (lf 3293455))) (node (node (lf 6936696433977169445004) (lf 1035947767908483083) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 141300197695649) (lf 9150485886046581620800) (lf 141300197695649) (lf 141300197695649)) (node (lf 9445746396616225063072) (lf 130852890460196) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3211591)) (node (node (lf 6778298403) (lf 105558888153112) (lf 6778298403) (lf 6778298403)) (node (lf 119311039013063) (lf 1035940071327055948) (lf 119311039013063) (lf 119311039013063)) (node (lf 860263) (lf 7674512144379207122956) (lf 860263) (lf 860263)) (lf 3457393)))) (node (node (node (node (lf 1106053) (lf 3473789) (lf 1106053) (lf 1106053)) (node (lf 15503515811) (lf 1117004865827602456) (lf 15503515811) (lf 15503515811)) (node (lf 120410416455883) (lf 1026943867054456916) (lf 120410416455883) (lf 120410416455883)) (node (lf 136355080077512) (lf 7305658327697637818380) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 81605370723245044590002182) (lf 918828887084204043) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 1116978477548617756) (lf 11879702695) (lf 11879702695)) (node (lf 123709085573325) (lf 1103472078591655956) (lf 123709085573325) (lf 123709085573325)) (node (lf 2105581) (lf 8560181045397803286550) (lf 2105581) (lf 2105581))) (node (node (lf 18143619768341) (lf 1008916276754251848) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953559227) (lf 864793388808405050) (lf 12953559227) (lf 12953559227)) (node (lf 1826911) (lf 127553281785876) (lf 1826911) (lf 1826911)) (node (lf 3244321) (lf 7453367408067613327408) (lf 3244321) (lf 3244321))) (node (node (lf 12819095707) (lf 1117018061242564708) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 8486484164185122619456) (lf 15235375299) (lf 15235375299)) (node (lf 1603336999258325028) (lf 12349472816) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3424597))) (node (node (node (lf 1089541) (lf 102258473893899) (lf 1089541) (lf 1089541)) (node (lf 90068884532267570048622602) (lf 1117012562409111576) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1495239061920055308) (lf 126450951569494) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16040911023) (lf 8559964871516177481748) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 94565113888779) (lf 1187857) (lf 1187857)) (node (lf 106114751766673) (lf 837764094462738476) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107619411) (lf 1103509463061299236) (lf 6107619411) (lf 6107619411)) (node (lf 17181687998) (lf 8560054946807259938842) (lf 17181687998) (lf 17181687998))) (node (node (lf 8043492070650799079562) (lf 119852807913483) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953575599) (lf 981886979388637242) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 87971265249306) (lf 1843297) (lf 1843297)) (node (lf 3522861) (lf 8560181070686570725444) (lf 3522861) (lf 3522861))) (node (node (lf 123708011454623) (lf 1035913683047514136) (lf 123708011454623) (lf 123708011454623)) (node (lf 918844288368394372) (lf 981894675970031688) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 61029942616135) (lf 108864402407486) (lf 61029942616135) (lf 61029942616135)) (lf 3277151))) (node (node (node (lf 581639) (lf 123154631229464) (lf 581639) (lf 581639)) (node (lf 1351104630041640972) (lf 837755299711893532) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8707854107422429315212) (lf 1117018059967381604) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811091) (lf 8560009907512451268628) (lf 811091) (lf 811091))) (node (node (lf 1812127763) (lf 1008908580172857402) (lf 1812127763) (lf 1812127763)) (node (lf 169328146415636) (lf 8486403088396713525292) (lf 169328146415636) (lf 169328146415636)) (node (lf 136904298930377) (lf 134705745428584) (lf 136904298930377) (lf 136904298930377)) (node (lf 3482023) (lf 8560081973902582349860) (lf 3482023) (lf 3482023))) (node (node (lf 103914654638235) (lf 125353386082390) (lf 103914654638235) (lf 103914654638235)) (node (lf 1441187619047604256) (lf 9150593969139103825978) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123709890961617) (lf 122056528871456) (lf 123709890961617) (lf 123709890961617)) (lf 3309887)) (node (node (lf 11208532131) (lf 918836583665713176) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177416278150) (lf 8486511190180933402696) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 131407143526567) (lf 127556905664586) (lf 131407143526567) (lf 131407143526567)) (lf 3359079))) (node (node (node (lf 42334217805837) (lf 85770967351324) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488486564) (lf 918820091528314908) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893198023) (lf 16443326538) (lf 13893198023) (lf 13893198023)) (node (lf 2039929) (lf 7674728321559367811092) (lf 2039929) (lf 2039929))) (node (node (lf 46731190542357) (lf 105558888153099) (lf 46731190542357) (lf 46731190542357)) (node (lf 1531963) (lf 1026915279752052780) (lf 1531963) (lf 1531963)) (node (lf 122610245066955) (lf 127552744914956) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227927) (lf 7305703380186586021930) (lf 3227927) (lf 3227927))) (node (node (lf 8117414155484147122316) (lf 1026943869403299936) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9445602264933595545760) (lf 9150503900445091135552) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7181492323) (lf 104464745218086) (lf 7181492323) (lf 7181492323)) (lf 3408201)) (node (node (lf 827429) (lf 1035933474257109016) (lf 827429) (lf 827429)) (node (lf 128107668971721) (lf 981896876067078220) (lf 128107668971721) (lf 128107668971721)) (node (lf 860261) (lf 6272568601973985820684) (lf 860261) (lf 860261)) (lf 3359091)))) (node (node (node (node (lf 1597573) (lf 9059893259) (lf 1597573) (lf 1597573)) (node (lf 7046750245) (lf 125351037141016) (lf 7046750245) (lf 7046750245)) (node (lf 927853687049044106) (lf 125351439925332) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13355992209000575549482) (lf 972870987395973132) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 1433745) (lf 94567060389932) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 981870487788011548) (lf 12819226795) (lf 12819226795)) (node (lf 123709085556881) (lf 118757188919316) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007261) (lf 1044953870872936470) (lf 2007261) (lf 2007261))) (node (node (lf 50031738740763) (lf 1117002667811340360) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953559197) (lf 864793390150582330) (lf 12953559197) (lf 12953559197)) (node (lf 105784551419033653416149022) (lf 90170020102166) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3408169) (lf 1044953872617766960) (lf 3408169) (lf 3408169))) (node (node (lf 14966841503) (lf 136347495776267) (lf 14966841503) (lf 14966841503)) (node (lf 55530505183301) (lf 8486511185782886891584) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307497681093) (lf 14496956464) (lf 130307497681093) (lf 130307497681093)) (lf 3359063))) (node (node (node (lf 2483200005) (lf 109960223064088) (lf 2483200005) (lf 2483200005)) (node (lf 6862972516324592599178) (lf 1117015860944044056) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130305886871749) (lf 8486511200076538052698) (lf 130305886871749) (lf 130305886871749)) (node (lf 202317522337872) (lf 7305604288900155785236) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 3288604689) (lf 1116987273641295883) (lf 3288604689) (lf 3288604689)) (node (lf 864788446912544912) (lf 9150422824656682041388) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698569875) (lf 1044931878828441648) (lf 14698569875) (lf 14698569875)) (node (lf 2105569) (lf 972886381498515482) (lf 2105569) (lf 2105569))) (node (node (lf 18143888236565) (lf 125353654517844) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575583) (lf 1116994970223018042) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457250336) (lf 12349292570) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3473717) (lf 8781560015069509140550) (lf 3473717) (lf 3473717))) (node (node (lf 123708011454609) (lf 864785690750451736) (lf 123708011454609) (lf 123708011454609)) (node (lf 1026932878649892996) (lf 109958277005384) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 61029808136231) (lf 114362363281476) (lf 61029808136231) (lf 61029808136231)) (lf 3440993))) (node (node (node (lf 1138699) (lf 136347495104519) (lf 1138699) (lf 1138699)) (node (lf 130304007577771) (lf 864776896133988380) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436465223) (lf 16442884116) (lf 5436465223) (lf 5436465223)) (node (lf 2007267) (lf 828752501322055700) (lf 2007267) (lf 2007267))) (node (node (lf 10403094675) (lf 1035930178205564986) (lf 10403094675) (lf 10403094675)) (node (lf 12416606359) (lf 918828887755554860) (lf 12416606359) (lf 12416606359)) (node (lf 16644776136) (lf 84671790792716) (lf 16644776136) (lf 16644776136)) (node (lf 3244301) (lf 8560181053094384680996) (lf 3244301) (lf 3244301))) (node (node (lf 103914386186381) (lf 7114244107) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691389089) (lf 1116994970223198266) (lf 106115691389089) (lf 106115691389089)) (node (lf 123709622460577) (lf 96768029491236) (lf 123709622460577) (lf 123709622460577)) (lf 3440961)) (node (node (lf 11476983971) (lf 1008908577555300376) (lf 11476983971) (lf 11476983971)) (node (lf 57729259987013) (lf 1026930673317609544) (lf 57729259987013) (lf 57729259987013)) (node (lf 1044962122311188646) (lf 15571026024) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3441003))) (node (node (node (lf 95118293082253) (lf 85771235803164) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488437388) (lf 9150503880653881835548) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040714439) (lf 16443572328) (lf 16040714439) (lf 16040714439)) (node (lf 25233924200) (lf 7674755343157132083220) (lf 25233924200) (lf 25233924200))) (node (node (lf 85771907383428) (lf 1026926277217255488) (lf 85771907383428) (lf 85771907383428)) (node (lf 11585104751532957843482) (lf 8412697176895033917484) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 999920078253867210) (lf 90169885884436) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3522841) (lf 118759605223466) (lf 3522841) (lf 3522841))) (node (node (lf 4228128799) (lf 1035951068926492768) (lf 4228128799) (lf 4228128799)) (node (lf 4765294659) (lf 1026926274868314176) (lf 4765294659) (lf 4765294659)) (node (lf 7181459491) (lf 114360350015526) (lf 7181459491) (lf 7181459491)) (lf 3260747)) (node (node (lf 125905692565667) (lf 109956800512024) (lf 125905692565667) (lf 125905692565667)) (node (lf 1044953874766045382) (lf 9150611993433217990732) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 8121032777) (lf 7305604284502109274124) (lf 8121032777) (lf 8121032777)) (lf 3408249))))) (node (node (node (node (node (lf 286725) (lf 3539321) (lf 286725) (lf 286725)) (node (lf 125355399856260) (lf 1035937872303685656) (lf 125355399856260) (lf 125355399856260)) (node (lf 58829174300739) (lf 125351037157460) (lf 58829174300739) (lf 58829174300739)) (node (lf 136904835915977) (lf 828750301761896460) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 112711552835717) (lf 1035913685531148316) (lf 112711552835717) (lf 112711552835717)) (node (lf 3154468903) (lf 85769021194268) (lf 3154468903) (lf 3154468903)) (node (lf 44535388905489) (lf 792710508485935116) (lf 44535388905489) (lf 44535388905489)) (node (lf 1153058410180968632) (lf 8560036930209727168534) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10470203524) (lf 105562176831552) (lf 10470203524) (lf 10470203524)) (node (lf 105015911211163) (lf 9150593961442522431532) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305051) (lf 104463537258516) (lf 15101305051) (lf 15101305051)) (node (lf 3391773) (lf 1044953872215113770) (lf 3391773) (lf 3391773))) (node (node (lf 4228112407) (lf 1117015862219309152) (lf 4228112407) (lf 4228112407)) (node (lf 13624713411) (lf 1008911876090413120) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 96768432144426) (lf 15504007363) (lf 15504007363)) (lf 3457357))) (node (node (node (lf 1204363) (lf 85763786211339) (lf 1204363) (lf 1204363)) (node (lf 162734700625956) (lf 123151745466392) (lf 162734700625956) (lf 162734700625956)) (node (lf 44535388921925) (lf 1026940568519524438) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906480301) (lf 936849886958714892) (lf 15906480301) (lf 15906480301))) (node (node (lf 1302663) (lf 1026915282100977708) (lf 1302663) (lf 1302663)) (node (lf 1450033) (lf 9150593952646429409308) (lf 1450033) (lf 1450033)) (node (lf 1008921229322158224) (lf 792721503602212896) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1153055660864929980) (lf 7453205266386399789082) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 120407194837147) (lf 1035940071326973963) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738356244511) (lf 8486403096093294919738) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101321435) (lf 107762206408726) (lf 15101321435) (lf 15101321435)) (node (lf 3195179) (lf 936859785516154954) (lf 3195179) (lf 3195179))) (node (node (lf 53330676293661) (lf 900805692213133336) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907571876035) (lf 1116998268758081600) (lf 125907571876035) (lf 125907571876035)) (node (lf 130307497435301) (lf 13289062470) (lf 130307497435301) (lf 130307497435301)) (lf 3440987))) (node (node (node (lf 11074183301) (lf 5637341195) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131685) (lf 7084324429206577840156) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323533) (lf 9150612001129799385178) (lf 130306155323533) (lf 130306155323533)) (node (lf 1007735) (lf 828750302298767380) (lf 1007735) (lf 1007735))) (node (node (lf 14026940557) (lf 102263641767994) (lf 14026940557) (lf 14026940557)) (node (lf 1532083) (lf 8043645201829859950636) (lf 1532083) (lf 1532083)) (node (lf 186922681532436) (lf 1103492972131467326) (lf 186922681532436) (lf 186922681532436)) (node (lf 3162371) (lf 7231889378995314442276) (lf 3162371) (lf 3162371))) (node (node (lf 10477894764999764770828) (lf 136348502523988) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12819325087) (lf 8265123232001670463546) (lf 12819325087) (lf 12819325087)) (node (lf 123710025212065) (lf 96767761055776) (lf 123710025212065) (lf 123710025212065)) (lf 3440955)) (node (node (lf 1008911880453079184) (lf 981879282806915096) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 98530627489893313900199942) (lf 1035937872303800392) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777123) (lf 114362497499206) (lf 131407277777123) (lf 131407277777123)) (lf 3309923))) (node (node (node (lf 1155211) (lf 774704900767711243) (lf 1155211) (lf 1155211)) (node (lf 97318390243469) (lf 9150449837458353291292) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 16443015204) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 7453250299084138692628) (lf 1728691) (lf 1728691))) (node (node (lf 14161207443) (lf 1116994971498381370) (lf 14161207443) (lf 14161207443)) (node (lf 104465954128038) (lf 94563772039212) (lf 104465954128038) (lf 104465954128038)) (node (lf 12765696389844703002698) (lf 96766418878476) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3211535) (lf 8781442903887011250214) (lf 3211535) (lf 3211535))) (node (node (lf 121506840682637) (lf 1008926172627337306) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115557105825) (lf 8265042170506912530496) (lf 106115557105825) (lf 106115557105825)) (node (lf 9445746397716005191840) (lf 14496858148) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3178821)) (node (node (lf 8338730055520019054755) (lf 900825483422728216) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1477237857751474244) (lf 1026932871938080844) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 7047274597) (lf 7231790286609372577804) (lf 7047274597) (lf 7047274597)) (lf 3375473)))) (node (node (node (node (lf 548883) (lf 3391869) (lf 548883) (lf 548883)) (node (lf 6912532515) (lf 981896874993221656) (lf 6912532515) (lf 6912532515)) (node (lf 99740291233317385855918090) (lf 1035947767908483156) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 128108541542600) (lf 8560009903114404757516) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7527046280383705464964) (lf 1116978477548142603) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468967) (lf 1026906483659030556) (lf 7449468967) (lf 7449468967)) (node (lf 5436416017) (lf 693635714730115092) (lf 5436416017) (lf 5436416017)) (node (lf 1007675) (lf 1044936278686892054) (lf 1007675) (lf 1007675))) (node (node (lf 10256777031044682629126) (lf 1116998270033264704) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 855787295844155546) (lf 7379562422871689527354) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101304989) (lf 114359142055956) (lf 15101304989) (lf 15101304989)) (node (lf 3522845) (lf 118759605272624) (lf 3522845) (lf 3522845))) (node (node (lf 12819112095) (lf 125353654567012) (lf 12819112095) (lf 12819112095)) (node (lf 14161600707) (lf 1116998268757917760) (lf 14161600707) (lf 14161600707)) (node (lf 1603338648727339076) (lf 14496907306) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3342673))) (node (node (node (lf 1597587) (lf 94567328481304) (lf 1597587) (lf 1597587)) (node (lf 58827831861283) (lf 1026940568519524376) (lf 58827831861283) (lf 58827831861283)) (node (lf 1495239061920104516) (lf 1117015860944044118) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 7449960495) (lf 8781559983183671934988) (lf 7449960495) (lf 7449960495))) (node (node (lf 1695903) (lf 1035922479140667403) (lf 1695903) (lf 1695903)) (node (lf 4362477613) (lf 1116978477548781596) (lf 4362477613) (lf 4362477613)) (node (lf 6107603027) (lf 792723702625468452) (lf 6107603027) (lf 6107603027)) (node (lf 16040845503) (lf 7453232287984164061210) (lf 16040845503) (lf 16040845503))) (node (node (lf 120409073901723) (lf 1117004867103031372) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953575611) (lf 918836585679126586) (lf 12953575611) (lf 12953575611)) (node (lf 14967070927) (lf 14496743446) (lf 14967070927) (lf 14967070927)) (node (lf 3440941) (lf 1044957171689521246) (lf 3440941) (lf 3440941))) (node (node (lf 87046200935750735069642768) (lf 981870486713761816) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125907571875973) (lf 918844282260521032) (lf 125907571875973) (lf 125907571875973)) (node (lf 9003074083391570215076) (lf 14899675230) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162463))) (node (node (node (lf 1105927) (lf 119852807421963) (lf 1105927) (lf 1105927)) (node (lf 11068262641749675245580) (lf 774704904928591900) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8117504253868195217548) (lf 9150621011627589025888) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1007715) (lf 7674566191972782178324) (lf 1007715) (lf 1007715))) (node (node (lf 936845490254913676) (lf 102260353220619) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12550824083) (lf 7527172396562072010796) (lf 12550824083) (lf 12550824083)) (node (lf 12618104422856248672326) (lf 118761215451216) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3293443) (lf 7231916400593078714404) (lf 3293443) (lf 3293443))) (node (node (lf 1279039888305586188) (lf 119852807929867) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 35738356162593) (lf 9150566947541339553850) (lf 35738356162593) (lf 35738356162593)) (node (lf 141302345490641) (lf 111061412429856) (lf 141302345490641) (lf 141302345490641)) (lf 3162431)) (node (node (lf 2886000675) (lf 1116987273641295896) (lf 2886000675) (lf 2886000675)) (node (lf 927851487757353094) (lf 8486484168583169130568) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 131407277777063) (lf 130855172161606) (lf 131407277777063) (lf 131407277777063)) (lf 3457381))) (node (node (node (lf 1155085) (lf 837755301926486044) (lf 1155085) (lf 1155085)) (node (lf 103915460010125) (lf 8486403079600620503068) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448519) (lf 2007224) (lf 14027448519) (lf 14027448519)) (node (lf 8121147495) (lf 118759605043220) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 105558753935371) (lf 1220629) (lf 1220629)) (node (lf 104465551376534) (lf 94565114216492) (lf 104465551376534) (lf 104465551376534)) (node (lf 122610379350227) (lf 111060070252556) (lf 122610379350227) (lf 122610379350227)) (node (lf 3326223) (lf 8781559997477323096102) (lf 3326223) (lf 3326223))) (node (node (lf 8117288054694580748428) (lf 119853881704459) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 141300197630113) (lf 918839882737614912) (lf 141300197630113) (lf 141300197630113)) (node (lf 1859683) (lf 93469628776486) (lf 1859683) (lf 1859683)) (lf 3227975)) (node (node (lf 368677) (lf 981890277923356696) (lf 368677) (lf 368677)) (node (lf 119311039013061) (lf 1117004865827684428) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047274569) (lf 972858892767887372) (lf 7047274569) (lf 7047274569)) (lf 3482023)))) (node (node (node (node (lf 1138821) (lf 3506557) (lf 1138821) (lf 1138821)) (node (lf 15503581351) (lf 5772050456) (lf 15503581351) (lf 15503581351)) (node (lf 120410282221763) (lf 1035951066443415636) (lf 120410282221763) (lf 120410282221763)) (node (lf 61030076801067) (lf 7453232280287582666764) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1187979) (lf 94567060373548) (lf 1187979) (lf 1187979)) (node (lf 12819243183) (lf 8265123215508996046876) (lf 12819243183) (lf 12819243183)) (node (lf 123709085573321) (lf 792714906532446228) (lf 123709085573321) (lf 123709085573321)) (node (lf 2105565) (lf 972888580253368342) (lf 2105565) (lf 2105565))) (node (node (lf 153933775577108) (lf 1035937874786959432) (lf 153933775577108) (lf 153933775577108)) (node (lf 12685107373) (lf 8043645209526441345082) (lf 12685107373) (lf 12685107373)) (node (lf 53332690034775) (lf 130851816718356) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227943) (lf 972886382974910512) (lf 3227943) (lf 3227943))) (node (node (lf 14966579355) (lf 126450951569419) (lf 14966579355) (lf 14966579355)) (node (lf 1613893) (lf 981890278997311552) (lf 1613893) (lf 1613893)) (node (lf 1603338648727093284) (lf 108863462883376) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3473749))) (node (node (node (lf 1409392645) (lf 102263909990424) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 1026943867054456856) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724082885) (lf 1117019159478976598) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407076245678) (lf 5903651739295679725588) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 2214731789) (lf 94567328989228) (lf 2214731789) (lf 2214731789)) (node (lf 864788446912544912) (lf 8043618180232095678508) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6107586627) (lf 1044925281758674980) (lf 6107586627) (lf 6107586627)) (node (lf 140753462083774) (lf 118759605092378) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 8043618172539944263818) (lf 123154362794068) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953575583) (lf 1008908577555513402) (lf 12953575583) (lf 12953575583)) (node (lf 53332689952801) (lf 90170288537626) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375413) (lf 8560199085085080240196) (lf 3375413) (lf 3375413))) (node (node (lf 106113677893777) (lf 85769020735512) (lf 106113677893777) (lf 106113677893777)) (node (lf 8412634141899923931268) (lf 1008916274136907848) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61029942616103) (lf 14497071166) (lf 61029942616103) (lf 61029942616103)) (lf 3318163))) (node (node (node (lf 1237127) (lf 125353386082328) (lf 1237127) (lf 1237127)) (node (lf 1351106279510409228) (lf 9150422815860589019164) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8707854109071898083468) (lf 1117019159479009382) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811059) (lf 8781370836397368541204) (lf 811059) (lf 811059))) (node (node (lf 3422740499) (lf 1026922976333217803) (lf 3422740499) (lf 3422740499)) (node (lf 20669825044) (lf 900814490588217388) (lf 20669825044) (lf 20669825044)) (node (lf 136354476007624) (lf 127557845344360) (lf 136354476007624) (lf 136354476007624)) (node (lf 3514795) (lf 882806693040783396) (lf 3514795) (lf 3514795))) (node (node (lf 121506840682651) (lf 126452897726550) (lf 121506840682651) (lf 121506840682651)) (node (lf 175926222913568) (lf 1026922976736215098) (lf 175926222913568) (lf 175926222913568)) (node (lf 123709890961569) (lf 127554087092256) (lf 123709890961569) (lf 123709890961569)) (lf 3350935)) (node (node (lf 11476967587) (lf 102260219002904) (lf 11476967587) (lf 11476967587)) (node (lf 1035941177349128326) (lf 1008916274808094792) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407143297191) (lf 14497218640) (lf 131407143297191) (lf 131407143297191)) (lf 3424615))) (node (node (node (lf 80999653353768227677749252) (lf 85767544340491) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707655931444491223180) (lf 918820091662532636) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966972619) (lf 16443375696) (lf 14966972619) (lf 14966972619)) (node (lf 206716307161192) (lf 8560172037099036901396) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 5704458261) (lf 981890280943468608) (lf 5704458261) (lf 5704458261)) (node (lf 34638576050203) (lf 1035922479141011500) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066907) (lf 82473304375316) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277079) (lf 7453277332776530870314) (lf 3277079) (lf 3277079))) (node (node (lf 8117414157133615890572) (lf 1026943867054456843) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9445602264933595480224) (lf 105558888316992) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6913024067) (lf 107763280150566) (lf 6913024067) (lf 6913024067)) (lf 3457353)) (node (node (lf 3020201989) (lf 105560230330392) (lf 3020201989) (lf 3020201989)) (node (lf 972891882211819716) (lf 9150566957436944203852) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 66527500738633) (lf 8559964867118130970636) (lf 66527500738633) (lf 66527500738633)) (lf 3506547)))) (node (node (node (node (lf 1138823) (lf 94567060045835) (lf 1138823) (lf 1138823)) (node (lf 7046832167) (lf 126450682986520) (lf 7046832167) (lf 7046832167)) (node (lf 981897982156300426) (lf 1117018059967332436) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 13355992209000575352874) (lf 828759097855049740) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 1695889) (lf 94567328825388) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 9150566931048665137180) (lf 16040452267) (lf 16040452267)) (node (lf 123709085524113) (lf 765696607303057434) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007229) (lf 1071975468637208598) (lf 2007229) (lf 2007229))) (node (node (lf 85231410240267290920763402) (lf 1117002668079775816) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12684992669) (lf 9150449853951027707962) (lf 12684992669) (lf 12684992669)) (node (lf 12913153249393756454942) (lf 91269531746326) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3424553) (lf 909834889216999492) (lf 3424553) (lf 3424553))) (node (node (lf 1318945) (lf 136348770959466) (lf 1318945) (lf 1318945)) (node (lf 55531042054213) (lf 1008911876761583680) (lf 55531042054213) (lf 55531042054213)) (node (lf 125909316706469) (lf 127555160834096) (lf 125909316706469) (lf 125909316706469)) (lf 3424599))) (node (node (node (lf 4630683653) (lf 109960491499544) (lf 4630683653) (lf 4630683653)) (node (lf 783720904639398026) (lf 125351439925272) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 112713566560397) (lf 1008926170412744794) (lf 112713566560397) (lf 112713566560397)) (node (lf 202317522337840) (lf 972862191839690772) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 5436088337) (lf 1116987274916986924) (lf 5436088337) (lf 5436088337)) (node (lf 105564995960976) (lf 7379562415175108132908) (lf 105564995960976) (lf 105564995960976)) (node (lf 119860928987282) (lf 114361558327376) (lf 119860928987282) (lf 119860928987282)) (node (lf 2105537) (lf 1044953871141371930) (lf 2105537) (lf 2105537))) (node (node (lf 18143888236557) (lf 126452897726548) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819325103) (lf 981886979388653626) (lf 12819325103) (lf 12819325103)) (node (lf 1585320401457250336) (lf 108861986488346) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3506485) (lf 8560226107782356140102) (lf 3506485) (lf 3506485))) (node (node (lf 864779649745649808) (lf 900814488306286616) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1630279) (lf 1117002666804412488) (lf 1630279) (lf 1630279)) (node (lf 65427854647335) (lf 14497120324) (lf 65427854647335) (lf 65427854647335)) (lf 3473761))) (node (node (node (lf 106507) (lf 136348502523928) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 8043645193033766928412) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376005711) (lf 9933119508) (lf 6376005711) (lf 6376005711)) (node (lf 2007251) (lf 7453223277486374420500) (lf 2007251) (lf 2007251))) (node (node (lf 12013707411) (lf 102261695397899) (lf 12013707411) (lf 12013707411)) (node (lf 12819308711) (lf 8043699245025388494892) (lf 12819308711) (lf 12819308711)) (node (lf 136354476007624) (lf 87970325725196) (lf 136354476007624) (lf 136354476007624)) (node (lf 3260685) (lf 1044953871812460580) (lf 3260685) (lf 3260685))) (node (node (lf 121506572230797) (lf 136348502523990) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691323553) (lf 7527172407557188288576) (lf 106115691323553) (lf 106115691323553)) (node (lf 141302345441441) (lf 12349374500) (lf 141302345441441) (lf 141302345441441)) (lf 3473729)) (node (node (lf 12013854883) (lf 1026922976333217816) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874311) (lf 9150611991234194735176) (lf 57729796874311) (lf 57729796874311)) (node (lf 1071984270166769830) (lf 127558247841886) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3457387))) (node (node (node (lf 112710479126669) (lf 981870486713761803) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719403) (lf 981870486714220572) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 15570264168) (lf 16040845519) (lf 16040845519)) (node (lf 141303956185273) (lf 8560226080294565445652) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 85771907383428) (lf 1026926274868150283) (lf 85771907383428) (lf 85771907383428)) (node (lf 11585104749883086422042) (lf 8486484153190006341676) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 999920078253867162) (lf 91269397528596) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244315) (lf 1044936280029069354) (lf 3244315) (lf 3244315))) (node (node (lf 6375612447) (lf 123154362876000) (lf 6375612447) (lf 6375612447)) (node (lf 5033730115) (lf 1035933474257272896) (lf 5033730115) (lf 5033730115)) (node (lf 106993846205060452603936802) (lf 14496874534) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3293515)) (node (node (lf 125905692565637) (lf 109956934729752) (lf 125905692565637) (lf 125905692565637)) (node (lf 1044953874766045380) (lf 9150621000632472748108) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 991337) (lf 7453178237092054122508) (lf 991337) (lf 991337)) (lf 3424633))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 548869) (lf 548869)) (node (lf 1026915284114751620) (lf 109958276907032) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979639883) (lf 126450683002964) (lf 58829979639883) (lf 58829979639883)) (node (lf 136904835899593) (lf 7305631306099873546252) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 112711552966797) (lf 85769020735499) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228243499) (lf 1116978477548601372) (lf 4228243499) (lf 4228243499)) (node (lf 6510223437) (lf 1044912087619141644) (lf 6510223437) (lf 6510223437)) (node (lf 1153058410180837560) (lf 6494019608349008805910) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 47830836387863) (lf 105560230330379) (lf 47830836387863) (lf 47830836387863)) (node (lf 102816351084699) (lf 9150611975841031946284) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853197) (lf 107762072190996) (lf 14832853197) (lf 14832853197)) (node (lf 3440925) (lf 8781695107665167712298) (lf 3440925) (lf 3440925))) (node (node (lf 6375596055) (lf 1035953265466703883) (lf 6375596055) (lf 6375596055)) (node (lf 14161584323) (lf 1026926274868330560) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 12349423658) (lf 15504007331) (lf 15504007331)) (lf 3490125))) (node (node (node (lf 1335435) (lf 85771235328024) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 126450683002904) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 1035947767908483158) (lf 44535388921869) (lf 44535388921869)) (node (lf 130307430383788) (lf 1044936278015803404) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1433735) (lf 1026915279751708683) (lf 1433735) (lf 1433735)) (node (lf 4362477615) (lf 1026906484061798428) (lf 4362477615) (lf 4362477615)) (node (lf 1008921229187940496) (lf 101165808181280) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17248936159) (lf 972865490777276442) (lf 17248936159) (lf 17248936159))) (node (node (lf 102814874558611) (lf 1035940073810214988) (lf 102814874558611) (lf 102814874558611)) (node (lf 11732417495893935505438) (lf 900822187169611834) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123710025195679) (lf 108861718052886) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309867) (lf 118760813297738) (lf 3309867) (lf 3309867))) (node (node (lf 53330676293657) (lf 918820090991050776) (lf 53330676293657) (lf 53330676293657)) (node (lf 125907840311491) (lf 918844280918343752) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041039229124) (lf 13557497930) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3473755))) (node (node (node (lf 13221666949) (lf 9328820248) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131661) (lf 774704903452196892) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793800333) (lf 9150621008329054142554) (lf 121509793800333) (lf 121509793800333)) (node (lf 974947) (lf 7231844334202947633172) (lf 974947) (lf 974947))) (node (node (lf 11879587985) (lf 102260219002891) (lf 11879587985) (lf 11879587985)) (node (lf 1466531) (lf 8265006130714777223212) (lf 1466531) (lf 1466531)) (node (lf 47834326425623) (lf 936856482887630916) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195139) (lf 7453250307880231714852) (lf 3195139) (lf 3195139))) (node (node (lf 1279039888305635348) (lf 136347495596043) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1564847) (lf 8412697184591615311930) (lf 1564847) (lf 1564847)) (node (lf 123710025179345) (lf 12349341728) (lf 123710025179345) (lf 123710025179345)) (lf 3473723)) (node (node (lf 1008911880453062800) (lf 1008900880973791256) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 98531217785703672605851654) (lf 109958277021768) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608643271) (lf 14497136710) (lf 128108608643271) (lf 128108608643271)) (lf 3375461))) (node (node (node (lf 1269899) (lf 774704907143184412) (lf 1269899) (lf 1269899)) (node (lf 130304007577765) (lf 900805693018800156) (lf 130304007577765) (lf 130304007577765)) (node (lf 6375989319) (lf 16443031590) (lf 6375989319) (lf 6375989319)) (node (lf 134155586912434) (lf 828759098391920660) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 12013756563) (lf 900825487650652224) (lf 12013756563) (lf 12013756563)) (node (lf 104465954128022) (lf 981879282807242796) (lf 104465954128022) (lf 104465954128022)) (node (lf 12765696389844703002650) (lf 12349177868) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3244303) (lf 7453376409769309945894) (lf 3244303) (lf 3244303))) (node (node (lf 103914386137229) (lf 1026940568519524363) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115288670369) (lf 8486403099391829803072) (lf 106115288670369) (lf 106115288670369)) (node (lf 9445746397716005126304) (lf 122056797306916) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3195205)) (node (node (lf 1351717) (lf 918839882200645656) (lf 1351717) (lf 1351717)) (node (lf 114912455614661) (lf 112157300260940) (lf 114912455614661) (lf 114912455614661)) (node (lf 8121032807) (lf 7305577262904345001996) (lf 8121032807) (lf 8121032807)) (lf 3408241)))) (node (node (node (node (lf 548899) (lf 3416479) (lf 548899) (lf 548899)) (node (lf 10847144907794593103878) (lf 1008918473160097816) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385788735498) (lf 119853881704532) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1117020816129425608) (lf 7231862344203410636812) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7527046286980976582794) (lf 1116978478823964700) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449600047) (lf 1035913683047989276) (lf 7449600047) (lf 7449600047)) (node (lf 101553310987325458780586000) (lf 1103469879568367636) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3113082) (lf 8560172038198548529174) (lf 3113082) (lf 3113082))) (node (node (lf 10671546515) (lf 109960223178824) (lf 10671546515) (lf 10671546515)) (node (lf 846779546229620890) (lf 7527136375461634375738) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14832738461) (lf 14496727060) (lf 14832738461) (lf 14832738461)) (node (lf 3178785) (lf 1044936280431722544) (lf 3178785) (lf 3178785))) (node (node (lf 14966595743) (lf 1117018060974129252) (lf 14966595743) (lf 14966595743)) (node (lf 15235342531) (lf 8265123235300205346880) (lf 15235342531) (lf 15235342531)) (node (lf 1603338648727339044) (lf 122057199960106) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3375445))) (node (node (node (lf 1597603) (lf 102258473893895) (lf 1597603) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 1035947767908483096) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1495239061920104460) (lf 1035953265466703958) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 7449927727) (lf 1044953870201847820) (lf 7449927727) (lf 7449927727))) (node (node (lf 1695919) (lf 1035922481624170540) (lf 1695919) (lf 1695919)) (node (lf 532529) (lf 7527109346167288709164) (lf 532529) (lf 532529)) (node (lf 5704933443) (lf 134702523777060) (lf 5704933443) (lf 5704933443)) (node (lf 17181819102) (lf 7453250302382673575962) (lf 17181819102) (lf 17181819102))) (node (node (lf 120409073868947) (lf 9060401236) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691405471) (lf 9150503897146556252218) (lf 106115691405471) (lf 106115691405471)) (node (lf 14967070879) (lf 122055857782806) (lf 14967070879) (lf 14967070879)) (node (lf 3457325) (lf 1071984267011932264) (lf 3457325) (lf 3457325))) (node (node (lf 106113677910173) (lf 1008892084880637976) (lf 106113677910173) (lf 106113677910173)) (node (lf 125907840311429) (lf 9150503904843137646664) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003074085041038983332) (lf 15570763880) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3211615))) (node (node (node (lf 188423) (lf 119856096296984) (lf 188423) (lf 188423)) (node (lf 1351106279510458404) (lf 9150359765465805717532) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8707800064226900869260) (lf 1117015860944126048) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1007699) (lf 972865490374623252) (lf 1007699) (lf 1007699))) (node (node (lf 1543675923) (lf 102263910219834) (lf 1543675923) (lf 1543675923)) (node (lf 20669939748) (lf 900814489246040108) (lf 20669939748) (lf 20669939748)) (node (lf 12618104419007622332438) (lf 1044949471014486096) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3318163) (lf 7453277329477995986980) (lf 3318163) (lf 3318163))) (node (node (lf 88521223397525) (lf 123154362794070) (lf 88521223397525) (lf 88521223397525)) (node (lf 175926223028272) (lf 8412724206189379584058) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025113761) (lf 114359947362336) (lf 123710025113761) (lf 123710025113761)) (lf 3211583)) (node (node (lf 3422871587) (lf 864793387331960856) (lf 3422871587) (lf 3422871587)) (node (lf 8486430125394151096454) (lf 981894677043822664) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608413863) (lf 114362765934666) (lf 128108608413863) (lf 128108608413863)) (lf 3506533))) (node (node (node (lf 42333143965709) (lf 864776894657298443) (lf 42333143965709) (lf 42333143965709)) (node (lf 130303739076749) (lf 900805694495195164) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966989007) (lf 16443277380) (lf 14966989007) (lf 14966989007)) (node (lf 8121147479) (lf 1044936278552674324) (lf 8121147479) (lf 8121147479))) (node (node (lf 5704425491) (lf 105562445086784) (lf 5704425491) (lf 5704425491)) (node (lf 16711688377) (lf 1116987273641623596) (lf 16711688377) (lf 16711688377)) (node (lf 122610379350219) (lf 114358605185036) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162391) (lf 1044953871946678310) (lf 3162391) (lf 3162391))) (node (node (lf 8117414157133615939732) (lf 1117012562409111563) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7121298999747529801888) (lf 918839882871832640) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 6913040483) (lf 96768163708966) (lf 6913040483) (lf 6913040483)) (lf 3260743)) (node (node (lf 6778363941) (lf 1008911876090232856) (lf 6778363941) (lf 6778363941)) (node (lf 128107132035269) (lf 8265123241897275113548) (lf 128107132035269) (lf 128107132035269)) (node (lf 8121032805) (lf 8559955859918876213260) (lf 8121032805) (lf 8121032805)) (lf 3506545)))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 1204357) (lf 1204357)) (node (lf 1035923583015338118) (lf 119852807913496) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410416439491) (lf 123152416637012) (lf 120410416439491) (lf 120410416439491)) (node (lf 61030076604459) (lf 828755799320117260) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187975) (lf 94563637493771) (lf 1187975) (lf 1187975)) (node (lf 16040468655) (lf 8412697168098940895260) (lf 16040468655) (lf 16040468655)) (node (lf 123709085556937) (lf 134702523645972) (lf 123709085556937) (lf 123709085556937)) (node (lf 2105533) (lf 8560199059796312801302) (lf 2105533) (lf 2105533))) (node (node (lf 1269787) (lf 109960223342664) (lf 1269787) (lf 1269787)) (node (lf 12685107357) (lf 8412580091001303466042) (lf 12685107357) (lf 12685107357)) (node (lf 53332690001999) (lf 84672461881366) (lf 53332690001999) (lf 53332690001999)) (node (lf 3309863) (lf 8560181059691454447664) (lf 3309863) (lf 3309863))) (node (node (lf 12819095703) (lf 1117019159478976523) (lf 12819095703) (lf 12819095703)) (node (lf 46734412128323) (lf 9150566950839874437184) (lf 46734412128323) (lf 46734412128323)) (node (lf 128108474425541) (lf 111062486171696) (lf 128108474425541) (lf 128108474425541)) (lf 3490133))) (node (node (node (lf 2483134469) (lf 105562176487448) (lf 2483134469) (lf 2483134469)) (node (lf 102816082665643) (lf 1035951066443415576) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724082829) (lf 136347495776342) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449747505) (lf 6272586620770541846548) (lf 7449747505) (lf 7449747505))) (node (node (lf 3288473613) (lf 1116987273641295879) (lf 3288473613) (lf 3288473613)) (node (lf 105564995961004) (lf 8412553061706957799468) (lf 105564995961004) (lf 105564995961004)) (node (lf 6107586579) (lf 1103492970789290026) (lf 6107586579) (lf 6107586579)) (node (lf 15973728446) (lf 1044936278955327514) (lf 15973728446) (lf 15973728446))) (node (node (lf 8043618172539877081226) (lf 123154631229524) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1581247) (lf 1026922976333430842) (lf 1581247) (lf 1581247)) (node (lf 193520556818512) (lf 91269800181786) (lf 193520556818512) (lf 193520556818512)) (node (lf 3391797) (lf 8560289157077627813956) (lf 3391797) (lf 3391797))) (node (node (lf 123705863938193) (lf 1116978477548142616) (lf 123705863938193) (lf 123705863938193)) (node (lf 1026930679425286276) (lf 1026930672914825288) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731273252903) (lf 108864805060676) (lf 57731273252903) (lf 57731273252903)) (lf 3342687))) (node (node (node (lf 1368199) (lf 126452897726488) (lf 1368199) (lf 1368199)) (node (lf 97318390292645) (lf 7379562406379015110684) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 134703731400778) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 6272631656766815633428) (lf 679987) (lf 679987))) (node (node (lf 5570224147) (lf 1026922978950807610) (lf 5570224147) (lf 5570224147)) (node (lf 12819308723) (lf 9150485875051465343020) (lf 12819308723) (lf 12819308723)) (node (lf 15034163400) (lf 81373255860236) (lf 15034163400) (lf 15034163400)) (node (lf 3178765) (lf 1044936279626416164) (lf 3178765) (lf 3178765))) (node (node (lf 86322065875085) (lf 126450683002891) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691421857) (lf 9150611983537613340730) (lf 106115691421857) (lf 106115691421857)) (node (lf 123709890896033) (lf 91270471270436) (lf 123709890896033) (lf 123709890896033)) (lf 3375425)) (node (node (lf 12013838499) (lf 102260353220632) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 9150593976835685220424) (lf 1646665) (lf 1646665)) (node (lf 1071984270166999238) (lf 127557308317776) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3359083))) (node (node (node (lf 81000833945388945089052676) (lf 85771235786780) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709976289488486540) (lf 8412634117704157593628) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040714443) (lf 2007256) (lf 16040714443) (lf 16040714443)) (node (lf 206716307161192) (lf 972886381095862292) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 5704491029) (lf 981890281211904064) (lf 5704491029) (lf 5704491029)) (node (lf 11585104751532957909034) (lf 1116987273641639980) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122610245001371) (lf 84672327663636) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326231) (lf 972874287944171562) (lf 3326231) (lf 3326231))) (node (node (lf 2214846491) (lf 1035951068658057312) (lf 2214846491) (lf 2214846491)) (node (lf 9445602264933327044768) (lf 981890277923520576) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 6913024035) (lf 108862791794726) (lf 6913024035) (lf 6913024035)) (lf 3162443)) (node (node (lf 6778363941) (lf 1116998268757737496) (lf 6778363941) (lf 6778363941)) (node (lf 1044949476249747652) (lf 9150593979034708475980) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8121032805) (lf 6272586616372495335436) (lf 8121032805) (lf 8121032805)) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 112159246352395) (lf 1204359) (lf 1204359)) (node (lf 7046832165) (lf 7114227736) (lf 7046832165) (lf 7046832165)) (node (lf 981896882577490058) (lf 1117019159478976596) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 13355992207350703931434) (lf 972874285930905612) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 1302667) (lf 981879282806915083) (lf 1302667) (lf 1302667)) (node (lf 12819226791) (lf 8412724189696705167388) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229322191048) (lf 909811795379175450) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1941725) (lf 6272613645666841002010) (lf 1941725) (lf 1941725))) (node (node (lf 85232590831888008332066826) (lf 112159246434380) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 864795044787617948) (lf 7527172404258653405242) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 12913153249393488019486) (lf 93468555034646) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3457321) (lf 936856486981271620) (lf 3457321) (lf 3457321))) (node (node (lf 53330676293663) (lf 774704900767711256) (lf 53330676293663) (lf 53330676293663)) (node (lf 55531042086981) (lf 9150593972437638709312) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307766132933) (lf 130853695766576) (lf 130307766132933) (lf 130307766132933)) (lf 3490135))) (node (node (node (lf 10000375941) (lf 112159246352408) (lf 10000375941) (lf 10000375941)) (node (lf 837765199746654346) (lf 1117018059967332376) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 130306155323589) (lf 9150593986731289870426) (lf 130306155323589) (lf 130306155323589)) (node (lf 202317522141232) (lf 8559982885914686996500) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 5436219409) (lf 864793392096739386) (lf 5436219409) (lf 5436219409)) (node (lf 105564995944592) (lf 7527136367765052981292) (lf 105564995944592) (lf 105564995944592)) (node (lf 186922681647172) (lf 16443441336) (lf 186922681647172) (lf 186922681647172)) (node (lf 17249018081) (lf 1044936279357980704) (lf 17249018081) (lf 17249018081))) (node (node (lf 15944730714125) (lf 126450682986507) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325087) (lf 1008908577555529786) (lf 12819325087) (lf 12819325087)) (node (lf 193520556703776) (lf 14496776218) (lf 193520556703776) (lf 193520556703776)) (node (lf 3522869) (lf 8560289160376162697290) (lf 3522869) (lf 3522869))) (node (node (lf 1008894837821505680) (lf 918828887084204056) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 47834058006599) (lf 981894675970048072) (lf 47834058006599) (lf 47834058006599)) (node (lf 108203214782563847118798918) (lf 122058944790596) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3490145))) (node (node (node (lf 221195) (lf 136347495104523) (lf 221195) (lf 221195)) (node (lf 130303739125925) (lf 8412580074508629049372) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449747535) (lf 16442900502) (lf 7449747535) (lf 7449747535)) (node (lf 2007219) (lf 8560027921910960783380) (lf 2007219) (lf 2007219))) (node (node (lf 14161191059) (lf 102263910383674) (lf 14161191059) (lf 14161191059)) (node (lf 12819308695) (lf 8265060173910305767468) (lf 12819308695) (lf 12819308695)) (node (lf 136354476007624) (lf 90169349013516) (lf 136354476007624) (lf 136354476007624)) (node (lf 3293453) (lf 7305676356389798494246) (lf 3293453) (lf 3293453))) (node (node (lf 88521223348365) (lf 136347495612427) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197744801) (lf 900825484228100160) (lf 141300197744801) (lf 141300197744801)) (node (lf 141302345375905) (lf 107763145932836) (lf 141302345375905) (lf 141302345375905)) (lf 3506497)) (node (node (lf 15235080355) (lf 1035930175722176536) (lf 15235080355) (lf 15235080355)) (node (lf 57729796874309) (lf 1035937872572366920) (lf 57729796874309) (lf 57729796874309)) (node (lf 1071983720075411622) (lf 130857453863016) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3506539))) (node (node (node (lf 112711552868493) (lf 1008892084880637963) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719399) (lf 1008892084881096732) (lf 3288719399) (lf 3288719399)) (node (lf 1712209) (lf 16443621486) (lf 1712209) (lf 1712209)) (node (lf 141303956054201) (lf 1044953870738718740) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10470203538) (lf 1035933476472012864) (lf 10470203538) (lf 10470203538)) (node (lf 105016045559963) (lf 981879283881033772) (lf 105016045559963) (lf 105016045559963)) (node (lf 999920078253801626) (lf 93468420816916) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3277083) (lf 8781541985277836836906) (lf 3277083) (lf 3277083))) (node (node (lf 2080595991) (lf 123152416636939) (lf 2080595991) (lf 2080595991)) (node (lf 6644342851) (lf 105560230494272) (lf 6644342851) (lf 6644342851)) (node (lf 15504023779) (lf 122056931524646) (lf 15504023779) (lf 15504023779)) (lf 3375437)) (node (node (lf 94569074278532) (lf 981894675969933336) (lf 94569074278532) (lf 94569074278532)) (node (lf 1663051) (lf 1117004865827848268) (lf 1663051) (lf 1663051)) (node (lf 860233) (lf 972862191302819852) (lf 860233) (lf 860233)) (lf 3449251))))) (node (node (node (node (node (lf 548871) (lf 3219847) (lf 548871) (lf 548871)) (node (lf 125355869642884) (lf 1117002666804314136) (lf 125355869642884) (lf 125355869642884)) (node (lf 99739700883462732043010058) (lf 136347495612500) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1117020816129425608) (lf 7453205258689818394636) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 6346382602072256233604) (lf 1116978477548142599) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449468971) (lf 981870486714236956) (lf 7449468971) (lf 7449468971)) (node (lf 6510223433) (lf 1103464382010146836) (lf 6510223433) (lf 6510223433)) (node (lf 1007723) (lf 891813891356016662) (lf 1007723) (lf 1007723))) (node (node (lf 10256524826167014998022) (lf 1116998269764829248) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 855787295844221098) (lf 9150620983040286703660) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14832853149) (lf 108861583835156) (lf 14832853149) (lf 14832853149)) (node (lf 3473693) (lf 891813893100847152) (lf 3473693) (lf 3473693))) (node (node (lf 10805829787) (lf 1035953267949748324) (lf 10805829787) (lf 10805829787)) (node (lf 15235326147) (lf 1035933474257289280) (lf 15235326147) (lf 15235326147)) (node (lf 1035953273856082082) (lf 107763548586026) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3539277))) (node (node (node (lf 1597579) (lf 94567060045848) (lf 1597579) (lf 1597579)) (node (lf 58827831877675) (lf 136347495612440) (lf 58827831877675) (lf 58827831877675)) (node (lf 42336231399437) (lf 1117012562409111638) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 7453376395475658784780) (lf 1957999) (lf 1957999))) (node (node (lf 1695879) (lf 1026915282369413164) (lf 1695879) (lf 1695879)) (node (lf 4362477613) (lf 9150611967044938924060) (lf 4362477613) (lf 4362477613)) (node (lf 1728595) (lf 936836691678330912) (lf 1728595) (lf 1728595)) (node (lf 17248936127) (lf 8560009910810986151962) (lf 17248936127) (lf 17248936127))) (node (node (lf 120407060603027) (lf 112157300195339) (lf 120407060603027) (lf 120407060603027)) (node (lf 1432179870104141854) (lf 9150485882748046737466) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 15101321423) (lf 111060741341206) (lf 15101321423) (lf 15101321423)) (node (lf 3375405) (lf 1044949475108126800) (lf 3375405) (lf 3375405))) (node (node (lf 53330676293649) (lf 85767544340504) (lf 53330676293649) (lf 53330676293649)) (node (lf 125907840344261) (lf 8043699260418551283784) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074085041039229092) (lf 13960151120) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3490139))) (node (node (node (lf 13221798021) (lf 9060401176) (lf 13221798021) (lf 13221798021)) (node (lf 24741897609229) (lf 8264916049926136627228) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886822541) (lf 1117012562409242714) (lf 130305886822541) (lf 130305886822541)) (node (lf 974931) (lf 7305631310497920057364) (lf 974931) (lf 974931))) (node (node (lf 14027071633) (lf 102263910203450) (lf 14027071633) (lf 14027071633)) (node (lf 1466515) (lf 8412580083304722071596) (lf 1466515) (lf 1466515)) (node (lf 52232641372183) (lf 118760544362566) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227907) (lf 972870989006585892) (lf 3227907) (lf 3227907))) (node (node (lf 1279039888305635340) (lf 136348770959444) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1564831) (lf 8486484160886587736122) (lf 1564831) (lf 1564831)) (node (lf 141302345490649) (lf 107762877497376) (lf 141302345490649) (lf 141302345490649)) (lf 3506491)) (node (node (lf 2617548835) (lf 1026915279751708696) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768159698950) (lf 1117002666804428872) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608643239) (lf 122059079008326) (lf 128108608643239) (lf 128108608643239)) (lf 3391845))) (node (node (node (lf 1400971) (lf 837755301658050588) (lf 1400971) (lf 1400971)) (node (lf 103915728511117) (lf 900805693153017884) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449862223) (lf 16443064362) (lf 7449862223) (lf 7449862223)) (node (lf 2040053) (lf 7453277320681902964756) (lf 2040053) (lf 2040053))) (node (node (lf 14161240211) (lf 918839882200645643) (lf 14161240211) (lf 14161240211)) (node (lf 101167016493206) (lf 1008900880974118956) (lf 101167016493206) (lf 101167016493206)) (node (lf 12765696389844702937114) (lf 107761535320076) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3260687) (lf 7674737338654227218470) (lf 3260687) (lf 3260687))) (node (node (lf 121506572181645) (lf 1026940571136852058) (lf 121506572181645) (lf 121506572181645)) (node (lf 141300197695665) (lf 900825485704495168) (lf 141300197695665) (lf 141300197695665)) (node (lf 9445746397715736690848) (lf 127554355527716) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3227973)) (node (node (lf 3020202019) (lf 105558753935384) (lf 3020202019) (lf 3020202019)) (node (lf 119310502125765) (lf 1117004865827668044) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047274569) (lf 7453151215494289850380) (lf 7047274569) (lf 7047274569)) (lf 3441009)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441021) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745419427) (lf 1026932871938015256) (lf 11745419427) (lf 11745419427)) (node (lf 113813212455107) (lf 1117012562409111636) (lf 113813212455107) (lf 113813212455107)) (node (lf 136355080093896) (lf 972867688861040652) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 7527046286980775231620) (lf 864785695783780396) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702699) (lf 85769021210652) (lf 11879702699) (lf 11879702699)) (node (lf 114912858317001) (lf 720657312494387220) (lf 114912858317001) (lf 114912858317001)) (node (lf 2105589) (lf 972886381230080022) (lf 2105589) (lf 2105589))) (node (node (lf 86871553228934) (lf 109960491614280) (lf 86871553228934) (lf 86871553228934)) (node (lf 855786745484361882) (lf 864793388674187322) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1008927827197264028) (lf 122055723565076) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3211553) (lf 7305766433879904206896) (lf 3211553) (lf 3211553))) (node (node (lf 10671579287) (lf 1117018059967332363) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 8412697187890150195264) (lf 14161633475) (lf 14161633475)) (node (lf 13134550210374361710628) (lf 127554758180906) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3391829))) (node (node (node (lf 7158066364012550996100) (lf 102263641554968) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 119853881704472) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1495237412451287052) (lf 1117018059967332438) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16040911055) (lf 8560289126291302236172) (lf 16040911055) (lf 16040911055))) (node (node (lf 7600842271574581133446) (lf 94567060553772) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751783085) (lf 837764094328520748) (lf 106114751783085) (lf 106114751783085)) (node (lf 5704933395) (lf 134704671260708) (lf 5704933395) (lf 5704933395)) (node (lf 17181819070) (lf 972870988335497242) (lf 17181819070) (lf 17181819070))) (node (node (lf 6862900449933387776138) (lf 5772050443) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953575611) (lf 102260353433658) (lf 12953575611) (lf 12953575611)) (node (lf 1008928926708908190) (lf 127553416003606) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3506477) (lf 1044953873557291070) (lf 3506477) (lf 3506477))) (node (node (lf 123705863954589) (lf 1026906483658555416) (lf 123705863954589) (lf 123705863954589)) (node (lf 1026932878649893058) (lf 109956934828104) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1892455) (lf 15973417070) (lf 1892455) (lf 1892455)) (lf 3244383))) (node (node (node (lf 319495) (lf 123154362794008) (lf 319495) (lf 319495)) (node (lf 1351106279510458380) (lf 837755298235498524) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8707854109071898132620) (lf 9150621013826612281444) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1007667) (lf 8191075026037589147668) (lf 1007667) (lf 1007667))) (node (node (lf 1812111379) (lf 981886979388424203) (lf 1812111379) (lf 1812111379)) (node (lf 20669939732) (lf 8043681230626878980140) (lf 20669939732) (lf 20669939732)) (node (lf 103367511432038389123694614) (lf 122060287205470) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3449251) (lf 972874287541518372) (lf 3449251) (lf 3449251))) (node (node (lf 88521223397517) (lf 123151745466379) (lf 88521223397517) (lf 88521223397517)) (node (lf 175926223028256) (lf 1008908578226700346) (lf 175926223028256) (lf 175926223028256)) (node (lf 141302345490593) (lf 14496825376) (lf 141302345490593) (lf 141302345490593)) (lf 3244351)) (node (node (lf 6644097059) (lf 900822184887795736) (lf 6644097059) (lf 6644097059)) (node (lf 1035937878814244998) (lf 9150566955237920948296) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407143526599) (lf 14497169482) (lf 131407143526599) (lf 131407143526599)) (lf 3539301))) (node (node (node (lf 42333143932933) (lf 900805696709787676) (lf 42333143932933) (lf 42333143932933)) (node (lf 6936768500368374268044) (lf 9150485866255372320796) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040730831) (lf 16443293766) (lf 16040730831) (lf 16040730831)) (node (lf 7986798679) (lf 7453367392674450538516) (lf 7986798679) (lf 7986798679))) (node (node (lf 1946361877) (lf 105562176667712) (lf 1946361877) (lf 1946361877)) (node (lf 16644571321) (lf 981879282807259180) (lf 16644571321) (lf 16644571321)) (node (lf 122610379350171) (lf 14496661516) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211543) (lf 7010555475006696325162) (lf 3211543) (lf 3211543))) (node (node (lf 8117414157133615939724) (lf 1117012563684425818) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9445602264933595545776) (lf 918839884214009920) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7181475939) (lf 12349390886) (lf 7181475939) (lf 7181475939)) (lf 3342663)) (node (node (lf 303109) (lf 1026926274868150296) (lf 303109) (lf 303109)) (node (lf 128107668906181) (lf 8412697194487219961932) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047258185) (lf 8781316788803793485836) (lf 7047258185) (lf 7047258185)) (lf 3539313)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 3288653861) (lf 123151745450008) (lf 3288653861) (lf 3288653861)) (node (lf 8043708269824413548682) (lf 1117015860944044116) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13355992209000575549514) (lf 7453250294686092181516) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 1302673) (lf 94567328809004) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 8486484144393913319452) (lf 11745452199) (lf 11745452199)) (node (lf 114912724066449) (lf 134704671129620) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007277) (lf 8560226081394077073430) (lf 2007277) (lf 2007277))) (node (node (lf 50031738724379) (lf 109958276907019) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953559213) (lf 8486367067296275890234) (lf 12953559213) (lf 12953559213)) (node (lf 12913153249393756520526) (lf 87970996813846) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3326247) (lf 8560199074089963962416) (lf 3326247) (lf 3326247))) (node (node (lf 14966579351) (lf 1117019160754192486) (lf 14966579351) (lf 14966579351)) (node (lf 46734412161093) (lf 8412724209487914467392) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108474425509) (lf 114361021104176) (lf 128108474425509) (lf 128108474425509)) (lf 3539285))) (node (node (node (lf 4630618117) (lf 105557411430411) (lf 4630618117) (lf 4630618117)) (node (lf 102815948431523) (lf 123152416636952) (lf 102815948431523) (lf 102815948431523)) (node (lf 121509793849541) (lf 8412724223781565628506) (lf 121509793849541) (lf 121509793849541)) (node (lf 7047094321) (lf 828747003763834900) (lf 7047094321) (lf 7047094321))) (node (node (lf 5435957261) (lf 1116987274648551468) (lf 5435957261) (lf 5435957261)) (node (lf 97318457409680) (lf 837764095804915756) (lf 97318457409680) (lf 97318457409680)) (node (lf 14698569923) (lf 101166881923120) (lf 14698569923) (lf 14698569923)) (node (lf 2105593) (lf 7453340374375221149722) (lf 2105593) (lf 2105593))) (node (node (lf 1286173) (lf 125353386082388) (lf 1286173) (lf 1286173)) (node (lf 12953575599) (lf 102261695610938) (lf 12953575599) (lf 12953575599)) (node (lf 193520556818464) (lf 93468823470106) (lf 193520556818464) (lf 193520556818464)) (node (lf 3424565) (lf 8560199086184591867974) (lf 3424565) (lf 3424565))) (node (node (lf 123708011454621) (lf 837764092583575576) (lf 123708011454621) (lf 123708011454621)) (node (lf 1026932878448541828) (lf 1035937872303784008) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 56631493189671) (lf 111063828348996) (lf 56631493189671) (lf 56631493189671)) (lf 3408225))) (node (node (node (lf 1630343) (lf 7113736203) (lf 1630343) (lf 1630343)) (node (lf 97318390292621) (lf 864776895999770652) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465227) (lf 16442818572) (lf 5436465227) (lf 5436465227)) (node (lf 13651140118577370775602) (lf 6493992585651732906004) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 10134659219) (lf 1035930175722176523) (lf 10134659219) (lf 10134659219)) (node (lf 12416606375) (lf 918828887621337132) (lf 12416606375) (lf 12416606375)) (node (lf 16644833497) (lf 82472767504396) (lf 16644833497) (lf 16644833497)) (node (lf 3195149) (lf 7674728330355460833316) (lf 3195149) (lf 3195149))) (node (node (lf 103914386186389) (lf 126453166162006) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691389105) (lf 9150620990736868098106) (lf 106115691389105) (lf 106115691389105)) (node (lf 141302345441489) (lf 93469494558756) (lf 141302345441489) (lf 141302345441489)) (lf 3408193)) (node (node (lf 15235063971) (lf 981886979388424216) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453701) (lf 8486529204579442917448) (lf 44535120453701) (lf 44535120453701)) (node (lf 1071984270166999206) (lf 14899937374) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3391851))) (node (node (node (lf 81000834017446539126980612) (lf 85770967367708) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709974640019669132) (lf 918820093004709916) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966972615) (lf 1769595) (lf 14966972615) (lf 14966972615)) (node (lf 25233924214) (lf 8560181044298291658772) (lf 25233924214) (lf 25233924214))) (node (node (lf 5704425477) (lf 1008911878707740736) (lf 5704425477) (lf 5704425477)) (node (lf 11585104751532957909018) (lf 8265123224305089069100) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 120410684874907) (lf 87970862596116) (lf 120410684874907) (lf 120410684874907)) (node (lf 3408153) (lf 8191147095726255112234) (lf 3408153) (lf 3408153))) (node (node (lf 2214846487) (lf 1035951066443415563) (lf 2214846487) (lf 2214846487)) (node (lf 9445602263833815416992) (lf 1008911876090396736) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7181459523) (lf 111061815083046) (lf 7181459523) (lf 7181459523)) (lf 3195211)) (node (node (lf 6778298373) (lf 918844280247222296) (lf 6778298373) (lf 6778298373)) (node (lf 1044953874296258756) (lf 8486529206778466173004) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7047258185) (lf 828747003226963980) (lf 7047258185) (lf 7047258185)) (lf 3375481)))) (node (node (node (node (lf 1335431) (lf 9060401163) (lf 1335431) (lf 1335431)) (node (lf 162730942447652) (lf 136347495596056) (lf 162730942447652) (lf 162730942447652)) (node (lf 981897982089117834) (lf 136347495776340) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15906676941) (lf 882806691430170636) (lf 15906676941) (lf 15906676941))) (node (node (lf 1433739) (lf 1008900880973791243) (lf 1433739) (lf 1433739)) (node (lf 16040452263) (lf 8486511165991677591580) (lf 16040452263) (lf 16040452263)) (node (lf 941365585509941392) (lf 936833393143447578) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1941693) (lf 828750302701420570) (lf 1941693) (lf 1941693))) (node (node (lf 87421711769747) (lf 1008918475777507404) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564735) (lf 900822185827434554) (lf 1564735) (lf 1564735)) (node (lf 12913148743045081579550) (lf 96767089967126) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3522857) (lf 1044942878038360132) (lf 3522857) (lf 3522857))) (node (node (lf 35736342732825) (lf 837755296490422296) (lf 35736342732825) (lf 35736342732825)) (node (lf 97926681079912863791333380) (lf 1026926275271098432) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307766132901) (lf 12752191550) (lf 130307766132901) (lf 130307766132901)) (lf 3359067))) (node (node (node (lf 11074117765) (lf 112155286503435) (lf 11074117765) (lf 11074117765)) (node (lf 837765199679471754) (lf 1117019159478976536) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912724033677) (lf 8486529214475047567450) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657385142991847472) (lf 8781343814799604269076) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 10805715085) (lf 864793387331960843) (lf 10805715085) (lf 10805715085)) (node (lf 1466419) (lf 864785692092792876) (lf 1466419) (lf 1466419)) (node (lf 186922681647124) (lf 14497022075) (lf 186922681647124) (lf 186922681647124)) (node (lf 17249018049) (lf 972886381901168672) (lf 17249018049) (lf 17249018049))) (node (node (lf 18143888187405) (lf 7114227723) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564859) (lf 1035930175722405946) (lf 1564859) (lf 1564859)) (node (lf 123710025212121) (lf 90170691190816) (lf 123710025212121) (lf 123710025212121)) (node (lf 3359035) (lf 1044953874765250640) (lf 3359035) (lf 3359035))) (node (node (lf 1008911880453079196) (lf 94563637493784) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 56630687899719) (lf 1008916274136924232) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118798886) (lf 127556503011396) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3514795))) (node (node (node (lf 352267) (lf 136348770959384) (lf 352267) (lf 352267)) (node (lf 130303739125901) (lf 8486367050803601473564) (lf 130303739125901) (lf 130303739125901)) (node (lf 5302214727) (lf 10067337238) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 6494019607249497178132) (lf 1859795) (lf 1859795))) (node (node (lf 10403111059) (lf 1116994971229945914) (lf 10403111059) (lf 10403111059)) (node (lf 12416508055) (lf 8412634126500250615852) (lf 12416508055) (lf 12416508055)) (node (lf 1794139) (lf 91268860657676) (lf 1794139) (lf 1794139)) (node (lf 3326221) (lf 8781415882289246978086) (lf 3326221) (lf 3326221))) (node (node (lf 103914654638229) (lf 136348770959446) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115557171377) (lf 900825484362317888) (lf 106115557171377) (lf 106115557171377)) (node (lf 9445746397716005191888) (lf 108862657576996) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3522881)) (node (node (lf 12013887651) (lf 102261695397912) (lf 12013887651) (lf 12013887651)) (node (lf 12101532530700077023300) (lf 9150620998433449492552) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1908841) (lf 6272559594774731063308) (lf 1908841) (lf 1908841)) (lf 3539307))) (node (node (node (lf 95118293049477) (lf 1026906486007955484) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228259887) (lf 1026906483659014172) (lf 4228259887) (lf 4228259887)) (node (lf 5436465225) (lf 666609718919331852) (lf 5436465225) (lf 5436465225)) (node (lf 136904835801273) (lf 8560289130689348747284) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10000416900) (lf 1035933474257109003) (lf 10000416900) (lf 10000416900)) (node (lf 105015911276715) (lf 9150566939844758159404) (lf 105015911276715) (lf 105015911276715)) (node (lf 990912328639266970) (lf 96766955749396) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293467) (lf 972888581595545642) (lf 3293467) (lf 3293467))) (node (node (lf 4228112411) (lf 1117015861950873696) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 1116998268757901376) (lf 5033746499) (lf 5033746499)) (node (lf 15369789635) (lf 127554489745446) (lf 15369789635) (lf 15369789635)) (lf 3391821)) (node (node (lf 125355869642914) (lf 1008916274136809496) (lf 125355869642914) (lf 125355869642914)) (node (lf 58829174317131) (lf 119852807929940) (lf 58829174317131) (lf 58829174317131)) (node (lf 136904835916005) (lf 8559982881516640485388) (lf 136904835916005) (lf 136904835916005)) (lf 3473785))))))
set_option maxRecDepth 524288 in
private def p31847 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b1c00746c58d8a003a361c6c3001d40de34490369f6b019c7da47b980ce1ee27d7c6671f5d3ea62a48fa89eef031c7bb441780d2105a047c063011d022e031808a8b4f19a42d3441980d2106220ec0690839085602a8214847f019c11f423980ce08e211dc067047508f6033823c9ebf019c7af46818cce1a021e6c057079902260318088810f018c043408d80c60232087c053021d169633485a48b5b19a42d645a98cd216a22d5c6690b551a0e33386829e9b01947a6413180ca04c2097c065025d0f4602b83d09f130e247c4507d8d721a8a83dc61f0d4541e621f849ea0ef1ce4396c7eb0e5905ae1b486a30c3e08020b4c16b0d4205a2703ce07027604e46f34e079c0e04f472450758c4611227bfc54d1efd05760ae803d02051d3e0c6854903790f4e02b83d28e27031c24f43758e261fd43a7436d86ea1a541b64107819a0444083507384ee41c606082baa0df00ac1db506d80ca064c833506b83e23d6a834c189015d3d860338f608dcf11dc2ee40918dce0242833c0c920cb11b40575053801e414c36c4ff99ff201da831c295057541863f787610ebe0d4a82fc04501f541763b48777900e1dda20dc06908353fc60488ff10211416e0609058883f01a420f505980aa0a44057501182fe01748085057813602b415b505581360aea375c6eb0121414e3fa86c6a0a3025c05482b68dc31b84048504f85e60ca2826c19705d5412e02180f8a09302a415d504784820aca822c29305c53fa600780911fd21b12392c7b30e49410e029810f032a0b8a820c0ad094540fe0298197021d0c960bf805d06491d9e3fa8766a07b074c13a503b80a60624087476f8ea61dba3a8c35705750c96192811b0ea21ecc37f4ff99ff2024281cc03f04b6074c0fe46e38dc60242806c043201908b6179822ca06f12c428984e4a06302a4818503580be08b2819c0d902e53f2e15383528e373f2c38d4741901a1d02405c80d10161a32818c097057540960609024a05f19fc177502d818a0aea3c5c78b0ea61b7a815c04301fd1b7639287b30db940a606082630565409e3fd8758943b287407780f31505287650e80f51365409613182b68ceb19d4811c68d0ff2203440550218e721c763f5871c8da71b4c3ca501f894a14da80eca5101ea2cda3d0c80d0f41406e31385d6a0330ab41a647fb8ffa1fea374c6e901211e3e406878ea02f0b041675015836e0dca809c2c1059940460689006a01f11bc057500d83a207f2802c2c120091c864028720a0171fd43895009809a041a803c04d01223fc40855005859a3f2417b473f902e1cfa801c0c70ab2070a800c2cd1fb619d236bc8070dad3d8e32b868d1ec61fc27c3c6571f0e1f12391c8070e453ffe0db83769ffb05d409d8ffb812201d47fcc6e1100a1b52372c6e501211dae3fa876a9fef0dfc26383c69feb01a47f9c469015d3fbe7f780908de31fd43784ff18de21fd43724fef8dce1bcc08346ed900a1bb237ec7e10df93fb61ac81ba9fd3201c37147798dfa1f843bc470d8e1a06aa0d4c0b9035202447f4870c826701940994f87902e1fc2103c067040d1c560348f868d9b1b3438a47d7901a1f5a7f5c0c1056d081e14c823c83ff07fc00b8206826b019406f81349fd320143704fe780aa0a740e882148fd318ec368c6d10fd10f3e02b8381079d3f9600c802d03f92026404868c9fc7019409a4fc99f921cfa0edc1db03ba19927d9c3190a1a3eca369c6d310013f860d085369fbf01ec2294fdd822e05127e0cfc10e7d3f6e3fc8735901a1cd2367c7fb0d9e1d641a64fd9895212fa7ebc66f077e132a7e6c68d0a723f3440546858cce1afc17686849fab3e2c0174fd3834a0d3a7e8c2ad1ee13f3e3c78fcd901a1eda39bc737069e3f2e36787589f93205c3994fc7859e3e363468f8d0e6d3f1638287918ffa1e423cfc79f102e1c023c6c78d1f87205c3cf4fc1902e1fda7dfc4cb0f1a1e6640b87989f7b0c2418582c904753eee3828fb98ffa1cda7dbc0290056161a7dac1e1053608ea7d9c1b300f605ba7d8c3190d451ee614b823a894b1fec3fe87b8893b127404d84a49f5f1adc3414fad895212f27d5c01500560ec27d4c4771ef93e9e19783089f4b01a42388389083d2fde5fb85e10bda2fea5fbcbf90bca2fda7d1cdd307b637127d0c31306193e7e04b809b0a5d3e760cb852e8e9720143a54f9b8d763e6618b86a29f2f026c05581bc8797015c1e54f958eda1bce3f086f29f270284053802e9f23164c7c7c68d0f923e363fe880e9f1707540eb86649f13015c23883ca9f0f11cc20f4f858cfe13727c1c0dd09753e06284844e9eff11b47bec18d0a5d1eae40287aa838b142422941bf838a025c0df4f7b8c461a8a7bcc6670d093dde2a6846d09453dd60628365057515762ae85550d45152e2a585410d453dce0c681bb037a1b042a186a29ee31a341a6880b101a1d5a7b7c6230cb63db6286831b0d453dae32d83191ed314343514f678d1210042718f658d1a1e7c7b1c81710113d8614d823c9ebf076411c4f5d8d12100430d4f5b8cea16343fc87c7901a1f1a7acc24d1eaf1a3439687eb10213d5632d86231ea714243514f518d12100427444938926126c0574f4f8cda19da7a6c0e702613d2e33b8f498c920b327a3c2ab0c813d1634485130962138a7a1c481090e2fd21efc3bf07bd) (ReplayFast.packedGroup 6 0x10ba895c78f0f8e162c32884bca253016c02f88d6a24f14140429125825205c2891c8090f6a186a890c7f10fa2186288fc65f0b4e16940238385076144763da8726a2371d0c7dc9016a23306dc1b851118a0e444288ac7090fe5444e3db8534a22304a427d51098b0200ba883c79521f7200433b502780ba018487984ab0f4626563c884be93270e9c2294977834a14f24b4c5810afe00ba383c4bf097a03ac1c9817308a6066c23e853c89db264c27686870d6e2654030805f1012202c3da87f90c32191433b44ed93261c1c3d287d109da25dc81389690a46018402f861b2103189c35650278d123d943834ca180c2017c30d495586261a8a49ed027069d06be0da81af015d235e155824e8e0f1c1c46b8968924703d40a448ff85421ac246bc4ed12ee148c356862700c2017c4c991090c3522063e887f08e0f0174030892289db441c298805d09da24f44b4895511fe261446b87070d46199c4ca908121f2220409484d719414206382870b0ff622ae34686430ced1c1e02d805f21f60c4c38388ab0e5a07ac12849858d16017402f898492ab017402f895511ae3156345898590120b0439f82fa92ab441c276893d12d20184188832f0d461ac4333865d0cd226547d3898512aa13d433685ed18aa19d249ec68900ba01847b28923a1e624f2276c4ed22262202276c4ed11fe43e4383870b0f0644444b486890d1913b602e80612102235c19786b10a2244544b4850509de13b44918c9d222f1d34885511580ba01843448f6509c5444e02e80610a0e143449e8969124643cc88587830f494206345805d00c2017c84082f9063e1ac43f888090a221e0c7e184e312d2444688585051245443e16082faa21b074c11d5107a212441c88589230c3e264c87b8984a217018402d90fea20f1e0c88350f780c2017c87b51098fa2441e4c986870fe1441635886af060e0a6c23d8632a2071fec3ec5101a04619da87fc485085943f6151819b06e543e602e805b21f143ee02e805b062a220487cc1a3028d43de2b78618a1eb11d431950f3895613a20a1c05d00c2016c0a1842d21e31e0c38350ef80c2118c37050ed80c602fc05750eb802a07f2874c50d1f660c64057806302dd439e34f86a10891439628284fea1c70e041f383caa1c3010404450df8836107c1c181c4a1bb010c10150d988ee436405750db8dae1da286cc477030e159c27981b50a5d41960c680c720c9435e02684c708c23e5408546ed8066013405990d7020e1bb436a50d7827e01ca86ac669040538ae28581729c4f38ac2dc8e26a1a7140c2848131002a0222868c295219f11bc31950cd831e037c09750cb8c4611422b3c4f31e9915862b386930ac1432614982b68e1f01cc38781aaa18f060c80450c5816e00dc2148076a18704bc09980e709f1430615b80ad093d42fe01e80fea17b156c35150bb89be14ba85cc5cf0cc9412682481ba871b1344177438b871a0e2c33250b785260d5c858436b870e0ec21b1c36b06c61a8a85ac31b04ed42ce25583c4a163032415d50af9f1a0b42856c54d0385204602188110c3942ae1af86a2a1530a5415950a7852a0ada834c05320d14296064849ea1470d6c149902ca0cf0a4c0cc9066a1430de41e1509f808e0ec284ec10f00560f2a84dc1ab00ea1c3e36b870ea1330e1c1da509788ee0f4a84ac47707a1424e23b83caa12300a407f508f85820bd2846c1ab0e22422e3788106a1130ed430f8f80a10f0b3439a90858eae0d32841c5c907a51106136826b0d45059e061816708820222840c73f101141fe1c083caa02319fc26c5005898e042a386c6e10e193ff61c083d29ff3007c0fe4ff788f20e041e6427386f20142137c2730d3e09ba7bcc03f017e09ac0b08086902f3e3c2c848158b420ed232bc79d0cad204e7e183c4902300a4080480f818610fc045480d8d1a1d7c1a748078a1207021c3c387070a1992402c03f04da111c045418183021b823fec6b71ef11fd63f987eb8f7a14d23a6c7850fe5035e06b810e8e471c8c3a647e180b63fe23edc0b31ff908b602f822c8fab0a24808446188c23fda083c177020d1f4e34590048c3b010c0fe461b8d0e186a30cc6870c39185e343861889cf1a1c30b44e38d12139a1e2c68909c5046e02e811a80ef016c03b422f80be08ba08ec05d0239014602883c480e7016c039440980c210221e1c05107850f1e02883c6841b013c106410b809a042a084c04d0211101e030840688170184205407580b601d23e4c485085508ce02f8232881b018420642f58d160bd2274c68909d1139634484e485f71a2c17d42f98d160be217bc68b05ed08c602f82308f7f1ff43e9479b8ffa1e6a3bfc7fd0f911dd6406877e8e5320343944703901a1c0a363c7f50d8d1b8640286e08d8720143614761900a1dd23afc7610ebd1d263b087488e7b1d8439e47318ec21cc238fc7610e3d1c2e3b0870a8df31d8437c47bd8f7e1ef23d3c7bf0f4d1e763df879c8f2b1efc3ca47858f7e1e12384c7bf0e111f463f587da8f071fac3c147738fd61dca3e5c7eb0f951b2e40b86ca8f6b205c3ea47b3902e1f423a9c7530f6915ee3d9857a8f631f843d846c5900e1b123b2c8070ec91a3640a868c8fe7204c34647f190221a323e1c80f0d19195e3f986568d971fc432b457b8f8615ea007c6cb001d1b26364800e8d8f)) (q (ReplayFast.packedGroup 6 0x49f631086a2a4d71adc3405259a4fa0294051809500aa004400f8d7b0d6e1a0434281c31a9e496430282bb24d549f629d8685012a029424388f7057649ee1568d98a4f3121c4275277855a0d4a93ac1f111f149ce0f8926ea4e3085c6cc526fa27649b68de82cc8fdb1fac3f6526b9b32080c10b8d628a7749ac29d927124de029404a8dd324da376410d82bb1b3149c6935853b014a004400f820324de358c6e9821721623662937c0551af549b605380950c0a128a935c2ed0a761ff2934cd451a02014c933c1111a41499600e801101fd498e17681c2a4c3028c04a81c3063206f292fc0f31259497610b8d9aa27b0c6c89e525b8a0e04a40b65259922220e40d288e4a4af48e41da52558b6a33ea929c6a30a1a0ec2920c5f710aa48e4429453ba48219fc29d52519a82086c6a1524f814a025415d453b85da14ea925c32f24870c441b9482190e22082451c1eb03e2228a29dc01d002203fc0518095038649149218cf7126614ec92588e89267230c079882e8a77007400880ff19ee493c499853b0f6e1f0439a875f20260d4c10e8d52a49f1a2c07991d3109d493628386a2a487007400880ff014a0254921924d11ee213c07982bb055a33fa926d24b034a20bc29a868b22a5492e4778835117a4926079922d248f46ac80b524580aa014c19f82c305d5490e4208933034a23a2920cfaf09aa0fc46d3523f90aa20e41df8846a47b356c10b8d90a47718842d6523980ae015491bc57d0bb148d602b8da2a467004400f82028caf19bc32b8fd6a463029c04a84a2a45f0154029833505d148b60798fd8a3371a6c8cd522b847e08ec914c2c3244f0c4c1845225831e043a7b4c50702e51b6e23c83cc823702ac04d81c2801b10ec1c18416801313cc7f1400185e6091436d811b0002002400646db8dfe1bf439286db045a000c039427b862a3da2006c27b0019488e1c88664a4430a0c1064155808a0eda081c155020524f649e8678a43f06e424c8564a43b0c6c0b78e2b243703647f1521988ea0e4420c5217835e480a90ac7d10f49484e3da8732a2830c448a05211a42226bc0798a7ea42303bc07a8a189043208407a884090e303bc0798870a41f015410a8025015d483618886a2a41719ac3394f998d823e62904c39b240f15bc2c552058c8e19248d752038a161592900c3352345405634f8691202947fe0c59150a3fb17bc8fdc39b225547e634f869d02de05b401e808aa3bb15f48ee51f78fe21e0c21851358ade44d427351f58e9a1f228f9c6290ae2139a8f8c31b0c46021413a51ef87460eac017506f802a41ba8f6c041011d47ae151863aa3d307948dd51e78efe1f9a8f2c5e9132d478e35f8682a3c31f0c7dc82cca3bf3bec71282451e1942260348063004e004c844844aa3bb18042d251db863e1aba8ecc56d1ec5475e03480650a0e13f28eac2830dc1474e8a98536a3a312542b451cf8f2a12f28e6c0630046004c03280ff02e1472e0fa9012a39314342274e378a5e1aca6f0ce431c6e04ec6f04e358a0638d28e3c7f9238b1cd480b51c3859e470639e88030ced46fe031806704ea09bc310918ea37b1f2c39c51b98632018c03291b8a26f44dc34651bb9f1a404a720c56f0b1938d603480650a4613f26efc0671c6a377c09d813d1c81377e71a806300ce377c09c8e00a373142c0db816ea36f177c2d351b58802139a8d9c5f10b1946c620083c490eb12ac25f484590ea03bc07a884490eb20940798874a35f12fc8d6c2cf23571cf43cb51a980c6008c009806501fe05a28d3c013004a07f28d2c4b11ea1468e35d86b0a343170c332519f8fe21b4431c519d862e018c0098067004a3e6c8cdd0d504ed466611382fb0c2e1f443a251978fd21fc274ec7f10f96162a71ac06300ce01946fa8e9d027e38d28cac7d10c2d464e13a9191813e024c15d518f80260094101518d9102185a8c5c7f10da218f28c4c68b101545ce3459172a30f128c227518585823f1a369c6d3097d460e04f8093056d460636887f0932b26543e1517fa25e12f28bec6730ff245ee3e3880b0c961632704c13d1c1145e614b81d9042945de148916ea2eb01040455173844e202439f82f4a2e3077c0f08664a2df074410a516da2620c6c044516b812e1282206d05d081945a61b282b2a2cf02d405c8cdaa2cb00f406082570115458e0c88303025d4586062915f831602ba8aec50908721a8a8adc0c522b306340574f0f88f20f42371c36506b23c3a1e0c0d102fa013437186e5200e1b1480583c104191d661a787570eb21cd47a5c7fb1e953d6e2b78f5aa2af12ac27245918ade1642877c047213140d68a880af00ca0c326f1c4250846378a36ec2ab1ee108ce31d81198da21ffa006c24500e61b7481a400788c6185414380b7084a01d436a87210ec210242058007001a43bc08c8232a2ab12ac7b351538f7a1fca8a8c067053202ba8a7c0e51fc53fc60268ff0a29b011c2d08202a297011c01751498d721ab22c1c5830cc90c9e14281cb041a0dd41935147863e0894183514584d20af6060808a856b0af404c82b4a2873ee43ac5141865644fe1618306a27b14340428172a27715b42c651398d7e1a8a081c0d9025d03f6081801501f944de3858148a26b162c1dcc77f0fb10ebe1d78019077144ce3f886d10c8144c6061808aa25f1e543f9512d8f06) (ReplayFast.packedGroup 6 0x348c6a38185098e156485e815f255636e40ae891d1b7e339c05b86e1006a35742cf86108dbf1b7c2ac926519ed1b7e1eb84650a6202940259289256a35340c284c702ba33b47ba8d972592016c13e80b50dd516de0b283c72576015c6d18da11a8a0f5c2ac8da682cb4b3c29883c72576002c1ea805702f616dc6358d011b46368423283d71b4e154467986df19ca22640b292b28dbf1b7c05380950096007402d80b3006e1bac1448283093e367c6c2842100ea04dc09d9163a2c634e2679c0571b46014c69084c708ca4b222dbc0570b6e499468348998aae1a8c221c0a7012a110c24f45b7801614440cd92bb078e4afc951889907aa014c9328d0519e60f642638d11123a16da95fc01d0022154428580f925114ad60298d2307ae34a2955c3db25554a8e1e392bb2382002c44c907ca5134a2468551c1803a004407f8c588b6f1a4434e85b70ac9247600e80110cce19fc35e8d111b7e24b407d839b072e142c4a8907b1239361e1ea805318ba348c1eb83d91a5234bc2a885570cfe4b3244cc0531b0e22646798d2f256619fc9514d8787b249946824899898e029400f8899257e4b446888cf125664ad46c383151b3608e48e052d18d421a6c34f8011003e19fc0fe8f9905dd4afe008801f04d607f244cc4c70d3e0f5495f869f1a22359c2d68d87113207d44a852cf80aa499467d52cd8b6e1a8a85ec15f21794afe33f92a68b6f029c04a85b6a55b15649184d098afa16923d8c77310b61db63ff86788a3b131c42344c58ea61bd21e3c3d5004200441d8801d002203fc1e3446180a605ec0c28d16878f002c26283c7255a4b3495f84c7030a14c423280550096342c67d8d11086616d468484610eda1ec428e52bf8016131495d92bf078e4b3426383930bbe19fc1f187730ffe19e44ad52a5a54a42aa966c05319e54ab61e383d525594b2e1ea8f84a157493c1b3c36721554ab6053809525590f1e00584c508ca4afc95d83d500a60f6c6798d11098e0f1c2988f84878f4b2c24583c6a597016c0308cd5087634221e3c3c700a633cc0c2804b0dd64b263a9851ca58f19fc962c3d509b14b0e1ab924e898b499426252c18e7a0b4a4a4c4fd09c2252295fd2651a013f6e3398fdb059d4af636086a306c2158a95dd2651a192536263894ca573015c7d1cfa31bb1361e00e80111b0d4ade8de8592a56b098430e4c5b814e025462d52b3803a0044080415f803a00440af80f8a5630084008850907614abe69d9279862604ba8e0cd8f048a22626c3c31b0201344e052801f048208e46898cdd04863382689c2450492355a687c021002219a41da4c5b887a127a370c4590096316c6c3805f05061b8436a8611014e025401080110c3e18842cf808b083235746738db7048e109403b4c5b814a007c11d86210c2126366e6842719d91ba609482c30611002e932800a8d9b470480b45bb804200441da861f076116de24f861f0c21132632482ce8017002c262c0571a0d073e1ea80d3804200441d8400d87aa48c2005cd0f07aa002c29d84db1a19002e02a8cfb00a633cc68080a700964ac467b81771a1a1514685928924f211641ed83d7017619fc00583bf098a132406983c7039e016c030805d19aa342467a84f500190f1e02a8cfb014a0254144827d1a061d4467f41cf82ee1ba4366820c81a73434680867f18b6015467d81c7039e034c67c87c50fee16842c786731319034e0e781cd0d95002e62d805519f6014c679804b103e256c95a8d1305121b94803876b0016034c06a83c70b7616dc9594d13a55e344a95ac5b905161b943b583c70016401a959c6730d961fda958c5491a194abe3558d02a55b128c68552ab87b236e2954c57d0b4d497692e8d7ea54f1844307857d0b554a9605280950c22188415b47db80ba1f6a951c31905dd4a8639a82d2a53f028c04a81c2902b008400888149d4316849194e058b42098c1004df99bf23a8409e8e049bf304fc09c8df884cf099c159529d8c460214229529b86b2070a82ed05d080d4a661bf8406a52f1fe4939c735059949660f89012a38f471c33c523d9a6233dc66a9235827633d2698d23519b604f46985235827e04e466c4ff1814602540e19268903b016c030881d19ca10ec6d24d51903e3fc229dc53b24b24a3c6a8867f24e648d41ea80a5012a0154010801107ae35bc6d083b50b420aec91e5273a52e49646a8867f0bbe015402982e7057e4a64302860310a649cc42a529990724a5e92c8d510cfe4a3c0518095003a00440e180ff24d14a5602b8da307b636b293cc0571a220f6c6834d5181464a3c04a92790386029c052805500a600740088d511a5e34b468d852f01fe33cc10d821910e2347c68c85070566098481481729aa3028c947809524f2070c94b8d511aa6015c6a480551a8216d40299295003a004449d80ff01e633da94bd28f012a49e40528055003a004408880ff1a2233ec10d82bb19fd4a562ec85db0cc21aac175529380ae014c69783db1a494a4602b8d5307b63522946c0570bd60efc6e452798a7649e4947853b109e4a3441c525b862a496a946c05708fa0fd441a80a5012a4a341d38853057617c41568d9aa51f0bb4917528d890a20f2945c4a91fad4a2602b8d0707ae3412943d25923c619fc91752858d16474a941c6211f35478e17691e2a5030f6c6ed527f8406))) (q (q (ReplayFast.packedGroup 6 0xf542dd435d8cc60baa0d5c3d5001604240888d4f18ea4ac40d5836906c221020d5c3d52562041400581090222353c0d58dd3014602540dd835d06c716ec0828dd308b231d402a8d7b0016033408486a32156153c6cc8dd704fa02f40c284c7078d0d7622c80551af6029400f816102a20c6c18a8cef1a7a08e402d8033016e362c14181cb078106ae63a80a3012a10cc62d8dcf24624ac42a6855d1bae4af426381bb02a2252469e41099b52014c690800b01d60424934810507aa028c04a835d0356131c6d5854903864a1c26d435d801603ac0849269020a0f546d083d7255a369a0d5c35d0212002c63580eb24d204141ea80a3012a4ab46d3845903563fc40dd92b10ab615246d5818501a6108440e8841026e01546b780a50096007c0b0831b062a339411c80b700ea24746c241ab80aa04240058d6f07aa03ac93492ad1b4e0d8c6ad81c706ba0084008843903560ec221cc109001603ac93481b701de21da0d5c1090016108440e80cd01d649a408280a3012a012c0de81370a1a06ac223843919ca369405b807506fe414a1b1c3d5102a4a520d5c0550212002c63580eb24d2014c93081ab0d450d7602a8109001631ac075926907aa028c04a8053006600ec01c8ce51b42356c2228f79100a1a8c2ad81c303570d741744109820a002c0298011003e348406687e11b4e0f5c22c92951b421c440c284c7100e36440848033007233947028d5a82132264210881f07aa002c0298d21019a1f846d3810508b20f5c6d08711030a131c4038d9102121bbc36b81ab252a01546b78c6b014a025402585bb102a356c0e386c506fe369421b843b06c6339405b904700ed22661ea87e11b4e04141eb80d31b41207e08287e11b4e0f5c6d083d5103a1084069480780a6348402a8d6f04fa02f46a84711835604143f08da71b5201546b7805700a636ac2a484870e220ba2084c1ab020a1f846d38da90016014c69080cd00aa35bc02b90c71b3e04246d58549090e1c463558daf0b7225d42ee86e58cc20b9a0d5c7e11b4e041422c800b00a634840258d45103202ec243908b00a634840bb80551ade012c00e87110dca06ac1448283026e04e46cf91631b091f861ea80a7012a128c0298d21020a211c6d484c70a8a36aa3eac0a7012a41e2222c021002211141d84109830a131c08444338042004421983b08f63028c04a8011037606f404380890aa6111c7cc479d830a40223a9c1b710411bd605180950a1a201a378c0a3012a4a7c0dd85530ab61b8e0b086a28a33141422744cb80963fba23fc4cb0f3a43ea221c0a3012a0074008815924f2021a133c0111ff105761b382b2820b015c00583d5014a02540298c6f1b46349406681051b8a11fc6a4811102ee0424378871102ba14646e185510dc602cc05c8ce91b262264221836704cd1b8e2a8853100ae014c6928177022231bc0d587e1027e226467445198a62015c0298d2502ee033408881090de21c4437a875318de028c04a801d002202ec0d587e1026e04fc09c8ce91a760224043813121a6188c26f86a30a8e371c22d85188b6f017c0e586c488ff015c6e280531a4a03341ea86e308fe48c46e1447fa53e015c0298d2506b236c40c180551aea0d946c9827d0b6e02f423f90070faa016c69d814f19d11b8e02b8dc50ab2014c69285491b8e061484680cd0b6e1b7e0db82ee8b6f015402b8d7500a6349405180950e9e06ec0de8dc706ca15640c28d931b8609f405e845b078f207c803410580ae04146e242fd814600740a882fd025d041602b83c71b86057400580531a4a368c63783d5004200443d88111020a35242a9855b0a92371c8468cf30d461b7c3118621076618442db46df88b6015402b8d75014a025485e86df04fa0a246c986e305711b7e8b4805500ae35d4052804b003e1b94805909b0dbd45a60528057003e017c36f50bd814a025402b80bd22d2364a84dc1cb05060f5410685af0c1e4a32846c0571b8615246e3845b0ab6154c02a8d7518de0f5405280a3012a012c0108011003e19fc2db85bb07621a8c2108361037604dc0b08315063633a411c805b006602dc03a8d89123b475436a47b180ae0f1c6e1815d00a634943d885491b8e061422d891c99e70d84177491d9032015c6e1800b00a6349406680551aea368c052804b1eea364c13e80bd1fdd1ec602b83c71b8605742988da30016352405d87e10f6120f6240883c8f63015c63783d509b21ec433f86bd0a1216dc420c5bb0d451f8602b80531a4a05dc025908d00ae04fc67480a3012a015c00e8011026e04e495780868dd704fc84d43c782ba015c0298d2500160f1c6a481110dd6015c6e485e724811ec642083d500ae0084008883d07620e5c6da46eb80ae05741e38d491b8a177c005805700a63494088847d1b4619fc3d883e0878f015c2ac8dc482bb015c0058da300ae014c69283d5014602546e284db0a7648c46e1815d24c635220aec1110a66213a005c3d5014e025400584a3078e015c0ae86e19b4636841eb8da682bb0f1c0ae85b780ae05960af8db51b860f746e4415fa55636fc1eb8dd482bb4aec965800b878e4aec00580a500ae014c025801f259e05942db815f1b6a35246928d070ab206146e1815d08b633a401b80b708523dd46c9827d0fc2090412286df847636220afd2bf23820f5402986df1a0a) (ReplayFast.packedGroup 6 0x215c37889588de7018402d8481072e10b43c087911f5a2562378c66d220e48b2375c8b10d9318844c445bb836e480a2adc51d0ab61a44030805f0b7643dc30d86190c4e194435686c90a221a1c3f88f670f062594885852312e51b2634886ad0a221a1c31087f11ece1e0c44e910b0a46227a33ec5ff0d060b6c2eb45bb8d0e22022adc68700c2017c891806100b6017c7ab824f0c6a1fc43c1842c8a3b1a44030805b00be156c310861f124e224434388810c36186431386530d5e14742dbcf57049d147618f82ab11ce45cc28e455b8ab61a4402d805f1242188c45289890d0e16dc12782ab11f62204343805d00c2017c30d86190c4e194c404873f0d5e0bec19788d28b6f1a1c7ab455b8b7616dc311855b124d16ee02f805b03ea09443958fb90e620b34327868c8b6f22c42add0f70ade1f643bf854e8aaf0b0c171454f83e246ca28ec32f1181132e19786ae89130cd435744838bc607b489d446580520054101446186120c3c1898fb4888719842ec44378c82046433c44358cc60b9a219c29b0c65072e0e5922087831ae435843bd873a1642083c1071c123a921b4c5ef0bce17e462743678bfa17ec5ed4363983a0e745fd42678bc217bc2f68bde82ef2f6c2f28bd682d7479c31d400981ce00220afc37b0846101a0aec1d90f71042607384f71fc504160f581f1149102e60208086804306f47cc81ba8017002c01080531a5500362868172801700840298c5f00160424082800d1a520f6c94984870cfe25fc019d0230cf1002e05c85450ab2014c0108109020a002c1ea8c5d1a2e34b4230815f035605740198cd682bb1194029809500221f548b684431a46108421a8d1506f2349c067813909c2101c3bc811c8067014c01080b918ba0414084815f035615642a28d2d08c2345c2a88531001600cc059813f02ba090418d88710e1d0576010805300aa346c62e8109014a02541338d19042e057468f415f87aa1a7c62d8d86817300840298d292526041495a80b91d42346205cc053004234a41ea8109020a4ad468792b1252619fc9528d1f00aa085c68d4021804202e40058109020a05ac08892c507aa19fc0af847d255a0d8c1ec8d4682d702e408283d502d605dc26d416b804202e4084810502d6216c33f815f108e15142638dbd07b2376a0b5c0b907aa012e33884d8804302e408492c7004100e625584bc804300e41ea80b9020a002c0b5804b004200441da923900aa0d8c1b385b51af24ab46a0436781e624ea1b1cdd5255a354a0e7c78f0f6e14f20bbc51d0a7505ae0058111009704141ea80210022495c91f4039801605ac088883d07aa002c0b58111090e213c9588819017605dc08283db1a1e0424052805508420da40e78cf11afe10ec2238dd106c6366c0258367007240a46b34363822209f41b1404b820a0dfc1ed8c7b00aa35fc005811102ee02ec243836919e220640668109014a012c6cd8367205220d46b381c70d921bcc8638f7086d300cc37541cf81724b1c084416b87aa02e408483bd039e05ac7c2929082d7028c04a802100224a7c0de926106d20ec41b28d0f00aa004400f850d0d46111c3118cdf19c605ac10b8cdc839f0ef408283db07aa343c05c810900164ac4219855b039e0f0467887b1088e06dc37843c19a1e19fc75083c10b3a18421e0c67f08b2028c04a80550d460f1c1b081bb0de20c6c18a815119be33746718d1319b200e40e380bd04fa206c1e0443387aa404494843bd820a02e400583bd02110da61b4929e878f0d9c17743bd80660f5480883d51a1e16ec010806b077a00441d88437078e108405b805b07b6116405280a3012a0154025801f252235fc2ad854922ba4a041b08185037604dc18d831500ea08e436a91d51b1d0f1e1ea84dd0cfe19f494892610d450ef61ea85bb004200441d8847d014602541de8f810a1a13740de867f25210ef60108011076216ec2274363817605dc22c80cd09950bf6367867884af454c29e41ab8aa2155c351415389761992083c13f027237f2069c7bd0a7902e608281ab01720ef442340b98356002c0698d4f0212041440c817700aa35ec06683d5014a025402581070dde054c7f780bb016602e46e98cef1b321f546dd8379007616dc6c58257056d054e02a8d7b04fa0a246cc92c31b65034e0d58109020a002c1ea84331ba60f5c22c8dbb0dea0bf4069818302a636ca069c0cd00963fbc02d806119de373c21d80d285fb029405e848882a70f5408284331ba60f5c6dd8153256205f469e82fd06c5054e084810508664ae46e983d71b76002c06681ab08b2153c24183c7014602540e087110dea066c63a80551af60f540258fef030a05f4243853b1a7a23dc4bf8153254a366410b87588deb01546bd80a504fa12267ba8d98890731d42448483016e02f448f8cef1b321bd422390aa878f028c04a854f03821c4463a80551af6012c1448183078e3fbc2448483017a247c6cc86f521551c4602d805d19de053c69e454f80aa35ec025836506b236646d9827d017a060c40c8fee886706ac08283d5014e025421984a2888b0d4c29e84398f7a1d72219c54d0a3a375a0d5c10500160f5405180950222353c0d58dbb07ae374c21981c30a9a375c263925e88671d4c91841ab801604446a78c7502120f540518095004200440d581bd038649841b49253078f)) (q (ReplayFast.packedGroup 6 0x45f2940c68925014aee405875706a54ae6313863aa4174504195920aa56b1adc8b152b38342474a958c6b70d5917e62f685f917b124ee49d86430c9e470a957c1a1028946f6382870b1f721a3432782cea27746f489d52ad82ba0c1a49dd1010f86192449d52ab8c92367a952c2c306760c1a951c667253f0b0c332529d821e0baa571c4b115c51b3e3678672a52f0b0c18752078962301a8e7d207239e1f3294ac4ab0952309a7efc50d1fbd4a4e7c79206a5230e741cd8baaa51b03cc25f4d2381e6348a7a4c73d1e914a261cd84bca50f011c1da5281895645fa895c39d225549e67dc8f48a4df00a411d512783ea449a934c0bf010d498e32c85d49ca703d47298590a4af08948a04e3f9c7e1f32929c2c322820cac176815d05c549061a186b0a47f12a46d952318f661fda884c5ad0b4e0eb48845225a37a0b4a911c75f1f9548860f285a6a3b7476c3f9521d81e6268a905c15d0aad48267dc87911b7a0b428edc795245946b68d6922c8be717cc90451d5807e023a364c507062a1b228e0c38f244546ce960868c9f4f0c441618fa6a34703d46fe519b807e02228c2c1a31019394e3e687cf0e7a1e5472982d09bfb48146fe4e538caa130271fc795098537be71f8e53027637ba234c469083145b60358278a2d31cec39e87950d1a19342605163867e1ac2420c8410981458689784c2a2a70b0c2c15139871211c420c513788ca09c2893c6870ade3e3c2c6512381ea409a87dc09721f53f167e28fd8a243068c0cf8a329a47348c33b5113883e11a422948a5914a2972883c1a3136543ee098809b21e300ac20f50d98bda17bc5f050d7862e3362869c1a3090e14f2863c6b70d61239600588e4922b002c48a50bda54e16b2855c28f047d3d7e05480ab1ebd10e621c8352a1371e84889508d822a443a845c02b003203fa383c7070cf142260148fe2892f125c05750798cce1af4351506b8f6a1f8a829c391083d413e19f86b48e0f14343fc88010f1e1ef43835047818e05ba814c47d0c71408e35d86aca02315f42ee4fc99f92423a804c68b2309401e3ca87cc9ff311d414d8f5e9fdf4854274470f9012245c7e1870e9f0b0e441c185a483c307840e985a69ef3189c8ed4f5f847e00b420f4ea58bca482a750c3a723b938261728e05831e037c0984dfd8cee37463fc8dcf8e6a1e3c4274dbd8caa12fa6d9d1ab097d367e94b86789b170cbc8d144c990161f0c3fc8fb9099219ca6c3c1a3029535fe44c84be9a1317fc6844d51a25e130269ec7d71a5b1f9431c4d298cfe3512693c56f0a9d34967dc82d29a474a843fc4d2181ea03cc4d04d15a2860d4a2fac5f520d5344e00c82029a1f061c1b94cf3803e029411f4cef856209e266cc6672271335e05481c2894b129433c4c9fa21e3f248094c9b877e16f2640c0f51fb131ee1cd8fac839f03d40d181cf1fb1317e052802e98b71254268855e97af0e9c2d54a498752114a4b9c3ad03f616aa4acc1f11cb9252607a868d122e1cf432982ce92773ee41674921875a114a48fc1e505a5247607980f51359245e343912091f7190c40548e7855a44ca460c28f057522960d089ee913b130c44cd1ab05a522460d18144852f076414b823e90ef03d40d18e4c90e3026404b823f005204ba41ec6871079213e25f88418caa0b3a41ec56f2241207e07a9136903b19b4880481b8bc249ba13fc50b2439000613f80009033015c86c43278d2e466a0c1c183064d20560c290d6900f0a1482744618cc21182402c50921111f8614991608fab0c54893422d850a08b2378c5070de1057e22b815e8f77143494e47b981be48923d8c5e122751e1e1888fa689131aec2444009832600223bcc1930acd059e01e81668ea71adc357472f852e3d7a387c65109d11bc609484fc8d9304a427d86630619156e02e805f221d147623d829b015d10b623b90e28287050c37887830f0e1c2c2ad805d00c21444364842d09c625ac39788850f621eec288855b0a3a108402e805b090a14e43f8819b0ea61c3c64091f90186327a397c55b00ba016c0a480f5127d1bd624285348de3156c02e80610a221b2421684e312d61f5428e442d8ab6147434e869100ba018402d87a50f521e0c385910b085a25f423e86f10ad2066c0db86f48e1f156c28e81290a461c3c885897c8d931b243bc855b0a3a2214397868912d6148c3dc472f8ab6147434e869100ba018402d868d0fe21c2c3c1814721f210b40cd897d08fa1bc42b446c98ab61474030805b0e5e1b243a987f10f0610bc1ce893e8ea7017402d805f0d121a2c4b588db0252326c12f8c808e5f1de42ad851d116244a4397872d0f0a1d4c3ead10b0f63148c4be47798ab624120a1c1430f621de42ad851d0d3a1a44030805b0e1e442c216897d08fa1bc42af470f8f061c3a3d8c55b0a3a221448287b10f7325f488590f121f11ec628e869d0d220174030805b0de2157c2b1847d033610b487881468ef31474210869d0d221de409484fb09fa12dc20c878188ea1ab23bcc55b00ba01844b586890fe61e9c3acd0f3127d1d4e4b586890fe1050e2ad851d0d22050c4be910b0f061c3c19786b08e231a2c3f8470f8fe21a2c46d41438ab6147434e86910de2157c2b1847d033606dc0a146f5828e2212379c1f504a1050e4428a1d02851bc62ad851d127e1bcc48b84d11332) (q (ReplayFast.packedGroup 6 0x1e46775435808201140b4543380c601a4228543180ca01a427f53df9b764f7c6ec53dd80ca018c049809d27b950be03d844ea85b02d4000542b8b5a169c2bf83b098bf027c62f54298222347aa13c319036e38aaa12c4ab0981508e2c081f90b4d07860f0823e99af026466b5421830e3f8aa0fc17302de0364815541d831605a2a0ac02f024a4bd2933c227049935166a292671a01484e11393ff2426185a844c19302d107be0f790129deb0894847430d80ca019c1864ec78d2a05ca11cd0890471387603494149c3306641844e0f9c1e3bd470e82471d9d383e707824304923862707ce0f048a3b1aa0dc093013e0aca9ebc12727ad506611382f4a6df011c2d241d58cc207549b7541783223f8a875c02921d550561c1802ea8273434695cd2b282304446a7540f853208faa06c615045d410e82182e68e6f1cdc166540b853a0852a04c41308914f7e1ec8dc49f27141c25c81271f264cc427f4f938a0e4f7c27d8419024e3e4aa03c12309f550169fb8664a80707ac64f53eda7da356aa00c2c122e54ffe0f59012a7fb0b9c9fdc0e30cc94fe61ed8da2a7ef0b149fb480f8082203a7e0cfc10cf14fb69f68d90a7ef0b1c01753f59b26131c68f53f39a5e131c6e453f1853e08529f7cf031e5e0bcc75d53ed842e35ba8e4c08523914fae02280fea7d3142c83c53e781b6037433253e58bfe17624c9c50d13254f8e16382e2a7ab4f546c853e18a1a432a9efc50709f14f760e18168a7b7120489953d9835e02bc03c827ea7af12e427d52a1a5421f929eac21b1add2e9e2438485174d4f4e1569196a7a312dc20c50df852a1aba207cf8121be103c38a52b7a56e0b329e7cbfb080231129e6c2ef05d14f2e17782e6a793157c2b48527035d4f1e2b784e6a78b0cfc35753c38cda19d29e0c4ab09522e029dcc39d27714efe00980ff25d1326e3148c9aa6a34d4440453bd8d7a13448e8c6030d013e1e35e84d123a11ec67c387b0a7770c541a1812106114ee61cd8bac95c712ac57153b7a5c6303c61391db1461481e2559206a5b70d0496d8306a76b126424880aea42b139c90a84e2a4db04a4184476d8eda16322c8d26d0b2142062889080a55b0cfc95653b38ec21b523b6c7cb0ed94ec628893af8c4e1ad293cd2790f854eb68d584c0a7574d4439953a9a5aa02ba409c8130f894ab616192ad0aad05ae2f882ad02d639029d3c7cf0f8e1d7c3f2834d26c218ea9d2c6b70d624e1c29753a389aa49aa9d0c11502d94e7e2428256a73b03cc6dec7c31f8e1e446de539b857e0b429ccc56f0c2d4a4e34392928b6f0aac2db539783ea4e569368e40a0c341843205393a6d60d329c8c2ab0dba4ae6405831f0fca4ae43a94c418d121a1c62040d3834a034a696d1fd1a594e3e14d8752a32b1fc42b79194a71b03cc4f4538b8a224dc40cd91d2a7133f4c8a182cea70f1adc3a9938588f61ac29c1c52b082213f2848c01721214e06239852e892f11d48e0841e891f123c24b537fa42a139a9bec40108554dee2429132a6f30e2c1e95377873a473a9bac2a90c7d4dce240842aa25b44b43d2537182da42fc0b7489d81e622729b7c5a5008e07f29b6c60524d54dae368875a8cfb15f433e53698c4e4d9e28892b09c6f02b414d8e36a6cb17ec1568436a6c711ec2974e378d7638da9b0c627063e1d4a9afc1a526bb488c346535b855218ea9acc4850bf60aa421b53579f86045498953558556465a9a9c2ab23154d467e184e4a69f1e8c3c8803897e31a243438bf0a69b0c7c863534b85562b929a4d315008205c29a3c39722fd4d16242863ca68747bc2d2534182ba4cfe16d8306a67b0e4c8bf533b805200b425d5339875616a299bc511218d46b607991ac8f671ecc3f15335854e18ea999c1e504a54b7619792dc9b9f14d46e787b6a66311cc20c532f82520c54961532d872e3eb2995c0ed1fd14ca6343880aa64f144429a532581e621d23b1c1d325c11b0e3618763073d4c8e0f285a8a64315f42d4531f8a221ac298ec1a506a54c6e97983c4a63314441e253178f061e4a8abcf6522ad4c560b68171017e022a989c4ab1ea14c4600b802d07614c3e334857d0cc922ae455873d261b0b34327864922014c2e32782cca613183c2d25307874a16aa982c6890d0e3032490c50d0c3e020449053038a1a187c00c8081075a444a8c3c2a9049924660318069012602848c34915922a002c343890d103a2462980c4a922fd4bfe0058838a5d74bac18352fd818e3f7a97dc41b25f311cc23a92b0a5ef15c43148616a5eb0c24185806725d54bce2888d8aa5e30194033830aa5df11ec7be52ed812602740e191a8a5b30c549618125062a4b0c96c8121021d4bae16482cb005d4ba6032806302e14b76185806725b94b9e19783709e8f121c7a352e582da05c405f81c2a5c71a243438c46a137100484d48ab900622aa889d11308a14b86147823aa5bf1a247b852dd8d760cbc7de830b25b70a6c35752d985860cfc95682ea9f6b0c1c7da8664a5af198c19f82e4a137144c84d8f44a5ab06cc1b9529d86560b0c94e52d383d60b32968c0eb123d4b3e2ec85d7259b11e41e54ea18c3e3a82965cf8b03f94b2608a84e8849f01ac12752c78c3e34226d9cdb305a14b1639c87cb0a9d4b0e161833f06114b0611292bf85860cfc18352bd8bda4aae0fa917da556) (ReplayFast.packedGroup 6 0x17fc51c85df0c0210dc33c87f90f1e1b8c35d8f6b142e247425f46e393da26b42ff8a3910a2177c2be8601086e19e4401875f0ff21cd4177834d063e285c26e915b1e160b0415a89d912e6155c18992bf25ae084412a86e3074a4a9a4d6c5ff1472177c2be8601086e19e4401875f0ff21e3c39a86690cca0afc7748a0d21ba26b483389ed142e456e9698353138a0b3c0cd80eb227a24724d6c9ad142d419e7cd92d3138926b6282850d1452419c4d650dd8cd20aa415689c513da1aec7cd8f6d0a0a26b450b8a2920cf12ac07a84be9dd317fc51c85df0c0219e43ff86d113fe12049b2863913da3b9e3138488886f27fc2ef86210c3e271450682a9090210da770c47b22b538660c98e189937179c64d4e11a4ba359a001cee71dd23b840018e10a0231a7434f816ea00b00b4012801f002e0c549754ff383a243727f8d2b120ce1d4a7dfc5030a1604c279cc69d0d4209d2775c2590569204e255856f073a162c20088129d633eb42548fbe9c7b12c48d84df79d6238f46fb4ee58c3e16b2758c13f1bed3a7e02f805d1d6139469c286329c8f0a6c11f4e3b88d60f4271cc6bb06721ac2701ce031dca16c47754e038b6a16cc79c4de59c0637926f5cdeb1c7604ec7264e039c8e04ec71c4df79c0604e46fb4e3d827a3a7a6f6ce511bda04ec71e4fbd8bf63ef2753c13f027a3a9a08cc1190c813ef62f885e9189d3b8e0ed82149db30c640b74e8189c236aa6e3cdc709c237026bac6710c2134f61bf845f00a134b604b80ab093d34ae03889ca9a3f064c0974d17a85233fa56ec05f00ba37d256cc59b12e12a7e31085a494bf2a7c4d881a514bd2af635e856888e315f42ff85a683134b940c4816c871311c41c483d293d327a40d281a3135127a64f481a114b12ab61c1933092f7119c22e853492eb140c29184fa92b7256c2fd8ae092e3011c102495b95b22b5c2ef895b23c6243455e89bd15ba0694924922d155a1e3c3db86b722c6144429b495b8bfa2b2a4a9c21103f9254632f84fb09fe0e449984937884618e20f9c1f3202524b669e84e6921b1af42688680869f202c8e987570a224d341a7477b83ca09e2371c05325ea037c017440b862a0c2432e830b00ce09ec3118fbc881308d496c4231830e01940638ff282c7061c097400782c61b8a002c6230569000e30a828108c610940038245000a000c204822f0e4a1dea003c425048a185414080bd08c6001c03b86d50e421d841188117081505d622f837f0785033e0678175023923260c29004905f12147e6476d890e34b2005c82f0016256c3b688470bbe19e43fc873524be405c92288c88edb1db400584d71b511db641788470016256c02a8053121a0cd4175876d057e254c3358970921b0bbc005c82f108e16e429d86b70a221ac40059265125a03cc4868faf126e33dc28881a5240223ba486c67f245e3fc2005c82f00162434008801f26da254410181f11ac524de05180952535224e91f901690730c7c98f482f8146025441c85110a76224c0e184d7126e4914417493780a600740088e80912720e428880a3014e14bc4ba853b248a20bc44988df1e9e1fe43c7922d1185224e922882f00aa014c19a82eb0cba1aec9248943014602540298f4f1a3e1fe469580f30e6a49840de90130a0e07c40f586a3126e1884449482f90b635d44174975907214444ba4839a40220e42dc897b034a491445e924911d125ee4bd80950146070c02b8ed9012a028c0e180531a2d3b662638d489d0303fca094d1f8cda1b3241cc00b1072491441782c11a3e35d442d926b26da180c4298855103707c440d4d758d16207268fc97b1a3e135c922882f0d16480441a90c7063e203268fd201106a014c6ba924f055a347a6bac5b9240214cc005883900ae015402984c71b8635d41f893f3249e086c9fa497f86420d324bdcdd712eb14ec26b40d581aa033425f42f785820bda4b8d25f23852536051801d241a1a8c18c812e8233046433949118222354a468c68b05821b2a369c6d30ce51db602b805500a6176433082ea8b7316e40058911129a25fc2fd876d0c0225c40f8897b11a239023b6c94d12fe17ec2dc805700aa176491c856b0eda25c24a6c00b122216e402b80530022007c29d89750c0625c410185f103e23a044a68ed892eb15f402b805527c923463e7873d2026491446845b98b7223de05380a50c6516e6244805500ae16e480889710bb6002c4888603289e25fa2dcc8f7012a029415d89751dc64d9c4bf866b0cee1ffc36885b8a6cf4d9c29d4ee392ea025405282bb00aa23dc1568ee30c5225ea2dcc2ad0bd2015c6c985b90c75513e2fd897b0ade1db60f8876ca847174c9f84c5b8a12316a403c17f100d4b9e35d92e6a7c302149f04f878a123e1a9c1c505270516ee36085ba92e7188c4b948ff8d6e23fa9ebc50727ad113631094228897113434e844a9a2b345480b544d85620abc057543b8d72140ca1d40fb808a3eac07d544b865e0dcc15892dc91ff23fc35654499f564faa868c6310d5d1ace86886b2a88f03d480b5445808a0ec2a21c5290ac93f767ee8fbb9f76405aa20c6af05364b6c18580e502610d461558350a87f104427c543d86de456e14a915a86730ce419b80aea02b1ae419b86af052a4052a1dc5230ac94b9e18892e6a873068c29b543784f209dc157823e99df))))) (q (q (q (ReplayFast.packedGroup 6 0x16cc2d88edc8b6b3bf42da8ede902b16d46e5420980020822403c06700ca0b0c7d0421f80c601946989255100d082604f80930bbe0aec8f191e48003006c04f809300ca177c2be85d90412000415182b7057618848f18fa72552238c0f2821f2042404a000c5df0002004c01281fd0eee22cc415889b112e1a1c8ed4001845a19a404e809300c6008c03380650c423ce41378275233a079434a831b11b23ebc34082db2096205401088451a0633fc66a8cfd19ee000467a48d99336238c441c68723751ebe031806700ca1ebc46c85b51b12357c4418d0691b3018c03380651ad6355467d8883848e34c4432486fa46a33da403cdf91bc91ebe67485b519bd1dde03180670e4733843918cdd0486338a391c245048e3562352c8830bd621ba1e1c2ab044e3bba116c06700ca08b200dc06700ca006c116c33f252d006e352801b0eee4e142d885b5013e018c0098067004a01942ef8faf042a080c6aa8d6b1a6a337c6c081c9048e0f0c6b888070e4608b21e1c2dd0d56346c1e18d7c8eef027c0098067004a01942ef8987132e23648f18901042a080c0f890131a66355c6aa873505e6086c84243c380ca34d40be80691aee0dfc22f80270026131c270851f0f5e1eb43b587770786101c1ea83d908420ecc6b9498b86fe117c1ec842720ba01423a8c06700ca229a352c6a50ea234ea46ac06700ca0c4c18547518bbe3ebc1768750914f0c44185400182fe04ec0004751813e024c0098067004a019410182bb252e229c6ab821d1b051a962ef87511f5e266c03480671b0a369435286151b5d1a963a880691b4a019469c85df1f5e264435585ef12361a94740896e8ea3006c69d82ed0ea1205604e8063102a338c8b380bd200633b240ac0b5016e02cc6cb90031a851d462ef80670ea223540328d370b5e0b6c16e85db1a3a1aac06888151b1923562ef86b7013e024c009802505b6176c35582bb22c6080c453c06300ce09bc2f8898b114e089c46a475185b601a404f80931aee086c3a88d949a7717c44c846a580d2019435284fc99c333846ab82491b051a960508093004e004c281850509420edc1fa401b80d2019c0328dc11b1234ec9cb89910d4a1a8400d899b0c2a372c3558dc712de14149a689468d4b019469d80671b1231bc04f809325ea4d9c35286ab1b62006c179869f11c648344aa890b057222ec1558d92a5eb019469d80692665006e0328d3b00ce362400d8027002636c497a82f311c54d9e0338d8900d237046e5861513354d36495936726994ea603480631c6a25bc200892b092a3e029cbc063013e024c0098067004a177c8f182031abe4e5c9cdc2bb04dd4e5ea0d821d1b254e162f18990a6cf009c00983b6a69b0e746da533389fa371c4b751098c3e4422998c61f0b49439601584b721ca347c27c523f863648fa98fc313263e08dc975531f805e04b497a52e78822148427c52d7860a199294dc687220149863349260a4e728e42428a108b1f49cc329858e839b41642eb41c7838e07341664b0183e207ac580525383e2494a930c26303fd497e32982cca4bb19a43338610a4a7164c3e7873d26163e4291fd44d275148e60db8562887710ec1db5215818a09e28e7caa301ea305a8e5c1f51479470e0798a84a2b7306c2f08c1c942726a407a8a129fdf43742008f5d0ca23fba86ec40124290bee160822705f53e169008ee109113ba67c28418999b06346c549ed865e4e1c863875306221aec4f64a33860a1de47da49eda87a4b9a49bc629126e47ca38ec68b1ee110de21b8a3303e228dc21b8a330be21c742b78e410f8a1f3c3da873d2026276419f89ed257e089430b86270ea6122417749ed886e28cc2f8871d06260c444e289ed05de0aac9d3471d8e3a10dc5198ee91472199c35b8faf0bbe07c466686a3146e39043e7873d146607c480989d90626494c4e281ff056a27b41558ec8999b28dc21b8a331dd228e47d781f10c0627fc2ef8e410f9a1e5450b839b1999419e0f68e40a0370e3c278841e9dd310dc51985b98bda16e2428c2e305ce06549fe810e8e3b10dc519871d0c46271451b88510be24e5a428c71d0c461a7c34b8691057e0b044ec92d922c64b0c95f92db0ef245c411d471d886e28cc5068a17073a288c2f884a9086e28cc8e78a368dc73ee48e545b983e245f221bc5b9086e3a8437193a314711b8e2dc8ea113fe17f421b857d0c3e4aa40f286790ff21ffc3c7871d0da24374110863b0412406a2dcc5b914721b8c3438a368dc744043368a228b7316e450684370afa19f45118627142e12a451b868723161b8c4e2917f0fe20e4c214872d266616a2371ca23095215f4310933d0b4916e637185b90bfa27fa371c6e313fe16e62be85b910a210dc15689ed0cd20aa44e28621089a3e6c2d292a923de0e4c0f28a17199a1e5c3c8873d1dd228a479fc6890f853ba628384b9123a4e6c3324ccd8072130c514850712391b8e21b8a0d07aa120424e8ccd23021b8a4d6c6210b4d1b8e1ea849d141a120421b86390c4e1b8c33ec6b70cfa1d4a371c3d509b63cfa21bc6690bbe18042ff89ff147210dc33c87f90ffe1e3c3d086d1135a129c37182a9055a43744e289ed141a3e6c24086390c4e408c28884eb14520f142008a368dc717fc51c85df0c0219e43ff86d113fe1b8c506880389021902371c9ad094e) (ReplayFast.packedGroup 6 0xbaa1a8c2ab06a24dac31d4dc78c8600ca6e0c66d0cd630926d8c0f301de29ea6d7cb03090a2b826cac06908e645620e2c495038936360c993809b13064c7f14d858586453a2e0c3bf0b81360e36083192231257e4af8dc49ae71ee41724d6d8c46127a671c05519c5092e12590770599357e31085aa9aaf189c8f54d3b89520e7425e4d358d12455a699c623239134c63dc92969a3b0a848af4d0381fa351267ec31906e533b63498ec699d30644a0e42678896188c7d2850508a505de133817699c707444c34ce1893e338425186231f3109ce22c83d704e5338624f8509094531fe0648c7e82eb08fc913823a8217042c7ca8174998717443324cbda44e05741874cb5805208fa645c295015e0aec23d920098ff0a548074287850e5032638c2950c652d261eb90a0950345c411f49b18ba622b24c8c0c520d1038607093fa930f0e1c8a5498388e6406a4bcd11b05ed25c618d807902e5257e6dd83d71ba52406343890092b737dc6f0492596fe03d45314919923203bc0798a44923326fc07a899c9227141ca0349018d121a2c5a448f58a1a112246ecde31ce1236646c8e79084e37a246cc4290846379a21dcc6d087631c2466c4792846174c01683d2918f135c65e48b3808e0eda21dc0410cd20e0c21d48ad88f20f4a44dd17922ee09da44bc66705de31aa447c9b101e62a02435ccf119c6086c66f4865a7aa36b2422d2511aa520ae0ea81fe8f5f08646b447779a7e1a9610c8d408b6b33fc2da8d108b9f039409745b5843633ea267ce110b6a133c6ac85b59c22087410c8d6c899f086c6aa4439834a10e429b43e5876a00b44b843c38d0e20721ddc68b0d0e2372186c4850a790ae6034806700ca0c2c18786a10cc613fa123c0f51f8d041e0838dea839f142c83e40018bf600020c1c2ef05c9000604e80930046060c0008983039e25bc26b82b9048e06f42838319277d091e42f894700c601941868169048e0684446430d8046004c07f42b990be260c4a3809d0126008c009890b0386069407f824780c601940b48e4d01e222320e7c001039e22348d48001039e091c471868905720c3415183bb11761fc439681eb24cd0eee00086890bbe47942f88991237615f43109220861b00040e7888d013a024c0c181c30632091c47182c10d12018c033830d1e7209bc97481e501d642ba186c0010026009445d81fd0eed0ae6000899a848f223418a85b0839f000442f81831306068404e8093026e06f40e7813710be008c009806501f203bc71941cf90be260c0d0809d012604dc0de81cf09be0284011801309c203e4077852f1c9d073e09b806900c6008c00980651d4603e4703413b88024dfc1e24101804e008c25d40018002028401383d30142009c00083cb0bbe478c0808183013a024c0e18013004603fc031806502d2211409d81cf0582233446391db106504ee031806502d21a2c6458c7f191e04ec43541cf813a024c0e1806300ca004c01180ff02d221147e341c1a25e3f62080c10109be000401380230382173c25d92a28383027405081830202137c29792b08203060c12381cf100e0274049806900c6008c0098065111e228496c88b3038204044328897034603d46ef8e490c2a37ba0e7c2470002060c050809d012601a40318023002601942ef926b07d2438c0e180ff089605a442282b9111e228444d889712b6219424281ce857301a4033806511aa3e8418f86ab0cc60afc28088f512c64e2442642478482000404f80930bbe0ae42d882410142004c012869f0d2a1a0487191dd040a1dda122c247048a395a0c1c0010142009c0c183cb277a0f4a10fc3110619060e2da85af00020eec034806700ca087c1a491412372238c44683c31176266c2448e3524020cd41f286a50c4e174c4b7851112be24ac3d781171c7a12c47568eb71d5643743d181830c8a1e6c26743c3843e00048dc888d00ce450447180a100d2009c03284891c6a4804313896f0a220f2c4af899b022e12c41138ead09ca3fbc9d487a51256187c3e893991321087e1e1831f1336242c04f809300d2019c11688e31056087c45643e5800201a403185090c46432c7c083e50d4920ae71a896f045a238c1e1831f133620ac3d786a49057500445d43c3800216d44cd80a1004e019c032929711c61ae471a83c112de0f2c4af851109620f0c415840112563a8469d482b9216027c049806900ce20ac456c8bb05720aac1138ef290571a1c4159157128d20ae034806705e6045c65a888d1ece0c6c2858f7b12550f0e4af8e3512de12c435c806900ca0f0c3d78eb71986045c7b3888d125620563118f6c8787242c04f809300ce22ec15c83c28f5f4ea4200862312551a962fe891a8b6b0004050802707a5087e345806300ce1c748dd82a303ca09ba104d2670e563ee4809401b8a2212c427240038d16068c95d40018002009404f82150412006c05080630046004c03285df0c6647942da86bd121a1a0407f87af000615640b4821f0d491ebe2fe89128b6b177c8f180a1013e18cc0128215013a024c03180230026019c2da85b31e7214340e081fd02021ddc3d788ac8b67187c2d945b5804a027c10a80a101261284001890112f2249415684851b2d000e00188151b0116ce48c83a7286516c6161830c8007019c2da80691c06018c03285b30b62000c75445b58b6a)) (q (ReplayFast.packedGroup 6 0x43722bbcf69026915d606484a28ae7408411144c1a22a2242245c39d1c7e37ba0f7c0850c46444a0f4c1f124b2178c89d40bb86362a4454284a90ae629bc05d86450cde2aa40f78aa70afa07a20f7ca850bde0e6c2c587cd0f2a470c26041e986362a4454284a90626294c345917f24fa46ea05dc31b15222a14254831314a61a2c99e831b0626294c34582c115222a14254831714c602ec443857314de222c55181e9154e122c2698d5f04c249ea05dc31b15222a142b98a6f017629e4254831314a60b043458889111a1a7c0f78575063e0f0428885290a4e15dc55491d9077e195c5538eb10ad60e4c98445778d2a43449da8ea7015d15d618d8a85152212a41898a530d1615d48bf831b0ae629bc18b8a63150a0c4c52982c107260e6c553857d1abe0ab40f290868aeb0c6c5428573152212a41898a5305821a2c34f8aa923b22a9c98083932612122e2b58f6283df0c6c2b98a6f062e298c542831314a60b04443888b0d2a15d455585770af20ab42fe862d0eae1d6c39a87410da207bc80b863b0c8203b4315845d0c26122c7f4910f02fe0bd2316c34d063e148c358457586362a44542857314de0c5c53184a90626294c160868b0d961d543f182ad0bfa49dc320819b08fa50ea2b9c31b017629e41898a530d162a442b9866f15523a8499c457386362a4454284a90626294c160868b0ae62a9c96e8f628ae70c6c5488a8509520c4c52982c10d163d8c18d80bb14f23a845548571155502ee18d8a91150a12a41898a5305821a2c443888b062e298c8f48aa90cde1a343f88f630ebe1cf436885730aea0ab493b85e903de18ec7b886411f8e02ec316845d06464caa8f4c31b150a2a441898a530d161fcc3ca932d14de47a499cd2d5154d47a6189831b14a61a2c34f91e9256d380e0f885f11c054cce29183c0a5eb0d1486852e99bb61772973c66f23b14b7618d856f15554b562f88e3c9d4f01f46efc6a10d3e377a705c4850c8137fe7538e0b027237fa94cc56b25314ade30092a89fa71edc3ab81a5256e3f4a95dc57d1abd4ade41c8536a5330e4c6af527d872607946af525580c609ba928c21522f20a441375247804603e28e2d1c50ead3eee07a8fbaa48311349a15239822e4eac80b523582ee3ca28abc13d22ad48966d880f51429488605f81baa43f491c43a521981ea46f476351c3a43203bc8e15219943e03d44da51fd8d1600ca173c66105cd47ae16091e583e24e528e4c661058e4d0a7ddcfbb1d8d2e6e51b8a4f01e6267a51bc0f501de274a4f9c9f317362a840cf8a36a2d7486427c51678cba198c5404ba78d122e9c65d515f8cc2175c17086aea1cb121c2408bec9dfb031c77e4413882643928acc31925a942b60c690ac9f2700a47c94cef863233ba871c65f21c5264e30f89929c6f02a471b515782fe50b240cc06510313d5e22f929896931b047ab445988b22d22854c0c92151416e28192e695b3018c82d41d783ae2b62067c139019d3f862848fe098b71af462d4df98d7237e256ec05b15b904d60c78134a2970d04a20470f8d121c3a897c3152829446616393fca20f0c5ca1b4f93802a3e4a871c4b7259d38de19b8e369033064c40c50dd8a0a5022857c31125b9428629692409fc31b0490f4d8d89ea36327eac0431fa908e618180970132505c11c80d912e12986284861f092a0e9c22449f393e606840d28a6093e7441c4f944a5894a3f82316c2a50c5a18ea222c1a30889401e2b68d3b0bc2401c6f7427b84f64b62842c1a5069d4206156843884f7188c13d50779016121c3db919f210214d2834c6631b1613cc3c350618b12182282ec6bb0622512a1b7c6bb06dd407e10a91770b02169a80dd01f1e9d3ff60e98e4687f30fec7fe83f883c708440f1500f85da360a7f7c4732116107a7d2c33519f93e562b5858a9f23142483e4e09a5860b0c19f8e08846708cc3394f7b895621d42728f6d81d64e82078c0f10da53d9e1c991dc9eaf142c91c47938c4625523b9c66924f90f7e2f3932d072e1e4c3b983de9dfb11bc68e4eefa00e162a76fc3450d5d3b762ff91e2898703d42614ec781ea051275bc5050c3e104c1d284509d5701c47ab82529d53161411f4ea384f209bc1898e469d0303140e142d185820b4273cc1f1244a153a173c2e505ce0a747714e718b3a182a1b7c36f0d61076e0ed93f09caf0cbc1b78d8a9c9f068c8304e3d83e238463f8868d0f961cf47084e3383ea45ea708d25f0b19381e07780f314ad380e16092b69bf3149c6fbc62f0d5936de1d38ee486df1aec1b8836f1dc21aba1c1c473070535766dc84251b6d0116022908b076900d601a80371ab9376e1c583ca911f223c07a80ef143536062298505083e112a6a0c0ab22d51db60b7803d02d912be021803f02e112b611392f683ef1f0c325858a83d3121c1cd85ef23fa1db47c8917f04ae44cc3db897b03d207dc25684af034e06741528fe886d30364098417786d205da292c525122534fe69f8d43042e35026bec4850c711ebe7df907c87230e4420e46a59bba1ebc6c045339bb61a9469f8d650a663582352c6a5043235f42998d789bb737546a985331bb537be1ce858a9bd715f430093389bd3067c0778d149bcf0c6c0b64de58bf6371a6f1d3930c753786311826f04f21a841898ff9089d377e229844f07070e0c20f4dcb82ba) (ReplayFast.packedGroup 6 0x2f1441086b107821ad43488bd309a6189c66785150de23e24663805101d6219a028c5890c9a32647a787f90ffe1e3c36884bd072600ec1bc85a500a2177c3b48d7d0ec91bc634386c90de2468c53640538d0e2f845dc86d316ce209c3648bdd1d4a179440080530f7a03ac3ea85110a462f4ca1c853714da066c92d47d58d0e2f845ee85e510420f04269860f19a517e63438be10d92190c5ec85f90ce6014c3fc80eb22562eac95e80f515a61f5453648a389e24a7a444cbbb27722f6a43fc315224921be0d1830c90cf1a1c49d8be090c3002c2918e351122216e291914890ab0e745ae4853897e3f3ca1c48278d12209a424c5492561208619f86c88da71a1c34486d31042148c5e648278d0e2f32410c00b0da61a1c41385110d920cbc35d8e570d5e189c41082ed17c1208636483110c86208487e8232904f1a1c2ef85fb27462f82410c68717a6406c5e246d39b161b22366c52324011b2634586871649116600586c9222208dc75342b3a84205ca07cc30302650296263845881470314460409581924162044c0e1021d015e6ae8ce68017002c947805680ab15c464d40538c861934369401f8d820c647ff400b8016245200ec0f30d99004610b8c648017002c05280950022007c159808900a60adc0fe801d104e0aa40f58d58803b0acc0448053003a0154079894280ab007441080eb00aa007c00881fd014a025415b84cf0bbe015c3608319036e33f40b6831f065604544998fc105ed007600f801103fa029404a82b7003a028c07f805500ae06dc69f83190d820254008942719f205b4424808b1146187c4a640a3803e00440fe801d10c203e40f58cf88113015c051801d1f7e142c7d3888910ce20842fd91c680a7015c02a805301123e6432e833505d521260298c5d0eef044462c408980ae0acc00e80110c420224134877701fe509a3bbc8890b7221fa044c0570d821ddc04481b71f49022602a862300ae028c04a801d00220224137929d19e51dde02b83170022007c86a927e85671ddc15988491152215442985b910b521561598777109203bc0088057003a04dc07c809510de2154044862318b23e6242ac057003a04dc051805500a6215409782c306560baa42ac01100ae007409b80f919aa029400f8fa7047e2154137486f80ae0c5c09b80a3012a0074008869d10dd22a6008801d026e03e402b83170146025433486211f322084437cfbf0a12022413c8cd510ab0d9443748498022015c00e82b30146007c0f290d5040618847cc8fbf1f4e20d446f91a31185211e2fd8032906b1a2c8dd4777a45e015a159c137003a004400f81fd01f20acc4108cf88567004402a80a5012a0adc00f81fd099e07ac45188b70c0222a4457866b2535029e268868480af20d402b902f249e49ec0534057803e004402b8055012a029415981fd099d0e363bb8d5280af015405280950576015c41a80a700a60ab41c682ef108e21149328d16908f028c04a853b838623940dd438d80aa029404a82bb2466133a02bc90325fe015c18f853b071a243229dd3370a750e3641a92ff071a240c02b831f10a6029c2ef867b0c062154156856d0d5e189c31d87e50f8e153a02bc00b108e029c02b80531092493c15693f490934bfc48184d11bae029c156852325be21221c6c00b106a4bfc1c6936d05dd0e3641a838d25fd1ba618a86e891e71794479490385de20d247ec609099d23ce33588f291f30e4c7d648f78f8e1cd492f854e91e718a411948ef86360214474c62304f1239618d862127d122f60f8856d274e163241ac0a7014a025415d86cb855a36422f6c6290c71029e053890711de19b494d8902814f23bc47280a70a7613449b688f9277a23f433785ed0a4623cc34484b10ada153c3e286cb058222f22f6c8e50a7613449b68011003e080c93a8d64814f02942f689070a224ac405388350c6522f692288bc906b23942f68907277a002a2f6c8e5106a23f42f688e90c0223e448188ef24ea3d6a474c83511fa17b402b805327e623ba2f6c05700aa177c2f6923711f120d641a8629120520d62d788f70a22452433585e50ce61fe43c788ef106a028c04a81c30ce2014c47484d71fb2504474d40dfa19a037c0c7929c9caf0c4419792f11cad44ee14c9166a22b45e42ab434da6c20d32767cec90cfe3b3a881c3a7266135468b482cf0c9e19546a850dd81ce4c5286dc58103a2169a1dcc3b9278d4366006850d0d3e114a2fcc5f921b23142784c5030975386e7848e23017a386a784c0b5016e3c221b3c5f106cd429e0388cd4a10f0ed41d8861f2551417e013806309763ce427e4dfb80b601846fd504b86260c1a3b2c765073d042e263810a8f17115c212848d0f1601da810c4b116e93da653c852e9eb719b47ad4f638d724342758c6651d4f12e425b802e838b188c0e24a798d721aba539ca79103a29ca741d0b1015a15d271fc4850c7a189c9588def8a221bd2670c569031a157a09dc5710c5204ea448c6b90782158c77e855e8fc7412c82f85aa8f9b00fc101475581ea46ca22cc45921b6431228ec0670a39060602e81808b9f064418085ce8caf0324853846f19c2418a316c0970156128a315cea522064bda309d03f05d5013e026804f1d0518363069234848b091466a45e38d5e3b8435845778aee05a22c5c16902e6141ca0b45798742))) (q (q (ReplayFast.packedGroup 6 0x297652e89af034a2a72558cfad15614e8e30f85a6a7432404019539781e200ca2e7c6630b9e25d29cac39b073228225dcc4d71e510d0e1a1834117714e4e1a18e190d6140868108b7281e317ec34586430c9a1a1c5288b3701e2277a642c68b0d0e2adc6428a5100e22caa9c4c32f1e3d4e160db850b284e036476c50dd8d3a19949f390dc8da70e4c369537f862a05ca744c5231bf21ae48a486311d110af613182bca6d716ec1f58b48a6d318c42eb46b38d660dca0cac197032a1ac2844d0890a5d46662b89198a62f30648d18aa4a36312ac8d8519b813206f2217d317085d45ae281916a9f0b466c13845cf8a46173c1e04f5b86221b0419790af1eb6362c35781931f094d9e0618274a6c74fe46d3534d8cd2187c7c84647a69a191a9b0c0fd19a94d3632684bc956f1a2c3438ab6a2d7197c291916b10b54d0e18d8772a67322b484b86aca66f0e94998529da2f24a72995c07d089d4c7e8758fe503fa12ec7c553098c26480297fcce703720c5c1b952f781c60b92977c03f008605ca975c57d246e0e0496752e99e3e4ba43574b198d161a1c58c52e9853e0baa7d8c50b0d823ec2917c691245d4b7e3108f98a5bb03749f552c9805a4b22752c6211d494b2601580191fca188493f529f8132438294ec215052209c2948c2b501954a3e1ed8d0aa4ff00042ef8bd912d2169251aca5f033e068c51a519ba33609d20eac66103aa169a93ed2bf02ba47a293dcfb727cd49d61a385290d6149b607a8994a4cb140c351525f805a0064100524f802a022a5a9c68b16a549163b6808b1db149060d683709b970b0c1958dcaa47f19c426d4dcb9f4e45047028dcaa46b0ea46c05233868a02ba19dc33b067a02ba6b9c2c30aae35cc65e522f8d3a15a22edc3c90bb548763dc8460a42f11ac6ed51ff833202ba8f7d20108f612228f4c6b905860cfc8b182eb0a521ee4087830f005248aa430c50310c1224635c8890a3b314a424944158a4213e482d85bb082a11a28e4c2c3062a4b0c19f91c78f720baa8ddc2110bb145a623d8e38a2a318c431780aea28708dc6645135997e44025a9c68716a536ce25480f51b6544be151831f21d908c62868230a25712ac9d69016a24b14242b45109863643f6042850d02dd43b636081b719f91b4e28686d2a1d309d47c587cca1af0b0c0cb8193197a0baa791ce0505d53c8619783112402122451991409e3f3944357489191221ab278ec2ad1bd13c6e34a86ae9c4b3c847128f2b1e4e3a2c0528f1e9c47026c05581ba9c4306cc0d68f7d001604a44534e1f8ada39e2675c0cb06712636711898d084a108c70f498d9e3610a4710405780ae2634211842919d5388e7118f23084e3c72866c6af052a0dca861d4171fc614a41e042b3856605c2839c6b125de1aba836cfe31db1419618a82c3067e4eec93693a4a0b3450c7e55035998a22ba0c1c2c3067e4b0c3dc8182a05f202c7e9501b844e18a497b906b26693d8e1a28f629fff22449584ff59ec2081c35a46c986361b227f8d07304e106263dc81889fab197c33192e882170614066810a9c573a240d780af018638aa4f6c32f0ea20bb44f64fcf81ea48727e0c0511f8d3e6e19786bb1b164d8c3574f858ef204c41658fb49eb7148c6c548af8a1622ba77ec0c10119147618f8f708017002c28e4eb180163ac2753c00b1d4d395e0058e569123002c4484ee180163f522f1c00b0bc53a9600592409d37002c8e449ed801627b2749c00b1df90dbe005836e9b2b002c6ca4e898016485a71fc00b1fe9261e005898698ff002c63f4c8b8016322a68ec00b1a3938e6005923e9c3b002c98f4dd7801650124b4c00b12d135960058f849abb002c71c4d3f80163fc2679c00b25d5339e005944c8673002c19c4ccf80163b82664c00b225d331e0058e1c998b002c9da4c9b80164fda5eec00b27b1123e005848e97b7002c8844bd9801647ba5e9c00b23fd2f3600591509773002c81a47e180161f825dac00b21d906be00581ae964b002c8744ad380164192536c00b20d902be00580ae8927002c249402f801600ba4a6c1150981230e4618e92928714448b1493b822a24ce18992c2922b068c93b4907913248b2481c19f06a5237e1ce89f691873a5433f8e889183068c9cf48b783ea1d52457c00b0d724f22454c52312ea4f4427e47b18ada19bc3d848a3855a1c72433c4850fe9214e86184fc8a2b14543ea4827a5f210623eac7d5176920861568e3e8fab01445e091db14011da63118f9a8463002c042913d0f764f8411881708c8f45fc32391008ecb002c6fc8e388de3188c86b4299847e391c14c86ae8da70c6c04293e102e20ff496446c98c46021413b45f98be20e74200881326d244d228ac05125a90dfe18b837680a7030c24f4051904e014441090c70a464e1c3a9837f00a618cc23fc5ff2745014e343882700a2431c2918bd30a221d4c5dc86d316ce1b2414d805314da0c54094830a86ff1a1c5ec8bb90da62d9c02886b70cce209c3648821218e14442918bd300a629b413d8bab075e1274948837e88bf0c54926440d8fca4cd21bfc4851989014e32680f510a501463438be11772209c36485f90cd2014c2d7857d178a0144288852309a60dfc326864308fd0dfe1bf88a319910dfe343868906fe34f422f840c80a3209c3438bb90bf2014c2be85af17c2) (ReplayFast.packedGroup 6 0x23466e88a8e913712a446844c981fa1a1c50e8c98883317ec06f86430c9e1a1c33987f91fb61cd49698a4a81bf19d4336866b151a1324602408b81be226c18c8b2b0afa51343008deb256e26b434e92d90116081c0f191cd074619a464d90dd17b1022e34e83a30afa0c6433491cd1bae326c96e90dd2692022c5ec841904220baa595c3351656383c883c2af1dfb1aec78f4e0f91362cac310831904e219c4876917909ae35ea595c3351c1e226c2fd90ed11f74b6433c87f911f62cac88042e78cbe0b9a450d20123de5074297489b81be226c2be8601135a516244dc48923de18cc14d9141272d037e06f88a10ce2226c2fd8e6f8cf21fe433884dd18ee202a44dc6bb0a1606dc73747e3a49e41b2078c1b70a160c6492240df9142037c2be80f10c420c5c15882af1abe438413b8067262208fc244920119160b0c70c40f1914212243139457054617ec07891968b534f9c3f140df914219c42d48621062e0abca2a860f04ee226c4d681e10cc20cac06f8fa69cdf13647374e0f8d760cd42448c85852a39422d4c8a10b523bf42fd86710c1e321401945a9914219c48a092e1262216042d448a18cd251442be910706322284310827104f2357c03f931107620e141c09153052e391c2ee48a1a8a2441c33886bb066a122490091ef066e43b467e91590a22137496c819b035a002c5da80af1c1e0eec8e988a0a20f51442be866928b2188418b827104f2357c02093110762441c1c29152a8b3515c9cb41e3858a078aa2bc2c3065645047d3815d01bf037c17554558c1e42f4020942aa7c7183c4d642e9a7c640fc174545385522462a28c5fb0ce2183c6ec506d836e142c9c2906ca89f0cd41b7520587560e8c66443ed87da0fbc2af4875a6263db443a4dd181ea48146e88672899303d4264544d8c024c827cbc6bb065e0dcc7cb8ccd1769512e29480aea8831a8413c543d832602baa1cc60109a5083e8bc820f1fe14a7e7919226a20f441c94f823e96932d241f885baa67f45e499f4dd989b237622d4c60f0b5150de9708357060d50b628184fa883302243dc903f0156106427e504780f2411a85cd1a1217250a60b283f50a29508685884f71a65483e04e8093013e028490784ce88a7123c229539b8c4e38729b1c06700c6024c04f939a9feb3d8411e82071fea02a49b1541d81520d1c78f53978bf64e5a919c3472465506e2a28cc5068a0f02a0ac347021a0baa9f9d3f305d5477e51884011421096612c90ec9c4b477c7125359855a4d622edc62f0bb53b961d28ee4895f12bc98a54118bd2312aa06c5f118350af601f82bca2e345c414c43378d760cdc868535985522b22727c5f116a92d3e1568e4e96571a2c3438ab7169e4d6459554098d121a2c5595407855208ca675c6bb19d60dca0f7c50d03dd5016344868b13ad4ff66628f80a7f718a48c653f9a38211428b6c2a322d92fe647f863291132fe444453f788021c3a9fac2e527e740fc35853e58d161a1c5ac53df9ec2081c35750f589ba504a6a1c18b0d61345e099819103261ac2489c52d1225283668b8d4293ef28344fb4e55848a39520a9c38702a50fde1fb93df0a2929d61cb839b14e9291e0d28a46974f4ccc8ca852310b6140c1a290f510a52d0e24e86890d162e9c5a14a47833e291a9e8d3d127ca069455153e593ea4f4453153d997c22eb42008bcea7ab149405753c18dba27d2488d3c11369237e4888d10856727e446f8a0081170acc04580971fc5353e60f8d4f16713d0e26e8fa297f33d0c60d839707362fe27a1c39907362f9a4ffcf4313fd4f460d0819f17394f0651c81a313e94a5651a89f0932b4a544ca53778d121a2c5a551578d121a2c5a24ff789524dda782d1571a5d0a2e7fb8fa285070a2c1418f04a2af4f041da4e6f8ad2158c064846d093d38b6038825291bb3c6475d8f031e5e39f48ab8e2c91b3236446e8e6ea4e333e410b8cfa9b7700ac1da4d2f9b76374c1ee8dd893ff2eb42428bd49223244469746b386721aca4fbc9f7090a27fa506c487090228321d9c047076535ee6bd92711ac54f262e98f0ea78f0ebc4af43e58b420f929e0c3811f4506f604c80a903791d8e12a8762a6c702b47b443b987723902860c0c9218136b69b18daca77f425478792b09153140c4544d4f844e2bb23f6c7ed0c81122e2f0856d091534a66a98d291a9d4ee62838772a46348c43394ce199c248828c9d1950a062bac291885b10a611d420c88a9005604ba575c33f2665292e52580f515d507de3fc87fb0f8e07da4bdc06700c6464a140c50320f906a62428d7d061a1bd4320897b050205ec0d446d381d61b4a9dac06700c609da42ac39910a94eb62be8eb0a757391c17f86aea75302640ba5021a7824082772c61f254e3b9299bcbd91abd4bc696c8b32958b0684562527585522b02051c8ef01461b22855c277215609e28ebd2111c8534866908e0713cd44863dd8cc71a65435e34380328bdb121c2f64b9780f202ba52ec175061d229652e9121114a2e5a744ce351d110cf619e90d688b3475c22c4bdba2762f6a07cc19101f121fe283887e8827141420950ad818e42b27c9c02b1f25465635c9274a27715fc99b4dfb80ba37ea17fc2ff227528ce1818a32a31b1a1c8c6514b8152452a80fc291203d3876343919499e7235470e4a9da5e233ca02ac66f00a9)) (q (ReplayFast.packedGroup 6 0x2f5a8dbc6c11ea53bde0f288349de33d649aa81e5236d3a1677b8e85098e3bc27a9c6691ea5439e4e5822713c1021e22590e720ea05b40434f0f8b923c3a180c301229d519699d8f8aa8c70aa415689b88317062c0c690c6a8c30ab4a2fc2a9157d50fe1c59338944727a4511542d84ca0ad20b1c54902c650b290bcddb242e50fa93ac2ad24e941560569054a8bb4704234545b938626f420089c8830f05cc0c38170a8b33a04054902c9b7700546dd4417a382105a7a9c61f1ea50a4e1498752a8ab283446f85b5108a086c0888d1aa8a3425478786ac9fbf03247ef544f88de4ac2a21c33505d248028e5d1cb13951b9e23d86e68d0717fc341543f88ee1592a0dc23703c52fe65fc92b0a82b14444335409a8164fc43a953f5a2f2502c1834bdb889a00bc0fd8bdaa7ab18148f153b98c4216040fc85aa941f11e45074187830e3a029cac66727294bde97b8664a75729243dd53958d6e2052669ccd30ce94d4635e8682a62f2184889943aa3332cb45fd8ae117fa0b048cc408d811a272a853cbdf186630749968bfa811b284407e91c3011a429c4da53098d12144c43352ff8c524d521b6c6bb25120db2970c57123194a761088ea6a5130c64a2745ed8bce17b292ac6d126b52a260cf8a88a0f7143483d524f842a4cec7715245874a0eb464d4cc7998e113a7f5caab01ea307a7f3cc1d01ea2aa274ecaed01ea2932198c3311fd5397e8bf86511d391b9603e80ca8b8f0c5ca274577a0863f9c8b782e50152043a124c5c70dc9091666a82450492397a06bc0d70aed466e01482c527e90db6244833523de507478f8c7123360db2920ca1f182e06845424fb781123edc0875225a3de14bc900433386320ccc92052038d161a1c4ef48518cce197c3318850a38f0ebc0b247b385860c4c96d833f1e3d17b63d985ec9ddf192c3268051251217bc77747b38f6601528bdc33f1ae545a6311826514ed454e033806304e9445675482970bb1444e8ca941aa1e3197440a50e181060ea40e250dd87360e645b550d78026009c1da9432a0b71424a18905b015d433e19f8556a0bf0cac2ab4fe180ce4952524c0850636143489e8f9502dd0206286808114913f6e295943e9f3f43c47f147819b2a1e027cbc6bb06320cbc9dd92db1b1645a43574df78a5637da7cac0d927d53c1626e8f049e33344c7704eeda1164fac889476587de0fc43dd46b39db63bb410b8f18892346e40db86c1063216ec7f0876509221aca689c02d1a253db680b8f6d05ed06a640087bd0ffe1b443fc8775221606a2794c441283d1f8e07887e31fc53c860e982989d3707fc0194e6f88920e4c7ca4e53901645ec0fa9408980708d40574a8b805604c253bc5b9011617ec53b866d0cea1a1c98b4a77811616e454591a318050bf618f82fc94e729dc3438a72941f43841f94a01941e28641cb8a0085674e54159490781e6241a710c6b92885077e0ef93aa84630c6c1184e0f858e50520f1c58503c537ae032905e9b8f11ec7104d578d124d4264bc09325fd28d61a48a3497cb0cd49844b539e423e9a5a6c13724490eee1628e9a847308e407c4033806617ec24486790ffe1b446ab40338d760cd42fd803323de4804244831919fa45640d6800b257e2d3419b83bb015d2d3604585fb00660cd435d9159091233f40d691ef0ce2182490780af16530a7c2674a339986292a019c5b90912189c519808b00662cac6e386730cea1ffc34586d1169a35f45944b2ba3de48042448335062e1aec403914105863e9c19e8ce7046a1de47cb8e5104f21a5c8d08cc3099d00ce90091ef09120cd435d919526662cac8ab80329657201c8a092ff001528ce2dc8a3295bf0cd49998dca9467022c5f284891466022c3138b530c862cac3f888350da22c040f58d7d15bd2d4e0458b530ce928ce90084890ce20c448a08fa7146603f490884d7192d32fe1548eaa97cb022c8c98bb99882211a595cab511f70aa48cb48d1873a394a20ad1b90a1610549ea4259865609648a0486f8c921f9439a92d2841f0a841b940df86324932045c0df0afa1bd46af83930bf6022c10747af86364ee2045c0df0afa1bd46af8621256e3eac04585fb0cd20b0c189836b008209dc13c82350576025c96187af1cdd1bd6338808b05de17ec06f86f5256e1a7c956944d0726083a37ac5fb0ce2022c17784d9197e00ca171c315257d083e3238be481bf037c47d831b0c42022c3388bb90dea357c10786610b020bbc6f582e28deb19c4045886f0bf61bd44688b2a9bd70d14a07827704e201e415d4be5883200ca5dcc8fb011619c417783c296570bbc5dc48fb90de037c2fd88fa95433e7c005486f8d7246542fd866910de4e8404586b90cd246542fd886f2666294418f819b127a2c640194a838d721ab4867920294a3216c999943b068a433a525c2c3238e0c22468c3ef05de36a2107c20f25391e2e05b878a8deb022c2fd867109b21bd2437c2c3067e1abc974921d01110eee1dd80328deb183c1778f2887870c4c19f9115257d037e04585fb0786037c3218687260a19cc5418be516fa464c4008c150f7a21ba20cc68b0d0e2cda1e1c4190bf60f0c0198dd10d161a1c52843c386260cfc95f82351e3e1ae446883c30cf220043de87ff0da237445508a770dea35f42888627209d234686b88d08c8f19e43fc878f0c8d) (q (ReplayFast.packedGroup 6 0x147628686690ed10d8e69993e1074e128a0e2cbbf174244ec5ab851d15521ba460e81c51896068c49d92188503068c3af870b06a645b46c341c58dd207143108669183a44ec5ab83131f220a045fd8c450d1220246298fc312764c4a0e2c51d155230743748bbf1742313c40b8fe7237a35441c9839b06c62f7c0e2806b0296067c51f481798a614745df8ba11552312c0d18c1d0dd244ec5ab8687230a486418f811524511ba6583851d155230747f386e903d61d52374c64d0c9e46ba28ed13b16ae4b6428e8c4f177e44ec5ab8ba1132e1ba443f8c530ade1a1c1c99293242a205c0bb831f03ca0ea41d091430d9121fe6298c3318962fec24286e9072644ec43f8b568dd330cc625913b16ae25445fd86e9090a314c43fc68723ee47d40358401188a307443f80eb1aa125469f083fd18a61474627913b16ae20f411282e28dd314741b18c4e8a3b30cc6258bc117f61214374913b16ae4b6428e8237044a314c34389970f861e4489f8c450a0e04a44a88f931abe2f64853513f8d0e1fcc3c2840126fa4a6448b4bc18dd244ec5ab899717811ba65df8ba122762d5c96c82ad03ca14741128c530d0e3dc4405868d10120c7c3ab873d0f6a0d4c16982cd033603ac32986e9227a4f3c30c451d977e495462986871742147489f5255977e0ab45d0513fa2762d5c18a913e9867495493c8c4522762d5c18a86b9186612c49619163022a144427287a30f2230749168a3ea4f30c7c89d86e916ad49565df8ba10a1644ec5ab831524aa311409492790dba2c1c406819b0eda148c22c52798d0e314a92ac689177e3f445d05215901a3dc4346819b05461cf489e92d111dd47fe18f86b10d5e14443138fcd069618f2348c6930d220c6c03c921512e1461e15193448103188c24780812241459e2478d32a28f066c9cf4bbf977e2d5c89dc2c1183a28fc8d68c32a10f07ac41a505f83d6461a82dc687231a194c7e34bbfa2820cac8bc8bbe9e533ca40ff45618b420eba2afc6bd0abe1424285856124d6431c3fe88ff1e1e0d647e985ff1c4618ca7e9d3c70a290a2e1458d2e9f932ec407a8a689ee707ac5704e9189a23ffa747c5230c46142435c865b0d3613ec42d86b103220a8482d8cc500fa21c4a1d80c504e91b4e2558f4f0ff21e3c3d08fd90da63eb272ac46d23fd03a632f866101d1354e748867f1d1d09161228e549a9b354c6a483db1a993d26009802707613b964b493308c1b134c30643558d821a841aa85649b3f31fc23d8564977f2efc82f4d0f83fe2c146584bbda6062ef2582c1f1160933268288d0e960b07ac5824bc78ce23b940454bc5a4f244025e1c3190cd21aec83d4bc1862a0cfc96192bf265e04949818bbd046e4b625dec61f12d24c1c6644baf8d1a3d2433a4b5f9f92405a58fc2bf20952b360038f7293f74154638490f81e63f4c3bdc7350f1e2ef200ec2ed2511000e3bd8b5f066a000c00e8b1f177e395a00ec00317861dec5af890f05da2f1c4fd866b003a2eba487c003178617a43bd8b5f0912189c48785c7159a4ffc92a8738977f0c442eb4bbd859e19549464a67854e51ba3f3d2c10c551dee5e28003178618a402885e927a5175e161933f1495000e028800325aa2f02206ce330819000e00186270bae177c2ff8bc710de2b343bd87e50fce1f5c3fd86770c8a2f1430b822514ce2c7c5d2c313257d299e3bd91890fc91dee00186270bae177c31d80030c4e175c2ef85ff178e21bc56682ad16be0c5c15186210b9618bc3189201066a1aec1b98a4b031a2ed458f877b106921bea03886f26b5175e2be8669000618bc53385d7174a0b0c19f8ddb261e17640ae8cbd257e0b8c34a877922c52e965668bc5163e254e154946e8baf15f431089ad0b4a07940fd89530bad299e2be8669121e44ec9989245075a4b3c6eb908719c61b9c07381e51266175a4a9c66905860daa3bfc6dd228e3d62373c57d22764cc41d692cf12a6421a2ebc835163d0e060f8918705fb1cac7dc877f25a6194c2a74003800612245af4003855a014428a857d0cfa51c45668bbd163e0bf41c085111306000c28e8a7880072f1c1568051177e000c533936510ce11f46998ba48703014428e86b485fb145433e8bc70bf60e0417e86b48703145433e8bc7261e459c2be8bbd163e0b0431085fb00a214441c082e114f22efc0018a671b3e219c0f286c917490e0628a867d0afa17742eb86e707960e0477b92a6a2cf14542be867d177a2c7c3108669044a0a5c2ee85d71f1251cc6ed83cb1faa0bfc0ef916707021ad434980a9254e3da40f284ff022a327aa39c5150afa0d2433e8bc7177a0a5c2ee862100a202b482a84771bf208fc35686b5177e074c34a831f230a09e4045808514cd2ef628a866906260b0c82792c30cca144408a84f3177a34d45d754718a2a15f43348bc5048251bc58f82c3209e3c6c332815d0dce3f52a37c1eb04113c6e95f833f1e3551b633e8514958f0ab41548ac6a0c337e48ca8f63015d1e760fd81f9005d1dae066879c8ecf0a7c77182d719850de61eb8378873f165c23243798db21d9c3b5837904e60e7c2d79060973317c44524a5f83e207ac5634a3594be28d40d08b98a8d717fc4d6546983d62ba29ccc06300d2113a88ec22724ce44749cc44918a461242a33c4a9268d185630a863c900717f44014bd78c3e) (ReplayFast.packedGroup 6 0x3d8443f823c896f12dc3dd887f116609ba0c2c5230d72458c5d340759c6a140c430828f0ab2216c29186b922c646545d38633036a11d427e8151029e322c28190790a46216c147863308ea218435c9163174e1344999807526a20b6c0c29395269a146e0ff84ce830b4efc0c291c70a2906169a181850b46133a0c2c16500ae2eac58e8953159501d628190790a46216c147863308ea13e4331919510c21ae48b18ba727ae043c22a84d1277e1b342ef867f2086386c14b916f04de01d4312859d0dc2263458e8acb16b62ea480d8baa80eb140c29184f90cc604dc26886670a62137c210934d089642646d58ce5006201d436a87610f56146c0c288c31eae3a1a60bd1c3182b4d647324c1383e2310a0c1c313030530460f88a3c980320d44ed4bfb9f5e1adc16b82db05be4ba25f2c33f05862f7c3a9921d05d52f7e951833f05860d740718a6497b71aec92546818bfe1a025e0c68d22661d7c23e835303362af25dfc68910152ecea21919b27e12dde28487928dcf4654958875310b6149c1a2833f17b9169e177917a820324347d786670afa19f408086e70b4e4c849758fab05ae054a2d3d0eb1fca12ec3b392ce8a8f15f495485a7263d040633e857d1ec624347d786b90d024654333946b0c42342497582db0ece431c080911f1306151c9fe4b338d72458c19f82c3045a4ba429386af1ca22b9e3dc809905360cea56cc0171d4529b60128013237e07f250bc0f51aa1284e2d9888f077e284a4cbd1df1481169e9b785a6926b086466f488385864a7a3f4d3c3000515fe2bf85aa8ed7284469589b48ddf0cb4921433b86764a5a0dcc1f115b106c60dc81b1066e37e405746c5a3864d82361c3dd1a0915ee33492de86fb0aa48c5400f80760df4362800f0d8615ec37783bf0ed61332081d05702051b262fd86788ceb143418d8085132e1b222dfc66b246216fa322c50920f109565368b7704aa2ccc3458fd10c8a1fa460946458cea0954599864515ce2efc608862108e207944418c148fd319d412a8b3314da2ddc35b831f0d5e189c15685e90f3b1fa43884255867e0954609864515ce0c4c1618a17060d09563228ae706260b0c5368bbf1822188433a8935261e3424238838503ca2ecc3ce825501ce3e825dfca6d0cea2ddc2a7c5f10a9d2ece5bb867517822ecc5df85ff1822153e15692d5274e192c2a74bbf855a19d465c92d5182219f43139196976719d435b86670c8a2b9c49a85df0be217f46088bb30c4207e40fd83bb0ee63a849d6850f20ca2efa5e0c67517820744a044bc196a22efe41a8b3296a30cfc5254a7d85da171a536c9350cea0bb432285c715cd285e60a8225046119d660a8687182e17ec33a866d1801191660a868714da305c346873d0bf6285c5bb86750c8a19242448627059a4634121919694db305450b8b7713da254c5994a17982a299c12092f114fa1a1c50b8a35833e4d723ddcb5114da28d48be87ba96a307c45364ad983d6271a536cac7056a0bbc6c84a358bf61eea386c5f1154d117622e870c8f774d640ff8b05056a0bbc76446a7973a31345818a6716a112461508347015d06be0d7828f8a46216c15083c0812b143435d83191786025466c80df1ed650cc7ed8913051e06cc0db80af066e18247de841189ae3342147c6bb012a1434a198411051e3dac7ed83190d661434a198fdf02071aec15b833921bd025635d86970c46124413d866309721a9c828905723062f946b28291012a2b640818a348d4f1aec18c86a70d670cd41b946a7892212e433183190a1a06cc0d691cd17ca1aec19a86af22a21a9a081d0d9020613dc225449189223ecc03d80990d760cd4900915909ea29b422544918a1a50c400e850d1fb6244ca1880af0d760ce48688491178618247de84110d5e0a7c63884d70d650a3e35d86c911de188c9f087bb19de3dbc14789131c7d10465e183190d7607fc042862327c23dbc878841112263e5c6738f2104e9132e35d84ca83b7133c0ed8d9d1bba08746b446a78d760a7c19a8e50839b026414a81cc880f4ecc203441f89be107a11ec303047a391c353831b002e00b43b983b68a8f14fc2a384408bcb17842f28a3c9743463c78c4b57942e068c4d34b078cce1adc13d4aa99fca43ac25d4a658c26431a354c5ff0d5128fe334907a946b4e0c59249fb9b2a2b4c699499782e2089484649518cfe3c4a490d2c50599070e0c581c290ff23bc7fe91f0902f07fc15a8ed08dd30ad40ff8ec88d53187c3338d091d4215f41d692450cca3ac486d90e28b673f3c4fc80ef14c9147635289fb099d0d8e51a9294860b2f340058f68846315c49fd40a3814644f418d90fd01b2019428e808504621b248f881fb03f21e7489090311d6e42c49528fe28463028c89e831b21fa036403280850cd208c43ce83a51d6e4f848e083051ebe453a118c0a3227a0c6c87e80d900ca14744778363260625a46af83a5005e08dc118436391de0a3c18d80a321fa1474334812928422a02118d0311fc5028e31080a30cd20c6c0e740a38a3a0214286831b0cd216cc08d836320f608c420f86e91242028c2268bdb1d4e049c9eb891302e21aa474081c301b64ea48f840a38f7614742d080a28dd3147428685b3215a4f5c37442318a3a18840158019074a4bf40e180a901fe08c21b1cd33018e0d8a374c79d0145)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12b62568a048b673dc441a868d054607943a48ef504e112b630b85b30959185e31285148b67186430b89bb055201442ef91e313c607ac53386dd1eb2273c3e1831f044a0b0c7dc830705a60c542d944ad8c2e26ec30c805126b61f943e390670faa12b45018edd0d5112b630b89bb26b61f943eb861900a212b44e789ed0d534d544f146178c3220ec53e86168c4b186431386290c49185e28a86170bbe278c156861900a217fc5018629232d185e4f182ad0c32199c3548a030bd215c4314863b0fca1f1c39a87d70c2e08946938de30faa0c7c36681e520260b3458f89ce8d9b18844d6851d0cbe407c0ed46a993c61b3431386a90c32014431084f91a1207941c986b713f21d5494089a30f5e27f2366d46d0c311aa63ea81f102d5189633e8a028c33281c2f2c5fb00a21fa22c7c7c703e2163a1ccd21107aa0e641cd82b301de29c22e7cbdd0dce172c8f445a3868a4ba22c8c50b268515de268936c8ae7196c7ea45678636411a25bc6c1096d148e9648d128a2f012486145038b0a46ea27cc57d28d50c060c8830089ef008c6f5435f86be50da229d43308a5131e0db8dc685cf196417344c585ae4cfa1f2c04707c912de04b8c96896b03d42558117247220e44bc44b389a21ff2234c0ef255d119e2ff9320820317fc080446396d20aac56a4455862a0c1a21ac7c31aa23ee41c9932305a5104e3e181eb1a490bf62328130851b0ab45e0422b9ba20952114c571236905fe35b87b2827b189c47d406f867e0b0c7da8567258501b620081171fba25e480b81790e721ccc39d87d11f861cfc3848f5109c6443c0a48651096612d4114822b00de01b427384671fd102d617e81f50556094c7c682d3027e4d7201dc1f50ade0b041139013193e164439c873300761cb43e8873f0de6499c30b8619211e02d409e8427051a118c0bf8ffa87db19a494142d186220cbc72b82c3051f4d0452542458ef24b5a11ec32b1105078e82a90a4835f15cc8094185855207ac2b992d282c709544ec814d1679053e73c864b25a905368d6864f23b504be2548d7e8217364433f8d9a814b07c4156822311ee1c6203ac0f504a901260c2814d0a461ae4358831f0d9a38d40b185fb262e066c49e8d2100ea1b340c2804910c202944ba84d91d421eec02486cd05de053a052c1630d9a148c35c80750bf619e43fc87350d620c7c0a68e35030a4c5c0cd893d232a37e442d8631176a418405291630a06214c2e7810b022a13dc0978871261e00a400a81af123e09ba0d7c205048a290c90c8abe82c706140a6810b009201d442d86270c62148c35c86b110c237e43668e35035e25d408a8191015e3314052943b03362ed48e1823d15d6058c18e8207005200547a9820503c6091455c8fbb15d908f657581850a4606bc35c807510b618c471a86b112ea06446fc814d0092470c05780a50b9e042c74791a1198616d20d7c04910c206bc11e84d9029f061425c80751c6a1254870943b2076053a11ec1af029a042c024807510b618c435c8df90d9a38d411e90a1015e029460b423d894e053402486cd030a148c35c86b1063e216c313831d1ea6078c8e193e5047a49b4576423da7ca0a3c11e81f524da306a147d26d167108f616082d10e661cfca0c8c1f1b6630d20f1ca5314c62aac5538a4d055607d488e41af80921b341774185a3260536024807510b618c44308e351d12061433185250299061603a8e351d122184889818500ea3a24085885b0c62148c35c86b11bf238d4454945d03221a6c715418580ea218429180491d12216c3188e350d721ac428184fd0322053624984d8821701d442d86311c6a465408584930299053e94e8434829b012426c8860821701d474480fc809301d46fc8e35021606bc07e807510b637e429186b90cce21842688e350c62465405780a50d62042c7498bb5035e173c8c986a922c6104c02486231b0242648778ad8809301d471a8df9021606bc29186b923261aa4281919522c6214c2e7885b0c622ed43588e930cce1b34103831d03fe078c8ae90b900923a9a085c07510c2042c2ff885b0b9619fc8ca8e350a0618c4a1d8cc51bf2148c05780a510a213e42348d1327d9042e03a85230d72216c31891951c6a50ec662916b10c2134428186670d623ebc16a82db242e1762052c0c5019250ea03aca511c6a148c35c850300ea02940da814d09fa0a3c3c081ae814b03f403ace3500ea06bc0c24075814a01d442d862710c2156429186b922c61b3428184751c4613f427c93d709b204540a7866307da112c17786090aee26349a186f52331029603a88610ab2216c29191951c6a140c0c281af036a115423a847909fa05440a78c8b0a06148c27c865b0d72493427e87b926660c7c8b186cd014a4d0c7a98207047a042c1778c14847b022c2fd85a305de3892085c6cd0a464f94066810b1a9e2dfc60382ab1d09042e07993c0819b272c0798aec814b218426c83d50a06148c27e87b90a62137c11e844b0c4a090405285fb17ee12dc0e288d901e61792052c10b014a39dc79b8f3b1c5200ec3c540a5819a33547188e7f014a39ea066c03b098e033474a8e970f1637ca066c0cd0989131e79e8e2f0f163d02262c4c71192131428b410b9e663cd47398e8d02163cc225bc5fb22b508f6281852309fa13e4999828f10b61ae48b186cd096e) (ReplayFast.packedGroup 6 0x23842ad87470e1211a44458923128911a60a488e10ab61d143e88469131e43dc4cc446986321aec334882482931aec188832f20d225740a4888b02524444489830b0d5e002c263905c8293017402d894501ea3f1449140df81be0904416814908d203f44f6805f146e0bb4a21872f1cc11d0e2e593f088d3037c416814900ba016c2ad87470e12248c23488428293052425fc9ed10d105262ad82c10e863ee496940df8286199c35d805901be052453e88628293017402d883b029212fc382483b81de03d442144bf8f223ee402c82cf0caa12fc53e889490733f64465483380b226044198a7d113d20ce416887d03d6017402d825501ea248c9048704905b199c35d8319104b050c92646398ce21eea29ac639276214d23fdc5890f751fa616987e1906a27840798b38880f004c92340b7a02e003a03bc0b7084a101c03b47cda1d209c23dfca9d15160c2a3d9d03d04f11eae9e291708f371a7410193b480df01bc357478ba7a224423c4c68d1f8e1cf416082d303d62ae205fd1ef24021aec334831719ce188413a8373017e2b323c0d21103da24622f1c1ad19f912ce64a86a2891b07443e6445d9a2622ca082cb010372068408243a98752424a22dccf1126a33721fcccfb043233e21e7c667287d0ea68e89096874320d4007438981fa40ac40a90ea854302648204283875e0ed402088e884fb3e8c1e78d2e83031194815417da5424d6a0b0c0f3113103563f085e2817b0c4c961833f257e458c0c98aa10d5d013e80b8162809b142424a83d508421ae4024853103ba035432e86610112013c35886ad18b6159418090a305aa0a847de86091d6a3c347458f271e56493c05e804d08b635bc246827d03021e22027c0d5092a1ae4293804f07f21824259816101320b5478f416181aa12542848527009e1ae489283f90c1212cc16b81dd009205840be844b089241d41f98bb503fe425c00c9269202a00146bd417d81aa142424a852703ba013c35c912507f2182425983a1075205f434f8c9b013e47347f68f1e82fb14249cc8c9a82c30e241c183f2809f149c2a480d509a21ae42848495057e19740ee866101123ef4304816105aa013c0be81bb813e3c7a0b0c1611cd905f632e82ef05ae1da40ff8103099d05863c593ab111e206c908404f8cba1ae40248531013202c49278f1f0c66013c18082ff1d3e0b547458e6d1e4e35bc75a8ebd1e5a05f408881390506117206ac49501aa1e047c38c5b03761a7c0248161081d06ee3c084b301aa3e1c1b08509092a1a7c62d81dd009206ec05f840e8f03142424a80d50d3607747db86b900924ba42d18335249e4f2a06ac509092a077435c80d50f023e443118fb70f760cd4974478b83fe3a2c75e8ed51cda04440dc478181aa19167de860918f1077635c85291a86388206ac4950d72199c48684d10c8a50fc3c5866507e60e1c06a81dd0f011e2e32284d100924ceca0487818d0a188c00281ff1af51c6e06394128e0f49c467f46f58b92424c9584293852a0a4a379cca9194e18dc65146d38316400a354c68b0fe519ce33986a88d9b35ac10c8d8e8d5326744dc81a3138919ce5238ac5148518965ab89e68c33237c41245ed873622722e0c0f31aa116f68098162899b0bdc09c901686fb4b543ea420b890a1fc47b886d123fd035633386050b0e199202ac2a7034a088c38d8fca801f186425685ed02c60124a0289d30f861e443cd87bf001e274499689d4801f17b40b1804913ae12aca0281a90d6e0df4418882d0842275463d8fad0382276c1c9861f1a12277402a83bf1fae19bc266851101aa1ab431385c10b7a082c0074619835217b40b1857713b60124a0292d48bdb27544e992030bda267c254926c8bdb277c30c85ed13b918664ea81a90c4a276c33e86270ce6188468489d307261862339c687136e46041be8d7d0ce6274475084ac8c4b1a1c0d4837d0c4a27449ca89b71f1e419a339c48706fa0aa4320462586fa3fdc4e945ed8ce6275c4ea84b10a2617b44ed8625027627422f6c67313ae275428984b1035220cc2f6813b095a274430283a71b6e4e5498190eb1dc919ce33989d48c4b06a49ca8625136d19ce283868703521adc1be8673268626dc3548bc325fe2732354c9d309521a1c1be89d1101620248bf87e50f6a24da339c1a90d6e199c4ed8673136e20544e8900713a519ce4ed8625a24e0df64e989d524060df40b1862507264c02312c5df0352189448684ac8c4b27542f889db2406274c0d485e728ce277496389d086fb274c4ea85f113b6480c0d485fd0bd212b44ee8ea113a2121433e86270c320e4c8ee862106fa26da30cd20326010466242937b0c860462241c2ad1c1506a64f089d50cda06a402489d70bf619cc3fd8f3e835327840b1848313b6275433689d309ae06a417791348bc3022c2c9c1e5115506a67a785fb2346267c4168349178606a44e8448393c2275433689d3095219dc3fc878f190234ec4cf89d10bf64aac4db831b010a188c369870713ae01240b143b98bc2120c8f3935a814b0ee428486670d7a1e4c25686f1102a02944e689a10d160b0412389e6814b17bc05243b983e212b42f783b90b260e6c4df43b983e212b42f787cf0e7a404c4db875f0d7a199c02486190ea6189c4e483b902d6516c4dc827b1eb5186618f832f203226e230bcfb91e95)) (q (ReplayFast.packedGroup 6 0x2b4318821326d217743008dda80bb05043fc874106120cfc12f835f261e129c06f8345068e0cfc18f878f0e8219c402e805f02a201240a1839105b607842698061040e503c9dc8393097a0be4462406180ba018402f8eff02123aba0f0c57d01be17ec030805f0c02440c2ed81e11dd23c021c8c0df0bf619c402f839109a618040f08efa872301740308f2502123aca1afc1410ff21d0406f8309067e097c2fd867100be0b5417f81511df23bec0249438861305043fc872900b2016c02f88d706124ca445843098f421d04381805d00c2016c2ad9329127e236c8798923245225ac094888480b3037c02c86c884bf156c46941518f421d0402e806104be156c0a8425f8e82156c4624151a1e6233a0a3c7a10eea018402d815112d60124282814682a301740308758828f25f487f892680b3051c02c81498b72037a02cc7f902921fe40a887410ab60162125c55b11b501663ff86d111b619a406f85fb00b20c4416191411f4e0cac35d848924024b6c3138e5126b615f44588f97048905263eb814882a31f5c4c481499dce32820a3c0df120a1a1c40e88f082831b2406fc14104be037c0a081490e0a1e444758c8111e105060a88149028e017402d8829033e03bc0a087090eba49da0a8c1eb0556016c02f824a8293051c0a480df00b6017c431886d02a207ac125c24b0c9e16da0a8c14901be21b40a382a710c5051e1af814702a20c2406f8341072203d4891883b119d0e46498825511d620b43cf90f886bf051c0a8830902920174030887b10e643cc3d487490ab621a41a0c6b70179051e02e8061028e1c047e1873f0682054435b83090cce05242ad88cf0626452c70492c3257e458c8f487790ece1eaa0a3c3090292017402d825f028e21ec491893084bf052406f805d00b6097c43641478292017402d8391028e0d7c0cf8842872321cc41f8822868343cc27484b1125d0c264c281510cce052402486b70612058c18992c3257e0cfc1619163025a13cc12282350f5629942e88f1e86130d044c280df061222fc46290f901ea1c143c888388613050c0a886b70cce0c4c1844341930a0544333814910d21adc189814306132554181d2c309de458a12fc92311d505464cc815101be24240a4888b0d0e1fcc38490f9009226020a8c96d128a0524445805d00b6248c02e80610e023f0c23441498292018402e825f0e4e3f0c0a8846912d9097e0a4825f1172037c894890884bf097c024814912da0c0c3d287d11332052409b80bb04be43dc4c786690c42073a181c14900ba0184234425f829226040a8896d0d123d9402e903712b905460a48985265e23820a4c14902a1056e33283092382039c25d415981e609520a8c15104be4b620abc6890fe5054612f86b702a24f7c02e805f1a6d054635b825f27be056c0ac825f0286363497c86b70cce016c02f90c72562064431381091c2a0b7416a8df10cca15ac7cf924d02ae054466a8e01022220a4007921310ad056e12f86b700ba018402f815b27be3ab20adc25f0606056635b866702b2056c25f43038d6e018402d805f27be385a12fc06100b6017c12f834106060e4420b8e171bf6431c47f8cb5282d10763108d08882f4be41c8834104be199c20e8add272a431c1808416883b0e4418183411ff24ac21c8c3030682097c02e805b00be0e440c981991bf637d47fc875287230d04181825f2702199c6fd8fe3229e002401486650a5e016c030805f1c2e02b423d84771d5211642764303960e0d041818391083a0e3c951430384be016c1a0806100be385c6fd830302424e9222cce27042a384a1a0c31b0cce1adc412425f8636199c35b882504be017402f834108b23154467445980ba01843448f6521e50d0602e805f18aa231212fc6b70e8e0214333805900ba018402f825f25f63ab464e825b068213e42768231124e445c4be434180b2199c3a386b704be0174030805f0fbe2594387898884bf01e403f831b2142117c22c825f0a560c2c1a080ae8fbf021402e806100be4bec64e8809107a3f0c49f90f312d51d1e35b815b0636199c25fc1430d45052625f81488e8b012497d44bf86361f7a0a4c0df0fbe0c5425f8315029116de02d805f0b6d12fe25f80f3204e20ec02488ce897f016c02f8837105220c42ad87450e5a235a0a4c05d00be2254a0188c481bf037c0a484bf108620cc43980ef1076212a25fc747097e20cc41144bf8e8e03cc41d84bf10670c643efc14327d11d1e1af87051f721e4407a884e86bf017402d892282930d7c4458999128a1a1c0a4435f93320d7c419898f21ee1f7c3a4855b0e8d20ce41980df0d820174030805f0f5e1c3c4b6483386be22e44cc805b00be07ac419872704a120ce02e873f05f61d1e19788e086bf037c02e8061009225b41af88e10ab61d1c3d38469a1e625121afc0df1b0643b418c805905c60b0c5a881d91f2e0d7a06fc0df08d220cc42e846901be20cc4b68945107f03cc8134833906620fc41687a90e92156c425c9ed118920fe030805d21e61ea43a487a50f061e8c3c890270d7e199c02d932501ea156c418882304f643fc41f48339066252a41dd11b0ab520ce4258931249227b4467482d80ba01848798f45125d11a606f898112c2253c258805d00c213a43d487490ab627b40b1414980ba016c40f40df80ba016c41980df0292) (ReplayFast.packedGroup 6 0x2c25b927c802b04cc09880150f7d00ee01d89b5143e2904343811c80770234520801725b2439c00780df13ea0c6401d83fd143e28e434386a918aa1e543d38115027e14340a08a3109c205240cd8f7a8293005c520808d25b2003c8738a3918aa00ec34383fd01be27d418c8115027e14340a08a3109c24a120a0c4ff09fa12e49c5413f802e290404689cb147200ec3438a11132e141c7c9914702a1023606f89f50076023405189970d761eba047c8352312467c3f2821d0c79023604680850a1a00ec1fe90cb1492066c699847d002e28e4520868704ad023651e8a11143e290434387c30f2234ec513403b811a089401d8a1f14821a1c04789491369023e5208225107a28f40518a41044a005c51c8a1124e6023c0e281410c3604fc3ee85f10bfa1e1451e8a070f9218847b3414181be3b9c4fa413f8c3641ac6be408f8ae218a42f4892c811b023460880171472037c4fa803b011a079452083170d0e188413b806b011e028c508874d21fd023e50f8a410d0e26d48e18247103e402415f81151f4206a2046c0df13ea20d48a081a88077272c0f583a114821a1c96c91c32365005e09f803b028201244cb814913961dac8e180fd011a1b1404c809b011e030420d80171cce396c11d82431cc5052602c8049146200ec5088141136a04fc52080df13ea216450f91c3029628f403681a902923ee43c882cf284a0afc1c9832b1f4e450495d91791e45052e50f8141007628444da8a4103e223420a0c03b01be27d4360850b036e05040a587af1f26272c0a8c0df13ea0c64520868726e21a3408a81290e920bec007414b828200ec508813f1482037c4fa8a31132e287c0a58151038a513495d84ad13960e5c24082a903d63b2c8608ed682a306dc285831923e61f643ee87910f4e21d20a5ca31143e00ec4cb80df13ea06dc2858319142229041c9814b26d614449a791b082970e4c2568fab26e64dc49ab877c828305040758a3d01be27d40db850b007628445208a1f073a052c0358ed9022a012451894250f1a4c4a0a5c1410076422c0aa8a3d1422287c1ce80eb027e052c7c990bf03e238320a5ca111462265c21794248283290451e80df13ea06dc285831900762844a13816d00d6045450f80491462265c1ce912d262500ee02c813f01be27d452088590282052c4e581bd147a054496c803a837b037c4fa814106321b0451f415181be27d409f81410296272c52091cb25b20b4c00790e70e721ccc160872d0e7e499c89782f4829706dc18c85090d8223bc3118f55010a33bc89e82af270a105477641418a1204fc06f89f50d82470c0a581a9062246dc51e81510f2603f40a041519482052c0d480df13ea0c448db89b50d0e472c3aa8a1e8297470c804414183e2324209fc0df13ea052c0de80eb027e470c0429426827f07940a087cf0e7a04fc0de91c302821f147e18a11037a03ac0a580df13ea290428581b71bce496c08a8150837b29040f28687236505060a08a3d1482079450883bd143d052e0a081fe807700ec007414182823ee452086870f8505060f2813f037a050433481e501be27d418891b70296167c16682bf0656450490593410ec643b481c876b10d5052e06f814b13e906f60a0866901be27d4310814b9f62470a0a0c1e51a4a037c4fa8141062e18840a4800f236e016433480df13ea1b049328a3114822164508806d039e26d20a4c0df13ea0c5c33486c10c42499451887a3236e265c50f84ab263505063d1866903ca290406f89f5139605040d48311236e28440a48fb1036e052c0359011022a04a40a8ca31234a289a0a5c0df13ea1cac92b8250829328444e5872b0e0a037c4fa89b50ed638b40a582a303362f6a0a0c9cb0e5629040f282a924cd04fe809800e81bf037c0a08a3c81bf037c5188689027e05243e18fb902a202dc06f8a310d1204fc0a480a3136a05448d981e50d1a1884334831305023e4451c41518146470a0a4c13f0c42290406f8a310d12217c50889971e7e2024346880b1f721ed43af87e523e60714156901910060c7c50392b723ba07940fc87e9236648148e1413f9482272c09f8953001d04fe4e582ab01be28c4344834903d61a349e091b31eb21d7c398873d063e08947e58253059a04fc4da8147857e11520a0c0df14621a2496a411d848e195493640df943e012451c834909ae050406f932f0351037e50f80df1126289a06fc0df147a287c8e180ed01ea03dc08e80a31396299c520411d80921a2c06f8a3d1472284452091890f6e1f9408e89cb0c420c6c2d99273028b0c7c1868867069614440a1d3af0c79047602c868b0f861e443468749106a287c16084df10b20bec8b981e70646047451386fb1f5a0e5436340df81be284450f839d1aa2470c99781f10fc1037e06f8a40828326d40df80fd10ed037e2c486870d1a1cf43a480df265e003c3f480b703ca472c075867481bf0124343868d0e7a1c2c50f8349136a1e2c8e188b7028a02dc49d89ca80bf06f4569405d86b206fa02dc69f088e40447ca817280b3052402e84ed02821fe43a080df00be0164315824a80b3050c334805d09da05043fc87750e521c0c06f805900b6017c46b862b11621bac189814720fa25f487c910b110a028c493414380ba13b406f805f0c562622084c2c3257e0b8c18786950ef21ac2030c57d0cd2))) (q (q (ReplayFast.packedGroup 6 0xe4c0f08bc70d921fe43c785fb1ba215f433484bd1f5a129c43c8dd688b31b243fc873520260b341698649253640720d4c6c90ff21cd40f290130ce20b340d486491a460794166864f2026207459741e18afa164c0f041fb83f625cc04544558bf607ac5d786430c9e40020aec33f058632f49a0815d0d2a0c5478d91630ef21d9a223c13124de0052217c6690b5102fe22380bf085d111e3108317276a29f2217c66127c502fe3108317276a19846af86bb0cba198c27c83350b8e480416182c7248a0b648b8808b00764fac13880bf1aca14a487a406d85be36a202cc05900d9024602c8090882f0164363440da4161eec161930f219e0cfc0ae81088817317c10a43e38a4e0c12047c485011d0efe96a81f126150ef63688e0a872b0aa48994391877e2e020c8c1910326431a1acc67f0dc108fe540933b047d042e0a08359171d0016002810b01be05042fe8359171e259c35b82b52062415406a81390cce037c1ea8a2b1a52067c54a850b272a0c6c5f78745039e09a40b9804500ad042e0a08359000a2e3c15680df0bfa042a1c0d3db17dd04e663f8d3e800b04041ac86b701be0f549df8005070227ac4268a21145a0efc2fe8391056a415406a859102fe26ac68b81390cfe03f45a68e76827326ac75f8eb9027203f473a439181be17f4156839087030d6406f838117220ab42fe8395056a042a1cac6b70b2205fc54b8de9168d0e464a88f148703037c2f3800507aa4efc1ac838117020ab41c88aef03d606bc5998b3a87231adc2c8817f150e37a459d438181be179c1df8dc50cfe3722002c35905120c7c19f800501be0f549df839118162e441c08b468723368c1df8bff17022cec1c0c0f3238a4062002c35905120d1419f80df07aa4efc35b8a1513d62884516940509520ab41df93471e0e282c816907121620014284840f0ac90d661c080df07aa0d621c0cedd06eb0bb419a8288828316240a080df073617bc1ea8eef1cbd0d36719840d0eae0d321afcf631bf246542e74359a3c60bb490083350912182c2e582e885fb17dc1f1858f0ee108866138b4b181e492401d41199812468c54a40df81be046417e85e10146088431085fb0cf21fe439a83590c92370416681e5256d0d6694d8a992346303217ec2fd02310c8e04c809b17b90bf62dc8bb8846317ec8fe422197623f246fe41c79202211a0b5c2fd1f4d046606f814b023205ac0e38b4a84171edc3f28539033618f41518bda84130b0c7cb41c7811a1aec05e416b82960b049718fc7181e03cc01d411982962f3c06f8c470232310c1048b950be20ab40b58d270c521f3c3af871f0e7a49dc80c8179038d08260a58bcf182604666238b9502320714118822504122e945a54209972a04640e28c4704620894971868d0e7a18a43108669106a46240f287e50416028c1048bf284172a6ca238c0e84130c6c0e78271230e30f208cc62125c625bc30092b723ba113460781e5055a1d5441a8f7115362d2c18f920481bf052c1058119172a4b8c06f8c0f01e6265208cc20b0232082410685fb03d621bc30b86270e5609341128f1a8233082c5678ac304422be42fd820d02323a841af411995b604646f28af70d9e08cc35c8f788443082c0a587fa8413052c19187bb04120884045820d1d420d641afcafd11e62bea1acc1eb06b108861108afe841307941af8aff16962e541558209188d0d7e0f283598bf624045d74323959e052c5e7805103d62f12105c14b041601445e7832316420b041ac8a69048e2ec21acc51517863bdc04543238a2a0be633482f88417082c33482f90912189c19185fb06b221bc5594359a4020cd48f786bb06b248947be905106e61a7ca0e86690c02151a1accde50cee1fe439a901303ca022c0f0905314c10c8e334830995fe088417cd2d916a5082e1058aff18860e04112914104432d2c4a98c46841716e457c85fb1dce21ba0a5c2210612052c2a7820b0d6e243c19185af05f2308c483924903d62d140bf8af885f31adc48785770c0a2fec5f282f902c50c8e1918577029a3082191cc3f277a30da105c6b7041649ac9b691d10bbe28ac51682ad1179082e35b866709a228545148a210a9e0ab4515860506462fec5f2800f280a224c1058b4d141626ac6db80a326064c7a191ca291d4228bc505868704150c261108309044227ac191830917010c8e0a6814a86130cd48f182ed0c060a2217cc6b7121e492461042218d6e08845d889fd121e2f2428a810104422ec44fe86b7121e2f24001924916662c82144c6b70d62466ca0482e88443145435b8b611dba0cd424482ed1765083615482ad1585071e1109013038e0a24194837504190bd62fe81848217042c6cc40d3890e4c74069875c850303cc3bd425f8c96193c0f8892084af068c9ae425189ae39aa125c5fb2385081e0f88c5083cf18245eb860e83c32f5c04541bd8d760cdc6fb80ae82a304fc5bc414b82a206f40f0814b166107860de8b7502a2095450a82ad0872144495a41bda7aa05020a8c90d0c0a05020a5cb7504aa1a2c8428a148293069412a41419812050409f8b30828330240f885f1028245f46074141981227b42a78b74827f1a2c96a41339b163e6c1888e18824311b4a1e411d863202a419681210dde05b40b7840b22ca229a046d19509120cd490091ef0d820c448a082c325b6) (ReplayFast.packedGroup 6 0x12246ba85151d3607fc025827d16523312068c6710d7603440de81a903be1a7c36487ff0da203440de84890c4e17ec012801300c601a41028a7720523e020efc6bb011606f46e58d171fea480419a85fb1aea077c031809323060dcc203874f11b9077e06881bd0ce21aec0d4c1b11d3606a426c9124837b03446fc8337062e0cd48ca84b7015e0094009879b237e45a48ce416b9bf20cdc1978d8b0ea212dca25409599ce0ac404a40d19aea022c33886bb06920cd490084890a2206f40b58d1703ce233417581df01a1079e35d808b1aea05ac0de9201066a0cdc1a481e682d74804168833d02d62caa0f3c5110ce2345c88a80d189b617ec7978e991d764fbc78180d102c6003c14284a5064906f690091ef01163e720d4cdf9066e126466280958a523572045c08b03524e5a045c31903ce4804296852b0352022c02486710d760254673812703660ce405781bd1dbe0a7c304887f1f2600cc25086131a2622b464d80472851049e35d8fa4812b1aec04a8127066a4562093c095011607fc18c81e7240214b429586710d7602bc0de8edf053e23f204ac31903ce359418c81e701163a6c04a8507020603047d98173024e4faa0f3c507239906a619782b920d20c4402486710d760dbc35785fb22820b0c2eb8b51051e08dc3a184111985022e35d808b03ce1ebc96c81a883cf012433884d70992211a045c0490ce217ec0458bc30c3e03f40f483a709ba079c9548e7d111e19ac66941e783d2165404586710212079a0f4c6690116141435d861f0ce20124a1985ab0b0215f40f483350d5e0db49f883c71af507a602484d683c719bc44d415d868e413435840038006071436487f9265230c2001c1e9170e08c45f48223185a07b40f181e503f208cc3028003055a200c3f287ef0e6a1d7c8099019167e0c7c0ae423383d22e1c1568faf04661a1c618423383da078c0f281e9170e20d459f83131ee20c7c2eb41e383da088c6168621180a09ec17a8a8d046607a45c3823117d2088c61685df0c0a000c24082ad27b632dc0f18cba85eb08c45f48c05044630b407a82f50c0a000c1cb8d5085eb07b41118c2d0c4216b41c98a16846730140f68223185a1884119827b8b5a0e4c2e08a24846707b418d81e9170e08c45f48223185a188433485df0c0a19ec001924d055a309434493da8463088c61681ed01462a34602823123461adc0e24231844630b40f680a3151a301407a91a3038a08c42828c25243e05fc59f4231844630b40f680a3151a301407a86690f26402459f4223980a2894079814e83db07b46168af303d22e1c95e81c505560d340f685f1185907b6579822315e607a45c382a7144a0ad41188c29034a4c743ad875d0da21ef40f6800326be25dc1868ca308fa2fa40df811b19ae062c5da8992846307ac0f48b87054e15dc00185fd035e2ccc59f422388aa07120f6c5fd1e8d07a61ba81c5180a07a4616845515e6255c36491a30ff22a3439a80a3011607948098209167d07a60e286c90ff21f1c2fd81f11c8230c20aec3130586175c9fa855682a3042c5bf815d03d22dec0a8815b16f1054608585b916fd042e0f48b7b02164ef4118410b96ba17f40858b0f04f61a2c17e410b82a22d742fe815d03d22dec189833f0ea608c45a8810b0b9608ca0a8d17b03d22dec35b868302a105760ae8b79157e0aa42f881ed1c661c64111415d83d22dec0ae810916fd057655f81e916f60aa42ff857d0cd23ebc5be946f161e05745ef41e985ea07a2119c8e501fa348468841e983d22dfc33581e916fe08cc2b88b7c83d307a45bc85af0bd20d7c55f817f161e1a2c1dc8255106a1e748cf84850342079415188ef16d50ee62bb827a86bf4d6c0f5817d0fca3484394873520be4ffc11282e3161d08ce2fd85bf0466517c36487f90e6a085c8098b0f06261f9c5be41e98ada07a45bf866b0be90bd63148b7c83d30bd43138753067e07a217ac5af077207a40bf8abe82a30544587427b961e0b045ae835f04f60bd455f427b96ba4e544728b6b16f2120413d435f80922dd458786b714ae03f46908d17022e33d217ec6b720ee09520f4c1e9161d09ee42a82fc846309545b986b7034241945878151210e2afc9ca87af16d64c245ba410b8092042c344840d20422dcc5bc86b70cce19c40f8835f16ba4ef45bd87b105822c3c13d823086bf2de40f8840d11da01241ea845f0cfe182c6b1835f03fd117e1ea8b7903e217c42068d6703fe344c943939521ba36fa206cb791a4239e42b78b7c834314c435b825514ae279c07e8d21037e0684647900923a6250c587423196fe1adc5b589e716ba08c407e8a571c0e103412a81bf090a068464789431f9910362bb93bd16f2387c5bd423196ba2dfc83293bd166507ee3589073211107861a38e0f14c904260ad823105a219c417781e080c319a42be82c30cca0cfc030910d02110786338840c82b715f40fd8231100e19a4161845f1d620c4c31081e10bc23e440ad445f83f2506a0adc0a30626188433482c30cca0cfc96180bd02b6039c7a6869302a618b422444598dc206ac6d44231846211642f080a30c3e15f436487f90f1e22ac0f285ab072607ac5588aae88b31b243fc873508b2022c0f2930c88b31b243fc84592312117a234c5090af5117e597866d25362cda22cc61f0afa11640f285ab075a)) (q (ReplayFast.packedGroup 6 0x4e5431189550259079e604868927b62f8a0d9c02f183624e453e810b055a042450c804918121a24268890d277a177c0bf8b351e3a29fc0c1c50b178104f6604868927b62f042848be28213286412a802f1836042408582ad03064c72084c02f183624e48f18a7d091204242ef813d15d1060e3ab9329183104b659a8f1d14fd04264f6841880bf17c402f81f1261638f202fc7390e7a1f2c346864b03e21632017c1830d921fe439a810900be00bc19f82c3045a04b435780151e3e2b9c974412d801619c434a82ef255904260c186c90ff200bc084812b86260f0c2628b5082330c4c88241098e6a017e02f880a805f04240c1802f0a2a17ec36487f910021ef4095811926522a9208cc00b023208ac8d190d302a104ae017851502561b243fc878f0f8e17ec0178515030631ec6e885f3151d04ae005811902a2095436488010f7a1ffc36887f90bf6060c24381b3231214f419f81a3149d00be0c181e70306002c36487f90e6a211c02f802f0c71017e345864f0d0e4074167402f83061b243fc87a1067e0b0c1168933209608d401781e9025a07b48b1869303ee04ac02f412d83061b243fc87a1005e07a419f82c3209608d4499822d0c46413c357833d0ef21a3c349848f0b06113c0418cf300bd00be19f82c3209608dc11a8933022a08b41ea83fd005e413c28884f509c6037a017c3130c4611d40fd848f22a201f487d8579025a48d401741fba72604ac347849683d30cfc161904b046a24cc11681830d921fe41ea81e903da458c34981f702562efc06f41f78c46123c995915083db0cfc161904b046a24cc1168623067a1de4247915100fa113c28c86991986220a0f4c33f0586412c11a8933045a188c36487f90f8e17ec0c1904f0d5e0cf43bc868f0d26123c7378664837b423c0b141b3a3f60954243853483071b243fc878f03064cbc42386890c9a1a1c982928d145d060e36487f91016106414092028233002c02486b90232142c0d9831b268607a42fd86c9232a1fe40f681f703f61a5c32e81830646081418f8345015e149c3568a8308ea066c8b381bc840b0c6c28591950d724d0c35780151e3e4ba414d8c71226e043a0fdc1b302321ae440a831b03d207dc28586c90ff246542fd93430092002c7db81fb015a0054293831f1506066c0dec1bd127a05420fdc1b302320c6c0f48049232a060c19186b9001619c40578edf068a0a7c9e641f7a32a1ae402492f51bf2060c5ee41ed823206cc2fd850b0d724d0c28a81b3030604640d9831b03d201248ca832320c20f5408c850b0d7206cc9a186710c0e37620f4c50b239906ce08c86b900921b243fc878f0f4206cc19f9163062a4b0c288811503d21ae435786270d921ffc36885fb26b507a60f480df15ca2bbc9968c7b15b628fc57c41e995c613920dec80b0c8e31041ce8bf082331ae400581bd03ce04647a9831d067e1abc31386c90ffe1b443fc85fb009207a40a88bbf266a2b920f4c1190d72002c0de81e71ea60c748b1851102121b243fb87990ff217ec0248dd1177e037c543928b152d046636487f9009207a44058689023107a60de85fb0d921fe435c804903d2189c357833f1ca507a600587f90ffe1b4440581f70d12037c1cd863b269605420f3c59314ed071e4ad898d1a0626920dec183036701240e341ad8a12435c24a93988307002c338818282ef2f6c081c08d0205056e19786bb1b16131c3574105858628ca081d201009a135c1978ccd062212246b982c31f4e292c1479225098e13bc26285cb0ba62cac1f6845d07ed03461d7808b86b20592026c375240201348f185cb09110136176833505d1002e045800b009a0c5c35d83350912056c0828f1e8117002c026808b07da150c900408b8016022c35d81091141013604581c705f2002a006c31903663ecc03d921b00190056358847b0d5d002e00a831901161aec8f783352402122400591b9036e43b40469195020a339c0688e9a8017005418c804d00160094009879b2399002e02680152402040c0d684890366002c8f7808b0ce2333c8a891f10c1200cc25081e71a2622cc1fd8fa92851040e02680150912480419a91ef0632022c35d91a919fa041471c8193221200cc232902b057a07ea026c6c910021ef43fc87352402144400a8489066a47bc18c808b0d763a6c96c850d009647340268cfd020a0346286831920a2040c592807b20663622026c19b0a6d012e58085bc802b00542fd808b274100560458311065e034400a83371b1642bc0c98446802b034419783110096022c8578e9b02ee00540988369005208ec0268e3682ef0344857832f06221aec66440d18d76022c068816b01790346188808b0d76452c9c4404b891203446ba81bd009629dc0bb81e79a261b6c1d9942882ef11bc389404b837a0344338817700960c5c6ba862303ce0d946608f910c19079e0258623037a0c5c8a981e71eee11bc0638d5c83cf06f40688d750a2a19c4900828b0a92136a0dec0d100960c5c35d810523de18ca0d4d2870505041614a820e80bf3104405404b9aea17ec900804b035206f402f923f03fe3b040828eda83bf0e1c9fc41bd809635d433881bd00323c1428a41bd8a2a35d48f780d1079a19c40258f428353012c045809d2449012e0688d750096009400982052306483a025c0d1091247bc63880d1232a) (q (ReplayFast.packedGroup 6 0x199c0ba412187d203bc2ef86690cb2199c09081758baa3ef2090c3e9031e03bc000808d004a19a432e869b0d1e199c34b86ab053e2b4c1b987bb04f209c406181d9024205d20c7c0ef0bbe19a432c866703f503be0c786690cce184463c408d81de0232086c025043631a2046cc6b032e04340f385df0cd219640468c5883cf00042ef80250cd2196434786671f7a092c93185d908de0b6c10982ef22b2178c057408d9fe61764334808c839b11bc248410d821a0fa463a4197821a063e63c83f118e90436028925d021a19a423581579a260f2a077c047004a19a434d869703fe344c86a83b7087e1eca012c0ef004a19a4333836718f1043663c8c6f07b231b2077d25d004b03bc0098067004a018c193918281df03bc0868d65018a4122086c0ef112e199c1b2810c81df055c0c78c6301de055c333818f18d60bbc017819702ae19a43338b0505de07c43348667185e306c924820916a9065e3348667007606e4019876518e9063e34c869b24c2507a0abc0fd0cce316408ec02f2385045e017803a821b06dc46340ef805e197407780a9015640c4086836506b62644172410d81de31e463586690cce503401d90310d3219743478357021a0bac08b80fd03da04740fb8667007603cc32d921f18ea135c2928220822f19a4333940d007603cc6468777190d04363338669281a00ec07986990d36196c16f818f032e0434525937109f6393c07e81cd1912045c11040ef8cce07bc33480ef160a055c05791ef057503be333803b03de1a64334869b0d1e1a5c0778157057608141b28cc1195a503423281e6840b03bc10281578cce0a4415782ef02ad081633381ef0d3219a434d80af040a4094232902b283e470c62c42058d3219a43478667196232bc7de84d70792367c93140ef81de07be3338669012e026c44b82b103de0814105cb0518c508162fd8c7883f717647de41f78cd2199c0f88b54839b19a4333870c81df19a432c866720a2415c15b80ef039a3ef20f7c669231e339c0ff41ed8cd231746308c631fe61dda0f3d02b01e612ca0abc65d208903be33486671a1d02363338fbc80a3014425680ef02ae02345db80f300922ccc5e5921f16450236028808d0d7a1a0c28a4157811a0bb402884ad0d7a03bc0ab8b650a2a2ccc5918f1d14d6142c9a1908715a1055e28a808d00a20466024810080a3145402880ef02322edc5e584ad264a1e540ab411988fe0232028c08d0a2a1adc02884d50d01014628a808d0d6e01443d780ef17a22edc08c817f14d62d9459180f503460ab468a40518a2a023407780511dba27b40f3405189aa023428a86b701de014493586810bbe2d949c88ad083cf2b448438b22828b077c0f740ef80a205142f481e701de2aec0f688fa81df05140f3808d0a2a1adc2d7817f161603bc5b1804911ca037c52a84b516b903be0a281e7011a16bc0bf8b0b095a0b040fb8b5b272a29540778fc083ef05140f38b0b00a2023c0f6c62916cd079e04682ad0bd201440b6d2b91ee1051e0c5853a828b02342d7837482331adc53e8335037502fe2f891ea811b1794028837d02322eb405f8a6f011a2da40288669028e0c6c31087f10fe61b443de816d164e16cc0e78bd513fe05120b6c0bf14de01440468b690fe21b443e881470c420c6c3348119175a2f840b693d923e607142be81e7039e2f520f3d1f509060e4c2ef8a9e82db02fc9978a6e828f02342318ad503d602fc537808d16d2014434688350dba3d6439e8b27063e08940a382cc823302fc537808d16d2246c0288119164e1a343af87310a2a028c56a84630dba3f2c18f819b02da03ac209416d862a14340b9816d24b601ac09288d704a608940f290051779046605f8a6f0a2a028c0fb40bf8a2a046405f8ad50c4242f41c98a17177501be35c833f22c6465403740bf80a207ac05f411980a2079405fc755177502360468a6f177603d402890090fe22c9c39680bf15aa4504112905e817f023453780510d1a1cf405f8b27288e2eea05fc08d062e145435d83ed065e19a41618fa70912480418181190ef2330c11e408d8a2a02fc593808d17aa4b6405189ff03ce07b43d086bb065e1ac435785110c4e082a0f3c0bf164e4b640f38d8a83db02fc5938bcf27b24c6c2558bba817f02345ea831900a207dc5f081ed0cd2028c3108bad011e20d431481e5038a02fc95d86bb0afa49347d5815283ef421c56a41ed85821f541b391e4811b2f840468b270a1614541f6895315a907a62b881e283cf0b0c18b891b1c3207a4290832b03cd07a60f481290f0d07a653781e901ea2eea0f4c0510d1a1cf416981e51655079e1898307096e300a0c1cd11251e341a09ec349021207c409e86cb1f5e13443058df90cce356c28a8d1304ca09841e5928708b104f6a3086e8825b03f476983991cb10426084804918121a240178c1b025a2ba409e851509a2243434285df0216060c908841283070aa434481828367189c76f413d825a2ba415481ff28d204240248c090d1200bc60d85fd027a142c0d9810b056a205c764867f178106ce09e802f183624e400e413d8bfa04b40ff9469021201240178c1b027a054434280fd2422396433f8e5c827b17f457482a903fe51a41a4813d056a205c33f8ec8825b0424024802f18361adc333893914fa286408582ad036614542fe81e70a12) (ReplayFast.packedGroup 6 0x19fc9f6420f80a2022c9df92f500a2022c9df820f05fa457c33f85cd27d90bf631985c9119a133a17cc04d24410bbe26885450186513c24f407989a21af42c88079272a0ebc0b285450ab2127c47f8df91505059626886bd20c20144305945102c90b96084881b14350b4e1698fe11ffe14a429382ef05ca1b9a17ac31322950bbe5da80af01862af2169cfe105a50bb61ea8d93142633fa169cfff0a52149c35e868505a6030c0578edf05cb0a7c6bd42d399c215a212fc6bd04be01448e8826f22f235ea167c69d2881097e8ca804904be0cfc499831302fe1d4c7a6810484bf09bc1ea814f0a4e01248ca8305013208fa0a7c55f2561000e0018b8504be000c96a8b8480072e2434382d316da05440a78b83090a0b942ef85e9000615f4176414f82a20b4c5b682cf17121a1c3a28049029e15dc0028a5900a2100447285fd072e2b0415a927503d63c4478b85a11d990bb69c6843485cb0b3c343919f0c4e18a433e800285a70b9452c8b890d0e0b4a172cb8901464b64560895316210b4e0a8814f81ea053a167c02f1715053e0a78b851aa240241c98b110eaa104c7e381e51582192495d910102fe2e2a15ec0490009077e3438dbc802300440ef42b980224b2a082c011020901be008806e847f004411f4297802249ea14ac01107110a3e00887cc851700443d54245802209120edc01103b50a0e0088546850300443b3427b80223ca213cc01128c909d600892f684e700447db424d80223b8a125c011249d08f60088ba0847700448b84233802242e20a9c01102a5073e00881ce81c30044070423180223ec2044c011011108b60088f90845700443b442238022195a110c0111dc1084e0088792841f00446ed420d8022338a105c011130d08260088cc2840b00448d041fb8022375a0fbc01120f907be0088814800f004400341ed802244620f3c01106d5076600893e683a7004424b41af80224de20d5c01112a900860088020834300447cc4197802248320c7c01107150616008844082fb00441c3417580223e2a0a5c0110a950516008855c8283004435141218022199206fc2d70885034e00882c325b202149978144817b193c3438b09174641641674075802206ac22c85a11b5901562828004803f00447d881b700b5003600886c11029002e4018050800b002c03a80050d7e00344f682ed0666007c03a8005001601544b1801c80ab01d400282ed001602f418c86bf001a28fc4f68b4300ea00148f185df0d7e02f483b8050803f007c807906d11ca0cc2006c00b00ea00148f185df13da05048ab8b45058200340cd81b7186e4e7c0c28bef15f21434378400d801601d400282ed0d7e0ccc4f6831906e20ddc15180550a1a1bc400690c880ab001403a8141017a27b48ab91e30bbe0e04028400580aa034c5c880bd00a201d42f589eb000a2e34085848705021dc41c883e081a7004403a80550216034c5c780bd00a217f42be85ff13d603cc68893e720564fac23340d3817a0154028807513d607c42f6810a817b0f5406f40558282001405e805500ea0d240a5812115ee083406989c2824301d40a583d5001611fc05190e5024230e412a8bed07be3082090c07502960f54005847f0d6e028c24e90e509aa332c13e85df20ed02f602a807500162be49ca86b702962fbc05e8c2322ae519c084410d858603ba02ac0df0016001402a80df0bfa07ac155800b14523d1c3f287290e6a09349ff822505c6003a02ac5fd03d60aac1208055035e4b640b14005800a01d2077c1eb054e1dfa03ac02f276d005e24080508017002c0178075000a005a005c121169a0434005802f172a303c0cf80ee8243043454d8db11bfa29ea086c00500e903be14086f7022501d607780750016043452d8b13005e2e540d080f511262e02086c0ef021a03bc06f82ad01a626aa086c0df090e0ab422240ef80162e3403a816315263c7451440758022037c19f80ef0586043461e8a930ea6431c31385fd00ea063c57b407583d601d40be410d81de04840ba810d0346065c9948c46832f004406f8487067e0b0c0058753218e144429c87c10ebe0d4c106818f9266412c441817f0ba209120bac0df0fca121c15685fd0c81048606f833f00162e545c68753090e189c2fe81210fca18fc1a0820c8243002c0ba40ef80161b243fc80ef024205d69948b9281df1b2407787f88243037c36488010f7a1fe424393290a7a068c54c410da6522a62077d329187502360088b7680170134005808d16960b049bb8a9b048e303a046c011011a0c5c161832b1f4e381435d920109124ba43bc8104811b00441844031923a0952012c47921050046018817501de023401286690d36199c34b801103fe09d40908c7318ca319c0868c790c220f542d781cb0e2e1dbc31a8c7d0b92063a018c02518d202340cb903903a6435402380310cd207fc120817501de199c6398c6518ae31b40868635218a10a463c8c7d06f21724637419781de00420c7cc6f1a7a09cc21d40118242004463141758cd2199c32240ef8cd2199c322812101de023463c8c730b9618d463e4121804a31a2077c02518d2023431b8c72811b31d407786690cce0d9c04680250d361a5c1f4818f024205d4237819704f209c4061865d0d361a3c3588343052d065e04686690cce00bc105417587d203bc2ef86690cb2))))) (q (q (q (ReplayFast.packedGroup 6 0xad47f28d9921d6469c02486a11ffe14a47bf810f004a3e0c1104025a826518a009c6bd002600940298063039a0612029c01300ea49ac0648465014a4ac43a98199009200947bf85110a82344c087871501f211942ef80050142014a07cc075014a4ac400987fd24d6032468980f9009200947bf85410ea60b6c3118f8708a2182c8a685850bb9032601280a525621504293875300ea49ac00986210b42032424c94332465032605280252562150435e8591009218840d58d170aee01d49358f7f0a4e1d4c3fe85df0d0a0014344849f05ba03f438d923d051a2682052c025002601d493580490d7a032407d8541014a1a042bb86210b22165c2d081ab1a2e088c0288e3b08de1ff434286330132127c22881d3085e0b64a09923d05da0ab44d040a581f61aac01285410a521444064807524d6004c2ef8049000a1af48c78d1308ca043c052860b22a2126408080538262014a080c31b04fe0504977825d1539029600984651a2601240528f8304790296012801300ea463c07d91d9092a1af48e8852908ca043c2a080c900920014a0980a1014a168c0bf82bf001e12d417240fb819201d4012846f0d0a1af41e085630d3a1a844bd80fb093648ca07dc07501921af42b1802524d61ff41e090b7002603ec68984651e72182c17f8f09040903ee03a86bd004a11bc3408bf8819301d4012846f00261af42a6855511fe3ffc8c786810c6500960648075002649ac0688d1301f2009495840f98d7a0ea2068c6bd0d0215dc9df40c980ea01e4009804700ea49ac2d08203009209e203cc95f07e6014203ac0750a8a4ac423780d1002601d42ac85510d7a061405080fd009213442a292b108de014407d80790cfe03e424f80c906fe04f48b18d17247a29d46d040f981f201d207dc3af01f3188c0d6911281430c6ca0f407980ea13440288241014248442f780fd0a8a0f047d782dd0ab2134402888df00f20e646df40a181fa344400080750a8a0f0426891131f5e0b6c07e80011a5a04e42da407589a201d49df8df920fe107400984d100ea4efc6fc815680eb004c024827909a2014435e80750aa615240c283c101420d5418d8e23011603e4068c11917f1028603a80130d7a154c0c2804904f21344028877301f501d600986bd00ea142c18d8185283d01d600984d100a21af4050826d030a00fc135826304b6142429f8f85013603441e084d100a2004c04580750ac2079c16d844317f10286009804904f2134402880a10116040407c40a18026012413c84d100a2028407dc08b01f30ebc0238dbb0a12188c66340a181fa004c26880510482022c2d0859b1f5e35340c1888f0bce008446f8a131aa61bb47144021a32a0222009c0490042004c04d80c90182028428486231bbe07da050c0a109a2008400980c10192031404d809701f24efc83f8f890796427427c802b211603ec285897081f713440288049026203ec33f81c681f701f490883990bde36fa07cc0a109a2014401080130182032406282b1012e1af404583af26223eac9f584f90b22494408780ab0306223c28e8629143902ae33f8d011a06284c6d140a18042004c06080c9018a026c04b809305261af44578abd245e1a8413b80a123a21a8416940a181424efc83f81dc8143014455e86bd224a0124002868912be3eac07d8fbf021e48f4a0989a5134e519c4d4401380420a4c00986850575004e01080130d3a1a8429f93b5256202840558c8a81431a7435093b50526357481880ae8027004c35e80a10156149c00a813901f215941aa831b1c45004e26880510526051c00980270796053c1d8849f0115053e11582ba828f0a4c0578095206103e647f92b107821af40a084d101f202bc68e8d6d1c4103e695883c10d7a02ac8518d9e8043012435e8fe1004209bc16780f9020e3a4444892b111fe01440a7846f08f208fc2b28de11b16051c068414f9fc20084167826f01f2041c44883c11d22083c5e98e212226127a083c0490a520f8a07cc107093603e4935802104de3f841678099012e026c3fe8fff029e05fc024823e829f1af40a781b50d560b6c2b9828a836b1d4c2e185cb01120baa0a7c049058a0b546c2922a820f03e47f08099115e008412f40f980420124083802104de012400282f90a9206d41e080f90e8a053c6d58d3909c2369217cc09b012e0084167826f0092032c2a283c10472159c17c814f8cfe053a17cc0fd256200147d7895b17f213e42e180a50112340a0a7cfaf05b6133a09ec13d02a1041e24c86e51bc22122052c9b3135e269c2fc89a480a703f40839413136626bc4d388131349008605280210d3a1a84138850b0a123f840e6919500a6083c29392b1141e053a029c0210d3a1a842848271014a014c04c82d3809245e45a8823e841f02bc5e6938e839b030c2a083c1039a4ac2029c6bd277a37e434083af00a607769de80511bf249ac4af85c90b8a17343a9857305fe0482052c0210a121a7429f855111fe0294268805100921af4a28824b011601041d782fd28550296010855109a2142435e8df909f20ebc107407d9a221b0c685407989a20294908402185a63f8435e807905f2188c03e911303ba00842b28527015e0c145948ede860b19fc830923305110be67f082d300f2134435e82ef03ba0be42b28527041e01041d793110c4213e4a15940905fb) (ReplayFast.packedGroup 6 0x3db2029c61f074a15fa01dc097064500ce286812502523bb2015c2a512fd007e1cb8050801b142c2bd81b7024e00ec15882af0a1606dc18c81a104d205bc029938504ca029c0068033003e009c6c485f1169200ac6b34053a372048c20a849309e616ea01dc013001a0c6428581b70d8209ec01983af06ce18444448dbe8057079401981f1004f30bc01d814d1835009634e869323fe16ca010c08f0c4e5054811401f8d82142c12c81aa803b0454112870e8033188c28481a0802700942688051014a0074045801f004a01d42688013212600b400c80211f5e07f426793c905b61d4a010c02500ea13448498019005a425400f80130cfe17fc2e6820127d9007e00e8075014a009426880510116007c0139092803f0a4c03a85290a4e02bc060801d004a152405284d100a2004c0459095212600b401580192116014c0b4801f00fa07f4233401f804a01d4268801d014a014404590932116425400f80130cfe17fc68081ff0f0204b200ec013003e00848ba809900390086010801f004a1344a248fab00ea15240298168803b009400f84d1075e4c440108f4900ea512429f85490a4e14a4052801300921af4057801d056a032c02081e7023207f478f940906024d2434f82fd03a90076012801f09a200847a4801c8043009403a84d1003e3eac81f9449075e10b42a480a50026012435e8021013201ec0438fe500b5021e8f6929080f702648f683af2892427c06582b500b73b7412580ab01f63eba010c02509a2007c7a480750a4e14a4057802500ea007c26880131f5601242948131020e149c04f802100b60cdc1ba405b86760c72010c293013e007c00991ed004a01d42688fab075e10b429f85490a4e0294028804903ee33ac2ce85991f5e054c06f80f8803f009403a85490a4e0294268801300921af4402807b01320a4c00f8021085a02e402d8f810d3e33ac1a290d100a239c407c405b804201d402483828043007c03d8025014a134403a853f0a92149c02880490d7a016c010844880b70264028869f2296345c01080fd00a2021c00c83cb0115007e03d8099004a02942688805003e016c30f816480b7007c01280a509a2014447a80219f12022a00fc02500ea01ec04c80a509a2201429f852700261af400f805b008200841da925f2466418476f8627053e0ba433f851c804301ec04c86bd004a0294268880500ea149c2948013052648cc92290611dbe0a242d186270cfe008408780e303ae076a064c0e912d1016e01280750a9214fc02d80a50092103a03dc025014a134440280750a7e15242938529009202bc064807b0202016c207410180f6112c7f790d88193032408080250cfe004c0ff80fd1ab61e0468041018192009407e8075014a1344028801303fe01f42168101030501f60ff80fd00fa040690887810bee359a07cc0fd000a1a240c1888f1232179c9c88d208193187c06480f91f5e0eb400980490d7a0a0c12580fb04f207f207dc4cf1e3e0d5c15a40f9804a01d421680fd0a9213442ff8595004202aa064c61f004a01d405284d100a2342484a808a80eb4ac41e080a5004a134402880c901160f0403a82db004a19fc07d84d10d7a23fc052801303ae03e41d785090aca3dd426740f9804a01d41e0833505b619fc00980fb03ae4ac4330865f0c4e4c3c28e407581f623fc95880491f5e01d4080859501f1040607d8661004a13448218dbb01f103ee01284d107824ac419a88ff0026012407c80fb1f5e0f9415a807527d903ee33f82d50242054c5548fab274636ea07cc02509a2029402883c12562022c064cf0f259a3ebc16a818e814b009400980490a8a0f0495880c9014a422c7c180f903b2048481582d505c24fb207cc0250a8a0f0402480a521163e0c00992b1019211bc33080f901f6170c104851a81f700942a292b108de2fe207cc66101a34c3c5fc40a5814a00942a288ff0782156407d80f9004a1514958846f014a034400983c1019215442ac84d100a2012400286890d7a0bbc8b1817302d21a7c09a85171f5604040848d45141a19fc56385f111bd04264e089bf28ce26f2080cd0917f103e60128545014a23fc1e0855901f203ee07d8063222503ee0b48ce900ca331207cc0250a8a4ac423780a500260f0406485510ab2134402482ef093e05cc0b48239062a145c875872281a346e46ae80c3284d02960128545078215642688051014a3ebc16e80d101f217f446f40f9804a1514958862708fa0124002868901f24d4c8f18d2081f300942a286bd01f2458c05b40f9804a1514958862708fa134402887390da217f49ba40d18026246406881e50092001434491b281a3004c01280491232151405292b108de156426886bd01f203445fc857d08ce11c421e8fab101e014c0028689247a10d452240f9804a004c48c8545078202947d782dd0ab213440288049000a03e407d85ef11bd03ee007921f137d03e601285450d7a458a068c9c715e20424924916315690296012854525621344009867f0149032619a90a8814b088c6c894531a0101d62e5824a80db0a7c78f402580261a1415a9195004a1af43fe926b1af601b416d82d7036a4ba2029c04903223efc28b937f02610096935801303fe168401280d100f10096009926b0ffa07fc34282b50b3e3664029814b028a4fa41e0881105ba0092029c0130d0a)) (q (ReplayFast.packedGroup 6 0x8d411283152586049416193bb0b620cfc0818623010a14340698081002200cc0d4419380c62e5a062cd3527ee03ea019c8d50206009c00d803327361ad2019c1ef018a44240198cec818b03144fd415b8206009c70e801a82070c5431080a30452040c0ad81930586458c171904f277608940e781ab2576454495b817d288a1a420e7c62725c2006a0c9c31503261024952419383f20c54114810302b6064c2be82c32586413c092820b153e1d0c8e4419383f208548e4415b8c42024c04f91531b160aea081c3150c42040c1c98511039e006c051815b250203ea0adc687080245548fa82548207028c18a815b0d760cbc0bb810311aa00543578ce718e2064c95d415b8146099418a8621039e006c0ad827508021884236820f035647740ab8dcc82b70c5431081cf0146006c343815b01d218a40d5857d23ba2a7c0ab85df11cd09d618a8621039e0cf485d4229825224ca107c6290d0e2204114415b81461a1c0ad81ab0bd24f4c07486bb065e05dc64286ae82b7028c09c86210afa056c2ef826d089a169419f920482b715f405180e30272144418a868727a603a435d84cb041e05dc0ad862f05960b2415190bb0fda064c99b827485071a1c00d4193865a064c3778763061504ee13f83ed057a11a40d592010a22150c09e81270276006a093c2bd001a1b0453980fb024e12d4047427f804e06ac0608e1e840f081c50042318d82149c19c90cd015d05ae96a8026824f05ac5ed832f220d030606080130239030607581b7284e08c4060812684630cd4118426588e60992118c00d036e1b0418c8373056e4054118427d83d602d20fbc1f7252502a635b90c7270e3c7c05490ba812b37e40d880950d6501461eb805084f70f6c028427987ba014213bc3d900a109d6243805084db17f4028426b89be143a134c4df0975099626f841a84bf137c7f1400589fa001212ec4ff0009096e280800484b313c4002424f8a5a0012126c4eb0009092e2798004825304a4002423f8972001211ec507000901de22b807680d3180c37a406780d2019a11cc6b7079d070e00981c2845b05ac56f422b80264192111c09b096d019e03384f684430a74126421f858e09d2107c21f1f2d081e2c482b28403202c3ab8915028907f607480e314e6253449941f78bde01420f1d3bf09aa01e20b0c1e301e1042e344902f021605849924111871a237c1fc81111a32086468d41e782c62c0441a41dda40647820edc27d00a1075611d828e83a725e40b141cd81fa017c50e89f318922e7c647834e838f188c11641c59ee203a2017c02f239d009e0178026836b00bc3c440cd805e03320d6c02f0d4d06ae01781c4834300bc7b94199805e3a720c1c02f248105c6017941082cb00bc7274157805e27fa0a9c02f1111053e01793e4829700bc9ac40bb805e02ea0a3c02f1b5d05160178924827b00bc9034139805e24aa09ac02f110d04ce017888c826300bc45a412d805e251a091c02f1215047e0178c06823300bc5a04109805e30aa083c02f163504060178b9c81f700bc5f340f9805e2b82078c02f17d503a60178b7081c700bc5fa40df805e24a205ec02f154502e60178a4c816b00bc57640ab805e2c0a053c02f1591029601788ba811f00bc596408b805e2ae2043c02f167101f601788e280f700bc529406f805e2bd202dc02f152101260178a84807700bc4a0402181e6402200dc02f0036016c5d1803b16b2515c017806f00b62e8c1f6803b16b20c4401086bb05860c0c099403b805e00ea010c02f0092016c5d186bb003601f4010807b16b101f6017805b1746006c0108adf16b101ee17a816b271101be017805f004d016e017805b067e0b0c03d9227022a006c555806f189a068c60f8ec70e121d7448a407b805e006c555806f189a068c1a48b0904ae3fac05e406f805e0124002805b186a12c400d8aab067e29e431383c10a224b8c1618075161201bc15580b50d3e355c0138115061e11841128ef080eb0cfc53c91950d720124161922705ea220c7a682091e3d016e0178b590077006c60f8feb112630d2010c02f0092001435c801b155612d460f401b805e00845d1807b16b20b049f291e10036081a010c02f0076313402d8bfd00f62d649f2802080b700bc35d807b16b22f0c0f78027161207d441a403b805e01d403e8ba3178600ec024807b00b603c43f1811f0a2d016e017804900fa2e8c18c805b0d7201ec04b906d01821aca03ec01b00e9016e0178075036e016a03ac02f00f62d6401d8b09004e07d48098fb9005e01ec9f287c2807700bc02480050d7201ec5ac82c127ca266c01d8591004e418461a81c509624b9a02dcba30037016c002807b0035016e017932f16b2016c18f807d005e2d649f28049189a028c5fe87f3090a1ef403a86b50c4e023a03ac02f00924c9c626401b805e021c0518bfd06362d649f2801b189a1fcc242900910161e9c07587e5004a01d43f98785063604540b88de700d6066c87f84e1105d021e0178b5900fb421c584401b805e012435c8591000a2c2415586dd2012202c404868d063e03ac3ab8fc30e623f2c00d819b022a0bcc127816880f700bc99792e3000a0c549618115067e20247e1801b189a01d681b8c34803700bc1e0801b1869016e178802f16b24f9436e880d10121a34584819b0e7e1cf418d85b30d3a) (q (ReplayFast.packedGroup 6 0x404c0158f710dba03dc07680cf03ca072415181990df61bfc37e826f082e1c94048806b045e100c87f403b80221a2c4068025800a002c24280110d160092017c0110d16002c002848510121cfc17b8025a73e0c7c008868b001614c43f987bd0fe21b440d1834b0252050a002c00b00221a2c3f987bd1bde0094005848500220b0434588090e7e1fc436887831f8e03ac002811505ee0c7c35a86270c7a0d2c9cf40058d1600141fe90ff00d6451c0b440178036005c013815303ed005e008800b0a62055c00d8017003e1a2c1608fc701d605443f886d10f064e7c460819b0092009401780b5063618846f381730b660454035834b18aa185487f402f8d161f0c7dc9013048209f200fc68b10121cfc3e187910fe21e0c069801f273e219c8b084c323ea10c47d6917f02f602cc28880f707fa0ffc28f84a70f5a096c36b811505f601ca00bc68b01d209b4473400da89a006c0f481aa8017006c017800b002e04ec00681390362049a006c13b001a030415e80110d7600ec19a84b5044604cc830403b809200ec02c401780220b0412a8117235a0422005c02f0016006c00b8027017e004200bc6b90022164400b80f52011005e15e8011003601840d5857d0c421a2c3f88ef70f0616ac95b8393002e4df2030c2bd080200448f987d10e21002e008802f106a079400585df00c2009c31092a902e1018609f80108017004441a868b020200bc00d92d503ca1c4436880e30d16009c31082ad00164f4c95b8228805f0044178802f00c206b2038c69f262901860088061019a4022030c2bd0d72006c00882270d161c448c48c5528021a3439687d10eae0c7c39e80611eba186c06f80e9080a0c8446b8fcb03e61f6a017c01b002200bc4a980aa80c3189c357402f803600bc008822701820af4178901716be1ce418f87d114f2189c7ae8084805f030415e801101f204c40ad901708021ce439980590fa23f0c05c84e70632142c0db8651078a13a428881150101007618c823d02810046008801d005e03e403086890c9e0af4969803301c61cd45398757122a0b440744061805e03e403082d101d20c540864061805e03e40d0807714e60b443dd80e9038a01ec7ac8257063e06ac11280e305860f049878779252d00be1688033005e07ac03b80a7050602e4346875f039d00be03b82b500c232ac8d98199056a32ac3f886d10e5a0cfc16187bb1eb2094c112806b060e00bc005869f0249018619f87bb00ee01848ea81ab0bd200bc05380b900e20af453c86890c4e4f4a038c0ab028e2d3a017c5e900e201ec344864f057a0b3401780bc80ef0a8c0bb814a803b0044047808b055207ac00e81ab0bd201dc03dc5e9035223ea03bc6890c9e0af41668163005f0ef439c401d829e05ac045814f0d1a1cf4969865305521fc40f5872d04a61f443f987a7003615f400e8425090a139c0b1862700ee0af200ec14f011607ac154801d0726022c0f582a9197e1fc434681b5072a00bc03d872d0ebe03ac2ef8107004a094c7e585a500d6066c34f8172805f0aa43f886d11dce18f200ec14f00361fcc3f88f590f0a1b4430a842a8023006c3438011011e0074083802f02c61fcc3f887950da24b541568483004e002c2f486210356021c8ee88f9023100be34382bd080220243f887b50da247cc0d586b925aa0ab4013800b0c424adc2c881e500f61d54043401d802201f435d8317003a025409d401d80360044047801d02c6121418b86bb023200bc043802702ca3fda017c11902c61dcc84d823c803b1a1c04381031b790046107801100361a1c00e82bd0fe61fc43de86d103f200bc07a8201028a1214094904f0c4e0ab431e41f986264afc1128933022a0cfc0088687057a1a3439e87f30f7a1e540fe8fc703f2416c32988410c4e245c21384230d6a207c09440758c42197c11f8ea5223d0076008801b0d0e01d400e840101ea07f200ec3131266007495f42298c5206aa03ac01100e901de35c86ad027a4c6200ac015217500de7228e491c9600dc1bd807682ff08a416183130d6e05fc49992bf067e1ac435782450afa174423293f28453169c107c31313da00cc7d3832b041e362c26587790209083e1959141046a3bf2105c62300aa114a0fcc04902a2130412a41cf9206045a0ded44d035503d607d80f514e506a6314801a80e301c415a814b19063aaa0adcee7057a108431386b905e2006c200914914f24f7c132831f056a052c38e8ef3044e029a094d3270179040e03d80f5010d03168318f84804b142c11e86890d1a1d7c3f886d10d26040c012815104aa47fc80c4025847a1a2401288091f8603148d8801a8207142c11e868910123f0c06280250206121412a4103a166108c94040258a1608f4344868d0e7a1fc4368869d006614343508693011e03a4071883503ca040c2d98025063e055c357862724b24f4c01385e9024b4adc0d541038a1a00cc04781a11069034e00f9280818b1a4c28886b1063e142c11e86890d3a00cc35080c501a6144c08085b302c5034e11e86890d3a00cc35081190b66000a062c6890d1a1cf4404873f018a144c08081bd0b7a02ac1218f70818b000c36e806e810b03e44a9808e81031db428581b71db244c42dd40539fca014a019d2d900230c5400882e3044a4b0c09481150036056c313904f0a220312008c2e3046e) (ReplayFast.packedGroup 6 0xf46d3805305ae084401080612846082496e83f48043369c16d80908023008400840a980420312002c0a9000905ee0108ff082ef34a4002417183c600120b6d085000905ae01081cd0009042e010810b00090596149800482c30784002415b82da00120abc02106c5054e0c8800482a30a24002414f804246420a6c02119ad052e1d48004829300840c3406980d200120a3c0210da600120a2c2390009050e8e88004827b209c002413b88ce001209cc0210ce504d65fd800482672084002413197be0012096c4f9000904a65328004824f001401081c2824b0084a2c4123804241c208fc0210a390476010942c8237008482a4119a72a001208bc02128c1044e0109462821b2fe4002410983160012083c0212061040e0108a228203502400240fb80423a0a07cc02126c503de01093dc81eb00840c440f180423482076c02113e503a601088a481c7008458c40df8456001206dcecf000903560108a5e81a7008477540d188e20012067c02113d103363fe80048183008408d40bda70e001205dd2f9000902e69b68004816b008497640b380424b92056d2b1000902ae6848004814f431c00240a5804240b2051d26b0009025601090b081231d4c002408f89a20012046c67b0009022e35b8004810f0084586408580420542040c02116dd01fe01082ba80fb00840df407b8042279203bc02113dd01be01089f080d717fc00240618c06001202ec0210569016e302800480b319fc002405180422c52026c021162d00f600280431fe635846cb821d1baa180c0268297000a180c8bc826f007a4244845840a80870014302805900b6010c0e8900d0c42375493f852301ba036c028930f22ed016e01080051baa358410e8d9705220ad4838844d09f2494202cc0050c0a01640178d6080b30014010860500b20ad402d4059800a03f4302805900b737546bc821b1b2d016618d826303020014010942d27d241548189459283e40ac11e80dd01b642ec06840538522424410a405180a247741fa83d3015a0852028c1d11fe64034310859b085e076418d8a6d17b1013601082ad14bd01260108b98807708f4019c31b03de05cc0a0807f2289000e0108002805f35e410c8dd48057004c26a40279f5e0012009c013000900966ff8dec80430134002401f87f2344200ec0470571006e13b8dc28033006413c827b1b6900666df80511b91005e0ec93ea802305440a48624801b0f4c03c400b83b6168403c400781ce09a2002c283022e4e7408f8117000a001c005800d04aa004401980a31786021c05a81510d164d7a008c007001a0014005861f09ae047407e818304a239340df805d06c21aec9008141031a005402a400d822e03cc0ef801a8017045c013814d000e135c08b82550016047407e81830092402464c8e4d2566021c97981be8017001401980870d16402441a880901d607940fa873f0cea02d2003c2bd0d12001428486b9022e001c00584950aca149c00681ef25b200445308053083d0046013814d0f8602d43718086801b001415e8689023a003400c81b5000a142435c8197045a187c13f400d823a001c00582bd0d12045c00680110092054451a80b480230af434481c0801b1ae40028509092a159428882bd027a084c0e380bb2472021c083819f0019002e26c800b000a1ae40039125093211f428485630a5207bc0088017063246e41184017857a1a240e086b9000a07bc05a82bd0d121ae4002812d02a240d40d9935280230af434486b9022e030407980cd02a21b747bc9352800f1ae4002819b000e136400581b703de004400285090d720f0444886ad063e000409180a50c4e0d42008c00b036e1ae400281ef09b2149c7bb880501aa1b7c0a58f0a8017136408e80fd1a19001e08b800b000a1ae40a680068017066c08b811d0016003691687970df2044a005c19b0015001e0cd8495036e07bc0a880b51f961d5c39a8007004e00cc0fa9013010d001e30f80071325002e15e86890d7200140059009010e023420980b480170af434486b9000a030408e815103de1a3491180b4800b005c00f804900160044345800d003a202439f87c31f72001435d8867273e1444358831f0999007e00580110d1614c40068017003a1214160880b0f6e1f0c3c880050d7612a469d926d004e04a435686b10c4e0c7c00d802522e602e200ec0fb01ea070200bc1170022005c010827d1069005e005800d000a1aec0088117004220d407d81f12612009c11e9342801b001400b800b0d760044345811f01e212143e18fb90036007c38887d10f060b043459013048e079402d800d003a18841df8026804b002c2428621000a004434591890fca0c5c35d82f1233e18f42ef82a3089a0a6477b8270802f0044843806e800b004434587c30f22001400b80fb1f5a03c200bc01b00221a2c17887c31f72001480981e501f6005c4048393010a4b54013944d1abe06ac2b58160800b001400580252612047a012c0110d16002c3e18fb9202607940028485002e1fc43e88783003600369be840107260e748f981bd004d001600880170d1620243e187911f7200140a8901303ca000c69d8fad004e0e4c006400580221a2c005868d0ebe0014012891500910096002801105821a2c005868d0ebe202439f87c31f721fc43c1802f004a423c112803b0346069c0ce81351f8e)))) (q (q (ReplayFast.packedGroup 6 0xc00681e5003e0044067812f106a2e6a00fc027005600c402c801f153e19842be81450099007e013800d0056000c07e801300fa090401880590116344c03981650246098408e83f50282099c09e826b003e00dc66a4073804e079407e801300fa00c402c8cf724221bcc2f88e10801b009c01580030062016491d800c806b004c024895901d1007e5cd813f2421003607e801300fa0fd4055838d003e03a409f8b9a8007009c1208031002600ac02c808b026e07bc18d83f5011a48ec05584cf020e059402281230162116c01a8073024a028406b81730db21b541c6814102de03ac845900b0e961d8489c80d3022a0364006933904be16bc00182eb057e02b46aa81cb1d8a057c76140ad8d9a072c6b88179050a0ca43458fc68007009c018813700b200ac1fa80ab099e011405881650246116c01a80730daa1c8436c900b002604941c6831f03a614cc35586a500061b340e481cb050e35da001c08f034a000c04280e303810286009812502ca0c6c34e823d02f602840459091053102ae01382db119a0242050c0270026046c08381650246005485d816905aa162c05680e704660512046c027006200ac02c83f5002602d40468125020e0594091811d0142020c11e818108ca062a046c02703ca00c4015805907ea0c6c0458013011a06149a180a10302344c0a68109016603d499c8115017e206405680a713620c7c05585b4817f009c02c80770b6a02ac18f82eb057e02ec05281dc8177004c0ac84368157004c0478159014b03cc03d408f8fa6003a046c013063602d4045869d047a020c689846504d20752041c3bb23ba0512018c02700b2004c0458147010600c407e80df011a07bc18d8d41011e133c815818101ba4d0c11d81671e71023e01380fd01be0b6c03b80a7002a0374004824d26e10236013909101d6020c23e80590c3a133c16d80770202029c253813b0a22012c3f5873b016e373c03dc085083205b2025c013086e095402591ab251900c601380830056051c23e8013011601ec16d8077017a0244053865f053e144401880df01ee00240b480c3094202bc7b7804f049e1a243fa81e68063009c015808300f60b6c053851107d201dc32f82d7028e0164009877900c2489c54f808d0062012407481f119664b52018c147002633dc0189285173501860308919027233da046c02705b6024414f80a700ee1de416b916f03a229744c185af03ca197c16f8013153e344c232848d04d205ac04688df009235246a38d4b1316336a046c00f017e3002041c165012901ee013814700b2004c267884503ca01ec04180610022033c09c890702fe0e82041c02700b2133c0a3801301be03dc04180bd011a05a43dc815305d6005411e941f01421a7c415408d8026030c01f84a102320ae2041c02702ea079418f82d505ba0484a2a800f0fa604540b4803f0192080a03dc5b50026197c331813102c20224a2a835d001e0c7c1a290130fa61cd408a875700f603dc0b4848f0186128472a818880f7406407840158026022c00a4077804e0b6c140809080df023c12a40618482018403782a701fa0174649841280df018404281eb025e000a030c0f100de2874343806103d6299c00782c3002647843f8880b01de19543e587570d3e3f2c0088077242201248334077a67a02aa030ca1d0d0e004c030406f911e0a9c2f4815b0d0e2872030d35f02b1014607e805d0226003c02880270b6a01647344051a10e246200dc0fd001e1c1c90891eb14390066013807900b2006400d404f80b6440a026c02700f201641fa40278116004c01380c500b601840a8833f068a0134027800f01ca01441608083011a07bc07f81871036060a027c04f009a009c062806100de06346a28103217d01be01380c500c205441a3805b04e5013e0268027018a01840a88345068e004c0608bb4809b02ec0278051009a009c062806102a20d1419f80130d16058c15681a5196e0294652404f80a2013401380c500c2054419f831f00261f0c4068fb9034a05640274051809a009c062806102a20cfc18f88a3001d013601380c500c2016c0018085009a01dc03d900700dd013606280850006009c0308151067e01349248086809b03140428003004e01840a8833f00b6492407980510916013205dc027018a01840668151068e004c1f883ef089602ec0c98197a17604320c9c027018a0184066815107e20fbc225819304420d141a3805b041601740ff93ec832702ec01380c500c2197c1c7810304d20964086402d80aa113c01680bb0219064608d8c70802b0054053418d804e092417340c5802603120c5c25f02d1062623780ac820700a40f6940b043d039602e80e4819f000c08180cf1511061e07e807d030d02360148215024602320c1c07d111e060a0c3c0e923ad060e0ab8e4280bf017c51d41778aea4d9c25141498d3a1a7c0a44043808603a2072c1ff0372044c76440c589aa033204dc0f315ad02369f6886500b6119203fc0e701ca0482029c06b246d01160b2807e805b00b40148269049a096422740439c06003a01ec15902c644ac12a402f8bbe05da010c09b012e02640c990b4801b003400984d51ba5006e6dc801b1ba9005e0228595002d00360108d0b1af2010c6d3818101fa422c6b0802f042e02346cb805d03de05546d3811b00c2016400640219a16) (ReplayFast.packedGroup 5 0x74004908b25ba055403b93ab00ba133a00fc0270026049408484cf05b60052004c02700b2000c1c980010022007406f808b0012029c00a8511020e054c267943505ae01dc0be84a704d20edc0148f6f0202012c00f8021250201ea010c1131ab10026013839305b60d1400484cf0d421434091906f0b150076009807d01fa0082008c0270006004c26a800107260164008801d024a008c03b838d0056012492980e88057009c00e81650246004c092805d00b2000c00084d50022022c0f7831b047a41bc9f581728047004c092805d0726022c96e803b0043008490885f124a5008601a8cf6803b009c02c80030002004c26a801107d6133c16d82d700ee02f404880a702fa4b7414f824b049a0964127801d01f202bc010807d01961b9402083b680430c6c059401d804e00040018059099e0b6c053851101220a7c00984d500ee4b7425382d702fa02f416f83eb0116003406f80f701661cbc057869f285e4ba41db804b008250d40cd91d30e462ada008c027002636dc1d58011099e0b6c09a8077014e04b406892dd04960934038800c8023004c045805d024a053c022812d0c42113403a8077023e04ac14c838d004203b431481568013009c009808b067e0b6c16e84cf00ba0494019838d0222010a000c0270012000c02380590026022c26a83eb07ce007432f83850002013c3118465040609a42818055030a00b2000c0270012000c00984d507ce00740008385002207941c98059116601d4011800f20261ce439d86d10f2a1ef401c806f010a04cc5044025802604940b2812302d1008e0138003002613541f3801d001200441c98059070a22cc0008075007a0794045810a8003009c00192dd00b2004c032802300c6024c04e8001029e019c07b810f0e9e009430c401d804e011c045817500ee080c029859b074604840fd82d50375004606f817e801307940018393003a075c87591a7094e198c96e820d02c204a4098810f063e002400781130d16404c39d8795097a3dc40424009804e016402e85b50026022ca2a8159033603cc042902f0c9e1cda001c02700b2004c045802b0062000c00680df00223f9401b83f5267202ac01381ff0c3e004c02c805d001a43ac815869d0d3e12bc08a81e50b6a02ec00480a7063e02940474009804e0164875902b00ba004c00685b5095e3f9409e81e50a22002415c803f0742015c04d804d01e6045a026c439010e254c0404037a34e07fc041804c8023009c02c802b000601740188010803f004c0dc80d521022c02008c3f50156133a006c07d01fa0182001c08b000604ac19f9163067a0c4c9148091002a092c08240038026)) (q (ReplayFast.packedGroup 4 0x2400782c10016079400b82cc8017000c0008d7b000a0a8c004800f063e002c00b80b680171c74078400581160244002829b1e3d001600680110002028c00c805b014e024405e801300fa0024003800307a240fc002869d0d42504c028801b02ee0054005805502f6026405440058006029c0068011207e0d7409480010146006402d80091a3e004c0458f1f000a027c150825d02e24914556401b80b6041c316800b1af5006604580910322507400080a30012004c03e80070006177c1399413001e480c02f801b23d6079490891b2802f0024007868b1f19004600182c701c20baa006c0bd0006022c330815d05d606bc13980010146004c045805b0b2a3c7c15080788013000c00080a305860cfc09880bd01220bac32f8205086634c2003c001000e02e40c0808b0286422c84880030b0e0a5c09893eb217e0a64004826f0236059404a810d029601e2004c001000e02e402e8003030235ea003d08b0026000c00080a30116005c003801901f6127414a8d7a800f0004051808b00d24ce2001c02705b6000405180910b96022c0364001804e0164009800300021354008801f001236dc1d1801d099e0b6c09a8077002a04b40688007012e47e4006401d8026017408d8107025a065a004c02700b2000c0008011003e004c26a83eb0726) (q (ReplayFast.packedGroup 3 0x1400080a301160b740ca80910b860222001c00101460014035800303fe01746bd40098012003c3458013000a0004051806b001a04940058011005d00560138001000a028c03485c9031e0b54048400b8116001497a800d012a004c00580010286028c0358119040e27dc1d78db880234b54074400b80020014051806b00ba044c0ff81b901b5001600580130012001400380010146022c02e8125020e05940918025029200cc18d823d04be00a403f839f2155002e005800d8012003c77b8003000235ea005c0130002022c005815901e6021463b902e8017001c0008d0c800b009c0038001002601f400282dd2826) (ReplayFast.packedGroup 1 0x22c00980010146001c002806b0286005400480030016504c03e8127018e04647e9400b804e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31847 : (runProg 6 (evenMask 217) (s31847,get4 s31847 0) p31847).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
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
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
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
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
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
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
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
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5931 := (m.poolC false [36] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h4 h20 h26 h28 h30 h44 h46 h54 h56 h64 h68 h76 h84 h90 h91 h106 h107 h117 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u91 Z3057 91) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s31847 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z913 u84 84),(R Z4843 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1879,(R (R Z5754 u106 106) u107 107),Z1879,Z1879⟩,⟨Z2695,Z6934,Z2695,Z2695⟩⟩,⟨⟨Z291,Z4103,Z291,Z291⟩,⟨(R u7 Z1139 7),(R Z5016 u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u56 Z2042 56),Z6039,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R Z3118 u123 123),Z7213,(R Z3118 u123 123),(R Z3118 u123 123)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4452,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1485,Z5292,Z1485,Z1485⟩,⟨(R Z2347 u125 125),(R (R (R Z6738 u4 4) u28 28) u68 68),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3451,Z7676,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z720 7),Z4667,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1689 65),(R Z5617 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2542 121),(R (R Z6817 u4 4) u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3974 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z4868 u76 76) u107 107),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1924,(R Z5789 u107 107),Z1924,Z1924⟩,⟨(R u126 Z2816 126),(R Z6995 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4228,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),(R Z5038 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2080 u120 120),(R Z6278 u44 44),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3209 126),Z7300,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z628,Z4531,Z628,Z628⟩,⟨Z1555,Z5524,Z1555,Z1555⟩,⟨Z2429,(R (R (R Z6754 u4 4) u28 28) u68 68),Z2429,Z2429⟩,⟨Z3517,(R Z7752 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z771,(R Z4738 u76 76),Z771,Z771⟩,⟨Z1739,Z5645,Z1739,Z1739⟩,⟨Z2602,(R (R (R Z6840 u4 4) u28 28) u68 68),Z2602,Z2602⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4010 u76 76) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1076,(R (R Z4899 u76 76) u117 117),Z1076,Z1076⟩,⟨Z1965,(R Z5824 u117 117),Z1965,Z1965⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),Z7070,(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4379,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5238 u107 107),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6562 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3306 126),(R Z7484 u44 44),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z673 u30 30),(R Z4581 u106 106),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u127 Z1594 127),(R Z5557 u107 107),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2482,(R (R Z6780 u4 4) u68 68),Z2482,Z2482⟩,⟨Z3591,Z7846,Z3591,Z3591⟩⟩,⟨⟨Z808,(R (R Z4775 u76 76) u107 107),Z808,Z808⟩,⟨Z1779,(R Z5674 u107 107),Z1779,Z1779⟩,⟨Z2638,(R (R Z6863 u4 4) u68 68),Z2638,Z2638⟩,Z3764⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4054,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1113,(R Z4987 u117 117),Z1113,Z1113⟩,⟨(R u7 Z1992 7),(R (R Z5970 u4 4) u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),(R Z7108 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4415,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1378 91),Z5266,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2310,(R (R Z6719 u4 4) u68 68),Z2310,Z2310⟩,⟨Z3382,Z7581,Z3382,Z3382⟩⟩,⟨⟨Z692,Z4623,Z692,Z692⟩,⟨Z1644,Z5590,Z1644,Z1644⟩,⟨Z2502,(R (R Z6801 u4 4) u68 68),Z2502,Z2502⟩,Z3620⟩,⟨⟨(R u65 Z856 65),(R Z4824 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1843 u4 4) u44 44),(R Z5703 u117 117),(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨(R u56 Z2667 56),(R Z6891 u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3873,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,(R (R Z4849 u76 76) u106 106),Z917,Z917⟩,⟨Z1894,(R Z5762 u106 106),Z1894,Z1894⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6942 u44 44),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z295,Z4114,Z295,Z295⟩,⟨(R u7 Z1146 7),(R Z5022 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2048,Z6106,Z2048,Z2048⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7251 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z515,Z4463,Z515,Z515⟩,⟨(R Z1496 u125 125),(R Z5308 u117 117),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u126 Z2388 126),(R (R Z6742 u4 4) u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3456,(R Z7692 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z736 71),(R Z4679 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1698 65),(R (R Z5621 u107 107) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,(R (R Z6822 u4 4) u68 68),Z2560,Z2560⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3983 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1038,(R Z4876 u76 76),Z1038,Z1038⟩,⟨Z1937,(R Z5797 u107 107),Z1937,Z1937⟩,⟨(R u56 Z2826 56),Z7020,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z330 71),Z4234,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5049,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u57 Z2086 57),Z6343,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u127 Z3247 127),Z7325,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z635,Z4545,Z635,Z635⟩,⟨(R (R Z1579 u27 27) u63 63),Z5536,(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨(R u127 Z2437 127),(R (R Z6759 u4 4) u68 68),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3528,(R (R Z7764 u28 28) u44 44),Z3528,Z3528⟩⟩,⟨⟨Z779,(R (R Z4742 u76 76) u107 107),Z779,Z779⟩,⟨Z1751,Z5658,Z1751,Z1751⟩,⟨Z2610,(R (R (R (R Z6844 u4 4) u28 28) u44 44) u68 68),Z2610,Z2610⟩,Z3741⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4018 u76 76),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1088,Z4931,Z1088,Z1088⟩,⟨Z1971,(R Z5839 u117 117),Z1971,Z1971⟩,⟨(R u57 Z2941 57),Z7076,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4386 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1279 121),Z5245,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2209,(R Z6659 u44 44),Z2209,Z2209⟩,⟨Z3323,(R Z7512 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4590 u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1606,(R Z5562 u117 117),Z1606,Z1606⟩,⟨Z2487,(R (R Z6786 u4 4) u68 68),Z2487,Z2487⟩,Z3596⟩,⟨⟨(R u1 Z817 1),(R (R Z4780 u76 76) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1797,Z5680,Z1797,Z1797⟩,⟨Z2645,(R (R Z6867 u4 4) u68 68),Z2645,Z2645⟩,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4067,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1118,Z4994,Z1118,Z1118⟩,⟨(R u71 Z2007 71),(R (R Z5986 u4 4) u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7124 u44 44),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z436,(R Z4430 u106 106),Z436,Z436⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z5271 u106 106),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R Z2320 u46 46),(R (R Z6724 u4 4) u68 68),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3388,Z7617,Z3388,Z3388⟩⟩,⟨⟨Z699,Z4631,Z699,Z699⟩,⟨Z1651,Z5596,Z1651,Z1651⟩,⟨Z2506,(R (R Z6805 u4 4) u68 68),Z2506,Z2506⟩,Z3644⟩,⟨⟨(R u26 Z873 26),(R (R Z4829 u76 76) u107 107),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1849,(R Z5720 u107 107),Z1849,Z1849⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6896,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3877,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z958 91),(R Z4857 u76 76),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1899,(R Z5768 u106 106),Z1899,Z1899⟩,⟨(R (R Z2718 u84 84) u120 120),Z6964,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z317 7),Z4211,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),(R Z5027 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2058,Z6114,Z2058,Z2058⟩,⟨(R u126 Z3201 126),Z7276,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z547,Z4486,Z547,Z547⟩,⟨(R u126 Z1530 126),(R Z5512 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2401,(R (R Z6746 u4 4) u68 68),Z2401,Z2401⟩,⟨Z3471,Z7706,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z745 71),Z4688,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),Z5627,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R (R Z6829 u4 4) u28 28) u68 68),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3710⟩⟩,⟨⟨⟨Z35,(R Z3995 u76 76),Z35,Z35⟩,⟨Z1047,(R Z4881 u76 76),Z1047,Z1047⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5807 u107 107) u117 117),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u127 Z2869 127),Z7051,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z334,(R Z4239 u117 117),Z334,Z334⟩,⟨Z1222,(R Z5226 u107 107),Z1222,Z1222⟩,⟨(R u57 Z2095 57),Z6394,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),Z7341,(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩,⟨⟨Z647,(R Z4559 u106 106),Z647,Z647⟩,⟨(R u91 Z1584 91),(R Z5543 u106 106),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2454,(R (R Z6764 u4 4) u68 68),Z2454,Z2454⟩,⟨Z3534,Z7801,Z3534,Z3534⟩⟩,⟨⟨Z794,(R Z4746 u76 76),Z794,Z794⟩,⟨(R Z1760 u106 106),(R Z5664 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2619,(R (R Z6849 u4 4) u68 68),Z2619,Z2619⟩,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4024 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4975 u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1975,(R Z5858 u117 117),Z1975,Z1975⟩,⟨(R u57 Z2945 57),Z7080,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4394,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5253,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2285,(R Z6694 u44 44),Z2285,Z2285⟩,⟨Z3335,Z7520,Z3335,Z3335⟩⟩,⟨⟨Z681,(R Z4598 u107 107),Z681,Z681⟩,⟨(R (R Z1630 u30 30) u64 64),Z5570,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2491,(R (R Z6790 u4 4) u68 68),Z2491,Z2491⟩,Z3611⟩,⟨⟨(R u65 Z840 65),(R Z4815 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1816 u107 107),Z5688,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2652,(R (R Z6872 u4 4) u68 68),Z2652,Z2652⟩,Z3784⟩⟩,⟨⟨⟨Z267,(R Z4082 u106 106),Z267,Z267⟩,⟨Z1124,(R Z5002 u106 106),Z1124,Z1124⟩,⟨(R u71 Z2016 71),(R (R Z6006 u4 4) u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3071,Z7147,Z3071,Z3071⟩⟩,⟨⟨Z453,(R Z4435 u107 107),Z453,Z453⟩,⟨Z1447,(R Z5279 u107 107),Z1447,Z1447⟩,⟨Z2332,(R (R Z6729 u4 4) u68 68),Z2332,Z2332⟩,⟨Z3425,Z7636,Z3425,Z3425⟩⟩,⟨⟨Z703,Z4650,Z703,Z703⟩,⟨Z1655,Z5606,Z1655,Z1655⟩,⟨(R u57 Z2518 57),(R (R Z6809 u4 4) u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3653⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z4833 u76 76),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1861,(R Z5728 u117 117),Z1861,Z1861⟩,⟨(R u56 (R u20 Z2679 20) 56),Z6905,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3895 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z974 20),(R (R Z4862 u76 76) u106 106),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1920 u117 117),(R (R Z5775 u106 106) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2741 u54 54),(R Z6978 u44 44),(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4218 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),(R Z5032 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2071,(R Z6155 u44 44),Z2071,Z2071⟩,⟨(R u126 Z3205 126),(R Z7288 u44 44),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z615,Z4506,Z615,Z615⟩,⟨(R u126 Z1542 126),(R Z5517 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2423,(R (R Z6750 u4 4) u68 68),Z2423,Z2423⟩,⟨Z3509,(R Z7728 u44 44),Z3509,Z3509⟩⟩,⟨⟨(R u71 Z751 71),(R Z4715 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1724,Z5633,Z1724,Z1724⟩,⟨Z2592,(R (R (R Z6835 u4 4) u44 44) u68 68),Z2592,Z2592⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4002 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1070,(R Z4887 u76 76),Z1070,Z1070⟩,⟨Z1956,Z5818,Z1956,Z1956⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),Z7061,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4247,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1232 u120 120),Z5233,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 Z2128 121),Z6527,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7379 u44 44),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z653,(R Z4568 u106 106),Z653,Z653⟩,⟨(R u127 Z1589 127),(R Z5549 u106 106),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R (R Z6769 u4 4) u28 28) u68 68),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3568,Z7822,Z3568,Z3568⟩⟩,⟨⟨Z804,(R Z4771 u76 76),Z804,Z804⟩,⟨(R Z1764 u106 106),(R (R Z5668 u106 106) u117 117),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2632,(R (R Z6858 u4 4) u68 68),Z2632,Z2632⟩,Z3760⟩⟩,⟨⟨⟨Z194,(R Z4041 u76 76),Z194,Z194⟩,⟨Z1106,(R Z4982 u107 107),Z1106,Z1106⟩,⟨(R u7 Z1984 7),(R (R Z5958 u4 4) u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2951 121),(R Z7085 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4404,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1370 91),(R Z5259 u107 107),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R Z6715 u4 4) u68 68),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3375,Z7550,Z3375,Z3375⟩⟩,⟨⟨Z686,(R (R Z4607 u107 107) u117 117),Z686,Z686⟩,⟨Z1638,(R Z5582 u117 117),Z1638,Z1638⟩,⟨Z2498,(R (R Z6795 u4 4) u68 68),Z2498,Z2498⟩,Z3616⟩,⟨⟨(R u65 Z849 65),(R Z4819 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1821,(R Z5694 u117 117),Z1821,Z1821⟩,⟨(R Z2663 u123 123),(R (R (R Z6879 u4 4) u44 44) u68 68),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3805⟩⟩,⟨⟨⟨Z287,(R Z4088 u107 107),Z287,Z287⟩,⟨Z1128,Z5010,Z1128,Z1128⟩,⟨(R u71 Z2022 71),(R (R Z6022 u4 4) u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7158,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4446,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1471 u30 30),Z5286,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2342 u125 125),(R (R Z6734 u4 4) u68 68),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3439,(R (R Z7648 u28 28) u44 44),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z713 7),Z4656,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1663 1),(R Z5611 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2525 57),(R (R Z6813 u4 4) u68 68),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3666⟩,⟨⟨Z897,(R (R Z4839 u76 76) u106 106),Z897,Z897⟩,⟨(R Z1869 u68 68),Z5741,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u56 Z2683 56),Z6925,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3864,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4844 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1883,(R (R Z5755 u106 106) u107 107),Z1883,Z1883⟩,⟨Z2700,(R Z6936 u28 28),Z2700,Z2700⟩⟩,⟨⟨Z292,Z4104,Z292,Z292⟩,⟨(R u7 Z1141 7),(R (R Z5017 u106 106) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2043,Z6059,Z2043,Z2043⟩,⟨(R Z3119 u123 123),Z7225,(R Z3119 u123 123),(R Z3119 u123 123)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4454 u117 117),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1487,Z5296,Z1487,Z1487⟩,⟨(R u126 Z2377 126),(R (R Z6739 u4 4) u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3452,(R Z7683 u44 44),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z722 7),Z4668,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1692 65),(R Z5618 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),(R (R Z6818 u4 4) u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3975 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R Z4869 u76 76) u107 107),(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,⟨Z1925,(R Z5790 u107 107),Z1925,Z1925⟩,⟨(R u126 Z2818 126),(R Z6996 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4230,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1182,Z5040,Z1182,Z1182⟩,⟨(R Z2081 u120 120),Z6307,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7301,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z629,Z4535,Z629,Z629⟩,⟨Z1556,Z5527,Z1556,Z1556⟩,⟨(R u127 Z2430 127),(R (R Z6756 u4 4) u68 68),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3519,(R Z7754 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z774,(R Z4739 u76 76),Z774,Z774⟩,⟨Z1741,(R Z5648 u117 117),Z1741,Z1741⟩,⟨Z2605,(R (R (R Z6841 u4 4) u28 28) u68 68),Z2605,Z2605⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4011 u76 76) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1077,Z4924,Z1077,Z1077⟩,⟨Z1966,Z5826,Z1966,Z1966⟩,⟨(R u57 Z2938 57),(R Z7072 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4382 u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5239,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6578,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3317,Z7504,Z3317,Z3317⟩⟩,⟨⟨(R Z674 u46 46),(R Z4582 u106 106),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u127 Z1595 127),Z5559,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2484,(R (R Z6782 u4 4) u68 68),Z2484,Z2484⟩,Z3593⟩,⟨⟨(R Z809 u76 76),(R Z4776 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1787,(R Z5675 u107 107),Z1787,Z1787⟩,⟨Z2640,(R (R Z6864 u4 4) u68 68),Z2640,Z2640⟩,Z3773⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4055,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1114,Z4989,Z1114,Z1114⟩,⟨(R u7 Z1993 7),(R (R Z5974 u4 4) u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),Z7112,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4416,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R Z5268 u106 106) u107 107),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R Z2316 u46 46),(R (R Z6720 u4 4) u68 68),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3384,Z7587,Z3384,Z3384⟩⟩,⟨⟨Z693,Z4624,Z693,Z693⟩,⟨Z1646,Z5591,Z1646,Z1646⟩,⟨Z2503,(R (R (R Z6802 u4 4) u44 44) u68 68),Z2503,Z2503⟩,Z3632⟩,⟨⟨Z859,(R Z4826 u76 76),Z859,Z859⟩,⟨(R (R Z1844 u4 4) u44 44),(R Z5711 u106 106),(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨(R u20 Z2670 20),Z6893,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3874,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z921 20),(R Z4851 u76 76),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1895,(R Z5763 u106 106),Z1895,Z1895⟩,⟨(R (R Z2715 u84 84) u120 120),Z6944,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z296,Z4115,Z296,Z296⟩,⟨(R u7 Z1148 7),(R Z5023 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u56 Z2049 56),Z6107,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7255 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z519 u27 27),Z4464,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1497 u125 125),Z5509,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 Z2390 126),(R (R Z6743 u4 4) u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3458,(R (R Z7693 u28 28) u44 44),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z739 71),(R Z4680 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1700 65),(R Z5623 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R (R Z6825 u4 4) u44 44) u68 68),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3984 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1041,(R Z4877 u76 76),Z1041,Z1041⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5800 u107 107),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u56 Z2829 56),Z7026,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u71 Z331 71),Z4235,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u56 Z1197 56),(R Z5052 u117 117),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u57 Z2089 57),Z6359,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 Z3257 127),Z7326,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z641,Z4548,Z641,Z641⟩,⟨(R u91 Z1580 91),(R Z5538 u117 117),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u127 Z2441 127),(R (R (R Z6760 u4 4) u44 44) u68 68),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3530,(R Z7766 u28 28),Z3530,Z3530⟩⟩,⟨⟨Z780,(R Z4743 u76 76),Z780,Z780⟩,⟨Z1754,(R Z5659 u117 117),Z1754,Z1754⟩,⟨Z2611,(R (R (R Z6845 u4 4) u28 28) u68 68),Z2611,Z2611⟩,Z3750⟩⟩,⟨⟨⟨Z88,(R Z4019 u76 76),Z88,Z88⟩,⟨(R Z1097 u30 30),(R Z4933 u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1972,Z5845,Z1972,Z1972⟩,⟨(R u57 Z2942 57),Z7077,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z386 u68 68),(R Z4387 u107 107),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u121 Z1280 121),Z5247,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2210 u44 44),(R Z6675 u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3325,Z7514,Z3325,Z3325⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4591 u107 107),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1614,Z5564,Z1614,Z1614⟩,⟨Z2488,(R (R Z6787 u4 4) u68 68),Z2488,Z2488⟩,Z3606⟩,⟨⟨(R u1 Z823 1),(R Z4782 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1813 u107 107),Z5682,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2646,(R (R Z6868 u4 4) u68 68),Z2646,Z2646⟩,Z3780⟩⟩,⟨⟨⟨Z247,Z4068,Z247,Z247⟩,⟨Z1119,Z4997,Z1119,Z1119⟩,⟨(R u71 Z2010 71),(R (R (R Z5990 u4 4) u28 28) u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3020 57),(R (R Z7133 u28 28) u44 44),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z440,(R Z4431 u106 106),Z440,Z440⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R Z5273 u106 106) u117 117),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2322,(R (R Z6725 u4 4) u68 68),Z2322,Z2322⟩,⟨Z3390,Z7622,Z3390,Z3390⟩⟩,⟨⟨Z700,(R Z4635 u117 117),Z700,Z700⟩,⟨Z1652,(R Z5598 u106 106),Z1652,Z1652⟩,⟨Z2507,(R (R Z6806 u4 4) u68 68),Z2507,Z2507⟩,Z3645⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R Z4830 u76 76),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1855,(R Z5723 u107 107),Z1855,Z1855⟩,⟨(R u20 Z2676 20),(R Z6897 u44 44),(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3878,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z961 91),(R (R (R Z4859 u76 76) u106 106) u107 107),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1902,(R Z5769 u106 106),Z1902,Z1902⟩,⟨Z2732,Z6965,Z2732,Z2732⟩⟩,⟨⟨(R u71 Z318 71),(R Z4214 u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),Z5029,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2061,Z6127,Z2061,Z2061⟩,⟨(R u126 Z3202 126),(R Z7279 u44 44),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),Z4496,(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨(R u126 Z1535 126),Z5513,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2402,(R (R Z6747 u4 4) u68 68),Z2402,Z2402⟩,⟨Z3501,(R Z7714 u44 44),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z746 71),(R Z4695 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1712,(R Z5628 u117 117),Z1712,Z1712⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z6832 u4 4) u68 68),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3996 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1049,(R Z4883 u76 76),Z1049,Z1049⟩,⟨Z1951,(R Z5809 u107 107),Z1951,Z1951⟩,⟨(R (R Z2874 u117 117) u120 120),Z7053,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4240 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1229 u84 84),Z5227,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2100 57),Z6395,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R (R Z7358 u28 28) u44 44),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z649,(R Z4562 u106 106),Z649,Z649⟩,⟨(R u91 Z1585 91),(R Z5544 u106 106),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2463,(R (R Z6765 u4 4) u68 68),Z2463,Z2463⟩,⟨Z3563,Z7806,Z3563,Z3563⟩⟩,⟨⟨Z798,(R (R Z4747 u76 76) u117 117),Z798,Z798⟩,⟨Z1761,(R Z5665 u106 106),Z1761,Z1761⟩,⟨Z2620,(R (R (R Z6852 u4 4) u44 44) u68 68),Z2620,Z2620⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4026 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4977,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1976,(R Z5864 u117 117),Z1976,Z1976⟩,⟨(R u57 Z2946 57),Z7081,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z401 1),Z4399,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5254 u117 117),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z6695 u44 44),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3337,(R Z7523 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z682,(R Z4602 u107 107),Z682,Z682⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5573 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2493,(R (R Z6791 u4 4) u68 68),Z2493,Z2493⟩,Z3613⟩,⟨⟨(R u65 Z843 65),(R (R Z4816 u76 76) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1817 u107 107),(R Z5689 u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2658,(R (R (R Z6874 u4 4) u44 44) u68 68),Z2658,Z2658⟩,Z3787⟩⟩,⟨⟨⟨Z268,(R Z4083 u106 106),Z268,Z268⟩,⟨Z1125,(R Z5003 u107 107),Z1125,Z1125⟩,⟨(R u71 Z2018 71),(R (R Z6010 u4 4) u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7150,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z456 26),Z4438,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1461,(R Z5280 u107 107),Z1461,Z1461⟩,⟨Z2334,(R (R Z6731 u4 4) u68 68),Z2334,Z2334⟩,⟨Z3427,Z7637,Z3427,Z3427⟩⟩,⟨⟨Z704,Z4651,Z704,Z704⟩,⟨Z1656,(R (R Z5608 u106 106) u107 107),Z1656,Z1656⟩,⟨(R u57 Z2521 57),(R (R Z6810 u4 4) u68 68),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3656⟩,⟨⟨(R u26 Z881 26),(R (R Z4834 u76 76) u117 117),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R Z1866 u68 68),Z5730,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2680,Z6915,Z2680,Z2680⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3907,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z977 20),(R (R Z4863 u76 76) u106 106),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1921 u117 117),(R Z5777 u106 106),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R Z2743 u54 54),(R Z6982 u28 28),(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4220 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),Z5034,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2074,Z6247,Z2074,Z2074⟩,⟨(R u126 Z3206 126),(R Z7289 u44 44),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z620,Z4508,Z620,Z620⟩,⟨(R u126 Z1546 126),Z5519,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2425 u63 63),(R (R Z6751 u4 4) u68 68),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3510,(R Z7742 u28 28),Z3510,Z3510⟩⟩,⟨⟨Z758,(R Z4716 u117 117),Z758,Z758⟩,⟨Z1726,(R Z5634 u117 117),Z1726,Z1726⟩,⟨Z2596,(R (R Z6837 u4 4) u68 68),Z2596,Z2596⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4004 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1072 u117 117),(R (R Z4890 u76 76) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1957,(R Z5819 u117 117),Z1957,Z1957⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),(R Z7064 u44 44),(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4248,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5235,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6551 u28 28),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7393 u44 44),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z654,(R Z4570 u106 106),Z654,Z654⟩,⟨(R u91 Z1590 91),(R Z5551 u107 107),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z6772 u4 4) u68 68),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3569,Z7825,Z3569,Z3569⟩⟩,⟨⟨(R Z805 u76 76),(R Z4772 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1765,(R Z5670 u106 106),Z1765,Z1765⟩,⟨Z2633,(R (R (R Z6859 u4 4) u44 44) u68 68),Z2633,Z2633⟩,Z3761⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4042 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,Z4983,Z1108,Z1108⟩,⟨(R u7 Z1986 7),(R (R Z5959 u4 4) u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2952 121),Z7089,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4407 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1372 91),Z5260,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R Z6716 u4 4) u68 68),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3376,(R Z7562 u44 44),Z3376,Z3376⟩⟩,⟨⟨Z687,(R Z4614 u107 107),Z687,Z687⟩,⟨Z1640,Z5587,Z1640,Z1640⟩,⟨Z2499,(R (R (R Z6796 u4 4) u28 28) u68 68),Z2499,Z2499⟩,Z3617⟩,⟨⟨(R u65 Z851 65),(R Z4820 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1824,Z5696,Z1824,Z1824⟩,⟨(R Z2664 u123 123),(R (R Z6881 u4 4) u68 68),(R Z2664 u123 123),(R Z2664 u123 123)⟩,Z3806⟩⟩,⟨⟨⟨Z288,Z4091,Z288,Z288⟩,⟨(R u7 Z1132 7),(R Z5013 u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),(R (R Z6023 u4 4) u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3115,Z7165,Z3115,Z3115⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4447,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R Z1472 u30 30),Z5287,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2344 u125 125),(R (R Z6735 u4 4) u68 68),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3445,(R Z7650 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z714 7),(R Z4658 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1666 1),(R Z5612 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2530,(R (R (R Z6814 u4 4) u44 44) u68 68),Z2530,Z2530⟩,Z3668⟩,⟨⟨Z909,(R (R Z4840 u76 76) u107 107),Z909,Z909⟩,⟨(R Z1870 u68 68),Z5745,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u56 (R u20 Z2684 20) 56),Z6926,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3866,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z915 u90 90),(R (R Z4845 u76 76) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1885,(R (R Z5756 u106 106) u107 107),Z1885,Z1885⟩,⟨Z2706,Z6939,Z2706,Z2706⟩⟩,⟨⟨Z293,(R Z4107 u117 117),Z293,Z293⟩,⟨(R u7 Z1143 7),(R Z5019 u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 Z2044 56),Z6095,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z3120 u123 123),Z7227,(R Z3120 u123 123),(R Z3120 u123 123)⟩⟩,⟨⟨Z500,(R Z4455 u117 117),Z500,Z500⟩,⟨Z1490,Z5301,Z1490,Z1490⟩,⟨(R u126 Z2382 126),(R (R Z6740 u4 4) u68 68),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3454,Z7687,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z723 7),Z4675,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),(R Z5619 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),(R (R (R Z6819 u4 4) u28 28) u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3976 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R (R Z4871 u76 76) u107 107),Z1023,Z1023⟩,⟨Z1928,(R Z5791 u107 107),Z1928,Z1928⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6999 u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z328 71),Z4231,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u56 Z1191 56),(R Z5043 u117 117),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2082 u120 120),(R Z6311 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u127 Z3245 127),(R Z7303 u44 44),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z631,Z4536,Z631,Z631⟩,⟨(R Z1574 u27 27),(R Z5528 u117 117),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2431,(R (R Z6757 u4 4) u68 68),Z2431,Z2431⟩,⟨Z3524,(R (R Z7755 u28 28) u44 44),Z3524,Z3524⟩⟩,⟨⟨Z777,(R Z4740 u76 76),Z777,Z777⟩,⟨Z1744,(R Z5654 u107 107),Z1744,Z1744⟩,⟨Z2607,(R (R (R Z6842 u4 4) u28 28) u68 68),Z2607,Z2607⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4012 u76 76) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1079,(R Z4927 u106 106),Z1079,Z1079⟩,⟨Z1968,Z5830,Z1968,Z1968⟩,⟨(R u57 Z2939 57),Z7074,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4383 u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5240,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2204,Z6611,Z2204,Z2204⟩,⟨Z3319,Z7506,Z3319,Z3319⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4583 u106 106),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u127 (R u91 Z1597 91) 127),Z5560,(R u127 (R u91 Z1597 91) 127),(R u127 (R u91 Z1597 91) 127)⟩,⟨Z2485,(R (R (R Z6783 u4 4) u28 28) u68 68),Z2485,Z2485⟩,Z3594⟩,⟨⟨(R Z810 u76 76),(R Z4777 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1788,(R (R Z5676 u107 107) u117 117),Z1788,Z1788⟩,⟨Z2642,(R (R (R Z6865 u4 4) u44 44) u68 68),Z2642,Z2642⟩,Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4056,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1115,(R Z4992 u106 106),Z1115,Z1115⟩,⟨(R u7 Z1995 7),(R (R Z5978 u4 4) u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z7118 u28 28),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u65 Z430 65),Z4422,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z5269 u106 106),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R Z2318 u46 46),(R (R (R Z6721 u4 4) u28 28) u68 68),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3385,Z7612,Z3385,Z3385⟩⟩,⟨⟨Z695,Z4627,Z695,Z695⟩,⟨Z1649,Z5593,Z1649,Z1649⟩,⟨Z2504,(R (R Z6803 u4 4) u68 68),Z2504,Z2504⟩,Z3633⟩,⟨⟨Z864,(R Z4827 u76 76),Z864,Z864⟩,⟨Z1845,(R (R Z5713 u106 106) u117 117),Z1845,Z1845⟩,⟨(R u56 Z2671 56),Z6894,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3875,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z943 u27 27),(R Z4852 u76 76),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1897,(R (R Z5764 u106 106) u117 117),Z1897,Z1897⟩,⟨(R Z2716 u84 84),Z6951,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z297,Z4116,Z297,Z297⟩,⟨(R u7 Z1149 7),(R Z5024 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2052,Z6110,Z2052,Z2052⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),Z7270,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4478 u107 107),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R Z1498 u125 125),Z5510,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 Z2394 126),(R (R (R Z6744 u4 4) u44 44) u68 68),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3469,(R Z7695 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z740 71),Z4686,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1701 65),Z5625,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z6826 u4 4) u68 68),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3993 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1044,(R Z4878 u76 76),Z1044,Z1044⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5802 u107 107),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u56 Z2832 56),(R Z7032 u44 44),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 Z332 71),Z4236,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z5224,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u57 Z2091 57),(R Z6362 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),Z7337,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨Z644,(R (R Z4554 u106 106) u107 107),Z644,Z644⟩,⟨Z1582,Z5540,Z1582,Z1582⟩,⟨(R u127 Z2443 127),(R (R Z6761 u4 4) u68 68),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3531,(R Z7768 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z787,(R Z4744 u76 76),Z787,Z787⟩,⟨Z1757,Z5661,Z1757,Z1757⟩,⟨Z2612,(R (R (R Z6846 u4 4) u28 28) u68 68),Z2612,Z2612⟩,Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4020 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4935,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1973,(R Z5848 u117 117),Z1973,Z1973⟩,⟨(R u57 Z2943 57),(R Z7078 u44 44),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4388 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5249 u107 107),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2213 u44 44),Z6683,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3326,Z7516,Z3326,Z3326⟩⟩,⟨⟨Z679,(R Z4594 u107 107),Z679,Z679⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5566,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2489,(R (R Z6788 u4 4) u68 68),Z2489,Z2489⟩,Z3608⟩,⟨⟨(R u1 Z825 1),(R Z4813 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1814,(R Z5683 u117 117),Z1814,Z1814⟩,⟨Z2649,(R (R Z6869 u4 4) u68 68),Z2649,Z2649⟩,Z3782⟩⟩,⟨⟨⟨Z262,Z4071,Z262,Z262⟩,⟨Z1121,(R Z4998 u117 117),Z1121,Z1121⟩,⟨(R u71 Z2012 71),(R (R Z5998 u4 4) u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3021 57),(R Z7135 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u26 Z450 26),(R Z4432 u106 106),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u91 Z1427 91),(R Z5275 u106 106),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2323,(R (R Z6726 u4 4) u68 68),Z2323,Z2323⟩,⟨Z3422,(R Z7628 u44 44),Z3422,Z3422⟩⟩,⟨⟨Z701,Z4643,Z701,Z701⟩,⟨Z1653,(R Z5599 u107 107),Z1653,Z1653⟩,⟨(R u57 Z2509 57),(R (R Z6807 u4 4) u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3647⟩,⟨⟨(R u20 Z877 20),(R Z4831 u76 76),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1856,Z5725,Z1856,Z1856⟩,⟨(R u56 Z2677 56),Z6899,(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z966 u84 84),(R (R Z4860 u76 76) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1908,(R (R Z5770 u106 106) u117 117),Z1908,Z1908⟩,⟨Z2735,(R Z6972 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z319 71),(R Z4215 u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),Z5030,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2067,(R Z6130 u28 28),Z2067,Z2067⟩,⟨(R u126 Z3203 126),Z7281,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z599,(R Z4498 u117 117),Z599,Z599⟩,⟨(R u126 Z1536 126),Z5515,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2406,(R (R Z6748 u4 4) u68 68),Z2406,Z2406⟩,⟨Z3505,Z7716,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z748 71),Z4703,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1717,Z5630,Z1717,Z1717⟩,⟨Z2589,(R (R Z6833 u4 4) u68 68),Z2589,Z2589⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3998 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1051,(R Z4884 u76 76),Z1051,Z1051⟩,⟨Z1954,(R (R Z5812 u107 107) u117 117),Z1954,Z1954⟩,⟨(R u56 Z2888 56),Z7056,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z337 7),Z4245,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5229,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u57 Z2102 57),Z6470,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z7360 u28 28),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨Z651,(R Z4564 u106 106),Z651,Z651⟩,⟨(R u127 (R u91 Z1586 91) 127),(R Z5545 u106 106),(R u127 (R u91 Z1586 91) 127),(R u127 (R u91 Z1586 91) 127)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z6766 u4 4) u68 68),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3564,Z7815,Z3564,Z3564⟩⟩,⟨⟨Z799,(R Z4749 u76 76),Z799,Z799⟩,⟨(R Z1762 u106 106),(R Z5666 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2623,(R (R Z6856 u4 4) u68 68),Z2623,Z2623⟩,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4030 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1103,Z4979,Z1103,Z1103⟩,⟨Z1977,Z5931,Z1977,Z1977⟩,⟨(R u57 Z2947 57),Z7083,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4400,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u91 Z1368 91),Z5256,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R Z6713 u4 4) u68 68),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3372,(R Z7529 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z683,(R Z4603 u107 107),Z683,Z683⟩,⟨Z1635,Z5575,Z1635,Z1635⟩,⟨Z2495,(R (R Z6793 u4 4) u68 68),Z2495,Z2495⟩,Z3614⟩,⟨⟨(R u65 Z845 65),(R (R Z4817 u76 76) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,Z5691,Z1818,Z1818⟩,⟨(R Z2660 u123 123),(R (R Z6876 u4 4) u68 68),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3801⟩⟩,⟨⟨⟨Z269,(R Z4084 u106 106),Z269,Z269⟩,⟨Z1126,Z5006,Z1126,Z1126⟩,⟨(R u71 Z2019 71),(R (R (R Z6014 u4 4) u44 44) u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7154 u44 44),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z459 26),Z4440,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R Z1469 u30 30),(R Z5283 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2336,(R (R Z6732 u4 4) u68 68),Z2336,Z2336⟩,⟨Z3430,(R Z7639 u44 44),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z707 7),Z4654,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1657,(R Z5609 u106 106),Z1657,Z1657⟩,⟨(R u57 Z2522 57),(R (R Z6811 u4 4) u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3661⟩,⟨⟨(R u26 Z882 26),(R Z4836 u76 76),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1867 u68 68),Z5736,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u20 Z2681 20),Z6920,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3931,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z983 20),(R (R (R Z4864 u76 76) u106 106) u117 117),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z1922 u117 117),(R Z5781 u106 106),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R Z2744 u54 54),(R Z6988 u44 44),(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u71 Z324 71),Z4223,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),Z5036,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2077 u120 120),Z6271,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3207 126),Z7295,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z621,(R Z4518 u107 107),Z621,Z621⟩,⟨(R Z1547 u90 90),Z5521,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2426 u63 63),(R (R Z6752 u4 4) u68 68),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3512,(R Z7743 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z768,(R Z4734 u76 76),Z768,Z768⟩,⟨Z1729,Z5636,Z1729,Z1729⟩,⟨Z2598,(R (R Z6838 u4 4) u68 68),Z2598,Z2598⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4006 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1073 u117 117),(R Z4892 u76 76),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1962,Z5821,Z1962,Z1962⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z7066,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4370,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5236,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z6554 u28 28) u44 44),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3302 126),(R Z7451 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z657,(R Z4571 u106 106),Z657,Z657⟩,⟨(R u91 Z1591 91),(R Z5552 u107 107),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z6775 u4 4) u44 44) u68 68),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3570,Z7840,Z3570,Z3570⟩⟩,⟨⟨(R Z806 u76 76),(R Z4773 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1770,(R Z5672 u107 107),Z1770,Z1770⟩,⟨Z2634,(R (R Z6860 u4 4) u68 68),Z2634,Z2634⟩,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4043 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1109,Z4985,Z1109,Z1109⟩,⟨(R u7 Z1987 7),(R (R Z5962 u4 4) u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2953 121),Z7093,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4408 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1373 91),Z5261,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z6717 u4 4) u68 68),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3378,Z7571,Z3378,Z3378⟩⟩,⟨⟨Z689,(R Z4615 u107 107),Z689,Z689⟩,⟨Z1642,(R Z5588 u106 106),Z1642,Z1642⟩,⟨Z2500,(R (R Z6798 u4 4) u68 68),Z2500,Z2500⟩,Z3618⟩,⟨⟨(R u65 Z853 65),(R Z4821 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1830,(R Z5698 u117 117),Z1830,Z1830⟩,⟨(R Z2665 u123 123),(R (R Z6883 u4 4) u68 68),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3808⟩⟩,⟨⟨⟨Z289,Z4095,Z289,Z289⟩,⟨(R u7 Z1135 7),(R Z5014 u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2030,(R (R Z6026 u4 4) u68 68),Z2030,Z2030⟩,⟨Z3116,(R Z7168 u44 44),Z3116,Z3116⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z4450,(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1476,(R Z5288 u117 117),Z1476,Z1476⟩,⟨(R Z2345 u125 125),(R (R Z6736 u4 4) u68 68),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3446,Z7672,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z716 7),(R Z4659 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1669 1),(R (R Z5613 u106 106) u117 117),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u121 Z2535 121),(R (R Z6815 u4 4) u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3671⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4841 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1871,(R Z5748 u117 117),Z1871,Z1871⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z6928 u44 44),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3868,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4847 u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1893,(R (R Z5759 u106 106) u107 107),Z1893,Z1893⟩,⟨(R Z2713 u120 120),Z6940,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z294,Z4113,Z294,Z294⟩,⟨(R u7 Z1145 7),(R Z5021 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u56 Z2047 56),Z6102,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7250 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z514 u27 27),Z4462,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1495 u125 125),Z5305,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u126 Z2384 126),(R (R Z6741 u4 4) u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3455,(R Z7690 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u71 Z733 71),Z4676,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1695 65),(R Z5620 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2556 u117 117),(R (R Z6821 u4 4) u68 68),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3982 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1032,(R (R Z4874 u76 76) u107 107),Z1032,Z1032⟩,⟨Z1931,(R Z5794 u107 107),Z1931,Z1931⟩,⟨Z2825,Z7016,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z329 71),Z4232,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u20 Z1193 20),Z5045,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2083,Z6331,Z2083,Z2083⟩,⟨(R u127 Z3246 127),Z7305,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z632,(R Z4539 u117 117),Z632,Z632⟩,⟨(R (R Z1578 u27 27) u63 63),Z5530,(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨(R u127 Z2435 127),(R (R Z6758 u4 4) u68 68),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3527,(R Z7761 u28 28),Z3527,Z3527⟩⟩,⟨⟨Z778,(R (R Z4741 u76 76) u106 106),Z778,Z778⟩,⟨Z1750,Z5655,Z1750,Z1750⟩,⟨Z2608,(R (R (R Z6843 u4 4) u28 28) u68 68),Z2608,Z2608⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4014 u76 76) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1082,Z4930,Z1082,Z1082⟩,⟨Z1969,(R Z5833 u117 117),Z1969,Z1969⟩,⟨(R u57 Z2940 57),Z7075,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4384 u106 106),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5241,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2207,(R Z6639 u44 44),Z2207,Z2207⟩,⟨Z3321,(R Z7508 u44 44),Z3321,Z3321⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4584 u106 106),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u127 (R u91 Z1598 91) 127),Z5561,(R u127 (R u91 Z1598 91) 127),(R u127 (R u91 Z1598 91) 127)⟩,⟨Z2486,(R (R Z6785 u4 4) u68 68),Z2486,Z2486⟩,Z3595⟩,⟨⟨(R u1 Z814 1),(R Z4778 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1791,(R Z5678 u107 107),Z1791,Z1791⟩,⟨Z2643,(R (R Z6866 u4 4) u68 68),Z2643,Z2643⟩,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4066,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1116,(R Z4993 u107 107),Z1116,Z1116⟩,⟨(R u7 Z1997 7),(R (R Z5982 u4 4) u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7122,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4427,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z5270 u106 106),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R Z2319 u46 46),(R (R Z6723 u4 4) u68 68),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3386,Z7613,Z3386,Z3386⟩⟩,⟨⟨Z696,Z4628,Z696,Z696⟩,⟨Z1650,(R Z5594 u117 117),Z1650,Z1650⟩,⟨Z2505,(R (R Z6804 u4 4) u68 68),Z2505,Z2505⟩,Z3635⟩,⟨⟨(R u26 Z869 26),(R (R Z4828 u76 76) u106 106),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1846,(R Z5715 u106 106),Z1846,Z1846⟩,⟨(R u56 Z2672 56),Z6895,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3876,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z954 91),(R Z4853 u76 76),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1898,(R Z5766 u106 106),Z1898,Z1898⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6955 u44 44),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z298,Z4204,Z298,Z298⟩,⟨(R u71 Z1158 71),(R (R Z5025 u107 107) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2057,Z6111,Z2057,Z2057⟩,⟨(R u126 Z3200 126),(R Z7274 u44 44),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4480 u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1499 u125 125),(R Z5511 u106 106),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2396 u106 106),(R (R Z6745 u4 4) u68 68),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3470,Z7698,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z742 71),Z4687,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),Z5626,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2584 u58 58),(R (R Z6827 u4 4) u68 68),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3994 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1046,(R (R Z4879 u76 76) u117 117),Z1046,Z1046⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5805 u107 107),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u127 Z2868 127),Z7034,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4238 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1210,(R Z5225 u106 106),Z1210,Z1210⟩,⟨(R u57 Z2093 57),(R Z6386 u44 44),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),(R Z7339 u44 44),(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨Z646,(R (R Z4555 u106 106) u107 107),Z646,Z646⟩,⟨(R u127 Z1583 127),(R (R Z5542 u106 106) u107 107),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2449 u107 107),(R (R Z6762 u4 4) u68 68),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3533,(R Z7792 u44 44),Z3533,Z3533⟩⟩,⟨⟨Z788,(R Z4745 u76 76),Z788,Z788⟩,⟨(R Z1759 u106 106),(R (R Z5663 u106 106) u107 107),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2613,(R (R (R Z6847 u4 4) u28 28) u68 68),Z2613,Z2613⟩,Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4022 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4969 u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1974,Z5855,Z1974,Z1974⟩,⟨(R u57 Z2944 57),Z7079,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4391,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5250,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2215,(R Z6691 u44 44),Z2215,Z2215⟩,⟨Z3333,(R Z7518 u44 44),Z3333,Z3333⟩⟩,⟨⟨Z680,(R Z4595 u107 107),Z680,Z680⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5568 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2490,(R (R (R Z6789 u4 4) u44 44) u68 68),Z2490,Z2490⟩,Z3609⟩,⟨⟨(R u1 Z827 1),(R Z4814 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1815 u107 107),Z5685,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2651,(R (R (R Z6870 u4 4) u44 44) u68 68),Z2651,Z2651⟩,Z3783⟩⟩,⟨⟨⟨Z265,Z4076,Z265,Z265⟩,⟨Z1123,Z5000,Z1123,Z1123⟩,⟨(R u71 Z2013 71),(R (R Z6002 u4 4) u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3032 57),Z7146,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u26 Z452 26),(R Z4434 u107 107),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5277 u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2325,(R (R (R Z6727 u4 4) u44 44) u68 68),Z2325,Z2325⟩,⟨Z3424,Z7634,Z3424,Z3424⟩⟩,⟨⟨Z702,Z4644,Z702,Z702⟩,⟨Z1654,(R Z5604 u117 117),Z1654,Z1654⟩,⟨(R u57 Z2512 57),(R (R (R Z6808 u4 4) u28 28) u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3651⟩,⟨⟨(R u26 (R u20 Z878 20) 26),(R Z4832 u76 76),(R u26 (R u20 Z878 20) 26),(R u26 (R u20 Z878 20) 26)⟩,⟨Z1858,Z5726,Z1858,Z1858⟩,⟨(R u56 Z2678 56),Z6900,(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z971 20),(R (R Z4861 u76 76) u106 106),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1919,(R Z5772 u106 106),Z1919,Z1919⟩,⟨(R Z2740 u54 54),Z6976,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4216 u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),Z5031,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2069,(R Z6154 u44 44),Z2069,Z2069⟩,⟨(R u126 Z3204 126),Z7285,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z609,(R Z4499 u117 117),Z609,Z609⟩,⟨(R u126 Z1541 126),Z5516,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2422 u63 63),(R (R Z6749 u4 4) u68 68),(R Z2422 u63 63),(R Z2422 u63 63)⟩,⟨Z3506,Z7721,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z749 71),Z4704,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1723,Z5632,Z1723,Z1723⟩,⟨Z2590,(R (R Z6834 u4 4) u68 68),Z2590,Z2590⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3999 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1054,(R (R Z4885 u76 76) u117 117),Z1054,Z1054⟩,⟨Z1955,Z5817,Z1955,Z1955⟩,⟨(R u56 Z2897 56),(R Z7058 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u7 Z338 7),Z4246,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5231 u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2126 121),(R Z6495 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7364,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z652,(R Z4566 u106 106),Z652,Z652⟩,⟨(R u127 Z1588 127),(R (R Z5547 u106 106) u117 117),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z6767 u4 4) u68 68),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3566,Z7821,Z3566,Z3566⟩⟩,⟨⟨Z800,(R Z4770 u76 76),Z800,Z800⟩,⟨(R Z1763 u106 106),(R Z5667 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2629,(R (R Z6857 u4 4) u68 68),Z2629,Z2629⟩,Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4035 u76 76) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1105,(R Z4981 u106 106),Z1105,Z1105⟩,⟨(R u7 Z1981 7),(R (R Z5954 u4 4) u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u57 Z2948 57) u58 58),Z7084,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u65 Z415 65),Z4403,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1369 91),(R Z5258 u106 106),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R Z6714 u4 4) u68 68),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3373,Z7541,Z3373,Z3373⟩⟩,⟨⟨Z684,(R Z4604 u107 107),Z684,Z684⟩,⟨Z1637,Z5579,Z1637,Z1637⟩,⟨Z2497,(R (R Z6794 u4 4) u68 68),Z2497,Z2497⟩,Z3615⟩,⟨⟨(R u65 Z847 65),(R Z4818 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1819,Z5693,Z1819,Z1819⟩,⟨(R Z2661 u123 123),(R (R (R Z6878 u4 4) u44 44) u68 68),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3803⟩⟩,⟨⟨⟨Z270,(R Z4086 u107 107),Z270,Z270⟩,⟨Z1127,(R Z5008 u117 117),Z1127,Z1127⟩,⟨(R u71 Z2021 71),(R (R (R Z6015 u4 4) u44 44) u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7156,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z460 26),Z4442,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R Z1470 u30 30),Z5285,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2339,(R (R Z6733 u4 4) u68 68),Z2339,Z2339⟩,⟨Z3433,Z7640,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z710 7),Z4655,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1658,(R Z5610 u106 106),Z1658,Z1658⟩,⟨(R u57 Z2524 57),(R (R Z6812 u4 4) u68 68),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3663⟩,⟨⟨(R u26 Z884 26),(R Z4838 u76 76),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R Z1868 u68 68),Z5738,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u20 Z2682 20),(R Z6922 u28 28),(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3939 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u20 (R Z991 u4 4) 20) u28 28),(R (R Z4866 u76 76) u106 106),(R (R u20 (R Z991 u4 4) 20) u28 28),(R (R u20 (R Z991 u4 4) 20) u28 28)⟩,⟨(R Z1923 u117 117),(R (R Z5784 u106 106) u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 Z2815 126),(R Z6993 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4227,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),Z5037,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2079 u120 120),Z6275,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3208 126),(R Z7297 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z626,Z4526,Z626,Z626⟩,⟨Z1553,(R Z5523 u107 107),Z1553,Z1553⟩,⟨(R Z2427 u63 63),(R (R Z6753 u4 4) u68 68),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3515,(R Z7746 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z770,(R Z4737 u76 76),Z770,Z770⟩,⟨Z1735,(R Z5639 u117 117),Z1735,Z1735⟩,⟨Z2599,(R (R (R Z6839 u4 4) u28 28) u68 68),Z2599,Z2599⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4007 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1075 u117 117),(R Z4896 u76 76),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1963,Z5823,Z1963,Z1963⟩,⟨(R (R u56 Z2903 56) u64 64),Z7067,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),Z4371,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1235,(R Z5237 u106 106),Z1235,Z1235⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z6555 u28 28) u44 44),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3303 126),(R Z7470 u44 44),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z663,(R (R Z4575 u106 106) u117 117),Z663,Z663⟩,⟨(R u127 (R u91 Z1592 91) 127),(R Z5554 u107 107),(R u127 (R u91 Z1592 91) 127),(R u127 (R u91 Z1592 91) 127)⟩,⟨Z2481,(R (R Z6779 u4 4) u68 68),Z2481,Z2481⟩,⟨Z3589,(R Z7844 u44 44),Z3589,Z3589⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4774 u76 76) u106 106),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1773,(R Z5673 u107 107),Z1773,Z1773⟩,⟨Z2635,(R (R Z6861 u4 4) u68 68),Z2635,Z2635⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4044 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1112,Z4986,Z1112,Z1112⟩,⟨(R u7 Z1990 7),(R (R Z5963 u4 4) u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),Z7107,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4414,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1375 91),Z5262,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2295,(R (R Z6718 u4 4) u68 68),Z2295,Z2295⟩,⟨Z3380,Z7577,Z3380,Z3380⟩⟩,⟨⟨Z690,(R Z4616 u107 107),Z690,Z690⟩,⟨Z1643,(R Z5589 u107 107),Z1643,Z1643⟩,⟨Z2501,(R (R Z6799 u4 4) u68 68),Z2501,Z2501⟩,Z3619⟩,⟨⟨(R u65 Z854 65),(R (R Z4822 u76 76) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1839 u44 44),Z5700,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2666,Z6889,Z2666,Z2666⟩,Z3809⟩⟩,⟨⟨⟨Z290,Z4098,Z290,Z290⟩,⟨(R u7 Z1137 7),(R Z5015 u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u56 Z2036 56),Z6031,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3117,Z7170,Z3117,Z3117⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z4451,(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1484,Z5290,Z1484,Z1484⟩,⟨(R Z2346 u125 125),(R (R Z6737 u4 4) u68 68),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3447,(R Z7674 u44 44),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z719 7),Z4666,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),(R Z5615 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2541 121),(R (R Z6816 u4 4) u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3672⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4842 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1874,(R (R Z5753 u106 106) u107 107),Z1874,Z1874⟩,⟨Z2694,Z6930,Z2694,Z2694⟩,Z3862⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31847 ok31847)
