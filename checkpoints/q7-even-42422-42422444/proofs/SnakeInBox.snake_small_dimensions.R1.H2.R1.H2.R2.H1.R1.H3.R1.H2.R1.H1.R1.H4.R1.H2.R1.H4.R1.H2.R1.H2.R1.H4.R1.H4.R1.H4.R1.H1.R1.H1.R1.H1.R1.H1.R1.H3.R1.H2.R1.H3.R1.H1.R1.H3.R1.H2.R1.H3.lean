import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s26777 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109960223064118) (lf 57349) (lf 57349)) (node (lf 12953329823) (lf 123151745466422) (lf 12953329823) (lf 12953329823)) (node (lf 972891882211819716) (lf 6493929530858903093260) (lf 972891882211819716) (lf 972891882211819716)) (lf 136905708208312)) (node (node (lf 13490069641) (lf 7114244107) (lf 13490069641) (lf 13490069641)) (node (lf 57727649128485) (lf 1117002666804592712) (lf 57727649128485) (lf 57727649128485)) (node (lf 6107619411) (lf 936830093333495828) (lf 6107619411) (lf 6107619411)) (lf 3277089)) (node (node (lf 11879587985) (lf 9150566931048665137180) (lf 11879587985) (lf 11879587985)) (node (lf 3691405347) (lf 7231754255613330292744) (lf 3691405347) (lf 3691405347)) (node (lf 15101321435) (lf 6494019616045590200356) (lf 15101321435) (lf 15101321435)) (lf 3391829)) (node (node (lf 85232590957989897477251082) (lf 123151745204268) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13624713411) (lf 8191102041038283653128) (lf 13624713411) (lf 13624713411)) (node (lf 66527500755017) (lf 118759605272624) (lf 66527500755017) (lf 66527500755017)) (lf 3383707))) (node (node (node (lf 1597573) (lf 102263641784378) (lf 1597573) (lf 1597573)) (node (lf 2885984291) (lf 1117019159478976566) (lf 2885984291) (lf 2885984291)) (node (lf 119860392116362) (lf 7010501415318493364236) (lf 119860392116362) (lf 119860392116362)) (lf 3227907)) (node (node (lf 86321394720901) (lf 1117015861950873696) (lf 86321394720901) (lf 86321394720901)) (node (lf 102266259726474) (lf 1008926169741606998) (lf 102266259726474) (lf 102266259726474)) (node (lf 119311307415701) (lf 118759605059606) (lf 119311307415701) (lf 119311307415701)) (lf 3457325)) (node (node (lf 1220629) (lf 105557411676200) (lf 1220629) (lf 1220629)) (node (lf 34638576050203) (lf 8191020976244990836744) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709622460577) (lf 909828290805055524) (lf 123709622460577) (lf 123709622460577)) (lf 3375457)) (node (node (lf 15944730714125) (lf 109957874253868) (lf 15944730714125) (lf 15944730714125)) (node (lf 6778691653) (lf 882806691161735176) (lf 6778691653) (lf 6778691653)) (node (lf 1648378493358686254) (lf 118761215950928) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 85771235803164))) (node (node (node (lf 4630585349) (lf 105562176831552) (lf 4630585349) (lf 4630585349)) (node (lf 6778298403) (lf 8486457142587358347328) (lf 6778298403) (lf 6778298403)) (node (lf 6375989323) (lf 882782499758440460) (lf 6375989323) (lf 6375989323)) (lf 3178765)) (node (node (lf 1187975) (lf 85765531172892) (lf 1187975) (lf 1187975)) (node (lf 7449468971) (lf 1117012562409193562) (lf 7449468971) (lf 7449468971)) (node (lf 136904298930389) (lf 6494019610548032061466) (lf 136904298930389) (lf 136904298930389)) (lf 3522871)) (node (node (lf 47832447049751) (lf 105560230330408) (lf 47832447049751) (lf 47832447049751)) (node (lf 35738356211759) (lf 972862191034384392) (lf 35738356211759) (lf 35738356211759)) (node (lf 57731139018789) (lf 972874287675736102) (lf 57731139018789) (lf 57731139018789)) (lf 3441003)) (node (node (lf 2214846487) (lf 1035947767908483116) (lf 2214846487) (lf 2214846487)) (node (lf 98531217821735768226848774) (lf 7453376393276635529224) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1007715) (lf 972891882009526342) (lf 1007715) (lf 1007715)) (lf 116557292929064))) (node (node (node (lf 73735) (lf 116557292945492) (lf 73735) (lf 73735)) (node (lf 88858040197222780681601030) (lf 8265096218100487585864) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6510223439) (lf 6494001592850987663380) (lf 6510223439) (lf 6510223439)) (lf 3227927)) (node (node (lf 2214731789) (lf 85769020948508) (lf 2214731789) (lf 2214731789)) (node (lf 35737416622125) (lf 747680009770287126) (lf 35737416622125) (lf 35737416622125)) (node (lf 122610245066955) (lf 7305676353091263610912) (lf 122610245066955) (lf 122610245066955)) (lf 3293511)) (node (node (lf 12416360585) (lf 1035947767908483112) (lf 12416360585) (lf 12416360585)) (node (lf 175926223028256) (lf 6493992579054663139336) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407143526599) (lf 8191246172719034187814) (lf 131407143526599) (lf 131407143526599)) (lf 3375481)) (node (node (lf 14966579355) (lf 105560230330422) (lf 14966579355) (lf 14966579355)) (node (lf 57729796874309) (lf 6124985642184786214924) (lf 57729796874309) (lf 57729796874309)) (lf 8121147479) (lf 102263909990444)))) (node (node (node (node (lf 548869) (lf 9328836662) (lf 548869) (lf 548869)) (node (lf 12953329821) (lf 136347495612470) (lf 12953329821) (lf 12953329821)) (node (lf 972891882211819656) (lf 828747003226963980) (lf 972891882211819656) (lf 972891882211819656)) (lf 3113082)) (node (node (lf 221195) (lf 119855827943514) (lf 221195) (lf 221195)) (node (lf 10920940892388331929636) (lf 8265123246295321624660) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14698586323) (lf 828750302432985110) (lf 14698586323) (lf 14698586323)) (lf 3227943)) (node (node (lf 1204243) (lf 1035913683316555804) (lf 1204243) (lf 1204243)) (node (lf 20669939748) (lf 630578721601978376) (lf 20669939748) (lf 20669939748)) (node (lf 14967070927) (lf 7453250307880231714852) (lf 14967070927) (lf 14967070927)) (lf 3539285)) (node (node (lf 120407060603027) (lf 102261292744748) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161600707) (lf 7231889363602151653384) (lf 14161600707) (lf 14161600707)) (node (lf 66527500738601) (lf 891817192172601406) (lf 66527500738601) (lf 66527500738601)) (lf 109960223064075))) (node (node (node (lf 1597575) (lf 1035930177937129530) (lf 1597575) (lf 1597575)) (node (lf 11208532131) (lf 900822186766958650) (lf 11208532131) (lf 11208532131)) (node (lf 5033730061) (lf 738667311682322444) (lf 5033730061) (lf 5033730061)) (lf 3318163)) (node (node (lf 85771571798154) (lf 7114358795) (lf 85771571798154) (lf 85771571798154)) (node (lf 24741897609229) (lf 123152013983830) (lf 24741897609229) (lf 24741897609229)) (node (lf 117112082825364) (lf 891795196571336726) (lf 117112082825364) (lf 117112082825364)) (lf 3211569)) (node (node (lf 46731190509573) (lf 123151745204264) (lf 46731190509573) (lf 46731190509573)) (node (lf 105015911276715) (lf 828744803935240200) (lf 105015911276715) (lf 105015911276715)) (node (lf 1013431976446263456) (lf 101166076461092) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3514795)) (node (node (lf 1279038238836817932) (lf 981901273039798316) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 109964384813188) (lf 999900281473581064) (lf 109964384813188) (lf 109964384813188)) (node (lf 1958095) (lf 882809987549134910) (lf 1958095) (lf 1958095)) (lf 1116978478555529244))) (node (node (node (lf 4630814725) (lf 109960223178824) (lf 4630814725) (lf 4630814725)) (node (lf 3020201989) (lf 105559827857472) (lf 3020201989) (lf 3020201989)) (node (lf 7449862223) (lf 8781559983183671934988) (lf 7449862223) (lf 7449862223)) (lf 3162383)) (node (node (lf 1302667) (lf 85768618180636) (lf 1302667) (lf 1302667)) (node (lf 11879702699) (lf 123152416669792) (lf 11879702699) (lf 11879702699)) (node (lf 16711885013) (lf 7674611231267590848538) (lf 16711885013) (lf 16711885013)) (lf 3277119)) (node (node (lf 86871553228934) (lf 1035937872303685672) (lf 86871553228934) (lf 86871553228934)) (node (lf 11732417495893935570974) (lf 6493974564656153624584) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1603338648727093284) (lf 891813892429758502) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3162479)) (node (node (lf 4228112411) (lf 123152416636972) (lf 4228112411) (lf 4228112411)) (node (lf 927851487757353094) (lf 891787499989942280) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 811059) (lf 118761215295568) (lf 811059) (lf 811059)) (lf 119856096297000))) (node (node (node (lf 1122439) (lf 116554944118791) (lf 1122439) (lf 1122439)) (node (lf 95668720124038) (lf 1008916274136924232) (lf 95668720124038) (lf 95668720124038)) (node (lf 123709085573321) (lf 972868788909555732) (lf 123709085573321) (lf 123709085573321)) (lf 3162395)) (node (node (lf 3288473609) (lf 900805693153017884) (lf 3288473609) (lf 3288473609)) (node (lf 35737416605713) (lf 118757994225696) (lf 35737416605713) (lf 35737416605713)) (node (lf 122060489244826) (lf 7305766425083811184672) (lf 122060489244826) (lf 122060489244826)) (lf 3195211)) (node (node (lf 14563942537) (lf 123152416636968) (lf 14563942537) (lf 14563942537)) (node (lf 106115691323553) (lf 7453223270889304653832) (lf 106115691323553) (lf 106115691323553)) (node (lf 135805726941351) (lf 972891879862042662) (lf 135805726941351) (lf 135805726941351)) (lf 3473785)) (node (node (lf 8191210140627843104918) (lf 1008916274136809526) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12101532530700077023300) (lf 7010429357724455305228) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 7986667575) (lf 119856096297004)))) (node (node (node (node (lf 286739) (lf 123154631229494) (lf 286739) (lf 286739)) (node (lf 123708011454621) (lf 1117012562409111606) (lf 123708011454621) (lf 123708011454621)) (node (lf 6107521091) (lf 8781343810401557757964) (lf 6107521091) (lf 6107521091)) (lf 16040845503)) (node (node (lf 1269899) (lf 119853881704459) (lf 1269899) (lf 1269899)) (node (lf 32438613270563) (lf 1008922871877861460) (lf 32438613270563) (lf 32438613270563)) (node (lf 1744981) (lf 6493992586751244533782) (lf 1744981) (lf 1744981)) (lf 3457321)) (node (node (lf 10403094675) (lf 105557411594280) (lf 10403094675) (lf 10403094675)) (node (lf 34638307581975) (lf 6051198663690790535176) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332689952801) (lf 765702103586127908) (lf 53332689952801) (lf 53332689952801)) (lf 3359067)) (node (node (lf 6862900449933387776138) (lf 105558888153132) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8338874188302428700867) (lf 828759097586614280) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13282196222757367775272) (lf 936856486981271620) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 85771235426332))) (node (node (node (lf 1335443) (lf 1116994971498381370) (lf 1335443) (lf 1335443)) (node (lf 11476983971) (lf 1116994970223149114) (lf 11476983971) (lf 11476983971)) (node (lf 182523896823820) (lf 828755799320117260) (lf 182523896823820) (lf 182523896823820)) (lf 3547567)) (node (node (lf 385041) (lf 136347495727115) (lf 385041) (lf 385041)) (node (lf 1351104630041640972) (lf 7114358870) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 47834326425623) (lf 7305631313796454940698) (lf 47834326425623) (lf 47834326425623)) (lf 3391797)) (node (node (lf 14295408787) (lf 900822184887795752) (lf 14295408787) (lf 14295408787)) (node (lf 104466155454634) (lf 675614717875765256) (lf 104466155454634) (lf 104466155454634)) (node (lf 7181475939) (lf 7305793448880598712356) (lf 7181475939) (lf 7181475939)) (lf 3424613)) (node (node (lf 86322065875085) (lf 1117009263874179116) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 7674701293364533772296) (lf 1630279) (lf 1630279)) (node (lf 1958065) (lf 972886384317087812) (lf 1958065) (lf 1958065)) (lf 9060139048))) (node (node (node (lf 10000375941) (lf 109960223293512) (lf 10000375941) (lf 10000375941)) (node (lf 11074289796) (lf 8486484164185122619456) (lf 11074289796) (lf 11074289796)) (node (lf 16040730831) (lf 7305604288900155785236) (lf 16040730831) (lf 16040730831)) (lf 3293455)) (node (node (lf 1433735) (lf 900805692213264412) (lf 1433735) (lf 1433735)) (node (lf 11745452199) (lf 1117019159478976612) (lf 11745452199) (lf 11745452199)) (node (lf 16711885001) (lf 738678306798600224) (lf 16711885001) (lf 16711885001)) (lf 3408193)) (node (node (lf 12416458903) (lf 116554944118824) (lf 12416458903) (lf 12416458903)) (node (lf 12953575599) (lf 7305631303900850290696) (lf 12953575599) (lf 12953575599)) (node (lf 61029942616103) (lf 999900283486847014) (lf 61029942616103) (lf 61029942616103)) (lf 3342703)) (node (node (lf 6375858207) (lf 1117019159478976556) (lf 6375858207) (lf 6375858207)) (node (lf 1035941177349128326) (lf 936823496263729160) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2023635) (lf 9328951336))) (node (node (node (lf 1122313) (lf 116555346771979) (lf 1122313) (lf 1122313)) (node (lf 1035923583015338118) (lf 1117002666804428872) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 123709085524113) (lf 936849887495585812) (lf 123709085524113) (lf 123709085524113)) (lf 3293467)) (node (node (lf 5436219409) (lf 9150485866255372320796) (lf 5436219409) (lf 5436219409)) (node (lf 12953460911) (lf 999890384996515878) (lf 12953460911) (lf 12953460911)) (node (lf 53332690034775) (lf 891800694129475616) (lf 53332690034775) (lf 53332690034775)) (lf 3457357)) (node (node (lf 972865490509791368) (lf 136347495727144) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 106115624206496) (lf 6494001586253917896712) (lf 106115624206496) (lf 106115624206496)) (node (lf 1108016365720846502) (lf 7453277332776530870314) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3219847)) (node (node (lf 53330676293649) (lf 1117002666804314166) (lf 53330676293649) (lf 53330676293649)) (node (lf 110514274869385) (lf 7674512144379207122956) (lf 110514274869385) (lf 110514274869385)) (lf 2039929) (lf 6711246859)))) (node (node (node (node (lf 1106053) (lf 136348502523958) (lf 1106053) (lf 1106053)) (node (lf 123708011454609) (lf 1117015860944044086) (lf 123708011454609) (lf 123708011454609)) (node (lf 120410416439491) (lf 720652913172807692) (lf 120410416439491) (lf 120410416439491)) (lf 15973728446)) (node (node (lf 3020038157) (lf 123154362826848) (lf 3020038157) (lf 3020038157)) (node (lf 90068884532267569981440010) (lf 1117009263874310228) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1531270608053633044) (lf 747680008495218710) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3309867)) (node (node (lf 14161207443) (lf 6711246888) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730988573316399126) (lf 7231790284410349322248) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 193520556703776) (lf 7453277329477995986980) (lf 193520556703776) (lf 193520556703776)) (lf 3490139)) (node (node (lf 8043618172539877081226) (lf 1116998268757737516) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5704851525) (lf 7453277314084833198088) (lf 5704851525) (lf 5704851525)) (node (lf 13355992207350703931434) (lf 118760544862278) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 864776899422322716))) (node (node (node (lf 1089541) (lf 105562176667712) (lf 1089541) (lf 1089541)) (node (lf 15235113123) (lf 900825485301841984) (lf 15235113123) (lf 15235113123)) (node (lf 5436465223) (lf 828759097855049740) (lf 5436465223) (lf 5436465223)) (lf 3227913)) (node (node (lf 647199) (lf 1117019160485757030) (lf 647199) (lf 647199)) (node (lf 4228259887) (lf 1008926170412744794) (lf 4228259887) (lf 4228259887)) (node (lf 12618104422856248672326) (lf 6493992588950267789338) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3522869)) (node (node (lf 954848892909928580) (lf 900825483422728232) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 855786745484361882) (lf 7231817306008113594376) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7181459491) (lf 828755801064947750) (lf 7181459491) (lf 7181459491)) (lf 3359079)) (node (node (lf 86321998758028) (lf 7114244140) (lf 86321998758028) (lf 86321998758028)) (node (lf 56630687883331) (lf 7674728314962298044424) (lf 56630687883331) (lf 56630687883331)) (node (lf 1007735) (lf 118760409989188) (lf 1007735) (lf 1007735)) (lf 105562176487464))) (node (node (node (lf 13221666949) (lf 1035937874786959432) (lf 13221666949) (lf 13221666949)) (node (lf 30239321546787) (lf 1116998268758032448) (lf 30239321546787) (lf 30239321546787)) (node (lf 14966972615) (lf 7305631310497920057364) (lf 14966972615) (lf 14966972615)) (lf 3227925)) (node (node (lf 1695919) (lf 85769020866588) (lf 1695919) (lf 1695919)) (node (lf 16040452263) (lf 738665113934135304) (lf 16040452263) (lf 16040452263)) (node (lf 12765696389844703002698) (lf 7674593220167616217120) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3162439)) (node (node (lf 14564139159) (lf 6711590952) (lf 14564139159) (lf 14564139159)) (node (lf 864796144299262110) (lf 8191075019440519381000) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 61029808136231) (lf 7305793449980110340134) (lf 61029808136231) (lf 61029808136231)) (lf 3424627)) (node (node (lf 12819112095) (lf 1116994970222805046) (lf 12819112095) (lf 12819112095)) (node (lf 40136939708425) (lf 5534689831825006821388) (lf 40136939708425) (lf 40136939708425)) (lf 1728691) (lf 136348502523944))) (node (node (node (lf 9740205152082650513412) (lf 123154362794070) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26940786663433) (lf 1035937872303915080) (lf 26940786663433) (lf 26940786663433)) (node (lf 1728595) (lf 972886381095862292) (lf 1728595) (lf 1728595)) (lf 3490079)) (node (node (lf 14026940557) (lf 1035913683047989276) (lf 14026940557) (lf 14026940557)) (node (lf 450611) (lf 6051162634893771505672) (lf 450611) (lf 450611)) (node (lf 105784551419033653416149022) (lf 828753601907441700) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244369)) (node (node (lf 1269787) (lf 105557411676204) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 7305658325498614562824) (lf 4765294659) (lf 4765294659)) (node (lf 9076870067985174806694) (lf 7453367404769078444074) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3441021)) (node (node (lf 10625756967207516225552) (lf 1035944469373550646) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 119311039013061) (lf 8781316788803793485836) (lf 119311039013061) (lf 119311039013061)) (lf 25233924200) (lf 102263641554998))))) (node (node (node (node (node (lf 90117) (lf 116557292929078) (lf 90117) (lf 90117)) (node (lf 15100813471) (lf 6711590966) (lf 15100813471) (lf 15100813471)) (node (lf 7969930299079227113608) (lf 6051225687487578062860) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1007723)) (node (node (lf 900799099506311300) (lf 136348502523990) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 57727112224777) (lf 1008922871206690900) (lf 57727112224777) (lf 57727112224777)) (node (lf 5839151171) (lf 118757188763668) (lf 5839151171) (lf 5839151171)) (lf 3326241)) (node (node (lf 14027071633) (lf 1035913683048103964) (lf 14027071633) (lf 14027071633)) (node (lf 12550824099) (lf 7305541231908302716936) (lf 12550824099) (lf 12550824099)) (node (lf 123710025195679) (lf 828755800930730020) (lf 123710025195679) (lf 123710025195679)) (lf 3424597)) (node (node (lf 85232590957989897410068490) (lf 6711328812) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161584323) (lf 747672311913824264) (lf 14161584323) (lf 14161584323)) (node (lf 66527500754985) (lf 101166881767472) (lf 66527500754985) (lf 66527500754985)) (lf 85771235328007))) (node (node (node (lf 1138823) (lf 981886982408585274) (lf 1138823) (lf 1138823)) (node (lf 2886000675) (lf 136347495776310) (lf 2886000675) (lf 2886000675)) (node (lf 981897982089117834) (lf 7305649320498383061004) (lf 981897982089117834) (lf 981897982089117834)) (lf 3252619)) (node (node (lf 702640716170477700) (lf 1117015862219309152) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 102266058326154) (lf 1035947767908483158) (lf 102266058326154) (lf 102266058326154)) (node (lf 118761551708356) (lf 882787997316579350) (lf 118761551708356) (lf 118761551708356)) (lf 3506477)) (node (node (lf 1946329107) (lf 116553870131240) (lf 1946329107) (lf 1946329107)) (node (lf 11585104751532957909034) (lf 666607518621007880) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123709958062288) (lf 936849888569327652) (lf 123709958062288) (lf 123709958062288)) (lf 3408225)) (node (node (lf 18143888187405) (lf 1035937872303685676) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111478853827) (lf 891813890416492552) (lf 117111478853827) (lf 117111478853827)) (node (lf 1958119) (lf 114361558171728) (lf 1958119) (lf 1958119)) (lf 981870490002604060))) (node (node (node (lf 1409392645) (lf 1116998269764829248) (lf 1409392645) (lf 1409392645)) (node (lf 3020234789) (lf 954868681233039424) (lf 3020234789) (lf 3020234789)) (node (lf 7449731147) (lf 7674737324360576057356) (lf 7449731147) (lf 7449731147)) (lf 3195149)) (node (node (lf 1302673) (lf 837755296490520604) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 1035947768177016922) (lf 4228243495) (lf 4228243495)) (node (lf 15101272277) (lf 7231889373497756303386) (lf 15101272277) (lf 15101272277)) (lf 3359035)) (node (node (lf 10256632915856606773254) (lf 1116998268757737512) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35738356211743) (lf 6051252706886319079432) (lf 35738356211743) (lf 35738356211743)) (node (lf 1603338648727339076) (lf 792724800862027814) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3457387)) (node (node (lf 4228128799) (lf 119853881704492) (lf 4228128799) (lf 4228128799)) (node (lf 98531217821735768159698950) (lf 7674737322161552801800) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1007699) (lf 936857581124190278) (lf 1007699) (lf 1007699)) (lf 116557561364520))) (node (node (node (lf 188423) (lf 981901276059746388) (lf 188423) (lf 188423)) (node (lf 88859811084653856798556166) (lf 954873078876897352) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6510223433) (lf 828753600833699860) (lf 6510223433) (lf 6510223433)) (lf 3277079)) (node (node (lf 3288473613) (lf 1116978477548355612) (lf 3288473613) (lf 3288473613)) (node (lf 35737416622121) (lf 855766400827375638) (lf 35737416622121) (lf 35737416622121)) (node (lf 122610245066907) (lf 7453250305681208459296) (lf 122610245066907) (lf 122610245066907)) (lf 3342663)) (node (node (lf 14563844233) (lf 119853881704488) (lf 14563844233) (lf 14563844233)) (node (lf 175926222913568) (lf 828752500516749320) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407143526567) (lf 891803992664358950) (lf 131407143526567) (lf 131407143526567)) (lf 3408249)) (node (node (lf 12819095703) (lf 954873077803057206) (lf 12819095703) (lf 12819095703)) (node (lf 44535120437257) (lf 6272559594774731063308) (lf 44535120437257) (lf 44535120437257)) (lf 8121147447) (lf 116557292929068)))) (node (node (node (node (lf 155659) (lf 119855827861558) (lf 155659) (lf 155659)) (node (lf 15100813469) (lf 1008926169741606966) (lf 15100813469) (lf 15100813469)) (node (lf 972891882211803272) (lf 7231817308207136849932) (lf 972891882211803272) (lf 972891882211803272)) (lf 16577847519)) (node (node (lf 352267) (lf 119853479051275) (lf 352267) (lf 352267)) (node (lf 1400875) (lf 981901273710936148) (lf 1400875) (lf 1400875)) (node (lf 14698569923) (lf 7305631311597431685142) (lf 14698569923) (lf 14698569923)) (lf 3260711)) (node (node (lf 1543675923) (lf 9150620974244193681436) (lf 1543675923) (lf 1543675923)) (node (lf 20669939732) (lf 5534689829625983565832) (lf 20669939732) (lf 20669939732)) (node (lf 14967070879) (lf 7674611236765148987428) (lf 14967070879) (lf 14967070879)) (lf 3359063)) (node (node (lf 120409073885339) (lf 102261695397932) (lf 120409073885339) (lf 120409073885339)) (node (lf 15235342531) (lf 7305676339897124077576) (lf 15235342531) (lf 15235342531)) (node (lf 57731139051561) (lf 118760007991358) (lf 57731139051561) (lf 57731139051561)) (lf 9060401163))) (node (node (node (lf 1204363) (lf 102263641948218) (lf 1204363) (lf 1204363)) (node (lf 11476967587) (lf 900822187169611834) (lf 11476967587) (lf 11476967587)) (node (lf 5436383245) (lf 6272640659568023879692) (lf 5436383245) (lf 5436383245)) (lf 3326211)) (node (node (lf 85771370446980) (lf 9329000548) (lf 85771370446980) (lf 85771370446980)) (node (lf 26941055082509) (lf 123152416637014) (lf 26941055082509) (lf 26941055082509)) (node (lf 118761551593620) (lf 972891878788300822) (lf 118761551593620) (lf 118761551593620)) (lf 3244337)) (node (node (lf 5704491029) (lf 6711328808) (lf 5704491029) (lf 5704491029)) (node (lf 105015911276699) (lf 7231799291609604079624) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709555343520) (lf 1071957877390688292) (lf 123709555343520) (lf 123709555343520)) (lf 3539297)) (node (node (lf 1279039888305586188) (lf 1008922871206674476) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 954873085387358340) (lf 101164197412872) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1958063) (lf 891817186803892286) (lf 1958063) (lf 1958063)) (lf 1116978478823964700))) (node (node (node (lf 9463472261) (lf 981894678989979720) (lf 9463472261) (lf 9463472261)) (node (lf 6778363941) (lf 105560230510656) (lf 6778363941) (lf 6778363941)) (node (lf 14027448523) (lf 972859992816402452) (lf 14027448523) (lf 14027448523)) (lf 3211535)) (node (node (lf 1433739) (lf 1035913683047612444) (lf 1433739) (lf 1433739)) (node (lf 11879702695) (lf 1117015860944076896) (lf 11879702695) (lf 11879702695)) (node (lf 136904298930377) (lf 6272631663363885400096) (lf 136904298930377) (lf 136904298930377)) (lf 3309887)) (node (node (lf 10805764245) (lf 109958276907048) (lf 10805764245) (lf 10805764245)) (node (lf 11732417495893935505438) (lf 828750301493461000) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1892455) (lf 909828290939273254) (lf 1892455) (lf 1892455)) (lf 3244399)) (node (node (lf 6375596059) (lf 1117015860944044076) (lf 6375596059) (lf 6375596059)) (node (lf 8486430125394151096454) (lf 8781541966586139164680) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 679987) (lf 122060287049822) (lf 679987) (lf 679987)) (lf 123154362794024))) (node (node (node (lf 1237127) (lf 116557293060180) (lf 1237127) (lf 1237127)) (node (lf 1035923583015338118) (lf 109957874368584) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027448521) (lf 747678908983590932) (lf 14027448521) (lf 14027448521)) (lf 3195163)) (node (node (lf 5435957257) (lf 900805694092541980) (lf 5435957257) (lf 5435957257)) (node (lf 91880723694654925561987088) (lf 101166076616740) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122060489179290) (lf 7305793446681575456800) (lf 122060489179290) (lf 122060489179290)) (lf 3342667)) (node (node (lf 14564139169) (lf 1117015860944044072) (lf 14564139169) (lf 14564139169)) (node (lf 106115288670369) (lf 972867688592605192) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143297191) (lf 999917875672891430) (lf 131407143297191) (lf 131407143297191)) (lf 3506553)) (node (node (lf 1318945) (lf 109957874253878) (lf 1318945) (lf 1318945)) (node (lf 12101532526851584983048) (lf 7231790286609372577804) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 2040055) (lf 123154362794028)))) (node (node (node (node (lf 548883) (lf 126452897726518) (lf 548883) (lf 548883)) (node (lf 12953329809) (lf 123152013983798) (lf 12953329809) (lf 12953329809)) (node (lf 7181262915) (lf 6051252709085342334988) (lf 7181262915) (lf 7181262915)) (lf 16510730462)) (node (node (lf 1400971) (lf 119856096428122) (lf 1400971) (lf 1400971)) (node (lf 58827831877675) (lf 9150593983432754987092) (lf 58827831877675) (lf 58827831877675)) (node (lf 46734814781461) (lf 828753600967917590) (lf 46734814781461) (lf 46734814781461)) (lf 3522857)) (node (node (lf 12013707411) (lf 5771722792) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 6124985639985762959368) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 193520556818512) (lf 828759099465662500) (lf 193520556818512) (lf 193520556818512)) (lf 3391835)) (node (node (lf 8043492070650799079562) (lf 981890277923356716) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1613893) (lf 7010555456314998652936) (lf 1613893) (lf 1613893)) (node (lf 61030076604459) (lf 999906881764573252) (lf 61030076604459) (lf 61030076604459)) (lf 85770967023644))) (node (node (node (lf 1597587) (lf 900825487650652224) (lf 1597587) (lf 1597587)) (node (lf 12013854883) (lf 1035930175990972474) (lf 12013854883) (lf 12013854883)) (node (lf 182524299477004) (lf 7010528436916257636364) (lf 182524299477004) (lf 182524299477004)) (lf 3383707)) (node (node (lf 647185) (lf 136348770959460) (lf 647185) (lf 647185)) (node (lf 1433647) (lf 136347495727190) (lf 1433647) (lf 1433647)) (node (lf 52232641372183) (lf 720660609754202138) (lf 52232641372183) (lf 52232641372183)) (lf 3424565)) (node (node (lf 117108525670547) (lf 102261292744744) (lf 117108525670547) (lf 117108525670547)) (node (lf 104466155454618) (lf 5903651732698609958920) (lf 104466155454618) (lf 104466155454618)) (node (lf 7181492323) (lf 882795693897973796) (lf 7181492323) (lf 7181492323)) (lf 3457381)) (node (node (lf 720662262378037388) (lf 119852807929900) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 47834058006599) (lf 855758702970912776) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040730801) (lf 891820485338775620) (lf 16040730801) (lf 16040730801)) (lf 3624206347))) (node (node (node (lf 11074117765) (lf 109957874253835) (lf 11074117765) (lf 11074117765)) (node (lf 11074289796) (lf 981890278997311552) (lf 11074289796) (lf 11074289796)) (node (lf 13893198023) (lf 6051252713483388846100) (lf 13893198023) (lf 13893198023)) (lf 3326223)) (node (node (lf 1695879) (lf 85767678689308) (lf 1695879) (lf 1695879)) (node (lf 12819226795) (lf 136347495776356) (lf 12819226795) (lf 12819226795)) (node (lf 1117015867454554312) (lf 828753601639006240) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3440961)) (node (node (lf 14563942551) (lf 116555346772008) (lf 14563942551) (lf 14563942551)) (node (lf 12953575583) (lf 7453205256490795139080) (lf 12953575583) (lf 12953575583)) (node (lf 57731273252903) (lf 101166210678822) (lf 57731273252903) (lf 57731273252903)) (lf 3482023)) (node (node (lf 86441664369572614550798358) (lf 136347495776300) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1646665) (lf 999917873659625480) (lf 1646665) (lf 1646665)) (lf 2023603) (lf 126452897726504))) (node (node (node (lf 9740061023700435124228) (lf 1117009264881107028) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26940786663461) (lf 981894677043822664) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027399313) (lf 7305793440084505690132) (lf 14027399313) (lf 14027399313)) (lf 3440925)) (node (node (lf 9731940489) (lf 954848890023739420) (lf 9731940489) (lf 9731940489)) (node (lf 12953460881) (lf 5460866824533992112136) (lf 12953460881) (lf 12953460881)) (node (lf 53332690001999) (lf 118757994070048) (lf 53332690001999) (lf 53332690001999)) (lf 3490125)) (node (node (lf 972878685320429716) (lf 126450951569448) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 869299194036617376) (lf 828753600028393480) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1071983720075411622) (lf 792726999885283370) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3375485)) (node (node (lf 10625612834976808796176) (lf 981901273039798326) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 119311039013063) (lf 972858892767887372) (lf 119311039013063) (lf 119311039013063)) (lf 206716307161192) (lf 9328951340)))) (node (node (node (node (lf 1138821) (lf 136348770959414) (lf 1138821) (lf 1138821)) (node (lf 8265006124671624773776) (lf 126450683117622) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 981897982089117834) (lf 6125057699778824273932) (lf 981897982089117834) (lf 981897982089117834)) (lf 3162371)) (node (node (lf 3020005381) (lf 123152013983755) (lf 3020005381) (lf 3020005381)) (node (lf 102816082649251) (lf 1035944469642133588) (lf 102816082649251) (lf 102816082649251)) (node (lf 186922681532436) (lf 6494019608349008805910) (lf 186922681532436) (lf 186922681532436)) (lf 3326251)) (node (node (lf 12013756563) (lf 126450682658856) (lf 12013756563) (lf 12013756563)) (node (lf 16711688377) (lf 7305577260705321746440) (lf 16711688377) (lf 16711688377)) (node (lf 123710025179345) (lf 792723701350400036) (lf 123710025179345) (lf 123710025179345)) (lf 3244383)) (node (node (lf 1286173) (lf 109956934729772) (lf 1286173) (lf 1286173)) (node (lf 6778593349) (lf 7674638242969750470664) (lf 6778593349) (lf 6778593349)) (node (lf 1957999) (lf 999907981276201030) (lf 1957999) (lf 1957999)) (lf 900805696441352220))) (node (node (node (lf 872488965) (lf 981890280943468608) (lf 872488965) (lf 872488965)) (node (lf 8338730055520019054755) (lf 900825485704495168) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6376005711) (lf 7453277316283856453644) (lf 6376005711) (lf 6376005711)) (lf 3260681)) (node (node (lf 647215) (lf 1117019160754192486) (lf 647215) (lf 647215)) (node (lf 7449485359) (lf 9150593986731289870426) (lf 7449485359) (lf 7449485359)) (node (lf 12618104422856248672278) (lf 7453223280784909303834) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3359031)) (node (node (lf 1237015) (lf 954868679756480552) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 7305604282303086018568) (lf 1564735) (lf 1564735)) (node (lf 15504007363) (lf 828759099599880230) (lf 15504007363) (lf 15504007363)) (lf 3457383)) (node (node (lf 87971467526284) (lf 136347495612460) (lf 87971467526284) (lf 87971467526284)) (node (lf 56630687948871) (lf 972885280778911752) (lf 56630687948871) (lf 56630687948871)) (node (lf 974947) (lf 999906876395864132) (lf 974947) (lf 974947)) (lf 109960223064104))) (node (node (node (lf 13221798021) (lf 109958276907019) (lf 13221798021) (lf 13221798021)) (node (lf 56628540153895) (lf 1035933474525855808) (lf 56628540153895) (lf 56628540153895)) (node (lf 16040714439) (lf 6125057704176870785044) (lf 16040714439) (lf 16040714439)) (lf 3277077)) (node (node (lf 7600842271574581133446) (lf 1116978477548273692) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040583343) (lf 666609718919331852) (lf 16040583343) (lf 16040583343)) (node (lf 12765696389844703002650) (lf 972868789714862112) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3211591)) (node (node (lf 10805747849) (lf 126450683002920) (lf 10805747849) (lf 10805747849)) (node (lf 1581121) (lf 720650714149552136) (lf 1581121) (lf 1581121)) (node (lf 108203214782563847118798918) (lf 7453376409769309945894) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3506547)) (node (node (lf 14966595743) (lf 900825483422728246) (lf 14966595743) (lf 14966595743)) (node (lf 57729796874311) (lf 5682263784414951669772) (lf 57729796874311) (lf 57729796874311)) (lf 135255098540210) (lf 136348770959400))) (node (node (node (lf 9740205152083120300038) (lf 9060515926) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 57727649128487) (lf 109958277136456) (lf 57727649128487) (lf 57727649128487)) (node (lf 5839167571) (lf 8191246162823429537812) (lf 5839167571) (lf 5839167571)) (lf 3178785)) (node (node (lf 10805715081) (lf 85769021210652) (lf 10805715081) (lf 10805715081)) (node (lf 483379) (lf 6124949611188743929864) (lf 483379) (lf 483379)) (node (lf 12913153249393488019486) (lf 7453232293481722200100) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3260753)) (node (node (lf 50031738724379) (lf 116553870131244) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033746499) (lf 7453232278088559411208) (lf 5033746499) (lf 5033746499)) (node (lf 66527500755045) (lf 7674755355251759988778) (lf 66527500755045) (lf 66527500755045)) (lf 3473789)) (node (node (lf 10805829789) (lf 116555346772022) (lf 10805829789) (lf 10805829789)) (node (lf 114912455598217) (lf 5682272791614206427148) (lf 114912455598217) (lf 114912455598217)) (lf 136905775325369) (lf 102263909990454))))) (node (node (node (node (node (lf 155653) (lf 116557561364534) (lf 155653) (lf 155653)) (node (lf 123708011454623) (lf 126450683002934) (lf 123708011454623) (lf 123708011454623)) (node (lf 936859236700815496) (lf 6125012663782550487052) (lf 936859236700815496) (lf 936859236700815496)) (lf 1007707)) (node (node (lf 1138699) (lf 136348770959446) (lf 1138699) (lf 1138699)) (node (lf 57727649128457) (lf 116555346788436) (lf 57727649128457) (lf 57727649128457)) (node (lf 5839151123) (lf 999880488116797460) (lf 5839151123) (lf 5839151123)) (lf 3162407)) (node (node (lf 14027202705) (lf 85769021325340) (lf 14027202705) (lf 14027202705)) (node (lf 12550824083) (lf 7674476113383164837896) (lf 12550824083) (lf 12550824083)) (node (lf 15101321423) (lf 7010528450110397169700) (lf 15101321423) (lf 15101321423)) (lf 3473749)) (node (node (lf 120407194837147) (lf 7113981996) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235326147) (lf 8781397851398063046664) (lf 15235326147) (lf 15235326147)) (node (lf 57731273269289) (lf 891809490222497840) (lf 57731273269289) (lf 57731273269289)) (lf 9328574471))) (node (node (node (lf 1204359) (lf 102261292744715) (lf 1204359) (lf 1204359)) (node (lf 3422871587) (lf 7822320309438543102010) (lf 3422871587) (lf 3422871587)) (node (lf 5436432453) (lf 7453223273088327909388) (lf 5436432453) (lf 5436432453)) (lf 3260675)) (node (node (lf 702640716170477700) (lf 126450683117579) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 26941055131685) (lf 119853881704534) (lf 26941055131685) (lf 26941055131685)) (node (lf 118761551708308) (lf 7674737329858134196246) (lf 118761551708308) (lf 118761551708308)) (lf 3522861)) (node (node (lf 46731190509587) (lf 5771804712) (lf 46731190509587) (lf 46731190509587)) (node (lf 11585104751532957909018) (lf 6051207670890045292552) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123709958062240) (lf 118759605174308) (lf 123709958062240) (lf 123709958062240)) (lf 3440993)) (node (node (lf 1279039888305635348) (lf 109958276907052) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 116561655931074) (lf 936849886690279432) (lf 116561655931074) (lf 116561655931074)) (node (lf 16040911055) (lf 14497022056) (lf 16040911055) (lf 16040911055)) (lf 85771235917852))) (node (node (node (lf 2483200005) (lf 1116998270033264704) (lf 2483200005) (lf 2483200005)) (node (lf 55528357437477) (lf 9150539929242110165056) (lf 55528357437477) (lf 55528357437477)) (node (lf 6375989319) (lf 891789699013197836) (lf 6375989319) (lf 6375989319)) (lf 3244301)) (node (node (lf 1433745) (lf 900805692213231644) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 9150621008329054142554) (lf 7449468967) (lf 7449468967)) (node (lf 136903762026697) (lf 7305676349792728727578) (lf 136903762026697) (lf 136903762026697)) (lf 3391803)) (node (node (lf 10256777031044682629126) (lf 954873077803057192) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 34638576148527) (lf 6125039683181291503624) (lf 34638576148527) (lf 34638576148527)) (node (lf 1603338648727339044) (lf 855785095410728998) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3506539)) (node (node (lf 6375612447) (lf 1117012562409111596) (lf 6375612447) (lf 6375612447)) (node (lf 127007486189767) (lf 972886380290555912) (lf 127007486189767) (lf 127007486189767)) (node (lf 1007667) (lf 118760544206918) (lf 1007667) (lf 1007667)) (lf 9060401192))) (node (node (node (lf 319495) (lf 981901276328181844) (lf 319495) (lf 319495)) (node (lf 88859811120685952419553286) (lf 954873079279550536) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6510223377) (lf 7305658332095684329492) (lf 6510223377) (lf 6510223377)) (lf 3293463)) (node (node (lf 5435957261) (lf 7379562406379015110684) (lf 5435957261) (lf 5435957261)) (node (lf 35737416605737) (lf 1071939182941552662) (lf 35737416605737) (lf 35737416605737)) (node (lf 122610245001371) (lf 7305703374689027883040) (lf 122610245001371) (lf 122610245001371)) (lf 3457353)) (node (node (lf 14564139157) (lf 1117012562409111592) (lf 14564139157) (lf 14564139157)) (node (lf 106115691389105) (lf 7231862342004387381256) (lf 106115691389105) (lf 106115691389105)) (node (lf 127008828350631) (lf 909818391173873702) (lf 127008828350631) (lf 127008828350631)) (lf 3424633)) (node (node (lf 14966579351) (lf 109956934729782) (lf 14966579351) (lf 14966579351)) (node (lf 57729259970569) (lf 6493920523659648335884) (lf 57729259970569) (lf 57729259970569)) (lf 7986798679) (lf 116553870049291)))) (node (node (node (node (lf 286731) (lf 119856096297014) (lf 286731) (lf 286731)) (node (lf 106113677893777) (lf 119853479051318) (lf 106113677893777) (lf 106113677893777)) (node (lf 1663051) (lf 7305604284502109274124) (lf 1663051) (lf 1663051)) (lf 16577847487)) (node (node (lf 614411) (lf 119856096378970) (lf 614411) (lf 614411)) (node (lf 25841543503907) (lf 981901274113589332) (lf 25841543503907) (lf 25841543503907)) (node (lf 14698569875) (lf 972865490508840982) (lf 14698569875) (lf 14698569875)) (lf 3309863)) (node (node (lf 1812111379) (lf 1116978477548781596) (lf 1812111379) (lf 1812111379)) (node (lf 169328146415636) (lf 5682263782215928414216) (lf 169328146415636) (lf 169328146415636)) (node (lf 1008928926708908190) (lf 972870989006585892) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3408215)) (node (node (lf 120409073901723) (lf 900825483422728236) (lf 120409073901723) (lf 120409073901723)) (node (lf 14161633475) (lf 7453250292487068925960) (lf 14161633475) (lf 14161633475)) (node (lf 66527500509225) (lf 891820490707484740) (lf 66527500509225) (lf 66527500509225)) (lf 136348502523915))) (node (node (node (lf 1335435) (lf 102263910383674) (lf 1335435) (lf 1335435)) (node (lf 12013838499) (lf 9150485882748046737466) (lf 12013838499) (lf 12013838499)) (node (lf 182524299526212) (lf 828753600296828940) (lf 182524299526212) (lf 182524299526212)) (lf 3350935)) (node (node (lf 139275) (lf 136347495727111) (lf 139275) (lf 139275)) (node (lf 1351106279510458404) (lf 1117015860944044118) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 52232641470535) (lf 6051252716781923729434) (lf 52232641470535) (lf 52232641470535)) (lf 3309873)) (node (node (lf 5704425477) (lf 7113981992) (lf 5704425477) (lf 5704425477)) (node (lf 105015911211163) (lf 7305586267904576503816) (lf 105015911211163) (lf 105015911211163)) (node (lf 1859683) (lf 7453340379872779288612) (lf 1859683) (lf 1859683)) (lf 3375461)) (node (node (lf 88521223397525) (lf 116554944118828) (lf 88521223397525) (lf 88521223397525)) (node (lf 116561454579844) (lf 7231979435594699227144) (lf 116561454579844) (lf 116561454579844)) (node (lf 16040911023) (lf 999917877283504190) (lf 16040911023) (lf 16040911023)) (lf 2953117707))) (node (node (node (lf 11074084997) (lf 1008916276754251848) (lf 11074084997) (lf 11074084997)) (node (lf 11074289796) (lf 1116998268757917760) (lf 11074289796) (lf 11074289796)) (node (lf 14027448519) (lf 6051225691885624573972) (lf 14027448519) (lf 14027448519)) (lf 3244303)) (node (node (lf 1695883) (lf 85769020833820) (lf 1695883) (lf 1695883)) (node (lf 12819243183) (lf 1035951066711900256) (lf 12819243183) (lf 12819243183)) (node (lf 15101272265) (lf 7305649331493499338784) (lf 15101272265) (lf 15101272265)) (lf 3350935)) (node (node (lf 14563860629) (lf 1117002666804314152) (lf 14563860629) (lf 14563860629)) (node (lf 11732412989545260630046) (lf 7010483398720960593928) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 57731273482311) (lf 936849888703545382) (lf 57731273482311) (lf 57731273482311)) (lf 3285391)) (node (node (lf 4228112407) (lf 7114358828) (lf 4228112407) (lf 4228112407)) (node (lf 1035937878814244998) (lf 909801898499457032) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13651140118577370775602) (lf 1071978771601277022) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 9060515880))) (node (node (node (lf 1368199) (lf 116557561495636) (lf 1368199) (lf 1368199)) (node (lf 126455045701766) (lf 1035937872303800392) (lf 126455045701766) (lf 126455045701766)) (node (lf 15101206735) (lf 8781397857995132813332) (lf 15101206735) (lf 15101206735)) (lf 3244315)) (node (node (lf 3288604689) (lf 8486403079600620503068) (lf 3288604689) (lf 3288604689)) (node (lf 11215841098488869093392) (lf 101166210834470) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 120410617757850) (lf 882793494874718240) (lf 120410617757850) (lf 120410617757850)) (lf 3375437)) (node (node (lf 14564139145) (lf 126450683117608) (lf 14564139145) (lf 14564139145)) (node (lf 106115624272048) (lf 738665112659066888) (lf 106115624272048) (lf 106115624272048)) (node (lf 135805189808295) (lf 1071975469710950438) (lf 135805189808295) (lf 135805189808295)) (lf 3539321)) (node (node (lf 53330676293663) (lf 1035937872303685686) (lf 53330676293663) (lf 53330676293663)) (node (lf 114912455614661) (lf 7305577262904345001996) (lf 114912455614661) (lf 114912455614661)) (lf 16712130791) (lf 123151745122315)))) (node (node (node (node (lf 548899) (lf 9060565046) (lf 548899) (lf 548899)) (node (lf 15100813457) (lf 1035951066443415606) (lf 15100813457) (lf 15100813457)) (node (lf 7181393995) (lf 7231844329804901122060) (lf 7181393995) (lf 7181393995)) (lf 16510730430)) (node (node (lf 1663115) (lf 1117012563415990362) (lf 1663115) (lf 1663115)) (node (lf 90067113590792198824411146) (lf 1035944469373681748) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 186922681647172) (lf 7305658333195195957270) (lf 186922681647172) (lf 186922681647172)) (lf 3162411)) (node (node (lf 10403111059) (lf 119852807585832) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578646) (lf 6493920521460625080328) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 193520556818464) (lf 7010555471708161441828) (lf 193520556818464) (lf 193520556818464)) (lf 3440987)) (node (node (lf 8043618172539944263818) (lf 105559827677228) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4899512387) (lf 7231916385199915925512) (lf 4899512387) (lf 4899512387)) (node (lf 58830516477995) (lf 107764488405060) (lf 58830516477995) (lf 58830516477995)) (lf 85770967105564))) (node (node (node (lf 1597603) (lf 900825483422728203) (lf 1597603) (lf 1597603)) (node (lf 15235080355) (lf 1116994970223198266) (lf 15235080355) (lf 15235080355)) (node (lf 1695823) (lf 7453250294686092181516) (lf 1695823) (lf 1695823)) (lf 3178761)) (node (node (lf 253963) (lf 126450951569419) (lf 253963) (lf 253963)) (node (lf 3288719403) (lf 1117019159478976598) (lf 3288719403) (lf 3288719403)) (node (lf 65427317907479) (lf 6125057707475405668378) (lf 65427317907479) (lf 65427317907479)) (lf 3473717)) (node (node (lf 14295474325) (lf 102261695397928) (lf 14295474325) (lf 14295474325)) (node (lf 104466155389082) (lf 6125012661583527231496) (lf 104466155389082) (lf 104466155389082)) (node (lf 6913024035) (lf 891802893152731172) (lf 6913024035) (lf 6913024035)) (lf 3506533)) (node (node (lf 87971467575444) (lf 123151745466412) (lf 87971467575444) (lf 87971467575444)) (node (lf 56630151028807) (lf 7305793433487435923464) (lf 56630151028807) (lf 56630151028807)) (node (lf 1712305) (lf 972891881875308612) (lf 1712305) (lf 1712305)) (lf 9328574504))) (node (node (node (lf 13221601413) (lf 109960491728968) (lf 13221601413) (lf 13221601413)) (node (lf 11074289796) (lf 9150566950839874437184) (lf 11074289796) (lf 11074289796)) (node (lf 14966972619) (lf 828750302298767380) (lf 14966972619) (lf 14966972619)) (lf 3178773)) (node (node (lf 1433759) (lf 85768618213404) (lf 1433759) (lf 1433759)) (node (lf 16040452267) (lf 1117019159479009382) (lf 16040452267) (lf 16040452267)) (node (lf 1794139) (lf 7305658338692754096160) (lf 1794139) (lf 1794139)) (lf 3522881)) (node (node (lf 12416376969) (lf 1117009263874179112) (lf 12416376969) (lf 12416376969)) (node (lf 12819325103) (lf 7674566185375712411656) (lf 12819325103) (lf 12819325103)) (node (lf 61029808365639) (lf 1071957877524906022) (lf 61029808365639) (lf 61029808365639)) (lf 3359091)) (node (node (lf 10805829787) (lf 981886979388424246) (lf 10805829787) (lf 10805829787)) (node (lf 44535120453701) (lf 118756383457288) (lf 44535120453701) (lf 44535120453701)) (lf 1859795) (lf 126453166161960))) (node (node (node (lf 9740205138888510980100) (lf 1117009265149542484) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 22542605918217) (lf 1008916274808094792) (lf 22542605918217) (lf 22542605918217)) (node (lf 15101206673) (lf 882786897804951572) (lf 15101206673) (lf 15101206673)) (lf 3490077)) (node (node (lf 10805715085) (lf 9150539909450900865052) (lf 10805715085) (lf 10805715085)) (node (lf 105564995960976) (lf 5682227753418909384712) (lf 105564995960976) (lf 105564995960976)) (node (lf 53332690001951) (lf 6272640672762163413028) (lf 53332690001951) (lf 53332690001951)) (lf 3539277)) (node (node (lf 972878684649324680) (lf 1117019159478976552) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 106115221553312) (lf 7010510420318724866056) (lf 106115221553312) (lf 106115221553312)) (node (lf 1108012517094375590) (lf 909828291207708714) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3391869)) (node (node (lf 10625756950164884652048) (lf 1008922871206674486) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 114912455614601) (lf 8191020978444014092300) (lf 114912455614601) (lf 114912455614601)) (lf 206716307161192) (lf 7113900043)))) (node (node (node (node (lf 1204357) (lf 864793392096739386) (lf 1204357) (lf 1204357)) (node (lf 1335331) (lf 7114358838) (lf 1335331) (lf 1335331)) (node (lf 113263322349706) (lf 6272631652368769122316) (lf 113263322349706) (lf 113263322349706)) (lf 3187075)) (node (node (lf 3020136461) (lf 1035951068658057312) (lf 3020136461) (lf 3020136461)) (node (lf 837765199679471754) (lf 9150621005030519259220) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 119311307530437) (lf 855785094336987158) (lf 119311307530437) (lf 119311307530437)) (lf 3375405)) (node (node (lf 14161240211) (lf 7113900072) (lf 14161240211) (lf 14161240211)) (node (lf 16644571321) (lf 7674512142180183867400) (lf 16644571321) (lf 16644571321)) (node (lf 123710025179297) (lf 882806693040783396) (lf 123710025179297) (lf 123710025179297)) (lf 3318163)) (node (node (lf 18143888236565) (lf 981894675969933356) (lf 18143888236565) (lf 18143888236565)) (node (lf 4899512325) (lf 972874285662470152) (lf 4899512325) (lf 4899512325)) (node (lf 13503516619794991923246) (lf 108864000032838) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 954848891969896476))) (node (node (node (lf 1409359877) (lf 1008911876090232843) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 9150485886046581620800) (lf 1351717) (lf 1351717)) (node (lf 7449747535) (lf 792710507210866700) (lf 7449747535) (lf 7449747535)) (lf 3293449)) (node (node (lf 81605370723245044590002182) (lf 136348770959466) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 1035947767908565082) (lf 3154468903) (lf 3154468903)) (node (lf 12618104419007622332438) (lf 828753601236353050) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3408183)) (node (node (lf 47830836371475) (lf 981890277923356712) (lf 47830836371475) (lf 47830836371475)) (node (lf 35738356244535) (lf 7453178234893030866952) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007331) (lf 7305703377987562766374) (lf 15504007331) (lf 15504007331)) (lf 3309929)) (node (node (lf 1302559) (lf 1008926169741606956) (lf 1302559) (lf 1302559)) (node (lf 98530627489893313900199942) (lf 8191237149027105013768) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 974931) (lf 909835983359918150) (lf 974931) (lf 974931)) (lf 109955994943499))) (node (node (node (lf 7231862348606289805445) (lf 109960491778120) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 56628540137507) (lf 1116998268758081600) (lf 56628540137507) (lf 56628540137507)) (node (lf 16040845519) (lf 6493992585651732906004) (lf 16040845519) (lf 16040845519)) (lf 3162391)) (node (node (lf 1187857) (lf 85767678771228) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715651750) (lf 738667312957390860) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12765696389844702937114) (lf 8191102054232423186464) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3227975)) (node (node (lf 12416458901) (lf 136347495612456) (lf 12416458901) (lf 12416458901)) (node (lf 35738356162593) (lf 6125057697579801018376) (lf 35738356162593) (lf 35738356162593)) (node (lf 108203214782563847118798886) (lf 7674737338654227218470) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3539315)) (node (node (lf 10671579287) (lf 954868679756480566) (lf 10671579287) (lf 10671579287)) (node (lf 44535120453641) (lf 5903624713299868942348) (lf 44535120453641) (lf 44535120453641)) (lf 2023543) (lf 9328574508))) (node (node (node (lf 9731907717) (lf 9328951382) (lf 9731907717) (lf 9731907717)) (node (lf 57727112241161) (lf 1117002666804543560) (lf 57727112241161) (lf 57727112241161)) (node (lf 6107603027) (lf 891794097059708948) (lf 6107603027) (lf 6107603027)) (lf 3211553)) (node (node (lf 11879456905) (lf 1116978477548617756) (lf 11879456905) (lf 11879456905)) (node (lf 417811) (lf 6272523563778688778248) (lf 417811) (lf 417811)) (node (lf 12913148743045081579550) (lf 972868789983297572) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3342673)) (node (node (lf 85231410240267290920763402) (lf 5771804716) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 6644359235) (lf 7674593206973476683784) (lf 6644359235) (lf 6644359235)) (node (lf 57731273498697) (lf 8191264189316566958122) (lf 57731273498697) (lf 57731273498697)) (lf 3506557)) (node (node (lf 106113677910173) (lf 1117009263874179126) (lf 106113677910173) (lf 106113677910173)) (node (lf 119310502109321) (lf 6051207673089068548108) (lf 119310502109321) (lf 119310502109321)) (lf 16712122584) (lf 105562176487478))))) (node (node (node (node (node (lf 286725) (lf 9060401206) (lf 286725) (lf 286725)) (node (lf 10805813393) (lf 7114244150) (lf 10805813393) (lf 10805813393)) (node (lf 972888033719779464) (lf 6272586616372495335436) (lf 972888033719779464) (lf 972888033719779464)) (lf 1007675)) (node (node (lf 106507) (lf 119853479051271) (lf 106507) (lf 106507)) (node (lf 10920688686960707141640) (lf 1117009263874195540) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 6107586579) (lf 6051225692985136201750) (lf 6107586579) (lf 6107586579)) (lf 3211559)) (node (node (lf 7674638256168252833928) (lf 1116978477548732444) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 102266595197074) (lf 972854494452875272) (lf 102266595197074) (lf 102266595197074)) (node (lf 15101321375) (lf 7305676355290286866468) (lf 15101321375) (lf 15101321375)) (lf 3490133)) (node (node (lf 102814874558611) (lf 136347495350316) (lf 102814874558611) (lf 102814874558611)) (node (lf 13624729795) (lf 6494019600652427411464) (lf 13624729795) (lf 13624729795)) (node (lf 66527500738633) (lf 972891880533131312) (lf 66527500738633) (lf 66527500738633)) (lf 105562176487435))) (node (node (node (lf 1335431) (lf 102263910334522) (lf 1335431) (lf 1335431)) (node (lf 6644097059) (lf 900822185827434554) (lf 6644097059) (lf 6644097059)) (node (lf 5436432397) (lf 972867688861040652) (lf 5436432397) (lf 5436432397)) (lf 3285391)) (node (node (lf 79174300680324) (lf 126453166162020) (lf 79174300680324) (lf 79174300680324)) (node (lf 26941055131661) (lf 1117012562409111638) (lf 26941055131661) (lf 26941055131661)) (node (lf 972894631594852500) (lf 8191246163922941165590) (lf 972894631594852500) (lf 972894631594852500)) (lf 3178801)) (node (node (lf 5704425491) (lf 119852807667752) (lf 5704425491) (lf 5704425491)) (node (lf 11585104749883086422042) (lf 6124994647185017716744) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123709957996704) (lf 999900283352629284) (lf 123709957996704) (lf 123709957996704)) (lf 3490145)) (node (node (lf 1279039888305635340) (lf 1117002666804314156) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 954873085387358340) (lf 118759604944904) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040911023) (lf 7305793463174249873470) (lf 16040911023) (lf 16040911023)) (lf 85771235967004))) (node (node (node (lf 4630683653) (lf 954873081225707592) (lf 4630683653) (lf 4630683653)) (node (lf 6778331173) (lf 981890277923536960) (lf 6778331173) (lf 6778331173)) (node (lf 7449731143) (lf 909804097522712588) (lf 7449731143) (lf 7449731143)) (lf 3260685)) (node (node (lf 1695889) (lf 85767678656540) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 1117012562409242714) (lf 7449600047) (lf 7449600047)) (node (lf 14564368585) (lf 7453250302382673575962) (lf 14564368585) (lf 14564368585)) (lf 3244351)) (node (node (lf 84023517546408279781031942) (lf 109957874253864) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 96111964126363120197550110) (lf 6272613635771236352008) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1603336999258325028) (lf 882806693175001126) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3539307)) (node (node (lf 2080595991) (lf 123152013983788) (lf 2080595991) (lf 2080595991)) (node (lf 127007486173379) (lf 8191246156226359771144) (lf 127007486173379) (lf 127007486173379)) (node (lf 811091) (lf 1071967769371410506) (lf 811091) (lf 811091)) (lf 119855827861544))) (node (node (node (lf 581639) (lf 1008922871206674443) (lf 581639) (lf 581639)) (node (lf 88859811120685952352403462) (lf 9150539933640156676168) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12396644407632502259728) (lf 7453232284685629177876) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3326231)) (node (node (lf 2214731785) (lf 864776896133988380) (lf 2214731785) (lf 2214731785)) (node (lf 26941055115281) (lf 747685507328426016) (lf 26941055115281) (lf 26941055115281)) (node (lf 122060489244874) (lf 891813892027105312) (lf 122060489244874) (lf 122060489244874)) (lf 3490121)) (node (node (lf 12416458889) (lf 123152013983784) (lf 12416458889) (lf 12416458889)) (node (lf 106115691389089) (lf 7305649318299359805448) (lf 106115691389089) (lf 106115691389089)) (node (lf 135805726941383) (lf 8781559997477323096102) (lf 135805726941383) (lf 135805726941383)) (lf 3449251)) (node (node (lf 14966841503) (lf 981894675969933366) (lf 14966841503) (lf 14966841503)) (node (lf 57729796874249) (lf 828743704692031500) (lf 57729796874249) (lf 57729796874249)) (lf 7986798647) (lf 119852807585803)))) (node (node (node (node (lf 548875) (lf 123154362794038) (lf 548875) (lf 548875)) (node (lf 123705863938193) (lf 119853881704502) (lf 123705863938193) (lf 123705863938193)) (node (lf 7181295691) (lf 7453178237092054122508) (lf 7181295691) (lf 7181295691)) (lf 16577716415)) (node (node (lf 1155211) (lf 1035947770123173978) (lf 1155211) (lf 1155211)) (node (lf 32438747504683) (lf 9150566961834990714964) (lf 32438747504683) (lf 32438747504683)) (node (lf 981901281160872082) (lf 6272631657866327261206) (lf 981901281160872082) (lf 981901281160872082)) (lf 3326247)) (node (node (lf 1812127763) (lf 3624239144) (lf 1812127763) (lf 1812127763)) (node (lf 20669825044) (lf 5903624711100845686792) (lf 20669825044) (lf 20669825044)) (node (lf 1843297) (lf 8191120070829955956772) (lf 1843297) (lf 1843297)) (lf 3424599)) (node (node (lf 120409073868947) (lf 954868679756480556) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235375299) (lf 7674611221371986198536) (lf 15235375299) (lf 15235375299)) (node (lf 13282128667113555558440) (lf 909834889216999492) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 85770966990876))) (node (node (node (lf 1597579) (lf 1116994971229945914) (lf 1597579) (lf 1597579)) (node (lf 15235063971) (lf 102261695742010) (lf 15235063971) (lf 15235063971)) (node (lf 182524299526156) (lf 7453232280287582666764) (lf 182524299526156) (lf 182524299526156)) (lf 3449251)) (node (node (lf 253969) (lf 136348502524004) (lf 253969) (lf 253969)) (node (lf 1351106279510458380) (lf 126450683117654) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 52232641470487) (lf 7231844337501482516506) (lf 52232641470487) (lf 52232641470487)) (lf 3375413)) (node (node (lf 10182981046450943836164) (lf 136347495350312) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 102816351084699) (lf 972859992011096072) (lf 102816351084699) (lf 102816351084699)) (node (lf 6913040483) (lf 855774096133701668) (lf 6913040483) (lf 6913040483)) (lf 3391845)) (node (node (lf 88521223397517) (lf 116555346772012) (lf 88521223397517) (lf 88521223397517)) (node (lf 116561655931012) (lf 7305766411889671651336) (lf 116561655931012) (lf 116561655931012)) (node (lf 1958097) (lf 7674737355146901635140) (lf 1958097) (lf 1958097)) (lf 9328492584))) (node (node (node (lf 13221568645) (lf 109957874253831) (lf 13221568645) (lf 13221568645)) (node (lf 1351842) (lf 981890278594658368) (lf 1351842) (lf 1351842)) (node (lf 14966989007) (lf 7231817312605183361044) (lf 14966989007) (lf 14966989007)) (lf 3260687)) (node (node (lf 1302663) (lf 1116978477548240924) (lf 1302663) (lf 1302663)) (node (lf 16040468655) (lf 1117015860944126048) (lf 16040468655) (lf 16040468655)) (node (lf 16711950553) (lf 7453223284083444187168) (lf 16711950553) (lf 16711950553)) (lf 3375425)) (node (node (lf 10805764233) (lf 1008922871206674472) (lf 10805764233) (lf 10805764233)) (node (lf 12953575611) (lf 7231844327605877866504) (lf 12953575611) (lf 12953575611)) (node (lf 61029942616135) (lf 118759605190694) (lf 61029942616135) (lf 61029942616135)) (lf 3309935)) (node (node (lf 6375596055) (lf 136347495727148) (lf 6375596055) (lf 6375596055)) (node (lf 1035941177416278150) (lf 972891877848776712) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 2023651) (lf 6711214091))) (node (node (node (lf 1630343) (lf 1035944471588290644) (lf 1630343) (lf 1630343)) (node (lf 126455515504774) (lf 109958277021768) (lf 126455515504774) (lf 126455515504774)) (node (lf 15101206729) (lf 972874286467776532) (lf 15101206729) (lf 15101206729)) (lf 3277083)) (node (node (lf 5436088337) (lf 900805694495195164) (lf 5436088337) (lf 5436088337)) (node (lf 11215908654132681310224) (lf 118758396878886) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1826911) (lf 972886381901168672) (lf 1826911) (lf 1826911)) (lf 3440973)) (node (node (lf 828750302433935496) (lf 7114358824) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 106115624272032) (lf 6272640657369000624136) (lf 106115624272032) (lf 106115624272032)) (node (lf 1108016365720846534) (lf 828759099868315690) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3187075)) (node (node (lf 53330676293661) (lf 109958276907062) (lf 53330676293661) (lf 53330676293661)) (node (lf 119310502125765) (lf 7453151215494289850380) (lf 119310502125765) (lf 119310502125765)) (lf 2023655) (lf 123154631229484)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9329000502) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15101075617) (lf 123152416636982) (lf 15101075617) (lf 15101075617)) (node (lf 99740291233317385788735498) (lf 7305631306099873546252) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16510599358)) (node (node (lf 1155085) (lf 1117012563684425818) (lf 1155085) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 116555346903124) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 186922681647124) (lf 8191102048734865047574) (lf 186922681647124) (lf 186922681647124)) (lf 3195179)) (node (node (lf 12013723795) (lf 123151745122344) (lf 12013723795) (lf 12013723795)) (node (lf 11437512780695877238806) (lf 828743704423596040) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1585320401457250336) (lf 7305703376888051138596) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3473755)) (node (node (lf 8043618171440365453450) (lf 105560230330412) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 6778560579) (lf 7305703361494888349704) (lf 6778560579) (lf 6778560579)) (node (lf 13355992209000575549514) (lf 936857586492899398) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 85771235541020))) (node (node (node (lf 7158066364012550996100) (lf 954868683179196480) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013887651) (lf 7822320312737077985344) (lf 12013887651) (lf 12013887651)) (node (lf 5436465227) (lf 765688909446594572) (lf 5436465227) (lf 5436465227)) (lf 3211529)) (node (node (lf 647179) (lf 126453166194790) (lf 647179) (lf 647179)) (node (lf 3288719399) (lf 136347495776342) (lf 3288719399) (lf 3288719399)) (node (lf 65426780905495) (lf 6272631660065350516762) (lf 65426780905495) (lf 65426780905495)) (lf 3506485)) (node (node (lf 14295408773) (lf 1116994970222805032) (lf 14295408773) (lf 14295408773)) (node (lf 102816283967642) (lf 6272586614173472079880) (lf 102816283967642) (lf 102816283967642)) (node (lf 7181459523) (lf 936838889426518052) (lf 7181459523) (lf 7181459523)) (lf 3539301)) (node (node (lf 87971467575436) (lf 126450683002924) (lf 87971467575436) (lf 87971467575436)) (node (lf 56630687899719) (lf 7453367386077380771848) (lf 56630687899719) (lf 56630687899719)) (node (lf 15973613744) (lf 936856481612562500) (lf 15973613744) (lf 15973613744)) (lf 102263641554984))) (node (node (node (lf 11074183301) (lf 1035937874518523976) (lf 11074183301) (lf 11074183301)) (node (lf 1351812) (lf 105560230625344) (lf 1351812) (lf 1351812)) (node (lf 16040714443) (lf 7231844334202947633172) (lf 16040714443) (lf 16040714443)) (lf 3195157)) (node (node (lf 1695903) (lf 1035913683047645212) (lf 1695903) (lf 1695903)) (node (lf 12819226791) (lf 675614719150833672) (lf 12819226791) (lf 12819226791)) (node (lf 52232909840411) (lf 7453232291282698944544) (lf 52232909840411) (lf 52232909840411)) (lf 3547567)) (node (node (lf 14563860617) (lf 119852807929896) (lf 14563860617) (lf 14563860617)) (node (lf 12819325087) (lf 972865489569316872) (lf 12819325087) (lf 12819325087)) (node (lf 56631493189671) (lf 7453340380972290916390) (lf 56631493189671) (lf 56631493189671)) (lf 3391859)) (node (node (lf 10805829783) (lf 102261292744758) (lf 10805829783) (lf 10805829783)) (node (lf 57729259987013) (lf 8781650052977196253192) (lf 57729259987013) (lf 57729259987013)) (lf 1859763) (lf 9329000488))) (node (node (node (lf 79791760605864921497911300) (lf 119856096297046) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727112241189) (lf 9150593976835685220424) (lf 57727112241189) (lf 57727112241189)) (node (lf 1008921229322158224) (lf 7674737328758622568468) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3522845)) (node (node (lf 11879456909) (lf 85768618557468) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 5903588682303826657288) (lf 1466419) (lf 1466419)) (node (lf 52232909938767) (lf 6494001601647080685604) (lf 52232909938767) (lf 52232909938767)) (lf 3178833)) (node (node (lf 972878685320429704) (lf 136347495776296) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1597507) (lf 7231871349203642138632) (lf 1597507) (lf 1597507)) (node (lf 1108016365720617126) (lf 118759605223466) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3416479)) (node (node (lf 87046201075363972919820304) (lf 116554944118838) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 119310502125705) (lf 666609717644263436) (lf 119310502125705) (lf 119310502125705)) (lf 25233924214) (lf 136348770959404)))) (node (node (node (node (lf 1335429) (lf 900822189115768890) (lf 1335429) (lf 1335429)) (node (lf 2617548835) (lf 136347495727158) (lf 2617548835) (lf 2617548835)) (node (lf 119860593516682) (lf 828752500785184780) (lf 119860593516682) (lf 119860593516682)) (lf 3195139)) (node (node (lf 80999653353768227677749252) (lf 123152416636939) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 95668988559498) (lf 1117009263874359380) (lf 95668988559498) (lf 95668988559498)) (node (lf 117112149942421) (lf 891813891356016662) (lf 117112149942421) (lf 117112149942421)) (lf 3440941)) (node (node (lf 7748434236364146507923) (lf 136347495268392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 972858892499451912) (lf 1531963) (lf 1531963)) (node (lf 123710025113761) (lf 891813892295540772) (lf 123710025113761) (lf 123710025113761)) (lf 3342687)) (node (node (lf 18143888236557) (lf 1008916274136809516) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042054213) (lf 792708308187611144) (lf 55531042054213) (lf 55531042054213)) (node (lf 1648378493627121710) (lf 1071965575314260038) (lf 1648378493627121710) (lf 1648378493627121710)) (lf 85770967367708))) (node (node (node (lf 2483101701) (lf 1035933476472012864) (lf 2483101701) (lf 2483101701)) (node (lf 3020202019) (lf 954868680830386240) (lf 3020202019) (lf 3020202019)) (node (lf 5302214727) (lf 7305793435686459179020) (lf 5302214727) (lf 5302214727)) (lf 3326217)) (node (node (lf 1187979) (lf 85764860084252) (lf 1187979) (lf 1187979)) (node (lf 4228243499) (lf 119853881786458) (lf 4228243499) (lf 4228243499)) (node (lf 123709622493385) (lf 7453232287984164061210) (lf 123709622493385) (lf 123709622493385)) (lf 3424567)) (node (node (lf 47832446984211) (lf 105559827677224) (lf 47832446984211) (lf 47832446984211)) (node (lf 35738356244527) (lf 7674539163777948139528) (lf 35738356244527) (lf 35738356244527)) (node (lf 126459072495778) (lf 7453277330577507614758) (lf 126459072495778) (lf 126459072495778)) (lf 3359083)) (node (node (lf 2214846491) (lf 119853479051308) (lf 2214846491) (lf 2214846491)) (node (lf 98531217785703672605851654) (lf 882780300735184904) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 974899) (lf 8781560015069509140550) (lf 974899) (lf 974899)) (lf 109960491499560))) (node (node (node (lf 1105927) (lf 1117002667811340360) (lf 1105927) (lf 1105927)) (node (lf 56628540203047) (lf 954873077937373256) (lf 56628540203047) (lf 56628540203047)) (node (lf 1712209) (lf 7453223277486374420500) (lf 1712209) (lf 1712209)) (lf 3211543)) (node (node (lf 1140957193) (lf 85768618295324) (lf 1140957193) (lf 1140957193)) (node (lf 1450033) (lf 747678910258659348) (lf 1450033) (lf 1450033)) (node (lf 12765696388194831515674) (lf 747685506053357600) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3260743)) (node (node (lf 14563942549) (lf 119853479051304) (lf 14563942549) (lf 14563942549)) (node (lf 175926223028272) (lf 6272631650169745866760) (lf 175926223028272) (lf 175926223028272)) (node (lf 108203214782563847118569510) (lf 972886382303821862) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3252619)) (node (node (lf 12819095707) (lf 981890277923356726) (lf 12819095707) (lf 12819095707)) (node (lf 57729259986953) (lf 6051198665889813790732) (lf 57729259986953) (lf 57729259986953)) (lf 8121147495) (lf 102258474057739))) (node (node (node (lf 13490004101) (lf 126452897726550) (lf 13490004101) (lf 13490004101)) (node (lf 26940786647049) (lf 9150620998433449492552) (lf 26940786647049) (lf 26940786647049)) (node (lf 5704933443) (lf 972891878654083092) (lf 5704933443) (lf 5704933443)) (lf 3244321)) (node (node (lf 14026940553) (lf 981870487788011548) (lf 14026940553) (lf 14026940553)) (node (lf 3959873587) (lf 6493884492663606050824) (lf 3959873587) (lf 3959873587)) (node (lf 123710025195727) (lf 747687705076613156) (lf 123710025195727) (lf 123710025195727)) (lf 3375445)) (node (node (lf 85232590831888008332066826) (lf 119852807667756) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13356277955) (lf 972868788104249352) (lf 13356277955) (lf 13356277955)) (node (lf 57731273498665) (lf 909820590197129258) (lf 57731273498665) (lf 57731273498665)) (lf 3539325)) (node (node (lf 123705863954589) (lf 119852807929910) (lf 123705863954589) (lf 123705863954589)) (node (lf 119311039013001) (lf 6272568601973985820684) (lf 119311039013001) (lf 119311039013001)) (lf 16712122552) (lf 109955995058183))))))
set_option maxRecDepth 524288 in
private def p26777 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xae4076835d05d53b0e13982ec9d67072403283111d6513de27b81470cca1b2c1a644f789ee3b0c1a643d180de0f4278ac6610d8d1b2e38e86ca8d131a243af86c68dd71b3437546698ede19a2789c10b02853c4604881e11e0d3c3e08880369e1b091c6ef4f0b83ae036a6f0c22904a1193e0498de0809b01a40268082817b193c05e4f09820a113406d4f07820a3c1622780da8cb71d3432d437584120dd2781c35d03e53c060458e8a9dff0c443134efd8db218d2314c061011a18a47724efb8cd61b6a20fc095083d3b5e1bd8ed69df3041477a4ef78db61ba63b886e89deb024c16480da8c93018405e86490ede18d403b80071cad39ce05e8e730289108e04a84229de701b416580da9ddf07240448eee9dbb018476e4ef186ba2392346c3110d193bbe0878eed86223a2a775c5e91bc5107e225841e8ca302f43288ee98e3a1d3c2d04ed381d210fc7694ee5886e01841bd8ee49dcf0184772c3dd077d3b8e07484450aa63b4a326c64d01793b8604a8457083d1936326863900ed3b7e29084769dbb002403a4edb87e611da329c65301793b6603081449daf164c20b4ed58a2237ca769c28507be188e03086229da3192405e4e579cae098a761cec301791d5e3bb87570b993b3e1bf84a1074d3b360308275007e01ca765c6390d553b2628784769d8f039c13c82b70d193b16030804107ca01d273cc35d05dd397e28884668d1b018473c871d0d1a098400880071cbd39e6030863d0cca39e2761c64f0d931d343644e63817a398c0fc4ec18cc219b2733c017017a399c30f46998e3a1a62371c6cd0dc53afe0298ebd84560932325c64b01793aee1908e69817a39a40be4df3817a119c6f986489d7303dc17a4eb79d1a07ca75ac06101be027c03a86390c893ace0878142852b0c8414a4eb1890213c426d4e4f80da393a757c08b05291b163bb86c4879301bc226837f0791028e04780f701453ab63b286d284d30b2c13445f58bea3aae30487630eee1dd2754c6b50d231d4c3484e4f8596393a753ce170a291c4e3bb87129d4b178c2fa831304f60d7a3b2c7670ec93a8e32880bc9d4311bc29547018eee1c0274fc2fb06151b0e2bd8a2e8c670d7c31986c29d3b08441b84e9b85f60c2274cc52f1d2f15ec6ef4e9588fa378a749c45101b51a1607986849d130bec74446958ede1a52748c2230ab2099a747c75f0d113a3633f86398ebe18e2740c06504f23a02745c063017a39cc0a34e89861238cc1924e878f021b0a742c095083d3a0e71f85f48d53012c053c08f014d1a5e34b86a905d93a0601e80728c871dc43214e559caa0bb26f1c5cd0c12378c3aa40a380a6028a73ec6870ee21a5a738c0651cf91a16047804b014518b646b824b120518a637180bd0c5a194a30ec6850d1a187431486350dc239c236ec64d0179188e05e86490c9a187431186350dba39c673880769cff1d7c36e4e7d8446098a73dc37b09660f0a73cc073000a050a354c7710d5139de04a8e758896036a313c627017919863af86609ce719843af864c8c4f189c32746ad8c521ab2738c009077d19763b7865c9cdf018c01f80e71ca701cc05e8e530c6919be03682688cc71d3433746278c4e198c0a140a5811e029272dce5b0d0939b60e381429cd71dbc342466b8ee219aa36cc76f0db139a63358e678ee2192a732c67b03e9398e729867a832b02440ca4e618cc61d343454e5f828601cc72ec65d1cb71dbc31a46578ee2195a12bc09304ad3966314868c9caf1a3405e86290ca1095e16982a0849f093c00f82568333024408a81989cab02f43538e538ede1922728c06d05ae393e11482689c9b01bc1bf83cc9c97008401a824c9bdf013c6f747738ee61822724c09103311b062d186148c6318c43604e339c661b0a11ac233046a176a723c5eb063617fa722c5eb1c87132418d86009c8304840b84e3f8ec61ac63bb86b08d9f17941db84b88c6718cc3674e3d86c20c5471dc6cf0d771e0435d4e3989a217f271bc7010eee1c8a71ac1ef06c11ace1038135036918be35983610c5e1b4a719c7810d5d38c6185822f8c1208bc35947598eb21732381c7670e0538be2f586149c5b1bfc388c7810e2138ae2e687150ece1d62714c4b90dfe1c2e3c0870a9c4f0ccc19a8303053d388671085da9c4b1d9c3594e2385e60bc406d4e21806200cc29f4e1f84720b5414f4e1d85a60a7270dc2d1053d38662898e178eca1d9c3924e1588f61252709c01d00660e9a708c333066e024c11582d3053d383e1a783329c1b025422983870845382e5e783db178900060038001056e098c17686850ede1a9a704c0c3018e1432703c06f0791381636f8e038e9a198a700c0cd01a600da6ffc6090e6208be3b38778845b08b411785da9bfb01bc22983c89bf7117406d4df983b614326fbc0c1019e086a6fac5eb0c0137ce3b786f6883702541c0841a9be3113403783ed06fe0f2a6f7c06901fe0fec041441b8896106a6f6c44d07ea0f226f5c60906be1dd43bb86d09bd3181420a8de789b2379630487111bc71e043b94de185aa0a826efc5f50a8a1d8c397c7770e5d377615686090d421d4c3bd4ddb8c0a105426f44718ad609c2234c46908e2036a6ecc11d0325375e2f185f69bab17dc2df83089ba7181c17f833d064509c611882d104e1374630284f1090213626e7c25b0511) (q (ReplayFast.packedGroup 6 0x109c2128bea9ff73aac6eb4f739ee60ef27fcc10301ea2fc27c0c43907ba3e041e04ff78b261a5a7fac1c7021e05f27f9c2cd06b13fc639387749fdf164c2cf4fed81260b4c06d4feb8216043c5ed4fe98c3e18da739c0631ce53b060e3817d1d8205127f3c2a704463aba7f2c22105523aba7f1c4470a9e0efa7f0c1dd022a05227e8c4531fa13f7e0ef832d05a60d6270ec32d1c393f7607b80a69fb738943694fd98a5e15127ebc47b092d3f5639c872c9fa712242514fd1870e0f2a1d7c67703510e961d28021075d3f3e02a8381074d3f3617c86b906113f2e38387749f9312242524fc78e021cbc2a185c709293f1624484a89f871d6c3a185989f831cfc34e4fbf89de13a27dec7230a253eee0c584e89f731c0c24b4fb78ec617da7dac48909cd3ece2e884e69f6316ac2d480db03fe3ebe23a8526841f16ac06d41ff841e07fc06d4fad8986148a7d5c13509493ea609581a89f4f1a941584fa586760d827d1c165036922d630485b90bed0c9e17d8326914b229439f88b50c061dca7d0c2d51f3f08ac14f4f9d811a022c7c84f9b9d5617da7ccc60f06653e5e0f781a69f2b3ac438a87650bed3e4e227847501b52296046808b114a22d47c8c5310b313e3e23e84de9f1b01943708e7f1cb21b7400682629f17023c07a80da9f130dfc1f78e069f0f01540524f5382063d4a7c2c37b07be3e0e1df8f819dfa01da271c45903aa3dc4271820f0a193dfe0ed81031e093df603184b30ede38140a34f7b8346027a7bcc2b906ba0d1a7bbc04101d20a141f280769eeb01041ec83bf1ee73bf403a4f7189c63762294c4cd0a513d1604f8f4503e93ade1ae81c31d6d3dbe0e68311028506560c88195023a139a7b6c055014d159e26a850c8ac3155c3ab438b8ac2159c2ed438987160e242ed4ebb81160afc75d4f6b9cb6098a759c3111d6639841304f6987e60f3a7b3c5a90c253d96166810106d20bd278ccf1905593d8e0cf81f29ec310ec3944f5f80d6078c06d4f5d86ca0bd27adc63f0dfa119a7acc051014d3d5e1b283589ccb19747324f0b80d63c2a7aac0d908ed3d4e28f821a9ea300640524f4d83ce0d6214cc321057e19a434a8f4d00220a627a7c051014939ee07b8e7a9e9b0c840e4817c9e970b340f38f069bf7079c6fd4f498d0218927a3c37907793c760f1806b1e393d16321867c9e8711641e84f41856e15442ce4dfb85b637ea79fc459079d3cf632b812e9e7700ec0394f3985f60c8a767c0591d9d3cde2268e069e6b0c2435886d106bd3cce70186249e63113423b4f2f86fe381a796c03507513cae25981469e531ca47324f27833604e2792c65b0c493c8e1bf83d09e27009c1264f09863e0d62777c54b07a13b9e31c80769dc718ac3574ed985b63b5e22d80da9da737fc2a34ed181ea029a763c71109b13ad618f835b06b1191604f86450c7201ca748c0f9014d0e1630486d506c10e0e1c283830bb53a260e587289cf7014c0534e798336029234bc2b5054a088434b82969cdf040c23b44f783a213da72bc0651cad397e0468ed28f030adc7714629887e18a230ec0670c391dfe0e08e6e852b022c14a477d8876397a3bdc2b91cf11de60468ed68eef0b0c777477180ce3a423b7c4411cf51d9e0438eb48ebf0704789475d80de3c223acc1c11db11d4e0e08ec68ea310e4773474f8c0e3a2203bc06100ed01ce030807280f3018403c407580c201d203dc06100f5166630185988b2f180c2cb44dd8c0a137226cc60509b105f6044817c84c30194130429781160a5a0bfc08902fd060e0448182877f019c1df409f810e027a1dec06707790f0e03383c28783019c1e0418181120602133c06504cd098e032826284cb0194132414780c6051a0a2c0630289050e03181428533022c14c4417811a105a191c6070645137e30284de89b7181426d43278c0e0c9a192c60706491d363b387588e1f1d9c38746bf8ece1afa398c7670e611d263bb875c8c431d7c31046598ebe1962394c76f1da1186e3b7861a8daf1dbc3a446d58dae1b5235cc6d70d711a9636b86a48d271b5c34946778dae19da0e9c72903a51c9e39487268e331ca438c47078e521c1a379c7290de51b9e39486e68ceb1ca433a47438ea61d0a39dc7530e751bc63a986f08dcb1d4c37247338ea61cca315c7810c551cfe3c0873e8e731e0439c46cd8d9a1d4238fc6cd0e3d1bf636686fc8e3b1c743a7473d8e3a1cf2340c74d0d01187e3b8861e8c131dfc30447758efa18223aec7750c111d6e3bd86088eab1de430445cd8eba173233cc75b0b9918ae3aa85cc83a719e40e940178c56005a312c625002d188631080168c3f187c00b461b8c36005a75bc0e700c23ada790c32103920afc1a34f1f85a60d3c14e4e6d821e018c7364f1b837e3c6a134c06d04d13ac63028eb09c3f024c70f4e1b8126386a70ec0931c3937b60378dec8157023c055447180da11c220ec0950839108604a842084db01b4136426b80da09aa137c06d04dd0a76049829c853f024c14f42a181260a82151c09305450f2e03783ca829301ac0a440a9811e02a2041c069010537660488dd8832702440c94191812206420cbc091032d0f3603783cc879f01bc1e74dfd870e37f2138c06d04e13c7616d8e929d6f3adc0394f1b811204340ce817c9e331ad4350c7530d413a060748e809e2f) (ReplayFast.packedGroup 6 0x337c423508b87ba0f8c6c650899d9a18d412f87289e6b0be479a508786f23dd2842cc210611420e76582ec901f203c44e825b0f950ed61da904aa0fb21fc403825b0f8935761338e61028d337e095879a973f09cc5cf4c6b831606d2437d02121061ca2409c30b1c4a1c923e6c06f00da0f7c13e8d5c8f1709ec5b04721869e0dc2367c50d0c2d1afe13c82751a250ed62f585ff099213442f5806f00da0c6c0b2816b0f9a1c8483e806d00d20ed442b889d10de21fc409847b0bd2144c39187250e021c3c24a84b907ae0f645c143b580de01b403586cf109221e43c58807107216142f382f919be32646b18c6b0a2607c40f6810b076a1c9473986bf21070d0418946cfa102213442386cf0a254206037806d0b0a0edc6b146cf88f61c8c39286b10e1e1b3c400907b85f20c24428c24710a11c863e6907f20f6096c400880f100e1c84401507f80de01b483ec5a30aed41ee44e886f102620fc17c85130e461c9439586b10e1e1b54184827306be21fc23d85e9062212ea3e6c7cb0f8a1eec3e085130e461c0470a839f0f991c8623d86cf0a261c2c390507981a6030423b4edd8c761b7c1ee8edd07793de60e18f78a0ef0adc72b461d8c3a098a71ec1c7039238f211dc5d50bb208ea83ac2c504c53b9e77386f8a0e7116c1e550718702108a837c2bb01c61b72836c2350cdd41ae26b8182a0d3022c0448b8f065a2cfa833c1d1058e0d32832c1c7021e051a831c38f0bb541862728e0ca0bf0af4133505d80b20ea41d684a10811416e118829e8d3704640a4441381e6020a14bc08d0b26088c14b826305cf104c347429785ce0a5c34d84138d9a1672173c2e70826167282cc457071e107282bc75b0e86165a82ac7430e2d414e0358069042e05c2828c7630e5e150a825c5eb0bf941262d190478bde184a822c5df0be540f62988542a06716f42df903c9ed707647f644938b8e124c2a34f33836e3d640da4d058de61cd2219c75b0de210ca67ac4c31f9130c602a80aa98132dcc6a383d91a911e9e3aa8e2506111e167b58076824b04943c287a7106120266a68251884a351a092c1250132025404987850fee094481a8897101222f25fdc5e70a66378a408c33b0d8317bc360480d855630c2128c099024a1e143ed88750fee00bc00d802d11660eb412883a1048a34723f0c095012213aa3eec5ed0bfd1e5e016866e8f0b0264208c5eb0bfd0a467f88514825337947584125813240cc3ee87e11a0a33d43cb881118120494826880c824b20143c28607011e0214049809102f618243b986770e223e3c04e8411180e2fec0d481a7052204a40928f330ebd302681a880d02f6023c048809d181140be2cd86189a0b20b468288109aeb0e8433cc6791a2b1c1c24a4809852610546ba47e18fc233d44044d0585fe181c0478091041206cc65ac1211c6120260478091196a1e5a3f0c6070fc233d44028773206a1c44406817b1d622022680c50d0c311f863f087070c0e04ac24b85bd1f35321e04e82b08fc3181c3ba40998636321c04c87e10fbb1f7467ac5e30c0e3e6a65cc30b18671ae43b685f698571514610c7330d691f8604c87e08ff70be418540998636321c04c87a78f4e1fea416c08f0122411a40bc12103711e9e6eb87630e921e0e301882c88271c7475143af98a6067c5ef409b875e182204cd0330636321c04c904506ce0dac065802d0cde30842098cb90135104e30387b50486103e1178e9a8137023c049809d18562ffc1888c32813340cc18d8c87208a006c016824d1a0a1e9c65c80cb005a19bc04a808f010a024c40b90511a02412c6848c1d19ea332c64782b70f2e1e0c3c8840f0826026404d81c1021e09647334d058f4e32e4065802d0cde024c1b290511a0a412c3cb4cb98526205e3eb8243102e178c2fb87630d623a6a3d3ccb90526023c00d802d01221e9c3eb8251209222aa65cc095011e024c0488c07198e40bc65b82ab198216d42138cc89843006c016824d019619bc04780930f2e1e441218cb91a0a0c8461082a71a294146121824b0fa1413e2988544a09b0254048850109d5412e0478093183a067c6655049813a09146015047842206da822c08f012208240d981211d3e1ae430386089a0b3414647831119e9410e20a84d8a08311f424b5035812a024481b4c87906240cc64390350f5605ec44b881b05fe025404884ed110a122443a812b061640fe35b87071fad166620a8598a07b125c81dc30b20731ae43844cb9811e024c0488c03196e0a9c65c5037891213b281ac08f012232d610481b6990f321c3fb87db04861d3a643c7f71036032c0168091205e19bc3ed8243196a0c446435033819200ac0a450318eb61ccc2a14f85887e3e12817c01b005a094a318c6310be540b630387488647181c191502b8bc60c542fb86318c621db27dccfb90ea940a67e58494a04f3b1472e814292a325441cd894486470a4c3b98e870645409611b82390bb5408e2ed8239066d3bde04582b51d45105e21f837b07863bdc20b502180ca087c30d501f88860dec2ac83c2a03b043c739501b811a11043945019850a354a80bc2c303a21b7280ac0e301da2bda809c1df20230cb40c8500f820240360ec80daa0170404804c1db01b5401e22d83cea00b0b24115829ca00714c42a350019fda036c04883369fff0e841cc88509ffb))) (q (q (ReplayFast.packedGroup 6 0x1bc0348bc5098204841e980d3019e2f1c14384630a1a134c45084890bc212a41c983eba12e17cc37383ea963b154c13d82b701da3e341e1800f002a41da58dc06f00d22d3c5aa83d516a12c3e0378069161e2ed45e183e117912c3e58c8bbf07aa2f42582c3d516f91a4658283d5160114b65ca83d51735130629684c100de01a43488c8517451a462968b0f00de01a4348816516352c661ed8b9e90d70f4c4354691898214b43488b0e961701ac0348b2b07ae2cc2348cb0b00d20f5c3484b0b80d20594591469182ca2c622e7c3110ea514b62e783e50a5a1a445a5806f18f91a46260806f1b29173e29684c1161e01bc6c6816518e514b61ef83d909822c3c0378d9502ca31d2260cb0f0b9e0f4c06980c10052006429683a7094213041ee83df1902130c23b44c180d20f4c0148019074e128406980c100d62c2c3488b2309662c7423b84c1110616343e2452d80de2c842968c7700de01a484f8b1a8a5b14b45a5c165161d2c86587887987a62c847ff452d87a600a400c83a710f20f4c58784a10a5a315458bc52120f114b603580690a5921e60348b5710f22e941ef8da290f3173c5ab8069161e13bc1ee8b1702be2d2c288852700d201ac43c8b2889f7199c38f84fa96af01bc6cb806900de36745d14b2f8bc217da58fcfff00de366c6e04b0f8b9e13bc58f8b0f1b4231fc5ab8dc50a4605745974b5796ae01bc63d4b5780da01ac1ee8d69195642546c34b0f8b9e13bc0358d991ffe2d5c5878c4a96af173c63c84b3163e320c6cc8fff18d22d5c8458c6e98d313bc0368b0f18d131e62e78d991ffe13bc63c4e3f8be638fc1854c7980de2c3c63c50a181d209e415b87291ce618d400280729b33320c0378b1f0b9e01b40358d991942353c6c090958966422e13c87c4990701a45d38c831fff0f4c83c4c838b9e3ffc5abc4ef161d2c7e0348b57163e2d5c84583df1905422e0378c7898ff01bc7ff8c7907ba31fa7ffc069163d2d5e5ab85b51b4301bc7ff8d9907ba36825abcb570b9d366e83f8d9a96af13bc1e9806f02ba149483c8dc120fe2cbe035806916ae2f3c597851110f312cc43c4dc580de01a45e24d9b80de01a47058bd48b9f173c6cd908b1b8942461118e569fcb0af47f2454998421522845c3df07b20f4c80e8db8a0ff0f7c1ee8dc89b8b173c6cd8db187a601bc6e283e5203a36c2738c2bd1ce13ffe0348ba69b37173c034806f178a0f4c5ea901d07ae2eea6c9c0191d213646747826297530d645d74ba184e641da587c15d0a49173e2e78b0f00d236445d0851b02ca2ea25d0cb0f0b9e36446c98d9b02ca130c1ea806917420f4c8464d9b961e3644034909490d73ffc1cd886a9b2736448528b0e9b23173c5878d9107b20f8c1c9806f1b26146c6cd4d9380de059483f4d918b9e2c3c1e9806f1b26146c0b284c3211a36426cec06f07ba0f9c6ce4d91a1163642619cc331d3d366e0b28d9a9b270f4c261908d02ca364a642cbab07ae2e822e7d0910b9e32141db8878a123429c5879091214201bc0b28d94a14f2c3c84890a580de01a40b28ba2a12301bc0348bc521420f4c06980c100de36c41f19090a143428458750a38b7e0c2a850c3d301a6030423b802900320e9c250806f1b8301a45e28c7b9b820f9c6e24b0f80de01a45878b1b18f631dc84fc3e718f931ee2e78b0f00de31ec63e8c790a360a1c45090978b0232167c1889c961f0f4c06980c1161e0f741ef8c831902321428d8476964300a400c84c3074d089e2729070844b089c112862a961f01a458b8b21161e05ac58f4b2180d22c8403581eb02e2427c28d9096a13f01a41e99079212f1a4458e45cf87a6034c06080690a1e118c2e7909708ee2c7284ec6df1cfe380c36e800b0289425e2879096a137096c3ec4b9f87ae2ee25c1cb9f1705425e1e980d30182173c23b90968dcf1b9c3b550998f5207bc421509788c601a45e7806908c642560b28ba4a1271ba4343508f85861a32638c2750fb1173e2e78c7108c60f4c06980c100de423c0b2909188ee3702847c3df0b9e31c423183d301a603040b284771b91173e23183d301a603042e783df08ee3202840c6b1061d173e143806f00da319463e827d0b9e3e0c3e945cf8b021f622bbc5770b9e15ca638c46307a6034c060908108ee31c2840d08102be118c1e980d30182423a6d2cd9907be3692840c06b00d242040bb508f88ee3682840c3d3050e134c25090809b2b36541f283d91b3936566c683df1b29420603783d308c641e483fcd9707b236427a8c0c11ea132c683f8cb10342305a83fc1a3033a303280ec02900320ea27c1c5ef20fd3dd606980290839373e0e3901c966704e40b74b0d8ec62bde358830895eb091c74d4ad990a22c3c579819f161921464288af703422cca428c1a3033a2bd2407c06f00d22e8c1ed8baa8d2301bc0348b2307b62c6a2fdce3709350ed600a80071f050a1e1da82870bd6118c43c907f0f9622744079080850f0a1c208452d83d605ba143ce4720960ed42fd84d1099220cc4268847100221243dd82f908f6214418486b70e0e1c9c24a85150d5e03bc17c83090d6a1a442f487bb0f1201bc036806900be006401386bb0e1612e425d843902820de414388571eea15d4296825315b218aa143c25b06260d041ae87291b9e0a1c31a8ec4a11b00a400c83aa99bf) (ReplayFast.packedGroup 6 0x96612c834707a61a441ec83df00d64074651475f8c6a01ca348c259068e0f4c80e8b0a8c9711f424a45678e021c8c28c452d843e2e8212cc25907a6407227ccff10a31130628d8566876713940c942599eea0d1c27c88790a5a192c587875f02d61304085806d00d2017c1d98691087e0dec12c8b77169e2e545d682b7038203b477f4259821601b4034805f008e09645a28b49169a0adc0e68f6f0622189c32f90150c3e2c8c10f8b471d7e2d0a12cc047021601b4034805f038209645c98b711ede0c44161865f0c4e187c59180e1043e2e1c57f8ebf16c109660e0804702160f4c06980c100da01a402f80ed04b22dd41ae82b9163e3b240fc425981da0704085805f056e1b7431382590c42097436087d28d2301a45db83d717990ece1a384f910f214b43258b0f0ebe05ac260810b01a201b4034805f004e1a445a98b7b176e2e640e08379008e03b415b83b30cd62c8c5c68e1d053a2cf418f819d1fe91e1e0e080ed1ce51a461a3875f09f221e42968b0f07a6034c060847702d601a428d84c30d2207040e78b588d2310fc036806910d62ddc5a78b95177a2efc2598b1c8c97364c043806916020f5c584452d868e21e45828069161e14b415b84f90ebe05ac58d80ed03821304085805f1662192c3c38b1f03e6066c0d18f510d211e1e034802701161e1c5c78f1f06e1192e58282b701da0344034802706ba2ec4325808b20d20a745c7464b80d22ee4023837903822c14085805f0766195c5918b8f16560e6409743b38cbe0ecc3254b31868e21e45828069161e14b415b84f90ebe05ac58d80ed0382130408580c100320f542318b3906b60d745d68b3103ea066c0d180a50d212ce615b80ed038201a402f802703f219fc58f8661011602247b78b89167238745d64b318382042c034805f163e022c0448b891fbe2ce2595c069004a066c0ce9013167d2c7e33f867b0cc21ca41d9c3b302892c3e43c85b5161d2c160368069160a2dda43ccb1f09f221e4595834707be0f6427c875f02d633b2595cb1f068e0f7c1ec84c109f20f4c06980c108ee039c08580290032143c28d84c316560e9c0e0810b1662198433f81f503463102595c50f0382039c0608019203a2cac598c6591b752cae330867f1cf207d2590c087011a30ba58fc34707be0f741ec83d3203a36da583c7c102561e3a27dc48f0bb513e61a38d9b09820484035806902e2130458f851f0a1e0d1c27c810b09f60d1c1ef8dca89f7073c22284b309f61962407c3610676185a27cc4c1024201ac0348171068e366c1a384c107a6034c06084770216033c0608069004a0064287851f17a6073c22284b30cb2199c105871f0f3e13e426a8193168206840528b068ebf1d7c0348b21101e2e923afc34707be0f741e980d3018201bc6d28da31dbe1d7a590c75f07a6034c0608edf00d213040908b1780d605d232cc1cf07d712cc0a24347868e19641f547cd8556027a32cc3d300de36c458b901d07d30fa41f183e51b850fa66d783e71b650d1e1f584c100de0fa4673865919ca0d1c373c0c10032029a1a3c06f00d6322c085806d19aa00f41e9805f0052006460b808701be0d1c5968ccd1d9a087c31b861f0cae0e540978ceb09220e9a1a3c06f00d6322c085806d19aa034406780c1004a066c6588191063e1b9c67481cd05860c447b786650d960d1c1ad82f48dcf03440608f5c8cb31304037806b07d2322c085806d19aa0fac06780251d020adc31a86950cba3dbc674865903361b9c60b8cb120260644670831f1fcd1b9e26083eb07d21b9c32cc06f00d6322c085806d19aa3a0431b8657007a0f4c0978491211a0e6467543e987d2118c1f583e707c62c8426080e7007a0f4c037802900321f3408581c103ea19fc32c812f09220e9c6d947cd80de01ac65443e996420fa41f584c100d601bc652810b01ce00f41e980290032370c1f287cd1b5e01cc1d3863709223cf2590c3e90982030403780190336068c59080a518852c86260819b07d60f9c0d1806f1ea231123afc4c102421b96035806902dd0fa61f481c100d601bc0e28ca7098201a40908fff0a3605c21f4c3d301a603041f4847684b31984085875f04b218821f4cb2b1b260fac26080e7007a19fc31c807308be0484035806903762c840b884c3099e1e743cf87a90bc216342f987690dca0e641f44b2d80323c4a595c50f07d6039c0fa8b2180de13041f586e703460f4c80e8c3f07ca3112373c19b1ea10fae0378069098201ac5d18b2d02160fac5908b5103820514330867f16561b9c5e18b4b01c22cc25a5c50f00d201bc0358b2d038207d40d18b319b262c0a373c50f00d201bc0358b2d0382042c0a286610cfe030400c80ef0dcd2cae034806f00d62cb42608ba307d62c845a881c102160514330867f07a641e45e180ef08c607d40cd81a31ea22c0a591c08b0446187a590c06f00d205ac5e243eb80d201bc1f58bc4896b010c0d0812e87d70fac59084c307a600a400c84b496430fac034806f098204841e980d30052006459084c3074e364c5da8b03083a10a45e04b21964201a40358170964301a4037852117891b9e0fa819b0346029458143eb87a6034c060847700d201bc5e283d3005200641f584c9096b0eac58743eb80d201bc5e18ba300d62cb45e2816b16a21b9c28884b511420fac1c98b0e8dcf)) (q (ReplayFast.packedGroup 6 0x25425184a507023c3a625c3810992128a624c25910bd20ce12c8832988f17847cd4c458e263ef2621c5bb1f35310623d874c83f707ec06d4bb98e0e1cd2351c77317721c443514c3f85f23b8c3fd4b938bee1d8c35887011725301619d8c050bed30ee31787fa986b07bc0d54c2f9f961262612c66f0aed30762998bb8982f42043b14b238bd63d9a58fcb1f1645304623e8f8f1c5a1252607c24712ed30362c48f0c864f0c9c7198e9a980f0e7c70a4567825607bc2b38fd6980b3ab471a4bd38e121ae43fd4bcd9c4a0c2a5e2c1d501b52ef63aa8e250ff52ee63018fc2976f1d8c2f94bb185aa16da5d2c12b17491e6e12c879a974b126c81c830e908f096442341a583de06925d0c23105a20a725cfc3f30aed2e6e2f586169733044409c4b9583aa086a5c7c603171d2e4e24b85cb06152e3e2988fc2813704ac04d4b8d9d5617e20d3c1ef034d2da60f784f896b303847a24b4b83923aea435c57b10d50d1e0768346969303ac76e4b43810e41ba59fc0f105dd2cde0329016965703ac7c04b21839e3df258cc2c31d6518a607586289153175c199489f82022d0a44dc45f165512d608684b491030f7c58c4867839641aa42dc2cd201d1fd60878ec08fe3010c7bd4295857e0a523bec0ef0ef91dee076877a8ef310fc3bc477185821dc23b7c0670edd1d9e01d87668fdb08cc13647e783c20eca3c1c1db1ea51d1e30387828827012c209474583c23dc2376c0b70dda031c05480a70fbe008421046ed816e3a1420e87df004202aa05bc573071e029a050c0a1016e021c0468745049e309234ece85083a12241c084a88af33a1420e8035071a3eec15140b7816e0284043808b049e1d1460e438f803e008414f80d9083902de05b8b0b0d3a15e406c82d5083a0e1c1c7457996160a7c01a841d08ae114c1c7c603011a022c2bb87e7114906be30986190ba20cb427440b58ab20ed2050c0b70af202d407c80f50a4e03cc07b80c50d3a0234043808b035e02841c78d7d1af6338c28887ed0e8e226a1c7c0c50d3a2c2c14f82a104560e3a351c5c709bd06be0568003011a022c61880ab003e014c14f8d7d1a1235e45c68d7b19c61bb41f18ee70ef902d634e80a700a6012c054819b0c0602b400180b501120234043808b0d4635f46638d09171a06bc3768ce300e618ec34081f50a222d2a351c0a700a2014c025801f01522c2c14f82d305921d140cd8089011a32ec68c8b6918be33ec69681af04f22cfc6674579816e15e406380f91d0a107401a802107020e342748573015606c425480ab04aa1a8a2bccf6d0152029c00f802100a615e4210841d01b2112c14f86a28fbf062c3d6c4e90bb20cda351c08901161a8c3a28cb71a1e342c0d785271996144444d83a110cd1d1659b86ed848e090c3f846a381120234043808b0862330c37686f503163a1c35287450fbd1a76046808701161fd4454824b05621a7435187110de610c4217839307420e6c22f887110b62d5c44f84c70946122444047458112022c1934579804201447e284208ae703140638239853e00d420e40b781120234043808b09de02dc3fa88a904960ac434f869d0d46389438886f309ba10c44488393074221c42448b58816f13bc04680870116180c05b8239186a15cc11e8053015618247d387448ae702340458087186a34242b98fdd1afe012c5c68283166d15ce045808d1a12021c61a8d710af203cc2b94579810e022c0468c35014e012c2b9cb8d04fe2cda11cc0b7011a021c5858239018a0a7c150801f04560e3c07b8c471642309413b8b36871f02340438b490112023407980ab0af206c4196838e84732c2c05b87ad0472093c5c742398112021c0468c0f03c22c2c59085b10592311c624829f0aa2009c11c88a51dea11642b94b8f810e02345a4cc25164230ec1398b368f9f117416a80da8f5b2c2c044808d0152029c00f804b00a6014414f82d305920e3c2bcccbf197615e459b438f83360234043808b035e0e3c2bc87cf0f5a2d2459bc7cf04961eb22bcc57916d209e468c457984e609d45cc438f99f6355c6338d3f19ae2dec13f8b3e816f180c056800f000602dc044808d010e022c22a841d1d0a00d40108381071e0e1c27282550af2301c65b8cc3198a029c7488fdd01e633246608b3707aa09fc03b86350db20efc3f3c5331f8515e6044808716160a8c14f80c505a60b5405383331822303460285d30ab215e445247e588b23e223a2c089011a021c3f88f9d0e8a1bcc38c843109ba0e4c1d087e70fca12245c4c1350951069e3048677034d220604688811ba22242412c5d306611f7e043808b104a1f7c12582b096b312a4090830e96af12fc2914b558422149a5a9c18b161d2d36114866e96971d6c378842e8e8f3e741258fa70e8d2d261588fc11f3909162bf82451fb12d1e165826e96870dac10d4b4183d6145a59fc03d1d6d2cf607c80a88c3b0a9478b43b5876a187259cc22320bd2cc61d0900296570f741f44b1f963e382a591cb1f17a923ae531812b11d52c7e83f8c7a963b31045df86458076191258dc21f05860982587c48909d12c2e1188e1a8c8b037c3224b099612090c12388d4961322fc12588c8960b08241b743498c0e0d22580c2b901e237ca43cc089021e071c733486b8bbe14bc82885f28f9b0be46f146918ab241d21a3c1a30f99) (ReplayFast.packedGroup 6 0x3540f38e268d3f048465c42af8d3e1b4c1af8363067607ac19881bb0516025c1574817899219ca158c7550eb63894350830d0562025c40b4af78486330a46bc60511ad2b760f78acd988606aa52dc09d15b92666155830e8b7326642dc85c5197110866ef87630b922bda0d4c5bf2109069e6078cc2813706a40d3809b1d0a2c8c56389d315a6108451149cb957227245648a17084318146c3409b834e06a404d842107020e3425481211a1218142dc89c3182e2afa339c135095506a604d81a9091231542744573863637d20d4cccd01361224274818d0ae6026c5a981a720921224274817903522b4c4868a5d159e274c56a8a230496272c29782f9179a19ca0d4d049159a06a448288d91a1e24220d4d049091213a40bc81a902421a7425484571ece0e4c30c85dd180a296a566cac91392343c56641a9988606940d4809d132d310e33986771c4a18242e2830a94b7296c52b44c5890213620d3c4c50136069c210838d189529de1258ca6898b026c24481a718f2312c20e844b098a132453b44c5898a3f246fa81610811137e1258247122d069e04d81a709be107c7d644df834e10847428f670ba6310c1c68035013610346bd81790c061d543b98e250e2235f42988d051b26137c6e885cb1b1a26ea6c9c9c5198a28426becac11afa2b2a6c6c24b1799361e1258cba9aff092c123891e9afb37445594d7b866e0ccc6bcc2d3053d305e1258c169ae3092c48a4d098eaa3894254812121463e6a621c40d0c061d6c3a18d7d0b36310c2cb4ccf9d4e17da653c755179b3894398830d1ae2151a0d3c09b091213a40c68573034d29de24484a31f920e0402c83a8947b04843fd4573869e15ca4e5c09d1f2d26667cd87550b7e2f3246dc1211a11069e0d3809b16a612246bc86031332236c12587550e62400c1c9839b0946131c4784999813612240d385311af210344e58999013a092c66783930736128c2638a3c9397026c24484e918aa069c2988d79081a329c4e5824b013a333c1c9839b0946131c53b4ca78c0607bc3a4896d0da2329a0d3c09b16a612242748d790c06273c52c890702f23154565809d034d259e12189669a1334248014d7981362d4c6bc86030eaa1d9471286031f3637542ef90490c5935e6206809b0c061224274817918aa35ec6bc896d0b3635f630985dd1f3535e64ca8775013a19d43798d789af7026c24484e902f2180c20687550eea1d2471287650cea1bcc3688d7b12da166c6be8dd51bae092c4c04d7d83de06941b1812105be1a7422585b69af712242748179081a35f46bd89c69afb122427481791c6a069419d81210d3a115c30c4c559afa107401a80290042130c62a4d7d88963eb26bdc09d1af310c40d48d71872604842544d69898e1292660ce251985026e660809b083e3a1406c80c708ae0bd42db4d5789022a1a68cc2e51e69338617c8d7499af11ec5534cc181360d3c77086189223092c1238910990337fc81e4a9b874240a254ac17905160cda46bc47d20511f7e17c87571f6d1bbe1258c668ddb0bdc19b409b881a026c8248ccd0dda26bc54b8a9b13f62a7c12585e71d311bb63768cd715311bb68248a9512da166c30985dd199115e62598bf4813710348248ccd035e026c2bc8905121a32044844579996e2b4c37789d2813706bc666809b11ae10342bc8cc1120d15e6376840d198233820d7c7df0af2115c0d74ce1a092346467048d7a092103446b88db13a21f7c69fc28b1839235e3768d3f209210341d08b8f10d60a2c3ef88d69a7f235468cc18b037204845c945739eea025430c882508ae16ac2b980da999b17ac5cd8b230c26107482c838d09d20cac2ed40a185163e4204dc19b0c061bb4050840d0eaa389404d812b199a25b42cd86130bd63462652d03b0935026e04e812b0c063294206875b0eea026c35086f10cea05e421781ab09d21eb40df80ef071a0a2c585838f083a307415782b1027210d42968be08e6b04ac39a90029983180c660453d8a7a09a2696c18d06ae13a42e886169a3304ac68c87fb0d6e1ae4383876d1fae375c4dd4d1982562e4c4c34d0f849614bc2ef8e969a170be42f3862a9a1330841874bd397a63f5a682ca19198a272a67dc24b161b2c346eb4ce9861e0c2c2e585bf093215042f94ce58bd6184a66bc60312da1d542cd8e250c2617ac4fe8cc513612a563018a9519ae27da671d0850a8d3386301890311be335e2f38f9a999f10c468285468ddf0e8404e86ee8997132c2fe4ccd8ff6260a665c59b0b2d33263018f9a998f0b7c2db4cc58496330e17c830899830e843ba8755171e1bcc398843105522cc237ac38d20c51bbe09584310dde1bd4381867709323ea423c817909d132fe08282f499773f34304438583de0e12654cc2106191cd639a87370d721c1c654830c996f04ac5c94cab8af641125c9d033172532a62e58498994f0d842cd833b0c313296246818f09d1328e1238fd8991717dc3b1872f0e02124c24a4c858ba6383a641c44b083932061d0886a98ff1adc35c87070c12170c24c4a5b90d6296a63ecfcb093531ee1d08e1498f30e1c63bc453083931d63018748904b209430b4c7385f212046f14c6f82f21372634c31d02dd319e30185311bfe1512586c2f9161925b6301853120ad16062c6858112d9305e60b85f698bf145470b85f298ab)))) (q (q (q (ReplayFast.packedGroup 6 0x3fec623897c9027263400b88131446274c55b82f9049611ec18486b707423452409c017131a180c29887550e62264412589bb1026261a4c8cb31131925e64c6899d137a26444cb89790bc211ec301853119c126f612583a11d0227842f18c8b172526764c68017149a297423d86031535263600b898d0b7e092c4d78e1712f526364d88a9f0c06092c65d89fc88c3288c5048461142126065dc8b3090d32ee480146d39d8e1cb200bc6d3002e284c3698017138e2b2430187551c4a259c66146d3802e21a44e4824b0da62ae43aa8e251986285a369c01710d21b4c4e4824b142e330c35b8707155631ec54841878062061a434c4f910d125b62f48ee31985235e5cd84330a1921a600b86030a6238cc43488d70bd638e473c875b073e1ccc125900291af26f44c089b508fa222e3a6875490d32a2454189f510d21204443c5e905f23b8a434c9ab198a27d2369c4890da5214e17c874d08f22f3240bc2471ae10ac612582f905611d3617c85e90e99204e17c85e918811ffe0bc81b48feb0c146bd47a78726151a39fc24b05611b4e09a84c90949137612384dc8b7b408c6bd44dd9986308482744b58c0a180c4e144878c0a180c55f447f84b61572230ceb10e32387a219ce2f08ba2e6a217c4550a1910b682a8596873b01bc76b40178da6005a0bec24b0f4d02de6ed8df2802f38b400b817d016e273450e8a7b152e118c17c839d0c0a2afc0c5848916a613b427785090d3a144c0908812873b1d5471283959986090c4b740b782fa005c7168603109e118c1ca84f9016e2a2a1cac60308c61dd43798773082a1374216842f01120e4c1ce8395102e180c4d6886913ee0be425a417d802e38b40be847f086611842e085c5073638cc4e1824b19c511863ba87550de63894231839b085a103424389c308c226ba219c6050ee61d543888e2508c60e6c2198097090e26bc09a89b9037205e475844878496330c27c89fa88ff299475d860514e606bc0c584890493142427681350d3905f600b8e2d0c0605f4124846307361d543989003049602dc27c89a888c3062c81b42499c5a005c0be86030eaa389471989e7198a26720bec603049205f218cc4ef1f4a2e6a0bec17d0c06066c18f87730e221aec39f8f9d082a2a5426e8b8f12da374417b81790516166c160833519ca0cec2778de90b7a121c3fa83190e921c8c289829101de11840f68e688633019418c87fe82fb11fc0be44f98992412a23fc60304931dd4379846307361054216417d8a62180c51b898d13b6092c17c8755152a17645e640179c5a294c00b8a7b0732235c7198abe802f294c640819b063e180c0be884f10a61d5471287750e0e1bcc3a48723111628344df888705f2330c23183990616092411f84f90a2640a42168e15024e07b422084fd08fe1c7c00b485388c602da427c9a113d61d547128cc30486251a0bec47d1c32180c429884f13d6105417c8de90ee638c4277873f02fa33942dd8cca9903295c7598eb70c0602dc5274a539d32294c6408e331b96270a640ce990c0639e423187490eaa02dc39187311902144c598857d09de092c82489c09cf3180c3aa873116620e84814847b0496266a529ce991cf238cc5294e798c0639e44c98e33831638ca75dc9ef1b0e269275bca391c32295a73cc24b1cf13ace2318a38952b10543028773171e2a5426e40a1882a0e843258c110e0a05e43a180a1066d320630183a1190136ee1d08dba9d5b0be42408eea9d330e8446b4e9787120f4226ec7110e7e1372740c6031cf337fc5984e33a096378c2084e2d89a2412a0d7c18b035e13aa70fc6030ee938762f08f949c37035c23b4d0181b20b546804ddb8e2a1c0c325457389a215ca26ec4151bb613742e384ef0b2e166c6724dcb9b9629cc368872308c6144c2778b9b067637044b1448f806200d424746d38f5a062c3694de382d63e8a6cbc2e905c202f23d6c34f1b2d02de3a48723031613e428981eb09de06dc3d680b709d5307622a841c871f062c2dc88b502421b546f181b5003e07ac6bd83610bb20cec276838f06691bb62998c1d0c560a2c37647cd8ba618520bec6050eaa3894661804505f21dd438c87cd0a7205f2637c4ef18dd05f63028de90e9a376c0e58537021a05f270cc47d082a0e642318495085a1bc43824e178c063fea351cde909de412225ac6090d7238c4184823f05521a8c0868f25096905f60be86630c49382e70c85f69be711f426d4de3836a3b440dc4dd5803e00d41d34dcb8e021d2430285c30c06372c24a4ab98c0a180c55c45bf916a1ae418485c50b7e3e6a6e5c39914e52a3630286031519371612187a69b830b941af4a93957611f45494dbb88f640a2679cdc919e614446e54db3812200b46bd46b3826a1acc7b681b88da717ac1a78d091c5e117428680c90da536c61998335012636926d7c09101260cd26cdc5cb05f2366a0c3c1871af536961818305006d368e10381bb01e605c26cbc3350666024c2e98d96990b32146844da1869e0dba6cec6050c062b1a6cdca111412288c2788de89b3318143018a52916b1db445a46d383c21b4a6cbc34f1b2b389c19a8d8d85aa18526bec5e10bc62802687c3311c3e176a684c34f0c2d33363b987111bb5329e1c0841c988b13c46228dd098ab180c6234c4b841a0dc260bc1790665301612183088da7) (ReplayFast.packedGroup 6 0x354a339cd3b0d7e2e42103c307070507ee10381fa8a6f14dc69d827d172116f63e585831139165e3dc8583107d14de13d828516e5127e245841c875b0064014806900de0eb4203430388b210220c3c18b09d9028605080170dde061c24f85d90ba60c0c25286ed0c2a0a7c2d7873f0669127e0c3849f0ba23eaa24fc3311b66005c37686170c2a0a7c28285af004e14da0c3c1870bb20cac35984a2830f0d5c1aa80171b6619cc0c384a5093e06b4292852b1d4240747c9449f86ae0d5400b8d7b0b7a009c30785970a45061e339801706ae061c0a4849f041605c46d186a903751cfe0d6852a8ddf005c26180a087230e446d2469d9a0634ac2c98d208b2f11b423a900088c314c42cb428b88de1022050c28b01420bdc230869d0ddd0a2e14580a108c21a742df824b1d32248a34ec0170bb221a2145c4610c06222c7fd897a81431184094828b0142214c4e440a182520284298860311161cfa145c461051626bc67d89fa85171184094869d151a0a2a34ec9a904962c344f9428b9ff6387c3aa875b0e321d943a1841519563e444fc828b209231bc19b446188c222c434e48ad899a3a82443c34f06e21dce2d886148d3b0bdc2ec801710d236744b6869d13a62b1c51183a1110d1a76298869d08fa1dcc4dd88ad130d1dce12583a10ee51a76553847b0d3925b66ce8a8713622a7c4fe8a8f055f120415748b1802e133c2e985fc915b0e844bc4887998a40e432548698a023eea3b9c8690c95132e2f684ca855f14c415746ed86aa16ac30a469d9422221c6c946218a0a1862230c12908c217ac3108249025217ac6ce85ef0bba22b40508a9d082a245c3b981790dd918862f5862088c3118434e82490c0a22b42988755014209243028a870e9a27f2456ca9b153d1a7629c801688c304a423086219b3a2a3c6dd8aa68a73133c825446188c217f229bc1ff0a5511862678016849311f46ab41af86aa36341984129802e14040d74017825209245648603002e188456542498252092455880170252092456985e105d211842438f9a88c3005c094824915a61a744ed4249849204a445842498252005c30185390252005c55984610252005c4e786030492174c3b98711158222cc758853702f23652230c129002e180c4e7824908c22b023d3c1211779118630187730e2214dc4568ab284930ba4244818b13b63eec27682f712d904a6094846105d2092434e82f70ddf22d435c8309049612d4377469d85ee17640c58fbb09da115434e8121197217842f18a068493118400b89d302520ba42ec82491b3a0ac2351c24b1952400a230c2e904921a8c298860302520bdc2ec846114ee1e9a124c12905d217640c582491f751a8e00b85310c0604a43518987137617a44bf8c73138925fe17482f70bb22d4c0c584ed12db142465a869c8d4704a42ec82e905ee092c18486b50e66400c1c98b88825304a435182e913b6272a48bc603199906a60d485448d4725b409485310d4626d42f08c0d122d1a8e4b682e913b625fc125896d0a6204a46be8ddf19f615ec5008a1509021a8a4bfc12919f6282a4b6c129002e0ba44ed8abb0a62180c5568481132d22b660b8eb090a7181444586ef988e26e2341c6fd0d0504a6377812911161e9e30289908e7f26a44bf89b308f61f7a377c2e90252276c23045c9a10a400a230c8ad111612d47cd42b184961d543988e25061e0c2409085c90f4e12a2157c24b05f225b2094c2af002e04a40bc82b08253181426a812908c2092c4dd8481133904a62e3853102522ada230c60509aa1d5466084608563005c1578605066e0a2c15885310dde092c4c38ead13750ac64e982b114451bbe30284d5002e1d5471286ef1986261a377cd9b0e7d0abe157801705d2276c4e2824b1c1e0d3c1988a1105f2082437742af937a0ba400b898d031636744e28ac714aa25945088aa7102e14c41728853055d263617480170666263419d89c514aa259450888171a31276e0c5898c937b04d4174498d866612245a9860f0b7922b62f085e313fd1bbe145832d06e20b7c78c8308871f41547c842e985d21bbc1c78ac90c0618866238aa8871f0ba4377838f0f5a05e40c584871ff6283470e8a02871f0ba43778621071e121c45648b18c0622b67fd8c471405188652b8603188e2922174c6ef002e2b2c54c8ad30c060ba429cc7ad02f2062c5608de51d622aca174c0171596273c56982e9158211f429b8603143e0be45fd86c115a114de52c860313190ba630187490da21dd439387070eaa296445888ad03162acc50f847b1fae1d34090812d024e14dc29c81b50c4207ac1b0851506c60d041a184f305d21b724c6c33b1bd60b944b84923896a3fec4bf488b849616fa409c58912451bbe4c688130f5a062c3778ab9111635f44de8aab14022a8429882f91d2926f640986ef0f5a062c4458ab9188d222e55c8017159e2ab45498a190a62222a377c8130f5a062c1a7898d137a276c3778a07154a18147fd46ef8c0614c44f0847d0fbe25f4377857b0d8228123efc5e30fbd27867fd89fe93b71eb40c581790bc23e5462a89c9938633ec50749bd931a204c3d6818b02f2005c6ce89bd1376361c50449bd88f604a66ce899d0a6204a4563499d8eaa1dd43a687191d6228424cbca19110e34124bcc5e90cf1204e4bc8813071e16fc12584b51323)) (q (ReplayFast.packedGroup 6 0x1a7a112c37d0b7a049c2ee85d100d601a43fe883305f2089441b84c71f5637dc7208cb8844b17c42fb87630e0201ac0348fd7199e0484112437d8b7a049c2ee85f70ed61c9c2f8806b00d2201c17c8cb906930484184c515044b07ac634418784b22122096c69f1f91049e096860f024e033c069850d030e174c2e880d301a2033c0148025004e10742768191053e0cc20c3c5dd0bee1d8c2e88f75030e40b463a882a825b049c2de812d0ba20c2454a85dd0bde17dc3b587270ec21aec3b1835b06920cec30685130a2a03bc1be82250c0a1c4c36285dd100e1fe42408dd105f63ce43ab85951029089612c86050e161aec38986c50d62017c17c8313062a100c43f8829090237447588e9f1d363ce425c822506f610fc02282bd10f1100e12d840303821c4c358807b0c6a18ec32e868103e61fec0ce8eb112f1100e0378069178e15645eb437d9016223c17c855506250d2630c85dd0bee1dac393851503d616c41b84309819e00946428403002e064a096c5bd024e0c241be85ef09e213bc0968348894f04ac3fd412d8bba17dc3b184af096613c40e784ef025a129c20185dd09ea181c17d87570a5e2222253c2590ba2033c0128c850806064c4258863026a35a2096c7011fae04ac09685d110161e547dd84ad0ff104b624882590d8a0d6c2e8806f00da129c2ae825b025a357a2aec12109220d6c0358069160e1f1c1048fbb02e213a43db812d02f20c4425e44a7824201ac034889d02de096c1048b0686fb17bc2ee85d110fe201c17c85f70ec61da43b086b10e021cec35d84a710c20964403887f039e13bc3e2907d0b060c4c19d86190b36157c2ae84450b8e0df424b83bd1c0a25e2253c2591092131c3188a3d094d18c61c9886b10f513d641084f1104512f617d8324895b181c623434b898e3f22184c1270bba17bc184880710fe0be43e2907d0b0618c418b43098bde13bc2de84f106120d26201888e861316f427a812706b617740358069095a17dc3b086bb0e1612f41db830905f20c5c815855704b6097c3ef860715ae32e41a5803d0d8e18e403c43098bba17dc3b0870b097a1d8c358835b0dfe0d242ee806b0ab2155c184862b0c1a2b921a4c06d00d62b8454e862a861301ac03485570c562b8c56b8309069209d43448b1a8dff171462344ad8b7a13c427784ad080601bc035806d192a202c2aac25b0f8d100e2e88a94824f16f445785eb11062aa409384ef0c16183c45085ef11720edc42f881905f221cc23d85dd00de01b4035806915422aac5778d6d0aaa1d3431586790e4a1bfc1c98fd70806048422f8b4102e12aae2ee806d003205940b58aab02561ea41b88fdd03752aae23d8aab1fad2a86439847b00da009400c8aa1160a3f5c09c8aab8dfe31b456f85550c552aa645785eb103217bc45c888310e60d6c037806d00d6426c6af8c9509a605041e9812d1a912a860358069024204ac0b782090f5104b6037806900da2de40b2816b18ca3354095812d092b039c0f98e8d00e9049e45785eb1106049c40c85ef117221cc2ee806d00d612cc4508495153b153464c449580da01ac57082f908f61d5c35e8316824f22bc2f588190bde22e4441887308f6177403681270e1a12ec25c84951ad60c442ac8dad0c1a373224ac8af0bd6220c2de84d307a62064439847b0bba17bc45c81270e1a12ec0a0872305f2144c28a80ef092a1c2435c830b06b601b4034812b025a07cc33f87d90c72096c03a8b80892b03bc23d835b00da01a424a8fd7025607cc33f87d90c72096c5298b80824f0be423d878d06b601bc036806b00d2017c3808fd7025604b409387a904121f6412d8d611702325c5788cdd077205043ab80e703e614d47a44a9b87b236da457c5eb115d2a567ba84e69527131c6a748af84b2217c3ec88a1098e01b400c8027115e094c1238cfc91431f6440c825b0bde22e244ec06f00da22666a4884d896635423e5cfe900ed16f63e585bd114209644268e390b7a17ac45047eb85fe0cf418945bd9f0622742ef85bd176e1cbc7c1889d0fd6091444c434780860d1a546c2bb167d1fc607087f09513019484444f780c613da313c0630c4d2a1e0df8e3c9507018c84e4a55838225e2529c3e3008201d23accb4907ba380c3ac8013000a3dca4ccc7490eaa1b44712899906c5293629d8e068b5b17bc2d68614949305ec26d4a1980b20e9a50bc1031d2506be30a82d5035e0cd408d8192942b08644fc4a1389861292107c5a9041d283e2d58618941714147b34a0786da2806167900a93f30d4c1a880da93e708641b849e78a02149a4f0c1ef0a29276e048809509d9272e2d385b6939317442e9811e937b03cc05349b98cd618da4dac211037526a623e8498855b0a4c156435f854a0d7a406cd6f101a340a4bdc09512f5267605f80cb05e9264606c8990932f030c70d4991818e0bd24c6c22b054525fe0ef8e48864f0a4c193497b870200da4bcc10b028918be3178308872317642eb839092db2e9c6c082791a9d248e16b826a916312cc6e742498492335c5474869830a13a235fc2590f7619ce3398b630d7e33e2191c2fb0645214e1218288823304642ed483f9b0234941528d768ddf015474846738dde19ca3dcc44f08ed1d6e12c87ba852f0b1414b473f80ca4282231c4630a311bbe13f827316e51ace5d58d8304f2) (ReplayFast.packedGroup 6 0x32c016826b010a05245934085819600b4135809516f610fc0478afb01222cd40498b6f00ce03340648085021e071c1d48b810c222dd415f832116fe1c6c28684d50306198c05e80e301ca2dc42d98b7c8e37146c28e8b7d168a03940cf8b4a8753024459a81c7012a2dec1bd843f005e006c25984d709fa1c6c73f83bd07a60f5c1d48b7691432dbc2c98b84913b067c0fa48959b5e0492433c76f1df6219a447c5a3019600b4612488995fa2d7c1558b868133223c04c85a301262e2c04a8bc11796164c45e40998bda17fc2f6854b0196024c01680910cde15d42eb8889066e0262444c0cb005a19bc5bc801b1112024c5c58277112a39f4738489581262e2c11180911676023c58180cb01920aa47f28295063e2ea2447c895113a223c2bf857d1c5a1efa447c0cb003600b444787d0913b22cc3edc57f0fb522563ea80cb003600b4447c26b16f209dc444c25316cd208601a8033060d0bf62c4882082470bf4091830a90ff0d3c092487b89ca37e243ccecb05dd21be2f18e831985137e26f8967138d21ae77e822490c73aac655485f8a5e40c242bc0eb14a5214e533812b11e1212e23a85e7842a14aa23fc5e708fd20ee7548852906f076c0ea8c8488670d3c2198b9b106e38ba41cc32f0e8a343a41bca071b4113863038dea871b0e342708422905f0d3c1b641a9849606a2415cfc7176d20a600f8f2c90470b5c8364821848e06a240ec45d1401205640a8b8316d9205640a827904ea346a40accff04fe350a0fbc51103ed173603080e9056a02f2175c5cd04fe0baa405cce51e9638ba3fec04b13791b4e23e85310742150c20a86d28ff3385423d8e288fd7120482147e781260b5450b47df8586099205ac44701691f1e06f80768f330b5414e4797889a0f3a319cdd3067a18ca3cac7951a52360c1398d528f2b1e5414082771a751e56689827b19f11e361cd85428f131e246b28dbd0ab2371a3c4c7891ab6153c6b347898aa615446df47698ed206840ce8c148ed3302c0d18cae8e9b1d345f647579e6e0084041474d98b2067c6284725834606846594713848e090c4c1470f8f2e036a2e6c03f0b991c36142807a8dff00fc03a469f8076027a344c10f0289196e087817e8cab409414e422788aa089a326c45520e118c60e0849485d73b2c175460f8572398a2e6c27f00e5171e1f683c88b2b0dec21f83be8ac300ec03a455f8bc617844f243258896329a17fc2ff0649081e01a8033040d157615a82ee8aaf114c1c383d08a2f3e341df8513801e005472b44f58702307218bc06300ca0c5a274c50109d1108616c826e835310842dd81a8884310842f944b981d2420c03b44af8ec22cba256c5a30add12162378b568907016c4bd43198e920a4436883188777135c65e43b983aa02440818e7486fb07540c8434b80c219321a4c03d021a0674073817f137201d212fc0ff00d2079c782425d81260b4406d4225887e0dec1de41f1821a06fc0bf4115822a1f9a0f6c1cf1e55074e1ff80ff027f146c3dc4127a07e3a7a05bc0e900ed017e2f08c328093049c2de80cf0182074c112828709060d2402481eb043614542568ff080930a1c2e885dd0b7a0c242f788b91892206417c834b10e611ec1dc83bb07a61e34036806900be0df484c81ed03e2121435e870d0e46144c25680b7097604fc02440b7850e20643c685dd0ba6034c067806d00d2017c3f58313105e0cec1a0818b0e520ccc44a850d0c6a05e45c08a53016d012617c825f04ba155c73385cd0cf201247e6418b8ba617440c544ad8ba617443028607112a20bc0c5c18b1f323eea242c2f900d601a4358830b024205bc0b887490c0a181c44a882f0316378a1bec47b05f2145439187250e561ac4380870f0daa330c1858e15097612141b1836100920c445738b450eae09fc074837c86970a1c2de806d00d6131c7d590991bee323428a8cdb15d212c42b087228693074c1128287024e31242e8834b03a60894143881905f2049c24185bd0bba01ac034887308f612e4386870f0d621c941a4830a8907074c1128287110508960e982250bd6220a112c5eb03a6049c2f788b90ba20c74112437d8a6a1f2a1a5c5bd00de131c7d590991bee33ba112c8190b7a13c444a84ef01a2033c037806d00d60d2c64f8d49062208941ac8fbb213237dc673434b80da01ac259909b19250c262f5884283a7049c18481d309de17742e8837d10721ff441982f919720484241834b106d120e09587991f7612b440e437d8b7a20ec27888388613177418486051f350c2618485dd0bee1db436a87630d6217c4093880b05f2330c65c823d02420c74036806b00d205bc0f5836305be19cc3e3430983a617442778a94844b01bc0358c9d096636220e9c5ef0b7a17742fb876b0e4e08944f0837d0ec21c2c35d87630d6209642f8806b00d20c2440088570f120be46618cb9024212140e984af0906124428a84d303d605c2257c76d0daa1dac39381f10a2e03c41b141d383da05041a18a8703a5121608584850975120e022825900de01b4034805f025e195432d863b00ea12bc25c8b7909064082257c3bb077221ba184c5bd0bba0df411285d1024e17dc3b5872713c212bc27a81210be201ac03483088aab19cc3e044f58bee1d8c3808fd719720be440144af80d601a42638fab1bee1e540b8840385f2))) (q (q (ReplayFast.packedGroup 6 0x10ec76a4ae787a603745f880ff15e62b963868bf695c70cb45d04ae19eae2f9a56fce5117bd1b8636f86e11c0639640a2801104c52b5e03480fd01b52b360e182b90e512ad604582bf0db92ac605980b9087210dc21d843d17da2fbc5fa8bf9012a155c40e85a717c92ab615b82bd17ca3be45f14aab84fa2fda554ce5b00f52a860e0815582aa2f6254ac55317ed1a9e4ed806717ca03c413f803f00ee18d43538be1056e22ac5fc845d08ae2fd45f7901b0fe7073c0e587f317b11a9e4ed8be501e209fc01f80770c7a1ab431a86d90d4e152c54a8bf908ba115c5fa8bef044a12cc5ec8a9d82a62fca54acbe504fe03c415d827105da0a945f146a79dca2fbc22b86a717f12a36141803f1f092a1e0a48bd8947b2f8c5ef8be5054a0a0448c4a1787ee281e70380c7010515e66fd857884bf111412f8bf4940303ac03b49e581e2119a4edc3dd138f21d4579423985aa115c11c49bd854a3b0a4dccdfd17d9259e7368bda927f0ca470848f18116424245ecbe3009b3f7c5ed401581fe00541e9804c90eb059c5f34015858a111c2ac88bb002a21d245dc27b17ed22e645588b7915e2bca348c16d17e500562ac84471cfe3a3c1df80150d2122be5f988ad82da2f9a455c0f1058a09e41ee80b4914f0c945f5489389ca3a12447cdfb111b008c5fb425f887e10e45f78bf1012a097a43ed06117dd21de2a8827b102a022c0448be317b60cb412b4815856e395c10e82231af22f8a3d1c5510d361e8a3c2c1d103922fd42728bda8d37000c00687848b4f152c0ed845900de15ac5f08bf7056e09ec01185a71efe036c5f880fb15e60f9c324869b17dd192604684370c911a6e5fb80fb15e615ac5f0827b0a96076c3088be90d362f6440a831117d61f7c72d8f76906301ec579481586fe307234dc1490d36045c1c5468d8d1a2f623dfc81517cd1a9e5fb800f8872019c1ed86a70f7e2a34142827b05022bcc5f38be117be059c7288bdd17d2070c43b8fe306ee003c1bd8b0117de144441848778d4e1efc546828117be0a145798be702ce2f7413d8be11ca22fa40e180f1057610e40338e7f0dba21b604588648f7f1efc142827b05022bcc5f38be117be059c7288bdd06ba2fa23dfc54f07b60aec21c886d0f7e0efa436c2bb0a9e10e443688758e961682436c37917d6005400482bb01e21a9c176854f07b618e4747807704c62bcc5f0804f1bc22f7c152886596162f8a353c54f057610e435386d70b4120c660e8bf4904f2f9c0ac8bf2902b05445ee8805837e1fce7f08bda82ab05545f347ef8ab20de422383c28fd737047ed8c048fd3039c0f947e18fc20aa41528c008fc32ff41538c908fb7120421647d786f23f8a3e8ce6b0c6a3b323e4c45708391f0e02881388f7f3ba437047b580b204e23d1c2c504fa19223d0c03104d11e4622d83d08f172ad42c4895a8e8f11243bf46b385823fba009c013077914de13b8d291aa609d45d542778a6e09f413b8b628a6f33e41418b728407080c29244cb8a6e1aca174c11b0321026640a82e9114202621c7c911127d0ba640a8281050609dc5b841b987ba0f545df4125809e020a011c023024a16243d781b9004604942c486051b0e1ed2129c20b115904960dc86050fa2094c09287f31b660bdc6e2425380461f4400d802d04a617c406580bf0cde0c7417a8794852304ac67441b9803600ac0dc82e902720244148808f036d0ba601190350f410a460dc81eb0242008c265820b026a1e2c3f084ef05d21d1c148838f0fdd1e2e5c98864899706e4090802b003604e481a87a303d61fa404e8acc8373132c3c88023209a06e406480bf043640d43c58cb70f7e3fec402478b8f7e1e2a0dcc08f012206e2256c5d50ba212b23dfc88f0e8d1e9604e812b03551e8644685890f91132e26587919126008c3018c4710ed1e2e62387a08997023c04881b30046132c81a80230f1604ac3d2478b8f1640d401187910f4b21b42c487c28f23180c3a487750eaa1d8c3838e251fae33a443e478b804622ac2c487d68bdb12fc75044cb8f4a16243c8438f8e8e1d547188e2505f60c3c1258826855f12fc2524023855e008c451838f206a225c30288bd082a22146f28dd0885b105421684d8871f008c45e860310ea22cc6dd88848047008c066802f07a2033401780231c0e17b471c42af8046033401782af1c0e132c1e842af8f161fdc1c782af112e276c2ec8db2855f1fdc45e8603110a206c15788b2871f22f44188293209a225c20a904909de22143f5838f11651e2e01180cd005e0f421f4c5d30bae15ba042c3df07d1008e04280230f150ebe1d78c4c8e1f304c65681a118a5008e20880230fb61c3c3c8808f012217ac8258e3902d61efc1ef874c8e1f1c3c3edc16520951c3e0478091036605ac82540238046032406680bf01961c3c3ed80cb017e006c01682f5049a228613e8285050633da447c34f1b5d22262138d4c8fb721fc44a474d99621d3238dc8890e362be41528afe8e370a9c1548b60810b1c6c04247d5819603243ea471b8e361e2e45987db0f151f5609283588f17223c45d471b817e006c716808287532f7c2a08bea81c7412c0b6841081331e2c5ae4085911e0264065802d04d60254049808501c62dec4508b850a9e22da042c08501c7154c45388bb2096154c26888590b161f52042c02b0192) (ReplayFast.packedGroup 6 0x158a1f5c43d088e110c5f88bed17de02543ae42c780ea0f9c5fb4233887a0b1c36e40b784f202da0fdc2cf1d2500263478e6b0dc618d41df800900f104ee04582a51ca9046672c8b3880cb22dc08c813b17e201945f680d707c61e8c5f941d587ee37f208cc13b17e204640328bed086e1b6a08ccbf3023215e20d5c3f717e504660d58bdd02762fc40aa811917c22fdc13e823317ea01ec31f86fd0ef906ae09d8bf102aa04645f081bd03ae07540ec81fb17b1055607580ef035504f67fe8bee80cb04ec5f8811917c201940de813d17b2078c0ee81e503ae2fa45ed8bf517ba0b0c04480ef02aa2bcc1ee8ae882ab04f40aa414587aa3d1a09ec13b17e210e408c8be1037a04f45ee80ef028a12cc5fa81e703c207ee5f48bdb1fd60b0c1888568828b04ec5f8813d17ba10e40778759116d04f609d8bf1087204645f0887503aa076c0ec8af317b62fd45f480eb09661dda09dc8b717ee04645f0827d028a039c5ee81d703aa07645ec8bdb17d20c4409d8b190cca380c0038e590c7604f42a587de828b0fac08c8be104fa06f40fd8bed0aa60f7c28b82c317d2051472e807a83f707ec5f7808d02322f8413e823317ea0fac0de80d7115a2fe45f986771d8a1e8e7c48bea8cef04645f08065037a18d433b901a83f704645f0827d07d606f46fe83d307da2fac020861d17f207ec33bc2b70c4507ee08c8be100ca06f4729808917b607740ef81fa8c3b09f416287a287d704645f0827d01ae02cc1198bf5088a11045f68bef070e10721c6c63500f508ce08c8be1037a07940f38bd9211e2fa20fdc68d17d107a607680e90357271c5ee4145837a078c0ef81e717b23fac1f58bf4827b01cc03c80eb07ca0f7c5f88beb1be22fb209dc1d703aa259c5ec4119916e04ec08c81d717ba039c03081e517ea078c5f481e9037a0354039863d0c721ab43378b0b04522f8c5ef861d156a2f94224843b17f216cc5f8413b81aa00fc1c64119915e2f6408c80d50cde2f740ec8be903aa2f6c0f480d701aa033c0648adb046608c45f18339064207ec46181ab0cee182208ccaf303d2039c09e8bf9150608a45ef803f00e618d432e813b037a077c08c8feb028904f609e81e9915e2fdc0f48af28d23111c21e844317da2fc45f783a987e637f209ec59b018603543378b0b04de08a45f18bdf01160b0434883a9027a2bca348cbe70d2204ea2b4c0890c4d04ee5fb8af301aa04ec141838d969a2f7a09dca1702762fe457980e717d206f406b80d500c2393c5ef803f084219bc58580730a9615a42b58be30c7208d45f68ab51f0a11145f7838d17e9285e06a8be505d72bcc5f4835d0572039c5a68bdf05d60a9450b413b95e6039c09d8bdb03c240ba51ec86d0efd188e2d98be4827728f40de8af3011204ec5f6854f088e0f7c31181e995060a0c1148bde827707ac09d817903d2022451e80d715e62a0c01a822917be0f44141856d0efe08d4221838d17dd2a0e06a866e947b03541608a17a0b62f8a456c061058a15443afce570e52001c3af474780de008c06d8fed05660b5c1668be317c22f941118b0304c61a3c3668f410b261b6e63c8bee8c530b1421a85a08c3f03ac1a543a983b2079c5ee874717e904f6118822905ae00d4016801f10ea020c09e8bed142e0f141f88bf71ebe0ea40b98f5d147904f600f808307a608c45f18bf90582022c11482d7006200b42a58447027a0f0430f8b1b17b1187e36f8e0310ea2f740e08a83028a03b40778feb17ca2fc40ef846b1de504f60188b1b17b204f425981e717e904f65ef8bd917e612cc5fa821d005a009c06d844f08aa2fc45f7813d0af322b4579413d86f6019c01f8ee50c521b6c09e861e823308c45f1822917be00b40138b2b0ad604642bc8bec965700d43c88aff17d92c9e2b5879095f30b045fc82b517ca046457c4a8d951a152c2104b1b83c60522546c0b116362f947278a8d17bd2c6e15a8864960b050c5f981c102d62f721e5c3d307ca0f2c1bf8bea9607008c2a9855117da3b645fc4b018a960b445f182cb17ca0b645fc806305663ba477b4aa186ba07e2402c2d117c6022c1658be505b22fe403182b301e210f432842678d9a1682008c1cd00c60c4400586dd1d163a3c00882668017002c0068d5c8b1f0b5c45c8be08ac7099c7309064852f110c14b4119811615ac5f6806717ee037406380c3018a02fc08c8af301fe03ec56b8bf117ba2f9421c82b5054a0a045508e54823315ac5f68bf701ba00fc1ef828300ee18d431e81190d5a2f94176c2b5054a0bb208cc10517e2046421c843d17da15ac5fc411982022f740828bf101ba030c01f854b0116163c5f68b2b100a0afc1608be917f2158c2b4811917b22bfe2598afd8c222fd257dc50f03f104660a4811702312016030877f0e5220145ec458f820a2fc4063803f17ee0f9c500854b047a18f439e8bf705060f9c2c783a91f122fca57cc10517e22bec06e80fd15e604145f8810117ba2be45f080c515fe2fb457e826a95ff04045ee80fd15e607040458061020a2fc406e83dd0eb212cc37f8bf50c6a18e43948ab505822bc45f44afd806a031c1e84afb886e10e45f7855717d92be604581c1057a09d43bf908f087610f45f48bf515e318445fc4aef856a0a941758eb51d5d1a9e2598a86829f073c0e28bd917ba053c3538af295d3)) (q (ReplayFast.packedGroup 6 0x7a400a8bf9104e2f640e38089009a2fb433b810915fe3a2a05bc11d03d202045f080b7009a2fb44138bd9004a00ac03284350872036c5f880ff1ff22bcc2e78bdc823b07a400a8bf901022f844138bd9038e01345f68677021200cc06c82db05aa2fa45f1831106420a5446180b6802b02045f0882717b2071c044804d17da19dc2ac844704d2060c5f281e9002a04745798311052e2fa20c1c26901b201345f6808117c2209c5ec81c70212019416482cd17c62fa411183210622145c3b8811d17ea2fcc34381550cd62fc4260818284d301345f6808117c215644138bd902120094015806504d203740aa81e904ce036c5f88be50622113c2258be917ce2fd45f783651e12219a134c82717b202045f0804d17da111c0e386770112018c751871d0ab2168208ec04d023a2fb2133c04d17da209c5ec8109004a00ac03280dd02aa036c5f8844f08962fd45908bee81030204018826c823f113c28d850c823b111c05bc82717b202240e381090cee189a040c827009a05e404082d90eed02064e483e90ade175408f404d81022bcc08e854b016e209c5ec867700660094015826917c20c445f48be7009a02bc0e781c1038e2fd45ee8bdb08b20d9c7ef885b17c62f94111827904c639ac31a8a82809b09a45f0808115e62aac015882717b202dc1888be90cee04742a5826701022bcc14b806517ce01345f2836506b21d745f8815511e22f8c7ef8bdb0112395c10f893f17bd013633b81e904ce04742a5808115e609e44788be3104e2f6405b831117d220542ae808906b601322aec1e9102a0bbc0068d910d550a5e16682d317ca2f8c0f4827911e109a60408af304ce02dc4138bd900c600c41348b0b0cde2fdc5f28be305ae07a41428be9039a0a5c77b833d0d5a1572040c11d0a9602dc4138bd9006221d45ee81c101022fa41888be10b3a19bc1fa880517e102062ce882717b221d45ee81c104ce0474012802b00ca0f141fa808117e22fdc06d815505b60b3416b8bf917ca21dc5f0459d80660074503434d818e381a133c0b7104e2f641a68bf1087a10ec5fc8bf504ce2f8427bc311071718445f4434d806610d470383f317e509964138bd9004a00ac0328264823b00cc08e83d084cb3d2c0828be91de60c445f041ab884a21f208ec44d17e205544138bd900c610d422c8bf5039e19dc2298bef011a1ca431a8033079a2fcc1f783f717d6294c57940b7816e11645fa882717b210d40e7844d17e20554084867708a62fbc0468626816f00cc70383d3023a380c31d81ab15e602dc5f0826517ca07a457242c787da2fdc7628bea84cf10f43d18bf884cb00c403282c7059613da05bc1ab15e60474701863b0cca39641e98677016e09945f280b3058d09961e986771556099403b40b784f202dc132c00704c104764138bd90b3a2fa42d380b90382071c1638bdd17b62f9443a811b023a2bcc1a68be104f219dc01983d10a960e2c1328bf904ce1a3a1a6c2d70699169e4138bd90212050a2cec82717b204240e681428adb15ac2db42c7904e2f6408482c7059e0b2c16682c917f22f845f48be317ee154459c8e590cca3dba271ce6116710b1e4138bd90cee0424012802b00ca036c3ae8ad701ba04045f88af317ba07040a186271c06000c31d82c6869b00ac012806501b6209c5ec8031039e07040e38bf517ba2f6c271811b0aca09aa14bc29717ca0d343d08be089ef0fac5fc856b04d50d364138bd9039a022c0318677062213dc21a845908b602f45fa8bf90d92419a14bc82717b20734031867700660a5c5f08311069a10d422c845b1dee2fd42ce8bf8852f0a5c5ed811d023600c42b2856d01b209aa2cec6cb20cd15b614b8bdb023604742b288b889ef209c5ec81cd0cee00cc188834d89ee1b1c1a644f79d1e3bbc59c4297904e2f640e681090cc6060c26a856d0212209c5ec81cd0cc6060c33b808b09aa19c42ce8be1062213dc5fa806300660f442a5829716722fe434585a70d923de45ee467188b2114c5fa84d717dd167633b882717b2073403186711dee1c74019869917f222e42a58e0d17de164c2ce4671806610d433886998ad60f42338cbf9088615b2331c82717b2073404580630cee19b43318639017a0a545f0867105b22fe421e8bf1086a00cc5fb8ded1c0e2bcc1e9870c8ce310d401980250056019406d83d10ad62fe421e8ae71c0d0a5633886cb0d3219b4747822306220a5413082e51e4122e601983d08a5b0a145fb401583d215642968bdf117200545f8461d8c3a2fda541c07b07a6381a3a3c0650e8e2fda50bcbef0a96155a456c8ad17ed271e0c184d50845259e13e807a9187060c21f84d5116f108c5f748ad80ca09ec13e8be515ae2bca3efc0250056019406e815501b611445f847d18aa22fda2b6ce0d17dd15962b2856d0bb51e8e0198b268cef19dc1598777806219ba36dc3dd116d19de159803117c20af414f8be28ca30b145fc806508a22ab2314c1c515d115a62a882c504fa098c34786cd0c51158e0188065150e10f40aa854b006a018c2b1856917c208c45f1808b05823a8c38e859d0b2631dc5f745698ac6055410e802d00ca0b142b4808b011a2f8c5f782c90456114c5ef8ad715e609d43e882628ad30b14031843d02aa19422b1c02d004e073c0e081cd17ea2f745f4845910b5145e16284b30ab2) (ReplayFast.packedGroup 6 0x36c16c8bf908861aca026c1c52035005608281fa80232f745798011002a188a008c88d00ca00441678f06802b01b400a8be080232f745798be5002a2f843088af300220baa00ac5cf0715004616c82db17c2173c5f4400b806601345f6801517b6002c21a8445087e02dc5fa400b802a2f6c4138bd90cee0424012802b00ca002c5fa8189023200445fc811d08ba036c0408bf11ff23c445ee878717c90206056808117b902b60a3811900162fd4056804d17da21d44ed8af303da1b8c31f807a83db01345f689db00222fe40058bf50312117400a8bdb0066089405b414780222fe41338be100162fd4012802b01022f7443a881d15e609e45f24081823200445fc811d00162fd40568189104e2f6433b8109038239ca008c00b17ea04640568189002a2f6c0268bed104e2f6433b8109004a00ac032808117ca3c445f8801117ba07043ac8af315ae11545f7808d1ce5004608c800b17ea00940408be50312209c5ec826717c202b433b804d17da15640088be90056402c1b48990810301345f6826717c215640058bf5023202b40c4882717b219dc012802b117602040e08bdd10ea3dfc57988ab17e104660c4826717c201345f6882717b219dc0f68119052a2fe42ac801117d20b341698be517c622ec2c78e7117e21a3c371901f0fde2fbc20d8bea823303640c4826717c2002c5fa804d17da209c5ec8109015e05540f48bf117ca099416782c9028e2fe45f186650ab2046214ac18904ce2f844138bd90cee042416d82d517d22f8c0e683111e0107b60c4826717c2002c5fa801517b6209c5ec8677021213945f7808d03da0a545fc82db17d20734776429583da00545ed800b17ea13945f784d50312099c5f0804d17da209c5ec86770ab2004420b8be90b260b4c5f141ed81b206240058bf5104e2f6408480af02aa07a45f88be504ca0b3c164814717f22f8c32f86e9052906261338be100162fd40268bed00ca2fcc0c4815503d202b45f88be501b2146c13282cf059214345fc8be30ab22ce48498294831301345f6882717b22fcc1338be100162fd400a8bdb0212009401581ed038207340a08bdd17d221d428e861115e6097c5fc8bef0ab20dec0c48f7f17e21d4436f8e03160a2f9a0c4c51d018a03646fc835103122e520f6c1ed104e2f641338be1052e0ef45f4804d17da2fcc0058bf500c619dc36e86530c721b341e186110b422fe21e1c25b076e01ec2bc43bd904e2f641338be106220a5e4138bd90cee04240f68626816f02dc5f7426780162fd43bb82d117c60b645fc808b0cee0b2c5f281e9104e2f6403182d717d2073432986eb052a1ca433d80d900ca099c5ee835d039a2bec2864295802a2f6c0268bed09aa13943bc8bee84cf1ddc1688be3011619dc1658be503d2209c5ec806305ae2fa40e686530dd60b645fc80d900162fd400a8bdb009a2fb45f9851d04be37e45f784d50ef1097e22a887a83db002c5fa801517b600cc0468bef0307115405bc4e5084502b6012802b00ca03740aa80db089e2fc2005c00b17c21e845f281e9104e2f640e7803104da2c04337400b904e2f640058311015a2fa2005c18317ca01345f6825f17f215640f6882717b2073c25986770212099c0058e8a815b02b45ee818317ca01345f6825f17f215640f6801517b6209c5ec867702120074012802b00ca2f9c1b28fdf17c6022c05b80dd02aa039c06d8bf115e611ac04140b7839e12cc73940ad83062f940268bed04be2fe42ac81ed104e2f64259801517b619dc03280b7011602b45f1801117d22f9c1b2832d06b102de0c18be5009a2fb412f8bf90ab207b44138bd900ca0a5405b826706222b845f441ed809a2fb44138bd902120b241668be317d20c4427181ec852b097c5fc818317ca01345f6882717b2042418f8295059a2fa418890671e2a07b214ac87515e601345f6825f17f215644138bd9039e12cc00a8bdb0cee009405b815517e20ee45f78aab0dc21dba12fc18317ca209c5ec81cf009a2fb4259867702120b3c3ef8e73023b00545ed80330062022c0468be3023a2fba0c1c82717b2073c0268bed096619dc08481e903062bcc43a8bdd052a2fe4739803101162f8c12f8798852b07a44138bd9039e01345f684b30cee09a62ac88bb0101097e00a8bdb009a2fb44138bd902120c7c1968be9062207b478a8f78830707a44138bd9039e01345f684b3002a2f6c33b8033006209e4040855917f202dc045808d17c62fbc16a811d88ae0a740c78422816f209c5ec8677039e01345f684b3021239ca040cf8d0a260f0a00ac0b7002a2fe40408be1104e2f640e38089009a2fb433b8109004a00ac03282cf0fbe047406d810517e210e4458862709ee2fd208ec01517f2209c5ec81c7011201345f680630cee10d422b845d08a2194c5f78bf517e21b8c0c140b7802a2fe44138bd9038e02240268bed00c619dc5f281e9023a194c37180b708ae11742288bef17ea2fc40c1c37b09661b6c1de40b7809a2fb44138bd9002a2fe45f280b701022f841888be90c222fd425981e9038e19dc0448063023a194c38f803309fa135426b88b6823b209c5ec808117c202dc1888be9002a2fe40268bed088a2bf205bcbe5023a02045f0804d17da209c5ec80250056019405b8be9030610d421c825f01b63fe4579875317b9060e5f280b717d2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18e42a58f771be22faa01cc08100522fb4037844d00ca2fdc01180db05b600e45f44081816a00a45f6813d010104260e08bdc810302045f78bf900522fb4226806500de02d40a781091fda2f8c2c9800f17c201dc00282b7115e2bcc13c82e71ce1053e0408bef011a04ec0148bed016a04f62a58796827701dc002800f17c20adc4578af304f207a4030875e82132fa40e88bf50d823cfa05acbf900ee00140078be1056e22bc57983d302322fdc3a585510b410206007802917da00145fc808117d201dc5f088af15e607a405a83d30c3a1e1470640b5805226e2040c02917da113403b88af15e600140078be104f21d1a03bc02917da01bc002800f17c20adc4578af304f207a40328435104e04245f48fed17c601dc5f88081016a2fe46f88beb008201cc31a8bf71cd61544738407780ee2fd4002800f17c20adc0f488af15e609e4413810917d200a45f6806f087a10dc5fc8bef012a37ea05ac06500522fb4037808117f2110c5f78435000a003c5f082b703d222bc5798279104e04245f48fed17c6152c7388dfd1cd618d4163408180ee2fd4002800f17c20adc0f488af15e609e4413810917d200a45f6806f111d01de002800f17c20adc0f488af15e609e4413810917d200a45f6806f00ca10ec224844117e22fe45f782db1ced00a603b80b9104e00a203bc00f17c22a544578af3000a09e415b81e903da2fda014c07717e200140078be1056e22bc579827903d22f645f380290a9602045fc8bf703da11145fa801102d62fca040c0290a9622bc5798005001e2f845ec807717e20adc13c81e900ca02d4223826904b223c42598be317ea113c7f686c0805300140078be1056e22bc579827903d201840148bf90ab2111c452875e80532f6403b8bf1000a003c5f082b7115e2bcc13c81e900ca2fdc2a983df114a397c3c08bef17ea00440148be3155239c2014c7e70052307203bc005001e2f8415b88af15e609e40f483dd08722a541da4039839a00e2007c00f05b20014663800f000a22bc57980810a5a0acc16c8bf905a22f8c16b8be900ee0f4c0f488af15e604ec1c686d70b3d04ee15982d917f20b445f182d717d201dc4578af303d2111c221844917da2fbc5fa83ed17ee2fac7bb86350c7a1ab43bd82ef17ba0d6c28f878303360a6412f8bda80ef22bc57981e907a6022c030859317de0c945f5804100ee18d431e86ad0ef62f9c5ee815117b207343948447016731e45f64081801e0b445f182d917f200140f488af15e62fdc142808117be1a5c17685930d562fbc31c83251eee2faa040c00f17ee03640408e4b083902061148005115e2bcc142800f05a22f8c16c8bf901b2032c036800b17de164c0408f7717d6016c01b837f17da0f7c4a5400f80da01940078bf11cee2fbc09d80b317d904ee0078bf100da0194226813a8167003c5f8806d00ca02cc5fa844f0277223406d40b3801e2fc40368bf7000a22bc57980650046036c2288bf90a9e0aec3f98e5e801f01b400282df115e2bcc0328bf700460a1406d80b3027a2fb4007813b04d502ce5fb800508be0b7c059856d17d902ce2a588af15e60f9c00281e9001e2fe422b8bef1dca1b8c31f870c800b2f940028bf680731efc5ec401587ba2802002c0050a960894002802300ca15442a98bf917da0b3c1ce4005915e2bcc002806d17c209f43e98005002a01bc03685770c22412200ac8af15e601b45f0827d00d602cc5f482c3021100164578af3000a09f4141818917c1001600a8bf9004622bc579806503f600e45f08577029e3bd406d8be3000a0b340458e7117d23a3c735863500f622bc57983e517d62fcc3f28691166e2fd201cc1fb002a2fe401188af15e60194779803917da0f7c0aa8bf108962fbc1bd80ad0dc618fc7278bdf007e01e20aac1550446062201cc4350596008c00580650eba116422983c7078a2fc45fa8bef046200e42b18e00846302344578af30596008c032875d17e20f9c0aa80611402109431f863917d61bf43be8bdd074a2fcc24e856502a62f640e7834b04660b045f48be306d20ca41ac41fb83f608965a38be0844722bc57983df007e10d400580651f0a01dc5f7863508aa1b645fa86a7078107ee00a8bf9004622bc5798065058a053c77a80db17c600147388e6b0c6a07ec5f6844703d907ee4578af3079622bc418414f858a008c4578af300ca036421a814f03da2fb43ae845908a62fc45fa8bef07ce19242b481cb03a2088c5ed8be917c60cb4802821f17bd07b61ef83b4829f22bc0598af2802b008c03282cf01b60194011801517e222bc579845717de116c5f68ee50dc618fc1f38155029e2f8403a88af15e600fc0c4ce4f17bd053e457896715e5051e15d86dc82770b7c5fc845d17ea019c0aa8435045208c45ef8be3056a053c09d413d97ca07a422d845317f22fbc135822904622f7c5f182811fed047622c83d106fe0e1c09e411984f207a431c807a82132f640e6868c816f404c5ed40b381ce2f74004cbf302d62f9a002caf303d22f9405982cf05960b245fc8be117c6154413e8e71000a2fb41ef8008800b2bcc0738bdd153a2f640f48be505962f841668be9062209f41678bf90aa20b245f18e711cd618d43458e0302aa2fc40578143000a01e41e983e507922faa056c3df1fc50206032806d04ba2f8c31a86d70046) (ReplayFast.packedGroup 6 0x13b209bc4c71c0e116482483cc826304c409b8036859736bc7134263837e098a10ec10304390b1e0df834883730f6c0dc42c581161732160c0e90e190a0e06a8282857b09e480c426787e6099a0a2c43902890a6606f8560852f00ec3e341f1833a07c20ccc1dd03310a5607c8f86835f0d540d7428386a23402140c50b1a5909a62c3858084cf11340e7426587da3cc202dc4e500b5098e070889c84c3071c344425f854e1a7a12ec3d70fad08ce16b826e8213412408486c084630e84415422f863610ca115cea7165d08a62848f66844b102c7918408844714bc3c6422188fa410426d81210ffd087e297847e843b1144007420d8c3216cc1b841fb8afa14bc6ff878c83db14bc2be855a83d304ac24d41cf8a4239ba04bc0970fc22ffa0d5c26f05ae0cc20cbcd39064235120c4ce3b062505562f185f482a30bf4498414f88721d620a3c1c103e904ee0c8819703c2139a04bc0970fc2323c1558c9a823b025c153880c82330e24703410985ae3d3205dc95101760e644a340bb8742254205cc5ef0c2d02de2258422816b1d542e08542816704440c940818a0621a203bc1e70d8101ce1d0854280cb025422a90088017002c61e8c29054a30da02dc1e1085d00e6505884b01b500a61178af6802310ec0e88728801f0b6c806400d81da051a005c00b1ae60aa468d400b85560a9c688400981de3d82003c05512f500160068be1104e2f6400380050012393c5ef8af910c900260068be1115e2bcc00480070176001406e8be5020e0aec15a800b17f22f8c5f68bf704e22a342a58bef210e229a006c8af15e600245ee800501ba00345ef8ecd0c7e1bf400382c317d20b145fc80c10ca22fc45fb83e70efa2bf2006c007057a2f8c00280c51f3d002e00382b517c60aec5fc82b708e22f82003c0050182001c0058ab11ff1002e00388af001e0014083800b17de0034059400b904e2f6445784430882002a007c0070172209c5ec800501ba031c06280bf115e2bcc032810507d62fc45fc843b001e2fd45f0861117d222b4847400f801a2fb421d843d17ea2fe42b5811c801b209c5ec8005115e10e4223844517e23fe4005cbf900222fd2003c00d000e2f8400588af15e6394401c400b904e2f640148109000a00a408c86350d2a209c5ec81c717b600340038be100b6003c5f280dd018a22bc579800b00ca01dc5f1807315bd01de809820d1fbd01ce1108aee805300340038be100b6001406e88af15e601840148e5280b7022c0448be315c62f6a003c00d104e2f6400280dd018a22bc579800b00ca01dc02d8bdf043e001c31a863b0d2a1a045f380b517ca2bbc5f1807306b60d9c5ee81c10fd21dfc0cd8089016d01ce4578af300ca016c5ef821f000a0374062800d00ee001c31a8e6b04c21a5405a8be515de2f8c131882717b202047ef8a89038e2f6a02dc077000a037405a8be500b60d6c43c800780ee001406e88af15e601cc08c8003000d016e05a8be500ee00344138bd9000a22bc5798081000e073c0e08bf517ba3fe408c86351cd6016c5f688ab15e1016e002882717b207045ee8ff9039e2fd40e38bdb00ee031c06080bf0016016c0d58bea80b7016c1bf8037043a098c2a58f22823300144138bd903822f747fc81cf17ea03744578af314a601ec5f589db17da1f945f94007816a2f9403b882717b2001406e80c7115e2bcc03087290dba394c39f86351d1e001c03d826307a60edc2a583cf17d902d603b800d17ce0d9400780818116022445e400f904e2f64002810117ba07040828bf101ba031c4578af300c21ca47298635008201ec0078bea80ef001406380c5017e22b2007c3dd17e63e245f6400d904e2f6400280dd115e2bcc5f481cd001a003c5f0400d904e2f644578af3000a00345f2810117ba393c5ef8a3d115e2bcc727803997be0a0c5fb400d915e2bcc296800501ba22bc579882717b22fa40e6800d211e2f82006c8af15e60034014c03f17be08a400280c50cdd00364138bd917d207344578af300c2001406e8e5317d2209c5ec8005018a022c001800d17c600a45ef822b00ee00e431a8e6b01022d345f040818622098203bc005018a22bc57982790cde2f8201cc00501ba22bc0398af28053209c5ec8be9115e2bcc13f886d17c20c443d9400f9556423a002c02917da01dc00284590fe62fd2002c02917da22bc5798005001e2f8413c8077104e2f640e68be900ca01bc7f68be3056e07a401c86350c7a39ac3568e71137a152c5ef8e4b07a100e601c8bf100522fb44578af3000a003c5f0827903d2020403d8beb07a63cba03bc03917e201dc0148bed000a003c5f082b7115e2bcc13c81e9016a2fac02083e306961a6c0468a16816b04645f1809300ee00a45f6806f000a003c5f082b7115e2bcc13c81e900c201941bf80b50dba02345f7845301b60b545fc813b0a961a6c09ec3d31bf904ee0078be10fa2229205ac02917da02d470380b500522fb42298bef011a0f342a5813a823300e45f8807700522fb4002800f17c20adc4578af304f207a4030808b11e23bdc36e854b0e3a18e40408beb06fe02d47e8907317de3fbc5fc40b5915e2bcc002800f17c20f4c08c408180820f8c500403980ee00a45f6806f000a003c5f082b7115e2bcc13c81e900c20194226808117ee008c06d82d517c6022c01c86dd11e2)) (q (ReplayFast.packedGroup 6 0x29ca060c6050182180c53940cf869e1b02060c01900920d3c6d7822f0c062a0400c806f0a1614242778049069e36bc711837103d6180c53a822b14dd01be0358049190a063400c8049069e18646d7820f05e6084c1b8406b8c06181453940699a1217441a78619104a08e4273405f8a021492024c6070c0628aa013c4cf043900963028de68033062400c831b03120064035806907e20a1c277804904b218047218b9b069e13444238849103e049c0908cdf041205ba00cc0270fb2009c00c802500de01a43ad85b5081100660678019004e01bc0348405098e0e4c1ed85f70ec61c040b887c080330094013818900d601a422f80d10032033c26685bd00920f6c02f8e0b018205ba068c0cf0312082422f802700d601a426685bd00920f6c2fb87630d62017c0b78da1024205d202fc189004a0d9430b84ef1c150096013818901a2117c3ec805f004a05943ad87b101a613342f187c10b7a01242fb87631c161ac436284ef094e185c684878f06761edc25e806d82f2378a012c18906ea01b40c387c08033009400c813900db131c3ad405f80be08f43ad405f80be01bc034875b0f621f0420385e3072617dc3b1870102e1017e02483db00be01b420187b080bf06241e6882f0f8a048402f87b6830f2c1c5c941759d3e1eda068c0270f62033c03780690812033c263802701a2178c2fb87630e0201bc03487c1080a0e4c0b8ce150f89034e263806b00d210bc0ba804900d9034601387d8819f1d6c013c0271892009c0c3802704b220040138b2f0ec61ac412c907a818313bc1b4861680db062406980cf00d601a40b88fc906ce1b3a013c027098e01bc036806908122cb423e4027847a033c03683ad004e0304068828504fa093444f816b1a8109360368069049e09da068c0c1031209341b380d0849b2cb4060818907da0da4068c23d01820eb40f580270b7a0f4c024861709de093413a888307b6317a060c321031208f45968049004e01b406880c11141034611e85bd075a009c1908049165a03441e9824d04ea220c65b886084eb09d4439881902562f4a13ac5f90ec61ac465b880315ee1f8a126c18906b61ea43ce879f0bc217e423d847f0ec61d84380870b1fae12ec01e863081a30624036806909de119430b4027965a093411e828b075a06241b181650092009c060c3650ee5009e0c480d1019e030403480250032009c1b88275069e0644052829d10a21c6c3c94363849a0c861d6806b00d2009400c8b32849b0a2c0b5824c851708f41d680cf00d601a41458b2d06422dac44f836288fb16d404c446586ca0262145c06b00d2009400c828a88af119473343ad8312082412683ad02ca1b9c0dd436386c62e72126c06d00d20064013824d0a6d09d6036806908ae09d45898273162909d613a827f18c1115e036806918b62c4413c8c5c885f062426690528847318458a827518b9105e23d867887e3133c0c4806b00d2085c0bb435f867a0d7c6e9436380da01a413f827316fd06260c482590f760344060806d00d22cb417a8098861318143aa428b827205c211ec4cd051506260c4806f00d20c742688e39081211bc024418983120c2420b842307e2218459787630d6201ac034823d02de04843fd8802847b07ac4308b2f0eda1b54036806906c60b7c4018b0d047a15521f8c3f1019e03040358069098e0f340bb81350435108e1f884cd0845105e0c483f1082201ac0348873098e0f340bb81eb103210bc19d8417194110be0908309082230ec40c418987e21044184806b00d210bc090847d0b7a01240b781eb091613bc0c483db0bee1db436a880e83130c2420883f1085e11f4034806b024216f40b781eb0916220c22b84ef009220642f482f90c2e0cec0c48c710c5d122e03680690a2a1c8c39586b10daa0d8c16f847f1032330c11e86730fb111fe1ed8cce88fb048426683cc88e307140fa445780de01ac0348b2909662e8a217c4111726220c7eb87090d721fec40c442387e20a2e037806905150fc61f886e50242104462484231726211a211c30907e2104462484230b7a1b9412c806f00d604d43cd884903de08ac64484b319cd108e0358069098605da1f8c1eb0822312412c83091002375c3b686d5161a0d8c11e82df07e1105e6c5806d0622353a1f5c3eb1a3d0fc603680690d7d0fb603680690ce50fae2ac8d2a861320cc18483eb1082180c5c643eb90660fac184c843061238e21f5cf830b2d0fa62ed832f0ca90f6e2f085e3100d0f461e883db15a2162c53f43db8b0a15fc53e43d1929a25c42be8974837306e45e88a9b1b850f360348b1685cf0b4c17341b9913606e45e4430b98fe0c2c2e285cb185d0f2e0f39046878f241465b8a96875f0f1c1d743c981222f121e3c70f0346067460142a5854a307a1a6c37f07e20d321e1c43d057616821e0c5db006f12342458036877b10f4233421d8c2e149410e85228657024c3e742e981123a2215bc1df06560ba2000c2b701d2000425c43b5869e0cc21cec09b1f690e3630a881d0c2d0e2e04582b50db90d862e985d70ae10d2e2809048844715f4111418983120d821a4c033004204e2190c019004a01a409c81748627384c3da430d81be3cea177c2e91c420642161c1ef025630ea15fc2c3057e34e2176d03906190bae0bc8fbe85cf174c2ec865485ab045c58d42d18276) (ReplayFast.packedGroup 6 0x4c2096c5b10c31042624c84c70212127c2f185c5025a10ba24fcffb021110be3028603090e15ec561418f8c0e180c49a41318932063c12980010262063c00b8f9b0797181c30186c309710f1e23785050b52186425e8526878b1844217418f800204242f183c71f36180c4b9857b12dd04c62ef849e821304c425d40cf831e1fd2000c0cf0932094c1e280cf002e152c24c83d30bde168c360810907960d6412b85710aee0b3429d85b7173e37b42f8831d049e25b46a78ba71b0220fc00043c58932008c2f785a30d820d4c1a884190b6e0a1c1e2824d098312b441144bd9eca16da1cac3c50a19033e1ca84bb019e12f42c489cd132a31d417c86bd0da21d8c4088ea4897b12ec2f18cc91239033e1ca80cf0977260c2c4890e872b17c425d831d049e22d435c81310bc63e6c3018aeb04960e5225dc131019f12ec7fd86070c06033c49a44bb8bc616247cd86070c06033c51743c78bc616247cd8603078d04c624c84bb0c061d54398824f098212f4263813109b6135c46044db8e2616fa26bc92b049602746134131967a04c2260ccb716122cc446f44bd902627da25dca1d0b1224b225cc6070c0628ca24fc5e10bc6281224ec12b1949126624c8026847b17bc1a787ad00d2342430a81e1047902160428881176a0f845e142ad850e0ab42db44998b0e163424c8e1712dd12662c384988937090c5864499925616344f5449786da0dbc10082868927181c301898a89171e447a1861280af014c02b81ba89070a7c1648bb088c707bc231413198621ff420540a7898e3f240988fd2803b0074053447f88fe311c241447f988e11fa241c9590b062aba23fc5f10af61e2a134c035053901be134806f04d2120c4a342d189120b4408884ec88fb05ec48b44738042107220cc46b08e6036a1d1cfaf01b50bb62bb857108b22932126c5a5078a15da10ac1e701b5003e10a800e830f1334246824d08fd04c61d1813082a313fc2738b550832320a09cc47b02560bb424b40c18c0625ba013c02709f204e2024c50b1736077c58740278092009c53e80c1069e1b0454089f1129a0f4426e40c18182009e0248151069e1b0424580270eaa1d94655818708f9122e013884e88fb009c43189ec830f009c6c389a28093012453e80270c121ae44d38cc513e1049e2618a130ba201aa060ca7d145a009c30486b915ea2532024c049030d01ae2468492809305440248127018201ac17e802708fa0e1419d86c1129111f6013899f1b0e27a2060c017091501260a88139009201ac261848d018217bc3768039004611f2060c4c3091a009c4d188590562174424940498272054442a84c3018212340248a790bde124e3768038891b141c101418794720bf449c4151824e0544013840f0496061a245c2fd1189120e2c18a7888ff179c06d447d804e157c2fa40c1804e03042fa446989022922232c7d507b5101e72481b683d304d410584c3037614ac37784aa8313208408c413983d204e41a78daf03120c6c203442f8a0e09644f9820e8813142430c425985e60962178c2f305e20814107862101b50c16107861484b30a1c1078620847b1d140c983051a1d01a62808068845f17842fa41e983d2298c01387551c4a25141238cc313c5087607b80a883d308740f48a390272009c1d0801711ca04ac63e41e9843a009c217823d0eaa182439887030daa07a4219822f0d820cec2048258886715fc65141e9918a02ec0f4442f843a005c09c44099b82009c1c288d08657105469f401980320caa1e4c01907910f0600c83c0806f006401b438d80320e32098c0190261101e00c843280cb00640324039803200e2201c0191ced001e00c800687e30064241400f8032003a1f6c01910150f6e00c89f8879b006450a43b980320ee2107c019041d0eb600c881c872300641c84375803236c21b4c0191ed50d9e00c8ef486cb006480543638032216a190c0191f1507fe00c81fe858700647d842ad80323e4a148c0191bf50a2e00c8f4a850f006471140db8032036a126c01908d1087629c824d043a214c538817108f6126438486b90ff627c210ec24d043a009c3a487550ec63894381829118f623a2126c21d014204e60c48e47049a298c09c8027128a1d547128af484b3096453442758a0213a424f84ea84b311ec12c424d8272093413a80270eaa1c0c63d8a6f04963a0213ac0271b76266a12cc3a1004e40a2126c0271472268453d86090d4a251c1728243055906260c48a67004e311c52f423d804e29ac23d88eb1f7108e600c8501209a2d542da847508da27e474e422f98f629b2115cfb301a5062610e83a1031108760938a7c831306240138755205231f4398824b0925062601389a7030f311c4cd4175832a13aa093c027024d04e65148a25004e0e84814847b144d049e6238a6a81831784535406f8b1215ec4a4406b804e218a024c583128d009e024860300de01ac0938139147629940138b9b09de140453a8017018223ba013c60300de28ec19d802714ea012400b88ef024e299416189ee804f04e42f5806b0a02034c00c860310ba04e42f580268183170c09580c082e3299c1d08a7c824f049c0358fc9099204e63018a7b1502222c4d2412789f2048430185b91501034e280861280e701cc5dc8c7a81a30e8451b40c1892e38dc4f0406f8c06181403780c10a02))) (q (q (ReplayFast.packedGroup 6 0x41469d82bb01fe2dcc07c8c2d0076021c06e823b057a12f211dc10319a606fc0e08cbd1fc2324a01bc23b006d055615a81548a0f27445108ad50c061d547128af712e90a360738f28847f238c09589fc817b191c220808d01c21fc405e81f3047e0a346cb8ddc842b113c10a43f19afe0a164b88243139d09f612d8af705ca20ea13dc27d050a2f2413d8b78850b0a1413c8d6284fb36145cb827d1a7908b62ed822d02360fc227ec0e700f513de033808d087e1b721c7c911071e090c4ca42a1802e0a82243cac51422096c4b24057890e3af41058056890f005c4c643d7890e0f5c1f28b5083130624703405380a63a4225ac0c501860d62009c65d0db212cc22280130cb11236020807510ae039c66c448b83b2076c5cd43898712122a243cceb07be2d3a1f6c5b307d9116e06280c306b2235a216c0c51ea9108611984211c5d101e28a8d1c878b35242228d50874714cc216439787263b4a1b0c171074a34ca1a9c8cf0afe242a1a8c90d02562a7a17ec24704962472156c24b055907b61cf81ec855b15f41cb422f874a02120f6c3b70bca38543fc870509de1cec309859b03d9087e22c845b0c310076203801d1c9105060a088e0841b030402241a98496296a0c7c57f043d063604883a28073123401c415581de18a2091c155190504260dd811112fd030600080c10246005c08482fd06c20632084c017021106360c785f4824700040608123105a0f140c64123905a048c1a88353031a1414156418d905a08445aa84750419030606082fd0352244c48e8603045d048e30c85050a0e0a1c28c40c1818204260848933024624aa084c1090bc61c4c20789d6821317d427e851681830d3c36087ad0212121c0c684f701822e32243c109090e17d20c6c34f1b5e063425a836d06e205740b58fc889ef17cc3b186b109ee144a28cc21706e1145e303898888ff0e8439a4151905a054423f451596c60f6468f4513935a235425389828a071a0c3be43cb90421bd200ec01d0795101e1088f32879708441e5840689ff096c60d420d88da083227ec5f30ec61ac460285c50be913de12185be89e7078406d44eb810a101401344e38126008c047800b01321eba26ec451089e186226dc8cf013a247a25ac2870b6210221cacac1082a2b4a0f3c5ef208e18542b781e7072912ae1a885ac86c317841b043e1813a26ea1e8cacb120e07bc52c43c7820a11da181c30304490e5e1db83d082e30e5c0b8426b87c22b4a120c26b124609021bec3c706f9095e32782570c29127e28484e688cb142c4344015807e00521c1c38309f502ce6bd849301650cde19b84650165124e06a829f08c911fe04080da88cb0cc40ef8336885f10bc23f445791ee0edc481442f885e2eb41ef8da6885f0f941eb8bae87c328c414989ce87b70e247008e9687a314bc2ad8fd50a890f060108035012a0f04742439787360e6454c40058e9a2b641ec8769000a0e5c0cf8c4e872f315c1ec8c5884e72c441398b1286830d041cb83e107c62f521cbcbcf07ca3722106c3db04190d0e1a18b7286bf0d7c2a885531b3d0d7e6a4854f1aa90d0e6a483dd1a990d066dc8db507ce2eea0dcc0e703f1021604281b8862f3cfc8038ce4862b10544b2415580660642022c155008a127a16cc6070ea9090616c861484633a6c4ea4155808a180c3aa8765000217cc2f083d0808b178c11880010be61d8c35887651c2e0be471f8121008a05541208905094e2a5c67a8309157d090617c80010bc638fc09085f30ec61ac40d488d9094e26bc2618cf5095612d41c9842e82ab055417c80010bc638fc09085f30ec61ac43b2820b18d6136c00081a90612270a022ce170462055400b804482ab000443785e30be61db436a87630d8a1ac41af8001092605520a0c4991199048e3038154808b178c00085f30ec61ac43fd886f008a1d8435d82f9062e1db436a876b0e4e1cbc3b2824108ca048c253887115222a5c0a08a848483178c00085f30eca0c243b186b10ff604843b587270e5e05542e0831504823f147e48393098e150c0138463159109062f180010be61d8c358812302aa1d9418487fb10de01143b086bb05f20c5c3b686d50ed61c9c3978aa515722afc4488141828207bc71a89e1016a090428c834109e60e5c22b4315920a23fc26e80b48463385c52b8a4b0bc6385c00085f30ec61ac439787650462290c62387fb016a366409084dc85d7104c5b940d1873603420d2c9e105d606920a0c34302820c5226ec3931f89136e4b78af7139912661238cc286bf33141af4465893224121e8ca03035225f21dec34f08c901be03783d081e303c41de425f81be097a0fbc0ef03ed053e073814e814f40d405342e786520b9a26bc32d107112f60308e52897701843e541af81aa06ba08ec2df023912e60768acc8013071400441f7838a07da207c607081d0d7e1af8a2e893f000450e81a913091266000823111e511fe6d58bb307b236a2217c7550bea1cc42dd85e10bc6150c50143cb842226d408881b6878f00cc20e43618bc62492157c44f08a2184a0f1c5d90ba641b41b0413183ca078c30b41098bc6177c50d40018262000424c82af0212005c1e5847e83fb030c1a981fd1e660dc40f0812c855f008c2378b57097e17b41e382250a0e03ec0ad820f01b60abc2db85d1059a0e32084c0010212) (ReplayFast.packedGroup 6 0x35341d982bd197a066c0038d4700120a5c6698177020a01346a680dd16e61234020842b0c6a18ec24a8c2d0cd21a0407b81f51a76143c1ae8e091a8a135416a817f021e324a15ec0071a8e002414b8cd302ee175c2e985d9020a01346a680dd018a027c5b98061091a10ac31c8c2d01ee0d3469d83e920c234e46a584370715027e00382bd1a8d001e004829719a605dc082804d1a9a03740038b7301fa03cc0278d3b185a021c6a787e507fa3524033843909ea14640b18c630366010c270809f0c820f043948d4505760b0228cc29719a6001c5b9804f01e630b46a784f507fa1f9407e80090bae174c08285191aa615d4476861106bd146669d8cd31a8a0dcc77844f58336067c0d18cbd18c612845cc42e7884e0e046a54177838607046a2811785aa324a003c29700e2045c00381768207068c0814181858e32f2003c29719a6045c64981c100e20184004804d1a9a03743f28d490872060407b8d3b0a3218e41c58d39046e0b9c04680891a9632f408d800685cf0024038829719a61f946a4818101ee34ec0308117192607040268d4d0872037428c8639071634e427a82e71a89146603883c289eb01c414b8cd30fca35240c080f71a7601346a6843900c212e431a83c2822f00240618117029113960a68d4e852f0a5c6a380c7018a030c1908c2d009a353421384f51a950a5e06380c501860c8414b44e18012175c2e985d9018a0a9c1f48d3887872dcc082829909fa30b407b84ca801300246a742c18c223552081c10318c50af60798297852e30b2113c42b1a8d002600482bd185a01346a684271a9610ac27a8d46830330b45b9804d1a9a04140f58015020e19b433f82df053218d42158d47030207ce1318427197a089c6a54181810e01346a6843900ce03742878e0909aa109c6a584e5197a067c0df81f303021ca419f84e0857b041407980f716e634ec160804d1a9a002415e80f301ea334c07b8d3b0c6a18f436b86ad1aa6132c3bd8d450c2235541af83c287830cec1ae84b906e620d21a6c0f316e635241c980f519a603dc69d804d1a9a10e403381051aa610142658f770f7a18d42db84b908910af60048105009a35343f28d471aa60af461680f301ee2dcc2658d3b1eee18f4212873d1a96155c2a580010b210af600487e51a8e0a5e026842b1a99002600480c3018a031c0268d4d1aa214446698321185a0a5c0ccc1991a950a5e0268d4d0a22334c06180c5018e0c842138c2c801301346a68009185a110c0ccc04d1a9a031c2158ca71a8d052e0a58c92802b041431c8298801300246a48d51033235446a5808d01ea334c07b8d3b00ce01346a68105002a055469c401581ee03cc0268d4d018a0a5c7cf8b730ce6005467c42978c7e1bf414b4199809a353421d810501ba06642334297820a01346a6843b01ba119a0ccc0f519a603cc5b9804d1a9a041406e800301ee34ec06382b9057635146aa841d20b218341e040099aa200240cc8d4b070e0a5c61680f705790a5e6a880090332352c1c3829716e603f415ecd3b05761f246aa4297809a353421d810501ba3d6c0828298833301346a6843b020a146437c8639052e34ec07b80fd033230b214bc105009a353428f8c2d084a351c14b834d16e50a5e15e82968a3f04140798b7305830b046a94519820a01346a68427185a03dc4f28d3a801301346a68d510876146461680f301ee03d469d851f16e6334c0268d4d020a0374001c0610df21bdc31c8009000601d228fc105009a27946a64519809a3534063842b1a8e3e246a74517809a2222221c4271a9504166a78105018e110c7c48d468a2b068c7328a54888701346a683e316e60ece0798347885630b2186c4251a9504160268d4d068635241ea8d4701e60414616411582ae324a082c04d1a9a031c2138ca71a95013608280f901fe34ec6168b73009a0af4186404d81fe2dcc02683470b8e04521a3cb731a920b861ef8d52822b351c088c3e51aa5040e0cd819f197a04441d9404d9a9e04546aa80ff16e6040c66980f9185a041469d84bd068e318c22182e11a9601346a887e50a2710a46a342e1820a34ec07c8c2d0206334c07f8b73022a355425e834718c60ea4221404d8206334c08a8d55097a03740828d3b01f230b407f8b73068e318c22183f30c761a0431a80610186013415c82b51a8a34e417081f30336067c65e811120210b860828d3b0572318c07f8b7301f230b457682e305c2191421483851a8e31f423a84a114c10d1e31b864303460d1c12f8cf91f4234e225ec1c503863544224c6111a89110e6a4863b0d0204546aa80ff16e601840818cd301f230b40828d3b01ba110c21f83c51a96146c308805b1a8a32f41ae8f62888718d404384b91a8a18446a8823b80260534649411581fe2dcc07c8c2d0076037411d8443181201d42218d49088e11246a881051a760aec07f8b7300c203e461680870206334c06e8635022a1ca40df8cbc8887353c11d8d4701f230b41f984428893040c66981c501f230b407f8b730892041469d823b1a8e01845a186391eee354a221cdfd065b10a46a5419985322dca08ac6370c8618d411d8d47020a34ec15d80ff16e6018407c8c2d010e040c66980dd088612e43948d450382324c2148d4b09ca04540cc819b04be0cb469c4443888e110c6a490611a9508ee2e38d49088e)) (q (ReplayFast.packedGroup 6 0x117c206800703ea143c23b83d307f201d41638d470c6a18e462286d90cba00341308f47192607941e2404b997a112c012800707fe074c23b8d51016e30b402581b501490036003840308960094631866d1e36003469d8367059a065a006c02518c604340df866d02fe1354003840301da35540068e0d1a9100360df808900ce111c00640ed859e0b6c69d80dd1a89037e26a841a81bb03b478140878a1e021c06e8cd2810f021c2228067004a318c00381c501c2068c79481f5056619fc201866103ba324c2598978816f00946318043010e1114033850f021a072c0d08d4f0a42334c070826316b23ca433e82b30cd605fc78d84d5063e0a3c05b82691a71031625980a3822a353a04fc02518c607940ed81e11926334c65e819d028d01661868d4c808310946a6403b83be3512012cd4f004a028c01d8ecf1a8d00ee02c8c2d065a00940518dfc804b028c0128d4d013e351c250809f1a8e00ec0038f8714320b9c6164025814600ec0128d4709420c4a012c0250a42334c28d8d5102c62dcc0738d4907b2010403a823b0c69028e2668024813f031401dc03b185a01660038f58807700940cd850f0076351c04f8b730146334c0878d4d0206037c14c80590c7635443408470821f00ec6a38d4f09420fe41d241059a72097c69d41038a56149c3f283428147027c01d8d47033600940d68cbd0296028c06ec5211a9d028e5b9850f1a9a354c0e380df07ce0a6421386350c7e352c33486fd0cb61354838843508cd027e0b18d4e8077027c06f80e100762dca04fc0251a9e139464981630336143c5b9842b1a9a148466981470cfe014631c804d9d8a354a012cd53004a0144616809f0336028c6a380dd07a603dc6a483791a9e058c5b982990ece18d436c8fe31aaa16cc0268d3a81ef0fcc6a7405180a2009204fc025013e03dc1a48c8281ef009407b8c2d00a3014474840f781460cb46a340f5889e01046a4802300c6001c07381c10c623b14843863506be19a439486110566351406d833f03c23fd465e40a3804a03741fc8d4e804b00946a7407b88ba036a02cc2990c761a040f9403f96e6000e3be81c501de1be437d80030c721a0414c807b0dfe06e461682e319f2028c69d40259a9a037400380251a920fbc6a3842b1eb230b2012c15f19a6053464981c102c62dcc0308d4d01de03741e98439029e12cc2588d5101ea01646a9802301ee32f404480f30cda1b740788d3b007e30b40cf865b084e0092078c007001a0ae46aa82911a8900fe0b18b7302be334c0a68c930382353407780dd029e12cc6a880f500b203dc65e808907a6043c6a98393096212dc1d884d1013e2bb407884fd0c6a1b6432e8e6d1cf633e401f81031a960e0482e410386f6165425d854d060219e431584af12a903ce5b9863901e503de6a98b7301ba0f4c02d81e11a9603dc31c829900f630b426585370362028a07bc023000e13dc15980db08ba355415d84271a763f7461640f582c60ec420280dc818b001c06240f3853201ec61684cb01e339ec29b40dd9a9e027c20884d2813f353c2508d47013e35340038135018b3d3c1a3409f813e351c0628d4b000e04d47a7842918590316003844b152611da04fc00704ca12842d78d531bea15dc1af80010a0d022e435829880af171c6a4404d854e0aac69c805719f100ee0ad8cd2802b0d8c2db401182a6324a004c43d087635541d68d50800f03c461680f316e603dc69d80071aa20044669804d1a9a041400a80091a710056030808b02a900260788c2d01e62dcc03080f71a76001c6a8801119a607140268d4d0a2210ec00485d70ba6176406e80c5046e0a741f48329197a3514044835d0c1d004606180c5018e0c846168011009a353421584271a8e41c46a54011809a35340088015197a00ec61681a118c6027c02c8226813f00240088015197a00ec61681a118c6044c0038b0f1e4d00ee0038009002a2c3c65e8011033603d4669819d18c6044c3e140158022066c0268d4d000e354421d80090186046c15b81911a8a0cbc0e88d39002a30b407980f701ea2dcc69d8cd3058a14441ae868103710056004801103360adc6a2811b018606441978d39000e35440e8804d1a9a10ec06e803b1a7603f45b98061002a2ad201dc0090022066c08d80c303220cbc69c808b056e351415f80071aa207440268d4d01ba0b7c01d8b7301f6334c288809f154100ee0268d4d000e354421d80090bae174c2ec810500e200ec30f84270ce6352c215822d1a8d00460088c2d01e3145c0cc409f800e35440268d4d020a140a008c04d1a9a001c6a8843b0012041406e80f301ee03d45b98d3b19a60184288809f05aa35141b9835d057207dc33d83c1002214a441e409f809a35340038d5101ea334c28880f301ba324c0a3867f0c720f0a003c009020a01346a680dd052e334c0bb80071a8e027c5b9848d008218d431d86690d020af465e80f1085612540fa8c2d0a1e03dc7048d3b09aa0d740bf8d45021e045a078c0071a8e04140268297013e2dcc246863f0dfa18ec340800919a605dc6a680dd020630b407b8d3b026e382428780f103f235541ae8448826f040c616829719a60af465e819d18c6002408980071a8e0d3402682c11a9a10946a583870f8604dc7e94103800e351c026829719a63534061810306190b060038d47009a) (ReplayFast.packedGroup 6 0x94631800d1a8e011c0088d4f00260f4c1ff83f316e6352407380750c7213da009c011001a351c0018d4b001211040e2808d002a30b400c801316e6018402886dc8033039c1754015801a351c001832c8027353c0018d4b082630b40ab804a8023001c008801316e6006400a87571a9100560628008802702c40128c63001a351c02380031a960024220801507a601d431a80f70026352200ac00d1a8e04440068071056600946a3800903d6001c00a8d49089a3cdc01780db007605ba00ac02518c6011c05880750c6a000c6a584410762004e84380131926005469d85b306be354a01dc0031a9607741dd80a4802302c40068d4700222dcc01d8111004d00ee0128c63001a351c02380031a96002422083d300ea18d436c8f4701ee352200cc3ff1a9d004600880a2802b001c15c82b50576351469c8d5501263c72008c0031a9600346a3802518c6002452a801116e600ec6168413004a318c08580031a9611041e983f5017a3522008ce030c7602c4006804d1a8d00360068def16e6354c1ef8056801b353c1fc80268013353c6a880090022003400c804f002a0d0a00ccd510022001c09f4015882630b2006cd510022001c09f802518c6354400a8b73007a039c03a86350c7200340048d49009e30b402a803f1926070400c403f9aa200340278c2d00aa00246a4802518c600545b9803d01ce01d431a8639003206fc7f08cbc8033023c0018d4b087e019c046872901e23f7469d4015801a00440038124801b001c006844f002211dc6a380031a96146c020401180220f4c0018d4b001235241bd843f00ce02340128c63000e0fe41fe8d4d16e6354c077803d00ea008c07986350cda1b6432e83bf06be0a446a281c309722ad469c801903c2079465e8c93021a067478d86310c66050a008c3d30006352c0048d49087e019c046802518c6001c6a3800d089e0ffc5b98d5301ce421c762802306be18d425e87290566036c0f081e5197a324c0ce80f4801b351c00180588013000c6a580070fca351c02084590a363b6a001cd4f000630b402783a9000630b40048cd3009e00346a740038012334c0438d4700223534077800308a611546a48d5100c60f540e2851103ea066c342803e8007000c0088d4d0012334c6a7802518c600540328d491c1a37f483084d507ee32f41638b7280cb01943fe8b7280cb00446a68439010e351c1bc8067000613bc0048cd301de00946318047081a2bb442b90870c6a1b6433481450bca0194287805b197a022408681bf033a05fc78d861b098a120417d85351c5501960088d4d010e351c42b863b0d0210e403380030012334c0778095004a318c003809f01b60acc03288931979019604481bf033a0a32001c00919a600446a680ef010e351c6a881c50a22018c0fa819b0d0a2dcc1f1800280c7021c6a38d4f0cfe18e442b8b7300c607546a44063810e351c33f863910ae2dcc73f8d51018a051200ac0871a8e0f4c1ea8dfd1a9100460048cd31a9e0ea40064009804a318c0438d47008e353c0318c2d0012112c13381cf1a920f4c1ff806716e6354c00882b30b5e35545cf835f04ba111c4529087015e2dcc73f86e30dba18fc07480791a7639ec13b40119a9e002422581cf07a6099c6a480871a8e02540128c63000e01941dc8f0b1aa20f1465e8c930966043405686588013021c6a38d4f012a001c6a680dd16e6018407588570c6a19a406f80111a92114c1c38d5302a6324c00480db00ca0f240de81d91aa232f48138d4508760ba41a289c6801302546a78d4d01ba00446a484530aae054c64980871a8e2dcc42b863901aa35345b980eb00c2001c00a8d45039a272c0048367156a34e200ac2db002900466a780110872353c06f80871a8e03745b988570c6a197431c80eb00c2001c32c8d510a3a016c0328cbd056602240e386dc81bf0094631810b002103760b48d4e80c7353c043816900c502f632c84b3015b199c3718f46810f02dc616804f1a9e02b422583f9010d02de0038f6c814b009463181d703ba0604669404f9a9e3534113804f000e0ff4092404f9a9a03940128c6316e610ac6a380a5053218d431f84270cd21bf46a58095015a352421c84670a1e02dc6a8805b0c9a32f426a81f1009e334a05bc77d0026004466940ad87de37f2052cd4d068604f42214087801a073c669404f804a318c0d0810d0c6a18dc3348643009e05fa031cb731a8e10ac6a68d4f0752352460483790532354c31a86d9015a16bc6aa404f804a318c0d08007039607246a88d4508aa0da41b181048097324c01d81eb0a26324c01285c702e635240e9884c8087001c79887b9113100ee0e0802518c6042c03181a301c2010c046800715da295428a865f0cc2380c28786570cfe04bc21484911a8e013c1fd83a70f720ddc6a880bd0c4900366a4844b000e003401d8b7307fe074c23b8d51010e1aa4616403b801a3524225802518c6001c073804b0c6a18ec36c86810076066c0d18c2d08e6029201dc007016e351c6a9825d1aaa16cc25e80ed1a76100c06e803a816f112c003838107f2060c23b8d510a1e11c2025c0e7004a318c01e8d4905c201d2006cd4903d600946318cbd021a06740df804b16e600f4073800d0cfe19f431c866b00ea05fc06f8c08801b07ac6a4804b16e6039c0128c63007a32f40df819d0896)))) (q (q (q (ReplayFast.packedGroup 6 0x16404d809f08220fb42f585fd0146010204fc05907a60c5a03ac059015a15f403a8e47102e027c39b86b9015e24f44c98af713bd02be40b8059015a15f403a824f1a360f4c18b8d35076e255c17289b2815b01d40568e4714a22704125824f12c20b9468d40ad80b2026c03ac5eb0bfa01d482485a3023e16da03ac07700e902a62f282ac814b092c6158cc280eb016404d8817014a0d5c03a809e814b016404d8817049e122c72383d3062e334468d8d351a5e0d7452883b7148d028e69b816d07ba2db204fd04f1586270c12289628137162c2be8960812b077c0f08b9a811b17ac82485a305d901d66108074811711dc3dc8b2280f7161413e4059841a009c7168897158e2b044e2824b00f6022c237808d098e17b424280950a0a01642db85a3041e03ec112408d951e11fc1298900811727141258ac7011a2b1c4e284c7012a092c2988d9d011616a4235861308b20e5c20040958ba2128c2528a110726048417c86a28117131c55d807b138a092c56385311b3a143404586130ba20e5c251408ba092141c44b85af041e089407d89650afe33ca03dc9c504962b1c6ce8aa7012a2a3c26380770a0e01ec04d859b0115026e06180d5138a16dc04d86130ba212943d38a108137225c10a86150ba20ac203bc077209102564c08c7a811b3a04547408b92ca10cc3968739031e2842044c8370e4101ee16f850712ca091c2bf84330e6e1a4c2438288801b283455e800d12bd01d6661823080e3203408e82a91a25018e1238ad280ab2b1c4868a3508d22ada000c89500020dc4096803d8a12142c1434001800222541b582130402083c30c850901b601542e983330c3214242f785d109da107401a803c80ab17ac0008213040217bc44a820f0c32142406d815d02d63f24104836b02ce001c2e8805b049e02a4060850707e201d4031807100aa08fc12d8cfc80eb04ec018803d84da0a8c16e4001807a17bc02f800106de0db408085eb00ea01ec054824f0182141c1f8825b09b6307a043c50906c901ee08088950ba211941078409050d01d62f785eb041a141c50f892f0afe091c1278d28807b0db41b7889505e200f42778619112a16a424b403d8bd60834043892f0bde017c48f85dd00ea01ec0008487007a33144b8403d8bd624bc24086050d5e00f468540878bde17ac02f8001041a0dbc03d825b130e090c1278d271bf2182c10f83ea810340fc187407b8bd617bc03cc20d0a0d01d602f807500f2141c4ad89b70936281203cc6051f362824006895c80eb2a8c4ff800d12ad01c626d8c2680df113c2794069800e2b2a033c5a3008d01960ed807a80c709c43f681aa80c32c7c726834080bf08cc5a3836c80b30d8c1c64057806204cc08980b280ab108c139827f04f2316a01dc03b1251014e2be891a809f0e6c769404b8a5e1264123857f18550106123824f1a6900ee49081ef118100ce1eb804a802704ac23183990bf5004622a809a801f0e6c2c582470a921262003c34b00220a040038cf5001e279c0278275030a0102008c011001e279c826803a8023140406985d1000e003c0088c6b19ea139c2ab81bb0a02186406985d109d2077c02f84cd09ce33947e780530ffa004a008c00f0a02186406985d109d2077c00881910066014e28085d109ce279c027841c802314046728007001e186400880d30ba213a40ef8fe109ce279c1aa840301fe31a2028c3e111f9013e280844b08a208aa003c04f001e279c02880d308a2001c13a405193ce017c28085d109ce014c6414007801e140430b800700a1014e2618348809f003c02f89e702c6140402785d10bd6062c27380810aae112c192841d099a004c28085d10102413416140138022140430c8359059a0b5c7258012809f003c4f380d308a2001c2808617009e01460ef818c809f003c4f380d308a209d2026c22f004d003e026804f009a41342d4800e809f0764008850101a6174427384e901360d6406c809b04160df2026d04d0a02185c30c85d10b5216ac27384e903fe026c1be4011a09a1404008804d040a0f3410c8a0f01b5013602f84c30472279c03480408023140403480d9018e035c10b89e7089611440088174809733c467683d916b5011e20c85b6808b092c2074043980e2ee411140418a0211b413a804304061404824846f099e0102021c12303290106037824f041a0fc41b0403f82560c2a01ec53312ed00ee23a820e805f00c406740038006250a014c713121e092c49540258f9a0ce200cc4df03de0e3a00ac3f11a51004e022831d07e219cc203894c8023184c00e85d102a1003612d8000801326ac4a78009005227d2004c6031521001e28080d305b6185a001c9770c0625ac00b8385119d00066a780070002000c6a583f307de2022003c00d1a9a00040048e070042001c6a380031a9610a47488c2c801b000c6a5800704a100260038d470002000c6a5844d0081001e000837f1c0e39340008459209100060048cd30002054c6a740018006352c0038d4d001a351c2148c2d002210440298cf91aa614dc2a0800112e1004600480dd19a5003664980071a9a352405b8c2d0012334c0068d4f0006352c0048cd307f2148402182e10115001e0018d4b000e109c2128c2d1eda351a006c0dd16e50026004804f185a003405b8d46801b000c6a58041001300240e280031a96) (ReplayFast.packedGroup 6 0x104057843120060aa4325806a8083001c0068539008a105401c80b30086014430984ef09b21c5439880411416007402a86d30096413a02ac46f004616dc166818680a314e4003800d008a00e402184150166010400e859b0b46184423080790e821cc4111802708de1334291404b848e015201cc007001a14e400e804b0b3616ac2d18079008a14bc20a84610e821cc41118027090a12fc277860b0fb601ec01c404b8a720074003800d0c0a0114298804b090a13bc6f484790b96120453b805e809714e400e80270736001c0068045082a18140f4804b0c2613bc3ba8de90de6120402884308097009c29c8007001a181400e85ef03f601e2004c009014a0e1402540b98c063b4a05bc41500190076106801c8083083402040b1841a02c200ac20d0029014610680508007083400140b5841a136a059c20d049102b610683148143083440d409d841a1eaa046c20d114501ee106888480db0834422406b841a26c2034c20d0fed019610689d880c7083449b405f841a26ea02cc20d123d015610689548097083447a4045841a00744bb806300be2b3c106805914ba011402a8a351446012c11e850680ab0834003800d008a243418f8e9b02f61ad4357874f0e661c4402a833b086613bc05c850680bf08344bb8063003a0114486850f001e017c51a8e9b0d6a1abc3998e870866141c2f790490d82288c19d82ff02f205ec006848909da0f2c60e405f841a016452e834f0d82141c0258a2280b30834022890d1446016454f8351094e1adc383805f159e001c00689a9041a0e8400e405f841a01144868a2300b22a7c25386b70cea07bc3d289d280b308345118059159e0834022890d13a6083417c801d02fa092c66285c11b3a1ad435b84890e6619d4393854707263f1409081a480b30834511801d000e367430486b9034d011610689d300b228d4022801c80b30834050801c807f17ac04686c12092168c16b882303c612b422c8118803b0164565801d00ca003403d8ab2803b007452c8059159600fc4838ad318ea1c8c0358603070a0cec1e88069139e048402f406b898e118c0134069894a3f2423c85d10082003201fc059007e01a4483403f953204ac00e8a5900b22b2c01f8c43186a10ac2b38ab280b30164483806b000e003454c812b0c0a2ef450f406b95a601b45188007001a2acc24084c30c0a22cc0358127143e17742f781210a0e14cc61f406d80b2241c003800d1566120423e405983d222cc0038a9900b20e540218007001a01ac1298a0b02e20e947428c1100da363a02cc0591461017e4cc8adc803b0074518826b00be241c17d89cf12e20a1460286b50d42321a00ec9cf06b60d3c3608001003a287c2838721120e08745a3809d12e20a1412784fe80f713c403d409b869e0cd203dcad3156612046f4406582520192034c07b002e28c202cca990a1e01a40218607063e016452c87550eea1c0c38c800d015a13bc04d40ad84222d5430b82af015a0ef204dc211044101661ad8059139e0c8c569407b850a103a02fc35b003b2964459805f042207f403d801d146101ee1a782590e41007652c805f03fa001c56989cf063e00741798c4b06760c8a02fcad3002e28c402f89cf041204d44b881b502f2026a02fc01704d628c456989cf0086095c4b88285049e026c681806d1a19016652c833d143d010636086170c2a141c277859b07450086010830709f5008600f80210a7d0036006807b016e293a006c0b5001a0104059400d80b2009c1cc8491016a0c6c1d287dd049e017c00688171a3901661e9805880f702dc4af8059141a0be44df807b0fd6204455e40b5841a02d205bc20d016e01044b240b78082083450884991c4a08346ce8754816b28445608965158e126471286030ea902ce7228a8a816332ec49740af841a05c2040c20d07e1004e080821a801f003c0098081004e02bc1cf804301620c6c47d87dd03da2422058c2fd174902be013839f041a24344bb8063174902060578013041a0d4455b8c0f010102be2b9800e8027003c1068e47153d003e00989fb041a2a7c0218e39004e003c4a9401380260834058890c802702bc02180b31c72009c2c580128167412c26880270b162332009c96900262502058c3a1007d02be05786b51c4a1ccc1d080b4815f02bc0958140815f1fec18782471259010e106804280e700046d040438bd6010c54c80730bd6287c17c897115660fc44e7813915ee241c712818b06122b02039c5eb00cb28c41f8840e8087019417c85eb0bde141c29785dd015e25744aa847b008624dc3038d74808717ac4aa895d05f217ac2f785070a5e17741d0804300e6105c24e83530c0a062c02c40af8bd617bc025850680cb17ac2f785070a5e24bc4fe8a090afe01ca000c34f106e36bc1098305069e00041098209042e20dc03285d3076a383c141819300620a7a032c34f1b5e342430a81af00c901c64068071054a30e200ac24f002902b607c8109036d029649d8a3f048e029452080ad0afe24ea056cc671485029651f85ef13ba083417c8a451486263c1258e3901a21722051c8dd11ce231c469807b11f1027e0b685fc8137090c193407585a23f12020c05907a601d4127809b102e010204dc5eb0d820b34046882309f2123c337404180822584020891500b2026c29780a5124d010603a8e47133a)) (q (ReplayFast.packedGroup 5 0x2430180190056240c31680388057001c00b8027049e02644648b090afa319a00cc00700120c5c1278099003213e401380bb074a00f45b240298326376408d8e20803300641c7831909bd008e00d84190096009a010c0070036106400480ff041e100c3dc8f310116184c03c804500861e241ce80b68037001c0488093011e02fc011809b002e006c10d80e3008a023403680a1013a180c17c8e3103de1c9460c401b8126024404d8cbf003600b412a84e2800b00bc2f585fd0bfe05b401785eb0012001401480070056116c7168027062e008401b403d807a0f7c1ec8d32807b34c41f28d348043081c70983ab1baa008201bc08b010900a601785eb005217f2015ce47005d001601785eb1c7200bc2f585fd005e17ac11480070092001471787d5005617fc2db808b063612d2015c2871fe500a6264802e800b00bc2648004801708d412040058b56166c0248009005e17ac18b8027007e08a400383a50056036c210824f0bfe013c0b2816d063605ac0ac83c701f2017404c84b5006e02ec217800505de066c029871b001601441ef80290079014e58e80531231014638d809700160f7c1888d58800b06cc00288bf1192232c05480a2809300bc0038049132e013e01785eb0bfe17f41d2800900830c5c020402b805e0e942f58009000e00b400d802b017e0c1c1ed808b004e020c04240479192115c13d404182da13aa01fc02f0bd6095a017c081003a002403c802f0d6a38943998fd90afe0b64031402f803a00fc24c802e807f3a6c031402f9d360192004c5a300121b04017887f00ee12ac033834f0bde41242db844f05da0624260402f8012168c2db802f005a006c12a8023019a02fc0478093001217bc0038477001638e4034403d9a0e308c1538d16805f00242f786c100ee168c127802f0fba020401e80470dda0b5c16987951a06011402c829300c500f601780270fba020400e824f001241242d180070b6e1ee421680f9183e34a42c58059016a0a84038402f805e00fc18e402f9c5a0c72004c5ef009e38e416f86c106760024022860310fe37ac0364009809e1b0482485a3000e0024179803d077a079c29e824c80131b0482482cd000e002470482f48013013c00385a30d824124145801d059a0cec2f78077010e142456b824f01023ae40178257008a007402080450c0600741c983a1080a102c63c80090d3a05940dd400980ea0022017c0450d8200bc18e8b1b1a46307c0b7842b11b5013e013803f0097007404080450736010629880b8807314c402740078072010c29c801d000e00340228531082a02cc028861309de136438a87170e621c0c37887430b32) (ReplayFast.packedGroup 4 0x9604f831c8047093c0838099000617f40b585fe80271bb40168007001e005c0128357069e18442db801313222b5c0114025800e005c30a8035003e0cc426b8374804700d4018800907120524275905d105238b4634400f801e002401186ed04dd008e007800904e2174c0d5400f804a13e401285eb0bfe17f40b2800f06ae00945cd850b0b6a025445485eb0012035c2fe8f690262122c0448007002e008c00686050bd617f422f8009000e1344015838f09be2da4584402b849e0264013802b006610bc01e803b16ba0c44592402b849e0264013800d0c0a0a5470983af070622fc02382f702f9009600785b50046011430180d5004a3e7c04c80810161008e2da800f06ae008c2f585fd03a62e6a012c35701aa0b2c0f088248047003c003899707ea0ffc1fd8357018603540648281083e006400d861700de0ce403f83908037174425180428033011404480d51f3e020418e8795015a3482007c007001e032c06c85ab06aa38bc30c850d008a10b400c801b004316ac1aa86191c5e001c1648025049e020418e805b0d39006e37680430b560d5416e829b014d003e00d800f00330d3c000872109ba0a1a007c0210036001c00b8b3d0832008c2f585fd07da00ac0078019049e02644b781a91239003e48284c9001d00ae0038017004e))) (q (q (ReplayFast.packedGroup 3 0x640c940018012000c2ec800b000e003c00b8001002a007c2fe85ff1c5a004c02040018002221a00ac685049e00942ff801500f20074040857f016a307a00fc24f008a020418e86030a6e02c2009c4f91c5a0e92001c00f0026120c1da800904821bb400380171b6635ec249833100520cec11480db003e03f4001831d071213e4716804c803f36cc3768013001e124c0048007002e35ec014822901b6120c198833b076a09042db802b071201f400b8023186213aa009c02d003e004c3098d090c2e0cec1ab802b041d000e12785ff0a6e000a015c00f000e093c00486ed04de005c2d880ab004600942ff87950005) (ReplayFast.packedGroup 2 0xc4241400b8022127a001c00f0012000c0058061004d002e00085d1000e010c0078003094a17ac00b8045001201e42e98303073a003419583368007003c00085eb008a010c2e8801b094a000c2db80fd02c201cc01082f48007001c00080430bd6174c00b85a90c1618342d88ca7073a0cc419980571616)) (q (ReplayFast.packedGroup 1 0x3c0048007079e13ac005c0010bd60e4c0048079003a009c2be80450c06217a003c00f0002001c2e985d1002e035c2d485b7001626443d683b50326) (ReplayFast.packedGroup 0 0x280010ba2010c0018007098e002c0b184a8800f000c0008043098e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26777 : (runProg 6 (evenMask 217) (s26777,get4 s26777 0) p26777).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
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
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 18] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6439 := (m.poolC false [18, 46] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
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
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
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
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h44 h46 h64 h76 h84 h90 h91 h102 h107 h116 h117 h118 h120 h127 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u54 := (R u118 Z2772 118)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u63 := (R u127 Z3211 127)
  have u114 := (R u126 (R u120 (R u118 Z2809 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2813 118) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s26777 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4322 u91 91),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u76 Z790 76),(R (R Z5474 u91 91) u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1865 u116 116),Z6906,(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨(R u76 Z185 76),(R (R Z4607 u107 107) u117 117),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z983,(R Z5703 u117 117),Z983,Z983⟩,⟨(R u57 Z2095 57),(R Z7165 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3472⟩,⟨⟨(R u71 Z368 71),Z5034,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1250 57),Z6723,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u127 Z2430 127),Z7501,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3708⟩,⟨⟨Z623,(R (R Z5215 u86 86) u91 91),Z623,Z623⟩,⟨(R u65 Z1692 65),Z6815,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2674,(R (R Z7693 u28 28) u44 44),Z2674,Z2674⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4386 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z817 1),(R Z5501 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1922 u102 102) u117 117),Z6950,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,Z3321⟩,⟨⟨Z284,Z4666,Z284,Z284⟩,⟨(R (R Z1073 u86 86) u117 117),(R Z5789 u107 107),(R (R Z1073 u86 86) u117 117),(R (R Z1073 u86 86) u117 117)⟩,⟨Z2177,(R (R Z7253 u28 28) u44 44),Z2177,Z2177⟩,Z3531⟩,⟨⟨Z440,(R (R Z5089 u84 84) u91 91),Z440,Z440⟩,⟨Z1461,Z6745,Z1461,Z1461⟩,⟨Z2498,(R Z7525 u28 28),Z2498,Z2498⟩,Z3758⟩,⟨⟨Z657,(R (R Z5252 u86 86) u114 114),Z657,Z657⟩,⟨(R u38 Z1729 38),(R Z6840 u28 28),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R (R Z2850 u56 56) u63 63),(R (R Z7759 u28 28) u44 44),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,(R Z4088 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4454 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u26 Z873 26),Z5612,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u7 Z1992 7),(R Z7014 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3372⟩,⟨⟨(R u71 Z319 71),(R (R Z4906 u84 84) u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),(R Z5826 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2280,Z7332,Z2280,Z2280⟩,Z3579⟩,⟨⟨Z512,(R (R Z5123 u84 84) u117 117),Z512,Z512⟩,⟨Z1558,(R Z6775 u44 44),Z1558,Z1558⟩,⟨Z2576,(R Z7584 u44 44),Z2576,Z2576⟩,Z3805⟩,⟨⟨(R u7 Z710 7),(R Z5287 u86 86),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1790,Z6863,Z1790,Z1790⟩,⟨(R u57 Z2942 57),(R Z7823 u44 44),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4554 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z938,Z5665,Z938,Z938⟩,⟨(R u38 Z2032 38),Z7096,(R u38 Z2032 38),(R u38 Z2032 38)⟩,Z3425⟩,⟨⟨(R u7 Z336 7),(R (R Z4962 u91 91) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1184,Z6183,Z1184,Z1184⟩,⟨Z2332,Z7427,Z2332,Z2332⟩,Z3649⟩,⟨⟨(R u76 Z586 76),(R Z5167 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6795,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2651,Z7615,Z2651,Z2651⟩,Z3858⟩,⟨⟨(R u71 Z746 71),(R (R Z5439 u91 91) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1830,Z6888,Z1830,Z1830⟩,(R u57 Z3021 57),(R Z4200 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4336 u91 91) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u76 Z796 76),(R (R Z5479 u91 91) u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1869 u116 116),(R Z6922 u28 28),(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4626 u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z992 u28 28),Z5761,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u121 Z2115 121),(R Z7192 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3501⟩,⟨⟨Z387,(R Z5047 u117 117),Z387,Z387⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z6729 u116 116),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u127 Z2441 127),Z7506,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3715⟩,⟨⟨Z632,(R (R Z5229 u86 86) u114 114),Z632,Z632⟩,⟨(R u65 Z1700 65),Z6821,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2681,(R Z7734 u28 28),Z2681,Z2681⟩,Z3927⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4402,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z840 65),(R Z5526 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u38 Z1931 38),(R Z6957 u116 116),(R u38 Z1931 38),(R u38 Z1931 38)⟩,Z3326⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z4679 u114 114) u117 117),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1082,(R (R Z5796 u107 107) u114 114),Z1082,Z1082⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7276 u116 116),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3546⟩,⟨⟨Z458,(R (R Z5095 u84 84) u91 91),Z458,Z458⟩,⟨Z1484,(R Z6754 u28 28),Z1484,Z1484⟩,⟨(R Z2505 u128 128),(R (R Z7529 u28 28) u116 116),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3763⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5269 u86 86),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z6845 u28 28),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R u127 (R u120 Z2859 120) 127),(R Z7774 u116 116),(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩,Z4114⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4478 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u26 Z881 26),(R (R Z5619 u107 107) u114 114),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R u7 Z1997 7),Z7026,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3382⟩,⟨⟨(R u71 Z324 71),(R (R Z4915 u84 84) u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),(R (R Z5839 u114 114) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u76 Z2284 76),Z7338,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3610⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z5133 u84 84),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R Z1576 u63 63),Z6782,(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7590 u28 28),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3818⟩,⟨⟨(R u7 Z719 7),(R (R Z5294 u86 86) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1813 u107 107),(R Z6867 u116 116),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u57 Z2946 57),(R (R Z7844 u44 44) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4160 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4565 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5673 u107 107),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z2061,(R Z7103 u44 44),Z2061,Z2061⟩,Z3441⟩,⟨⟨(R u7 Z340 7),(R Z4993 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1196,(R Z6335 u44 44),Z1196,Z1196⟩,⟨(R (R Z2344 u110 110) u125 125),Z7454,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3663⟩,⟨⟨(R u76 Z590 76),(R (R Z5174 u84 84) u117 117),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1640,Z6800,Z1640,Z1640⟩,⟨Z2657,(R Z7623 u44 44),Z2657,Z2657⟩,Z3862⟩,⟨⟨Z754,(R Z5447 u91 91),Z754,Z754⟩,⟨(R Z1839 u44 44),Z6892,(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u57 Z3034 57),(R Z4224 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4344 u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z800,(R Z5486 u91 91),Z800,Z800⟩,⟨(R u38 Z1876 38),Z6931,(R u38 Z1876 38),(R u38 Z1876 38)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4635 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1028,(R Z5770 u117 117),Z1028,Z1028⟩,⟨Z2136,Z7204,Z2136,Z2136⟩,Z3512⟩,⟨⟨(R u65 Z418 65),(R (R Z5060 u84 84) u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1358,Z6734,Z1358,Z1358⟩,⟨Z2463,(R Z7510 u116 116),Z2463,Z2463⟩,Z3733⟩,⟨⟨Z646,(R (R Z5238 u86 86) u107 107),Z646,Z646⟩,⟨Z1706,(R Z6829 u28 28),Z1706,Z1706⟩,⟨(R Z2691 u56 56),(R Z7743 u28 28),(R Z2691 u56 56),(R Z2691 u56 56)⟩,(R Z4052 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4416,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),(R Z5575 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R u38 Z1949 38) u46 46) u54 54),(R Z6972 u28 28),(R (R (R u38 Z1949 38) u46 46) u54 54),(R (R (R u38 Z1949 38) u46 46) u54 54)⟩,Z3339⟩,⟨⟨(R u7 Z305 7),(R Z4687 u114 114),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5803 u107 107) u114 114) u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2204,Z7300,Z2204,Z2204⟩,Z3564⟩,⟨⟨(R u76 Z470 76),(R Z5103 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6762 u116 116),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u57 Z2512 57),Z7539,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3778⟩,⟨⟨Z683,(R Z5275 u86 86),Z683,Z683⟩,⟨Z1765,Z6851,Z1765,Z1765⟩,⟨(R u120 (R u118 Z2908 118) 120),(R Z7799 u44 44),(R u120 (R u118 Z2908 118) 120),(R u120 (R u118 Z2908 118) 120)⟩,(R (R Z4130 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4490 u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z913 u84 84) u86 86) u114 114),Z5627,(R (R (R Z913 u84 84) u86 86) u114 114),(R (R (R Z913 u84 84) u86 86) u114 114)⟩,⟨(R u71 Z2013 71),Z7061,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3388⟩,⟨⟨(R u71 Z328 71),(R Z4925 u86 86),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),(R Z5855 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u76 Z2288 76),(R Z7409 u116 116),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3615⟩,⟨⟨(R u76 Z578 76),(R (R Z5151 u84 84) u114 114),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u127 Z1588 127),Z6786,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2620,(R Z7594 u28 28),Z2620,Z2620⟩,Z3825⟩,⟨⟨(R u7 Z725 7),(R Z5305 u86 86),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1817 u107 107),(R Z6876 u116 116),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u121 Z2956 121),(R (R Z4168 u84 84) u114 114)⟩⟩,⟨⟨⟨Z141,(R Z4575 u117 117),Z141,Z141⟩,⟨(R Z969 u91 91),(R Z5678 u107 107),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2074,(R Z7132 u28 28),Z2074,Z2074⟩,Z3447⟩,⟨⟨(R u7 Z344 7),Z5000,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u120 Z1217 120),Z6439,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2402,(R Z7472 u116 116),Z2402,Z2402⟩,Z3675⟩,⟨⟨(R u76 Z594 76),(R (R Z5181 u84 84) u114 114),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6807,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2661 u116 116),Z7637,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3868⟩,⟨⟨Z778,(R Z5452 u91 91),Z778,Z778⟩,⟨Z1848,Z6896,Z1848,Z1848⟩,Z3071,(R (R Z4231 u86 86) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4362 u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z804,(R Z5492 u91 91),Z804,Z804⟩,⟨Z1908,(R Z6944 u116 116),Z1908,Z1908⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u38 Z263 38),(R Z4650 u114 114),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1049,(R Z5777 u114 114),Z1049,Z1049⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7225 u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3524⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5067 u84 84) u86 86) u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1367,Z6740,Z1367,Z1367⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7516,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3739⟩,⟨⟨Z651,(R Z5245 u86 86),Z651,Z651⟩,⟨(R u38 Z1723 38),Z6833,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R Z2744 u54 54),(R (R Z7750 u28 28) u44 44),(R Z2744 u54 54),(R Z2744 u54 54)⟩,Z4070⟩⟩,⟨⟨⟨Z35,(R Z4434 u107 107),Z35,Z35⟩,⟨(R u65 Z856 65),(R Z5592 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1984 7),(R Z6982 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3353⟩,⟨⟨(R u7 Z315 7),Z4702,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1137 7),(R Z5819 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2210 u44 44),Z7309,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3570⟩,⟨⟨(R Z491 u90 90),(R Z5115 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1499 u125 125),Z6771,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u57 Z2525 57),(R Z7568 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3784⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R (R Z5281 u86 86) u107 107) u117 117),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1779,Z6858,Z1779,Z1779⟩,⟨(R u57 Z2938 57),(R (R Z7813 u44 44) u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4496,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z919,(R Z5641 u114 114),Z919,Z919⟩,⟨(R u71 Z2021 71),Z7075,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3415⟩,⟨⟨(R u71 Z332 71),(R (R Z4933 u86 86) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),Z5975,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2316 u46 46),Z7418,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3642⟩,⟨⟨(R u76 Z582 76),(R (R (R Z5159 u84 84) u107 107) u114 114),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1600 u91 91),Z6790,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2632,Z7605,Z2632,Z2632⟩,Z3837⟩,⟨⟨(R u71 Z739 71),(R Z5429 u91 91),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1822,Z6884,Z1822,Z1822⟩,(R u121 Z2963 121),(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4594 u107 107),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z976,(R Z5693 u114 114),Z976,Z976⟩,⟨Z2083,(R Z7154 u44 44),Z2083,Z2083⟩,Z3465⟩,⟨⟨(R u71 Z364 71),(R Z5024 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z6717,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2423,(R Z7491 u28 28),Z2423,Z2423⟩,Z3691⟩,⟨⟨Z599,(R (R Z5209 u86 86) u91 91),Z599,Z599⟩,⟨(R u1 Z1663 1),Z6811,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2665,Z7661,Z2665,Z2665⟩,Z3876⟩,⟨⟨(R Z783 u12 12),(R Z5468 u91 91),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1855,Z6900,Z1855,Z1855⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z4314 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4330 u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z791 76),(R (R (R Z5475 u91 91) u107 107) u114 114),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1866,Z6918,Z1866,Z1866⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R Z190 u84 84),(R Z4614 u107 107),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z986,(R Z5754 u107 107),Z986,Z986⟩,⟨(R u57 Z2097 57),(R (R Z7168 u44 44) u116 116),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3475⟩,⟨⟨(R u71 Z369 71),(R Z5042 u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1279 121),Z6724,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2431,(R Z7502 u28 28),Z2431,Z2431⟩,Z3710⟩,⟨⟨Z625,(R (R (R Z5216 u86 86) u91 91) u114 114),Z625,Z625⟩,⟨(R u65 Z1694 65),(R Z6816 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2675,(R (R Z7695 u28 28) u116 116),Z2675,Z2675⟩,Z3898⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4390,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z823 1),(R (R Z5504 u91 91) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1923 u117 117),Z6952,(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3322⟩,⟨⟨(R Z294 u86 86),Z4668,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R Z1074 u86 86) u117 117),(R Z5791 u107 107),(R (R Z1074 u86 86) u117 117),(R (R Z1074 u86 86) u117 117)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z7270 u116 116),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3533⟩,⟨⟨(R u26 Z446 26),(R (R Z5092 u84 84) u91 91),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R Z1469 u30 30),(R Z6746 u116 116),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z7526 u28 28),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3759⟩,⟨⟨Z663,(R Z5253 u86 86),Z663,Z663⟩,⟨Z1740,(R Z6841 u28 28),Z1740,Z1740⟩,⟨(R u127 (R u120 Z2856 120) 127),(R (R Z7761 u28 28) u116 116),(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩,Z4092⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4462,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u26 Z875 26),(R Z5613 u117 117),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u7 Z1993 7),Z7017,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3373⟩,⟨⟨(R u71 Z320 71),(R Z4907 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),(R Z5828 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u76 Z2281 76),Z7335,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3589⟩,⟨⟨(R Z514 u12 12),(R Z5125 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1559,Z6779,Z1559,Z1559⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7586 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3806⟩,⟨⟨(R u7 Z713 7),(R (R Z5288 u86 86) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1791,Z6864,Z1791,Z1791⟩,⟨(R u57 Z2943 57),(R Z7825 u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4152 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4558,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z940,(R Z5666 u114 114),Z940,Z940⟩,⟨(R u38 Z2041 38),(R Z7097 u28 28),(R u38 Z2041 38),(R u38 Z2041 38)⟩,Z3427⟩,⟨⟨(R u7 Z337 7),(R Z4964 u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1187,Z6199,Z1187,Z1187⟩,⟨Z2334,Z7428,Z2334,Z2334⟩,Z3651⟩,⟨⟨(R u76 Z587 76),(R (R Z5168 u84 84) u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6796 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2652,(R Z7616 u116 116),Z2652,Z2652⟩,Z3859⟩,⟨⟨(R u71 Z748 71),(R Z5444 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1831,Z6889,Z1831,Z1831⟩,(R u57 Z3022 57),(R Z4214 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4338 u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z797 76),(R Z5481 u91 91),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1870 u116 116),Z6924,(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4627 u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,(R Z5762 u114 114),Z1023,Z1023⟩,⟨(R u121 Z2126 121),Z7195,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3503⟩,⟨⟨(R u1 Z389 1),Z5049,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z6731,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u127 Z2443 127),Z7507,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3716⟩,⟨⟨Z635,(R (R Z5231 u86 86) u117 117),Z635,Z635⟩,⟨(R u65 Z1701 65),Z6822,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2682,(R (R Z7737 u28 28) u44 44),Z2682,Z2682⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4406 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z843 65),(R Z5528 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u38 Z1937 38),Z6959,(R u38 Z1937 38),(R u38 Z1937 38)⟩,Z3327⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z4680 u114 114) u117 117),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1088,(R (R Z5798 u107 107) u117 117),Z1088,Z1088⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z7283 u44 44),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3547⟩,⟨⟨(R u26 Z459 26),(R (R (R Z5096 u84 84) u91 91) u114 114),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1485,Z6756,Z1485,Z1485⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z7530 u28 28),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3764⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5270 u86 86),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1762 u114 114),(R (R Z6846 u28 28) u116 116),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u127 (R u120 Z2860 120) 127),(R Z7780 u116 116),(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4482,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u26 Z882 26),(R (R Z5621 u107 107) u117 117),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u71 Z2007 71),(R Z7049 u44 44),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3384⟩,⟨⟨(R u71 Z325 71),(R Z4916 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),(R Z5841 u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2285,Z7399,Z2285,Z2285⟩,Z3611⟩,⟨⟨(R u76 Z573 76),(R (R Z5134 u84 84) u117 117),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1577 u63 63),(R Z6783 u28 28),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2613,(R Z7591 u28 28),Z2613,Z2613⟩,Z3821⟩,⟨⟨(R u7 Z720 7),(R Z5296 u86 86),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1814,Z6868,Z1814,Z1814⟩,⟨(R u57 Z2947 57),(R (R Z7849 u44 44) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4566 u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z966 u84 84),(R (R Z5674 u107 107) u114 114),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u120 Z2062 120),(R Z7105 u116 116),(R u120 Z2062 120),(R u120 Z2062 120)⟩,Z3443⟩,⟨⟨(R u7 Z341 7),(R Z4996 u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1203,(R Z6363 u28 28),Z1203,Z1203⟩,⟨(R (R Z2345 u110 110) u125 125),Z7461,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3670⟩,⟨⟨(R u76 Z591 76),(R Z5176 u84 84),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1649,(R Z6802 u44 44),Z1649,Z1649⟩,⟨Z2658,(R Z7627 u44 44),Z2658,Z2658⟩,Z3863⟩,⟨⟨Z758,(R (R Z5448 u91 91) u114 114),Z758,Z758⟩,⟨(R Z1842 u44 44),Z6893,(R Z1842 u44 44),(R Z1842 u44 44)⟩,(R u127 (R u121 Z3045 121) 127),(R Z4226 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4350 u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u76 Z801 76),(R (R Z5488 u91 91) u114 114),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u38 Z1877 38),Z6932,(R u38 Z1877 38),(R u38 Z1877 38)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4636 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1032,Z5772,Z1032,Z1032⟩,⟨Z2145,(R Z7217 u28 28),Z2145,Z2145⟩,Z3515⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5064 u84 84) u86 86) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1363 u28 28),Z6735,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7512 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3735⟩,⟨⟨Z647,(R Z5239 u86 86),Z647,Z647⟩,⟨Z1712,Z6830,Z1712,Z1712⟩,⟨Z2735,(R Z7745 u28 28),Z2735,Z2735⟩,(R Z4054 u86 86)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4422,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z851 65),(R Z5577 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R u38 Z1950 38) u46 46) u54 54),Z6973,(R (R (R u38 Z1950 38) u46 46) u54 54),(R (R (R u38 Z1950 38) u46 46) u54 54)⟩,Z3341⟩,⟨⟨(R u7 Z306 7),(R Z4688 u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1129,(R (R Z5805 u107 107) u114 114),Z1129,Z1129⟩,⟨Z2207,(R Z7305 u116 116),Z2207,Z2207⟩,Z3566⟩,⟨⟨Z473,(R (R Z5109 u84 84) u114 114),Z473,Z473⟩,⟨(R (R Z1496 u94 94) u125 125),Z6764,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u57 Z2518 57),(R Z7544 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3780⟩,⟨⟨(R Z700 u110 110),(R (R Z5277 u86 86) u107 107),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1770,(R Z6854 u116 116),Z1770,Z1770⟩,⟨(R u120 Z2914 120),(R Z7801 u116 116),(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R (R Z4131 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4491 u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5628 u117 117),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u71 Z2016 71),Z7068,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3390⟩,⟨⟨(R u71 Z329 71),(R (R Z4928 u86 86) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),(R (R Z5858 u114 114) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2289 u107 107),(R Z7413 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3616⟩,⟨⟨(R u76 Z579 76),(R (R Z5153 u84 84) u117 117),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u127 Z1589 127),Z6787,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2623,(R (R Z7595 u28 28) u116 116),Z2623,Z2623⟩,Z3830⟩,⟨⟨Z728,(R (R Z5308 u86 86) u117 117),Z728,Z728⟩,⟨Z1818,(R Z6878 u44 44),Z1818,Z1818⟩,(R u121 Z2957 121),(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4582,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z971,(R Z5683 u117 117),Z971,Z971⟩,⟨(R u120 Z2075 120),Z7145,(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3454⟩,⟨⟨(R u71 Z361 71),(R Z5017 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u120 Z1228 120),Z6713,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2406,(R (R Z7484 u44 44) u116 116),Z2406,Z2406⟩,Z3677⟩,⟨⟨(R u76 Z595 76),(R (R Z5183 u84 84) u117 117),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1657 u128 128),(R Z6808 u28 28),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2662 u116 116),(R Z7641 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3873⟩,⟨⟨(R Z779 u12 12),(R Z5465 u91 91),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1849,(R Z6897 u44 44),Z1849,Z1849⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z4232 u86 86) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4364 u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z808,(R (R Z5494 u91 91) u114 114),Z808,Z808⟩,⟨(R Z1919 u102 102),Z6946,(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z3317⟩,⟨⟨(R u38 Z266 38),(R Z4651 u114 114),(R u38 Z266 38),(R u38 Z266 38)⟩,⟨Z1060,(R Z5779 u117 117),Z1060,Z1060⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7227,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3525⟩,⟨⟨(R u65 Z430 65),(R (R Z5068 u84 84) u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u76 Z1439 76),Z6741,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2485,(R Z7520 u116 116),Z2485,Z2485⟩,Z3753⟩,⟨⟨Z652,(R (R Z5249 u86 86) u107 107),Z652,Z652⟩,⟨(R u38 Z1724 38),Z6834,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2825,(R Z7751 u28 28),Z2825,Z2825⟩,Z4074⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4438,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z859,(R Z5594 u117 117),Z859,Z859⟩,⟨(R u7 Z1986 7),Z6986,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3355⟩,⟨⟨(R u7 Z316 7),Z4704,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),Z5821,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2212 u44 44),Z7314,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3572⟩,⟨⟨Z493,(R Z5117 u84 84),Z493,Z493⟩,⟨Z1553,Z6772,Z1553,Z1553⟩,⟨(R u121 Z2547 121),(R Z7578 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3789⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5283 u86 86) u107 107),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1782,(R Z6859 u44 44),Z1782,Z1782⟩,⟨(R u57 Z2939 57),(R Z7815 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4499 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z926,(R Z5643 u117 117),Z926,Z926⟩,⟨(R u71 Z2022 71),Z7082,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3417⟩,⟨⟨(R u71 Z333 71),(R Z4935 u86 86),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1175 71),Z6031,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2318 u46 46),(R Z7419 u44 44),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3644⟩,⟨⟨(R u76 Z583 76),(R (R Z5160 u84 84) u107 107),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1606,(R Z6791 u116 116),Z1606,Z1606⟩,⟨Z2634,Z7612,Z2634,Z2634⟩,Z3840⟩,⟨⟨(R u71 Z740 71),(R Z5431 u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1824,Z6885,Z1824,Z1824⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4598 u107 107) u114 114),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z977,(R (R Z5694 u114 114) u117 117),Z977,Z977⟩,⟨(R u57 Z2086 57),Z7155,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3469⟩,⟨⟨(R u71 Z365 71),(R (R Z5025 u107 107) u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z6718,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R Z2426 u63 63),Z7495,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3692⟩,⟨⟨Z609,(R (R Z5212 u86 86) u91 91),Z609,Z609⟩,⟨(R u1 Z1672 1),Z6812,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2668,Z7673,Z2668,Z2668⟩,Z3877⟩,⟨⟨(R u76 Z785 76),(R (R Z5469 u91 91) u117 117),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1857,Z6901,Z1857,Z1857⟩,Z3107,(R Z4316 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4332 u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z794,(R (R Z5476 u91 91) u107 107),Z794,Z794⟩,⟨(R Z1867 u116 116),Z6919,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z194,(R Z4616 u107 107),Z194,Z194⟩,⟨Z989,(R (R Z5757 u107 107) u117 117),Z989,Z989⟩,⟨(R u57 Z2099 57),(R Z7170 u116 116),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3498⟩,⟨⟨(R u71 Z370 71),(R (R Z5043 u114 114) u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1280 121),Z6726,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u127 Z2435 127),Z7503,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3712⟩,⟨⟨Z629,(R (R (R Z5218 u86 86) u91 91) u117 117),Z629,Z629⟩,⟨(R u65 Z1695 65),Z6817,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2676,(R Z7716 u116 116),Z2676,Z2676⟩,(R Z3914 u91 91)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4399 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z825 1),Z5522,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u38 Z1925 38),Z6953,(R u38 Z1925 38),(R u38 Z1925 38)⟩,Z3323⟩,⟨⟨(R Z295 u102 102),(R Z4675 u114 114),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1077,(R (R Z5792 u107 107) u117 117),Z1077,Z1077⟩,⟨(R (R Z2185 u110 110) u122 122),Z7273,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3534⟩,⟨⟨Z447,(R (R (R Z5093 u84 84) u91 91) u107 107),Z447,Z447⟩,⟨(R Z1470 u30 30),Z6750,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2503 u110 110) u128 128),(R (R Z7527 u28 28) u44 44),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3760⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5254 u86 86) u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1759 u102 102) u114 114),(R Z6843 u28 28),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨(R u120 Z2857 120),(R (R (R Z7764 u28 28) u44 44) u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R Z4100 u114 114)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4464,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z877,Z5615,Z877,Z877⟩,⟨(R u7 Z1995 7),(R Z7020 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3375⟩,⟨⟨(R u71 Z321 71),(R Z4909 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),Z5830,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2282,Z7336,Z2282,Z2282⟩,Z3591⟩,⟨⟨(R Z515 u12 12),(R Z5128 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1564,Z6780,Z1564,Z1564⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7588 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3808⟩,⟨⟨(R u7 Z714 7),(R Z5290 u86 86),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1797,(R Z6865 u44 44),Z1797,Z1797⟩,⟨(R u57 Z2944 57),(R (R Z7828 u44 44) u116 116),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4560,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z942,(R Z5668 u117 117),Z942,Z942⟩,⟨(R u38 Z2045 38),Z7100,(R u38 Z2045 38),(R u38 Z2045 38)⟩,Z3428⟩,⟨⟨(R u7 Z338 7),Z4979,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1193,Z6231,Z1193,Z1193⟩,⟨Z2336,Z7437,Z2336,Z2336⟩,Z3656⟩,⟨⟨(R u76 Z588 76),(R Z5170 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1637,Z6798,Z1637,Z1637⟩,⟨Z2655,(R Z7621 u116 116),Z2655,Z2655⟩,Z3860⟩,⟨⟨(R u71 Z749 71),(R (R Z5445 u91 91) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1834,Z6890,Z1834,Z1834⟩,(R u57 Z3032 57),(R Z4215 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4340 u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z798,(R (R Z5482 u91 91) u114 114),Z798,Z798⟩,⟨Z1871,Z6925,Z1871,Z1871⟩,(R u127 Z3255 127)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4628 u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1024,(R Z5764 u117 117),Z1024,Z1024⟩,⟨(R u121 Z2128 121),(R Z7198 u44 44),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3505⟩,⟨⟨(R u1 Z392 1),(R Z5052 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z6732,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R Z2449 u107 107),(R Z7508 u44 44),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3718⟩,⟨⟨Z641,(R Z5235 u86 86),Z641,Z641⟩,⟨(R u65 Z1703 65),Z6823,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2686,(R Z7741 u28 28),Z2686,Z2686⟩,Z3967⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4408 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z845 65),Z5530,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R u38 Z1945 38) u46 46) u54 54),(R Z6961 u28 28),(R (R (R u38 Z1945 38) u46 46) u54 54),(R (R (R u38 Z1945 38) u46 46) u54 54)⟩,Z3328⟩,⟨⟨(R u7 Z302 7),(R Z4685 u114 114),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5800 u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2200,Z7293,Z2200,Z2200⟩,Z3550⟩,⟨⟨(R u26 Z460 26),(R (R (R Z5098 u84 84) u91 91) u117 117),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1487,Z6757,Z1487,Z1487⟩,⟨Z2507,Z7533,Z2507,Z2507⟩,Z3775⟩,⟨⟨Z679,(R (R Z5271 u86 86) u114 114),Z679,Z679⟩,⟨(R (R Z1763 u102 102) u114 114),Z6848,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u127 Z2869 127),(R Z7791 u44 44),(R u127 Z2869 127),(R u127 Z2869 127)⟩,(R (R Z4123 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4486,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z5623 u107 107),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R u71 Z2010 71),Z7054,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3385⟩,⟨⟨(R u71 Z326 71),(R (R Z4917 u84 84) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1163 71),(R Z5843 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u76 Z2286 76),Z7404,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3613⟩,⟨⟨(R u76 Z576 76),(R Z5136 u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1579 u63 63),Z6784,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2616,(R Z7592 u28 28),Z2616,Z2616⟩,Z3823⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5299 u86 86) u114 114) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1815 u107 107),(R Z6872 u116 116),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7850 u44 44),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,(R (R Z4166 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4568 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5675 u107 107),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u120 Z2064 120),Z7106,(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3445⟩,⟨⟨(R u7 Z342 7),Z4997,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1205 u56 56),(R Z6411 u28 28),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7466 u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3671⟩,⟨⟨(R u76 Z592 76),(R (R Z5178 u84 84) u114 114),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z6804 u116 116),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2659,(R Z7629 u44 44),Z2659,Z2659⟩,Z3864⟩,⟨⟨Z768,(R Z5449 u91 91),Z768,Z768⟩,⟨Z1845,Z6894,Z1845,Z1845⟩,(R u121 Z3046 121),(R Z4227 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4354 u91 91) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u76 Z802 76),(R Z5489 u91 91),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u38 Z1879 38),Z6938,(R u38 Z1879 38),(R u38 Z1879 38)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4642,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1044,(R Z5774 u114 114),Z1044,Z1044⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7220,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3517⟩,⟨⟨(R u65 Z424 65),(R (R Z5065 u84 84) u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1364 u28 28),Z6737,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7513,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3737⟩,⟨⟨Z649,(R (R Z5241 u86 86) u114 114),Z649,Z649⟩,⟨(R u38 Z1713 38),Z6831,(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨Z2738,(R (R Z7746 u28 28) u116 116),Z2738,Z2738⟩,(R Z4062 u91 91)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4423,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z853 65),(R Z5582 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1977,Z6976,Z1977,Z1977⟩,Z3351⟩,⟨⟨(R u7 Z308 7),(R Z4695 u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1132 7),(R Z5809 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2208,Z7307,Z2208,Z2208⟩,Z3568⟩,⟨⟨(R u76 Z479 76),(R (R Z5111 u84 84) u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6766,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u57 Z2522 57),(R Z7550 u116 116),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3782⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5278 u86 86) u107 107),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1771,Z6856,Z1771,Z1771⟩,⟨(R u120 (R u118 Z2920 118) 120),(R Z7808 u44 44),(R u120 (R u118 Z2920 118) 120),(R u120 (R u118 Z2920 118) 120)⟩,(R (R Z4132 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4492 u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z915 u86 86) u90 90) u114 114),Z5630,(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨(R u71 Z2018 71),(R Z7072 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3412⟩,⟨⟨(R u71 Z330 71),(R (R Z4931 u86 86) u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),(R Z5864 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2295,Z7416,Z2295,Z2295⟩,Z3619⟩,⟨⟨(R u76 Z580 76),(R Z5155 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u127 Z1594 127),Z6788,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2625,(R Z7596 u28 28),Z2625,Z2625⟩,Z3833⟩,⟨⟨(R u71 Z733 71),(R Z5423 u91 91),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1819,(R (R Z6879 u44 44) u116 116),Z1819,Z1819⟩,(R u121 Z2961 121),(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4584,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z973,(R Z5689 u117 117),Z973,Z973⟩,⟨(R u120 Z2076 120),(R Z7150 u116 116),(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3456⟩,⟨⟨(R u71 Z362 71),Z5019,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1229 u84 84) u86 86),Z6715,(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨Z2408,Z7489,Z2408,Z2408⟩,Z3679⟩,⟨⟨(R u76 Z596 76),(R Z5185 u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R Z1658 u94 94) u128 128),Z6809,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R Z2663 u116 116),(R Z7646 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3874⟩,⟨⟨(R Z780 u12 12),(R Z5466 u91 91),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1851,Z6898,Z1851,Z1851⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z4239 u86 86) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4370,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z811,(R (R (R Z5495 u91 91) u114 114) u117 117),Z811,Z811⟩,⟨(R (R Z1920 u102 102) u117 117),Z6947,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,Z3318⟩,⟨⟨(R u38 Z267 38),Z4654,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1070 u86 86),Z5781,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2164,(R Z7248 u28 28),Z2164,Z2164⟩,Z3527⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5069 u84 84) u86 86) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z6743,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2487,(R Z7523 u28 28),Z2487,Z2487⟩,Z3756⟩,⟨⟨Z653,(R Z5250 u86 86),Z653,Z653⟩,⟨(R u38 Z1725 38),(R Z6835 u44 44),(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R Z2848 u56 56),(R (R Z7752 u28 28) u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4082⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4443,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z864,Z5596,Z864,Z864⟩,⟨(R u7 Z1987 7),(R Z6990 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3357⟩,⟨⟨(R u7 Z317 7),(R Z4716 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),(R Z5823 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2213 u44 44),(R Z7322 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3574⟩,⟨⟨Z506,(R Z5119 u84 84),Z506,Z506⟩,⟨Z1554,Z6773,Z1554,Z1554⟩,⟨(R u121 Z2548 121),Z7581,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3799⟩,⟨⟨Z705,(R Z5285 u86 86),Z705,Z705⟩,⟨Z1787,Z6860,Z1787,Z1787⟩,⟨(R u57 Z2940 57),(R Z7821 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4143 u84 84)⟩⟩,⟨⟨⟨Z87,(R Z4500 u117 117),Z87,Z87⟩,⟨Z932,(R Z5648 u117 117),Z932,Z932⟩,⟨(R u71 Z2023 71),Z7084,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3422⟩,⟨⟨Z334,(R (R Z4957 u91 91) u107 107),Z334,Z334⟩,⟨Z1177,Z6047,Z1177,Z1177⟩,⟨(R Z2319 u46 46),Z7420,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3645⟩,⟨⟨(R u76 Z584 76),(R (R Z5163 u84 84) u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1614,Z6793,Z1614,Z1614⟩,⟨Z2635,Z7613,Z2635,Z2635⟩,Z3841⟩,⟨⟨(R u71 Z742 71),(R Z5433 u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1825,Z6886,Z1825,Z1825⟩,Z3018,(R (R Z4196 u86 86) u91 91)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4600 u107 107) u114 114),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z980,(R Z5696 u114 114),Z980,Z980⟩,⟨(R u57 Z2089 57),(R Z7156 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3470⟩,⟨⟨(R u71 Z366 71),(R Z5027 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z6719,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R Z2427 u63 63),(R Z7497 u44 44),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3696⟩,⟨⟨Z620,(R (R (R Z5213 u86 86) u91 91) u107 107),Z620,Z620⟩,⟨(R u1 Z1675 1),Z6813,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2669,Z7675,Z2669,Z2669⟩,Z3878⟩,⟨⟨Z787,(R Z5471 u91 91),Z787,Z787⟩,⟨Z1859,Z6903,Z1859,Z1859⟩,(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z4318 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4334 u91 91) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z795 76),(R (R (R Z5477 u91 91) u107 107) u117 117),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1868 u116 116),Z6920,(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4625 u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z991 u28 28),(R Z5759 u107 107),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R u57 Z2102 57),Z7174,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3500⟩,⟨⟨Z386,(R Z5045 u114 114),Z386,Z386⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z6727 u44 44),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u127 Z2437 127),Z7505,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3713⟩,⟨⟨Z631,(R (R Z5220 u86 86) u91 91),Z631,Z631⟩,⟨(R u65 Z1698 65),Z6818,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2680,(R Z7723 u44 44),Z2680,Z2680⟩,Z3923⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4400 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z827 1),(R Z5523 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u38 Z1928 38),(R Z6955 u44 44),(R u38 Z1928 38),(R u38 Z1928 38)⟩,Z3324⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4676 u114 114),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1079,(R Z5794 u107 107),Z1079,Z1079⟩,⟨(R Z2186 u122 122),Z7275,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3545⟩,⟨⟨(R u26 Z450 26),(R (R Z5094 u84 84) u91 91),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R Z1472 u30 30),Z6751,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z7528 u28 28),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3762⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5256 u86 86),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1760 u102 102),(R (R Z6844 u28 28) u44 44),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u120 Z2858 120),Z7769,(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R Z4108 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4474,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 Z879 26),(R Z5617 u107 107),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u7 Z1996 7),(R Z7025 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3376⟩,⟨⟨(R u71 Z322 71),(R (R Z4912 u84 84) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),(R Z5833 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u76 Z2283 76),Z7337,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3609⟩,⟨⟨Z519,(R (R Z5132 u84 84) u114 114),Z519,Z519⟩,⟨Z1574,Z6781,Z1574,Z1574⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7589 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3809⟩,⟨⟨(R u7 Z716 7),(R (R Z5292 u86 86) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1803,Z6866,Z1803,Z1803⟩,⟨(R u57 Z2945 57),(R Z7842 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4158 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4563,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z943,Z5670,Z943,Z943⟩,⟨(R Z2055 u56 56),Z7101,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3430⟩,⟨⟨(R u7 Z339 7),(R Z4982 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1194,Z6299,Z1194,Z1194⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7446 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3658⟩,⟨⟨(R u76 Z589 76),(R (R Z5172 u84 84) u114 114),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1638,Z6799,Z1638,Z1638⟩,⟨Z2656,Z7622,Z2656,Z2656⟩,Z3861⟩,⟨⟨(R u71 Z751 71),(R Z5446 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1837,(R Z6891 u28 28),Z1837,Z1837⟩,(R u57 Z3033 57),(R Z4223 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4342 u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z799,(R (R Z5484 u91 91) u117 117),Z799,Z799⟩,⟨(R u38 Z1874 38),Z6926,(R u38 Z1874 38),(R u38 Z1874 38)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4630,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1025,Z5766,Z1025,Z1025⟩,⟨(R Z2131 u107 107),Z7203,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3506⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5058 u84 84) u86 86) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z6733,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2454,Z7509,Z2454,Z2454⟩,Z3719⟩,⟨⟨Z644,(R Z5237 u86 86),Z644,Z644⟩,⟨(R u65 Z1704 65),Z6824,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2689 u56 56),(R Z7742 u28 28),(R Z2689 u56 56),(R Z2689 u56 56)⟩,(R Z4050 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4414,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z847 65),(R (R Z5573 u114 114) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R u38 Z1948 38) u46 46) u54 54),Z6965,(R (R (R u38 Z1948 38) u46 46) u54 54),(R (R (R u38 Z1948 38) u46 46) u54 54)⟩,Z3333⟩,⟨⟨(R u7 Z304 7),(R Z4686 u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5802 u107 107) u114 114),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2202,Z7299,Z2202,Z2202⟩,Z3563⟩,⟨⟨(R Z462 u12 12),(R (R Z5100 u84 84) u91 91),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1490,(R Z6760 u44 44),Z1490,Z1490⟩,⟨(R u57 Z2509 57),(R Z7537 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3776⟩,⟨⟨Z680,(R (R Z5273 u86 86) u117 117),Z680,Z680⟩,⟨(R (R Z1764 u102 102) u114 114),Z6849,(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨(R u120 (R u118 Z2907 118) 120),Z7798,(R u120 (R u118 Z2907 118) 120),(R u120 (R u118 Z2907 118) 120)⟩,(R (R Z4124 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4489 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114),(R Z5626 u114 114),(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114),(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114)⟩,⟨(R u71 Z2012 71),Z7060,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3386⟩,⟨⟨(R u71 Z327 71),(R Z4919 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1165 71),(R Z5848 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u76 Z2287 76),Z7405,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3614⟩,⟨⟨(R u76 Z577 76),(R Z5150 u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u127 Z1583 127),Z6785,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2619,(R (R Z7593 u28 28) u44 44),Z2619,Z2619⟩,Z3824⟩,⟨⟨(R u7 Z723 7),(R (R Z5301 u86 86) u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1816 u107 107),(R Z6874 u44 44),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u121 Z2955 121),(R (R Z4167 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4570,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5676 u107 107) u117 117),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u120 Z2073 120),(R Z7124 u44 44),(R u120 Z2073 120),(R u120 Z2073 120)⟩,Z3446⟩,⟨⟨(R u7 Z343 7),(R Z4998 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1207 u56 56),(R Z6435 u44 44),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2401,(R Z7470 u44 44),Z2401,Z2401⟩,Z3674⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5179 u84 84) u114 114) u117 117),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1655 u94 94) u128 128),Z6806,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2660 u116 116),(R Z7633 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3866⟩,⟨⟨Z774,(R (R Z5450 u91 91) u117 117),Z774,Z774⟩,⟨Z1846,Z6895,Z1846,Z1846⟩,(R u127 (R u121 Z3055 121) 127),(R Z4228 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4356 u91 91) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u76 Z803 76),(R (R Z5490 u91 91) u117 117),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1897,Z6939,Z1897,Z1897⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨Z247,Z4644,Z247,Z247⟩,⟨Z1046,(R (R Z5775 u114 114) u117 117),Z1046,Z1046⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7224,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3519⟩,⟨⟨(R u65 Z427 65),(R (R Z5066 u84 84) u86 86),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1365 u28 28),(R Z6738 u28 28),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2479 u44 44) u64 64),Z7515,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3738⟩,⟨⟨Z650,(R (R Z5243 u86 86) u117 117),Z650,Z650⟩,⟨(R u38 Z1718 38),Z6832,(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R Z2740 u54 54),(R Z7749 u28 28),(R Z2740 u54 54),(R Z2740 u54 54)⟩,(R Z4064 u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4430,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z854 65),Z5588,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1981 7),(R Z6980 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3352⟩,⟨⟨(R u7 Z310 7),(R Z4696 u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1135 7),(R (R Z5812 u107 107) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2209,Z7308,Z2209,Z2209⟩,Z3569⟩,⟨⟨(R u76 Z481 76),(R Z5113 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6767,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u57 Z2524 57),(R Z7559 u116 116),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3783⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5280 u86 86) u107 107),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1773,Z6857,Z1773,Z1773⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),(R Z7810 u116 116),(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩,(R Z4134 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4494,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114),(R (R Z5639 u114 114) u117 117),(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114),(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114)⟩,⟨(R u71 Z2019 71),Z7074,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3413⟩,⟨⟨(R u71 Z331 71),(R Z4932 u86 86),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1172 71),Z5963,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2310,Z7417,Z2310,Z2310⟩,Z3620⟩,⟨⟨(R u76 Z581 76),(R (R Z5157 u84 84) u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u127 Z1595 127),(R Z6789 u44 44),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2629,Z7599,Z2629,Z2629⟩,Z3835⟩,⟨⟨(R u71 Z736 71),(R (R Z5425 u91 91) u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1821,Z6882,Z1821,Z1821⟩,(R u121 Z2962 121),(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨⟨Z164,(R Z4592 u107 107),Z164,Z164⟩,⟨Z974,Z5691,Z974,Z974⟩,⟨(R Z2078 u102 102),Z7153,(R Z2078 u102 102),(R Z2078 u102 102)⟩,Z3458⟩,⟨⟨(R u71 Z363 71),(R (R Z5023 u107 107) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1235,Z6716,Z1235,Z1235⟩,⟨Z2412,Z7490,Z2412,Z2412⟩,Z3689⟩,⟨⟨(R u76 Z597 76),(R (R Z5188 u84 84) u117 117),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1659,Z6810,Z1659,Z1659⟩,⟨(R Z2664 u116 116),(R (R Z7648 u28 28) u44 44),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3875⟩,⟨⟨Z782,(R (R Z5467 u91 91) u114 114),Z782,Z782⟩,⟨Z1853,(R Z6899 u116 116),Z1853,Z1853⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4248 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4374,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z814 1),(R (R Z5497 u91 91) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z6949 u28 28),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,Z3319⟩,⟨⟨Z268,(R Z4659 u117 117),Z268,Z268⟩,⟨(R (R Z1072 u86 86) u117 117),(R Z5784 u117 117),(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,⟨Z2171,(R Z7250 u28 28),Z2171,Z2171⟩,Z3530⟩,⟨⟨Z436,(R (R Z5071 u84 84) u86 86),Z436,Z436⟩,⟨Z1447,(R Z6744 u44 44),Z1447,Z1447⟩,⟨Z2489,(R Z7524 u28 28),Z2489,Z2489⟩,Z3757⟩,⟨⟨Z654,(R Z5251 u86 86),Z654,Z654⟩,⟨Z1726,(R Z6837 u116 116),Z1726,Z1726⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z7753 u28 28),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩,(R Z4086 u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4450,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u26 Z869 26),(R Z5611 u114 114),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R u7 Z1990 7),Z7009,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3359⟩,⟨⟨(R u71 Z318 71),(R (R Z4904 u84 84) u86 86),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),(R (R Z5824 u114 114) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2279,Z7326,Z2279,Z2279⟩,Z3575⟩,⟨⟨Z509,(R (R Z5121 u84 84) u114 114),Z509,Z509⟩,⟨Z1555,Z6774,Z1555,Z1555⟩,⟨(R (R Z2556 u114 114) u117 117),Z7582,(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,Z3801⟩,⟨⟨(R u7 Z707 7),(R (R Z5286 u86 86) u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1788,(R Z6861 u116 116),Z1788,Z1788⟩,⟨(R u57 Z2941 57),Z7822,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4144 u84 84)⟩⟩,⟨⟨⟨Z88,Z4506,Z88,Z88⟩,⟨Z935,(R Z5663 u107 107),Z935,Z935⟩,⟨Z2030,Z7089,Z2030,Z2030⟩,Z3424⟩,⟨⟨(R u7 Z335 7),(R (R Z4960 u91 91) u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1182,Z6119,Z1182,Z1182⟩,⟨(R Z2320 u46 46),(R Z7421 u116 116),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3647⟩,⟨⟨(R u76 Z585 76),(R (R Z5166 u84 84) u114 114),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6794,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2638,(R Z7614 u44 44),Z2638,Z2638⟩,Z3854⟩,⟨⟨(R u71 Z745 71),(R Z5435 u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1828,Z6887,Z1828,Z1828⟩,(R u57 Z3020 57),(R Z4199 u86 86)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4602 u107 107),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z982,Z5700,Z982,Z982⟩,⟨(R u57 Z2091 57),(R Z7163 u44 44),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3471⟩,⟨⟨(R u71 Z367 71),(R Z5032 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1248 57),Z6720,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2429,(R Z7499 u116 116),Z2429,Z2429⟩,Z3707⟩,⟨⟨Z621,(R (R Z5214 u86 86) u91 91),Z621,Z621⟩,⟨(R u65 Z1689 65),(R Z6814 u44 44),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2670,(R Z7676 u116 116),Z2670,Z2670⟩,Z3879⟩,⟨⟨Z788,(R (R Z5473 u91 91) u107 107),Z788,Z788⟩,⟨Z1862,Z6905,Z1862,Z1862⟩,(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z4321 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26777 ok26777)
