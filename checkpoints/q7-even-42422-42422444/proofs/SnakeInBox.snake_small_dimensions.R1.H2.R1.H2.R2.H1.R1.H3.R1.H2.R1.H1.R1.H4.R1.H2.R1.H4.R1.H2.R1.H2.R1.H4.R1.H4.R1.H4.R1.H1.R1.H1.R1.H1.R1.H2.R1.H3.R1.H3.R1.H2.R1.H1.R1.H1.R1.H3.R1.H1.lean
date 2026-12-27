import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s37985 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211631) (lf 90117) (lf 90117)) (node (lf 11476967587) (lf 116559775957036) (lf 11476967587) (lf 11476967587)) (node (lf 12027628456416746422278) (lf 1103489670777962516) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 13282196222757367775272) (lf 8781532959386884407304) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 79791760605869319544422404) (lf 12214919222) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 837765199679471754) (lf 125358016593996) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1695823) (lf 16845635688) (lf 1695823) (lf 1695823)) (node (lf 9224480056518695862450) (lf 828753600833699860) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805715085) (lf 136348770959424) (lf 10805715085) (lf 10805715085)) (node (lf 12550824099) (lf 1035937872303685696) (lf 12550824099) (lf 12550824099)) (node (lf 2040021) (lf 138001460625470) (lf 2040021) (lf 2040021)) (node (lf 3547567) (lf 108864000491590) (lf 3547567) (lf 3547567))) (node (node (lf 10268893321) (lf 9150593950447406153752) (lf 10268893321) (lf 10268893321)) (node (lf 4228341807) (lf 137999447818248) (lf 4228341807) (lf 4228341807)) (node (lf 15101321377) (lf 7010456377123196321800) (lf 15101321377) (lf 15101321377)) (node (lf 3440955) (lf 108864000032838) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (node (lf 94569074278532) (lf 981879283881033772) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729259986953) (lf 1130512368188047382) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693645) (lf 6272559594774731063308) (lf 7315693645) (lf 7315693645))) (node (node (lf 1663115) (lf 14228185172) (lf 1663115) (lf 1663115)) (node (lf 103915460059277) (lf 126458870415456) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040845519) (lf 1103512761596231716) (lf 16040845519) (lf 16040845519)) (node (lf 16712130743) (lf 101165808402454) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403111059) (lf 1117004867103031372) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091735) (lf 9150503904843137646664) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711950489) (lf 134703462809670) (lf 16711950489) (lf 16711950489)) (node (lf 3293455) (lf 1071978767843180638) (lf 3293455) (lf 3293455))) (node (node (lf 6107389979) (lf 868392) (lf 6107389979) (lf 6107389979)) (node (lf 1597507) (lf 1103492968507588616) (lf 1597507) (lf 1597507)) (node (lf 59930430971973) (lf 87970057879560) (lf 59930430971973) (lf 59930430971973)) (lf 3260743))) (node (node (node (lf 1409392645) (lf 774702708119928856) (lf 1409392645) (lf 1409392645)) (node (lf 127005875364007) (lf 12214681654) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291179273090748661770) (lf 1103489671180615706) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040960177) (lf 855771899526365196) (lf 16040960177) (lf 16040960177))) (node (node (lf 139275) (lf 16643981323) (lf 139275) (lf 139275)) (node (lf 4228259887) (lf 837769593363054646) (lf 4228259887) (lf 4228259887)) (node (lf 1794259) (lf 1130507971483648042) (lf 1794259) (lf 1794259)) (node (lf 2056381) (lf 909815095994433562) (lf 2056381) (lf 2056381))) (node (node (lf 116558232961156) (lf 900803493189976088) (lf 116558232961156) (lf 116558232961156)) (node (lf 16644513974) (lf 1117004865827848268) (lf 16644513974) (lf 16644513974)) (node (lf 120410684874907) (lf 5682227753418909384712) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375389) (lf 792724800862027814) (lf 3375389) (lf 3375389))) (node (node (lf 1302559) (lf 125351036977192) (lf 1302559) (lf 1302559)) (node (lf 8338874188302428700867) (lf 134700912967692) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 7453232278088559411208) (lf 1892455) (lf 1892455)) (lf 3424597))) (node (node (node (lf 73735) (lf 125353654517800) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 15033172032) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 12349341813) (lf 42336231399437) (lf 42336231399437)) (node (lf 13651122103079349665842) (lf 7453178241490100633620) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1695883) (lf 981886982677020730) (lf 1695883) (lf 1695883)) (node (lf 16040452263) (lf 981886979388473402) (lf 16040452263) (lf 16040452263)) (node (lf 1827027) (lf 104465953628222) (lf 1827027) (lf 1827027)) (node (lf 210014640652382) (lf 999889287967916068) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 12282159251) (lf 10201415704) (lf 12282159251) (lf 12282159251)) (node (lf 105015911211163) (lf 16845635701) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034719) (lf 666607517010395144) (lf 53332690034719) (lf 53332690034719)) (node (lf 3195179) (lf 7453340383171314171946) (lf 3195179) (lf 3195179))) (node (node (lf 14966841503) (lf 1026937269984591912) (lf 14966841503) (lf 14966841503)) (node (lf 125907840344261) (lf 137998105182220) (lf 125907840344261) (lf 125907840344261)) (node (lf 1071983720075411622) (lf 882806691161735176) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3539297)))) (node (node (node (node (lf 155659) (lf 3482023) (lf 155659) (lf 155659)) (node (lf 12013854883) (lf 126455380754476) (lf 12013854883) (lf 12013854883)) (node (lf 113812943986883) (lf 137998642053140) (lf 113812943986883) (lf 113812943986883)) (node (lf 61030076801099) (lf 891787499989942280) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 7379382255801213173892) (lf 12482723851) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926672416811) (lf 119860995244116) (lf 59926672416811) (lf 59926672416811)) (node (lf 7449747535) (lf 134702523777060) (lf 7449747535) (lf 7449747535)) (node (lf 2040053) (lf 101165002719252) (lf 2040053) (lf 2040053))) (node (node (lf 11879587985) (lf 1026930675263766600) (lf 11879587985) (lf 11879587985)) (node (lf 34638307680295) (lf 1117004865827602496) (lf 34638307680295) (lf 34638307680295)) (node (lf 1843353) (lf 1130534361105285182) (lf 1843353) (lf 1843353)) (node (lf 3227913) (lf 12349341800) (lf 3227913) (lf 3227913))) (node (node (lf 101715094446217) (lf 819749693805658152) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015911309487) (lf 1130494775062216712) (lf 105015911309487) (lf 105015911309487)) (node (lf 1859683) (lf 693629114774667272) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 12348883024) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 3441021) (lf 1204363) (lf 1204363)) (node (lf 1026915284114751620) (lf 9150611975841031946284) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874249) (lf 1130525562327777302) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941709) (lf 7231790286609372577804) (lf 1941709) (lf 1941709))) (node (node (lf 5167489029) (lf 15033491552) (lf 5167489029) (lf 5167489029)) (node (lf 103915728511117) (lf 15301689444) (lf 103915728511117) (lf 103915728511117)) (node (lf 101553310987325458780586000) (lf 138001058676774) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2039929) (lf 855785094336987158) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 1117009265149542484) (lf 14161240211) (lf 14161240211)) (node (lf 100617327796375) (lf 8486529204579442917448) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909905947) (lf 138002265931850) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227927) (lf 8781397866791225835556) (lf 3227927) (lf 3227927))) (node (node (lf 120409073901723) (lf 918834384642424872) (lf 120409073901723) (lf 120409073901723)) (node (lf 5570617411) (lf 1103503963624030216) (lf 5570617411) (lf 5570617411)) (node (lf 107598678076773038304280644) (lf 828752500516749320) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3195211))) (node (node (node (lf 4630814725) (lf 94567328481320) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981531652230) (lf 112162668904506) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410416455883) (lf 1130514567479771162) (lf 120410416455883) (lf 120410416455883)) (node (lf 15973843120) (lf 6493992581253686394892) (lf 15973843120) (lf 15973843120))) (node (node (lf 385035) (lf 100064886784054) (lf 385035) (lf 385035)) (node (lf 7449468971) (lf 1026920777310011446) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 1130514568553513002) (lf 14698569875) (lf 14698569875)) (node (lf 2105533) (lf 7010528444612839030810) (lf 2105533) (lf 2105533))) (node (node (lf 30238650343447) (lf 1035911484024356888) (lf 30238650343447) (lf 30238650343447)) (node (lf 16644513944) (lf 1008922871877861460) (lf 16644513944) (lf 16644513944)) (node (lf 9224362949183415074970) (lf 7305541231908302716936) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3490077) (lf 909828290939273254) (lf 3490077) (lf 3490077))) (node (node (lf 4228112407) (lf 918844280247222312) (lf 4228112407) (lf 4228112407)) (node (lf 55530505183301) (lf 1103473177566429196) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029808136231) (lf 7010528434717234380808) (lf 61029808136231) (lf 61029808136231)) (lf 3391835))) (node (node (node (lf 1122439) (lf 136348502523944) (lf 1122439) (lf 1122439)) (node (lf 58827831894059) (lf 16643981376) (lf 58827831894059) (lf 58827831894059)) (node (lf 12249124497688531386436) (lf 134702926397502) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2007251) (lf 765699907515662356) (lf 2007251) (lf 2007251))) (node (node (lf 1433759) (lf 102261695397899) (lf 1433759) (lf 1433759)) (node (lf 35737416605737) (lf 1116994970222854202) (lf 35737416605737) (lf 35737416605737)) (node (lf 2023647) (lf 138001864130628) (lf 2023647) (lf 2023647)) (node (lf 2105593) (lf 101166211137574) (lf 2105593) (lf 2105593))) (node (node (lf 13745439023113) (lf 7527091320773662916632) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227824150619963546) (lf 138001997799494) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12913153249393756454942) (lf 720658412878348296) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3391789) (lf 891817192172601406) (lf 3391789) (lf 3391789))) (node (node (lf 1008894837821472912) (lf 1035951066443415592) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 125908377247941) (lf 137998105378828) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500755045) (lf 999900281473581064) (lf 66527500755045) (lf 66527500755045)) (lf 3506533)))) (node (node (node (node (lf 548883) (lf 3375481) (lf 548883) (lf 548883)) (node (lf 8338730055520019054755) (lf 819749697295401004) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503843527) (lf 1130493676490096662) (lf 15503843527) (lf 15503843527)) (node (lf 13355938164705535475754) (lf 74773770665992) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1138699) (lf 1138752) (lf 1138699) (lf 1138699)) (node (lf 59926403915789) (lf 14227947604) (lf 59926403915789) (lf 59926403915789)) (node (lf 6375989319) (lf 1103492970386636836) (lf 6375989319) (lf 6375989319)) (node (lf 991351) (lf 891794095449096212) (lf 991351) (lf 991351))) (node (node (lf 1812111379) (lf 109960491778120) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578662) (lf 1117015860944044096) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101239497) (lf 1130525565414785092) (lf 15101239497) (lf 15101239497)) (node (lf 3178765) (lf 104464342908990) (lf 3178765) (lf 3178765))) (node (node (lf 10805780617) (lf 12482723880) (lf 10805780617) (lf 10805780617)) (node (lf 105015844192414) (lf 134702523547656) (lf 105015844192414) (lf 105015844192414)) (node (lf 7181459491) (lf 765699906710355976) (lf 7181459491) (lf 7181459491)) (node (lf 3506497) (lf 891820485338775620) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597587) (lf 3359103) (lf 1597587) (lf 1597587)) (node (lf 56628540153895) (lf 12214337590) (lf 56628540153895) (lf 56628540153895)) (node (lf 13490495625) (lf 1103472078994309146) (lf 13490495625) (lf 13490495625)) (node (lf 15906480301) (lf 8191020978444014092300) (lf 15906480301) (lf 15906480301))) (node (node (lf 112709673787525) (lf 15301640203) (lf 112709673787525) (lf 112709673787525)) (node (lf 8707709976289488486564) (lf 16643981418) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396644407632368042000) (lf 1130514568285077542) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17249018041) (lf 82470352060438) (lf 17249018041) (lf 17249018041))) (node (node (lf 5704425491) (lf 123152416636939) (lf 5704425491) (lf 5704425491)) (node (lf 7010591510958326464662) (lf 1117002666804592712) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558297154224275482) (lf 138003608223824) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3408153) (lf 7305703376888051138596) (lf 3408153) (lf 3408153))) (node (node (lf 981886983952621706) (lf 1116992771199516712) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 13624713411) (lf 1130534357481406472) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304034852) (lf 8191093033839028895752) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3457357))) (node (node (node (lf 13221568645) (lf 100059182333963) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241189) (lf 125356808634426) (lf 57727112241189) (lf 57727112241189)) (node (lf 981897982156300426) (lf 1130534358689366042) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 974965) (lf 909828289194442764) (lf 974965) (lf 974965))) (node (node (lf 81605370723245044590002182) (lf 1035927979182309430) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 8265042165009354391606) (lf 11879702699) (lf 11879702699)) (node (lf 12544308434414017740820) (lf 138000118644778) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1941725) (lf 101165405372442) (lf 1941725) (lf 1941725))) (node (node (lf 10256632915856606773254) (lf 10201071640) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 32439015923739) (lf 1117009263874359380) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853197) (lf 720657313366704136) (lf 14832853197) (lf 14832853197)) (node (lf 3309861) (lf 1071957877524906022) (lf 3309861) (lf 3309861))) (node (node (lf 10805829783) (lf 1035937872303685672) (lf 10805829783) (lf 10805829783)) (node (lf 97926090784102505085681668) (lf 1103486371706159116) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143526567) (lf 765686708812726280) (lf 131407143526567) (lf 131407143526567)) (lf 3539291))) (node (node (node (lf 1122313) (lf 11543085067) (lf 1122313) (lf 1122313)) (node (lf 90068884532267570048622602) (lf 123158724870216) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121509793849485) (lf 138001998151750) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023635) (lf 882793497827508244) (lf 2023635) (lf 2023635))) (node (node (lf 1187857) (lf 109960491499584) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 8412634134196832010298) (lf 11879702701) (lf 11879702701)) (node (lf 2023575) (lf 16845832272) (lf 2023575) (lf 2023575)) (node (lf 3195139) (lf 1071947981517602854) (lf 3195139) (lf 3195139))) (node (node (lf 88520954929301) (lf 837753100688637976) (lf 88520954929301) (lf 88520954929301)) (node (lf 12685099180) (lf 1103458883646619656) (lf 12685099180) (lf 12685099180)) (node (lf 14967070927) (lf 7305586267904576503816) (lf 14967070927) (lf 14967070927)) (node (lf 3244337) (lf 1071961177267748926) (lf 3244337) (lf 3244337))) (node (node (lf 123156108083344) (lf 126450951569448) (lf 123156108083344) (lf 123156108083344)) (node (lf 8412670172896167502018) (lf 87970863292436) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66527500754985) (lf 7453340364479616499720) (lf 66527500754985) (lf 66527500754985)) (lf 3309929)))) (node (node (node (node (lf 1138821) (lf 3473785) (lf 1138821) (lf 1138821)) (node (lf 10773096719422698307588) (lf 8412634126500250615852) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 57729259987013) (lf 134702523662358) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941613) (lf 5682263784414951669772) (lf 1941613) (lf 1941613))) (node (node (lf 614411) (lf 13690830855) (lf 614411) (lf 614411)) (node (lf 103915728511147) (lf 126458467762266) (lf 103915728511147) (lf 103915728511147)) (node (lf 14966972619) (lf 1103503965503078436) (lf 14966972619) (lf 14966972619)) (node (lf 974903) (lf 81370840432660) (lf 974903) (lf 974903))) (node (node (lf 10134659219) (lf 1026932871938015243) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091763) (lf 126450951569472) (lf 105015777091763) (lf 105015777091763)) (node (lf 14295834777) (lf 1130514570432561222) (lf 14295834777) (lf 14295834777)) (node (lf 3162383) (lf 108862389420102) (lf 3162383) (lf 3162383))) (node (node (lf 1269787) (lf 14630469672) (lf 1269787) (lf 1269787)) (node (lf 175926223028272) (lf 1103489669972656136) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007363) (lf 882793497022201864) (lf 15504007363) (lf 15504007363)) (node (lf 3195205) (lf 8781560015069509140550) (lf 3195205) (lf 3195205)))) (node (node (node (lf 872488965) (lf 3473791) (lf 872488965) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 119858981978166) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 58829979623499) (lf 1130500273828397082) (lf 58829979623499) (lf 58829979623499)) (node (lf 13503516619794991923246) (lf 747685508469276684) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 918813498284261508) (lf 1106026) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8707709976289488437388) (lf 8043618185729653817398) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1745107) (lf 1130534359494672422) (lf 1745107) (lf 1745107)) (node (lf 25502318700) (lf 792721505682587674) (lf 25502318700) (lf 25502318700))) (node (node (lf 83572884127876) (lf 126453166194790) (lf 83572884127876) (lf 83572884127876)) (node (lf 9076653869361651826838) (lf 1008918473831350348) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733373595) (lf 138003608305758) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195163) (lf 891802893152731172) (lf 3195163) (lf 3195163))) (node (node (lf 19059130388) (lf 1026922976333217832) (lf 19059130388) (lf 19059130388)) (node (lf 14161600707) (lf 1103464381473275916) (lf 14161600707) (lf 14161600707)) (node (lf 1099008066820260004) (lf 6494001586253917896712) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3244369))) (node (node (node (lf 11074183301) (lf 109960223064104) (lf 11074183301) (lf 11074183301)) (node (lf 26940786647049) (lf 13422362688) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388921925) (lf 137999850668070) (lf 44535388921925) (lf 44535388921925)) (node (lf 974899) (lf 5682272796012252938260) (lf 974899) (lf 974899))) (node (node (lf 1433745) (lf 900822189384204346) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 8486484158687564480566) (lf 11745452199) (lf 11745452199)) (node (lf 14832804037) (lf 1130514568956166192) (lf 14832804037) (lf 14832804037)) (node (lf 7986864223) (lf 765702107344224292) (lf 7986864223) (lf 7986864223))) (node (node (lf 100615985504407) (lf 119856968712216) (lf 100615985504407) (lf 100615985504407)) (node (lf 1414162721943142426) (lf 9150621013826612281444) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1008927827197329612) (lf 7010429355525432049672) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3260711) (lf 8781559997477323096102) (lf 3260711) (lf 3260711))) (node (node (lf 12819095707) (lf 1026932871938015272) (lf 12819095707) (lf 12819095707)) (node (lf 117111747289283) (lf 1130512367516958732) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143297191) (lf 7010555456314998652936) (lf 131407143297191) (lf 131407143297191)) (lf 3408225))) (node (node (node (lf 40134926082057) (lf 1035922481624170540) (lf 40134926082057) (lf 40134926082057)) (node (lf 6862972516324592599178) (lf 136352864600136) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1062962225558880396) (lf 16845635664) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056371) (lf 999887088139354132) (lf 2056371) (lf 2056371))) (node (node (lf 3288473609) (lf 119856096297024) (lf 3288473609) (lf 3288473609)) (node (lf 3959873587) (lf 981886980462428218) (lf 3959873587) (lf 3959873587)) (node (lf 14966907031) (lf 138004682702958) (lf 14966907031) (lf 14966907031)) (node (lf 3318163) (lf 855780696961564720) (lf 3318163) (lf 3318163))) (node (node (lf 88520954929289) (lf 8486421091800106762264) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362592311) (lf 1130485978969063432) (lf 4362592311) (lf 4362592311)) (node (lf 193520556818512) (lf 675614717875765256) (lf 193520556818512) (lf 193520556818512)) (node (lf 3424567) (lf 999906881764573252) (lf 3424567) (lf 3424567))) (node (node (lf 2886000675) (lf 102266124582956) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172895966150788) (lf 1130496974890811412) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731139051561) (lf 7305793433487435923464) (lf 57731139051561) (lf 57731139051561)) (lf 3441003))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 119858310889516) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 1103490770289606676) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030211084363) (lf 7453376393276635529224) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 79791760605869320014209030) (lf 12214255627) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1417261) (lf 126457528238156) (lf 1417261) (lf 1417261)) (node (lf 5436465227) (lf 138004682506350) (lf 5436465227) (lf 5436465227)) (node (lf 991349) (lf 855785094202769428) (lf 991349) (lf 991349))) (node (node (lf 11879456909) (lf 918844284475113544) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 109958276907072) (lf 12550824083) (lf 12550824083)) (node (lf 1745049) (lf 1130525565012131902) (lf 1745049) (lf 1745049)) (node (lf 3383707) (lf 111063023747146) (lf 3383707) (lf 3383707))) (node (node (lf 12416393367) (lf 8486529178191163850776) (lf 12416393367) (lf 12416393367)) (node (lf 4228341791) (lf 1103472077786349576) (lf 4228341791) (lf 4228341791)) (node (lf 15101304993) (lf 7231817306008113594376) (lf 15101304993) (lf 15101304993)) (node (lf 3506491) (lf 1071965575314260038) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (node (lf 125355869642914) (lf 1008900881645305900) (lf 125355869642914) (lf 125355869642914)) (node (lf 57729796874309) (lf 1130514567211335702) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693613) (lf 6493920523659648335884) (lf 7315693613) (lf 7315693613))) (node (node (lf 1155085) (lf 14227767307) (lf 1155085) (lf 1155085)) (node (lf 103915728511141) (lf 15033253984) (lf 103915728511141) (lf 103915728511141)) (node (lf 1071978770998051014) (lf 1130534359360454692) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2023655) (lf 87970997403670) (lf 2023655) (lf 2023655))) (node (node (lf 12013723795) (lf 1026937269984591883) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 954873079279550536) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711753881) (lf 138001997692998) (lf 16711753881) (lf 16711753881)) (node (lf 3326223) (lf 6494001601647080685604) (lf 3326223) (lf 3326223))) (node (node (lf 85232590957989897410068490) (lf 16643981352) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4765294659) (lf 1130514566271811592) (lf 4765294659) (lf 4765294659)) (node (lf 59930430971941) (lf 1071944681372106760) (lf 59930430971941) (lf 59930430971941)) (lf 3293511))) (node (node (node (lf 2483134469) (lf 10200743943) (lf 2483134469) (lf 2483134469)) (node (lf 819750800901554310) (lf 136351656640566) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291233317385855918090) (lf 1130511268944838682) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 17248936113) (lf 891800696545394700) (lf 17248936113) (lf 17248936113))) (node (node (lf 253969) (lf 16644137080) (lf 253969) (lf 253969)) (node (lf 7449485359) (lf 9150422830154240180278) (lf 7449485359) (lf 7449485359)) (node (lf 1728707) (lf 1130511270018580522) (lf 1728707) (lf 1728707)) (node (lf 2105589) (lf 87971265839130) (lf 2105589) (lf 2105589))) (node (node (lf 116558434312324) (lf 981868287690604568) (lf 116558434312324) (lf 116558434312324)) (node (lf 136351858475160) (lf 8412697198885266473044) (lf 136351858475160) (lf 136351858475160)) (node (lf 9224371956933029675210) (lf 720652915320127496) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3391773) (lf 855785095410728998) (lf 3391773) (lf 3391773))) (node (node (lf 2080595991) (lf 126450682822696) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 137999447851020) (lf 1613893) (lf 1613893)) (node (lf 61029942616135) (lf 8191102041038283653128) (lf 61029942616135) (lf 61029942616135)) (lf 3490133))) (node (node (node (lf 188423) (lf 126452897726504) (lf 188423) (lf 188423)) (node (lf 58827026571307) (lf 15301640256) (lf 58827026571307) (lf 58827026571307)) (node (lf 59928820162629) (lf 16443179168) (lf 59928820162629) (lf 59928820162629)) (node (lf 2023669) (lf 693635711844433940) (lf 2023669) (lf 2023669))) (node (node (lf 1302663) (lf 1026922978950807610) (lf 1302663) (lf 1302663)) (node (lf 16040583343) (lf 1026922976333267002) (lf 16040583343) (lf 16040583343)) (node (lf 1728711) (lf 134702926594110) (lf 1728711) (lf 1728711)) (node (lf 210014640652350) (lf 90170691747876) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 12282224791) (lf 136349643374616) (lf 12282224791) (lf 12282224791)) (node (lf 102816351084699) (lf 137999716098084) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510338127) (lf 8191020976244990836744) (lf 6510338127) (lf 6510338127)) (node (lf 3244331) (lf 855785096081817648) (lf 3244331) (lf 3244331))) (node (node (lf 8191210140627843104918) (lf 116555346772008) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 112713432342661) (lf 1103503963892465676) (lf 112713432342661) (lf 112713432342661)) (node (lf 1108012517094375590) (lf 891813890416492552) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3391845)))) (node (node (node (node (lf 286731) (lf 3359091) (lf 286731) (lf 286731)) (node (lf 15235080355) (lf 11543593004) (lf 15235080355) (lf 15235080355)) (node (lf 127007486189767) (lf 1130488178931875862) (lf 127007486189767) (lf 127007486189767)) (node (lf 61030076604459) (lf 8781541966586139164680) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 900799099506311300) (lf 12483387450) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 24741897609229) (lf 123159530176596) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 1103489671851704356) (lf 5302214727) (lf 5302214727)) (node (lf 2007269) (lf 1071957876316946452) (lf 2007269) (lf 2007269))) (node (node (lf 792721505079361672) (lf 1035937874786959432) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 34638307581975) (lf 116555346772032) (lf 34638307581975) (lf 34638307581975)) (node (lf 2040009) (lf 1130512371275055172) (lf 2040009) (lf 2040009)) (node (lf 3260681) (lf 130854233047150) (lf 3260681) (lf 3260681))) (node (node (lf 10268876937) (lf 918828887084204072) (lf 10268876937) (lf 10268876937)) (node (lf 105015911309471) (lf 1103475376321282056) (lf 105015911309471) (lf 105015911309471)) (node (lf 6913040483) (lf 8191047997842755108872) (lf 6913040483) (lf 6913040483)) (node (lf 3375425) (lf 122058139566174) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335435) (lf 3473789) (lf 1335435) (lf 1335435)) (node (lf 125355869642884) (lf 1035922479409578028) (lf 125355869642884) (lf 125355869642884)) (node (lf 13490512069) (lf 137998776467478) (lf 13490512069) (lf 13490512069)) (node (lf 1941677) (lf 7305577262904345001996) (lf 1941677) (lf 1941677))) (node (node (lf 5167751181) (lf 15033524320) (lf 5167751181) (lf 5167751181)) (node (lf 103915460010125) (lf 136354743648356) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396576851988690042896) (lf 1130507971215212582) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1693419988264583272) (lf 101165136936982) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 7748434236364146507923) (lf 1026940568519524363) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 1026930673317609544) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909840411) (lf 1130525565817438282) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277079) (lf 6494019616045590200356) (lf 3277079) (lf 3277079))) (node (node (lf 120409073868947) (lf 954863182198259752) (lf 120409073868947) (lf 120409073868947)) (node (lf 5570650179) (lf 1130525561388253192) (lf 5570650179) (lf 5570650179)) (node (lf 107598678076773038304280612) (lf 7010501413119470108680) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3244363))) (node (node (node (lf 9463472261) (lf 1105960) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 116560715481146) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410282221763) (lf 137999044706330) (lf 120410282221763) (lf 120410282221763)) (node (lf 140753462198448) (lf 828753600296828940) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 385031) (lf 900819990092513334) (lf 385031) (lf 385031)) (node (lf 4228243495) (lf 1035927976698970166) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 138000118448170) (lf 1744981) (lf 1744981)) (node (lf 2007277) (lf 765696606027989018) (lf 2007277) (lf 2007277))) (node (node (lf 84022336846697872777953286) (lf 94568200896536) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1531963) (lf 1026937270387376212) (lf 1531963) (lf 1531963)) (node (lf 9224371956382669815962) (lf 7453115184498247565320) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522845) (lf 101166210482214) (lf 3522845) (lf 3522845))) (node (node (lf 6375596055) (lf 954873077803057192) (lf 6375596055) (lf 6375596055)) (node (lf 55531042054213) (lf 1130494775330652172) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798886) (lf 7231889363602151653384) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440987))) (node (node (node (lf 1237127) (lf 136348770959400) (lf 1237127) (lf 1237127)) (node (lf 58827831861283) (lf 112163608428616) (lf 58827831861283) (lf 58827831861283)) (node (lf 12249124496039062568972) (lf 138001461280830) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2007219) (lf 792721505279934484) (lf 2007219) (lf 2007219))) (node (node (lf 1695903) (lf 102263910383674) (lf 1695903) (lf 1695903)) (node (lf 35737416572945) (lf 8043681238323460374586) (lf 35737416572945) (lf 35737416572945)) (node (lf 1826967) (lf 134703731900490) (lf 1826967) (lf 1826967)) (node (lf 2105569) (lf 855775199403425830) (lf 2105569) (lf 2105569))) (node (node (lf 153933305790484) (lf 837753097870065688) (lf 153933305790484) (lf 153933305790484)) (node (lf 9224218816401005428890) (lf 138002266234954) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101321435) (lf 6272568599774962565128) (lf 15101321435) (lf 15101321435)) (node (lf 3522861) (lf 909831590682116158) (lf 3522861) (lf 3522861))) (node (node (lf 123156108132504) (lf 1117015860944044072) (lf 123156108132504) (lf 123156108132504)) (node (lf 117111747289221) (lf 1103512759985618956) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731273498697) (lf 101164197412872) (lf 57731273498697) (lf 57731273498697)) (lf 3539301)))) (node (node (node (node (lf 548899) (lf 3408249) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 7527172396562072010796) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 1130494776001740822) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13355938164705535279146) (lf 999873891047030792) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 106507) (lf 13422878792) (lf 106507) (lf 106507)) (node (lf 11068532859376786292772) (lf 136353669906516) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7449731143) (lf 1130514568150859812) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 891794097059708948) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812127763) (lf 1117002667811340360) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578646) (lf 1035953265466703936) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711950549) (lf 134703328591940) (lf 16711950549) (lf 16711950549)) (node (lf 3195149) (lf 999906880153960516) (lf 3195149) (lf 3195149))) (node (node (lf 12416458905) (lf 524328) (lf 12416458905) (lf 12416458905)) (node (lf 105015844126878) (lf 138001058430984) (lf 105015844126878) (lf 105015844126878)) (node (lf 15504023779) (lf 792721504474628104) (lf 15504023779) (lf 15504023779)) (node (lf 3522881) (lf 107759119499332) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597603) (lf 3383707) (lf 1597603) (lf 1597603)) (node (lf 56628540203047) (lf 109963377180726) (lf 56628540203047) (lf 56628540203047)) (node (lf 110514207752328) (lf 1130493676758532122) (lf 110514207752328) (lf 110514207752328)) (node (lf 1957999) (lf 666609717644263436) (lf 1957999) (lf 1957999))) (node (node (lf 112711552868493) (lf 15301959780) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707655931444491223180) (lf 837769590544482358) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728595) (lf 137999850012710) (lf 1728595) (lf 1728595)) (node (lf 1153058410315284664) (lf 738678310154043418) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5704458261) (lf 1117015862219309152) (lf 5704458261) (lf 5704458261)) (node (lf 9076653869361651925158) (lf 954875278302806092) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558297154224209946) (lf 16442523728) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3424537) (lf 7453277329477995986980) (lf 3424537) (lf 3424537))) (node (node (lf 981886983751221386) (lf 102258876825640) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14161584323) (lf 666609718516678668) (lf 14161584323) (lf 14161584323)) (node (lf 125909316706469) (lf 738665112659066888) (lf 125909316706469) (lf 125909316706469)) (lf 3490125))) (node (node (node (lf 10000375941) (lf 100064886702120) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663433) (lf 126456320278586) (lf 26940786663433) (lf 26940786663433)) (node (lf 981896882577490058) (lf 134701181567012) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 958547) (lf 101164465651724) (lf 958547) (lf 958547))) (node (node (lf 1187979) (lf 100064887128118) (lf 1187979) (lf 1187979)) (node (lf 11879702695) (lf 9150485880549023481910) (lf 11879702695) (lf 11879702695)) (node (lf 1531287650685190164) (lf 1130534359763107882) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 1941693) (lf 7453340374375221149722) (lf 1941693) (lf 1941693))) (node (node (lf 87421443301523) (lf 109961363914776) (lf 87421443301523) (lf 87421443301523)) (node (lf 1414164371814629418) (lf 9150612001129799385178) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101305045) (lf 6124985639985762959368) (lf 15101305045) (lf 15101305045)) (node (lf 3162407) (lf 882796793409601574) (lf 3162407) (lf 3162407))) (node (node (lf 12819112095) (lf 1117002666804314152) (lf 12819112095) (lf 12819112095)) (node (lf 97926681079912863791333380) (lf 1130507969470382092) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 127008828350631) (lf 8191120055436793167880) (lf 127008828350631) (lf 127008828350631)) (lf 3211615))) (node (node (node (lf 22541666230281) (lf 837764098019508268) (lf 22541666230281) (lf 22541666230281)) (node (lf 90068884532267569981440010) (lf 125357748158536) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121509793800333) (lf 134703731703882) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023603) (lf 891800697082265620) (lf 2023603) (lf 2023603))) (node (node (lf 1140957193) (lf 112159514787904) (lf 1140957193) (lf 1140957193)) (node (lf 11879686289) (lf 8265123232001670463546) (lf 11879686289) (lf 11879686289)) (node (lf 14967005383) (lf 134705074077790) (lf 14967005383) (lf 14967005383)) (node (lf 3227907) (lf 101166479573034) (lf 3227907) (lf 3227907))) (node (node (lf 84122774184073) (lf 918817891968090136) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564735) (lf 1130480481410842632) (lf 1564735) (lf 1564735)) (node (lf 14967070879) (lf 7453160220494521352200) (lf 14967070879) (lf 14967070879)) (node (lf 3309873) (lf 891820490707484740) (lf 3309873) (lf 3309873))) (node (node (lf 1335331) (lf 1117019159478976552) (lf 1335331) (lf 1335331)) (node (lf 7822338331541218279556) (lf 134700913033236) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731273269289) (lf 855758701360300040) (lf 57731273269289) (lf 57731273269289)) (lf 3342697)))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 8486421102795223040044) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 40136939708425) (lf 138001058545686) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742821) (lf 720657313635139596) (lf 7315742821) (lf 7315742821))) (node (node (lf 1155211) (lf 13691314252) (lf 1155211) (lf 1155211)) (node (lf 97318390292621) (lf 14630600794) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 1130525563267301412) (lf 16040714443) (lf 16040714443)) (node (lf 7986798647) (lf 7010456384819777716246) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403094675) (lf 1035940073810214988) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 136347495776320) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711852185) (lf 134703462613062) (lf 16711852185) (lf 16711852185)) (node (lf 3211535) (lf 122056528871504) (lf 3211535) (lf 3211535))) (node (node (lf 3959676955) (lf 15033172008) (lf 3959676955) (lf 3959676955)) (node (lf 21475369022) (lf 1130511267736879112) (lf 21475369022) (lf 21475369022)) (node (lf 15504007331) (lf 891800696276959240) (lf 15504007331) (lf 15504007331)) (node (lf 3162439) (lf 108858631127110) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409359877) (lf 3506559) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952419553286) (lf 123157516910646) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 58829979639883) (lf 134702523695130) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911055) (lf 765699906978791436) (lf 16040911055) (lf 16040911055))) (node (node (lf 7527046280383705464964) (lf 868363) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1433647) (lf 8264979114614571089974) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 1130500274902138922) (lf 14698586323) (lf 14698586323)) (node (lf 2105595) (lf 101165808435226) (lf 2105595) (lf 2105595))) (node (node (lf 954846693886673028) (lf 1117019160754192486) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076653868811560468630) (lf 1026932872340865100) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066955) (lf 1130534363252768862) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244315) (lf 1071946878650482724) (lf 3244315) (lf 3244315))) (node (node (lf 19059130380) (lf 102261695397928) (lf 19059130380) (lf 19059130380)) (node (lf 15235342531) (lf 1130485979237498892) (lf 15235342531) (lf 15235342531)) (node (lf 1099004218327990436) (lf 828753600028393480) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3342673))) (node (node (node (lf 13221666949) (lf 109960491499560) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128485) (lf 13690830912) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928820162635) (lf 134701584220202) (lf 59928820162635) (lf 59928820162635)) (node (lf 811091) (lf 720660612706942996) (lf 811091) (lf 811091))) (node (node (lf 1695889) (lf 918836587893719098) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 1026920777712959542) (lf 12819226795) (lf 12819226795)) (node (lf 14832803989) (lf 138000521101360) (lf 14832803989) (lf 14832803989)) (node (lf 7986864191) (lf 792723705108496420) (lf 7986864191) (lf 7986864191))) (node (node (lf 10671562903) (lf 123155503644696) (lf 10671562903) (lf 10671562903)) (node (lf 105016045559979) (lf 1117018059967381604) (lf 105016045559979) (lf 105016045559979)) (node (lf 1826911) (lf 7231790284410349322248) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 1071947978162110502) (lf 3309863) (lf 3309863))) (node (node (lf 14966579355) (lf 1035940071326973992) (lf 14966579355) (lf 14966579355)) (node (lf 125907840311491) (lf 1103492968776024076) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805189808295) (lf 7305703361494888349704) (lf 135805189808295) (lf 135805189808295)) (lf 3440993))) (node (node (node (lf 79790579942186610048679940) (lf 94567328989228) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 783720904639398026) (lf 116561923440716) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1062970472097464460) (lf 134705073881182) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1859795) (lf 87970863185940) (lf 1859795) (lf 1859795))) (node (node (lf 5435957257) (lf 125353654517824) (lf 5435957257) (lf 5435957257)) (node (lf 12550856883) (lf 1026922976736215098) (lf 12550856883) (lf 12550856883)) (node (lf 1108007568218308758) (lf 1103490773108179006) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3350935) (lf 96767761514544) (lf 3350935) (lf 3350935))) (node (node (lf 101715631349911) (lf 918817893981454360) (lf 101715631349911) (lf 101715631349911)) (node (lf 4362592303) (lf 1103466580228128776) (lf 4362592303) (lf 4362592303)) (node (lf 23623114846) (lf 720660611901636616) (lf 23623114846) (lf 23623114846)) (node (lf 3522871) (lf 107764488405060) (lf 3522871) (lf 3522871))) (node (node (lf 3422904355) (lf 11543248940) (lf 3422904355) (lf 3422904355)) (node (lf 8412670172896167501956) (lf 134702523645972) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66527500509225) (lf 7453367386077380771848) (lf 66527500509225) (lf 66527500509225)) (lf 3457387))))) (node (node (node (node (node (lf 286725) (lf 3309935) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 123156845821996) (lf 15235063971) (lf 15235063971)) (node (lf 12027736546106405347334) (lf 1130512368053829652) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61030211084331) (lf 891787498379329544) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 110510650499205) (lf 12214951990) (lf 110510650499205) (lf 110510650499205)) (node (lf 26941055131685) (lf 13691076684) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465223) (lf 1103473179177041956) (lf 5436465223) (lf 5436465223)) (node (lf 958565) (lf 891813891221798932) (lf 958565) (lf 958565))) (node (node (lf 10805715081) (lf 954873081225707592) (lf 10805715081) (lf 10805715081)) (node (lf 837769598262853778) (lf 1117002666804314176) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1843401) (lf 134702925938750) (lf 1843401) (lf 1843401)) (node (lf 3178761) (lf 12349341776) (lf 3178761) (lf 3178761))) (node (node (lf 101715631349909) (lf 9150611964845915668504) (lf 101715631349909) (lf 101715631349909)) (node (lf 4228309039) (lf 1130493675550572552) (lf 4228309039) (lf 4228309039)) (node (lf 17248821409) (lf 7305604282303086018568) (lf 17248821409) (lf 17248821409)) (node (lf 3522875) (lf 111063023091786) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (node (lf 1026915284114751620) (lf 9150593961442522431532) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120437257) (lf 134700241387542) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315497005) (lf 828743704692031500) (lf 7315497005) (lf 7315497005))) (node (node (lf 24740152582149) (lf 14228217940) (lf 24740152582149) (lf 24740152582149)) (node (lf 97318390243469) (lf 136354475212896) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750395977) (lf 1130496976098770982) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577781943) (lf 6493992586751244533782) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 116557293109332) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 9150539933640156676168) (lf 135802102669479) (lf 135802102669479)) (node (lf 1117015867118911640) (lf 1130534361642156102) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3162391) (lf 828753601907441700) (lf 3162391) (lf 3162391))) (node (node (lf 102815008776339) (lf 837769590141796392) (lf 102815008776339) (lf 102815008776339)) (node (lf 5033730115) (lf 134699301863432) (lf 5033730115) (lf 5033730115)) (node (lf 57731139018789) (lf 6125057697579801018376) (lf 57731139018789) (lf 57731139018789)) (lf 3342663))) (node (node (node (lf 4630618117) (lf 10201653272) (lf 4630618117) (lf 4630618117)) (node (lf 1035923583015338118) (lf 12482773050) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291233317385788735498) (lf 1103490770692259866) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17181819116) (lf 909815095054909452) (lf 17181819116) (lf 17181819116))) (node (node (lf 647185) (lf 837769590141796359) (lf 647185) (lf 647185)) (node (lf 3154468903) (lf 918834384642506806) (lf 3154468903) (lf 3154468903)) (node (lf 1728659) (lf 1103490771766001706) (lf 1728659) (lf 1728659)) (node (lf 2105581) (lf 6493992588950267789338) (lf 2105581) (lf 2105581))) (node (node (lf 1237015) (lf 1008889885857480728) (lf 1237015) (lf 1237015)) (node (lf 136351858475160) (lf 9150566961834990714964) (lf 136351858475160) (lf 136351858475160)) (node (lf 9224371956933029675162) (lf 6272523563778688778248) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3440925) (lf 882806693175001126) (lf 3440925) (lf 3440925))) (node (node (lf 4228112411) (lf 7114063912) (lf 4228112411) (lf 4228112411)) (node (lf 46734143692867) (lf 1103472078054785036) (lf 46734143692867) (lf 46734143692867)) (node (lf 61029942616103) (lf 747672311913824264) (lf 61029942616103) (lf 61029942616103)) (lf 3539285))) (node (node (node (lf 319495) (lf 126453166161960) (lf 319495) (lf 319495)) (node (lf 58826892337187) (lf 15435874368) (lf 58826892337187) (lf 58826892337187)) (node (lf 44535388872717) (lf 16845832352) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056437) (lf 738678309751390228) (lf 2056437) (lf 2056437))) (node (node (lf 1433735) (lf 1035930178205564986) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 1035930175722225722) (lf 1450033) (lf 1450033)) (node (lf 1728663) (lf 138001461477438) (lf 1728663) (lf 1728663)) (node (lf 210014640521278) (lf 765703206855852070) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 6715326495144419672198) (lf 6863008534118911098904) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9224227824150620029098) (lf 138000118751274) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510338079) (lf 666607518621007880) (lf 6510338079) (lf 6510338079)) (node (lf 3260715) (lf 101166881767472) (lf 3260715) (lf 3260715))) (node (node (lf 123705863954585) (lf 1035947767908483112) (lf 123705863954585) (lf 123705863954585)) (node (lf 125908377215173) (lf 1130525561656688652) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108016365720617126) (lf 909828288926007304) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3424613)))) (node (node (node (node (lf 548875) (lf 3424627) (lf 548875) (lf 548875)) (node (lf 12013887651) (lf 136350985551916) (lf 12013887651) (lf 12013887651)) (node (lf 15503794375) (lf 134700913049622) (lf 15503794375) (lf 15503794375)) (node (lf 58830516477995) (lf 8191264170624869285896) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 900803497552822404) (lf 1105984) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 26941055082509) (lf 125358553464916) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 1103490771363348516) (lf 6375989323) (lf 6375989323)) (node (lf 2007253) (lf 7305793440084505690132) (lf 2007253) (lf 2007253))) (node (node (lf 1204243) (lf 109960223342664) (lf 1204243) (lf 1204243)) (node (lf 65425170161703) (lf 1035947767908483136) (lf 65425170161703) (lf 65425170161703)) (node (lf 1646745) (lf 134703328395332) (lf 1646745) (lf 1646745)) (node (lf 3293449) (lf 891817190561988670) (lf 3293449) (lf 3293449))) (node (node (lf 12416393365) (lf 94565113888808) (lf 12416393365) (lf 12416393365)) (node (lf 860289795624386718) (lf 1130496974085505032) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7181475939) (lf 738678308946083848) (lf 7181475939) (lf 7181475939)) (node (lf 3408193) (lf 130854232637544) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597579) (lf 3506557) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 1116987273641803820) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 1130534358420930582) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676941) (lf 7453151215494289850380) (lf 15906676941) (lf 15906676941))) (node (node (lf 81000834017446539126980612) (lf 15301640199) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 15435907174) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396644407632502292496) (lf 1130511269750145062) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1693419988264583272) (lf 8191210135125922136086) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1220629) (lf 119853881704459) (lf 1220629) (lf 1220629)) (node (lf 135802505322663) (lf 9150611991234194735176) (lf 135802505322663) (lf 135802505322663)) (node (lf 50033349713947) (lf 138002266128458) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293463) (lf 828759099465662500) (lf 3293463) (lf 3293463))) (node (node (lf 837756402512576650) (lf 981884780365135912) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 6644392003) (lf 134699302060040) (lf 6644392003) (lf 6644392003)) (node (lf 107598678058756990325784612) (lf 7305649318299359805448) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3293515))) (node (node (node (lf 10000343173) (lf 327691) (lf 10000343173) (lf 10000343173)) (node (lf 26940786663461) (lf 119859250413626) (lf 26940786663461) (lf 26940786663461)) (node (lf 8043708269824413548682) (lf 1130525562596212762) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17181819056) (lf 855785093665898508) (lf 17181819056) (lf 17181819056))) (node (node (lf 647199) (lf 918834388870463542) (lf 647199) (lf 647199)) (node (lf 7449468967) (lf 100062672191542) (lf 7449468967) (lf 7449468967)) (node (lf 1531287650685304900) (lf 1130525563669954602) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2007261) (lf 855785094605422618) (lf 2007261) (lf 2007261))) (node (node (lf 10256524826167014998022) (lf 100065759117336) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 34638576115739) (lf 9150611997831264501844) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101305051) (lf 8190984947447971807240) (lf 15101305051) (lf 15101305051)) (node (lf 3195173) (lf 999900283486847014) (lf 3195173) (lf 3195173))) (node (node (lf 6375858207) (lf 981894675969933352) (lf 6375858207) (lf 6375858207)) (node (lf 46734143692805) (lf 1130496974353940492) (lf 46734143692805) (lf 46734143692805)) (node (lf 108203214755541699262988326) (lf 7305676339897124077576) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3473755))) (node (node (node (lf 1368199) (lf 11543085063) (lf 1368199) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 116561655005256) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12249124497688531337228) (lf 134703329050692) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2056439) (lf 101165808386068) (lf 2056439) (lf 2056439))) (node (node (lf 1695919) (lf 1116994971498381370) (lf 1695919) (lf 1695919)) (node (lf 11215841098488869093392) (lf 8412616119798322495546) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 2023623) (lf 138002266783818) (lf 2023623) (lf 2023623)) (node (lf 3162371) (lf 999890387479543846) (lf 3162371) (lf 3162371))) (node (node (lf 153933305790472) (lf 8043618169236979400728) (lf 153933305790472) (lf 153933305790472)) (node (lf 9224227823600260169882) (lf 16845283408) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101321423) (lf 7010438362724686807048) (lf 15101321423) (lf 15101321423)) (node (lf 3178801) (lf 999903583229689918) (lf 3178801) (lf 3178801))) (node (node (lf 123156108132496) (lf 1035953265466703912) (lf 123156108132496) (lf 123156108132496)) (node (lf 125907840311429) (lf 1130534357749841932) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731273498665) (lf 7231979435594699227144) (lf 57731273498665) (lf 57731273498665)) (lf 3408231)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528088969251) (lf 8043699245025388494892) (lf 55528088969251) (lf 55528088969251)) (node (lf 1646665) (lf 1130496975025029142) (lf 1646665) (lf 1646665)) (node (lf 13355929156955920744490) (lf 1071931485487693832) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 221195) (lf 13422362635) (lf 221195) (lf 221195)) (node (lf 11068532859376786243596) (lf 123159932829786) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7449862223) (lf 134701180911652) (lf 7449862223) (lf 7449862223)) (node (lf 8121147447) (lf 909808493958610964) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422773267) (lf 1117002668079775816) (lf 3422773267) (lf 3422773267)) (node (lf 11437512780695877238806) (lf 125351439925312) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101239449) (lf 1130534361507938372) (lf 15101239449) (lf 15101239449)) (node (lf 3244301) (lf 108862389223494) (lf 3244301) (lf 3244301))) (node (node (lf 12416393353) (lf 13422362664) (lf 12416393353) (lf 12416393353)) (node (lf 105015575691422) (lf 855758703843328008) (lf 105015575691422) (lf 105015575691422)) (node (lf 15369789635) (lf 101165808287752) (lf 15369789635) (lf 15369789635)) (node (lf 3547567) (lf 999906876395864132) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 112162400469046) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 1130494776270176282) (lf 1663051) (lf 1663051)) (node (lf 7449960551) (lf 8781316788803793485836) (lf 7449960551) (lf 7449960551))) (node (node (lf 112711552835717) (lf 15435874315) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707709976289488486540) (lf 7379535399074901999670) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107603027) (lf 1130525563401519142) (lf 6107603027) (lf 6107603027)) (node (lf 2056411) (lf 747685509408800794) (lf 2056411) (lf 2056411))) (node (node (lf 5704425477) (lf 125351439925259) (lf 5704425477) (lf 5704425477)) (node (lf 9076653869361651925142) (lf 9150539935839179931724) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558295504352788506) (lf 16845176912) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3490073) (lf 792723701350400036) (lf 3490073) (lf 3490073))) (node (node (lf 8043618172539877081226) (lf 954865381221548072) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15235326147) (lf 1103463281961631756) (lf 15235326147) (lf 15235326147)) (node (lf 130307497435301) (lf 8781388844198808289288) (lf 130307497435301) (lf 130307497435301)) (lf 3178833))) (node (node (node (lf 11074117765) (lf 102263909990440) (lf 11074117765) (lf 11074117765)) (node (lf 57727649128487) (lf 12483117114) (lf 57727649128487) (lf 57727649128487)) (node (lf 981897982089117834) (lf 137999716450340) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 958515) (lf 101164465848332) (lf 958515) (lf 958515))) (node (node (lf 1187975) (lf 1116992772475125814) (lf 1187975) (lf 1187975)) (node (lf 12819243183) (lf 8043699250522946633782) (lf 12819243183) (lf 12819243183)) (node (lf 14295916741) (lf 1130507971886301232) (lf 14295916741) (lf 14295916741)) (node (lf 1810621) (lf 8191210137324945391642) (lf 1810621) (lf 1810621))) (node (node (lf 100615582834835) (lf 112160387203096) (lf 100615582834835) (lf 100615582834835)) (node (lf 1414164371814629402) (lf 8486529217773582450784) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101305037) (lf 6272559592575707807752) (lf 15101305037) (lf 15101305037)) (node (lf 3211559) (lf 7453376409769309945894) (lf 3211559) (lf 3211559))) (node (node (lf 14966595743) (lf 954875276826345512) (lf 14966595743) (lf 14966595743)) (node (lf 112713432342723) (lf 1103489670241091596) (lf 112713432342723) (lf 112713432342723)) (node (lf 135805726941383) (lf 765686710423339016) (lf 135805726941383) (lf 135805726941383)) (lf 3318163))) (node (node (node (lf 40133852274697) (lf 900814492802809900) (lf 40133852274697) (lf 40133852274697)) (node (lf 102816082665643) (lf 126457259802696) (lf 102816082665643) (lf 102816082665643)) (node (lf 1062970472097464516) (lf 138002266587210) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2056419) (lf 909815095591780372) (lf 2056419) (lf 2056419))) (node (node (lf 3288473613) (lf 116557561364544) (lf 3288473613) (lf 3288473613)) (node (lf 97318457409680) (lf 8412697184591615311930) (lf 97318457409680) (lf 97318457409680)) (node (lf 14161600663) (lf 16443179112) (lf 14161600663) (lf 14161600663)) (node (lf 3252619) (lf 93469226631210) (lf 3252619) (lf 3252619))) (node (node (lf 101715094462613) (lf 83569997774872) (lf 101715094462613) (lf 101715094462613)) (node (lf 35738356244535) (lf 1130484879457419272) (lf 35738356244535) (lf 35738356244535)) (node (lf 1008928926708908190) (lf 675614716265152520) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3359031) (lf 909834889216999492) (lf 3359031) (lf 3359031))) (node (node (lf 2617548835) (lf 136347495776296) (lf 2617548835) (lf 2617548835)) (node (lf 8412634141899923931268) (lf 137999447916564) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500738633) (lf 8191210127429340741640) (lf 66527500738633) (lf 66527500738633)) (lf 3359083)))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 918828889097732140) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729796874311) (lf 1130507970141470742) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315742797) (lf 6051198665889813790732) (lf 7315742797) (lf 7315742797))) (node (node (lf 1269899) (lf 13690830859) (lf 1269899) (lf 1269899)) (node (lf 103915460059301) (lf 136354072559706) (lf 103915460059301) (lf 103915460059301)) (node (lf 14966972615) (lf 134701181108260) (lf 14966972615) (lf 14966972615)) (node (lf 16712130791) (lf 8191048005539336503318) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013707411) (lf 112157300195339) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 8412634141893413404744) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711950537) (lf 138001997496390) (lf 16711950537) (lf 16711950537)) (node (lf 3244303) (lf 10738270288) (lf 3244303) (lf 3244303))) (node (node (lf 6107160603) (lf 15301640232) (lf 6107160603) (lf 6107160603)) (node (lf 175926223028272) (lf 1103490769484300296) (lf 175926223028272) (lf 175926223028272)) (node (lf 1035953273856082082) (lf 87970057682952) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3211591) (lf 122052770775120) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483101701) (lf 3539327) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 125356540198966) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979607107) (lf 138001058578458) (lf 58829979607107) (lf 58829979607107)) (node (lf 16040911023) (lf 792721504743063564) (lf 16040911023) (lf 16040911023))) (node (node (lf 918828891648401546) (lf 1138794) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3288719403) (lf 8412553067204515938358) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 134702523826218) (lf 14295916739) (lf 14295916739)) (node (lf 2056429) (lf 855771900465889306) (lf 2056429) (lf 2056429))) (node (node (lf 116558434312338) (lf 136348770959466) (lf 116558434312338) (lf 116558434312338)) (node (lf 136901614297241) (lf 9150611993433217990732) (lf 136901614297241) (lf 136901614297241)) (node (lf 122610245066907) (lf 5460866824533992112136) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277083) (lf 828755801064947750) (lf 3277083) (lf 3277083))) (node (node (lf 156132396138508) (lf 109955995140136) (lf 156132396138508) (lf 156132396138508)) (node (lf 14161633475) (lf 1130488178260787212) (lf 14161633475) (lf 14161633475)) (node (lf 9003074083391570215076) (lf 7010510420318724866056) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375445))) (node (node (node (lf 13221798021) (lf 112159514787880) (lf 13221798021) (lf 13221798021)) (node (lf 57727112224777) (lf 14227767360) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388921869) (lf 138000119103530) (lf 44535388921869) (lf 44535388921869)) (node (lf 811059) (lf 7010456383720266088468) (lf 811059) (lf 811059))) (node (node (lf 1302667) (lf 981886982408585274) (lf 1302667) (lf 1302667)) (node (lf 16040452267) (lf 1035927976967716918) (lf 16040452267) (lf 16040452267)) (node (lf 14295802005) (lf 1130525564072607792) (lf 14295802005) (lf 14295802005)) (node (lf 7986733119) (lf 101166076919844) (lf 7986733119) (lf 7986733119))) (node (node (lf 12282175639) (lf 125354526933016) (lf 12282175639) (lf 12282175639)) (node (lf 103916399648923) (lf 137997837049864) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332690034767) (lf 7305577260705321746440) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326247) (lf 7453277332776530870314) (lf 3326247) (lf 3326247))) (node (node (lf 12819095703) (lf 112157300195368) (lf 12819095703) (lf 12819095703)) (node (lf 125908377182403) (lf 1130514566540247052) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108016365720846534) (lf 792708308187611144) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3490145))) (node (node (node (lf 79791760533807327459983364) (lf 1116987274916986924) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 837765199746654346) (lf 119860458373196) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8707854107422429315212) (lf 138003608764510) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859763) (lf 6493992585651732906004) (lf 1859763) (lf 1859763))) (node (node (lf 5436219409) (lf 126453166161984) (lf 5436219409) (lf 5436219409)) (node (lf 12282388643) (lf 1116994970223198266) (lf 12282388643) (lf 12282388643)) (node (lf 1843413) (lf 1130512370872401982) (lf 1843413) (lf 1843413)) (node (lf 3449251) (lf 104465953980478) (lf 3449251) (lf 3449251))) (node (node (lf 10805780631) (lf 9150503878454858579992) (lf 10805780631) (lf 10805780631)) (node (lf 4362592287) (lf 1130488177992351752) (lf 4362592287) (lf 4362592287)) (node (lf 23623114832) (lf 6125012661583527231496) (lf 23623114832) (lf 23623114832)) (node (lf 3359035) (lf 1071964475802632260) (lf 3359035) (lf 3359035))) (node (node (lf 6644129827) (lf 109962706092076) (lf 6644129827) (lf 6644129827)) (node (lf 1630279) (lf 138001058529300) (lf 1630279) (lf 1630279)) (node (lf 13282196222757368004680) (lf 882780299124572168) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3506539))))) (node (node (node (node (node (lf 548869) (lf 3342703) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 125355869110316) (lf 11476983971) (lf 11476983971)) (node (lf 12027736546106338197510) (lf 1130514567077117972) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 59930564976683) (lf 8191246156226359771144) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 684626317392527492) (lf 12482723847) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26941055131661) (lf 136353133035596) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 1103475378200330276) (lf 6376005711) (lf 6376005711)) (node (lf 958549) (lf 999900282278887444) (lf 958549) (lf 958549))) (node (node (lf 11879456905) (lf 981894679258415176) (lf 11879456905) (lf 11879456905)) (node (lf 1499191) (lf 1026932871938015296) (lf 1499191) (lf 1499191)) (node (lf 2040033) (lf 138001460822078) (lf 2040033) (lf 2040033)) (node (lf 3211529) (lf 122058140024926) (lf 3211529) (lf 3211529))) (node (node (lf 10805780629) (lf 11543085096) (lf 10805780629) (lf 10805780629)) (node (lf 96111964126363120197550110) (lf 1103473177297993736) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1153045214564941984) (lf 7453178234893030866952) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3309887) (lf 111063023288394) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 125355399856260) (lf 1026915280154820652) (lf 125355399856260) (lf 125355399856260)) (node (lf 57729259970569) (lf 137998776270870) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941733) (lf 7010429357724455305228) (lf 1941733) (lf 1941733))) (node (node (lf 5167521805) (lf 14630871130) (lf 5167521805) (lf 5167521805)) (node (lf 130304007577765) (lf 126459138850916) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750363153) (lf 134702523793446) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023607) (lf 828753600967917590) (lf 2023607) (lf 2023607))) (node (node (lf 12013756563) (lf 116555346771979) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841255) (lf 9150566955237920948296) (lf 105015642841255) (lf 105015642841255)) (node (lf 1794139) (lf 134703731048522) (lf 1794139) (lf 1794139)) (node (lf 3211543) (lf 747687705076613156) (lf 3211543) (lf 3211543))) (node (node (lf 120407194820755) (lf 100059853537320) (lf 120407194820755) (lf 120407194820755)) (node (lf 5033746499) (lf 137997836746760) (lf 5033746499) (lf 5033746499)) (node (lf 59930162274341) (lf 6493992579054663139336) (lf 59930162274341) (lf 59930162274341)) (lf 3162443))) (node (node (node (lf 2483200005) (lf 10201686040) (lf 2483200005) (lf 2483200005)) (node (lf 1035927981061849222) (lf 109963645616186) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 113813212455107) (lf 1130512368456482842) (lf 113813212455107) (lf 113813212455107)) (node (lf 140753462198448) (lf 87970326118412) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 253963) (lf 837769595577647158) (lf 253963) (lf 253963)) (node (lf 4228243499) (lf 981884780365217846) (lf 4228243499) (lf 4228243499)) (node (lf 14698569923) (lf 1130512369530224682) (lf 14698569923) (lf 14698569923)) (node (lf 2105565) (lf 828753601236353050) (lf 2105565) (lf 2105565))) (node (node (lf 30238247673875) (lf 1026904284635398168) (lf 30238247673875) (lf 30238247673875)) (node (lf 136351858475160) (lf 8412724220483030745172) (lf 136351858475160) (lf 136351858475160)) (node (lf 9224371956933029609626) (lf 7010393326728413020168) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3473693) (lf 891813892429758502) (lf 3473693) (lf 3473693))) (node (node (lf 6375596059) (lf 136347495432232) (lf 6375596059) (lf 6375596059)) (node (lf 46734412161093) (lf 1130493675819008012) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731273252903) (lf 8781397851398063046664) (lf 57731273252903) (lf 57731273252903)) (lf 3359067))) (node (node (node (lf 581639) (lf 9329000488) (lf 581639) (lf 581639)) (node (lf 58827831877675) (lf 868416) (lf 58827831877675) (lf 58827831877675)) (node (lf 59928820162573) (lf 104464343015486) (lf 59928820162573) (lf 59928820162573)) (node (lf 2007267) (lf 747685509006147604) (lf 2007267) (lf 2007267))) (node (node (lf 1695879) (lf 102261695397895) (lf 1695879) (lf 1695879)) (node (lf 35737416622121) (lf 102261695447098) (lf 35737416622121) (lf 35737416622121)) (node (lf 1827015) (lf 134703329247300) (lf 1827015) (lf 1827015)) (node (lf 210014103650366) (lf 792724804620124198) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1253401) (lf 819738699360550936) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029082) (lf 138001460928574) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6376087631) (lf 5682272789415183171592) (lf 6376087631) (lf 6376087631)) (node (lf 3309867) (lf 882809992917844030) (lf 3309867) (lf 3309867))) (node (node (lf 88521290481808) (lf 1026943867054456872) (lf 88521290481808) (lf 88521290481808)) (node (lf 125907571875973) (lf 134699570495500) (lf 125907571875973) (lf 125907571875973)) (node (lf 9076870067985174806694) (lf 101164197216264) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457381)))) (node (node (node (node (lf 286739) (lf 3252619) (lf 286739) (lf 286739)) (node (lf 15235113123) (lf 8412535047308448284716) (lf 15235113123) (lf 15235113123)) (node (lf 15503777987) (lf 137999447932950) (lf 15503777987) (lf 15503777987)) (node (lf 13355938164705535475786) (lf 909801898499457032) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 900803498022609030) (lf 524299) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 59926672416805) (lf 126458065109076) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449731147) (lf 1130512369127571492) (lf 7449731147) (lf 7449731147)) (node (lf 2023543) (lf 882786897804951572) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 109958276907019) (lf 1543675923) (lf 1543675923)) (node (lf 11437260579116744491030) (lf 119853881704512) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2039961) (lf 138001863278660) (lf 2039961) (lf 2039961)) (node (lf 3326217) (lf 999903581619077182) (lf 3326217) (lf 3326217))) (node (node (lf 101715631349897) (lf 12214255656) (lf 101715631349897) (lf 101715631349897)) (node (lf 105015844192430) (lf 1130500272620437512) (lf 105015844192430) (lf 105015844192430)) (node (lf 7181492323) (lf 747685508200841224) (lf 7181492323) (lf 7181492323)) (node (lf 3440961) (lf 891820483728162884) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335443) (lf 3539325) (lf 1335443) (lf 1335443)) (node (lf 56627600613411) (lf 102266795671606) (lf 56627600613411) (lf 56627600613411)) (node (lf 13490512009) (lf 137999447965722) (lf 13490512009) (lf 13490512009)) (node (lf 15906676909) (lf 666609716033650700) (lf 15906676909) (lf 15906676909))) (node (node (lf 95117487743109) (lf 15301927012) (lf 95117487743109) (lf 95117487743109)) (node (lf 6936768500368374268044) (lf 136354877866086) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12396644407632502259728) (lf 1130512369261789222) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 206716307161204) (lf 882787997316579350) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1677893651) (lf 1117012563684425818) (lf 1677893651) (lf 1677893651)) (node (lf 135801968320663) (lf 9150620998433449492552) (lf 135801968320663) (lf 135801968320663)) (node (lf 1558297154224275530) (lf 1130534361910591562) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326231) (lf 7010555471708161441828) (lf 3326231) (lf 3326231))) (node (node (lf 981871590588432522) (lf 1026920777309929512) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13356277955) (lf 137997836943368) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076771388835266596) (lf 7453223270889304653832) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391821))) (node (node (node (lf 11074084997) (lf 1138728) (lf 11074084997) (lf 11074084997)) (node (lf 22542605918217) (lf 123157785346106) (lf 22542605918217) (lf 22542605918217)) (node (lf 927853687049044106) (lf 137999044902938) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 17181802672) (lf 882806691430170636) (lf 17181802672) (lf 17181802672))) (node (node (lf 647215) (lf 981884783653765174) (lf 647215) (lf 647215)) (node (lf 7449600047) (lf 1116992771199598646) (lf 7449600047) (lf 7449600047)) (node (lf 1531287650685304852) (lf 134701583761450) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2007229) (lf 882806692369694746) (lf 2007229) (lf 2007229))) (node (node (lf 10256632912558071889926) (lf 102264782405656) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 34638576050203) (lf 1035944469642133588) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853205) (lf 5682263782215928414216) (lf 14832853205) (lf 14832853205)) (node (lf 3227941) (lf 101166210678822) (lf 3227941) (lf 3227941))) (node (node (lf 10805829787) (lf 1026930672914726952) (lf 10805829787) (lf 10805829787)) (node (lf 55531042086981) (lf 134702523580428) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526599) (lf 7453250292487068925960) (lf 131407143526599) (lf 131407143526599)) (lf 3490139))) (node (node (node (lf 1630343) (lf 11543830572) (lf 1630343) (lf 1630343)) (node (lf 90068884478223274941366282) (lf 119860189937736) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713566560397) (lf 138001863934020) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023651) (lf 855771900063236116) (lf 2023651) (lf 2023651))) (node (node (lf 7600842271574581133446) (lf 109960223064128) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11215908654132681310224) (lf 8043699252721969889338) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1630359) (lf 16443179088) (lf 1630359) (lf 1630359)) (node (lf 3187075) (lf 91270203375654) (lf 3187075) (lf 3187075))) (node (node (lf 153933305774088) (lf 8486340027006813945880) (lf 153933305774088) (lf 153933305774088)) (node (lf 12685107373) (lf 138003608412254) (lf 12685107373) (lf 12685107373)) (node (lf 15101321375) (lf 7231799291609604079624) (lf 15101321375) (lf 15101321375)) (node (lf 3211569) (lf 104465953521726) (lf 3211569) (lf 3211569))) (node (node (lf 1008894837821472912) (lf 1117018059967332392) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 125908377182341) (lf 1130488178797658132) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500755017) (lf 7305766411889671651336) (lf 66527500755017) (lf 66527500755017)) (lf 3457383)))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (node (lf 55528357437477) (lf 8265060173910305767468) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535120453701) (lf 1130500273559961622) (lf 44535120453701) (lf 44535120453701)) (node (lf 13355938164155175485482) (lf 5534689831825006821388) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 352267) (lf 13422911560) (lf 352267) (lf 352267)) (node (lf 97318390292645) (lf 125358956118106) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 137999715794980) (lf 13893198023) (lf 13893198023)) (node (lf 974951) (lf 909808495569223700) (lf 974951) (lf 974951))) (node (node (lf 5570256915) (lf 981896878281670732) (lf 5570256915) (lf 5570256915)) (node (lf 11437512784544503480342) (lf 1117018059967332416) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16711852233) (lf 1103492972668338246) (lf 16711852233) (lf 16711852233)) (node (lf 3326221) (lf 999907979665588294) (lf 3326221) (lf 3326221))) (node (node (lf 6789122479188201341064) (lf 14227767336) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 860289795624386718) (lf 1130507969201946632) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15369789603) (lf 855771899257929736) (lf 15369789603) (lf 15369789603)) (node (lf 3178821) (lf 1071964470836527172) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1089541) (lf 3441023) (lf 1089541) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 116560447045686) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 50032947060803) (lf 1130496975293464602) (lf 50032947060803) (lf 50032947060803)) (node (lf 7449960527) (lf 738678309214519308) (lf 7449960527) (lf 7449960527))) (node (node (lf 774698310208405636) (lf 15436177510) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709974640019669132) (lf 7527109351664846848054) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5704933443) (lf 137999850209318) (lf 5704933443) (lf 5704933443)) (node (lf 2056379) (lf 765699907918315546) (lf 2056379) (lf 2056379))) (node (node (lf 117108257235091) (lf 1117018061242564708) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076626847213796245654) (lf 981896876067078220) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610379350227) (lf 138004682096720) (lf 122610379350227) (lf 122610379350227)) (node (lf 3522841) (lf 101166076461092) (lf 3522841) (lf 3522841))) (node (node (lf 1812111373) (lf 981886979388424232) (lf 1812111373) (lf 1812111373)) (node (lf 13624729795) (lf 1130484879725854732) (lf 13624729795) (lf 13624729795)) (node (lf 1099008066820260036) (lf 6272640657369000624136) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3211601))) (node (node (node (lf 13221601413) (lf 9328656424) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241161) (lf 136351925076026) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679437) (lf 134701315784742) (lf 1679437) (lf 1679437)) (node (lf 974931) (lf 891789699013197836) (lf 974931) (lf 974931))) (node (node (lf 1302673) (lf 102263910039610) (lf 1302673) (lf 1302673)) (node (lf 16040468655) (lf 9150503894947532996662) (lf 16040468655) (lf 16040468655)) (node (lf 117112149942421) (lf 1130512369932877872) (lf 117112149942421) (lf 117112149942421)) (node (lf 9445858999802391134396) (lf 747687708834709540) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 10268893331) (lf 116558433779736) (lf 10268893331) (lf 10268893331)) (node (lf 1414164371814563866) (lf 9150612004428334268512) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14832804045) (lf 828743704423596040) (lf 14832804045) (lf 14832804045)) (node (lf 3227943) (lf 891803992664358950) (lf 3227943) (lf 3227943))) (node (node (lf 10671579287) (lf 981896874993221672) (lf 10671579287) (lf 10671579287)) (node (lf 125907571876035) (lf 1103490769752735756) (lf 125907571876035) (lf 125907571876035)) (node (lf 135805726941351) (lf 828759097586614280) (lf 135805726941351) (lf 135805726941351)) (lf 3375457))) (node (node (node (lf 40134926016521) (lf 1026915282369413164) (lf 40134926016521) (lf 40134926016521)) (node (lf 102815948431523) (lf 13422641224) (lf 102815948431523) (lf 102815948431523)) (node (lf 990904631520952460) (lf 16442982480) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056403) (lf 87970862989332) (lf 2056403) (lf 2056403))) (node (node (lf 5435957261) (lf 119852807749643) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 8486484160886587736122) (lf 1466419) (lf 1466419)) (node (lf 16577716423) (lf 16845832296) (lf 16577716423) (lf 16577716423)) (node (lf 3260675) (lf 101166882226224) (lf 3260675) (lf 3260675))) (node (node (lf 10268893333) (lf 8486403077401597247512) (lf 10268893333) (lf 10268893333)) (node (lf 4362592315) (lf 1103464381204840456) (lf 4362592315) (lf 4362592315)) (node (lf 1843297) (lf 8191029983444245594120) (lf 1843297) (lf 1843297)) (node (lf 3408183) (lf 107764488208452) (lf 3408183) (lf 3408183))) (node (node (lf 2885984291) (lf 100067101294636) (lf 2885984291) (lf 2885984291)) (node (lf 8412670170696942895236) (lf 1103472078591655956) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500738601) (lf 8781505937789120135176) (lf 66527500738601) (lf 66527500738601)) (lf 3391851)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (node (lf 125905692565637) (lf 9150503889449974857772) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453641) (lf 1103490770423824406) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742765) (lf 6124985642184786214924) (lf 7315742765) (lf 7315742765))) (node (node (lf 1400971) (lf 13691347020) (lf 1400971) (lf 1400971)) (node (lf 95119232770189) (lf 125359358771296) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714439) (lf 137999715991588) (lf 16040714439) (lf 16040714439)) (node (lf 2040055) (lf 747685509140365334) (lf 2040055) (lf 2040055))) (node (node (lf 14161191059) (lf 112159515033676) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091751) (lf 918844282260521032) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101141145) (lf 1130525565549002822) (lf 15101141145) (lf 15101141145)) (node (lf 3260687) (lf 122056528953438) (lf 3260687) (lf 3260687))) (node (node (lf 6107127827) (lf 15435874344) (lf 6107127827) (lf 6107127827)) (node (lf 21475369008) (lf 1130512367248523272) (lf 21475369008) (lf 21475369008)) (node (lf 1876069) (lf 999887087334047752) (lf 1876069) (lf 1876069)) (lf 3227975))) (node (node (node (lf 4630585349) (lf 102263909990407) (lf 4630585349) (lf 4630585349)) (node (lf 127005875298467) (lf 126456051843126) (lf 127005875298467) (lf 127005875298467)) (node (lf 99739700883462732043010058) (lf 1130507970409906202) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407076245678) (lf 101165808320524) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 918828891447050372) (lf 16644104312) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3288719399) (lf 8486340043499488362550) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 138001058709546) (lf 14295916691) (lf 14295916691)) (node (lf 2056413) (lf 891800697484918810) (lf 2056413) (lf 2056413))) (node (node (lf 954846693886673028) (lf 10200875032) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12416630936) (lf 1035940071595622476) (lf 12416630936) (lf 12416630936)) (node (lf 122610245001371) (lf 5534653800828964536328) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293467) (lf 828759099599880230) (lf 3293467) (lf 3293467))) (node (node (lf 19059081228) (lf 119852807749672) (lf 19059081228) (lf 19059081228)) (node (lf 15235375299) (lf 87970326421516) (lf 15235375299) (lf 15235375299)) (node (lf 1099008066820014244) (lf 7305658325498614562824) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3391829))) (node (node (node (lf 7231862348606289805445) (lf 125351036780555) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727649128457) (lf 14630469696) (lf 57727649128457) (lf 57727649128457)) (node (lf 59928551710789) (lf 138000521756720) (lf 59928551710789) (lf 59928551710789)) (node (lf 679987) (lf 7305604288900155785236) (lf 679987) (lf 679987))) (node (node (lf 1433739) (lf 981886979388424203) (lf 1433739) (lf 1433739)) (node (lf 12819226791) (lf 900822184887844922) (lf 12819226791) (lf 12819226791)) (node (lf 9003002017000365523092) (lf 1130534360165761072) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7449862207) (lf 855774099891798052) (lf 7449862207) (lf 7449862207))) (node (node (lf 10671546515) (lf 126454038577176) (lf 10671546515) (lf 10671546515)) (node (lf 105015911276715) (lf 137998105485324) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510338139) (lf 7453151213295266594824) (lf 6510338139) (lf 6510338139)) (node (lf 3162411) (lf 101166479114282) (lf 3162411) (lf 3162411))) (node (node (lf 14966579351) (lf 1117004865827602472) (lf 14966579351) (lf 14966579351)) (node (lf 117111747322053) (lf 134699570298892) (lf 117111747322053) (lf 117111747322053)) (node (lf 1108016365720846502) (lf 855785093397463048) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3514795))) (node (node (node (lf 79791760605864921497911300) (lf 12214255623) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 837764100167843978) (lf 123158993305676) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1062970472097415308) (lf 16442982504) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1728691) (lf 6494001592850987663380) (lf 1728691) (lf 1728691))) (node (node (lf 9731940489) (lf 7114063883) (lf 9731940489) (lf 9731940489)) (node (lf 12282388627) (lf 1026930672914726976) (lf 12282388627) (lf 12282388627)) (node (lf 1745097) (lf 1130514569895690302) (lf 1745097) (lf 1745097)) (node (lf 3514795) (lf 107764488863812) (lf 3514795) (lf 3514795))) (node (node (lf 101715094462601) (lf 954846691000483864) (lf 101715094462601) (lf 101715094462601)) (node (lf 4228341815) (lf 134700912934920) (lf 4228341815) (lf 4228341815)) (node (lf 15101321437) (lf 6272586614173472079880) (lf 15101321437) (lf 15101321437)) (node (lf 3391803) (lf 108863999836230) (lf 3391803) (lf 3391803))) (node (node (lf 11208532131) (lf 112161729380396) (lf 11208532131) (lf 11208532131)) (node (lf 56630151028807) (lf 1130507970007253012) (lf 56630151028807) (lf 56630151028807)) (node (lf 13282128667113555558440) (lf 882780300735184904) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3539307))))))
set_option maxRecDepth 524288 in
private def p37985 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29545338c3d06ee30fc18f8c3504a2313a89ec20705b20a0289dc96102662a4289cc2d304851ab635691378d72204c4138824a26b19b433b817d09f544ae00d81b287230e44566912aa09b0b4c8265001a00615ea1c8d001072230fc35a86b711d606c4899c1cf18d5409e34886aca003400453347c9904e1f22800c6b7071e290417c83550f02205c3bc89a1204e400412a8d06a0430b9431986468efb40843be5131902e2052897c72101a144b634186910d5e12d440984cf0f7f209c3df512585023302566c6b7159a4492895c6b7159a2b9a894c0650d6e417c11a90cd186d449e61a8c3f0cf219b435b8c0b06760c2c5608acd86fe0ddc5665027a2360e64813877ca24b0de4560512399fe123c684512183b20e5a88fc1cf20c508ae0eb822aa23b027435a86b7023606ca88dc2f906fe0d52418c833106240b288ccc370c16312288bc10502f2021a7e0cfc116f944562508574a2271adc0ee8321072d444607f90aca21f41fc6175037823640da886c1ff0441442e12f8c80a213097c627505781ae037482b510785ca441635d86bd0c9d440e03581dd06420592874d0e9181d440606890870ec11d7e40f875ea1ff0b9485f50fd81fe021a87dc6b519923fc466350f9901e1d5a87bcbc317ea06dc61750f582fe021a879c80f0e1143c635a8ba31fe22e7a877c063029942d603190b4a1db20cc3be50eb8d6a3fc468e50e9838630ba3b7c7610ede0bb2873ccb10b923462389c8210e25439682d82ec9f77198435c8fbb1015438e38186e4a1c31a0c381902ca1bf347427c8d30a1bb1d5486dc8210ec142e685c8756a1b3019486550d78e32207c38850b380ae02ea856c09b21591bee24784931a311be63d280d10df61c8a377c7530eb61bbc37c87050f4642ca86ac71d01a11bd606887190e3a1bbc37a87050f3e42ce859807ea1a70344201871d21a3203c3cf50cf80ca019c65750cd83e60a02865c1f9046d43262e490c7874e101a862c02f050108ae04e822aa1873fc468f50c180f6000c0a550bf8d7a1aec325476f90421dba85ec1d318c942de85b80d0a177203c39450b9901e1c7285bc71f1fca052a85ac0d10e3a1bd439481508ee71be43b950b3800e100a858c095012e30da857c63514111c9640f8724a15b012c05b50ab80f6416606890590e0942a616f806d063e090a39ec8030e79429e35b82070501429635b831f071d428e16d8392a0df41bc3a950a18386052a84fc2df066d427640f8752a13701a404350998d6e0e4a84bc8210e71425635b9048a1270ae4848c2010501423e40f879aa11b121403381c72117034438e86f50f3e1002844c0d10e72421e410871aa10b074c841c6b721030b541c950518cf219b4035806d066e414283fc6b720fb074c1c9507b81a21c7437a8729029940de0ec9036a0f3015405b41198232059283bc72b20eb200c3ac5073829601ec838c72520df207c3824fdd81423f72836c6f90eb541ae7f884faa0d3012c0435067906a1fde41387f6a0bb1d6c06886f90e4108ae35b86b520b9088e111801d0455419635b8321071d418e35b86b520c302740d8505f83f208d282ec1210369416e068876d20b3207c38c505780a602da82ac6b509221234829cd251fe234ba828c6b701c603941cb504f80da0b7c826c1ff04850236034808ca09701b416f81ff0489412606b80d90725411e34886e3208b3eac35550438d7a1aec3225041803e40fe0198220a07b1a5c81dc6e30e0720c4381882390461ae281cc105010d40de35b86b5013a06d27d7c6911f5d0e4635b838f872203a41c7477b8d6e0b8c31f80eb07251c06380877a841308241058680a06b057419b5033878611fa818c6930bde1aaa817c1a1037140b634886e48dfb205437e878f073140ae1728398a0533f7c01a50278e061e2a37fc6ff0fba15ea812c20100aa0892811c6990dc94086381878b0735407e1cd83130eeb1e2c4198774a03b1a0c357501b8aa21b5a406c80d0cc140663a287c1902e1f0280bc16f0e6b1bfc39a50158f7a1f1e41987c6a0271f1c4198810a023042417a500f8dfa1de4189500d8d6e0d9c1b4830104f5402e01780310b39402610782dd04f5401e16d8278a00b0b6413d45798af2400e40a88170fb5400634c837906213ffe00d803107e53ff610182011fd53fee1b38feb013e080416d827a9ff3080414e82789fef13e4279812a9feb01a408380869fe7047409c4ff18142125c1db84549fdf04e401782269fdb0bb43a9881f0ed90dae35b836f06d53fae35b836a9fd301bc35184129fcf1e847f2c8030e553f8e07080e700693f8635c87e5102e20a27efc203040a1a027eec49908a906160c281389fb704140e88fd982f2079a7ebc6450c9e0b5c7eac4a101dd3f4e2aa847a9fa3120c2564fcf820a07440bc81e89f9b0414034818f010d3f2e0828069032210c40444fc9830e14920f8c55508fd07ae0f880d703d53f1e07481ec9f8b01a4083808a9f871e6c40f87b49f832e8c2958baa9f7f1ae41cc8825104e1e327dec52f0d721f1c7ddc83310453ee634186ad0b563ede40987e3904e1f8a7dac5550dad3ece21c85349f6317647cf4faf8d5a3eb63718fab90223ea641988309f4f04a40d74fa58cf619c42f185dd05c2090a7d1c6830d2a1aba7d0c4bd097e00d27cfc20705b2092a355c6830d55) (ReplayFast.packedGroup 6 0x78463549d783ca2b8407489d704ae341c83f8c8093af03a40a281e515762b8407580dd0d7e1ad433c866d0d7a1adc62f833b135241d415f82c515ce3304140916300662f4c22a8d0108f633fc22e852b13ad41d68608113012a070407580e901c6018435a8d0101f6121c06887190e361c7440f8821101e1c1437887a90eae08dc2e0863f1a12172467e8ff119fe14ac83a83a1000e42e6209841500fd41d606b80dd00c2005421f80370072115c05c8bd299ab03ac06e86b51fe2115467e83a10922101a4d4d0c10226070403089a9232608d24d4c0eb01d2037435f86b50d7a1adc15f82c519aa3304140916300662f4c22a8d0108f633fc22e89a898bf044c57080e900c21afc35a86bd0d6e41fc1c7830720ea31d429590b9057e0b1462f8c5d22c62f0c63c847b08ba275a85cc0610226070485c91938eb61f543968150a0eb070407580e901ba1ad435b845500660a040a88c5d0e560b1483a905e9577340c83f8c7c83cb2b840a289750cf219b41b9830b067607942b38abb231e464635b89a586ee26928c7c2571a712aee18582cb157545fe0fc834f20d70a0c1364abb83aa044c0e0806102a21cac401875921722ad612b8c808acf31340ea8c2e83cb0c2c165814512ea03ac074866d0d6e19dc2ad81e50dbe0ddc628863f09f610346278ab50852312a0f2c373028a25d42ad81e322fe068403ac113012a070435b85670abe42d455d81e50a0a259403a8ab495c305144ba80e90d6a19e43368677186a316483f81d5067632ac65a8ae120d646361bc917e95c331640ea8cb501d2051483f8cab0cf219b419d8975186a03ac06e86b50d6e4634652828100661154658852b158f1ad435b8ac706fe2b828c6cc5903aa32d4074814520fe32ac4ba8c350d6a19b435b8677069e2b84835c52b20d632c28c0c059228b063409c512580c2093c01e807aa18303a406e86b703e607e4892505589ce33f2651ccd322a6328a4d6d145187125d64d681cf03b608ac07580e922ae46348608975092a124482a9171a30218fa860c6b50cda19dc04b809920d633224bad157039e31740e7822b12ea463c860917103b2070407580e901c6037403086b50d6e06cc0178031021a11540a5872b10061c7c3d080d1058e0b241228cff1a1217042ec90c719f9463e0e79184a31b073c0ed8c7ca183073c0ed90c118f9462e07580e90916123c68f8d3b2313176431f51838c1634aa860d0c1135b26b40e78c58a267018401f842700f9430607580e901ba1ad435b9133091a125424890550c7e17648608d18a26744cc8ab81cf230631728c3c2cf19a5460e8c1879f101e1c740e781c100c2025c16380d1230b03ec63c5183a3060c1c0e780eb01d2038c06e86b5048600cc22a8c74a307455c0cc86af039e460c3058c5ca307073c07580e9190618fc03085c1218e46062ec8c70a2d7106c20150cd8b820912860c455006206ca85cc0e901ba1adc82f8235219a3172839c06121721f543ad8235001e001483949ad839e076c4d68c7ca1730184386872d21812b4624a9054935b44cc56889ac847742e411d4ad1a2d608ac0ec86790cda08b419d81cf03b603ac07486bf0cea1aec36f855f190618fc64085e318f2161c214840d15a126b68c0916b0456076433c866d045a0cec35a89aca303095c0e78c80a2ff1ad435b8377157145f663a8ff118e145ee8a98cd0a2f331748a98c54a2d745ac8b8517784ae341a8bac0d10e32207c3b682eea2e70a0c17a51718456073c607516fa2c62eea8b6c6b5091a12446118ff1184145ae0e781d9061631aa899c1d922652b9e66a830b182d2b365668ae6a10f005406890870de145a63ea8766a123027c848516785ae18fa8a9c20122a5061602c8184a2cb1e243d2516381361adc14d827ca2c3115c05c50d7a1ae03428afc055053e45761008220a2b71c6c068515985ae19128abc09f214d45568a1839ea2a71adc04f829704fd42a60ff90a8a2a306dc5e9514fa1e61c528a4c34f04d944fe35b8beea21701b48264bef83b2420240ac09704d91abe4d08971223e2fbc88586910d061abc40a88170f1e299c1cc86b706ee2952813c683204d44f631d90428363027435a86b705a60bd406b81b0a2570ba41cf5127813a1ad435b912aa2130ddc1cc503985a20a025f7c971072201c45f79039067a2ac2853c6b7227940e611586790cda065c81b83348eff209c3bf4bef92e225841158975981e05a488e8bf492e330bc4ba913f17de25c45be8069009a40e24b8c971187244244d04975934244fc5f78971187225d48848b7c92eb062461e4971a27e2fbc4b88069009a041c0c5808692e32df44d0897112ea0e441918c3c92e326848a4897100e6059c61f8061224e0b4c617810905ea0a0c85381e6a29b1eec8a5c7890e2d429e60581c90cda19dc06e81d5214e313461b90b1058e13ec1c883070d6a3fc4624848d01a21c6c38e8821101e1d84394826f001e05428a4d085185d25c689f8bef072219e43368c3f12e206340bb833492e31adc4b85147807200f45de91459866450608182a505e944fe89f8c3d032630ba83cc09b02060a9483c513f987a44fc619812d22822df4034804f21fa3f3487b5143a2621e3a8a0c3910d6e2954533896106ee05a461f8321181525d661a8257189d25c64b8837712e944fe1c889a10d6e)) (q (ReplayFast.packedGroup 6 0x1c6440f87b501ba1ad48c48d231a3e3474214852b095641ac68c50b9a1720b1c1648cfd2312342285cd1571982331c8c490b8956745bc8948ab3190545be8b781e100ea455c8949171157742e455d5171a2de44a40d081e512ea01d48ab90b10382035c06e80610d6a034438d88210e721d843d4905718e23fc4641907518ea304c305844104e2115c0558283017a2f0a8b7cc7d03ca1ad4295917ca2db03ac07486b522d62b4468f918b0e4145ae8c48d1f090e3472829c6b520a544a60f2807501d603a48b8510f8d6a33f46818ff10a5633fa83fd0fb0a56333266ac60b19fd2aee66082c91a1107961fe866d0cee2aec0f2807515db429463241e598d601d4576897522ae42c466a81c100c242e4068907f1822079283fccd515da01d44ba80eb01d2038c06e86b52186115483f83b1188541ae22b845083cb07944ba807522ae42c466a81c100c22bb485c80d10e3620843b0873920ae0d3c0d1800f2251415e03a8c6fa2ae31720f2c07522ae25d48588aed217233540e0806101a21c6c410876103421c74407916b18de067c39481e503be415c6078bf5029b05a40a6505792ea01d48ab90b11786317462a905703ee41aa637cc5d18aa07dc145826c83cb068403a915715da42e41b98cd5220a25d485881c101d6035c07480e301ba1ad46418c5d18fa443c0f28c6f076211528b5c07507fa03a407186750cda07fc8b5512984da0a0c894516b8bba0912894d1052233035c07482f4a21f0184068871d101e1e7c38d88210ec2106c1d184030b8209140f9917304d9430e03a915712ea1abc860d11918a142f63058444a1730b1c8c3507f8e3a203c3cf83a10066018420d90cd080533565768493092234ec0ea8c8295db0ff4882807522ae25d407580dd00e21afc33286b50cea1af435b8cd50922122c2428d311996312c69a8d2903c2108422884551a020ec41a784330b6e343c23f8aed0b4a41e464b4cd581d603a431f85c100ea25d48ab90b10382037403086b519aa42e46688d35058e107c068907f0e3a12ac40784570f3e114420183a71a5942e666a80eb01d218fc2e0897500ea455c0308421080a42c40e0879f0f42203c401871d0e5603441638c5d186e074460a8113070a054283fc6b50f721eec40787890f3e1c8c20180d107420e9c16384551991335603a897519aa30fc8528c3c99ab335468381d31901335607580e90c7e17040e08061084233546358d0103a2307408984050f361e8440f88030f6a1cac257814d0aee41760b381ea99ab01d485290bc98bf43cc3dc4c2b83fa07ec60bc6251f75304e163834f0022004c0d1843d04e530461fe866d0cee2aee0e881d509f51bd603086f49567123c35a8ab3092a2aea587c1d50dbe333255dc49303aa2b9a390cff11a551bee37d8d25091634ba2b3c71901a101d603a81d118b201d40e885670e4231f255ac0eb01d218fc35a86750cda178c6988ff1090634aa390c07503a225d43908c2e93af42c461b81f90eb51c8655a8abb01d603a4390863f0b8201d40e881c100c21ad404a89d7230a1d6c246849122f9275e07480dd0d6e07cc0fc89d6956b01d40e88ab495c3107c2574abb80ea07440ee8abb059631aa55dc07503a23162390c07503ba1c844dfc9bf059a0b3c65549bf99720b2c684472180ea0744641872100ea07742b389750d6a26fc65a8d03189a2aec666834f15c2123c2498ae7a18634aa570cabb199a07e44ba8c4d012a070407580dd00c21ad4068871b0e3a208440787610f3e09cc3058d2b1fe2115468f83a1076217248b58d10957725d46268095038203ac07480e301ba018435a86b7050200cc0f9820108aa326c695824f007a123c3ad80d10b82172438c8d1f103e1c1485c49bf80ea07440ee86df18d50c3636f8cc086130c341848fba83cb1ad435b81e518d526a63058af88e4301d40e8918483cb31d41a7860b0a562be203ac56700ea25d40e080e901ba018435b8c0b182630a404a81e522da1c8460a82810402304412789a9185a0b344df875b01f203cc8b78c16937f171461549a980ea25d460585671852037407586b701d21c8460a828118260804608824f22da079404a81c100c218fc2e08ae10eb60b2c4df475ba0ba08da390c0750ace30a48b68c1303ca25d46058095038203ac0748061058a2aec616863f0b8226a411b875b0faa1c840688ae181f6309a55dc0750ace30a407486df137f307483f8c0e9353095c615456780ea077c0ea8c0e83cb03a406e86b703e607e41408c1480eb19e4336814515c207944d4837306760c2c03a89bf0acd2ace35a848f092645f24dfc6b7158e06845594567859625d407480dd0ace44a43ad87d50e421c344ba81c100c2312c62780fb090e10a4068800100fd01d64ba8257189e095c640830b059607548c7807503422b1a03ac6b50d6e01d455c49a995c2317c8bb897518be30fc57081450cf219b419d80e920ea2aec0f289a915ce342407580e90c7e1ad433a866d137e178a573c975187e02548608145038203a403086b5059a12548878ae722ea08dc3ad87d50e421e8c0688cd501e633fc5e9852b22c62c3c3058cc0a2eb1ad42e48cfd137f3fc467f852b137d443e166806101f245d262fc0e920ea2aec570897520fe30bc55a8c5e93af0a0462e41e592ea03a40f2907513ae443c61f507583aa) (q (ReplayFast.packedGroup 6 0x14a60308cb91a4a337c68a8253007e106c03f435188a60c2622b84aa851300e4056419da10a31d205ec6b5017a06740508ff10936114422a8d1f08ae0e841d88d11007e106c698809500c203ec242828905760b5c17082e319ba32d46818253038a0792144c48501f618fc2e084ab1f862aca0cec0bd1a5614b45b781a1012a018469880fb0906067415d82d705c20b8c16e8cdd196a340c666825303f20714068871b0e3a208440787610eae4394139905f05121834184419d817a34ac698848300ea1adc1a8819d199a14a40e283931a0514a631f85c1017a34ac24180fb012a018460b8d030a5225d468f9189196a34e416281f91977095c3ad4975890601841d38974982f18fc2e0848301f6025403082c701a21c6c38e8821101e1ce43b0879f0eae304c5598d1f231232d485c8d38956701844bac41f0805067605e8d3101f6025403a80610d6e027c853827d050232d41418025040203bc64d82f3049e337415f819d21c90d4605e8d2b1a620d4468186d98d6e01d41c945299a56120c07d809500c21e7c407871d01a20af466e908518f9067e0cf801486a302f424f8d1f083e036c070848301f6068404a8061038a0d4466682c701a21c6438d881f10421ed43b084ab08ae10e422c845d04e234445f2828321650d4603086b7214e0a0465a820105960d4464d40bd817a0b8c15d80ed01be14ac35a8529221e33fc6808455074225d2294c0bd05c20b5c15d80ed01be14a429581c70342025403086b50db22acc7f8845108aa115c1d083b1182e32cc66d8d1d1a1e094c07c8491007e106c0f2c1e501a1305e0e3809500c203ec243897501a2342c38c842517bb207c3da84aa956701845b58d2919b232c407d848703f2094c068875b0e321c6c38e881f1042203c3b687610eae0bb413982350c3e163c18446d9817a0b74072852b038e1b6205ec0750d7e1ad435d86bd17ba02f40508ab2817b02f429580750d6e0e4c67f4bdd817a14ac3368677093e126c65d84fa817b01d435f86b50d761af405e80a109362ace2288455004e432a05ecab3058e2f7429581c70342025403091731a5203ec24380d10e321c6c38e881f1042203c3da87610f3e1d5c05e863f0b82423468c918919620c2c0fc823c817b34a424380fb01c2039c05e4ab38a56071c04a86b5182e2acc050849b004e11525eec06b034201d435f86b50d761af455982c717ba028424d845108aa432e07783b108fe430e081864e97bb14ac0e3809500c234a407d848701a21c74407879f0eae2f7431f85c1211a34648c48cb11a5a42e612b90caa11b121c835c061083e10125eec0950a5634a407d81c700c2121c068871d101e1e7c38d88210ec21c6440f87b500d6038405ec0db093e346420f8bdd017a09b266ac01108012f7603081f3002607e420190cd196102f635f86bd05062f7405b80bd00ae11d25eecd29090e2f74055855f09512ace29581c7012a305c61586d9a1f61b645594c178d6e34a46648487013e429c14083ab03e6080460b4cbb99fe0b8c8898cec98571adc04f82dd050200cc35a849b08a9305e0308d191a5232c4649849f01f6121c165824f0c7e17043ad46d9892214ac04a80750d7e1ad435e83ab0142126c228845500660e841d8847f0db204044ba80ef18230b7466543ab80c21adc6648d29013e429c16e80fb07552d9e16e8b0f8bc618fa559c52b00ea1afc35a86bd0d6e31d4050849b08a2115401983a1076211fc36c897519960b741404975812a03ec20f908c8db31adc15d82c101de0a040818cba87570a0420f8cb104020b2c649835181a2093c01e81e58e3a43cc03f407592ea079407d8c4b03ca03ec03a80eb01d21ad435b835103a607541d590eb0db20eb45598b0f1a0634ac69d834f13512c3e55986d903ca03ec1d590eb06a2074c35a86b7161e2be45b386df19a92d9e03a80e901d6079407d83ab075a34da587c35103a6079407d8ab3069e3402559c0e901d601d40f280fb07560eb48ab8cd306a2074c5878cc08db30eac1a881d501d203ac03a81e501f60eb48b881d3221e43ac8ba83510a56079407d81d51a610eb68c48d1c875730441a8d18503cb01d44ba80eb01d21ad40f28351188e3fc48c490c286a307944ba807522ae42c40e080eb01d201845598c2b03a2074c0ea90b922da034438d88210e721d843d4912923121ad48948ff122fa3424835811303460d3c1a88b671a0633fc30590bd0886004c1d583ad0db2305c1374d09985a448c684517d9982333436f8cd2a25330846638cfd2247044c82bc34f034530ae8948c2b03c22acc0f286b50d6e415c8be8c711fe2448c1a78af90c6e320a8bed057225203a4075807503ca30ac0f090b903be2acc4ba91572162070403086b501a21c6c41087390ec21ea46418c711fe241ac08981a322ef0d3c635506b983a308c60990bc985744a403a81e51566455c5768c5d190631ac35a86b7069e31c457c8ff10dbe460a391c72301a12ace0f2897500ea455c85881c101d603a403086b51566074c0ea910f217241fc8b680d10e36208439c87610f5241ac8b78ff122e230ac8bac6df1a5530ae1a7860b0a5614b4609827104e611045b786db185545ce614852b184545c669d852b20a545be69286df1a3d41ae4ba807522ae42c407480eb03ca2acc0e990b9038201840ea916d01a2) (ReplayFast.packedGroup 6 0x347203bc0bd033e03ec03a86b500ee2b82258c06d05a603ba03bc0bd093201da1d4cbe12172332a13fc6750cda2c3a03bc19f01f603cc07c80c5017a018421b8d2919b62f841d390b919960d3c30581fb10421e7420086b700ee26ea0fdc7390ec21ea40fd419f817a01d435a83a9093215d413f819f0962348c88244b181421ad405e849908aa0ec47f88d0b00ea15d42bb845108ae32bc37690cd19ae3474129803f00c2109403f8709101e1ee425846ed8d6a3fc421a9053091234720cfc27f0d6a02f403a83a9093215d40cf86bb0d7a124c2428d370dda348c32746ed81421ad424c845507620e840188027219a0b1c04a807500c232cc66d8d0f03f2094c01f841b00fe1c1440f86ed0ea6005482f811102260c1c6048c2702ca05d4678427f8d6a02f403a83a9093215d42bb80a108aa0ec41d0845108ae3fc40cf82c7038a025403080d10e321c7440f880f0f6a1e7c13f8d0b21d6432e21284a89a47028435a84550762009c22886bd05a603bc08181f084ff018413f84010836343a1d4c0bd075244a46918fd0a14f0b848c44d23817a067c1d4912909020d3c24784830876348c69b82e10759348e1b986790cda1adc68e84f906762b321d4c19f058e071405e809500c2034438d88210e721d843d483a91a4607ec7e8c4e71a31348e1d4819f058e02540e2806101a21c6440f87b5017a1db46568d23178e3f4465d8d1909f2308a691c6b500ea15d42bb910505a60eb48c484af0852348a7e8c6b5017a01d43b685750aee067c1638095038a0184068871b10421d8438c881f0f6a0d3c2ad8bc703f209cc21c8cbb1fa23ef686f8c269977071404a90ca995b139c6924b6b80c218fc2e08cbb1a691db624e84a11a490ea60cf82c7012a071403080d10e3a203c3cf871b10421ea43b08739069e02f42ad876d03f62dac5b183a908012d8e20f8d2887531d8404a8013075209cc3028fbc83fb036c07682f483f70d3c16381c5012a1adc2968c130c16110413988eb04e2115c31281f703fa07ec14186db01563eec5af8b6300aa02fa3b6c6bb0d7a1db43274c11906a1b82570c5750b0231e23b6c19f058e02540e2806101a21c6440f87b5017a01d435a876d05a6304469784a10aea34a42bb8ae09823067c1638095038a0184068871d101e1e7c38d88210ec21ce405e8c1304fe14a23b6c3fd017a19d4336876d1a5e1284587c2d7161d1db60cf82c7012a071403080d10e3a203c3cf871b10421d8439c80bd182609fc29482d71a6d14a60308437080e170431f8d36886f128469b427f80c210da0cfc1c5017a02540cf843504fe14a4615876d20a61224875476d8926121469b4529886a43ec2428cca84ff1ad424c80a108aa0ec41d0802700663fc41b980610d6e1db48538c2b050226fc16880d10e321c7440f880f0e0a1e7c2948c1104fe32ba608c0610802101c20d85c919591db635a8075093215d42bb80a108aa0ec41d0845108ae10d487d8cc30eda106c3cd881f0f6a12a4665419f817a30440cf84e70df5067e88982cf038a02f404a806101a21c74407879f033e455c6648cd91f87139c6634cd9a2ae0e9c3b6c061199610de20f8400833f444c16781c5017a43240cf8437017a071404a876d178f139c657476d859e01840688bc701ca139c13fc09f0e3a203c3ab8719103e1db438282cf00ea018435b8cd704a63364141827f005e07cc1008235191e0c1c18591251842059c0b24cd9859e0bb25e3c09f0d6e09f414184e70e32207c3b682cf19ae094c1764437859e02540e2806101a21c7440787570f3e0ff421b8cb121ce336412982370026101a21bc09500c2034438e880f0f3e0e9c21b8401083e32ca21bc3a700c2034438e880f0f3e3f0a0cfc09f012a018406880bd0d6e0b448a990b904fa0a0414181f3033e139c68c871b10421bc438c881f0e2202540308c8f17b200f421b419f812a0184068871b10421bc45e3803d224632c41d3819ea24701842e4824f0eb52f1e38d88210de202540308c93178e0e9c01c819ea1930b3c04a81c500c2034438e880f0f3e332465290c9198e13e489150c980c24322889c0bd18220dcc33c866d0d6e334c697809f214e32e488986fb087613e419d8c2d06160684560511399a6027c8538cb906e626fc0e2809500c2034438e880f0f3e444c69284f9219630b2889c3a72226107c69b511380c21002651c71d101e1d5c38c881f0e0a334c04f90a719720dcc4df807500c21adc65182d1049e07d48928281046a059c012802f060e0c2c0b28c2c9823071404a80750d6a12842ba85772226455c1709189198e45b46088cd10f36108440f87b5095e332a8b8c30b20e545b68948d1922c7120c68e5129891612146945113a2264412891d0cb18293046250806107560e9c20384010b82107c608863ea2271284866c6750cda0b5c31f84e70bc5432e08990bf861642d21a8d0cb012a07141a790bf0d6a3fc48668d3b1a3e124c164806101a21c6440f871d101e1e7c889806d0e3620843b087b505a634c41a88ab30b8209140f9863504e50d4605086b507420d42889cd3b1a3e124c0308cb50b921012866c6b51fe2347c20f8d30a19703ec69850b985a2458a859c07521053f0e2e48406886f0a2421b819e9a23340466fd0a519e1337636f8d36982f421463c4b6f872633f205ec0bd2085)))) (q (q (ReplayFast.packedGroup 6 0x26fc5688d3b0926123c390916e937f120435a827f1fe234c42468d288757071405d809500c20eac57090cd137e034438e880f0f3e34dc86f8bc7075602ec57081c5012a018486689bf01a21c74407879f1a6e437c2ad8cbb1f792b8603b86b50cea19b435b849d094210dc3768cb30bce172457b837716190eae0e2809501760eac570807504fe0b5c037914b1966332c16581f916d50eae05d83ab15c33374698479b8346181c30686dd0edb045c08a8fba8757071405d809500c2126c24f8d29196634741d382cb01a21c74407879f080e067e2e38d3481770eac57080bb075601d435a819f0aea43342bb9055083e1e6c3b64bd98f3a2f2e41087a881770eac05d8ae1890212142448483219a414a05dc3ab017643344df84e715c12dbe04f82d101dd2b868668095038a0184068871d101e1e7c3b68caf197613ac61047a5814211423b6c061083e1e92221c34f11c102ee0e283ab012a018424e84a1093226fc068871d101e1e7c05d8caf15c232c205dc095038a0184068871b10421ea43b08719103e1c4424c849d01da038403b86b716de107c3b68d190176110c21f860b000e2f2a5b7c095038a0184068871b10421ea43b087390e32207c38284a1093a126403b8bd91a3202ec5b7843e97b302540e2806101a21c74407879f0e36208439c807717b20d3c66a81a297b302540e2806101a21c74407879f194643242e491530dea25d41278c928757025435a83ab17b22b9c5f48d03195633f40e3806f1fe2410c03a82d70c7e452c2e08d07198210a41628c9e95cf1ad4243848315cd2fa65ec83ab17d226fc8b78c831a15323e08480ee99071ad47f88095038a0184068871b10421ea403b8c831a22323c8ba81c5012a01dc38d88210e7213bc6844d11882a01bc04a81c500c2034438e880f0eae1c6c410873900ee0e8400880130826068c2e0837f0479320e35a8ff10e3620843d487390e32207c38281c500ee02540308d1122f20d3c0d1800300fa059c6419175a17a45d2641c075196e320a8bcc6b51fe2323e38d88210f5201dc04a8c8f1945344638d88210e721c6440f8705038a01dc04a807500c2001c008807d00fe068c0b3824f069e45e465bc10903cd2fa603b80750d6a1adc13f82d70c7e01bc7f885c1229634445f48cb7194a10a41a7840d15d52fa60e28077012a01d403086b50d6e0b2c068871b10421ea464f84291a5a334421f845d069e2fa4470810301dd327e03080d10e32207c3da84ab2106095c1278d2d193e11748a08be8a10701840688719103e1c1403f80050eb534460e2809500c2001c6888cb70852329484182c701a1452e35b809f04fa439e17980eea10701d40308719103e1c143da807d095e059c2bb8c591a2b04240f44d118026071404a8061059603443ad871b04ae093c4108d2d193e1ce43b08c1322f52f661d58bd919fa127c8214c8f8dbe34ac666843f217211745f24bd98756018403b8bd9090202540e289bf01a2323c8b78d0b090232ec36f84ef1851323e38d88210ec21ce40e2809520a6328c6098c8e9a1732d436f8cb8991f1c6c41087a90902036c0708077012a414c21f845708b2117468a8bed00ae02e25ecc1c5090203b407080950d6e126c24f8d19195e0b2c06887190e36207c41087110e721d843d480bb087e001c6098bcb998e42e413e8bd9050602b205dc2cb01b6038404a845708b211746858bd92172015c663917f01752dbe0e2809500c2001c609807f198e093c8a98c8e8757025403083fd090a107c1d5827f137e2f2c68181c716dd2f2e1fe83ab04fe26fc20f8485012a01840e28b6f81a21c74407879f0f4b0ff4200840507420e9c88990e71a5d0eae1d58d031956071c821848500ee0254030849b19fe0e9c3d289750b8e341a3d2c79d0f3e208440787a90e3a10fc068845d058a2f4c85c8cc0875712141fe809500c207141d589bf0946034438e880f0f3e1c6c41087390e32207c3da8705038a036c070841f090a01dc04a807500c21ad420084050742001c008845300fa068c22b8167069e12a465185770b9207a462c43ab8936071407680e1083e121404a80610d6e1c2406882c705960eac65283a7217209f42008bcb05061e9422e914b05111c26030871b0e3a208440787390f3e100405ec1c500ee025400883a703460d3c1d5407780ea1adc03b80bd01f203ec680908119b51b662738d1c833b410c17186d8817b01dc384819d017a410c03a86b705c2429c5b740bd80ea1aec35e8d11017a420c325512989d60cda05ec19d017a01dc82a4d11817a1c248669104833b06748824d0f87420e9c8898d2899af0b8466b419d80ee343c0ce8d10a1d3066435b90e918d62c3e1958396833b343c03a86b5017a1c242ba8d2300ee2c3c0ce8cfe961f018438480bd0d6a01d42ba8577083e12145874cd7890a18fc2e08cd6a247421468050df89260ff403090df07420e9c88990e716c61012889c6b521d7028422a50df8926018420385c91965343e38483fd19e309fc8214cd78f361012587c3a708021e6e3cd881f0f6a12ba570c41f00c20e9c2004709817a067e250904280ef02f403a819f01e203e407980fb19b60ea41a78be1013601dc37684b121d61c223a9c30b0c162b02384c6ed06e6156c33c866d0d6e34a486f8fbd19660cec18590cd1582182c69b46ed893a) (ReplayFast.packedGroup 6 0xb1c4018c1517f21cac0a6445181320ea48ab841f00ee128446e848115da0b5c1728061186e0b1c3b680d108ba1c645de881f0e0a313c8a389ad04ba01fa1d4c0770942237424d848101c22bb416b80750d6a1adc1d48cb113523124165809715a10ea603b84a111ba120407082d700ea1ad435b83a9036a00bc1408451058e11561658ca488a30e9c04c841f15da018484543a980ee128446e848115da30d416580bb0b8e313a0cfc07700ea067c1c1d063187d067e03b807515c22bb40cf807700ea11441c190a720c6311a1c1c2d715da067c31f85c107520b1c13080770d5e018435f86b50d7a1adc13f8ff108aa027404d8c351892313c23d84830872095c46d838313ad115635a8aed033e09fc7f8806f08a20b5c31f85c107520b1c04b807700ea018486680ef11ba2b9c08480d10e32207c3da8455196234b42148c9e88ab2bb403b86af087212ac2148c8088a30b5c576819f0c7e17041d482c7012e01dc03086b507fa121420f827f08aa237406889170e321c7440f880f0f6a1e7c84684ab189a34ac22b809d08a12bb603b807501f62b868318c4a833f01dc25088dd093e126c24080e701c20ea4163809700ea018435a86b701a21c744078729033e2bac5708c4b045606d4613810d023605346044aeb80ee01d403086b50d6e311c11581b5184200bc086811b180a05a40a5830722712b8603b807500c21ad435b8917189208ac0da8c23021a046c0a68c06833f0ea404b82c700ee128446e848100c2034438d88210de2127c24d80e115d62b84659819f1a512bae04b80770d5e01d403086b50d6e311c6578d19036a07e421e810d0236005401d8c0495c301dc25088dd0936120407080750d6a1adc48b8c4919622b4611581b51846043485f43a980ee01d41d4915720c630da563d08f0e090ea61d482d700ee01d435a8ac704fe18fc03783fd1fe217048a590fb19963294668809909060b2c21484e711ba327a563c3a905ae01dc070849b0942127c563896d13522374165819f8132120403080d10e3a203c3cf8917033e431a4b6c07700ea1ad435b8c4712da331a563c07700ea1ad435b8c3512da32924d4c07700ea1ad435b8c49199225b686281b4922f01dc35784390ed923760e481cd185208ac626476d8132107c030870981a22f7438c45299992454c64940bb80c2026437c897480ef02ec07c80fb19b642cc03b44378f2a1e4c1cf43a981e603ec1d4407780ea01dc05d80f901e603ec29486b50cea19b435b8cdb1a0234dc1d4834f0dbe2be4698860b0c6a34a457b8ff1093210dc2f346eda12e1e72294c0bb01f603cc07c80f100ee01d435a86b719b634045f083a905ae0d3c04d88dd01de128424f89b7017603ec63c80770d6a1adc039913512d90d461a886b50d6e32cc0cf863b15ed0eb617183928337463456340bd869e0c2c55c40bba20a01d405d82d3017a12040cd83ad033612042458491086f1ad46988d291a4615d20cdc4810d6a1214244848315ce414c2ba90a71a46346205ec0bb05a601d405e819b038a448c874419b817a305c0cd43ad875a410a0cdc19b017a02ec169915700ee10dc1d68d0119ba2baa186c30d19a510de3768351086e340436f89a8886f34dc1a8c49f1a39066e05e80bb19be02f405d82d322ae01dc04a807500c21ad40cd84371576034438d871d1042203c3d4879f1a021c2448b83510aea348c5688b63074e2c342944709812a02ec8ab82d3017a066c66e843780c218fc66585c11a02343c69a82c70842434a0cdc0bd0176455c04a806103361c2455d80d11a021c6c41087a9017a1c2405d915700ee02545708351093210dc5868d288e131284698419b817a02ec8ab807700c2066c68080bd19b9066e04a86b50d6e126c6948d0116da1db466540bd81760b4c036807700ea1ad435b8709017a0714874810901de066c47040bd817a02ec03a82d321312bae8ab807700ea1ad435b89a90aea32b46918fc3069e2be43058fd093531ad435b8d1f199a34ec7f8834f135234aa05ec0bd20861c2405d82d322ae01b403b80750d6a1adc8538cfd198e0d3c63888e1191d245e38e880f0f3e1c6c41087a90e7202ec8ab8077012a01d403086b506a215d4691840115a2004482b435180ee025469d8ccd06a22c346954455883e01d403086b50aea15dc66b40bda0861c2405d82d300da01dc03a86bf0d6a1af405e8c6b021203bc04d80a117a611ec67f838188ba245a05ec0bb05a61c2431f85c122ae01b403b809500ea018435a86b708aa042407780a111c202f41c080d088ab107c1fe8077012a018403886b50d6e1b6462e80d1069e02f44708aeb08a211541ea84328e1302ec384908515d92c361d390bc8e131c248214ae1a2ae333424c8ad18e3a203c3cf915719b23322384c0bb22ae01dc04a80610d6a1adc250849b093e26fc3848cfd16d2331c68f8d190edb0d3c1638af901a2181c30686dd0e36208439c876d034526fe0e281c71a051c2604a80610e1203444df8ad1058e3392568c0bb22ae26fc65f4709937e126c20f870919c926fe24f84a101760b4c036866d0cee18ec1248721864613ea36ccc6b058e317205ec71d101e1e7c38d88210e7225d455980bd19fd02ee03a86b7210202ea11dc23b01a10eae162905e817702ec68080bb0756120439090cd0db2124c69b47218d6a)) (q (ReplayFast.packedGroup 6 0x1dc1c180d701c6037403a86bf0d7a0ea40ea819d087a0d3c2218b8900960d361a680b88887075407480eb0c7e035c071807508860c2c5bc804b08a3103404544438d7e1af421d847500ae11542168fc4887b075462e419d8d7e1af423d8c5d069e067421d43a98cf219b40ad833b07060ff403b80750d7e1af40f183a903363f0483f826d00960d3c21d8fcb08e90ea635f86bd036a11ec21e834f075210ea21ec6b5199632945e6907f08ba0c2c56a415b80ee0e0c0e880eb01d218fc06b80e308aa056c206808e88771ad435b8ac1157210e455b438380ee03ac678430d83a231aa0cecc59022f0c2c607407780ee410a052c6df175501de35b8077013e0b4414080750cda19dc08b80db0942127c052819d16f9029603b8117093e128406d86b7013e0b4414080750cda19dc0528b97033b067427d41178d6e027c1688281004a452a052c095014a01dc04f82d10d6e09f414182812172454c867827f22da036c08b819d061906d635e86bf08f61ad435b9173184e2eec22e8aef06fe2b5208bc075022e2e8a0cec02f004a19e4336819d066606040b2419d804a007487a411780ea2e245d38b8516e60b2c021845d01ee02f686b80ac80ef01dc82180a5817a30fc0e488dd014a302a05ec1c5038626fc60e80a589f2067203bd0b100ea045c05e81b100ee02945cb8ce518d6041c0c781e6814b19e4336833b08a21adc1a780a51962308c697806503f2044c1858ac10c6a02ee8c9823c814b19e4336833b08a20d3c0da8107014a1adc1c1834f0d6e0c2c05d8acc8753066c136c52b22e60c2c65a40a5869e1ad435b88c5118e2ae4560843b0176182c21e8113197207e465d81510e56200c37b8765002a09b401b80a5050602dc5f6438399720e063058acc836b01d435b8b8916f21d4c5d84077817a06c433c866d022e0cec2288cc11992329460a8cd30616123c03b8cbb00ea2e3408380690d7e1af466580f7179a012c0da834d88ea10b404541b58096026c08380b880ef334c5b286b50cea19b435b8cc70bce01dc55f8ad915ba0d3429686db0c12180c7dd40bd8cf219b408b833b00ea1afc35e82d7017a25c461f8c4916fa30d46058c4b00d2041c185830d093e03bc04d8383036902f608b83a9061a01bc1fe849f09ce0b5c33c866d06761afc35a86bd017a041c077809b08f6110c67f910f1a020e045e944438d6a1adc1a788c711c223ac46d917308720c2c65840bd8cf219b419d80750d6a1adc5c48b79172e3f0405e43a985ae19e4336833b00ea1afc35a86bd171a33046648ca5182a01a4083830b061a127c077809b11a6233c1c1c47b08722332186c66d0cee067427d41b1a18225c208bd043061a01ac03a82d70362042408b827f0c7e03bc27c801907520e0c5be43a9821201ac0bc876c870701d435a86b71f82110c5cb4117836201d408b8fdb16f90d461c18164822f12840d8807506a2045c7ed8baa86a301d47ed8ba2822f127c867848103620c3422890b10a56045c410871b0f3a1f4c06883510ad215dc7e743838036445a1a8c52b093e433c2408075174e2e7c1d387290ad1045e295849f090201ac3d483a902f2045c6808cfd074e10fc22e86af17a5045e24084a107521ea43b087390a56042435a86b7069e304c1a8838315f2068c21f82830c3e1b743068117022a11748568b5f1f750ea63b087390a5601d45c48b9716ba07e41a7879b04e506c661781b109de09fa0d8c30d08a242c424084a1093e0ea46358c7518fa0d3c86786bb0d7e161c35a86b70a5606c457988210f3a31c463c83a70e53129c20041b18ec21ce4295834f036209b413981a30dba187c3068117022a2d847dd445580ea2e02186c06b08a242c403a8b8d19923294032845519a6123c62e8179061a1ca4068430d9992334c2478ca500ca1c74407879f061a245c66647298e52332a0b9c173010d245e27c8cc7074e01dc203445580ea2e34083806b05ae31740bc845504fe18fc07780190edb103404444559992332c2418ca500ca01d45c684512162128424f845501a21ca607b8bcd0d5f012c87e44559992331c1d38c37199a14ac2418075171a42c438d88210f5210fc22c845d19862f3402890fc88a3114416382c51955114622a8cc0875342c462e8c2f0902127c86780d10e3620843b087390942036c16b82f5050645dc1c1c26d0363003c0fc81a3196214ac65a419d894209fa03ac19d00e902ee05d8c2c80eb01d4882419f893e13ea0a6c097216901d603a90428177182c60a407799a61724652407580ee01d41c1807700ea2b8405d819f00ee06d40a681b104fe0ea42738ae6836301dc03a90a70962311c17981b087530b5c05d863f0b82067c576807700ea018433c866d04fe01bc273914b11ba066c19d822b186a313c165825713ad05361fe814d04fd06d635f86b50d7a027404d80a1177a11ec1c08c48829b01dc03a84b102120bcc0d88c2e817701dc33686770942127c0da80bb029a312a0dac0770942237424f848101ce038457682d700ea018435a86b712da311c04b82c7045606d40688c21021a046c38e8c05101e05a4394814b15d60c2c65740bb80ee128424f849b0cda19dc05d8c49029b08ac27d40bb8752455c03b84a111ba120407380e115da0b5c03a80610d6a1adc228822b036a00bc086811b048a17044ba80bb0f42) (q (ReplayFast.packedGroup 6 0x1d487846d9809e3f12357c0511f9518360368f9e8c1301d45d1456980ea2e7a294c0751735114603a8b8e888701d45c6440980ea2e221e0c07517090ea603a8b78872301d45ba438180ea2df21a8c075175d0d3603581d102f605920b8cd5f036e352a08cc1d100d605c408c427183a2079a11dc06b03a205e40b2422b8c620ac20fdce45036e39d20b9c06b03a205e41a8415b8aea13042a440878faa1e1a03bc037227e00dc35b838f006e19e4336807720a20cdc0ad810702e6027c0cd801d02ba021a0b9c15b006e19b433c8077066e07ec842810702e507ee08380370cda19e419b9051215a00dc0ee82d5020e026c077804b0cf219d433b82a521fa022c1088155006a02e420483d5078105ce828817321ed06d60278ff482e701340b9415b814a01de01b908505aa1adc1c980dd01c6035c03b86b7006e0b541c980d701c6037483286bf0cf219d435e8677036a056c02590692282022c0c48211025600d405c83d508e9056e35b803705aa0e4c06b82f5210a056a0dac037210a115203bd0b90336007422a8077010d056e36086bd056e013c7fa8077831243da01bc1b519da06d46728037036a02940fd81990cf219b411583350722027435a86b700ee06cc89380690cea19b40178243048e0364170815b011507ee01b912700d21afc35e81fb01ae022c2188474836b00dc88f81b483f7418c01b41b5806e11540ca912700d2021c06b9062836300c41fc419b8d6e40e2052c075172501de0cd8439183601dc1858ca880ef08ec562403780ee455c0528c4903620d346238067091606d46178c39187e30f403a8b7d020a455c61b82c7216201b40c780bb010e30cc00d80370096014414280d1177a310c60580f508c2072405e41b5814a01dc03a8b7d00da041c61785290096021c0c78c3c814b029467280a500ee0e0403a8b97020a01b40c78087009a012c8a88bfe82b710bc2ee40d180da07441918164814b44141c0807722ae01b436086790cda1af4084815b1576110c05283a901a20adc0259117010e063c19a8cf9036a33b2068c10905a60bd2052c34f038a455c85880750d6a1adc5d18bb1091e02943058af903f6139c4108b9f0e3620041d380d100ea2e9c07b8b730d6e2ec430588eb091e0424169806d05ea0a0c13886390ece17043ea82450f5a00748b08440875302ec228415b8702042403b806d00ea0ea45d185290096056c04343a980ee0e04084806d08860ea4294804b010e06441c0452982120b4c8ab86c10d7a14a405d82b705e914a608482d300da19e43368529003a006489c8245066a44f4296c1d101dd14a6084806d0322021a228c06d0cf219b4027904d222e0cd21d4c34f069a0ea403a8b9f08a20e9c1a68075173e2e9c5d7841d00ce0d3c163810905a6455c85886650d6a19d435e86b705ea45041418b850b7207dc8a48763101e1e7c20185c10c7e12847e089b70bda2bd2228c075174e042435f86b50d7a1adc5b9847b08ba236c5778fc103aa1284258444380ee0e048ab8075171a110c026804b17f206dc5e6444380ea455c5c6810900da021c0c78cbe887b07fc113443b82aa04aa1c0d1050702410a068c6b70df6034403388e70c1634921c0cc6b18ea01dc1698381094218fc2e0834d22ae42c422a810707520bd41418c6f058e0d3c21d843d18f231c464080f7074e10745e1840322821e7462a882103ee1d848a4443d869e0b1c14183a9038a034438c871b103e20843da87390ec209c48a4800f000a07dc0d18439017a10f42558c71083a320221ecc97054a2f8221dc34d09421adc0318067107e30840ef84b08753122c8b14383883a434a1c0cc6b18ea410c03b9157216211541a683a918ca0b4c08382f50506455c36c8381137e0e0c06887190e36207c41087b50e721d8421d8d31199614ac1a79149001e068a21dc9bf22ae10ec6668d391a3e0d3c8a4841d04e2003c2558439034510ee33686770a561c840cd43a985a61204245916a870731e4083806d01ee2f0c0ca90688703019c638434d893e429a186c2dd0c7d09b6034804f011508ee1bb843a836b1adc1a78380814b01d4052419d813e1b0435e86b7212609f203bc0772209056e0c78cec822f1c7c06840bb809e3f3203bc6b700ee037407481c1017630fc6248c35013201941658117036231448a990b904fa123c6198bbd0506010c0ad80bd01ee312a0adc45d1895045e61a82cb00ca312404c81c101d603a406e86b70c7e313c62585c10906045c8a990b9050230cc5de81f304a2056a08bcc491896120c07480eb0c7e1704627827f013230d403a8b7d0382067407b81171779067661b81f90596019403a8b7d13ae0344128871d187a30cc407804f1fea1d5c0bf823d0616302a0adc0f70eb502ee05d80770cf219b4186833b20ea01d45cb81e319ca063c19f41178096035c07180dd0d7e1af41a640bba0860e0c03b81c101d603a433c866d0c7e170408b8cb11a5a13bc19d8c23061602ec29482512322269a05dc30b02260b2c03281f90175045e03b80eb01d218fc1c180d701c6037403a86bf0cf219b435e86b702b60cec0ce915321720a0423d801d033606d40ea823b022e11445c4423b8336068421d41b58a5603a4075863f0b8202540e08c9b036a2f941368ab5196a34c469c825100c60b2c07b823a833b19e4336815b0676) (ReplayFast.packedGroup 6 0x328e04f82db01dd327e16f82429937043c0898e18992f1bc43834c938f1a0e6a647c06320f5320e02e8034990307dc145881498fb04140c8808898f31664352868098eb02cc15a4c718926170c2014c3d892e30f2637c3610e3931ae05c82b498cb3ea43704c5d8af61f3c41d4c598bee1aaa62ac5530dad313e3508c4d8dd21aca0a1c11b035904f60a1801b0279312e3a187d898870f0c2664c3f85b60e5261ec3b7082530e6313864e87f7189c36b43f187e2007c1fd4c338dd21b5a617c3b107e530b63dd87609853157c2bd4c278c362e02611c7bf0fc616a432d84cc984312ec26f4c1d86ee0d5a60dc3e909bd1e9e3d387d88c27208c3cd8612982f057460ac6a709f5304e3538334981f1d4c605c7b10c290ece33d85b90b6e01741d983f298130fa42de4c078d4e057419a4c058ab615125ffc37306cd2fe63a4876097db400c80e4be98b2e00d25f2c6d30d9219125f0c55f0a652f7640d901c97a71f042674bcd8d2240725e3c7d90fb61efc89884cf0cae40725e1c5970b2a00d25dec4bb0a852eee260854497630bc48734baf86de1b5a5d5d14307352e9e3ff874b03752e8e3d88752973f0dcc1cd4b9b8e962e225cbc20104f52e0604c809717012e4e89887f8971f44dc80e4b8d970a1d125c4c095012606ea5c2d13120392e062c6861496fb12d429a4b7985b60d848904b7580ca1e8c868906d21aa002c11b4b73813604040774b6d803608825b5c6d30daa11d25b4c5510a912d9602b80b883e31e9487583b103e12d8e02c822696c32d8c0e18b6096c72d8c74d81cb1da92d8e0e481c5039a3a725b0c1c7038a3ab25afc3a708422d762018b0d958e01fa57cc0630fca3f9c0a84af78d16089a57ac03f01f2097c213807e95e700fc20d8403158e01f2577c04b017108ee090823a95db15c4260854295d7075c09081ac8a7b14f436e4ae78b8618e2570c6811fbe00d42ca822895bb13042a6856b0a852b6608d8ad5839e06b2568c0f7008a1194056476f850a1dba2eac5cf0baa1a02566c59d0d01205e0848816958b03a40f343b987760ee43404ac1a2ca100255dc55508e92ae68378236956f200c1f94ab583ea4494837823495670b5417a4825858a07e404b80651049275e0bf81b4937f0b5c17a452d80d614b24dbc395135b0bec7f548e783c2239a4d4c3a3080125c602e83f292db200c1fb4917857e171431c48e785c63f5246ec5b30d012336218808c918b3f7c113483fa1de3f9400a42ad855a0aac36b4833875e0fca417c03307e920b6003840090571b4c364864e90530afc2e28fed046d2096897906d22d220923b1c763104f070c0898338904b08d413983071011208683783aa903f013c84d481782ce079a407c3a3080520360e1811321dd202e17182b3893e03ba157c2b30da60aba404c34b0719201e1d783f68edf0af40fb876f04dd201635c87930735200e1da83b30d011d3e1718394843308643a7876290031ecc3b047598eb23f940a847fb8d4e0cea3fac6a706650ce685d815086630cc433983388fe7044c0a840bd812602f23adc0650eb51bbe03386ee8fe3025c8a447ef81f6432a3f3c2cb19751f9624690c68fbf01647f747dd8d6e3fea3eac48515650a26049828880ff018403f407b80c201ea040c061010101f6030807c8107018404145ad8d0a16b22d7c6850b5d08d60328234815b024c056426f812e09ba0d1c0950345100e033840288830264220440180ce1002203c067080d101603384048473019411c423d80ca08f211bc065046d05460318150829f018c0a7414b80c6052a21fc099087d134e34384d289a31a1c26844cf8d0e133a139c09704e5111604c8444899b1a1c26645b18d0a16c22d4c6850b5116ae34285aa81a305ec06847d3902e20323bcc8170ef11cce40b87328f5f205c3f24757904e1d5a3d3c8270f5d1da641387688e87209c3a146f3901e1bca3a7c80f0e9d159e40f85668f2b207c3d347938f2a1e4a3c2c7950f091dae3ca876a8e971e543a547378f2a1cda3e7c7df0fb91f0e3ef87ce8f771f7c3e147b38fbe1eca3a4c7df0e911ec640487fa8f5b20243f747a990121ec23cfc8090fcd198641986608f3720cc3fa47898f12201a3ccc7890fe51e1e3c487ba8edb1f5440247678faa1fc23a8c7d50ea11bc641086f08ecb20843cc474d90421d3235cc82f0d711d8641686b88eaf209435c475390561ae237bc8290d7119864058660802b1bdc00a46f38de60052378c6f100290e1e1a781c5058e0e1a1d5c06507551ce6089806321411cae07f804b21351ca603691388e43027c804471f813e401238ec09f200d1c6e02c8ff28e33027c7fc444d8142113205fc09b017d16e634585b88df701b47d8424380da090a227c0a1089d114e0508452849701b4125424780da091a122c06d0489092603682488503027c1404279813e09e213dc09f04f509f604f827c86cf1adc1b345458d6a15122a3c6b50a8d152635a85488a871ad42a1441380de104a0b2c06b02c902260348088811f01a404740b9813602e205bc09b016d16de34585b68b7f1a2c2df45bb8d1616ea2dec68b0b79137e34684de811701a404546b38d121aca1b6c6b706d90da635b836886cb1adc1b246dd813a3e9a0d7c09d035d06b604e81ac836702740d9454b8d6a152a03bc43500ed066e04f819a8db7))))) (q (q (q (ReplayFast.packedGroup 6 0x2b2746c06f1aae3a147b990d71d193a166ab806f21a6355c20d84211d0a06347474e859aae106c21090c91d1d355e6ab8023002e43ec7424e898f260e62742ce891d0a43d40348d609d133a14034841f083a3592742c06f1d0a3a42256c45709593a1683d8d5780de01a474284dd1d12355a742c0691d0a3afc6f384211f113afe7428069083e3afc6ab4e8580de3afc74251278ce613ea03dc0f904a60afc2b38c8f0e0a000c03d512583f21d6a891c2c51901436616290d8956b093c55a5121860e0e5288fc831204d445e230843e87ff0afc0fa828d017a02b41ff871521f208da6f7c38d1bdd443e1269056a1fb009c00b868d0d160fda304c0770c1142ce87e90b2a0f7137483d50fd89fa3afa83dc18d20f543ee26e818d02753c6e78d841f1e2d43de6f584191bc142ce859806f1d2301a46ae8e9108523a4a859d0b3083e43d62108e98a16701a48598d609bfb10646fe50f1a1a2101a874c58d0c3616aa873c5930b7137766ee8dc4a1bf06341a450d7831a43222f2c2cb22e117862f2866f0bc13a2674284211d11434e869842708363e02869cf7308423dea867c41b1eed3afe01180170281390e75f81b71c850fee34583fa983712e42ab8c1aa19b1a4437050cba002409a85fc0e7004e42fa864c023002e04e2863c3a7087d43166a890c19a8606dc6bd508581c603540b39084a17f18a422750bda126378a85cc06f00d2378c20e8deaa16701bc0348d65083a35725aec013000a2d72858c41f1e3142b603780691b4210746cd50a78dd23912850c6270b6d42661e987650e0d16c631185b0a10b07a484241478292051c8435093883e10947b9508d8c5e1b5a119d1250e0a08cc2b34af387462bca842c06b20fe01a46ca507f9cda05a475047598eb208f283dc023002e04fa632c0e301aa07ba3ebcc650fad20f63c9883c9bbb09346ee4d538b8e354a6d3c2551b4d364e6c782551b2541d6036806920ea403c6d0507580da01a48388d8f04a23632838c25704be3b9a776ceed1b3e095c78f506f852e0bd27e6cfcd1089347603680691a3941a60098406a0cb164c2f14d098d9e3422831d09b003a090a82fc70b0f42107c200800700f9415e15f875a8ddf1bbc11b47758eea0e6a82ac28104f6414e17d905186de0d9a826c1f520870b3411b503d809603fc04448cd80a2233281ccfe30825407e24f8412a01f3bec1298eee961f0b7c58750098412090a803c52b03451fce0e187f2a00b018c0e5912e9ff7040405b4ff989860efc340464d858a08f2324c6490d8a19327fac1c902a13fce2a8844915d93fbe07f808a9fdb2eac8134fdb89360efc2274fd58ea61ec43074fd192ba04cc5464fcd826622827e5c6930d553f1625c8fc38d4e1a027d3c6211f4d3f06026808c9f7b0f2c7ddc58d0b513ec60ae86a70a1a3ebe2608543187a13ea7d3c3c90bea16a27cfc1d319453b562c985b6985f16e42db805d185d11b63a987a908d914be2af852e9d7b0f5c1f380348363006c0d842958c46085c17482949d6f0de41cd4ead9b763d1420d8f469d3b3cf47a4860b1ea13a6e2c98e69881a178a55ccab900fd39363418b8e9c8b1a7c35945b1842e16c271dc02b048534ee17282949a7332942bd4d258aaa349269bc7bb0999247e312891e9a6b18cc3714d258c52349243dc61d10f534c604d8019013e00ac11382b69a5f17dc7dc4d2d8136027c15a82af0c5e2212695c68306fe3eba5e9c8c9069e2f4a694c84f042e22ca692c0a1013611ea464c09f119234940db8e689a4b026c04f8e3a923f187c48f4d238c5e089a68fc4b5099d3446050809d0a9e3442452c8470266229268ece671aa2095c73d4d1988721852688c4bb0a91343e00c802b0441046608c802901ba059428788c29a17027475a4d0995ee0ada683c7530f3e16a2464c09f013a3ada0bac7b10c2104660ba811906fe0ddc4644b5f89162d7a5d1c5930d01233e15b8885803200ac1134781974618420bac88501ba037c1c681190052059406980a10f02233c56e81ed17a605d477e4bd38136027447cc8f91d791e0634a82f9028a1e02380c6950e0123e673781b71c81233e08c88cf028a2f4c47c470186264074380881c8f0306841aa900f0f01340e2af85309a03028404e8cff8982152267ec03900fa453c1444bd38d2a0be41ba901e823305dc08c48d797a61bda463cc2d099905de01480dd0306059208cc02901ba05940bb88d7118e037406f838d0136027408c83791d9a39340db8e8282ef33f404d8e3f036e05dc7364cfd813a3aea67cc2d9040e0912678c42704ba16944e749e1a0e2052a4eac2d319a9272e4f089d50792272a676c61f0c6a40f2672c6c30d76337e106820f0d013376340820f1fd5336e3e48cd98fb215ea66bc097057a44ba66ac1ff04892f6624583a7080e2f642224cd38b921012668c44f21d633362a88bba9997097c7a74cc98596073486a4cc783b20d840d64cc38d2e1b8a660c109197f074c0774cbb82120754077427985a20a5c1008278903f041440f4cb9809e0222418c831102132d67db86aa8777130c27b83bb0d0116be2c685ae9967328c077809d1fd532be6578346996344dc7d14caf83a6141c0f74b0d820238ba18bcb0d08090c3e1878659062d32b61838193067d1dbe305876e9957016409f4ca998be12aa652c7cf0ec1) (ReplayFast.packedGroup 6 0x3a0c74586df1d0d22863758551089222848cd51a78d061a1c54951a1839e079a8cdd1c10b0e073c0d6802f00460a045b791b0a123073c07748a18a821544224844b0d6a02841b781ab04ee1b5c8d091af006a02cc2c3847f0212017415c484b909622848d34b5d8d2218d42c78b5d0c2d3c4633791bc9db3204c813465d8d721d4c3c287b10cb92e4e5c98fca91bb1a447dc48af8d3e1a02450c5410aa2112c35a80a1086a11fc45091c3115e237413091aa915f22848e180a10892154423f854108961ad445788dd91ba19bc76c864904f216e276cc6c90c860b7484882b891bb1b243618ce50502039416880350572049c46e48afa382458405091ad0a8210d48d9868f0d3e098434388af238a470c8e086c9033246ec13c8b6f034e3c448d28a51155626745318b8f06ee466c76c82511dd53c4652a8a671552268455883770bee3c428d9d1c30d92339414082d1236d22e68bb82b89143154423f8449089602840d58277117222848da91b2917309dc0d5855108fe112c05088b907c20fb401a889398ca224a45cc55108fe1b24224844b014222e434382770356154423f844b04c2028421a83e3115e00d28dbc227057146d61f68035120b319448248a181420f8c45051b38d92028445cc3f7002e01748d991ae915f22bc8d288b8a34f46d48e091c3236d2c5657f8b15162e2b8c5898ac90bde469a8c6ca5914c629a48c985f52319471e62581b8a38b081c16c8280a387007400d828101d206b28e0c0d901ae0a0401781aca37f046c0a051bd8b263eba8dbc449109615448da86b508ae46dc14c8c50a3770ae41008226a36f028436b8283236e46e6168864ea36f46b45758281004a00bc10380ef028207040e78bf31782010463b8c7b18d2303462b80f7090e018c16580bca36b212c2a085510892112c35a80a106de06ac13b86d7234246bc01a847f00ba46ce17982b8a343198c8d0484b8892112c05a80b3109546c616e864aa35f09d40d480eea35b0b6c66381d9004603ba8d5ca8d152246a634291a49143228401a51a58c3646928d3c6351a5546962c68c0ea3471a445c751a180d601bc27d5137a26e409a425c29b0a821ad4425802f0356467e140919d85ba192232ec6150cba16341ac8a50a3374654348919890970a6c4258648a333464c8ca86ab10261dfc8cb861b183a29428cbcc1d14a94656555861b1561464e533861b14c5212e14d829f109645860e781ec90970b74050864f0d8618fc4259160a32329a48c690758bee264a425d0751095463e0eb84faa31b29a45338a63204e16345c98614a2c300d43518cdea0e322bc30d88b89a131b2c684505f81f6417a807d071201d0bbe07e82ee999301946644af983962be2573c49315cd20a612a88288e4319f4390513f821207b287bc61b22c13a460218e90a0c70b4c8314dfd884237f2803c1c7200d3ef630d8fbc9f8b1a347e24cd38926334a660c2d51981408e375864e98a318a432747f1858e1fc23f2c0670fc931260ed913e988f040c87b45af8c3616ba587c1dd161d30de1bc9022986b07843a7428981e60a2245dc0950d6a02646248ff1188e025c61b9157186a30ac62886750cda22ea7f7c6b50d6e06cc018906101d643ac0ec803686b70b6c1ad487b8c4a21ea025c04b1fdd14f60ed853ca2fb02e402b917ca3171e9422784bb23130ec426f5187803a007c8c2c27b01da113a8c1c5c90ddd45fe2a2867f1fd545f600f80531842114a8bdc0d901b609ec019844e9703128416e80ee917717242f388b4916344c435548a383fe090a44ec2fb0665225630c88bb0c4e22c45c087fd0f6602640498629113a11ac1e48895079e13fc451517985a609228bbc02f0036089a390c36706da0dbc390517583fe091a5aecb93203908e65ae8238a2e719f42f1517181f21bbe5ae86eea2df12848b6c1e10ae919360fc864ca2d701640a051639f0e3e343058f5ea2c30f3c2d75153883e3e3a577c6a50b2617723eecfeb052e1f724e4c3cf0796272207fc0ff15dd454625d8544a29f076c0a1514b8d02200c8a4c59b0069411634890450dc11c7e103871ea28f337c14051458092108c2d283d2a27f126429f8574a27b18ac17a5139803e04e289ac6a30bb9443e0ee8394a1f70b4c12250f7853643d602b80b6a1af025408981c3210d434e1d1848515a21c5486884008b5318842d450438b92410a83dc55709bd366625a84cc98cb366483d83491b3214047e68c649f571b847d5901ca15b07d488746fd8dfa409a652cca50af936666cc907b032601a46ce8d9920f6064c85647198cc613ea1adc35b0e31432611085bca1730c1c5bc4ed99dbe3b646638eb29b33366483d8193083e108478e50b38f9e1e4283dc06920f642e46f3507b9b32108420f8f889f23043c8774e85839643ba6ccce8500de36647c084291efd36666cc907a9f1f3e3c21284271f353e3e7c784291f2141ee742806f1e3210a478a4e938aa211ea746c06f002e009457b8c8c9d0b01a40378de31b3636660c98d5b81c603540f34d578cf6137a632c06f00d2355c74290b31d263a34034907b1ab631946cc507b80d2008c00b8419228a35927b9c5570972137a749ce851aae01bc03490f71bc53a3686b8d5c9bfb10746fe4c65831a3192742ce8d084e3a146ab806f21a601bc86b8e929d7f1a8c27d4e91851a)) (q (ReplayFast.packedGroup 6 0xec401a812107fe46f48c64e4184ee155c05083e909be046c01a8913877e16da45cc5570d1a1b5c37588ad1172137c484c11b1197140c09c48b9915a0a840738ff101420ec4875803501b604847898f0f0112065460948ad8036007c32ec1af01d643aa28cca77235229ca1ffc6830d0a2aaa150c55707be146408d84de808712ec2ab8545119611248e091b7008600bc0d3811b05022dbc26f82dd07d211bc32586c91171010e2ab86b50d1a12ec2a288cb0142470c0cc844b04c246c428c820f0402337c60480430dd210d4484868f23522aac5398a6314a21a0c1bb865d23322eac2f78a3d0d4a2a9a021c4bb0aae151446591c30a32112c224868d0d6a02848d88cdf1fd208041078c09035a073c0e091c1235a47140cc8261086a115c36b82990542244c347890923522aac4568a7314c6294434183770cba39047868edf1dd63be48cc804304a203d41ff490995621a9c48449138d3a0c34323490994ce295452088ef86ea2eaa465c44908960984050843503560d848d784bb002e1464280806d00d6155c48483e909be04e40c6833111de244c63291f71195244e632891291df31944774881911a22fc44091f786f22eaa484d1f7121a46946328908921b319448645198aae0f7c28c51f78d0622fa28cc4df0a3204e28d7c1ab04ee155c8d7803501660fac23f51f5805e00c414080ed21d547ce07480eb23b147c60ec8392a16742cc1cf51ef8062007c09f40e7804e039a8f6c2e5073d45568aa901ca3d70d2464451e98d320de437140e781ce43aa8f3c6a30bcd212e322835789360b748ec41e383c6212c1ab9197050203b48f2d0eb23c70efc1d885b6a32f083c10085b886af098421a91ab0d0e47948cb91a514a22a5c0d08b7d0fa21e141ab837714c5465e52a8a9b23c606843e88785232e464a8f2c68710461f1c8f191a50cba29440d08a96a3c7295454d81a116f9478624d8644a3b30a0401990ea90730dec05e47fd8d2e18d430b87fd0f620dcc41c47fd896a163c34b86170ff21ff43e987c305ee47645be51df87c23b528eec1d7024206ba8edc37914812e365c681b89ff3126c7fc90eaa3b3066482851d78b2647328eac50f0279474e12185e0a3a30e2c19a51cd8d3a177280ac50f077a00c434486b70d3e13ec7fc82fb02c91b762c78c0e83c7212c0f1849b0dba3c6e36386448a5f12d429747cd806a0c0c380c4c50d011b7624d844701d6036c07386dd239214240f346dd8c923fc421a81ed0e0207b414d847f052e1adc1b78c3304ea098436e85b90cf619bc13a8f1a8dbb404c1e191ab202a469c181905103321b7409087cd237b473427d501595362a8c25a852f202a1332380c29b08fe0f0c13b8ff1014210d401a81af07da0f8c02887009d1319ec27d470185ca1adc1b78c3304ea09848d58f13231a1c041b983950a4a1a9c0ae84fb0966133474487c4a37746945394701a34e09dc13a826120a2415433f82f70ce613ec0a287009e373c6c809cb6707293c6e1819051024213ea789ca9b154629dc2af8f1b1b3d2d9e2628161182920ee33d816102551c660b08471898a04aa0f1c84b014243ac01383bf07621c64238829b05e60a5c5d881f10b7a46f436386cd1076078a2d3c6330c89078e14b90eb077e0ef4013827704ea1adc1308435234e078c1af8f9f0d023c4c2d341e3a1d60ef4013827704ea3fc413080a1086a414482a82f72376078c0a29012907743ac1de83bf0d6e3fc441d835f0d021a741868644907709dc13a905120aa19cc1218b670c89169e21a826123561a1c87583b1004e028454d8a671546169c25a855f198214bc82a87c3148220ec61b51bda1d60ec414d847e88e3212c87583b1077e16dc13b884b21d6007c1138470a37709d48e980ee88e310d44258ff121d6009c1de871906de22bc15c8471014209d405980ef23764742789d1bd234e09848d286a3152e0c34553855f1dc318d479045a795362a8c554855f1a723b842d38f129e1f2a6c5338aa31e1e29028ddc36f0d6e1bac8e486d71f3e46ea8e8c36f057202cc8e891d39f3e07448939050a3a347440f1837307160d048d3826123a646f48d291cf152d474e54d8aa313422aa4558855f0bee447a8e8c27704ea09840a281dd20a2415417b9012a39f157c7835013a34e404c8e78701a34a2aac3808a3ca39f464c8c88a62a027299c5588a410e030de438048af8dd2193a38cc84b21d600c41d883bf0d6e09840cc836306c206bc0e7871905360a5c0f885bd115e404a8a1c39f22861aaa809c3b1077e0ef421a91a708fe1b34340868f202647343e6501395222a6c4d08aa915622df48098c58915f43ac1df83bd0d1222ba38cc84b21d60ec41df827706de1c6415c85b7239643aa8e6d1a50d4e2a5c54f8a3d1e1f157c1bc8f0e98671a2461951cb803e089a3e6d1930f9a297238cc84b21d600c40d781d706c60efc1de836f0d6e3fc42388718a3931bac2c347198e321b0c34086490d460c32605c6630dad1f3652f8a6316fa163460587cc8e331c6436b51bda34a2a7a8ddc66b20a146de01280e5050146d6801857c909715444258bba906320c480e46178b1e18d430b51b3840216f28d8c28101ca00d2819c6870ec21eec81984cc970b2e143c7483990721b8a5d5cbab1f45466e1f68e8b843e16f2450c3e10865212e450884a9d0f) (q (ReplayFast.packedGroup 6 0x15405c461386de1adc0f18613110230cc29c83691fd619f418082fb1f6e47d683a83949f6f035c075844f003e0ec405c82b70b6e089a440c8811522078c44086131f6d46d61bc88049f9718744024fb794ba469c53d861d0d721e4c7ea82fb1d6e28da5a8c749037d26b62f48fca9103078c44089ad15462d743458fb6935b0dbc0f18613135a2d743458b50a24f1ae43a581b896a31a1c21a8b5123462c2e30e861b150126b644081e30d0e2a9453f86910c3a2e3a440c1e30c2615dc585888114ce2ac41b7868b240e47dc28c8a410a7226b2440c577110141d606c80ed05e2113c15a801f017122063098b0b03c622045348a5b0c3a40c63488687171d2f7631a8a6491031a1c8dd8881150e187435c88231faa3ea418082fb060647f45218aaf0c6a47a2440c68717ba187435c8757194a204c2528fa31faa0c0417d83031102482c5194fd58e961e4c1b7836b06ca06641b981bb073a028c17282b497bb1a448fb8a3505f60dac0cc854117ba2d3e3a481b90266305c4aa4b0b8c26078c21a8b0b15460dbc3438a9f14fe186c5a74b0b83c62c2c7dbcab10d0e47d2585c61303c610d4585836f16a13b6630e861b16792d463438aab232a2a1c5a7c7610ea60f3c3d9879f08d62d3c2d74b0b8c26078c5858ed914c6296c2c683cf20ea2d4276cc68706de10d476c819918461a449028a809db30da47f5837305f62eac51e8c238b4e3392585c61303c60dbc36186c722fe06642a08b0a96a316a47db9026969f084c599c0a3056d2c2e5858b3314c61a1c83a8fd496671a1c599869123ee481451a4b33a3760dbc35b82fb0d4a0d943408fdb0d4a13ec19585e0961710d45854b2398463b62585c6870d224814492ca81150622c631a8ce48c27449c13b81e32412184c492920316462d445858691169e193c172839f13c61e3c2f888b0964709dc901920904c2483a492c1e304ee449c90486130d162d7413086c723f247f49078b5116662d244928b4f24162c8c25291b52061483e21a91a714f61b7454752098dd2193c14b85b91fb61912309d12703c6184c904520d82ba1492905c0a11d7a16dc2df83bf043e00d2904cab1240e299c34891d30c9d481e348868b16ba2a8c54286870d8e2eec0cc9205971e4074409881b0e861f3c0dd84670af9480e8fe90e700620a5c621844ea40310dc3ff51ff8d2245528fec5930b7216dc10f83b11fc6113a44dc1991775184e21a81e32376098413a8277224e184c0f18a870d22226c52d91d385ca45525aec6eb0a9a146244dd12704ee09d413081e3237610d45ae8c43089e00c444d4c438936192a5aec27704ea098421a86c723f2226e44d86138c3a1a1c36e861318862d7431991d29887187434386dd0c2618cc5778b5d8d0e1d843dd8c0f0cb62abc6218f0c9137028421a889b150e2d7454185930b6e3af461751f9899206ac2a2518995022aa455386dd8c3a1b72616cc2d09a5449e13081e306de1adc21a91ab0d0e47e4619854d0a16449c28791ab0d0e46245518aa9150a18848fdc4a5194946263439189234a1d845408fd10f760f1c26951f9886a078c130901323561a1c8dd91f323eb2aa454286910c422e3a8f9d1d9231e469431985890b1e44d455351e78d6e0bec63c51d9a312184a8e7c3bd089d46ee1db8497089d463e60791898c3a46a45405127a37629da809caab23522ac23a7c49b0c7d078e0f191891fe20dbc8c7912703c60dbc8098feb05f61d3c1ca82f10c91470e83c85bea24f078c1b791891fe20d941b4867f0606449c0d749b7835e26da8c7c0eb21d60ef4893d127231d47060cc8532a37b2a245468a5d146e2a2c5498a910abe186c1bc90e0a36f18cc67251b185f60e2c1b2512783b207748938feaa31f0d941b48673231d404e1b781e323123fc40d78031060643ac1b280ed202546b654e91952333157c69c518d83b206ba8c4c1e30aa20dbc8bf81a90a824624035806f01ca46341b28c15072946361b7855122fe01bc0358541224d462605081e3089215441b7917f035206ac2258bb118ea3c3c158820306ca0b8c32450038b1a186c2d5cfe10b553fa6171864a9fab464c89b8a689e1f2ec401a80b5056933962c6861b1fa931d65d88c7501dd2e363488b8c975f244c8754b158b2627b635186809097478487545198d6e2eba021c04306c6212c8f985570a3222e628a81e72391212e06c80db23b11a3e2fd85ef13d91466021836309fe47d41ab91c51dbe039c7f8855704c210d425c85031df204e40f5820d041e08047b9846f23ce212c35d86c919ca3f1415c868f06860b9428c91a9162a455445c45198086098421a85189e1b1a0c60785890b6d22b613b80a101ce3b7c7d0855704ea22b21b1c2770142010c0738edf1f420d8a77cc0a1006a04e48c44137826e10ea45ccb57239e2d4a1b1c04306c6155c13a82771dbe22b60738ff10a0622e44564edf8aae0fac484c0b508fd22b609c88ac91733fc4018830316ce43ac82880eb072922b605084df076200d4181812b16ce443c828451995622a8c54d8aa90d22157c27f85190bea15ec80186aa86c709dc02180e7014222b47d08043115a0d841b185570d1a1adc1b786d704ee039c13086eb1c8222e40e781ed035e036c01890ea9173155c34686d70dd630cc45688b9121210d445682a101ce3fc42ab80a109be) (ReplayFast.packedGroup 6 0x8642a88c230142184c8fc8ae10d6e4844224844b014224145f486e90d1615448e7864f22b241e431f847f0d3a0fb401a84c11fbd10de21b86b897d316fc2dc83ed17d148461ae861314022a4454991ed8c3e3e9e3488e4c98470d743098c230dd610d47d38a5c96771e4c59d4fa794022a44546861f0b1a3e9a611c35d086a308c8f64b3b96760e7a901c63317c9308e3748a91151a1a1461151ed886a184c1ae8a5d14022a445468a8b234e188c8d1cce5205718cc35c87931a721b7c8158648a2b345643275167a2ce193a570c5510d6e2b821aec2190aa20d748e486eb20662eec28481a903cd40ce084864e97470bec35283368e6317cc73d4637884639ea1aec6b70c2608642a891a323f218dc1ae89fb1746299a1aec6b70c2608642a891a3014247e431b8ae10e621a2c2a891f90d6e2e8c5588a7718660d74627833d13422584895807902661e3c399816e97471a1c2a884490896028421a861f0ea61ec46768ba30dd240cc8e74ba38d1622fc55784c10b26439c35185b71fbe0fb401a47318d6e1a2c8fc8a0d18661cc41aec4c10d3e2eec0d4850f02ca3ebc1ae8ba28e6327f4627833d130e252c03c8133177605bc0cc87310e8606e2819c64f0c660b5c307863f0cb6439c83c9032a347184c10c863723da184c10c80a10d6e15448fc8ae124061aa48fb921123462902908c61f2061480e35485510d6e47dc4fb91a385f6468a570c3e108fe16dc888867d114201bc57051ed8d0e10d44fd8a670c3e1d4c89b87b119da29948ef8a590bf6264a8d1c68b0a4a13047d891878d4e2e8a570c68b07c211fc2db85bf0cf619bc02a8ae0958b042456282f4918f1a1c4634fa78c8a193c31982e51f4d32ce08186488c6f184c31b82188e6f1f1439b816e8c6f18dc5058aa90c461a1c35c879314ce44ac4d04b8f8d0e21b62fa91368c6f18dc4368b8f0d0e10d46114b8f886a298c6598b8e996318d45574b8f8d0e281c51e83790c3e480a436c6870dd61ba44368a31232632c4534486d8d0e10d45c7861b234a339437b86b90ec2098489887930e961f3c8c3819910da290c5068379073921b643691a306f228ea8d1c6df0af521b61ce8fa313ed18de21a863710da298c3438c2290db10d44368cb38c361a1c67286b90c661e4c8f6864690df18d4550486d8d0e281c30f86b90f2644ac4ce46378d0e1ba431b9193234629a231bc6e90d920bec3438449086a2e3c30d91a519ca1ae413087930e96461c1b2819906e618dc1ce8a0c8c6f1b2417d826106ca0e241b991b10592186c37584570c6e0e760dd8287073918de1b9886f10da2814659863721c206ec0dc80f10aca04d405e4b8f8d0e2aac50386910c3e2e3a900c50b14ed3e9e900860e8433086454882192376184c21a8fa71a6a113c24d90c9239e098c54791a7241d3e9e10c8613086a46ec7d38a8d15261a1467286e90b4d461617286489f4f1a0c29c8a0114f62a34055858d19ca1d8437b86330c6a1ecc3d78a8f08d63e9c1e18a6d0c92178421982d3020e0bd22a0c3cf0c3a1a1c3b086f7234a1ecc3d7846b051643da10cd1850c26086434391bb086a2a14505862523e61ae43b087571a6a1dac409844f0936473c2a08ab0a41f1d4c904c7b119d9461e36386c922fd432687385e10c922bbc8854f1b8426439a69dc0db241114e630d920e84331a1c8c28613043234d422785390936098c78d80db0d722d3c904874b0d922a1c506917f0156461a29ccd35089e126c1318687237614e435c87610eae1dac40985419e362d3c36485408a7334d4227849b1e3614e269ac033003e43225a7c0ed01b6481a2a0c7b3086a45fc0cc8541169e02ac23583c30b6e16fc7ed82131a7619225a7cfa3169e28d229cc2630d161a1c8dd86b7086a1ae43ab87530e96204c3d88539177615041ae8ced162a2822676c58f0c6a183a29cd17f033215040dc8fa3026627dc60b894a84c7187c30e89fe843346148dd8613086a086413186c70daa14e41b48feb06e619f417d8b0b0d0e308c5558a07147a33b434c8757154e20d469a91cca407201453142638432184c35b8b0b086a098c7dbcb0b0d0e1d8467287b30c663edc1e7846b015628348e7c6e90c893ede5438be51865098e3438aab1502281c61980ab0d721d2c0dd819917ca151424d91ce843346148dd8613069610d413186d50a720da47f583730ce619f45858fb723561a1c10c91a49f6f1a1c50386910eae33b441a8aa71f6e1b8a131d1850c26098a8d5c687124a33947dbc6330bb9098e21a91bb1f6e2c2c1a591ab04c608661e7858d0d0e1d8437b8ce50f661ebc164846b21ee16a405580a903ee32042fb821884c72c2c8d5843523763edc04b868713fe098c67286330c6e191434386b90e96226436486eb22fe29fc0cc8d39194a15940dd913701ee17d438451ab8d0e2a0450380ab0d721d2c44d81baa30f06640dd5185886a184c1309185230e480c8d54b3b85ca193a513d1d9231e46943198589231247345554a1d944e188c3108a1c944f289c3128b3aa41f187c30e8a18a37346e413d52098dd203b4903c2f51885480e3099185230e10d48dd82611f6d47ce34391f2a30b00bc01891849f6f1a1c7db91f394162aa45428625079e02ac3b087b308d5461e8c391f3006643261df83b1219147ce22791971fc53ede34391f29103)))) (q (q (ReplayFast.packedGroup 6 0x2c2c1b791f909761adc0508435111a298c5c98a650d4a479c340844f0b36036c01a917d106e0adc1309190873b0bec31581e30a9e1a345ae836f23f212ec35b80a1086a0e744548a9f19ca46a443782610d4a479c340844f0b36036c01a917d106e0ada1cec2fb086a0e7241bc54f097616a602e805909bd0e76585862b0d723f54130902b23b108662af87cb106e2f84816819917fd078e1ce8a91043216a47908629116226dc0f14b8f85d23efa458cb8f1e41078e1ce8f210c5216a410c81e3151a1a147f884351a7643ac1df88b1236e4732458c39d151a2a3c34284351161330e31a8ced20ce330a7dbc627239d3c8610c87a50b5203ac2298ff120293c7e34486b705f61a843404a27944e09ea78bc6730bc53c4e17d836c9a6f028407680eb088e00d41ca830306c932d630d8cb51f7524163518b4e8b5334dc375839d043216a45468627120a24922d4c2191a6e1bac2d486290aaa47247898b8f0ff93c4e31491e09727186c67685e9172516a61ce82191a6e469c7f884350f4a114c075849b00620ef41df88b1151e3c4c35185a89e271a942ee4d3784320e745448a8b1fe210d42af8d370c4e3c5c0f18d35140243ac30f849b1e253c5e3138ff1086a1e9453d849b0c3a3c4e8648c59151d34de1ce8a8b04322a242af8a930d22469c21a8a8d0c36438c8d291bd0ec20dcc13082fb0f8647041b64c5999da419c2684c438c461d5a611c3cb1f7a34dc3f449258c4e24925c7c62903c52d467f08fba955b1db43d1439d84320e74369862b0c522ab25a7c2430bcd2ab63d280ed01d6114c018803304f6183a513c597236527fe1e584cc936f34d4875849b239d241634586eb06de14642aa87a508a603b40758c4300620efc1d8860f052e16f23d4c05d07ed134631a86970dc111ae10b8fb8873b08641ce846b09a234d4875849b1fe2432407580db169e1bac0f68a9b15462ab42af8f171e3e170c79044d1873a08642358687086a2a6c5548a0b23e6188c41187c70a5e2a8c2aa91c9120a14145588b8f14ed11ae1ce821901ce3fc41b781e30f4a114c07680db01d600cc01883bf0762183c235920b0b7a09b414b8c430dd607b4789446b886a08641ce81e30d0e2a6c5428aa9096a18841e786f710461d4c3e087c70f5213445be81b708d5249669a8b4f21d5241669d87fda1d61ff40f8461385f63fac8d881ae8b4f1b24903439d84320e742d381e30c251b768ac874e8c271a1c21a89050dee208c3e087c70f36184c4928ce50c661b7432247fd803e3fea36ec6eb0dd22a942978a9c8c273fc421a8d3521d6126c69d90c919da2aba2d3c7a508a600c424d80eb01da1a1c7f886b7086a184c2d3859f2352098430786d506de3eda2d3c7a508a61b7424d8ff1086a208c2d3879b0f651b7669a8d3b1555169e229803100661e9424d80eb01da3fc421a836f0c1e098451386dd239e47f4557439d8d0e08647f884350ffa186c4db81e3234a339441186330f8e169c570839d14be14bc32286eb14c10e7634387610e92208c3e387570f1a191436486eb073a27fa570c6730cfa17721cec2611fd60d940cc8373073927fe501852f1409169e30d868710461e6c3e38ce519da2a642978aa10dd6169a4dbc4350f4a114c07680eb093600c48d4826117ca183e0d7860e8ffb1a1c10c8ff1086a1ff40f189050dee208c3e087c70f36249469a90eb09362d3c86486eb19da2a642978aa0924b2a5c25a852f153e14247e884ce920b3fc430f835d140634d487580db01d6126c5a790c90dd642bc50281ed0abe3c823fec4351fe21e9407680eb0936114c018861320611ece5408ced21922a0a309c1af0d0e1874585826314fa43241b78a830ffa0984307c9b706d110de3198648861f0ba421b4219843218ac314830f0c4e18645008a7b151a02ac3078a930c4e2a343428a910c5229ec8dd8619086a1d4c67287a90c6618d42358a8f07860f2453686490a46178430984330eef041c831460f8d0a1a443ab881318b2265a2d4c4fb0a120592187c219086a0c3c31486270c5647ca2a0cb510ec10c3e10c862b0c5246ec31386d30da2186421a830f0b52183c3bb85410f651fe600e87288f6718a434386d30da2186421a8a5b234a1d843ab837904c21d243c6917f03320e723bbca8101561a1c53188230ec23ea43a491e90c6606ec0cc85e10e3e45fa307c60f0a821a1c31486271249183e34386270c32483c55345a9861e08643148627086a16a43078a350a8228f2307c30f043210d430785410d4a18a48dd8627086a46ac7ed86128c1f18a43138a81015618a417d8687217e18ac36986d10c321d843a481bb0332184c8bf8367093645ec1c58ca28b53183c187c2190c5618a48dd8627112a18641a58435140e27fc3fc83cf0b5227ec34c8a0713fe0f3c2c6868706f21d5c8c786f70ec2438c672877705921ebc3d984950c6643dc23584690bc2320407b822d22d24014187460f843218a43138435120a10d410c8ae10c32163c30787b10d0e1d4a570c6290c4e18d4482ca830a822a9a3fcc6290c4e18ac36586b7086a281c4ff89f7079e0bec2d486a50c26126c7ed844f077a1a02309c6a50c5246ec31585dd0bc20efc120844f01b60bd432445a98c56189c503858d0c5227fc30c90af1412183c3fc87af0b5217b44c3435d8c36187c503421986ba) (q (ReplayFast.packedGroup 6 0x2e3625a8fb29673007401983f294831a2c8c34a23896a340a50bca230c3a187c50b4a2396721894511491385d20e62482c86d06c922fe3419136915b1894542489986ce0da404f886c90df027404f836890db0c0418180348ffb0b4413d47b387d2184e1d8844e8b4f1a2c35b83010b2e1a0228ac627186512fe2cb859320710f7e31691de86c71e341cf42a18d6e00d4180914a81cf0ec4229402783c6009c0738515004e010c15087a509360d8c31583df239e2ac21efc04305422a141ef8aa90c42009c5518a9b08a60efc0f1868314ce1a442af86b721c621bc8ed43df86c6009c1508453076218ac48943638542009c2d342a1804e010c0f186290aae1ff41ef8ab114ce2aa41ff861314160dbc76f83630542226425f46138c4613fc4368a76897f137c30991f714810f7e314802703c6155c1f4847f01ce1ecc1b78edf23860a841ef84df0562184c45642a181ce028425f82771f41009e0f1854f05421bac25d8545035247e40138629117d0a8648282a100862ac4551804303c62a142a784bb0a8a06643488683240928263158518921b189c2df42a18086078c25d854f0a8a0a844868449089647e40508baf141211bc5ff8a0b15522ac41ff8b8d14ed2ffe31481a906de2ec48d782b49413078c2a791f9097618a45044baf8976153c31483e91413282426f4b8d8c4621b2585c6b710dd2a0e77e8a279e161b7c78349058a02078a3fec0e70d1a18a42ab87fd21d600cc018801f077a146c77c47fd8dd2146469d404383c61404021439d85a6191a021c1e30086039c1ce85158aa614543fe8453006600c400f83bd1df10e760218a2708a60efc1de80330f4a126c076839d1fe2078c3468435153a2a1c552861d0abe31644828aae944f0e740218aa503c618a451383630c52155c54e855f097e226426f847f025a028c2bd8c4b037d289e1ce8aa50086078c3d983ff23592496352859b0d0122b610e8d3721d600c4465489987d222621efc62903c63b7c0738e4111590e7602183df0f4a078c1ce804307be2494541858d0c360dbc22980310f4a03ac0768683086a289a541c0431fe20f7c3d2849b08a600c4492836f0c5603ac06d80ed0c1e07b45c6861d161629f453f90c90abe3b845414b8d8c56114c1d8803100662ebc8fe8b8c975f098434184352312098431584351e19249602185a707bf010c492802f006643ac07680eb07be0dbc13b860e969f1c7c1b2492583c6028402180e70c520f7c76f8fa10aae0dbc1b18b4f0b3e226426f86131a6e43ac0188924969f18a42ab80a101ce3b7c7d0836f175e226453184df0c262d3a5d7c6290aae02840738edf1f420dbc1f484df0c2634dc5d7461385f6184c08d8fea97273fac1b382db04f50f7e0f180430f660f7a5c6c683152e466454f465d8bea26f225fc67f097e19748c6836a8ffb155c314868d0ff92d763528394944f183c1308c0e8d5b1a0c35647fd8dd614643fe465d8cfe12f425f865d06d90e760758553073924168f38904924b140c77c45a788a600cc3d280ed04f600c407580db0c1e1b4c2d3489986de18a41d8846f21d60adc07680eb22ee183a437c2fb1f891ff62ab862923921ff4075839c8f67155c314892507d234d4364847f21d603b406d80eb144e02dc00d860e8f5f016c1fa404383c612ec2a78545035206648fc843500861ebc5ae8027150e18743d98b93113221bc5c68aae97272a1c3138d35141a113c05580db22fa45845df4b8da4121d1a5aec1e30086153c31383e90976137c8fc8a0988fe014c46547af83c612ec2a785450f5e010c1f484df025a06645c649b78c4e3b523d7c1e30976153c8fc85450352009c8dd8683008606643d787b29133189c44c47b3a376189c2cf84350ec2208c3a4879b10de34d422781bb09361ecc86480ab19da282244cd0e7043a47f2437c627037204b426f918b07de0ec47f188398b2e08742dc47af8c3a187c52d8a7f0d2222648fb8a350f5e407434888131022206c3a18fa90f9e06ec0dc90cd0dc615f402088388f5f18cc31a8aef1505010e0f180430976153c2a2886f033210d45068aab232a0ffc37b876120261ebc3a481b9037604b414584df078616ba45fd1c90a2a22e681981e69073121c2b280f7107122a68c2839e90df010c1efc35d1f4d0a8631483df0542137c029847e804f0e742278033004e007c28a8ef8873b036c45c404390de0e74224844b0c56078c2a784bb0a8a06a48fc80a100860dbc31583ff232a22fc53486b91e1e0c047ea486f873a18ac0f1854f097615140d4804310dd223617d838906c921be224862b06de0284437888d2326298c5d886910b1a0ac41098d2f132521be315868d0d0611245ae80a1086a21bc4548a9f176210dc672486f8d0611240508435136e2e4c8d1886e9727186c5a7d1f7147926de1b7862b05f63f541b286b9071241c463a49858a062612458c49b0c910e768dd862b06de10d41ff8b0b073a404c5348aab04c21ae467290751faa18cc65886730cfa0c0417d8b4e873b078c2a783ff097615140d4839d1162298c8dd836f0c5610d467291a90c662f74130907523ea0d94339867d06022d3a458cb0b035221bc8dd836f0c5610d43ab8ce523521e34319863504c241d48fa83650ce619f41808b4f1d6e28fa437d1b514790e761ff839d05f6078c346862b0a9e) (ReplayFast.packedGroup 6 0x4a8616e828086231a6c1188310a53f4a7c12d82511e7d4a7e79682551e493e6641e8eb69eb31a1c3ab4f559f323d542e18f589f33171c2e28f989d7706dc75d529d842e2aaa94dca3d042e27da71dce3b01dd4a6612f8082a52f00f403e52958492091419282089c0f381c2958e02a5270e9c2458402a52300e403e528b80364a2a947c2f906a94a360ed81aca0b70b0c82d82eea51700c41fa517f806600c48bf5289809e089c11092878c5e16da942c20705b2090a826c10503dd1e662e2904d0eba1e642ff5283801a004c3ad52818c3e18e2904c3b119d92ab62e18407155a18e218ac06300ca0c52509c2e10491262e509898a9437120c2554a13a412287c2f885f70bf6286c50c8a13221b10343518593136e44346255209931614042859208a21b0f9c88685e2a413284c2f985f91436482450c527f8266134a93ec55b0a852cee2cc840f0bc51f1659d87c48e6f1cdc26951718932113280dc05d23e905d63428174985701ac44c812100692d062e485c51f01190615f917086af2d6c3108b40802b0e94024801483cb01840f242999856009c1ab82990cd21b342a242998c86190416e849b06ae0a0413e80330532406c227527b813e026c1578848a28b11648a2527983963e4293bc09f05b203ba93ac48b074e1002939c1cb02a145462a79150a4e303e403f526f8efe49b63c691bca4d7066488d526988363e4a933c67d0cde0cda64bcc9700fd0c4617c837506212e7e5cf833aa4cb01bc036806b0d4a48dc33e833aa4c7189c1f28ed4a4c318ac36486430571415616e8cdf20a9497e2ec9192a0bf121482f42ef85860bba8cdc63123353eee30d8fba981318b46044e9181ea3a42912c54d244920e63178838a16f3fc401b423380ca08ca0a3c063028d11e603190b688ef11e43688476a4bb109401f807ca4b7013c8144c438d0a310a616c6871859406625a8133099e4064817525985ae32ea8b3d1670c89495e028808ca4ab02740508548a4a7058419b5251a32a46aa927c67f182549361a7852b11c1492e20892498c7644d2923c63d0c91491633886730255209e413873aa48716541ee85b6a48316fc2dc859507e52c0e1bb8a4696032c0431a8b02a47f19f43378334a47b175c340523b86ee3efa4b2c37712c948e60f08392a46f1a942f14fa1a4660ad24d9c6a51f4226ca91ad1c52466177a8cbd197050148ce31e8280a33f09e48cf52318b2e303a917c2fb206934de3538d36a45b2a2c6cc8a94a4570adc15c82f1050148a61338292a44f17c458052258ad62eea83fd07f1b29441e8838450a4470fa423f52218aea13ea7bec3dd097a137a380c6a30e01200604e809f1fd511a6252880108d13d9e7b38f790dbe3df243ad1a30c912106420884900f221d28fac0a123e9487e2ba8c49243b07841b3521b8d92191a908c6b5242148661bb8354a42f366452f418983120d2290ac0d301be0bd2909c333175e0d22908d1951f8713047e1520b82b6151a904c627136e34bc8735207a346191a902c05d0b6d26fe8d189be9cd319f41018e68a3fb075c090816496db00bc5b651f5876200d28f9c69117d9477e2298595076216f28edc2db0501476688980369987187466151cf8666060c19d51cd82ba40d460991c985be09128e1c2e30c7d470624e8412a37b0ddc1cd51b7a03e19228d9c6a7187d2b3e4e989eb094a277a561c6a51367465434049a795862b3a4d2c9b3134a269a8d8ca5704ce2ac28d7c41d0852378a8d6c4e91fbd46ae3538700a32b0bf48ca513780da039489b431d863a1a028d2c4f109ca1a028d1c0d901b618fa8cac2ff006926ce1bc837f1365464e17082448ef71dec01b4e418d2239027d5c6911f5501ee032807a95d30d240524acf95d20dfc5675191894a15f25eecbdd14cd463e6f58f6504a63d3a8c6c6a7098a0bfc34047fba2de15d40ef87faa06b1a9c81a518b82ba0cc28c4cc170a49461e1bb8352a2ff0c14401517d80b604fa561c37906ee2b0a8bdc1631829047e08e811f0d014526250849f16cd432617f83329baf432479f82571bad44de03580e307260cc287bc56f02c613ea864c25504be36ea223cfd303e2111c7ee50bf87962d42857c6a30bbd41d62fa90718bee2652833c0d901ae0e52831c349066d40fe16a8394a0671a942ef5015879e4052818c33f0d6540ae41e86e2a02b0f2c59050138d461a04801c59922913fee1ec84de9fc7197c298446b8b1a186c23548318d2220c2235c5f708d53f861ca82e305be17827dec62908fd1da63b4878c9f73130c2cc89ec945b188c30d8a2c8f2b03f425547118f2a1c427d9c2610c6618425a7c2fb169e22722d8c5b113413eb662e86e49e430c0c5c94f1b867a1aca3ebc7d70af53c3e3148c3299bb1adc66e8b929e1b085c49f41758ea616340ba4a1d8462172a159c06f05651f2e3e58bfe8f4f1e9c23445398a72287277cc68520053b863438fe121ed3b7e17090089cd316dc02e82209c833eb480e4d3b89321e9269bc4c30d011f2e3e587c11b3134d675e85b69a5f017481f83f2987f3fac61f836698231d5c6084d0389821a02676c499089d31662c98c5899631a8c7344c7585c2090a3fec2010ff916ee2c985ba98b3103489a4c4b8c4e439a607c6270b7122b63138f1a8af315e480e426384c622b45054bff896a14c25d7c15d0ff5))) (q (ReplayFast.packedGroup 6 0x27c31f80a9028a056c2e388d106fe23920adcdb70c16371a0a2cdc90c1637da054c0df0056092c0508df11ae637047aa830b11a1029e06f80dd014e2d740ad81710152051474485e3014e3494626815b02e224dc497886b0bf2245470389330abe37a20adc0a1013a4b6405381770d6a038406f80dd0042034c050809d02b6199436a85370d46037c06e82690cfa20041c9426981be00ac2f1921d0d0105de050809d0a9a1524338867b0bc6349470386eb0d6624dc43585f9122902a62e08569015213ac0b88d110a4e02846b983a70916026c69f802d00320274260840716d21e741fc8bcb222e35ba0b8c56901c2037401680190aea05c427e850507ee37f448a40a9814e028404f809d015235fc6e78d6b1ba614ac13440a98152029c06e81771fc202841908de482ef029c2b4817704d303747f080a1013a1a94190832b246e19ec2a58c4d125d05de1d3848b0b82037c06e809d080e1e8c8368395060e0cac3268d7d0a56370a054c569015235da0a3c4dd07ed02a60508d73074e02746b384910a56026c69f85c1028e111421f845708c202a49578d6e828f124487887aa815302846b9809b1a7e00b400c845708c235bc1fa851707f1029e2e085690142026c048809f013a230c2d18b9502ee051c0548b61014e34fc6b58d771ae60b1c24883a71aea061603380f7070502a62d18b9502ee051c070802d23b20374050809b0032027c04e81711a2206141358d451b9e09a40ad85510a160fe40548dd084d3027c0508dcf0136351401680190a3a0fdc1348dca84d705c468880a1013600b400c809d069e35046c3826b0a3a0fdc6c1826988ee37f4134426b813a0374069850f03d235ea0c2c1711a22038401691d901ba00840508019013a06140ad86d50aa2142c44c83f91bfa23620c2cd11014200b400c809f013a14742a683f70a9219fc6fe836d11b105c607080dd0a0e15d2053c5a3172a05dc0a385c1013600a404f809d014e35346c58dd3069e0b1c0b8879d21b632046d881b71b3e06146b14171814238341d3848b080d029e2e080a1005a006404f809d0922029c6c38dcf069e0b1c0b88407080a0e8c20a8dfb0a020fda0b8c09d0142361c089809f1b9e026c6a5879d0f42436c7f28c811d0a36bc0b881670fbd029e2e0809b013a1f943ce909704d6029c6a0834f0226401a135c7e50f423f9404f809d1afe044c3f9837f0dd9029e2e087e521a212440e480670122027416380a721aa03dc6c441478b82028404d8091013e02746a38df11b0237240a38d6d014e37d20a3c0a11be2026c6a3802d0032051c28e851307ee37f46f6847704d311844814147814237c404d8d4701c200b48ec80dd003202740ad85750aa2344428583f91be602a66fe845d1205029e0e18113074e122c2958af90fca2f643ce87a1212e2f2c7f29007087e43bc134826b014e02a40a34b958d3a31322d1c69d189a027404f8f13067a168c445886186ee22422d1c0190056089c04f809b1a8e37245ca8dab0516168c6d580dd04b6376465b8d968b47218442b927b0b460b947df4d49813e02741b783688ddb027c04e8d7f1ba61f9437690068ad34b546a485691279349606f80dd063e0e522b4c0a11c0624dc2b48d251c0e24849578915079237e26a4c69d189a026c06e8019013e00ac6c2833d044e36b46a482af196e366a6a4c09b1a92027c6e6828b242a212412d8dda9b0b170406f802b048636fc00c92d3013e37341288d8521ba43626c2c09f1b9a07e404e8d850136352406f80dd0516448c3f8834b1bdd4b5696b92dd25aa17b42f5850b10b54b5606f801900564b5443052dd926e4b6e2f6886aa55f00b400c892107f210e4688892e9c0f00b400c8d25255e10ca2b4c9370ad2038406e80a1005a006404e8e0702b615d42a88d1112420fe449483cf1bf1381e04e8d850142381c49792d98982152a705ce0b0b8a36fa96bc86501be006401592d5848a36fc12892d3844e36b2968c09f1b9a02847018e0b0c1624f48eb893897d318b45f44d578c5630ca604c55707d2355c60452cf8c3a1d5a946c031098e2da49468542a59b0dbc965827712094b2e01a81ab11313a2e31783ef1d154b2615b8103017140ae1bb902b23794b1e5d692c71a654b169628a92a57b109c21484211a1a4af468d46658d9a19940ad809d01dd4b1e20f8d20a58b0f3c543414f821e053a961c34119e94b062378b64a57f266c54f821714092b1e5639274a57b017440352bba11e1e5a95cc1c91f214ade2c58d06a56b03ec92e52b38402406a958c68914f14966013854296a3186c5a848078d161a3440351799e4e191282dc0fd20b5287627d84ff203d1a6e34d8a1c9427284c8bc86468a773d3c755830b1edd0ef61de853b21d5453e8a78542a4a3337c13d482f803a20ba90ec32704853d0631785b89e6b494401a4f2789424962591c3c70c4217d45914ddd83b648726d9cf271bba36ca793cf2704a6093c79a4f279e4e09647a052af87f214441fa4d7180c235c2358c6b1069135c603180671ae14ab60ff8b62826f12ec17d81ab026d4aae34686b50a9e1b5a954c55f21994a9e8ec83b1006d0d4e1bf82f906a54a9634389569d773aec71f4f698c5a16fa765cf690b8e3d0a572c097012a3b2a565cae506fe2b2a8c1c4932305426601f83a508c24264951c0f300fd) (q (ReplayFast.packedGroup 6 0x23c493188f490a7028404e8377183a1b8c3058ed284cb2e345be826506ee307430586e2909300842f887e510ce07ec2f7885b04d6217421c861d0d06483a420c4b913d91f9601088b30bee213a132c8f311fa0f7c47841fb805200640fd81411a22229a0fdc0dd01a607ec453826503d91c0e06e80d303d907ee4538021117a23240fd86070c16224434187030d221b8c1b9837711161be6050809f013a0da41b686d50cfe1522376c4b50266133a338c8a7113e22f421c81fb8142026c04e81fb1d81199647088db087223aa321c021109217dc2f88877189621e22b4c2211895148e48f887b1315145e7cc8c36851718a4322426b8142026c1f0847680430084461413b8d6a038406e80a1013a482a010c021005a00a400c802b0276142c81c413b8a1e140434e8c4d0a2e0064014813b114a15a406980dd03da008406f80a1013a0cfc13582f50a3a138c273854b07260a2a1c8c2c708f10a2e050809d1cde39e472d924d1ce909ae19f8517003200a409d88a50ad2148c0698089072203740f68021005609ac11384e314820c6c4278d5104ae097c73f426b8032034c044809b013e0abc6a88841051609aa2b4c0dd01a607b44644523881a0082145c28b050e39f228bc5071185099604e9224830b1a1467240a782d23a0a03ac4211f1d0086053807501be0374069809b0052006404f802b11860084350884f04ae09943218d2d227a1ba461982b70d66089c19e8cb70272061428b88a51ccd145e427825700421a8406980df04ca190c69686e90d660cf403a80dd196e00640148139227a30cc015809f01360adc11381851a1608a48328523013a344428b8569034210844834185803200a409c80df0452028404d8091005602741228323063e17044db84d9114a222c4648bd31c32398472e8e631cbe396424583a703920b1c0c24643909e008406980df05ea097412f80610142026c0488019013e00ac04e82210c863cb47998ec51e623924795824506460c7c24583a7084203cc2e08ea51e5e100c0e182c70df10996427825d04be008435080df01a6006404f802b013a1b2435982650cca0bd411086431d8a3cac18f834f1e5d199635086c90d660cf412f80dd01a6026c0148019013a04e40f38665054639ac71e81b71d71199606e80d303ce0064014813904ba026c04e83839c6e3acc0db8e6484cb099428e888a84cb097412f806101be034c050809b0122006404f802b013a0bd411086431d8a3cc47248f2b1e660c8c18f848b074e03cc01c8ea51e263cbc47581c3022621cc1638265210d008606f80dd214e008442b8853067e0e0c1ca8379013602740c988f88707063419f402184ae429c01080dd01c2034c06f8e3b01360cfc0c681930705190e06f80d3003200ac17a82210b47095c12f825d1e4514de04d8019013e00ac1578537044d02a638a90d124e9029e05380a91186106631388ae84530bec400411981c2027c04e8f1305f6470c90d8fea8153046405480dd11861a8411486e90d660cf465b88b7003200a409c802b01be091420c452391ca21542f9850b11b1147604f809d05f60daa20cc09b013a43046a985688707342c7338177836e38e208cc0a70152164c91b81770232230c5778643136e164c91b86a50b820384050809b012200b40148019013e0274359833d063e0c6c8ec8a4109aa04fc4528d591a7a35546ae8d5f1a9e35840e282c709160e9c0c2417782321a9406e80d3013600a404f8627136e312c68782b50d921b0446186b323020cf418d81e7148213544528d508233046400c809b013e00ac3138c4b18721b2415a8220823308a449e80d30032022c1ef89210c3a26dc1f289290d0e05dc172809f013a3c4c476923b120102a605380a901c2037c06e802101a638ec83285e10a3a1a743198419070502a6053852301c2037c46186e90b4602a431f811925a1168e04d809d0d660cfc0c681932189148e06980190116426c29188c28ad3390c73945378136027c31785368a3b037c0a2c0dd0729046606f80e10c7e00ac1258e0b0b8e0512053c0a70232147229bc36f05691476114893725b624ec07080df01ba0084069809f013a38ec2f08633088a0e541b68382888b19cc8b944198bc2027c04e836d0e423c5a1c1c8d50d3223b4815890084d7026c04f8e211c3a0a1471142699c3a16947144119814e0464114c0d30032022c291909a823324dc342893d0c3604640bbc90106e621ac06f80dd013e02741c982fb06d62e3c43e4119927a21ac49b809b013e027478988ed12020ddc4428119055e21f4174821704ce3caa08cc90105ca24f430d86851f7d029e05380df01ba04640bb88e5072623f41bb80df003200ac1228865044e36f41288daa82ef046405385690b8e05dc2f680df01ba00ac1c9824510aa21846de417781be037401588e3072623ec1bb82451b79046608c80a70ad2037c00c809f0056027417d836b045222dc2e3817710ee34a41228da482ef17b442741719b4e369208cc0a70ad205142e3893b0232056e06f80e10c7d051606f80e10c7e037c015824b0142370404f815b1b8e170c49c41198b8e02840168019013e142c280890b07ee10646e58dfb1c020b1424583a70c162ab2054c67301be00ac12580dd013e02741ca836d0152234c49c88eb0b8e0dfc6de40a98232037c015824b01c2) (ReplayFast.packedGroup 6 0x323420f8c9d11ea10cc47cc68b256241c453948f5883e1214152805716ca23ce3468457095605043dc8bf721e600ec46d47b788b2233c30587b717961102478c027094523ae1528c94916f0a9407d8c9490f30bc443c80f318a645045e048798cce22dc4758c5318da0a5c453868b0d121a34141805d07f2115c5e0887919f923b602d814091d70a9462948b785e20a0c45b48e580a60502467c459143522de01f868918a631dc8a0842517822b4438a90f300fa21e60b388788e9b0b3412b9082830f1a2c36782f30c562ec45b7809b119d054e344815321be054c63181870d1a04f20cfc1670279054e0118029005e198c33586890cd20bcc17881530692067c45b812b18321d3407781d9066a338c121894d0616329a3a6c19f0e9a1a240a983490d1645dc6448cef01f600c400d868d11ca0fdc6738cf119e922de34481530692318c0e8815305e6079a0cfc74d0d12054c1a488d305e605a460c827118c5054e34591770cd619a40cf81530256073c629874d007a22da46cc08104ba31fa45bc02f033e19ac33481530256076433186890e9a01c40e7819706820cec18381db0382059c08686cd0d861a3431588e30b0e23648c48415116e01f44f08c2491b3497c32248b7833e19ac334815302561d340e781db05e6105445b419f82ae19a401180291762198c36182f30c5623640cf864491cb1d3401e848100e200c400d868b0d861a34315841511ca01f438787870956115c1fc843291cb127c32248e381f6238663b819319dd234e344834917f51d36179801b11c21d3400d850d01151d365d2868d0d161d3400d803107ee2dfc17988e1030e234a3a6cb7f05e6006c47088e302aa2ddc03183070d1645dc5c18167021a008c014802f0d8618ac1418b9900922eb432285a51e4e2ea40e5814b0e4e1c4c3a68ad116e20a6c5c5809703ee1bc410d83a304a22e7492f8b8691c71a241a08b9091c3426c45748b78d1645dc470803d116d238607d868b22ee238c387878711c231ea471c8db18fd2386243803100361a2c34684ab08ae02e41fc8bc108ca31b246dc68900fa01fc0b3825d23d5236601180290cd61b0c3348fd703be076c09548d38cd619a443e81d1039e04aa468d14d0955226622e8c7290fb079c28f81ec82231b0c31586450d161a3417990fd07e207ec43e83f7006600c41d88af70282201c315802d0066115c36186450cce1a2417982f102222ec4240863b048a2264468887b01f612ac3dc90f3252e01f445bc03b17ed22665d68b9d170e171c53a41118c561b3423d829b074200c4016803308ae1b0c32286670d1619ac36782f305e20dac94681b3113204445d68ba116f62ea49588a730a5617dc4e6411180c2234407d88b71a42345c6018c45198a323404c803b022207dc12e8c9691a334cc64a825d132922de07586c301f6121425587b921a21f542e09166913307044738f2703be35c45bf88b7113234cc6678ae51a0a03ec24288bd858e1c2245bcd1b1a2e307c6018c4519f6331464680fb090600ec16381f721ad226663b80fb090a12ac3dc90d10faa17042e3824518ad21f6346868b07e243f4366866b0d9e0bcc178862b003a006402e80b5056e11ec24d80ef11324a82333c2f3082a21f445b86671a66343468d842103f62e9244bc68b0d9e1a3415b88a70f51199e45e8021112e22dc43e84150d9a1a2c36786c30d1a0bcc178862b0c8a2e9468692bd07e2227c15b866708f523261a48c12917b21f469948b78d1222dc21388bd0692064c63f48bd916e109c67a48b790fa225c5d248af8d120d245c848ad8d124b0a453c033003e342244bc41510fa09ac677487d882a21f42118425175a09ac67a487d882a21f40258897113e344c2148b98913f015c4034897a58e10742148b9c90fb1b0c3158645082a1b34345866b0d9e1a3417982f1112e0fc443e847b056e43f41d8849b16de0fdc00e88990501199e33386630cd61b3c037849f075e201c077901f003a48d444ccddd004d225e20a8d1308522e641358ce690fb1b34345868d07e2017423d83b107ed21ee0b381e710f30d24631487790ee3cdc7a7824f1bd521de43b825704a236a243bcf2504ba36ea1b5c36b03b20d92439cdd7231d219e4b2896690cb403c6c98da090c339a4111485d84a2095c6da485b90b63b5c12b8d8c90b709741288d8e90af15d409d80ee90ab143c19f4849824e06b22d1c25f218105c66d988490b4605c2427c245067521266d9825b04ba09446dc47e58d423c6a321c6210ead15a6859857a8a47107c20b8dfe84d7041c0ca808e84cb041c0fdc05101150466083808e804300ac00c80d301be008435487e50c4e2124132828305ea07ec1358865048a239408c822106824a7a135c2650fca0a0c00c802b0ad107ee13282830fca212400c802b03f615a447e41fb81a6037c132828305ea00843f2884903f61a0c32185fb05d2213c488826b0a4648ea427c0a1013e187c13386b91eba1dac21c9229115a214a321c34b01be0374050809f013a219c30f826707260ddc7b08ec90a564382132c84f04ca190c44580df01ba14741ca8d488c87006401582210c85099601085fb0fca099445e861d113e09ac44b4853921609ac48d4265917a0d2c06f80dd072607ec01085fb0d06208c87687c70eae20d442487e50d220684132885311fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x389a14cc6af1c5206440da8e1d009217f403480211e4e0e8c46c848500ce32dc0e781d11c32385c04a811308021e743b286f1228a07dc71682991c4117f63578e290746064446c8e3505de170c6388e230f4606d43b382690bfa1aa41a48e2491c3063c71244af81fa12ba46cc41f082e34f4469c6af1c511d3e2e080991c5a025c71082ef1c6a0b743a748af86463892456c41f092610123fcc7f901150ef624c83bc914f0c7c712489f812e449244cc0bb1c49225e12a8e3290fb0bbc719487b832a389243cc0fd059a094c20f91828f37386c3c4c1d51c611dc606185c504aa43643ae87890ee2182c3cd8e2c9053041470d4771922e1d6e24984951c561c762738e3084fb171412a871d012e02540058e211c3220a41b082db050609f238ec2bf00ca1d6c85690e503e607e470e82831c420d6c637871d06be2e4a3a6c5c50ee21d323cdc2550f35208e5868e1a8f3738bc1778e2b1fe2208c3cd8e26904707340e28e310a7e38623cdce2f05de38ac3cd8e190386071c3dbce1709f238c23cdc5c5019a14fc71881cb1c2e04846638e2121b21d743c387778aca12ba3b8c00100162ae23b1c0990906420a1bec34d1c490bbe3b1837d0ee20bba1bec37d0ee3097c12d8d3d0c03389470e80bb1c350df63b185c3083a0b0c07e848500ce2ecc176877108061e8c86887670eda1ee42ff860115ce4a042578c43104620d43cd8c2721aa0df42b2902c8ee30b0c07e876305da170c20e848500ce003420287a321a21d9c3b687b921aa180494084af06fa159487047638b861074242877121a2101238bc1831c490d3670d834d02f6048470c81c51c4e419c65747139c66094470e89d71c4905fe0bf8e248d9b17241d18493080d199e25c8a1c8bcb1794564837f15c517961bc83771579147e565837906ee2afa21ec4ed087912b63b187f0887b138c34043f98a160e96286834886d70dbc1b54391804a44620bcd1951825054e75d8e6c804b00940a988af16fe064c0128b9102a71b3434586890c56054c1a08c6303221abc3bb881f0e561edc47588b7115a329c677847f0b4a094423289d882a7054c366868b0c56318c0bc8c8903221abc39588eb116e33d4677847f0b4a119454041798cc619ac0da804f030e05e419b4271881649220c3c68b0879054e3448195069104460878478804b054c344834107220c7c13883070692059c088829b004a00f462d8c57049e0eac84e8705030d0e46138868902a60d04183834902ce009401e8183031a31a45f98c0d0392043c0a58fe50e16199c46c42718d12054c0c9834882fb025c1c84153822200940a9868d05e6318c472817d11a609c460c81eb02d233bc07d83a482fb318c0be868d02a6044463188e5053632f401282f307f112ae00e80b887f32fec60c81f7012e059c030828319de238c1d281ed22c207040ea81d3187633cc6718487058e44043f843a58aee1604679848707f21c143da84ad07490fe667981cb0e4a3e421d2c68b0d1a4a5c92e841507e2339a0c3c667010104460888bcf11d6064c5e04111822203ec3338025007a061c03e87070e26054c1418cfd15a2115c22e84ab05e6061c3338283022203ec012803d00fa1c1c3898ad119fa054c1d284570d9a1a34334819311320fe463644ab8d9a1a343348ce719d60fe61d8889e874b1a243468349027a234c0db8c63234230ea0c3c2f30d12059c1a4868d10f604f4469816918c6074460c41118cce1a2434682f311c20d24088813d11a504465e78cf5036e23e46318c3b039e21f2012c667112e03ec1d28111052e229c345888510f20bc428f88eb02ce1c5c0128bd524ba1c3c3c384ab0902121c2428be31d1a32ea012c62b0a3e1b0c32283a502221a2c02e822703fe2f2431588970d9a1a3414b88a707f211ec01288eb02ce03ec442887905e60bc424d8be70a5a061c6608257177207042f28bd08e2f1a2c34684570e2e01741fc471788ae059c07d8bd508b249745ed87050e2e236e24d844e8e2f423c5f591bb091226a45eb451f912e0e940888297114e1a2c442887902a61a3417982f1050623cc38b8465116e45ac60081b71882344c8b0851f11f122de34488da8e2f03ec344868d19fa0a240b38717069232ac45b48f381f61a2c344868d00ba0fe422b8cfd0512059c38b834922fa22de469878702d212ac60c84810a59225e1d28111052e229c345868d0c560a0c47988b7112e017420a83f908ae2f7c0798cfc916f199c1d28bdf11e60a0c07988b719f923ce3448167069233ba45bc3a5116e2f7a475c68906922f3a45bc457074a044414b88a702a622dc69384611a19236e1a48ce6916f1b343468669113f113c676845301d6078c0d68544822332541d28bc50072199c07987b702ce01f43878787050633f422b88790d161a34179845d08ca324464583b102220fe4646805b090a2fdc25781b70aee458461847b78d1247aa088c42b02210e9615288eb11ea0e9420a8425113e322a1d2c8f500de23ac45b82a50536321c04b809b10f201840a9868d05e223945fb803b11e6007405a805719160e9424f8f2724be32745b98c99190a236c0e08487058a41621d2cc87194246ec2448c91074a1eda479c2a505e602e464e88f500de23ac45b82a5013621e40a986c30c5623cc32284871e4e326247ac8eb116e0a94038815305e6) (ReplayFast.packedGroup 6 0xb3c39c432f88060542163c0c9057604340178829093e128424d8e2f1c5638c471682c704960c1c1cb832f1c2e49cc201cfe724e90cbe01780c905760b1c1258bb7176a0484092832f0656389c82a881e872f107c4798d3c858f20a424f8e2b093638b41d384a11c6238bc06480cf021a00c400d802300522edc5da85c11c661074201879d212e0b1c1a5886d200e234c0948e18858f20a42e0849b1c5a1284718849f1c56032415d810d005e05cc1408e21058e389c1cb8b0f060e238657c8e169053032415d8023005200bc0b980ef11c20a0471082c71c4e0914414890691c300a415d8023019200c400d802f176e2ed443684c5048a234e2e8923c8197414438f836c81930aec0118029005e05cc70f82bf058a388c71080c9176209ea064ce1f059a38d424d8e2d093e38ac1d384a11c620b1471082bf1c460b2c71380cb01920aec086802f04f60a0414b834b06c2387470c81f5200e1cec379803d0ee1226624d8cd0869b07341a683211c4d0a662e282cd04ae08dc3ae8787053121ee3058e20903f0b1c710479b84a649c23a6c16703dd03460688e2482e71dc40b98e2f050b10a471941739c5e05cc243879a8383139c71541739c3638bc3cc874d050a387c0e08173039e074c69e8e191c4e025416590830fab095c719479981f61dc23a6c7710b820a1470f81c101d603a4719874d0c7e38d23c4c41713511d3612b82cd0e9903e607c87719c3602ec69e42858f320a1239cc8a71c4d0a1614287711c690a1670b80e90e72090c18382691a7a386c0e781d503a6386464d8e311c4e0a14939473981ae007440f8d3d1c361e240ff8e1d007a081c71080970e72070470d81d31c4e0b1c7198e2f085203ec24381e4850b1c9c39790db22ca1f540f981ff040e387471087f105060a148088e228fab091492f85c11c5638cc248842108091ce606b80e90faa385c43d87391132090c00e817f82fe426a44cc7d511e921ee3ea8e1701ae03a40b3887b1a7a426c00e88af048521ee3ea8e1701d23894405832311451f56074887b060e09a469e87390ee201e471a8e1b1016073c0ea81ff19aa326c718925f0b8238ac93984910fa921ee06b80e9048600740ff887b02ce426c4058d3c90f709a439c481f90f6426a39cce331a7a07040748bb7176a207c12e825f1c6238747128e2311460c8c18f831b060e0c9470b8e271c36073c8088e1919360a5c39c8e210e4e0d3c84b900703461b7c71685271ff238d240fc1d51c35202e70e825d1c651f56397916508091e660e88e1a8eef13bc71547719c36074c71381d50bff1b7c718400d801a388420385c119f117f694280971c4114b61838242895b01bc01080ef19460b7c16a8e211c3e388c04b81f9101603e482b8771085238ba14cc2cd04ae120424e84971c6238bc716842901f61ddc3b1417d915a388a038c30700e2019c24280fb02fa1c14879908f213a12b40c18e170472387c18f8cf91c4e0a6471042398842095c2e3823882fb107c07d81672532020c94b8e2304ae387470f81ff22160c8c0be8e16895b121469e85c120d505f607d82d3083a00840368167090a0c1c18f83250636091471385c103922bcc714817d1c3a4a5c382908f0e4a1f54008814a82fb07245db8bb511f20174110810d052e05f47104299839223ea134c0bb1c35063e084852c81770a64712818f1c5638cc05d8e1d0bfe38ba0c7c1051c4a063c217808e82e7387c719810502e638d42568e2311c206d4047909b1c3a1054028825104d21e620b9ce1f02e6388c256ce3304aa0a6671981050322023c40f8e2f085e38742fe8e2a82e7387c0b9830700d238cc01082d7020a40441418e2f053238ac24f8899198223f42968e211c4e073c70b81f9095905ce0348e3300420b5c0b98e1720220a0c71782991c56127c44c8cc111fa388471381cf03f20c2c256c4ad1c3117f62fe88d2920310542138413075e38a244cc49f020a01a404f8f9f05ba389c077852d0596073c70b8e1906161fcc396906d113207d44808234901700842e385c51c56202c71a48999132387248fce350dbe1c7211ec1c900c60c2c3ac90d5216a43e4007823c8eb30024005875892370aec16982d51c3e389c0fc830b122f08f483b87f2922b385c1958e26905324544148d3c922b17647158e3301e200f4210825d00fe1c3445687731c460bb615e828505d922b60848e1a902b059470b4809857a0a1440488148477072c0e38e171c32386c11d88ad1a79183684788a70df6183471585c112231014485c4211c65241e71290a91c3924061288e3291fb01a408380ee91f7025c16390d491f3200c64148f59c4a0c8c70b48f3882e38a4028841510f60232475c5c71c6522b646c8e2301fa096401e807f0e0a423c4568e1f10f223ca456c8d91c4603f412c803d00fe1c343b98705211e22b42e088eb11e738d424d92751c5923ae711825901fa0b0c67c82ed050a3882456c9751c5a126c4568e3491cb04145868d3d11b2096401e88e28ecf074c65b474f803631f22fec3a311b2121420085a500920e8c3ce8765228a17f471645ff84ba096c69e82991c4517f68b2870f0f461d9c46c88e31a7a17f414c849b1c461d3c2ff48e381f601fa3a7c5c31c6a171c70f82e100da459438790d10042121403380fd15ea1d3c69e810501de07040e990d50582)) (q (ReplayFast.packedGroup 6 0x389c0e482d91c42025c0bf417b9c5e031471580651c2e043401782691a7a107c16785c1080a1e847f28243060e3fd439c40c18aee12a2006c02f0182387c00682df0a5a030470f800d00ca385c0e580731c32032408688af216a025c71083612389055e2e08244801b389c0628e2b021a019470b815724e61cbc8b290bb0182387c0e58063019222bc85a88fb0019055e0608e1f060e0194062855b00e63864094802f1d7e091a060ce1b02f6388c0628e2b02ae38d42e484f900ca385c0e580731c3203240b98495012e03043ac8e21047a0c1c7138361071913e60328e17021a0b4416a8e211c4e0c2c27c9272892b22bc0bd8e2300ca385c0e580c9021a05cc40b8c8e82af05ec71180651c2e072c064810d02e60b5c4578157191e0e1e0b3837d996e386a0abc0731c3200c40178097013238840ab8e2c82f71dc407c80651c2e072c0628e2b0192094c08bc8eb022d055e24d8281035643aa08bcb752506101a039c07302ae38d4011802902e60b5c457837d02ae38d40328e17038602540628e2b00c60324240849b0e4638b47179165074e0e5c200407380ca385c08b8e1f02f60c2c71383071c4601cc396417b9c4601cc0628e2b004600a40b983871c4603e4389407381f2055c71a81171c3e019470b81c3018a38ac064810d006203b417182dd1c4e3884185834f00e624ec3894157822e387c0328e17038602540628e2b0192172424981570e7e388c07c860102f634f418584951c4d1cfe0ab80c51c56045c70f85c900ca385c168891b1c41055e45780651c2e045c70f817b0616389c0ab872d82e60e520bdc0c50e5a38aa0abc0c51c56124c0328e1703860254064810d060e22bc85a4117805e045c0ab80f921f6388a0abc199022e055c017817b0e25055e0628e2b00ca00bc2498e3505c2055c125472d89261c4e0328e17012a070c08680c92169045e0cc80c51c560194011802902e61c4c1708117070f1204242890a822f019406281990e260b844578e170386025403180c9022e3f941c387f28e27491457085dd0cf604aa24ac2d505b6388c71080f904a6227a062c0c51c4a32b470d433986c23882062c0651c2e032408680c50902127424b8e311c5a38bc0e580990f3242d2062ce2f0e3a1e6401880c50826170426280651c2e03240868bb7176a072c24390b5012a1d6470c8e1f024e1bd2062c4951fca1c2c2178d3d018a387c19c8e23085611c60438e28867300bc19c82d308e103162178d3d092a3f94385872d20da1054064873b0e26388c06283388e27105406487d50e2601fa39dc2530f361c4e0028234892b019470b84950c9b072c38e449580ca385c08681508673019470b80630192043424a82d505a2389c71081c9012e0ce445790d489f341dc3264495804600a40b9837c891b22b425844718eb638d42ec8244870f00bc296437d915a03ba0bfc0c9021a00bc85a817b860e091a0abc2ff08e1049669e808795ea38ca039c73f010e45a439d90f903f20c2c3f8823505d20e1a032c0c9021a00c40908e19012a055c49780731c6a0b5c17182dd05c2388c7138e211c3e03e41a78065024a38ac27c8e31113238b4803848d211104960ab80731c6a0b8470f812505ba38840fc80c90036036416b8e2302f623ac11b417b84a605fc69e412582ae01cc71a82e11c3e01940908e1905c6389c16e8e21069e0b5c71180f9125e03b404a80c9021a00c43aa90f9212e24ec86a407382ae049471182d105a6388470f837d0eaa01cc2e090d90e261f5469e407386fa1d540ab81251c460b4c70f80650242386416a8e2705a238841a781f902460db44978095019220a48ad84951c56172482187131c4a34f40398e1b02f625ba24ac157024a388c09082d51c4e048c7fb85fe86fb048470c8157024a388c16a8e2705a238841a782d31c3e07e449780ed0192043401890db212e09cc0d1860b127104960928123005e2edc5da84951c3e0df471586f502c2091a1bec4951c3e03e444b8d3d126638940908e1902460494064802f06460df4123493384be38ca44bc15701b2006c0bf4495912e03e42758e31092a24ca300c0f90b9242b43004933925e01940908e19012a032486a90d1225e41b42778e2b0b9241a4821492f824238640e382c6924323648c18d3c82af05cc0ab8e2702c20e52366c9371c650b1e2758e3082af048470c8123021a00bc1b9815712421cf416384a1093624bc71842c792421cf40ab88af024238641b982c71c3e04940918029005e2edc5da89330b8217547158e33126e1b340e280c9021a00c41a7889f1277068c24589398a4e43ac716493782e6095412b8e2311fa34f2499c63f02ad24be7169007069e1b32494d0eb089e15442a24921915e048470c81c5058e387c03280950192045c4798e311242121427c8e2a9243048470c81c5012a03241638e1f00ca22bc08b8029004605cc240890b904603ba479c4871c5d055e0ab88af8f3238ba366c81f1c41055e71a81211c3207141638e1f00ca0254064882921aa43440ab84ef1c561b346698e29082a495c4858d3c9053048c0908495092638c47fb8e2a903f0a04828827a858f22bc16346f58ba6176c3404403a00e0d2c140437d976a2edc4698e350926170404a8e3308420df437a42cf805e0912163c02f0485032606482bb005e090c06482c71c6a) (q (ReplayFast.packedGroup 6 0x19441182e5060e001c70b806504d234f4212810b010e1c940a58167024a1c3c3c384af0aee07aa092c2690249021e1348d3d0e0a021a0a6c0071c2e072403280f104d234f403085670e0a05ec07c814d08e2388a0bdc82300c905360038e17039209a469e806501e20354069800d176e2ed407c8e231c4a0c6c19281171c3a00f412c828503c9045e0ff88f881f322b403240d180ca001c70b822d1c4e03c400681730d4e1f9c19d8e1905f606b2064c50b0691001e03288ad0eee001c38280d11c3e23ac27580c91c61001e0068173000e1c5c0b240079c46034470f8307058e0afc1348d3d04a601942488e1b161a2364038873b000e2b043ae40e580ca03c408b40d1801a0342064c491211e01941348d3d080a107c4114065829a38ac07c8065093a039471840658496389c07c81c7029a38ac03782691a7a01940648e1f04a605cc0bd8e170386072c70c8e31013a239c10d8e34849703e40a6824b1c5503e61398e21013e0534715806f02e603e465180ef1c4e0b7448f40f980ca032470f82bf01f209a469e8061038e053471584971c5a026412990e5050603b41398e21176e2ed427184ed24a109ce71781c7029a38ac03280c91c3e0afc1348d3d04a603e40308173012e07e444f8cd721aa17048b490f3007e38a41d78279187a407c2098e2d1c6a03b4305905b04e60ddc4128e2684f309a469e80650192387c1298e2f21e600fc714814d085638aa01fc03f084a238a125c1c9039a1eda10dc4ad1c65071e0e388f31c61071e0a681c082f705343bb4149860e00340b98167029220520a6ce2f00ca032470f82bf04d234f412980f9083e121447586ee81930324170918500c903260648e2e81cb039471240c980da019417282691a7a05cc719802104be10a407781c7029a38ac1778e3502f6128424d824b1c6238b418380c911ea0cbc93a800322ca1c3c03841c79c66019417281c71c56176432441c78b8212041348d3d0852019407c817305de38d424d8e2d12ea43448b287b90e1e12bc94c85770e9a386a032ce2300ca38ca072c34d0396385a062c2d120dd02ee942910b056d01c620f88e280d7093c0fa803d11c6086c3a8870c80cb09a469e802100d6170416780711c3e02ec4ea88af1c3a00f40628e2b0b86108471a807f09361c140328e2c818b0b4c062407180d600840b985c50b8e38d471582d7056501ae1348d3d038e01b470f825710c6071c072806b02e60df2035c6a500de01b4222806b066e38ac1348d3d00e238ba072c1c704f20394396427984d234f40368e1f04ae01bc71588af1c4e0b2c16c8239890a38ba0e3c02104d234f40068173176e2ed411c81c704ae097470f8e1d1c4a12c488581ff064a42a4240831b115e23e471482791c560e1c57942799c4e38d424e85fe838f08e471a802102e609e414c8e1f0bc2071c5b780ef1c4222bc16a809721b2389c87c84e70eb63324718429984f208e40108173096210447158ae11c5e09a469e8421004200345db8bb50f320a6470e910b03fe1a9447c8e2902fe00fc8b2870f11c509e601082791c3e02ec16989d51c3a22bc14c80c51c5503460688e1a862f0824122429984d234f4210803d09020c5a13cc2391c6a09a469e8173059a071c5b78e21115e436484e870504f238ac24982d884f309a469e890104d234f403f803f1c520ebc2158412838f0b341348d3d090222bc16c8e2b093a125c7178e311c5a10a43b18299038e07340fc8e191c4e38841b0827903ea387216cc4210ddd08e601082691a7a05cc16b8e2f01de1e64240849f093612847158e2d1c6225d404c87a321a241b411c82cf16be00f470e89d51c3e332486c8e271c4209e41ad836106be1f72167c2691a7a095c12e8e1f13aa387211cc173004238bc1348d3d093638b424f8e2b12ea459438787a320da434404c84a11c621204214879905ae08e470f85d7059e0e1c03e42cf84d234f40068bb7176a000c01f803d1c52387488581ff11f20c1c19488e0847309a469e8173199208e48908e26847b014484d423b875e0edc7148e2d0846233a0bfc485082e203a0bdc2e51c6a126c71684a11c620e5c1d3809900ce1e6424081ff040e387471082bd2116032411d414d9c4603e424f84971c6a38b412281ff040e3874710825b0edd03260e581cd122903165db8bb509c64a5471240bb82e61232039c18302ca1394278831c80cb423c93a400d8062031471580731c3200342408491091638c4716853f21d50036011802902e600347188065019238d425080ef1046386c0628e2b02f6387c46c80290046032471a800d1c623c9c711814d017634f44758640829b032471a817b1c3e003471880230052386c05d8f271a7a094c71140c99c3605fc032800d1c62008c0a68e231c5e05ec70f80c9018a38ac2e48029017632ec46c8d3d093207f4669824f1c5a1e8c70e876d052e21ec31c417f9c5e0314715817b1c3e22bc0648e1b017624820a6c0c51c5605ec70f8e1b017634f443c8e2e80cb05ec70f80c51c56019470b80c9115e053471a85c9047a389c16a8e2310fa38ba0a6c17b1c3e019470b80c9021a0b8c16e8e271c420724185814c82f7386c05d8d3d02fe17040328e1700c605ec1698e2301f2032416c8e21012e0b7c71381c921aa434406289111c5505fe0bd82d31c4603e40328e1705be) (ReplayFast.packedGroup 6 0x78c2838ab083c7078c249848d0dd60f3c54284ed0a1222e21e7c69108ae0f3c25644f18bf62682249c50514ee189c314862b15522a1450583c90bea124c40987e30b61124e34885f50d5505ee346817a879f1a441e784798c56408a1e7c2e50925078e23c80eb0d22123426584f107860f3c54286291576078c5338a55170a46f21e7c3c30dd60f3c5548627136e459a278c691203a204c3df84d3026614244b044ed8dd615542c3448d891a1bac32285071562156c257c6331f5512b61318e4c892b0fa44db4493a2aa299a246c627155218a4542850514ee141c55884fd16462a4223cc4fd152111c636486d322cd0efe17d812715a90e5e3fa8164871b163c31a85ca870f166c140437d85720abc1b792a086b70f84850434fa2f2193a161c4dd0585051e02d8146862f137409e42df866a0cdc16f8316869b07641ca43398aa23ec2196c06300c205b2192cbcd103a0c763c991bc861b1d5c936430b90aa0d0215ec42305790bbe21883f085db19f417f82fd1d7a428216cc61b217d0b5e345919b24210b3e1f08f68859740b441a82c78efe1f247f1835481ab126406a427d835a06cc0ed854284e709cc13e89d88587016c8f783f6857b11942d28b1c856700bc0198b3917d20fda14cca73050b29ac1e78a6c84fb272c13983c7139d09e602d896c84e727244e54269951e04cc4af425d88fe1544875847680ff01fc382909d07560dfc1bc8ade84b306642ad852b0a962562125c30d23860d9211dd14f19fd08e65fc902e846f0404119c0530171086e2af87d683cb157c66d8530838f12943d391908383013c046417f877e114a0bec6290dd63ed20bdc6eb18a905d630d817482e705cc7ad8f3b049e38520b9c85d1b8e0974794415990b63b8c6d0824f1ddd055e0ac82fb23a105361f5907a82971b1c23f41498b32103c2ee4117863608fc85492a7235623e207ccf6f1ebe0d3c76840e589de0cda06ac3b121d50346315864e819f04cc46b40c7806244e2043c1331511020e0e7904c80f701b408b40718c5e16f2032c3731c8100fe0da864e807b1b1c3628474801f19f43378332801b121c0e6856680170b8c65f400982ce04f483f4007823606ba002c86706f20dfc4b5400388ee18c47f8855108fd000670d800100ca042471182c11c4e0af471082c31c6a0afc70f80cf04d234f4001860d0e09000e03281091c46000c71580010582389c15f8e1f11ca241a001c0010582389c15e8e21058638d415f8e1f114e1bea000c065000208e47158e1b161a121c38e40018002001470f8003114e09a469e904f1015000e0028e1f0002000c0b38e25063e0cfa001ce1b0006020c38687730e0a423c0038e170386386400080051c3e03e4711800d00120c9c19680871c56002c70e80c700ca03c4176400b80ca2c3406c80d501a600345db8bb503fe045c714815702fd0026032800301061c143af80071c2e070c70c8001000a387c07c8e2301b200340b98cc71c42241c0fb8808800700040028e1f0012001c70b806501e209a469e80612156000c01e84791c3a0c1c0a64009801a025c04a80d0800b09a469e8173000a38740fa806501e203640008009007e1c1484e8235060e002c3af80f91c4620247108237000e385c0078b790466070c70c400b800a38740fa8009007e1c1484e82350002019407882691a7a01840a4800b0acd00fe0028e1d04d234f401e800900ca03c403f8e1b050a2c32002c00900ca03541348d3d001a386c586814b0e0a00fc71480050eba41b48b28071012e026471092b31c5901c61348d3d00ca001c70b8e1b161a03c48028e3109ce38ac20f882d00e10016004806504d234f403d8e1b161a052c382803f1c52017400287b50212388c00080f1046e08d42e0814901ca38cc715827d047610ac80f8e34800b09a469e803f1c52019406a80d3001a07cc002803500e20ebc715414b800209a469e80071c2e01ec004806501e20184006909d0016159c0a481c30756034670c80c7998e3882005c097012a002c7108e19217208d203dc0f91c46002400080071c2e019406c82691a7a05cc007807b0386072c70c8e311c362c340418705213a021c71588791c6a30d4183839307560ce2043c0070c9a385a041c065000e385c70d8b0d039638c407882691a7a020c46c81c080f703e471180071c2e09a403d8d3c801f001c70b806501e209a469e8097012a031c7108e19217241ca004c06501b6036406986cc800301940be800104d234f4004825904a6034470e81ff1c3d002603280f104d234f403080071c2e389c0e4800921aa43e485d80871c3e0c2c0a5800f1fe9021e00082691a7a021c01e8e1d029b07fc032812581b2090a043c001000e385c71381c904d234f4030806501e200242b3870501b2386c58688a3024a3872004c0011c4e001c70b806501b2035400680970132002c7108e2d00123874100901b1c5203440438705213a052c4518e1e82970c2c11a40d180ca03641348d3d04a6090c70f408780ca09a469e803f1045002600080071c2e389c1348d3d04b2002470f830b10a100262fe80019c4e01940688e1f029a021c7148823001a025c7108207013238b403280d5203638740048001060e001c70b80f91c46049438287251fe904961348d3d04b20194078828500fd021e032817d029a00240038e170392)))) (q (q (ReplayFast.packedGroup 6 0x293c0998ca50c6e30b2238cff308e1202628790308ff719f416f40c98daa1b3c36086c90da60f8416782ad08fd01fe06485730ae20dbc03f84c10daa495436486d30ff603242b884708ff74564327839324ca2ec23f8c7a70baa2fbc32347d5968e186c5a447c5a07a495c23f479b9762191a1bfc31b0889032603f86a709821b5492a836f0d821b4c5dd854315d6305403783b701920dfc28587c51f5d0dfe064837f00fe130436a854306de2eec5758c15076e01bc92a86c10da61e6c3e2ca4121ce087c8ca479b89821b542a1836f17762bac60a8497076e1a9c36984131f621e6c1a4923e8193032403f86a70d920dbc35987d70ee71dcc52847a78d9e1b0437a833a819320ac260807f0daa03247d8836f17762bac0c98195182a1b2436982a30f4d1dce3b98aaa8f4f19142ec87d707e9032603f84c106de1b545dd8aeb182a1a9c36486d301923ebc3eb83490a0e07ac32782a304d619142ec83f582b226721bfc36f0daa2eec36486d317de3fa48f842f99372186c4dd407f86fe0dbc03f83f5071e0be41bb87c50f4e143c1928a428f4f28dc09e87a712991f1651b85070a1204f41a187c512990be61bf836f00fe0fd417c86d50a2e156c5dd819924de48621bfc36f00fe0fd41c78a3114ba0dfc3ea8a690a1e141c09e89510f4f07ac3d347d594620dbc03f83f50d320dfc36a8831203a156c4098bbb0efe49aa3e2c1331d051ece4d38efc87eb29141c783f5149628bc1bc8bab14ae143c09e81eb129e1e9e0998e6e87eb141c51791f714ad0abe2ad889a80ff14043e2836f0ff244dc36086cf0daa0fd43ae87b30d4e130492a87a700fe05343ca8035232a05e419b812b048247c203fc7a70ff21b541b787c50a0601fc3ef87d5055d1f9e37a83368fab1f543ca84e70fce2eec783814303b20cc43f885d90dbe3c2a157c3f50f8a0dbc3fc91370d921b543ae8ff30982495436984fd0f2a30542b98bb10ff60abc05980b510ae192c17181788ff7428c8e283308f4f1f141b787f9226e1b0436786d507ea13fc3ae8ff30f661b2435384c124aa1b4c3ca8faf05be15cc8ca80b5106e2ec43d347f98a060d223f3c7d712b91f161a0836f071e01fc3e287e70fe3059c27e81eb1df91f9e2f287d78c36078a3e2c50306de1f123eac1eb15b248923e2c4fd000b07ac1c780051df91ece35384c105fa08243ca833687eb14043cc836f150e29241928a5a853b4a2c26f407f8a061e6403f83e90daa0dbc28084ff07ba130436786c109fa1e5426e829d0ae613a41fa8681109233b467f43f58ab60fa41f78593011a0fd44bd897d12f218d47d543f583d60d2483f429d8daa0dbc3ca84ff1e221b545dd872306de1e5403f83e907ba0fbc27f84c10d9e1b04369829d09f61a0409383f4853b1b5439184fd03d601fc26e836f0f2a13fc1f483ef0a021e6435383430f66036c044907f12e625a48fb897c80ff1b5427f836f0a02130426f84fd0a061e5403f40f586920b7a03fc0c703d613041b786d50d9e1b0436486d30b7e16dc15682a3053a1c6c337859306923f047d782df23820e3c8ba88731dfe38fc77b8ef31e02365477e8ee9008a106c07a807e8f6f1f1426947b586320e3a3d3c37d0c8d1e8e1bb88308f3713ec21585b68f3318740f1479589d62bac5dd4789833230123bbca510ee70c9453147718ce619ac33c867f228d0fd633e806f07ea47d410185b884fb09f42a4476f824e06ca3b6c1ed032d1d8e437900c871b1a5c1c64523883a148a3afc68d10811d76225928c8eb7187c914475989121e52129c25319951d5624590c68ea312143c441498d4605223a6c29f20491cfe08387f88e77155c7fd473981e64a4239bc03925451cbe3518b3a8e5b01b493b47238a9e2ef238ec06924b511a634384688e2f08048cf4713882e434a386c499243d1bee315922a8ddf12843fd46cd8c423b82347c6b51f85193635390f6897f165425f464185fa249231cc5f50d1d183607581ec8c0304045b245ff8d062a722fec0592051175e1698cba8b63015c1d8846f07e913c629f8fdc85bb0b745cb44ada17a3dfa233c377179a2bf2231c9e30bee2d2a0f1c4ad1562078c5518a670d22175c2af8a9b0bfe2a442d886d10d8e154454284670a1a258472681330f8a2f1c26984630af9119e23384ad09e22ac22d8c1e31546299c2568ab10b62175c2af8a9b098217f42a144f189e229da2ffc1e31546299c2568ab10b62175c2af8a9b0a9e2ef42fec027064a29522ebc1e3154615ec25691f31561119e2568ab103c62a8c53386910b62409c2eb88131036157c3a187cf153613042fe837714aa009c2a192d90aa206642be86ad150a119c0dd45fd94ce12b47f68ab08baf12b455881e321962a8a256c6e903c62a8c2568a850bae129490045d78a022a442568a8524020f1c0f18aa30afa1f643df84d30266143c4b045cb863a1f82256c50f095a2aa43148a670f8a18a40f181eb12c2142c2808a77152204f40998e7b09a6109c1e18d51038216fa256c50f134212b44b045c9848a27542cb85b885c31a748eb906521ce0b844514003854a000a2d8c55b03c62a8c8008bcc8acf3eac3198e4d0c321912296c4371f5513e667c8364895b142c53b850100f22a441e581330e6d084611f8210892709dc7f540cf8d0e033a246c6310a310f3e345908c83c7) (ReplayFast.packedGroup 6 0x2a7452b81a1055a078c16387430efe1f2432a878b17fe14c40968a930ca60d0c3ab861b15550b1e11c807f055a336455242ad80fe08e40378a9d0abe2a92155c23900fe01bc1558aa5153a157c11c82ab06de295c0378a9d034229a415682c719250ab652b837714d10aae155807f06de0ab45278c290fb21efc287894f0dda0d562808a4a859729b480c8952855b0aac0d086c90a160ab452c82cb14661f944a990190a0229b2156c06f055a1404157c50f055d0ab61b7806f00fe1b2428582ab034214b422d86d50d9e1b0436985010a1e117c0f58355027a159c72d8fd121ce0ab415181c10b463ae2296c1a10a5a29842808a5d0796157c3e5452d8a02116c2fc845f8a16068422f850f06a9117e36487e50ace07ac761445b83421b24165898f0fca24fc80c8501132d0d560d082cb129a406451b42cb86ea1df43c542ab80fe01bc155850f12b10aae4cc850b14de059c03c81eb05562a5c28085f9027a119c73d42ab82ce142c36990e70a0204f40e080871aa108e6155807f00de0dbc11c82cb149e29341aa850314950d565e38c28859701bc22f823900fe01bc155902f0e8a1f0468f82cb0a062972165c503059508e603782ab06de08e44a7895906aa254211cc36f0a5a01fc03782ab0472298454a8355a05e1d243c891bc847301bc155845f0d06068481782390e8a1d043a591310e661f1c87687e1203a409c196816f0af615f432b8659085203ec2b0855d0a6a0d541ac809908b622f22b3c1b3025200c433842ab80fe1944037856908be0aac3b78a8a88bf0c9452f42ab80fe1b942b486d50da606842b38a71133617ec45f902710261efc3e48d9916fa0f0c22f83cb086a29fc54f847d055616fa2b3c6c90d22157c2b346e58ca201bc28687770dca119a3bbc6510ad20c9452e46e580fe194428686e50ad204cc3d189508dcb2a2c099895a85970ddc37282ca8edf2a243d18a5c8ca31b0436a836f00de01fc354812d0f3615a41a184ff0ca2296453887a314dd19c6353876f20c2477407581db22f607643d384128ca312e436a84df0786078c3bb86830bea2d421a1c50303d613fc44984b909be3df460d83ef068619c432843438a0607ac27f8a3b146628d41a184a51e09194625c91951f8a29045e1865120c203ac0ed841322f5205630d89e2901f0ddc7f6480b86923c223d1c55f0f4502f607b80bc8fe3028c0dd456986de14b6522836f00de01fc5278a4d0abe15a4172852c8fcf206c3e78c288f370dbc3cd91f714891ed62c7869a8f3701bc4778695203a204c3bf911b0342297a372ca8b0abe2a2232ec2410c7a42ba1c9c39305aa3fa22e5c5cb0b6d19568178a9c8ca319f441d46418c8217dc2fd8afe8c8319744e045cb9786087c2df453b907234d2165c1a1059501fe284807e88e3037c8ca8470891f3ffc47644718d4e427c0bc4467810e25621dfc48f21690abe52f8951203229720d3c1a7129d02f622e80bc834f04cc52540bd890602f203fc1a70a0e13f4037836f00fe253c192896280ff0abc1df8a5700fe29321dfd01905af0c9454e42af95260c9452541a789fa141c0378a5f14ba29a44a8807f826644b2037c2d7055e1b541b7806f09fa1424282922515d615ac260807f0d4e30547d78349034d0df64b181331525069e09e8aeb034e21241df80d7011e41fc4b1407f827a0e3c1a189a712c63a0c5758ea91dfa05a456a874f1bbd01be1b7807f055e01bc353837d1f4e269c1c78467100a29a2233cce107eb140c1a1437d80de1a9c157836f00fe469c1be88051f4e269a1becfa714d101be03782af05ae29a436a82af06de01fc52b84c10a8a156c1bb837d0ca21b9462e8aa486fb34e4552406f86de01fc26086d524aa01bc2ad85710ae606b4011837d0d061d5c41a90cd0c6611c21bec36f00de156c157837c876f0dcc19a437d94ae29a455285cb0af501be1b782af00fe01bc27f850d05ae295c4058a9285af01fc7d340c99eb22a2a037c6d506de2bac7d780c9098213ec36786c10d921b4c3f884c106de2bac27d86d50a8646ec06486cf0d823ebc32083b700de10d4157807f24aa1b4c33e8127077e465416b80b507fe11fc5f28051203618cc2ec837d07ea0b942338e411f7e061458d44678eae3e9c0c2881308ce2c6a0d3c6cf0d821f9a064c4c10daa150c1b78aeb09f646ec1b784c10daa150c57584fb092e1b2436980c9081a459a064c6d309821b5492a854306de2bac27d806f076e03240d38faf0caa0dbc06480e9055e1dcc1b7838f15d60abc03f84c10d9e1b041a090091f4e14ea3c5c375251d14ee5218a79134617e429d465597d2164c41c901b0b6d032626086d50a860dbc57584fb092e01bc92a86cf0d8221240d686810f16032432a478b892e01bc26086d524aa3f6c23840c9881a032480546559f5e1754238c6c90da61e6a157c50706de11c4280807f055e29245258a4f0c6e142c52342af8daa14043da8377237a20143c6878b0ca219543bf8fa90dca0abc90c47b594b6298452e86370a16296231bcf590fb24642238c69f00fe0dbc36086c90a161404359850f0a0e11c431b87b510171a1c7ac878d0fb21ae43a5880b237a2982405c80b237a2542405c6d5026615ec15781b88f6b07ac09e84c114ba0ddc402868518ce2fc47e8838f0f6a290231bca4b03d604f4343894f148e)) (q (ReplayFast.packedGroup 6 0x19419d418784e61a9435481490a4a05741ae88a30bba138c20881870ace226437a82fb05f2190244cd1d9214a029217ccfa7064a0be42fb8a5086bb09cc354852502ba19043528bcd103a1e4c1558b9e864f0d740f14273864e18cc139855b1f5509ce28486a906920c9c31986a5113e176413984fb00ca493a139c3270a121aa41a4889f0c7a18ec375802102c6139419480ef04e6314408484ec84e71aa41a483f1113209cc45b8ce911a5227e31988698d4a39041b98331066613bc222432785160fc428486a90692226413988b7064e160477f432787e222641398ce911361a9444f832b064e21a4451c67b0ba613ea145c6eb0515227e1f8889904e63d9a44dc6a50bc20aac07248998bee17ec53948978ca2187458e489382c204e22bcc6910abe15e243ec6d10d8e191a27ac67b09ea48da2faca470bea2942205c63b0816178243dca710bea2a7a43cc23f246d21b63488bcd22aa206c12f90168987130c41d4869887a44d2433c55f21c5218e15a8fdf06e9032e17d81df03b6032c19d485da3ba0cea42dc6851a0d21662f88b2890af03647e3485590aa215c22e84591c9d215e7ba84651ca121567298f8508c23dda428c79b066d0cbe0e5810f065d21162a884d78982496200bc01709ad0c4600b83108a63005c2984533802e14ca263c017098d14d600b85348b4f005c2d345fd802e17f22ebc0170bad0ab600b82ac88e3005c23842c7802e0b1a29dc0170a750d3e00b834e85db005c17642b3802e0aca08bc017022d210600b90029077005c809482d802e406a005c017001505e600b81789053005c9664825802e2b0a411c0172595205e00b8bc2900f005c42b47cd802e1f323f5c01712091f2e00b8f268f4f005c8fa47a3802e48423cdc01723291e2e00b886c8543005c150477d802e2fa23bbc01722951dd600b8ebc8ee7005c5b7476f802e32ea3adc01719451d1600b8cc08e7f005c5d84731802e2dca372c01711cd19c600b8fd681df005c0774035802e00d232cc0171f49195609989528ca746ec2a546518c42186c58f452da1d214b43f546078bee17a44e845db80de1b5a1e8cb25202a2cb209fc23f2065038e1d183d080d315341fd40238a9e308200bc5db027e005c0718607196e01a40118d1d069214047e64023827e005c0118cab00db14041a4406980da01a40ac46078bb601b40348865027e356a2f5c4850801176e63288590bb6142c43445db802e1aa409f83488b9718c415c40c3818601f200bc017108a04fe2868892802f059c4498023002e172c09f85052109172e27f88928b7716ec2e58b590bf22cba2e5c5f30bda2cb22ddc9d313de17ac4f945238a4638449348f9a8b6b19f433986790cfe178c76f8ae08a47454c2918e088b4f1a2c35b85a70f99135e346811f09ae17f22d1c59703fe16e22b4c45d0511061e0ca818685eb28348d891a91555061e2ed85d90c921cfc034810708220b4c045801901de055c02581250a1e061c2dd85030a12064417a862b0c8a1b1c23f85690b462a1c5498a791556188431b45a38ee641d47844569953e29c453f8aa516462a2a2b3c6cb0d861912298c09d21210a6614c8a8d078e2a02296c76b0eb5061e028842d030e0654046418789de10b41d781870e7e46dc296842d00a204941d7850308b514b6216925688b70fdc1f9862d21cd061e028842d01160ebc21686a700a2201c03480d301b646542098335047e174c2b3412580d2013c0ff81870a5a022c09281c101a6036406d8cd50d4a116c2e98531075e465401a8155022e14d484a817888b701a402781ff030e14b4092808b01a6036466a845b0ba21b6488282270a62168c35285b50442012c2e58ab705f615a22e5c069009e07fc0c3852d024a022c06980d919aa116c2e886d9220a089c29883db1e69168e1ee89b28ad3021c7d0445b809e14b404580d919aa07fc22d81248acf425429a456186de0d922aec6850d0e2d3229acd371e6914b621881ff0a6207fc29645338d6a1a04263c4c9098e00d2298c04f044e164c944452da1f6117e8c9864888b707fc5778226887745ac47685bc86eb01541134359831a0c5a137c1f9058a09ba053c0a71bbd0d560d584c902550c4604f8b808597009c3914125824a022a163c38f10da30fa157c6eb0aaa193c23d810304d10ab631785cb10723af2155c6730cfa177a134c47b21ea11d20d3c1a7167a189451441a78c46188450f4129945a28a430f8b5a810f1b243698c4b0546193a03fc2ff087501be15582ad0a020dbc285807f00de291c529850f03d604f40d38731132101be36482ab055a14041b7806f010e04a40d08a99151209a43f28a3913320dd43ba831084d301bc156850b010e0684537807f12b207ac1558a99099604cc09e8731133104a652f81a11489021e15682ab00fe01bc1b782c70a02021c1578a44810f143c2ad869f0a1604a4043895f03d6142c4a9895906aa253a043c69f0a16156c09481eb0a0204f472d826903d604f472d80870a16069c16583559d8617cc22d42c7855a01fc037836f058d04a60d9906123ba04a401880eb082613ea163c2c7149e2a54280850f151640644ad42c783c60b1c280850f08ce471c2bd42c7858e33621a1c68516a10b1e3bf87c917fe14c429986530cbe1d5c303835906a90ab603f806f04720dbc36a86c114d2) (q (ReplayFast.packedGroup 6 0x45c001827c89f333b4013427d825e189c1d986a90d4e183413e86750cfa16542cb85652312156c418837309f22eba272c881056909f6354812f0c4e0ecc8508c2f16723ffc02e83f304420ebc11c91890ab620c47d583730c66097c324855b1f5618cc34882e50c8a1b1c13e84e522aa1b2a272c4e50af1183635486a7025e189c1d9868b0b7219d433e85950aca46242ad88311f560dcc319860d175d190635486410a491b2e91389bc8c831aa409781170006189c1d986270d1600840ae86410faa0bf417f82fb214216e421d805d0d960ebc8c4887d231641240f0826d0ed921f6122812510ae065a2f7c79b1f8913962fd85ef09ca12944ed45798bf617bc2bc84e490b3189c33e88588fab19f43ea487b804216fc2dc83ef102d21b634585bf0b72135433a867d0cde0b7a2b1c67d0ac51c6e010871a90d3070492b85be90bf217c2f885fb12ed217e4a085ef129121662cb833b2326275432347d58cde123a38dc035102e18e61ed90a08ac739a42dc40038006045c354812f0c4e1a2c010852507d212e460d86a71ed216dc02c871b0cea205c0b080f4891f0cdc24783348007140c010812f00060f6c1f6879b022e057435386270d1618e42d98641031a2f3440e87930d96168c8e783731c82158c1cd8b008d971e6c01a8535098a3fbc0954641a39a168c81a4639822e0084097800307b60fb43cd86a902ba1a9c313868b0b720acc33d8675239a15948c4855b10623eac1b9863306761836324860785a64a522b2cbcd103a1e4c097868b236e104c17280ed252a473c1b98e410ac60e6458045638bf617bc1cd89c2800704bc31385b70042158c40b85950cfa19ec7b48205022e057435491cd0442063409580032312156c6248fab08ee11d431982a510f9000e00191b68ac704bc31385b70cfa19ec7b48205022e0574353805509f2473c1b988310ab6305461e847689f3275422f44e58bf617bc4f4448f8b46472211fc0db0c19045e354812f136e312c02e85930d4a189c345802108c6139408b8525248612e458587a3089a209435d92a72092193c04490810c1219140f0917b047e497a08bc50302ba1aa409784e50d4a164c23189b718960174313868b00422ce41f983b30e5e052420791e70e2e090409281172312123c11081970472075439887cb056913964db83e909ca149227ac5930d4a1a2c0108a41231a01ec27a906289cb00844db8c4b00ba0f6c3cd868b0b261a9423184e509f20e4e31386b70d761afc8898393187211ec152911889f3164c352868b0042463421e807b20c913960ae86a5180e045c19d432d8c3a10e490742eba0164632173d1150c89061e263854a825f061c365812f0ca21a448aa8fa705ca1864811425f85f613e20b6c54d0dad04be0c38641060e1b2c30384e50ca20cb42f888b5179a20743c9881b0f9e1cd42bd839f10da15942b1825f05ce0bac09790b502d90cb60c386cb09ca190430386510c72217c5e6881b0e6a0cb440e87930f9e1a442bd8e4d0afa45541cd85650ac603f41bd87090c4a439227cc4f9175d1b2e0c386698bee17a47d3861b13e1194658985f1138119060c3850d095d139627289e68c0f251c2f889828af315e44f245f5897213ea2e9d151093208ea272c5f116a912be31c86070c7221644e7423b8976153c11d44638c7610442ee4453898215cc8bd43b781ae036c2ba43759286086c4a2418f8d1a1ad425d8680830f063c27f818686671824883418f830e14340c7432fa4360be20c7c18f0ab6061c206832f095e2b82197c18f09d6156c35286a906920cd41b9883086531b4c90d418f86ea061c3528021081a2d9c1db818f01da036c138863b0816128c3248599114621040fe913d0c8a1b1c3ca845307c624220c7c187081a1a94199818f0cfe0ca427d418f8666061c1ba83b708c61aa41a48241081a10543528307031e19a433b84c109ca3fe4609907d065d168603782b6865f04f47838f011d423c0c1978e6c831f0904352802122f613ec2d0818f11fa029463188d28b43441446985678d961b0c3274463866608fc1208187081a2d9c0108149226a00d433d917b01de021432484330e7e0f8c222c5391f4d0cce0c3840d088a0cca1dbc40d076e18ec47843b785f61adc2068b670d4a1aa401083490666090411f83b70ba2118c195838b09f603bc33484c10a6a0214219805722fa07ac0d7815288c70bec35b86a51826139446986cb0d861b3c3278025169d0ede20686a5004244d433d88a322f60cac5f286490e7e2d3a199c6a906921a942f083330c6601921bac505030d0d7644b865116550be615883750569061e0c384b90d1a1a9435482f90c6618ec7d58e410ab60dcc281834906ba176427d832911a64764052801f01190d760c382f90c661aa4281834910d10be60c38503179a20743c9818709fa0be457084e70d520d2432081eb144e0e6a17cc6a906921a9417c855b106213ac1db42f9830e052427e889b09721a9417c84fb065607ac54142f98d1a10442e9843d161647640529049011d061e0c3855b095e190434891d30c9109ce39f8648830f061c139863305f6190472083770be909ce0c3863304e61aa417c85d9231212cc2608bcd10223ea440987bf0d061d5c1ae84cd0b4221ec9548a9686bb118c3ea861b25522d0a17cc1870c6609cc35286a9241a) (ReplayFast.packedGroup 6 0x135451b417b8d520d1c2da862b02f501a62dd800523ee01a22aecfdd004d01a6034855d0d2a1aac40989fb0c3e13f47ac8a5c80d31574354834723ee1bac34a86ab10261efc4a885d3027a297409986ed00de2ff40348a5e8ba7189c0bdc06f02f516d6002855d8d5214461a3855c82f7154c0bd85b50a21172631580d905e61dc415845bba3ee15222dac8cd014915760f58f088a931a54531861b1c99147e4c9821713f514460bd8677014a137c2888fc089ab186c7ac436d903e0db2065c38b019512f633788a2895f1bac32544ab895e16ea138c02b04e1123e205877c827f166c09f44698aa21d72205c5950c710f96341855c87bf12f439d419b8d821af415c819b056d0dd635b87cc84b310d412c435b878e11a2159c2d30b9109c600e82b284931be441140158132005211dc86f185508e643787ea834b18ac0bd4143816a016c23f41178476113c07581430ba5031635a8d01091d02ee01b8ff101aa13ea043c64d18ea3162042c6c50d920ac2004c3e51219001600284ff09a90016001811709aa001417980db01b2192431f80091072090c3264009822e001417986490c6600242f28e408013002400280db01b2045c26a80d705e6192431f8003072a20ac2b3847900421a8c20685b506ca4a1413b872f0cb220a461592208013001408b84d505e611e40578085021614340f540058006001407680bb022e135400480eb072a08e416783e106b6021c33e823f018a15840d240c5818a0a7c4588476847317a405dc003000a03b426a840b0486166c13840098006045c26a800500120b9405d8691203a20743c98fa7073e08e20d2c6a900060d040d28efc8013135408b802107be0ab400d80b9006220e4001800501da02ec124862b0d2203ac1ca86a908f2193c4158649056a08fc363863309420d048cb91f91856143484d887300120dd21efc11709aa001400185e9017703b4315863b081619245f28243095602ea1a2c1a9068a151c33f8ddc868b06a42a4423994b618744e285f1163107c639f829706d50696001851f0be22692002c117047218ac26a80030d5200842fe82ad1072006c1ef8691048e17dc365813d068a426c0f580050606057c39f8c3f10e647f40d5800906ea07c4774415f860613140af81a50255001600186a9068a07ac01082ad0036426c09e800500122bac27788a10172054a002c00300090f7e41c864d07be4a143948c6a8bfb045c26a86cb0bd2000c11c840d0dba14142fe86510dc719ac2da46518d4637741b582770cb213ec0ee91fd06cd17f60f580030d520d142f2838f1df917a634885e88bef1bac8b345e98ca2000c80e88111f5217dc2f885e90bfa26ba2fbcaa70bee267a36ec62b00421cfc077863d226a17842cd928505f11b2e28684d482ef399c0bb8eb48cd31dd485046518ca217a42fb89c28bfb47a413ec63503c5045e2fe8691022e17f426a800304fa19a436586508bf706ac5c9439383563c821aac30306a9045e7d385fb0be2045c4ee8625131909f61c982cf00aa09f22fdc5fb022e2cfa365d1f71f4e1b2c507861b14211b2e30f862315b5179600189a50bee17922fec4d5221a17f2326c6a31d3517f61938fa68bf7189430e8a2a822f1a0c80e8117102515e608082b48a771f3c8c842a5854a192203ac0751bfa37e42118e0489eb46bc6f384211efd063e25c854f0a8615240c785731091139634886e289ab000c26a85fb14b247dc51944d58006264c8fb898e891f130441d446389ca0ac21cec6eb18a1005e34585b3002d04be67c812e8727189c1ad83e10b2a1352154c4c70a850a2e317853a83e317144a441558b6614d2097c24505a60ac2032c31b0e5d000e0018505000613f403241178eae4b3c30f898a80cb04bc00186eb0c4e07c441c8087022e193c32282f300ca087c44082a302aa0f0c7ff87a70ef60f3c8b3854d01d606bc34886a90a120d2465b8ebb0af105560f8812f0c4e000c3758065043e19143548087022e20e407a80210b6e05548a4881680cb000c375812f0c4e19140f8864f05e6021c08b88390b7e16e47ff8b651fb6459c075863304722b7437d81af00ca1c820aac627004216dc33788172386432442c81550691045e097862707661bac2c98117187204bc4db83af15de18ec010864d0e7d021e37586270d160a2c62880870dba3f4c3bd82a902f9021e145868b136e312c31d808707b605f41c991d883e3000c375812f0c4e19140f889bf0c9d0abe1a487f483e3312c8208c4b0c4e1bac3279079136e0174353859308c61a2c01081170f4607c4157427b84f60b448ce40f5848a464c1ce400389ea17f4354812f000603d401082ed0c4e1a9c1a4848f02c20ab4320c2631f4d183608188748af3407440987bf09a63e9c0f1861d14f513d62fe812f0006189c76a86a5189615e401082ed0d520d2405284f48bfb14340014579885a049483244d588ee09740fe88b084fb02dc83c887481eb14341ad866f0cea19ec16783df00420bb434580f506b6165433786750cf61a2c0b084ef0e3a228208bc627214225c42dc401789aa1a02001c6a900061fe4001811704fa217c097862710d202940f592430d16008435384b9002e058443d85fd1fbe00d441b805523ba054a00bc627248600843ea886d20fe005c850456583b20eb213ec50300071aa432083490c82))))) (q (q (q (ReplayFast.packedGroup 6 0xbfc4b642bd9dba38fc77f82bd1e0921761f48f68801f302400748598aa6161a248cf4709223d32428c003208d208e851908105690f5e1f383d710461dd2424c0b51f79210639882b8907733e48e4836480bf017c2de45358f3600d429a8fef0e3120de345867b0cea16541194829907200d410f848e84671a9c3cd82330069208e0b087d508e209122bcc57908c51f5635387d4903f02dc00d8055091d1c6617f8718901f29040b08fae90071a5c7d647fd8d0e29b23fdc5b70b72017429a4181809e0604428405f80be205a3fcc3db07da1e6a3fac6871519190e3428642842f085c4fe47f19332085c50147eb9e1a252a3eac2ff24a5031e06383de8f9b0f2c53d45fd99be17f2071d2bb01c50a9e31882a70a711ed61c391c5246d1e6607480eb0c7d1e2677c81e28cdb19b4605477b8066472a2d5c6230b5506860d08a228a7301a400186410ee214e45838691117e203c8a1861915e20bec3bd8a1905d2276229ccfa70f1201a43b886410c32187429c8005101e2bec17d877a8f1319043b88a628efb01bc1b8407180e248aa3bdc36f0d22409c7f6914310260dcc172874320a20ae40cc87f08e53409c40e87930e52296a3b8c0690006078c3b6c61b117d1ca68de8a488dff1e6454042118b360842303c5930fa91796303833a8a8f02740508546895b12b42f246419896003a154c7a7055108ce0b082de80e3014c119400f80d201c42818c0f0b2e189c002864100de04bc3548349001e0dcc8238fed17b919060348005181e01c400484fd0d4e1a2c354876d0e52140c32086ff022e13ac165476d9a221bfa394c3ef0d4e205c0b084d90ee21bfe3b688bf0dfe285c2af87288ee33ebc2ad86fe8edb22fc37f8a170c3a18942af8a208c830d243b640718f121dc4918864100de18bc09786a9069201a4353807105f6147419b8161055a14923b8c64100de18bc9188789025e1aa41a48069000a22fc3b887b500e301bc317868b0df6026c07f80a50f9a01c43bd877c8f9b01bc09786a70eda003c0ee91db21020ac23dac68b00de18bc0b686eb00d21a9c00282fb0e760dcc37e82e50c9618cc8234789800a22fc00286410ee201a4918878906e63fb23c4c06f0c5e04bc5d7825f0cfa172437d8b6500e11df6345807100ae14d23bdc5c916c91dc63cc8a5a8edb19ec33a87fa88771b1c2a143c587de0f741e2411f823e10ea08bc1170045084617e82108ed31f542dc475d820e0ae208bc0c7022d0a06351837484e7092c13942338bfa08cc06c82808e772174828416d8dd605b2394ca150c3e2cda390c20b102e037c12246ffa04e22fc40d86ff142d1c7631981748757189c811426f87564374137470180e60cea37ccb3d16a610e45ad429385261da4489436b86d606ba376cfdf15990d5e76c83568dbb18ac178864a8b57085c2d54669902e19a22fbc0d301110f462fb83d0853b12e427f829c8d9720bc401859c8d57028406982688d37000c45f46958c421ae2257d1a3095d1a4e34292b6877730f439183bb2381196658291b515a5194e5988b2108722c9a1b3d1fd187e07741b3465186ca0e541b281d91fd518e636c864e8c1747f427591508837365420d8efe8bfb4b2415845f78bee2d341e383cb167917de1e483cb166917be27386528a8b15142a586d123c224a20b6c6b502d9106e20d8f008b571a142d544d589aa36522f4c1af187d1796050809b10aa240a053c0a71d51176e20786e282ef05dc86245cda1623c722c8c5911af1130e38084c30069170e20884a28b6b00c41fb41778706093c0bb45919d62109475745498a9236ea2c2c5850b8a171c7c145859e8e170c7a845499e8e107c7a544d589aa3c12291c2970ff9000601d8039000101d603a85228a5f383c6ea860b1c290f361e6852f0852108c6f0452f9bd610947bd44f589ea1522256c4ad0a5e433c6f345499bd63e2420f8f808a5b085c296452fa126105c6f044d5884a3bfa16cc68505b1133e7c18f510b8e3e32253d1c9066d0f367c48de7084e3dda1e2c8170bdd08be17d84690f35052663c8841104901a60f185b5029228ec0028069117e052430f89f680d30a0c2c2852f09aa05240348005204e204c40c881b103a1efc3d687cf0f2628c443f8883146e15ec286857d1fda0e7c2438a33094e0b040e690e50a92133426783c3079a0f1420b8131136e421c51f8591045e1a4c2e645498ab612cc25a8a390aa2150c8de8043145d14be0a480050d06409c40987570c3628f226ac005029222fc30e8a34829305240f14353936e312c2c983db07da08741ba42b7813e026c15b4149a3ee01a4284854900d2140c34a800502921aac35688130f7e1f2452e84d506a626dc1e1921689ab180c530852f14bd0d4e40c87ad14ca1ed44c941498a92135400286950d561ab440988110efe3ea40a483531a5629121a9c60506a629120a4c5511a0213040a485db21990526319863514ca1a8c4db859302920fb42d345db8ab6010c2a145d38b1e18d434d45bb8c5634c22dac50900d113568fb84d48b0b140c03444d58d2a0014356861d14b505ee2bd8789037101a60f18069129a001426a806902f61614813881d0f2644ac4fb4585800a262430f88be89ab01a4518417b80d21aa41a380050c5605ec09e84d50d1628dc0998e6d17fa07ac2c185850bb513568138813147a) (ReplayFast.packedGroup 6 0x36ec2a48ee900023d240718e81021200ec07d823d00fa3d1438787870952115c22e86011c95011e06080831d4e00047a48f47019a49d4023872717961d5429380c31e9a14ac7638ee9039e10543a781ae81e312848e140c39dd20754054858103d9019e1b091da808f00047a48f471d4e020c0669275082a0e9c24580c101c63a04087806701320424054814f1d0a203495c83071e9a3b1c7a1826d1e4a011c06184410f561bcc0fb8b791e79030e054809d0dca000406140cd81c63a0408780011e920e9c245810901521e743d08bcb1fca11040a78e85101a4ae41838f4d1d8e3d0c04e86e501872de474e40c19d4e3d1c0008f4901c63a040848dbb0076152493a87a122ca3f9438780c31f21020e7a5845700023d24774845d08b2392c3008f4480c31c4421f40019dd200047a5400b81d23d2c6dd80fb00c202a40058f430392491c244877311f63cf2005c2e30e8a1922000c00b1e8a04240418705256a36ec0c880008107002c7a2908f0e4a1d440788f468003184c0058f4501c63a040008191019a3d1c7a580f708ca1d442428417036e434476387b90182020a066c001001b02a412940018146002c7a281091b7603cc00084e71e9a00447f2870b22663d3a000cdbb00163d140718e8102123d1c75680010e0a423c39289a9019a12447c88654801700340058e4a833f2b1c03e40f189ce3d34008c0e31d0204242778286801b02a4960400b81c63a04084800b033e139c2778f4d1d4e072c7c88fe50e161ce4006400b9e96002c006c1fb1b75002e0718e811dd203c41d88f47051203dc08480e31d02010403e870f0f0e1214382908f0802004416e8ea703ae13ac7a68067012602840548309093603bc00582bb001a3d0a184cf47090a04240718e81008203dc03e8705211e10142c28f4e85bb042482f8fe5090a20347428ec71e9a0c2445042898a9207ee3578ee8833f139c7a682892376105424b80a908de3d2c72580f7090e0b7475381fb033d0b7604980e31d020424054810f0396323c15d85311dd10a2627383b1092e3342143d2791d4d094e2178191011d08f695a8c5f0805038e07185090479067e2778548810336ec08480810e72094a071c0e30a1a067a129ce4b10e641e443b419f833e04f2071c0e3033e4752071c19f1f923ba2022c751008a1194071419f8a0607ac77441099e963ba40b380a9033e079c08481670e563ba40e88ea702ce36ec0b48e81047b13f409e419fa0ba3ba2084c23d04a63a9c0848f451b7605a474084dd033d08f60848f4502ce02a411e42539dd207440b380a903cd04260b380a902121054212808f1b7504267258ee902ce042412980dd196d094e774848908ca03dc129828311a22b42129c167158a3ba2084c1091b763cfc725825308ca1c543dc82891d221d6414182871e4a0b747a842539e7e094c6dd41099c961b040278f251e9e169408483a3085e3d1a084c16702110e8e232804507460f4c2b487968d83059c36044898912121c7a887cb1e991b06054909a8c271cac72541098152023a078c1b71d8d02a6360885d1c963d2c0848f47090a02a406d80d901a636ec774876f1e7e184c0784253a1e6094a309c457015221747258f4b08ba3d2423292091e8915a684787508213139c054cf4b01b6035c06c8f4d090e3ba40828731021236ec7258f3f015203c64258f4b01e232a412940a981523d1c06b80d901b63d2c77487311c96115c22e91bb1e9102a606b80d901b63d3477487311c9602a47a4861301ae036406d8ee90e62392c0848f3f116e035c06c80db1e963ba43988e4b020a36ec243884b01e2234414440a99e963ba40848f3f01ae036406d87311c9604146dd884b117202a42b448b981b222de141828d050e3c945cb8f3c8c273d2c06d845708ca184c7a2425384a61cda42ec1011dd1212e7a58f4f085236ec360c1051dd1109e2138f4e85bb0b7479e465589d63a9a27bc6b51e1d11ce31686a10d121ad476a85930ff2340a0afc65514d901ae037862f10723da4345819d0dae11cc91590e70d82217403588a5091e04f47a0866f0cfa19ec205815f07de0bcc3388b6706ce13ea035c06f0c5e439c41c80f5033a217409e88690506167c27b81eb1cca39dc7338d511cf610a403546c18dae11cc15c419d8cea466c317840b1e8216dc1f0819d20f230e20cec6c11096022c13280d9033a0ad2425c6b5109622c601b833321520292457c19303d522b625a8c22914f09d415a429386ee0a4a451c68b0b7a1af4340444d89363f6c22690a10ef5228629f9170825719ec33e812a8feb1a143fa45cd8b9a2284210841d1b39228678a84291b35227e4d1929d1419226e7498fd3076d176e01685db0985226617d8560912f001446e48838d0a29ca2fbc0190bed22065818a5890ff087c10e80348003000403e45cd8b9a368227ac4f514f11796337867d0bca48fa43ecd9704ae3baa43ac6270dd619147ed90a10762236a3f7cb2f0c6a2cc2219d1bb08651b1631386e922cd052e362814a8a3f147c531473d80ba015c9154217842e26522d3c63b0bcd0fbe80f864487bb12e41ee83ef0b4d13de345887489e713dc2798fde890700147844403890611643f74015802a1cf4201429385d20a4a43dc62b10f516d600d85b490f71cac3ae808e90eb18b47da486d80c2019c6f1485f8036)) (q (ReplayFast.packedGroup 6 0x2c6c1a18b16836f1b3c3358fea835b14fc0134137810a02cc314844b004e46e4107871f0892193c8b38cb1041e083400e85510d6a15cc3b981030ebe116c7de40b38c523a4c04285510c52430c13440858c52154435a836f108a02141a281370dae00940d682b9056202cc188864a835b0214314855106de1ad409b86d707f621140d6829f1d2506b6012866b06de16ec31482b50ac202cc372864a826f15441b78085068a1bac09d81b5016a04dc0d581ad036e1cfc11581c5081621fa0e2c36f035a1b0c04285510dd604ec0da8345108a06dc39f822b016a04dc29e86290d6a07143518862818f140c06341c58d6a15441b78f0f0dd606b43618085027606d40598345108a06dc403888d00d22abc39f822b016a0d0411391750022080c279824b00f906de2a8808515d906b604285510dd604ec0da836f068a02cc13a8aed01dd04de1b78b690cfe124c2634085908a0dbc31485510d6a14fc2248137035a021436b41ad86de19ac0128ddd20a23fac3ad80b3035902162248845014202140c4c5730e7d021609b844b108a14fc050855106de18a40428ffd006a20b4424408586de0ae404280b504ee00d209bc845077a112c224853f01421ad42a8836f1e1e18a4017801b060609246ee8feb0eb61cfc05982b91f7a06dc36182c7026e1e8c35381610e32042c2d986ed031204945d141378606377400d802f04920b1c37581eb026e01fa0dbc5510d6a0fec8bb41378606377400d802f04921ad436182c703d604dc3d186a70b66143413c41b58c523a4a0d6c36f0c520ad415c8fbd04ee20b20cfc5f91159064607580db01da038489e8670829f0cb40f1413f83320dcc829412ba40604ac00289630daa186c34286f7030a1f0421a850b0a02254c4ab89ff0966195c25a8c1124fa2562095c78900de1faa08ac5570aa2255c4568958821308c400841078a02255a071c1e308d624fa041c0e3129d0056034800503c61aa44a883490106312c79b895d0fd6186c2c6862b204e204c408881d0fee3ea43c980e50c6604fc00a894f06ee44247b782e523b60cba00ac06912a2078c0418c4b12ba001435483491e6e1fac30d858d204e204c3fb88111f520394319813f0d2232d449f82150d06210c08383730712447c2ad80431f0e458c0338ed104b2005425981150cc1041e17d86a51ede0cd436f84eb1f15039627280390c220dcc4a782611131020e0f182130106257430d858d112d020e3548005069233d467b80690d4a25444238593136e017481388111f52020c31984e500720dcc4a7889d05f607fc2614083936e01742c9865d0d4a04fc2ee85df04420ebc04184c510fd038e4ad895701ca255431b8953254a1d5c409850b01c5039695287571026038c952895b0eae1f640728c2912b103961a586b50aa21df478740e392c6038c7d180031299038e45f8962819b19ec2d984de81873b5487382e100ba20ca060c6e90d3a2022032c593043a46343fd806510fd00e61bb88508027142c00980031346004c06080110a1619340018aaf0b8e030c00686a704ae378c17680e4802700e40608011060e003420a8deb019a004c72a80e31ebd00e600680a5018202a406187d50d4e1a2c02a8817051641043cd91a5066d004e066800d1bd6030432680a901860044183859f082a08048af83d71caa3dec01c87370a46426438287071eca3e1c84e8765057e08d400983d308ae10ca066c0cd02c60574060800d10e6030c3ea82ed072e1d9c78440cd8182030c35382ed066d030e0608011060e003404e809f0122026c05080211caa37ac7af8f871da203cc16280c3019a3aac7c681c302260efa071c8210e6d030e20a80c10c9a030c00880cd09de01f2066c0e101be0304326863e818702840108f8701363954429845d1f110306054800d082a07fc06085c1081a021c183886d0186027404f809b0142008472a8deb1ebe3e1c7c08ed101e64a4c24587a121a23f943f98eab06563dbc0e288fa81871a2c0608593015207fc043800d014a46343ba89b6818302a48ba8cd501be07fc1eb90a1015245d466a80df03fe412c4ea867d247e20dc603816100aa016407480d923260eac194883b03de06b40a940a9801a24346078c4b0c4e0f9c05480c107f221dc3b481610e41030600680a9181e165c625824710ee142c1a040a98a160b3c32089a281072094804400d801a10c4486400d801a049432691a3009e020a006c00d024a1934027850b0152205c1458669214200cc1018201085a19245f28107036a2acc5d7823900d20d0404040a9809e034c041c50d2135020655789a7008d01f65a084ce801b10c400640479d963dba006c50d024a0fe43ea80310c9a013c285872b2136036c5b6862f04ba113c3958069155e003442a89df04622b5a01dc0dd03b604ac01a4011801610540068dbb008e00047a4810908563d2c7a280fb256a1c3c3c388ce801700346dd800b1e8a109c0618f4d01c63a040068dbb0076011c0088fe50e160202005cf4b008e002c2778ea6801704240068dbb1e9e10a40718e81007603ec03e87050e4a43cc0108047075e3ba40548f91101a072c7638f4d093a47040058530801b011c0068ee8808f011c7a38ee900023d240718e8102123d2c0418fcf1b76152401d80fb033d020e774804703a202a42bb8fd91e9600047a48f470916) (q (ReplayFast.packedGroup 6 0x20e4a9869117da464203dc963002a2574015895712b605ec041406592ae078c4ad850b00f6254c032808392aa187431b407b8a16078c03d895d022a041a03dc50b12a61ba431389b7214216fc2ca83ef038201d2032c6e90d3e04ac4ae86b312ae1a2c4ad8629108e0f0c04189590abe36643de8fa909a2257c2c98c4b1f6e30e492586330dc21b9c34c8373129a4a9c8c687f900ca446403d870081071ba4095895d0d6a03142a883fb00de252c30f808282f7256c0f1812b12ba05ec0d6852482f7078c25c8c1b07d2155c280812d136e258c4af8691000a407431a8813103641143a187cf0abe05ec4ac412b835a00544b18501022b00544b189530256255c49f85f9033e045427b8958835b142c4b1801512ba01a41a48012820f257400a8963020e257400a896312aa141c4ae862112b606b431b8952835b00540d640e58546191a00ac6a90029038e2aa848c802b258c071801512bd038e0f1858d0c36258c0348951135a204c40887f71f52038c31a80e481c7252c4b1869101c506b62858962810b13f44ad403d89760eca015c02b010a1bac01e40d5a3b6118a05bcb311642194c661402b8a0e035428280b70c4e1bac0d681b50ca600ac4db85b700ea16541f7402b816e06b43758085005606d428485870aa60df41e181e3150e10e430e8c2d168906d605b86eb0c4e19140e28509010a00ac0d685870aa60df409e850501aa06d453c41c58c4e477c073844c836b3a5c74a84291abd06b628480850692120a0a7d2050b710356282802b016e021431386eb0c7216e4486859500a221641f940d385f61cea015c56d0056034c31386eb22ce26dc62580b70a0a13f469740d38ada15bc31386eb0e7e193a015c0b71a76189c34586eb013e006404d80d30a0a022c015806f0b4222c42bf86d6805702dc28380190056088432088c2816f021427685550c4e1a2c375814f189602dc0b686d70cda19dc33a8679033a228c06a81ce816f0214276814f18961bac2aa806f039e189c0d681c9093202dc00f803d21d506b604286eb09da189c01e8446829f021427685550c4e1bac0da81ad088e00041ce814f06e106b631386eb035906d604284ed0c4e1a2c375816d088e06b683c864e810b0214313868b0dd6160c3279159035a40441518a090dae41f443a8036835b1bac31391590c9e160c0429011029f0a8c0ce83ce810b142404240b3950e053c54e40858dd602143138644810b02146258799196d021637586270c8e312c31384af0f32079a01ec54d0ad6161a000c08501661b2401e8001003a0bec5c981ad0aa20314314847481631a9c909400181661ba404286eb018a154409d86c90c5200f40588001068a11f40f6881f00aa0832000c55101661bac062803d0162007c00e86e900d202143648449004e13c45c9867d0002088c0da885703f502c60588fbc836b201c0f08762800318a44db80010b7900f606280b3038a00f2094c9b106f2271a062c55101661bac09d812907d60f6404286c9097609643c586c3038a0314112412981660f0c04286e90d92083c1fe825307ca074400e801f07c6015c0da802704f613c45c9836905f61b8c1b98069095604a20e8c1d1040e19ec2cd81c5044b02142a8862904d2150c8d18248840f094c0e8803307ee083c1fe80850c5215441038879038a3a4c3068268840f0714180808501661b2431485511d2609a408180d901b61924328824b040e32c20e8c08501661b2412c8253041e0ff42a886eb02761ba401a87a7044a0f541da825d05f61b8c0e8425d8aa202cc36480850d8618a4134827b01b21a3c3284259805e0e4a129c08501661bac2a8813b0d920f841ed83ed0f16094c13885fb091d094e05983ed07b6021436485b322ba08e40e280850c5215441298268838b02cc37586c90d8602140e2425381661bac2a8813b0d861e8c833420f81661bac04285510d921b0c314820f2222014423d81c5804e154409d81c4841f021405986e90d9221142ad820f003a007c1f6805d07c6015c12c825d1076470425582531eae382479c8e5706820d2444f851f01e60c1c0b3911f06f62ad212ec4c1010a02cc36486c30c521a8c66e853f1d25096617d834104a6139c3714253a38212ac7c0420f8c52021405986e90dd6154409d86c30d6a094c33e82fb06021e2c43083410bb6091c43b820e84a7154405986eb027618a404286c9108a130436181c516d206ac0628ff30496092405b847a849318a4659889a838b13042b9844b09e21e2c8d98cdc825304a440281c48167154426b80b3010a1ad42a8822307f609245b5805d0442088c34584c10d6a46b2124c6b5016602143148449077a0922000c06922ea083c1a08aaf046a08c40004249844621848b3823d8d162c5211ac0691485083e03489a280fb01f400840b381663fcc625862922cd06de94d898e816702140db80b300d2227c09bc69f101102ce31481370166009c22584f1010a147c2ad8f1306e6193c32282e50c660e6441e86e6836f18a42a880b3004e112c2788085041e06dc7de834f1dba0d641c141b7810a18a40598235004e083c0db81030ce106de31481370166154435a8027089613c40db882b0dad08d60598573004d083e31485510d55083603481fb8682227c76e41d1868212ac034889f1e6d073e314847b04d207260819206838b) (ReplayFast.packedGroup 6 0xc7c304845080db0ea405286b50d4e0c1c2e0806d09f63fc401b831f206e1024304838103ea114415f891680db1ad433a86a709ce3f7401b831f22de179a003c00700b6026a02fc0a5220600da003c4fd02c601bc007850100be001c449801d00a601341ff922b0572414c68a8373064201b429c8357100a1354582406d8aae050a02fc54f09d60b2c3ca400f8a0601b4009807101723f142ca8597097208f431785010d4e01bc34682df239a058406685530aae153c0bf80f904660f1443f812f002e003c029818a801f01bc03880b91f8a165c25c823d239a14042ca868d0d4e0b7c0b080cd0aa6155c07c8233002e21fc1e281630c5e003c277805f015e07a420d8a7881f318bc00c85f7056e12fc2d984ac819b1a343538071097202e411e82df02c23f14317806f01f2137c06682b7078903e605c868d0d4e01c425c823d05be05847e28597239a04e402c812a8173140c27f86751d1614040468ae88137051c09c40858b3a1bb400e85fc80e319f404292870a0213fc038808505fe0bf417d809a80e3140c042825d05fe0bec08b81b300e20bf411380550fbe0942038c2fb010a0bf403784b90172137c31580708173140c17d80850a7229e412e82fd00de1b44915903d0692135204dc2670a0604e47b94085810a0bf417f80f9013600d433c83c50ef60f6417d806f0b9202e20c7ca7316ae47ec59e40f985fa021417d806f09ba1bec07c8c1b07be22143cd40f980de0214281850105fa0bfc3d382fb0cfa1a9c0c786fb04d2089c17f82fb0cf201bc1e280dd0692208c07c426985fa348a042c2fd05f601bc02e808484cf01bc25c8631016a053402c922a84bb13f428181ea84b707ac1a482bd1e11022681e875d0111093e83f8014831714e40f5834900223bfc76e8d951e0638fc127846113bd055627f850100360554281808d09fa07ac8bb868d00f60d240c58eff08363c2476e85a514e505560b082ff0062006c014802f00de1a340a381550e3214d42818501069201ec2388c1306c20e1a0aac02f251618c417c408b828e1c642b6849d0942036c076855b04b63fbc26282ff003600a4017823f04ba140c2878fff0b6a055411e808b05fe00bc1228baf06e617344ca81730fde000c88f425d828e1c6412d8fef0d4e097434485011f6e217a12ec01b04b602241a484f500063c2212dc4ff028e142c282850d069207ac784800306fa39b212cc1470062006c014802f0d1616cc29a407b82c20bfc01786a700f62322129c805138d051e0a383168317131417f87d5014a1bd20a3c35905fe00bc0148031098a006c286814703161a2c052823d0465055634587f902a909461a48152849b229473d40f98042028404f809d01f219947c342038b1617b42d54201840608041b58ffc84930fc41fb80570b9508b6321878d115108960f582218b9a265210ec21d04423b9c12d8eee844309441268efa843b3b6c76b82551dc503ce07980fb01ee350a079cd9d01e6391a107c1e3000a43a2106c40b0ef5081e35a90a5216d07ee099899680cb019427c4045882e01120dac68d0369079e08e916a83a3166c43c41cf85c61b720e4c5470551071627185ee836b1ad41dd419d8d6e164c345862f1072053c14084c305f6176a067c6bb03390326363864e810f0a5c3274017838221ea005c1e3001629fc30e80c91f4e2a92005c0c9154a01a4002808703c6002c5508017092a1db454f40178d4a2a94538801711562a2c16c9027153e204c3458593136e312c3df919b07861fe410e853324590326064800b1542005c315808714e2033c2ab851b092a00540f58a9f13361f1403c85f91b41033e06481e31516005c315800b154222ac34e868900de143c00a81eb027a04cc5fa8c330aa22a5480c84b5149e033c30d8353153d03260438a7103c629fc30e850115160f1c61681330a1e256a043c1e3010e2a7c30d850b154a0014813881309fe0322043c00b1542005c41c8087033f142c1d280128017002c0da8aa5133617cc0cf41b58be2266a005c00b154a01a40058aa5204e20643d68a61002e06d40f18635071a187401c9047045a29fc527837300021a9c06941b5802e002c552902710261fdc53081e30b1e18d43088039208e0984527817b86e62262005c00b0dd21f94280817a8017142c37480170c56170451d899b142608c4185800a82f700540f58a8b027a04cc73d40838c3a346200bc1e301062a8400b8a4f13362814133861f14c205ec54f8c4b04260a4a0bdca05133605ec5528a6105d214b42fc819e802f020c55081b5153e26dc1e1817b154a189c2c9814f1156312c35b869d140a078c30f868916da218482082a1002e12cc4638a8a836b28144cd8a61035b0ba46218362833f142c5384083833e06b4313817b154a266c53885f3010506b64cd819f14e217cc0f18a9f257e3be20cfc17b0a162a92041c5010a1e2a2c09e801510d204cc041417b940a47b40f1416986de0bc4453412b80b6243208ac59102d23a642128e8e820f102c41440c58006409a042c0570df5020e03c8d6480f70d2425340658002157200ac08300f600544ae802b02f60054042895c802b00544b18065002a141c4b1407b810601ec08380858056019203dc083035a254c03d81e2810702144aa81ad010502162808963002a2574015817a81070214041850112c5)))) (q (q (ReplayFast.packedGroup 6 0x2540498ba711820184022808b00560222045c095013224b45be84fd124d022604a8099184e24ac5be851312450116460809501261f443e1874b0f0a00ac0228c27037a144c2908fd0808b23043448045012a025c47f8935183a1a14474876106de18840be891c80a3018404880950132025c5c487470e821ec43e3805117c224b48d486171256067445a406d8d0a1a52030c06100da025404b8889183a223a036c7830e922e22030c06106de2304022806d123a355c2a6893117121d2c3f0850b2322243a036c36f00da23040228d570a9a002a036c8c10dd20dbc0488099012e01b430e861b12322e243a3819d0f62185c45a406d8982230404c809700da309c30b8615116a16242858f1f112a4aac061891914e60d6c491406d97361ffa030c36f118201142a88f0e80a3025404b90ed00a223dc60e88de80a31f1c04a809917c101167f788ba808304cc00a402384ba001c1a0802300da13fc0038c61008a29cc02080690c421962022c4ff1c7e0a0c78280451e021c4c77f85030585011678280451dfe108c7844045875e1eba020c0691641008e0368007050613f428181eb068e39b471f804101123c040118f0309160e9c02285271e0a03dc22e80610159011600384fd0a060d1c0f58e6d00da38fc0448f0100463c0c1d3848b00820a0c26580451e0a03dc22e80ad0e2a43442f58407083a01a41ab86930df101160228e3e8047001c27f84fd0046140c0f5834700da02247808e3f0996039c77f8045808a3c12011c43509fa140c1a381eb0a9e182c011829d078620bc3d3882d00a214e483f8a79130a26044be8621038d022627e850303d6001c14184ef09ce46ec031cf031d423c1c0e58e6d021e018c71f804102a63c1407b80bd08ba0aec0568715217605441c2834d1df901b607f84ff000e01b411b808b09ba0222045c00707e901b600383f509fa13fc003850301fe07ac036808989aa01c60348a7880db07ac07f928b16ca035c0b2824e80ab218c1584049871e1eca01dc86b02122352018c801040200d2003c4ff000d003e05b8aae800f140c34684b90d4e01c400780070062140401d84ab03820d4201dc77b0dd900c62818007001e140403884b900623f1401d804909fa017402c804f029a1a9c909834903d60dcc93384ef08360d741ff869b0111012625c868d0062003c35388c5000d00ee25c86a7001e001c281803100e21a347e2803b0fbe234c0248fdf044e01542a9850303d614041a4854f000e0494353806d0bea0cac8ee8ebb1d0d01b6275824e807700c434686a7000e12e47ef800f0b52089a018c503000e003c35384b90cea1afc01d80310b4e026c95684de8063001c28184b90d7e003c0e080a500624ab418f92a709bd00c6003850309721afc01d8071001e01b401881c100661ad433a86bd0d6e1a9c03785e704fe4a845b182b509fa137c2d886ef00be17d2036c4b90116026c27e806c81371ad433a86a701b632e405285a7063e0c8c05d408b8d7e19d435384b909fa137c03692ad0b4d01b635a86a723b2444c8b68b670bea070402f403b8d6a140c003840f08223fc48ec81c1014a0c7c19940078a0613fc315800f0a02001c1ff84fd00763dcc0f5853906ae063c1a48eff1e12169476e403b89b201bc15b806d00e2003c28086a709721a3401d82b9207a015c04586bb02aa1dda045cae90dad00ee03782b7001e1a34066903d0b6200ec36b80a50c120c7c01b403b80da0a6c108800f0b62015c081903d00e2001c27e85010d4e12e434686bb1f8a31e43bb816101f2022c04d803b09ce12c42f0409b80e21aec7e284bd0135022e04585c281f3173c2e880f8819b12e4003806f00da01c400785010d4e1a342d082d1019a3f1463c86d7228e0194930809b0dea0d2446682f3002a045c609816309d6128c396411786561d9c83f409b8bc213bc04d40cd8b420b4435b86b503361ed44178ff108f50226402876116222c1429d8b08810b1a9c0b0871900ce0cea036c00709fa003c28080710d4e01bc25c868d00da18c40a683df011202147e282eb0b3a337c10582b1019a03e61a488770449033635381b5082613bc07680eb0676183c8404085800e003c280808480db001c0078501097203e426f86bf00da033453940f9800e003c280807101f20216255808481f31a9c34686cb1f89033601185391662194c3f78184810b01bc25c86bd0d7e0d4426f8051011101b6003800f00e21a9c03784b90d1a3f1436584df00da1b441dc808480db01c47e28007001e1a9c03784b90d1a137c03a86d10112007c04240078c56001a024c3b904121bd42ce4007800e003c029805b09fa140426d847f04b5001e003806f056e022426e804900da033426d86a7097201c43468fc5001e08242ce86f5097a090401a84fd0a020d240f5815502f20bcc0f0923909623c2403a80650ae2000c78184750ca5033603880491f8a001c280834924cd02e66ea8dc50a5e09ba057cf951f3a1094709406d80e201247e2800700de1a3426d86d700da026e358926680db01bc02480711f8a1664019812e8093001c037808909ba13f418383c10a520ea4024806300da0e8488e88bb07021fcc08987270de207d40fb840922ae110a036c0a50d6a1aec25c806d01363f7401b831f01e21824325409b814a1ad435384b909f6199c7f8803721fe) (q (ReplayFast.packedGroup 6 0x91200cc6e90d3e3914270830b047a213a009c00d0056004c2c9924b0aea1ad40494013801a003c41c862f0052004c7a0859500de003c41c862f003201a41c780a9025e0d048e08080803318bc007806f1072004c006812f0031004e007800d0c5e20e400980298dd21a7c35980f509d60c2c19d908101e2191a009c8390c5e004c159845e8027004c006800f003302c484080f10c910036037800c802701a4084400d8c5e19f40a792870cfe003c41c802b001a0274014802d0142037407083050aea001c5b4819f07e50036317867d0b72053c94382f7001e00ac006850f00260d0417680070ff20c6c8d388330e2e022408f8463008e1cfc2298018808f469c2b8801981b602cc5574013801a143c317867d029e4a1c2dc8679001e20e40158013060a041c1e2814102ba1c5c00c833103c2420406a4019824a065c11f85d70af1004e17f8069071e139c37182470101003600780190692011c1568013001a04740918069071e269c0538014808f0d24007802b03d6025c0348048803318bc33e814f0ce619e437485150d660cfc3cd831b0e5e0334064400f907200ac345836f0032003c02386730cfa0bec1819287067e0ab41ee8c4d0a49011e41c836f0d16011c00c819d1bba015c2508fb7008e128424e883906de1a2c00c819d1076003c1a4807d155e01a4353912880af0dbc139400f808e015c007868b10720dbc00c805b0cfa164c41d405b86de20e431785b9033a33e4122888d22e9006604f8019005a037c114812080af00ac38181d50056015c1db81ec80af075401585710e7e07b4324819d2345003e023800f0a1e18bc273850d032a02249178069155e01f40ad879923461284077804b02d1003e2878047107218bc02b84e909ce13ac270850d0a06022402d818d0682147417d80cb175e03c400785bf02e205cc179873f0ae2018c0338107035e2d940bb406785f62ebc0428fff0b42028c0334063800a02f43f7400f8d1620e431782fb0d6e14743fd859500ca0e2402380f106e6156c01585b310fe1c641aa83b7021e01d432486c7228211ec418800e80b70dbc43b8873032e087c0f391bf0fb9015e28780470ab61adc015862f09d2139c27585030112016c056818d0c0e01a44d889c706f2015a02dc04709d6065c02384e70112143c023855b06de00ac1a0825f06e620c402bcaaf100627aa023c36f0d6e20e4317868b0506009c02383070a3a0bec00386a70ff619ec2ca85931076015c10f85b310fe08cc0868b6702c20cec1b9838900b6059c287850d0326063408891a7236e0fbc80f8413010a4504240814b00c62654043800501ce094a043c0b91e3a02542c8406380c63bd477282571b21018e77680f300c6021c74f8ea304ae35a2043c1cb0149018e16282c91de1016e03d86b10a160fba02bc83906de1a2c317804705f61adc28e87fb0b2620ec2ca867b0056009c05485bf00c60bcc05b80870036015c1f6805b0c82022c60b917b03de056405b8220811702a401583ef08261b1c37480eb0a8607b40d781771345021e317804701520dbc28e868b10720bec35b87fb0b7e164c41d85950cf61a9c0038027102e08cc9208b67022a0fbc06981470d8e1ba435883730e3211ec0cc80a300ce001407b40638c5e16fc2c98595057246dc02b8b67102d011e1b78839008e327c123886f0339011e034802706de20e43178283010e312c0548f410b7e0adc33d867d0cde165406c82f305e202dc328829b00c6006c04584fb221e0d9c2878183155e21dc094804681170fbc20986c701d62bb42f440638b2a19bc33e867b0056205c04584fb07de104c37480eb068230fc8b0811b00c503661b782b1057246dc13a805709f6022e887823a810f01a4317808b0a6e067404380d901da05a407c8595041a2d9494340f98a6e087c1b7878b04961922043c069011614dc0ce862f01f2021c374806902062aba07cc537043e0dbc41c862f0d161944090867f0ce619f41819243041a4a1c1568833019213ec08b910f23ba0da2045c21f06de1adc41c868b05e20a5c328867f0ce619f4943812b02420ebc27d910f06d2022c8fe850f01f22aba090c6510cfa19cc090837482570dbc397819d0243051411c411f85e6468c15282b4822f47e40e441158356061a088c1950301043e0ed867082132abc8ba8103868203e607c801081ff1a5c5348a5704fa40aa06dc0db0d35035682480d481f7192c013843a81b70314409877f03c6036c5ee86350c0a461c52940f9948608c44d1407f80021c34013406786e60dbc03f819900ce08ac17280f70dfa2f7442840f783761d243c8839b14d101160e5804481cf277c30e89f481b7000c822800b0abe297c01c8a4c819b1ba40c886c481871ba409b40bd800a17cc55740bba232193a05bc6d904ca16fa057c62d244502b6345811e808b011441f40a5808a323a04dc0450e11026683f81970029025e0038524812b0114214842501f602bc7a98f97022a3a3c0e582cd022101de2e083fd060e1adc36d820723b201dc204832108a20ea415f80950702245c87f81f303f248cc22140958d6e159487f4093898208f2048c28507921f32045c1d7024201ca044c6a320c90186015835680a32a1c0558a0c808b011403480c510261d0c5c44045911e0114438884d012a024c0dd87490f2244aa022c0510016) (ReplayFast.packedGroup 6 0x1ad40148551045e017c39e80b50295000e00181ea8067001481388111f5244c4348836f00d20bec019803b2552086430186ac806701a401980010a72001481388130ee21a0c865855b098200e41b98fed259e2c1a01cc2fb0c56158429180fa806701a417d836f000a409c4088fa90c66411c9548373007601b401982fb04be17445d7403385f60014319904706e6158401d80010a721d34291827504ee414c0d581a90a3a0dbc35b86a903d600cc077863b10760aba019c10b2346013c263808080631f9c5e6402d903a1e4c40d87cf0af615f41cd839f090e0734016402f818a20743c99109204200e2010c5430075007e8de89fa803b01a4062881b0f9e002c2bd80970115000e284801d0a0601a4353819300061adc17d815700fa301c11f870303da1d14082850d006e0084037801f0799000e0c9801d00d20574001885720fa462c927802f182e156c047402f89ce17647b78f8d0dbe3e2a010c3270d350076034801d00420bec0c991cc8043007442b824510ae41f403481932315007642b809500d20074017803305fa008410281ff00da2ebc018907c804301a417e8857047e008404a806f0a7218c404d8193180d026e0e987451081008604a806f004102560348445012a156c19c803b012f157c0054095811e01a2049c291037d023e00190cb001502368c880368117000401d40899ef23dd42958ece810f004c111405583f624fa012c02500a90216012816c810300940a4407d804a3ee203bc025228d01d6012817c80e7009437a4071804a1752036c0250d1d01ae0128a0880cf009428c4063804a082202fc0250dad016e012868080af0bd40f140498aa200ea01fc6830dfe1bda01dc03b007e01242908a9c807f00fc00a404b879600da024c03b0092297c01d8069018a1a6c40e86230c421e4c5018a7d0dd601148de8a4c80630dbc018404980562a5a023c805027e449a01fc03f09fa00ea01fc03f02ce119c52f8a9d0d224074409881b064a47dc3a18735037205ac0e18113104e068a01fc507007700fc0098a5f152e012451c803b1d6e1e343df850b006e140454483cb24fd00ee01f8047007e00ec2808a88807700fc0098a97009228e452f803b1331012601f86e900921f9400a4049807e011c0b381eb007e26640098a970dd210542fc80791b42012c0e08119011a3f04047801b01ae06bc1c180d10fe1011e2858036807f297c54e82d70bfe293403481e3018a204c3ab803f0c36003c54b4045804a038a01fc1e30c3e280a01dc6990bf20f2c1bc85171d6e1e343c787e30f7e1de426984cd026204d432d865f096e16b41898315042a0112012c567007600941c8868906821a2c1118c890a3e06dc81f837919c500ee331866b0d1200ec16a82d3242500ee01290110d16088c172868918a6227c8ff851e806f00dc283803b0a0200da01dc00b007e29cc01d87fd14de1f5c8cc403b80ae00dc023833d0076004c5398223042e012201dc03700ae011c19e86b500761a2400986e914e601bc36b88af027a057c2a883f1012239c2023c04714ea2e5401b4057806e030453a804783c600dc0098a7300ae26542f687ed008e174c5194057806e004c53986850fae1d5a023c697008e00dc0098a731106162c13e81e30c361e0402b903b04c205ea02bc881207501260f5813d02be3992023c037002629cc4ca820313f900fe0098036807700dc36886bd0da63c3c0098a730c56296453589fd00da02ac3b58295132900de53c80370d0601c406288130eae078c30f89fc806f00dc5398011001e00ea01ec503012d00ee53c80c5103a1e4c52c91bd148d00de3b88a78805b0b0407e809a805314e410980c510261f8c10786fe804334b444282a7056d007e3d482488027007c00986e90c4e008406e80d70059008601b801f0186004c313856300561a2c01080010aa204ec239868f0b2e00a201bc0c30dd2142c00986270ac602ec20c802103fa1ad401e8a410d8900b632791190ce1008600f86e90056189c173401f80261064374862703fa485406187e50d42313c2b1850b10d2007c01091670d16164c2f180770879008634583230566168c18f84bd23b21fea00fc01f2082490c205924080271404016866f0dd21acc41c862f005622bc009850b001a143c09e833f00d6008410f871b049a205a009c02b005a19d428080130ab218bc0378c32802718bc374802d0cea1a2c007864f0cde1acc17885930cf600340098aeb23e21794185402d818600ac627833d03d6140431785b9027a4a1c0a7883904b200b438d824d020d00b631785b9250e1ba401f814f0d16142c34f83b3185e3ffc4198e45067e003427d917b00be01ca010c5930b2a1ba428583ef16cd00663548021001e004434180188043003c0088007234e078c5348a8714ae0ddc7e54019800a0314409875703c6187439440138a8a478c2a54011801e20e4009838f0682091c0088069155e00ec4d380811ede011c2e28f71093e1cfc7b182551345004e1a08069001a003c41c862f0d16164c4db8c4b0d46492c0a7838f134e4a9c7b68f6f22fe008443f84c3098a049c668854b1d9a3dac2958a9c801b003c41c862f0d16003400980dd01d203ac0ef81e10ae6479401b8019005a01a44d38341048600447b780470b26053c26140478f322abc2e28f70805b1a2c3fd80b10b26))) (q (ReplayFast.packedGroup 6 0xd601a913b0c3e0154019830e8053006400a40218052009c010403580822972019c687002d00c618d80728003021c000402d9aae0002015c33d000100a634f8000804f1ba400040218d660002009c001005e004c531401d801a002a00dc37714a1005e00b80111519005e00080170a0e2a2a00cc50f0001005e52e8017132e06b450040178d0a005c00c881514ba46d44d540198002005c3748a5d0d0a278c3f2861b00aa0c3402389b4802f000431586e914ba15dc342801b146e005c30d830d0a161a1430d87610f9e00bc1a18a4b0122019c6148048802f0004374850b00de1f940f5813d002e25fc89d801880371a143eb91b4803300ec6a8401180260002006c507000100260488298800f142c000c02d0006469c00040038a02002400184ff000e00bc00c40078a02140c27e80070a21002600485010035002627f8501000e140c26e802b068e07ac77f8f0900520d1c0f58f04800f0074009801d000e13f428180150042013402981eb00120034008834900be00ec6ca4009803a001c0108059001100360f5800c8043007400dc50309fa13fc60d81eb004e00361a48f04800f00740108c1b09fa140c27f800703d602fc013801b0062002c312800d1949009e01880450015008600e86a7000e12e4465811d028e00842c98b6d11450086465850300f5007628080210aae001c01e83ff000613fc00385570aa61d843e78027003a023401940278aae154c01880ab001600d423684ff0089008600384b909fa140400183ff006e188c01f800b1a72156c2af8027004100fe001862307fe002c6218d390fb230a42ad8021086a015a01bc501000e006a01ac4ff0069003e0078f151e3a00fc6ce400f801e013c01b8da0801f366c0218f18801b01445df40058d4e0012000c001003600343ab878d001d00de20e8036809f107c01b4043885200da01fc421006d00ee03c8036807317cc01b402f8bf200da014c423006d00962a5803a803f130401d40118aae02ba000c001005200b4006801107fe0c32008c00d00560094000802d234e0c34014400fa2560062006c03903c6187c30e861b003600c400180cf00020044006810700d2132417f8a4100c5003601d8029005a003418e87d0801b00a43be81e30c3e187430d801b0062000c0678075004a002c0d0801e8003078c1b786b7001e000c1ff861b0b1a1d5c3a987d90f62003413080010076020c01880751852002a000c00f0006078c006826102ea18cc0168001045a00c2006c3ff0006186c3b087490eae20d437b858d005a18ac006836f06d20d940cc82f705f608d434c8379186e1f4c2ad8043007e00ec3918001005e084c59981ba807f0dbc35b8867096a002c0d2801e806b0f2401b4023933a281c1878a62801b00d401f800d006a003c011403586de18ac035805b05620b9401a8373001e013c030405b806a0dcc10981e3001e013c0174045894a00da017c003234e00bc3668044806b016c1b7800f0b7600048bb877b0402019401a80b500ba11da02dc1e3001e000c30d836f00d608ac17291a706e6016a035c06b0c560dbc036829b007e0d7c03f847b0d8e078c007800304c21c74322406b801e013c03682e506e601861ff805b9f7e00b2022c80514b900be402802e807f11e4315836f010a00ec35b81a50dd60114015806b00b603ac1c581dd03b207841a08061007e02240d888ed05de026201fc505007d0186315836f010a1bac02287a480b70bcc37581cf072a1474077862b06de1bac022802b00061adc0d281e300c2163403b805b10b501de01586eb0c8a18ec28284aa80d7074c03b807d00d644fa03ec07703a6420203bc1d300ee0eb4324407788f2074c315836f03da040415a806d84c2078c00780030b1a186c1ff84370f0101ae375858300d50036012836f0b76078c001861b07fe1ae43a9879f0f62003403680c700c900363a580a3001a3dcc09681be801b02d427f803706de18ac1e183d90b5e0d0c3c582130bf201dc6238fd5001901de2c6861b0c923ecc115406d8aae18ac23d4025804a0042001c0031555015e001805680d3000c07f406180060182028c00300a1018e0018aae80bf000c567405b80064b12027c00306ad00fe00183d0807b000c0d340398006230a019c003143d00c60018a86805f000c584402d800629a2014c00314ad007e0018a92803b000c512401b8006283200cc0031345003600189c6800b1adc17d805a800700140018069018a20743c98fa7003a006422b800b003e003441c80cf0052221c4458a45005a00c408384150076006c17f8551098e1a9c40740298d52000c00280691f4e007400c80c5103a1e4c005801f004a033c41c800d10261f248de8a5d11220684083803b00360bfc2638a41067201ea00fc1e30c3e007c4fc40198032098a00ecfa7000a000c007801d04c5009627f803c800b00ac001c005117e0c9c0f180690c56000c01280290ee22942014c6eb0ee200bc531402580061bac002902722621dc4022803e8007002c0348005204e20447d4800306e640b42ad8033006200ec35a862b00de1a9c2608029004a0b6c03b4029a1022fbc2298ccd0389000e01980310076000c00288bf0d5200a47f984690072202c036806f0b76130435386b50c5605745d791c500c6167417c8189097900e6315806f0b760bf400288bf00de) (q (ReplayFast.packedGroup 4 0x14007803f03820872002c0030012005c0088aa70032005401d8001001618f4011804303a200cc3fa80290ba200dc0028a5106ee0c346cb8619005d00161b68005033212cc0f2801e8017000c008801700122a9c0118015226a178401e84bd0ab615ec3ed87331fa205ba000c019002a00ec0118009002e004455380331166003427184e70822002c01584551b3e006c01086df0abe18cc155886502b2365c000802d03e22fbc02491bb004900ae019803f038219242ec821c8037002400b8aa7006600a46d084551b4601c401082fb006a006c43e4009803a00440018007007215dc00b869704fa010401580150076086c0188a8107e200240228f92806318a402487c503d6368200bc007002d00be013803f0c9d005e001802f03c6005c1a140298022000c53181e31326001c0178a5d00963eec3f487bb0006297493f80288013000c00440178096005a016c011004e088c31580e500590086018802080870dfc01040418616008201fc26b004100f61918020805700ac0104037863e008201ac319004100ce010800d115d008e19f8020802700340098035027a00cc0f58011006e0a0c1118e65225606b43c680230e86024a01bc037073e1e34621899c806f0a0c11180331cca0a3c1468540802704f401a800d132607ac73d80070025) (ReplayFast.packedGroup 1 0x3000200640028013130d00160018029000200644cb80070022267402580270c5601543db4001800e007400080190066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37985 : (runProg 6 (evenMask 217) (s37985,get4 s37985 0) p37985).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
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
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6109 := (m.poolC false [9, 15] [57] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h46 h63 h64 h78 h84 h90 h96 h104 h107 h108 h116 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37985 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3820,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z843 65),(R (R Z5198 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1787 u43 43),Z6138,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2691 u56 56),Z6862,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨Z165,(R (R Z4254 u26 26) u90 90),Z165,Z165⟩,⟨(R Z1075 u117 117),(R (R Z5367 u26 26) u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1977,(R (R Z6344 u16 16) u116 116),Z1977,Z1977⟩,⟨(R u121 Z2964 121),(R Z7097 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4464 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1279 121),(R Z5593 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z6584 u104 104),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3339,(R (R Z7446 u16 16) u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u108 Z581 108),Z4887,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u63 Z1568 63),(R Z5972 u16 16),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u108 Z2487 108),Z6770,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3593,(R (R Z7752 u28 28) u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3868,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5288 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1828,Z6208,Z1828,Z1828⟩,⟨(R u62 Z2789 62),Z6889,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4274 u26 26) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1110,(R (R Z5398 u26 26) u90 90),Z1110,Z1110⟩,⟨(R u71 Z2023 71),Z6398,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3048 121),(R (R Z7192 u16 16) u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4548,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1373,Z5661,Z1373,Z1373⟩,⟨(R u108 Z2287 108),(R Z6646 u116 116),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3388,(R Z7487 u16 16),Z3388,Z3388⟩⟩,⟨⟨(R u14 Z609 14),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1659,Z6006,Z1659,Z1659⟩,⟨Z2572,(R (R Z6791 u16 16) u116 116),Z2572,Z2572⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3984,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z961,(R (R (R Z5323 u26 26) u90 90) u117 117),Z961,Z961⟩,⟨Z1894,Z6262,Z1894,Z1894⟩,⟨(R u120 Z2908 120),(R Z6937 u16 16),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4307 u26 26) u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1137 7),(R Z5427 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6460,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3199 126),(R Z7301 u16 16),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4756 u84 84),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5748 u117 117),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2339,Z6715,Z2339,Z2339⟩,⟨Z3451,(R Z7586 u116 116),Z3451,Z3451⟩⟩,⟨⟨Z705,(R (R Z5121 u84 84) u96 96),Z705,Z705⟩,⟨Z1706,(R Z6042 u16 16),Z1706,Z1706⟩,⟨Z2613,Z6812,Z2613,Z2613⟩,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4168 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,(R (R (R Z5345 u26 26) u90 90) u96 96),Z1023,Z1023⟩,⟨Z1931,(R (R Z6309 u16 16) u28 28),Z1931,Z1931⟩,⟨(R (R u57 Z2948 57) u61 61),Z7062,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z326 71),Z4392,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1174 71),(R Z5513 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z6533 u28 28),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7408 u16 16),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u107 Z535 107),(R (R (R Z4795 u26 26) u90 90) u117 117),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1487,(R Z5894 u16 16),Z1487,Z1487⟩,⟨Z2405,(R Z6743 u104 104),Z2405,Z2405⟩,⟨Z3519,Z7654,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z751 71),(R Z5151 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1750,(R Z6084 u104 104),Z1750,Z1750⟩,⟨(R Z2662 u116 116),(R Z6840 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z851 65),(R (R Z5203 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1792,(R Z6152 u104 104),Z1792,Z1792⟩,⟨Z2731,(R Z6867 u116 116),Z2731,Z2731⟩⟩,⟨⟨Z189,(R (R Z4259 u26 26) u90 90),Z189,Z189⟩,⟨Z1080,(R (R Z5374 u26 26) u90 90),Z1080,Z1080⟩,⟨(R u7 Z1987 7),(R Z6362 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7135 u28 28) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4490,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1352,(R Z5606 u96 96),Z1352,Z1352⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6600,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3353,(R (R (R Z7451 u16 16) u28 28) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z586,(R Z5058 u84 84),Z586,Z586⟩,⟨Z1590,Z5980,Z1590,Z1590⟩,⟨Z2507,(R Z6774 u104 104),Z2507,Z2507⟩,⟨Z3613,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3876,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z915 u90 90),Z5301,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1837,Z6224,Z1837,Z1837⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6893,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u14 Z265 14),(R (R Z4286 u26 26) u90 90),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1116,(R (R (R Z5404 u26 26) u90 90) u117 117),Z1116,Z1116⟩,⟨Z2052,(R Z6412 u28 28),Z2052,Z2052⟩,⟨Z3071,(R Z7248 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z431 65),Z4584,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1381,Z5693,Z1381,Z1381⟩,⟨Z2308,(R Z6656 u104 104),Z2308,Z2308⟩,⟨Z3425,Z7500,Z3425,Z3425⟩⟩,⟨⟨Z641,(R Z5091 u84 84),Z641,Z641⟩,⟨(R u1 Z1674 1),Z6018,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2581,(R Z6796 u28 28),Z2581,Z2581⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4124 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z968 u84 84),(R (R Z5329 u26 26) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1899,Z6272,Z1899,Z1899⟩,⟨(R u120 (R (R Z2927 u104 104) u116 116) 120),Z6948,(R u120 (R (R Z2927 u104 104) u116 116) 120),(R u120 (R (R Z2927 u104 104) u116 116) 120)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4320 u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1145 7),(R Z5437 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),Z6472,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3203 126),Z7334,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z499,(R Z4763 u84 84),Z499,Z499⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z5770 u117 117),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2346,Z6724,Z2346,Z2346⟩,⟨Z3456,(R Z7591 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z722 7),(R Z5127 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1724,Z6050,Z1724,Z1724⟩,⟨Z2632,Z6820,Z2632,Z2632⟩,Z3735⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4182 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1038,(R (R (R Z5350 u26 26) u90 90) u96 96),Z1038,Z1038⟩,⟨(R Z1945 u46 46),(R Z6314 u16 16),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2952 121),(R Z7070 u16 16),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4407 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1193,(R Z5519 u96 96),Z1193,Z1193⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z6540 u28 28),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R (R Z7413 u16 16) u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z548,Z4802,Z548,Z548⟩,⟨Z1497,Z5926,Z1497,Z1497⟩,⟨(R Z2423 u43 43),(R Z6749 u16 16),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3528,(R Z7734 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R Z806 u78 78),(R Z5173 u84 84),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1755,(R Z6096 u116 116),Z1755,Z1755⟩,⟨Z2668,(R Z6845 u28 28),Z2668,Z2668⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3858,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z859,(R Z5218 u117 117),Z859,Z859⟩,⟨(R u107 Z1808 107),Z6180,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2741 u61 61),(R (R Z6876 u104 104) u116 116),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z194,(R (R (R Z4264 u26 26) u90 90) u96 96),Z194,Z194⟩,⟨Z1095,(R (R (R Z5378 u26 26) u90 90) u117 117),Z1095,Z1095⟩,⟨(R u7 Z1995 7),Z6378,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7153 u104 104),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4500 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1363 u28 28),(R Z5636 u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2279 108),Z6620,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3372,(R (R Z7459 u16 16) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u108 Z590 108),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5990 u28 28),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u57 Z2525 57),(R Z6781 u16 16),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3618,(R Z7801 u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z926,(R (R (R Z5314 u26 26) u90 90) u96 96),Z926,Z926⟩,⟨(R u108 Z1859 108),Z6238,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u126 Z2818 126),Z6898,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z286,(R (R Z4291 u26 26) u90 90),Z286,Z286⟩,⟨Z1124,(R (R (R Z5413 u26 26) u90 90) u117 117),Z1124,Z1124⟩,⟨(R Z2056 u56 56),Z6428,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u108 Z3116 108),(R (R Z7285 u104 104) u116 116),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u14 Z447 14),(R Z4659 u117 117),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1388,(R Z5703 u117 117),Z1388,Z1388⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6680 u104 104),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3433,Z7515,Z3433,Z3433⟩⟩,⟨⟨(R Z649 u78 78),(R Z5100 u84 84),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u65 Z1692 65),Z6028,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2586,Z6803,Z2586,Z2586⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4131 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z974,(R (R Z5334 u26 26) u90 90),Z974,Z974⟩,⟨(R Z1921 u117 117),Z6292,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2933 57),(R Z6995 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4352,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),Z5447,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2161 u46 46),(R Z6488 u116 116),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3207 126),(R (R Z7360 u28 28) u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z519 u43 43),(R (R (R Z4786 u26 26) u90 90) u96 96),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1464,(R Z5784 u117 117),Z1464,Z1464⟩,⟨(R u126 Z2382 126),(R Z6733 u16 16),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3495,(R Z7596 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u71 Z736 71),(R Z5133 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1734,Z6066,Z1734,Z1734⟩,⟨Z2652,(R Z6824 u104 104),Z2652,Z2652⟩,Z3741⟩⟩,⟨⟨⟨Z141,(R (R Z4191 u26 26) u90 90),Z141,Z141⟩,⟨Z1047,(R (R Z5356 u26 26) u90 90),Z1047,Z1047⟩,⟨Z1959,(R Z6324 u16 16),Z1959,Z1959⟩,⟨(R u121 Z2956 121),(R Z7074 u16 16),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z334,(R Z4424 u96 96),Z334,Z334⟩,⟨(R u120 Z1212 120),Z5536,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u108 (R u107 Z2225 107) 108),(R (R Z6552 u28 28) u104 104),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3319,(R Z7422 u16 16),Z3319,Z3319⟩⟩,⟨⟨Z573,(R Z4822 u117 117),Z573,Z573⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z5954,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R u107 Z2438 107),Z6757,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3547,(R Z7740 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z5183 u84 84) u117 117),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1759,(R Z6109 u16 16),Z1759,Z1759⟩,⟨Z2675,Z6850,Z2675,Z2675⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3862,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z885 u26 26),Z5262,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1821,(R Z6194 u28 28),Z1821,Z1821⟩,⟨Z2772,Z6885,Z2772,Z2772⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4269 u26 26) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1104,(R (R Z5392 u26 26) u90 90),Z1104,Z1104⟩,⟨(R u71 Z2018 71),Z6390,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7165 u104 104) u116 116),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u65 Z415 65),Z4531,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1368,(R (R Z5643 u96 96) u117 117),Z1368,Z1368⟩,⟨(R u108 Z2283 108),Z6632,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3382,(R (R Z7472 u16 16) u116 116),Z3382,Z3382⟩⟩,⟨⟨Z599,(R (R (R Z5080 u26 26) u84 84) u90 90),Z599,Z599⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5998,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),(R Z6785 u16 16),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3633,Z7822,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3884,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z941,(R (R Z5319 u26 26) u90 90),Z941,Z941⟩,⟨Z1879,Z6252,Z1879,Z1879⟩,⟨(R Z2848 u56 56),(R Z6933 u16 16),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R Z295 u78 78),(R (R (R Z4298 u26 26) u90 90) u117 117),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1128,Z5423,Z1128,Z1128⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6448,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z7296 u16 16),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4696 u117 117),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1392,(R Z5734 u117 117),Z1392,Z1392⟩,⟨Z2330,(R Z6704 u116 116),Z2330,Z2330⟩,⟨Z3443,(R Z7550 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46),(R Z5109 u84 84),(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1700 65),Z6034,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2608 u116 116),Z6807,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4142 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z982,(R (R (R Z5340 u26 26) u90 90) u96 96),Z982,Z982⟩,⟨Z1925,(R Z6300 u16 16),Z1925,Z1925⟩,⟨(R u57 Z2941 57),Z7037,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4376,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),Z5483,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2173 108),Z6512,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u63 Z3228 63),(R Z7399 u16 16),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z525,(R (R Z4791 u26 26) u90 90),Z525,Z525⟩,⟨(R (R Z1472 u30 30) u61 61),Z5855,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2396 u78 78),Z6739,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3503,Z7622,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z745 71),(R Z5142 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1743,Z6076,Z1743,Z1743⟩,⟨Z2658,Z6830,Z2658,Z2658⟩,Z3759⟩⟩,⟨⟨⟨Z161,Z4236,Z161,Z161⟩,⟨Z1070,(R (R Z5361 u26 26) u90 90),Z1070,Z1070⟩,⟨(R Z1973 u104 104),(R (R Z6332 u16 16) u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2960 121),(R Z7079 u16 16),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4440 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1248 57),(R Z5562 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2233 107),(R Z6568 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3326,(R Z7435 u16 16),Z3326,Z3326⟩⟩,⟨⟨Z577,Z4854,Z577,Z577⟩,⟨(R u63 Z1560 63),Z5964,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6762 u116 116),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3575,(R Z7745 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5194 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1763,Z6124,Z1763,Z1763⟩,⟨Z2682,Z6856,Z2682,Z2682⟩,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),(R (R Z5200 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,Z6142,Z1788,Z1788⟩,⟨Z2722,Z6863,Z2722,Z2722⟩⟩,⟨⟨Z166,(R (R Z4255 u26 26) u90 90),Z166,Z166⟩,⟨Z1076,(R (R Z5368 u26 26) u90 90),Z1076,Z1076⟩,⟨(R u7 Z1981 7),(R Z6348 u16 16),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7128 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),Z4472,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1280 121),(R (R Z5594 u96 96) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6592,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3341,(R (R Z7447 u16 16) u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u108 Z582 108),Z4889,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u63 Z1569 63),Z5974,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u108 Z2493 108),Z6771,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3595,(R Z7753 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5294 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1830,Z6212,Z1830,Z1830⟩,⟨(R u62 Z2790 62),Z6890,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z247,(R (R Z4275 u26 26) u90 90),Z247,Z247⟩,⟨Z1113,(R (R (R Z5399 u26 26) u90 90) u117 117),Z1113,Z1113⟩,⟨(R Z2024 u104 104),Z6400,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z7200 u16 16) u116 116),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4567,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1375,(R Z5668 u117 117),Z1375,Z1375⟩,⟨(R u108 Z2288 108),(R Z6648 u116 116),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3390,Z7490,Z3390,Z3390⟩⟩,⟨⟨Z625,(R (R (R Z5086 u26 26) u84 84) u90 90),Z625,Z625⟩,⟨(R u1 Z1663 1),Z6008,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2573,(R Z6792 u16 16),Z2573,Z2573⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3985 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z964 u84 84),(R (R Z5325 u26 26) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1895,Z6264,Z1895,Z1895⟩,⟨(R u120 Z2913 120),(R Z6939 u16 16),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4308 u26 26) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),Z5429,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6464,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3200 126),(R (R Z7305 u16 16) u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4760 u84 84),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R (R Z1443 u90 90) u96 96),Z5762,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2342,(R Z6716 u16 16),Z2342,Z2342⟩,⟨Z3452,(R Z7588 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5122 u84 84) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,(R Z6044 u16 16),Z1712,Z1712⟩,⟨Z2619,Z6815,Z2619,Z2619⟩,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4170 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1027,(R (R (R Z5346 u26 26) u90 90) u96 96),Z1027,Z1027⟩,⟨Z1936,(R (R Z6310 u16 16) u28 28),Z1936,Z1936⟩,⟨(R u121 Z2949 121),(R Z7063 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4400,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1175 71),(R Z5515 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z6534 u28 28),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7409 u16 16) u116 116),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4797 u26 26) u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1490,Z5898,Z1490,Z1490⟩,⟨(R u63 Z2409 63),Z6745,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3521,(R Z7688 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z754,(R (R Z5153 u84 84) u117 117),Z754,Z754⟩,⟨Z1751,Z6090,Z1751,Z1751⟩,⟨(R Z2663 u116 116),(R Z6841 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3833,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1797,Z6172,Z1797,Z1797⟩,⟨Z2735,Z6868,Z2735,Z2735⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4260 u26 26) u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1082,(R (R Z5375 u26 26) u90 90),Z1082,Z1082⟩,⟨(R u7 Z1990 7),Z6370,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7136 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z386 u104 104),Z4496,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1358,(R (R Z5613 u96 96) u117 117),Z1358,Z1358⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6604,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3355,(R (R Z7452 u16 16) u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u108 Z587 108),(R Z5062 u84 84),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1591,Z5982,Z1591,Z1591⟩,⟨(R u57 Z2509 57),Z6776,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3614,(R (R Z7766 u28 28) u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3877,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5303 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u108 Z1846 108),(R Z6228 u116 116),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6894,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4288 u26 26) u90 90),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1119,(R (R Z5406 u26 26) u90 90),Z1119,Z1119⟩,⟨(R Z2053 u56 56),Z6416,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R Z3092 u44 44) u64 64),(R (R Z7255 u28 28) u116 116),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z436,Z4627,Z436,Z436⟩,⟨Z1384,(R Z5694 u117 117),Z1384,Z1384⟩,⟨Z2310,Z6664,Z2310,Z2310⟩,⟨Z3427,Z7501,Z3427,Z3427⟩⟩,⟨⟨Z644,(R Z5092 u84 84),Z644,Z644⟩,⟨(R u1 Z1677 1),Z6020,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2582,Z6797,Z2582,Z2582⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z969,(R (R Z5330 u26 26) u90 90),Z969,Z969⟩,⟨Z1902,(R Z6276 u104 104),Z1902,Z1902⟩,⟨(R u120 (R Z2928 u104 104) 120),(R Z6961 u28 28),(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩⟩,⟨⟨(R u7 Z312 7),Z4322,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1146 7),(R Z5438 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,(R Z6476 u104 104),Z2136,Z2136⟩,⟨(R u126 Z3204 126),(R Z7341 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z514,(R (R Z4768 u26 26) u90 90),Z514,Z514⟩,⟨Z1447,(R Z5775 u117 117),Z1447,Z1447⟩,⟨Z2347,Z6725,Z2347,Z2347⟩,⟨Z3458,(R (R Z7592 u28 28) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z723 7),(R Z5128 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1726,Z6052,Z1726,Z1726⟩,⟨Z2635,Z6821,Z2635,Z2635⟩,Z3737⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4184 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1041,(R (R Z5352 u26 26) u90 90),Z1041,Z1041⟩,⟨(R Z1949 u46 46),(R Z6316 u16 16),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2953 121),(R Z7071 u16 16),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4408 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1199,Z5524,Z1199,Z1199⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z6546 u28 28),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7414 u16 16),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R Z4813 u96 96),(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨Z1498,Z5930,Z1498,Z1498⟩,⟨(R u107 Z2428 107),Z6752,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3534,(R Z7735 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z5176 u84 84),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1756,Z6098,Z1756,Z1756⟩,⟨Z2669,(R (R Z6846 u28 28) u116 116),Z2669,Z2669⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3859,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z864,Z5247,Z864,Z864⟩,⟨Z1814,Z6184,Z1814,Z1814⟩,⟨(R Z2743 u61 61),(R Z6881 u116 116),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4266 u26 26) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1098 u30 30),(R (R Z5380 u26 26) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1996 7),Z6380,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),(R Z7156 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4506,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1364 u28 28),(R Z5638 u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2280 108),(R Z6622 u116 116),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3373,(R Z7465 u16 16),Z3373,Z3373⟩⟩,⟨⟨(R u108 Z591 108),(R (R (R (R Z5075 u26 26) u84 84) u90 90) u96 96),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5992 u28 28),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u121 Z2535 121),(R Z6782 u16 16),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3619,(R (R Z7810 u104 104) u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3881,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z935,(R (R Z5315 u26 26) u90 90),Z935,Z935⟩,⟨(R (R Z1867 u104 104) u116 116),Z6240,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2825,(R Z6899 u116 116),Z2825,Z2825⟩⟩,⟨⟨Z289,(R (R Z4292 u26 26) u90 90),Z289,Z289⟩,⟨Z1125,(R Z5418 u96 96),Z1125,Z1125⟩,⟨Z2083,(R Z6432 u104 104),Z2083,Z2083⟩,⟨(R Z3119 u116 116),(R Z7293 u16 16),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u14 Z453 14),Z4668,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1389,(R Z5713 u117 117),Z1389,Z1389⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z6682 u104 104) u116 116),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3434,Z7516,Z3434,Z3434⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z5102 u84 84) u96 96),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u65 Z1694 65),Z6029,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2596,(R Z6804 u116 116),Z2596,Z2596⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4132 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z976,(R (R Z5335 u26 26) u90 90),Z976,Z976⟩,⟨(R Z1922 u117 117),(R Z6294 u16 16),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2936 57),(R (R Z6996 u28 28) u104 104),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4356 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),Z5452,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6492,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u126 Z3208 126),Z7364,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z520,(R (R Z4787 u26 26) u90 90),Z520,Z520⟩,⟨(R (R Z1469 u30 30) u61 61),Z5826,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2386 126),Z6735,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3498,(R Z7610 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z739 71),(R Z5136 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1735,Z6068,Z1735,Z1735⟩,⟨Z2655,Z6826,Z2655,Z2655⟩,Z3752⟩⟩,⟨⟨⟨Z158,Z4200,Z158,Z158⟩,⟨Z1049,(R (R Z5357 u26 26) u90 90),Z1049,Z1049⟩,⟨Z1968,(R Z6326 u16 16),Z1968,Z1968⟩,⟨(R u121 Z2957 121),(R Z7075 u16 16),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4428 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u120 Z1224 120),Z5559,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u107 Z2226 107),(R Z6558 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3321,(R (R Z7424 u16 16) u28 28),Z3321,Z3321⟩⟩,⟨⟨Z574,(R Z4827 u96 96),Z574,Z574⟩,⟨Z1553,Z5956,Z1553,Z1553⟩,⟨(R u107 Z2440 107),Z6758,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3550,(R Z7741 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z811,(R Z5185 u84 84),Z811,Z811⟩,⟨Z1760,(R Z6110 u16 16),Z1760,Z1760⟩,⟨Z2676,(R Z6851 u104 104),Z2676,Z2676⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z887,Z5263,Z887,Z887⟩,⟨Z1822,(R Z6196 u28 28),Z1822,Z1822⟩,⟨(R u62 Z2777 62),(R Z6886 u16 16),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4270 u26 26) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,(R (R (R Z5393 u26 26) u90 90) u117 117),Z1105,Z1105⟩,⟨(R u71 Z2019 71),Z6392,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3033 57),Z7179,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4536,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1369,(R (R Z5648 u96 96) u117 117),Z1369,Z1369⟩,⟨(R u108 Z2284 108),(R Z6634 u104 104),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3384,(R (R Z7480 u16 16) u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u14 Z602 14),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z6000,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R Z6786 u16 16),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3642,(R (R Z7825 u104 104) u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3885,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z942,(R (R Z5320 u26 26) u90 90),Z942,Z942⟩,⟨Z1885,(R Z6254 u28 28),Z1885,Z1885⟩,⟨(R u120 Z2857 120),(R Z6934 u16 16),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z296,(R (R (R Z4299 u26 26) u90 90) u117 117),Z296,Z296⟩,⟨Z1129,Z5424,Z1129,Z1129⟩,⟨(R u121 Z2115 121),Z6452,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3195 126),(R (R Z7297 u16 16) u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z488 u78 78),Z4704,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1393,(R Z5739 u117 117),Z1393,Z1393⟩,⟨Z2332,Z6708,Z2332,Z2332⟩,⟨Z3445,(R Z7566 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),(R (R Z5111 u84 84) u117 117),(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1701 65),Z6036,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2610 u116 116),(R Z6808 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4144 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z983,(R (R (R Z5341 u26 26) u90 90) u96 96),Z983,Z983⟩,⟨Z1927,(R Z6302 u16 16),Z1927,Z1927⟩,⟨(R u57 Z2945 57),(R Z7053 u16 16),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4380,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),(R Z5495 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2175 108),(R Z6516 u104 104),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u63 Z3229 63),(R Z7400 u16 16),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z4792 u26 26) u90 90),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1475,(R Z5858 u117 117),Z1475,Z1475⟩,⟨Z2401,Z6740,Z2401,Z2401⟩,⟨Z3505,(R Z7632 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z746 71),(R Z5143 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1744,Z6078,Z1744,Z1744⟩,⟨Z2659,Z6832,Z2659,Z2659⟩,Z3760⟩⟩,⟨⟨⟨Z162,(R Z4240 u117 117),Z162,Z162⟩,⟨(R Z1072 u117 117),(R (R Z5363 u26 26) u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1974 u104 104),(R Z6338 u16 16),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2961 121),(R (R Z7080 u16 16) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4448 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1274 121),(R Z5573 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 Z2241 107),Z6574,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3328,(R (R Z7442 u16 16) u116 116),Z3328,Z3328⟩⟩,⟨⟨Z578,(R Z4855 u117 117),Z578,Z578⟩,⟨(R u63 Z1562 63),Z5966,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R Z6764 u16 16),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3579,(R (R Z7746 u28 28) u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5195 u26 26) u90 90) u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1764,(R Z6130 u28 28),Z1764,Z1764⟩,⟨Z2686,Z6857,Z2686,Z2686⟩,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3824,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z847 65),(R (R Z5201 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1790 u43 43),Z6144,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2723,(R Z6864 u104 104),Z2723,Z2723⟩⟩,⟨⟨Z180,(R (R Z4256 u26 26) u90 90),Z180,Z180⟩,⟨Z1077,(R (R (R Z5369 u26 26) u90 90) u117 117),Z1077,Z1077⟩,⟨(R u7 Z1984 7),Z6350,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7130 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z365 71),Z4474,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1282 u90 90),(R Z5596 u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z6594 u116 116),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3351,(R (R (R Z7448 u16 16) u28 28) u104 104),Z3351,Z3351⟩⟩,⟨⟨Z584,Z4892,Z584,Z584⟩,⟨(R u63 Z1571 63),Z5976,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u108 Z2499 108),Z6772,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3596,(R (R Z7754 u28 28) u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z913 u84 84),Z5296,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1831,(R Z6214 u104 104),Z1831,Z1831⟩,⟨(R u62 Z2792 62),(R Z6891 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z259,(R (R Z4276 u26 26) u90 90),Z259,Z259⟩,⟨Z1114,(R (R Z5401 u26 26) u90 90),Z1114,Z1114⟩,⟨Z2041,Z6404,Z2041,Z2041⟩,⟨(R u121 Z3059 121),Z7204,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4574 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1376,Z5670,Z1376,Z1376⟩,⟨(R u108 Z2294 108),Z6652,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3422,(R Z7491 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z637,(R Z5088 u84 84),Z637,Z637⟩,⟨(R u1 Z1666 1),(R Z6010 u104 104),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2576,Z6793,Z2576,Z2576⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3986 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5327 u26 26) u90 90) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1897,Z6266,Z1897,Z1897⟩,⟨(R u120 (R (R Z2925 u104 104) u116 116) 120),(R Z6940 u16 16),(R u120 (R (R Z2925 u104 104) u116 116) 120),(R u120 (R (R Z2925 u104 104) u116 116) 120)⟩⟩,⟨⟨(R u7 Z306 7),Z4313,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1141 7),(R Z5432 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6466,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3201 126),Z7309,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z493,(R Z4761 u84 84),Z493,Z493⟩,⟨(R (R Z1444 u84 84) u90 90),Z5766,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2344,Z6719,Z2344,Z2344⟩,⟨Z3454,(R Z7589 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5123 u84 84) u96 96) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1714,Z6046,Z1714,Z1714⟩,⟨Z2620,(R Z6816 u116 116),Z2620,Z2620⟩,Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4172 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1030,(R (R (R Z5347 u26 26) u90 90) u96 96),Z1030,Z1030⟩,⟨Z1937,(R (R Z6312 u16 16) u28 28),Z1937,Z1937⟩,⟨(R u121 Z2950 121),(R Z7068 u16 16),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4404,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1182,(R Z5516 u96 96),Z1182,Z1182⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z6536 u28 28),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7411 u16 16),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z540,Z4799,Z540,Z540⟩,⟨Z1495,Z5906,Z1495,Z1495⟩,⟨(R u63 Z2411 63),(R Z6746 u116 116),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3522,(R (R Z7695 u28 28) u116 116),Z3522,Z3522⟩⟩,⟨⟨Z791,(R Z5167 u84 84),Z791,Z791⟩,⟨Z1752,Z6092,Z1752,Z1752⟩,⟨(R Z2664 u116 116),(R Z6842 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3837,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z854 65),(R (R Z5206 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z1799 107),(R Z6174 u16 16),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2738,Z6871,Z2738,Z2738⟩⟩,⟨⟨(R Z191 u84 84),(R (R (R Z4262 u26 26) u90 90) u96 96),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1088,(R (R Z5376 u26 26) u90 90),Z1088,Z1088⟩,⟨(R u7 Z1992 7),Z6374,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7145,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z387,(R Z4498 u117 117),Z387,Z387⟩,⟨Z1359,(R Z5627 u96 96),Z1359,Z1359⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z6610 u104 104),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3357,(R Z7454 u16 16),Z3357,Z3357⟩⟩,⟨⟨(R u108 Z588 108),(R (R Z5069 u84 84) u117 117),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R Z1600 u96 96),Z5984,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u57 Z2512 57),(R Z6779 u16 16),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3615,(R (R Z7768 u28 28) u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3878,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,(R Z5308 u117 117),Z917,Z917⟩,⟨Z1848,Z6232,Z1848,Z1848⟩,⟨(R u126 Z2815 126),Z6895,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z270,(R (R Z4289 u26 26) u90 90),Z270,Z270⟩,⟨Z1121,(R (R (R Z5408 u26 26) u90 90) u117 117),Z1121,Z1121⟩,⟨(R Z2054 u56 56),Z6420,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7262,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z440,(R Z4635 u117 117),Z440,Z440⟩,⟨Z1385,Z5696,Z1385,Z1385⟩,⟨Z2313,(R Z6668 u116 116),Z2313,Z2313⟩,⟨Z3428,(R Z7512 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R Z646 u78 78),(R Z5094 u84 84),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u1 Z1678 1),(R Z6022 u116 116),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2584,Z6799,Z2584,Z2584⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4127 u26 26) u84 84) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z971,(R (R Z5332 u26 26) u90 90),Z971,Z971⟩,⟨Z1919,Z6284,Z1919,Z1919⟩,⟨(R u120 (R (R Z2929 u104 104) u116 116) 120),(R Z6992 u28 28),(R u120 (R (R Z2929 u104 104) u116 116) 120),(R u120 (R (R Z2929 u104 104) u116 116) 120)⟩⟩,⟨⟨(R u7 Z315 7),Z4328,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),(R (R Z5439 u96 96) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6484,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u126 Z3205 126),(R Z7353 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4784 u26 26) u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1459,Z5777,Z1459,Z1459⟩,⟨(R u126 Z2377 126),Z6728,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3489,(R Z7594 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z725 7),(R Z5130 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1727,Z6056,Z1727,Z1727⟩,⟨Z2637,Z6822,Z2637,Z2637⟩,Z3738⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4189 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,(R (R Z5353 u26 26) u90 90),Z1044,Z1044⟩,⟨(R Z1950 u46 46),(R Z6318 u16 16),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2954 121),(R (R Z7072 u16 16) u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4416,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1205 u56 56),Z5526,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z6548 u28 28),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3317,(R Z7420 u16 16),Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),Z4818,(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨Z1499,(R Z5934 u104 104),Z1499,Z1499⟩,⟨(R u107 Z2432 107),Z6755,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3545,(R Z7738 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z5178 u84 84),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1757,Z6100,Z1757,Z1757⟩,⟨Z2670,Z6848,Z2670,Z2670⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3860,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z868,Z5260,Z868,Z868⟩,⟨Z1818,Z6188,Z1818,Z1818⟩,⟨(R Z2744 u61 61),(R Z6883 u116 116),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4267 u26 26) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1102 u30 30),(R (R Z5390 u26 26) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1997 7),(R Z6382 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3022 57),(R Z7158 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z404 1),Z4508,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1365 u28 28),(R (R Z5639 u96 96) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2281 108),Z6628,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3375,(R (R Z7469 u16 16) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u108 Z592 108),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5993,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u121 Z2541 121),(R (R Z6783 u16 16) u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3620,(R Z7815 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3882,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z938,(R (R Z5316 u26 26) u90 90),Z938,Z938⟩,⟨Z1871,Z6244,Z1871,Z1871⟩,⟨(R u63 Z2836 63),Z6900,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z292,(R (R Z4295 u26 26) u90 90),Z292,Z292⟩,⟨Z1126,Z5419,Z1126,Z1126⟩,⟨(R u57 Z2089 57),Z6440,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7294 u16 16),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u14 Z458 14),(R Z4679 u117 117),(R u14 Z458 14),(R u14 Z458 14)⟩,⟨Z1390,Z5715,Z1390,Z1390⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6684 u104 104) u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3437,(R Z7520 u116 116),Z3437,Z3437⟩⟩,⟨⟨Z651,(R Z5105 u84 84),Z651,Z651⟩,⟨(R u65 Z1695 65),Z6030,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2605,Z6805,Z2605,Z2605⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4136 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z977,(R (R (R Z5336 u26 26) u90 90) u117 117),Z977,Z977⟩,⟨(R Z1923 u117 117),(R Z6296 u16 16),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2937 57),(R (R Z6999 u28 28) u116 116),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4364,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),Z5456,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 Z2164 108),Z6500,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 Z3209 126),Z7367,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z522,(R (R Z4788 u26 26) u90 90),Z522,Z522⟩,⟨(R (R Z1470 u30 30) u61 61),Z5838,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2388 126),Z6736,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3500,Z7612,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z740 71),(R Z5138 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1739,Z6070,Z1739,Z1739⟩,⟨Z2656,(R Z6827 u116 116),Z2656,Z2656⟩,Z3756⟩⟩,⟨⟨⟨Z159,Z4208,Z159,Z159⟩,⟨Z1051,(R (R Z5358 u26 26) u90 90),Z1051,Z1051⟩,⟨(R Z1971 u104 104),(R Z6328 u16 16),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2958 121),(R Z7076 u16 16),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4432 u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5560,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u107 Z2230 107),(R (R Z6562 u28 28) u116 116),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3322,(R (R Z7432 u16 16) u116 116),Z3322,Z3322⟩⟩,⟨⟨Z575,(R (R Z4834 u96 96) u117 117),Z575,Z575⟩,⟨Z1554,Z5960,Z1554,Z1554⟩,⟨(R Z2451 u127 127),(R Z6759 u104 104),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3572,(R Z7742 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5188 u84 84) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1761,(R Z6112 u16 16),Z1761,Z1761⟩,⟨Z2680,Z6853,Z2680,Z2680⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z897,(R Z5264 u117 117),Z897,Z897⟩,⟨Z1824,Z6200,Z1824,Z1824⟩,⟨(R u62 Z2780 62),Z6887,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4271 u26 26) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1107,(R (R Z5395 u26 26) u90 90),Z1107,Z1107⟩,⟨(R u71 Z2021 71),(R Z6394 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3046 121),Z7185,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4539 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1370,Z5657,Z1370,Z1370⟩,⟨(R u108 Z2285 108),(R Z6636 u104 104),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3385,(R (R (R Z7481 u16 16) u104 104) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u14 Z603 14),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z6002,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R Z2556 u117 117),(R (R Z6788 u16 16) u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3644,(R (R Z7846 u104 104) u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3886,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z943,(R (R Z5321 u26 26) u90 90),Z943,Z943⟩,⟨Z1888,(R Z6256 u28 28),Z1888,Z1888⟩,⟨(R u120 Z2858 120),(R Z6935 u16 16),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R Z297 u78 78),(R (R (R Z4300 u26 26) u90 90) u117 117),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u7 Z1132 7),Z5425,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),(R Z6454 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3197 126),(R Z7298 u16 16),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4716 u117 117),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1430,Z5741,Z1430,Z1430⟩,⟨Z2334,Z6713,Z2334,Z2334⟩,⟨Z3446,(R Z7568 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R (R Z5115 u84 84) u96 96),(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨(R u65 Z1703 65),Z6040,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2611,Z6809,Z2611,Z2611⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4148 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z986,(R (R (R Z5342 u26 26) u90 90) u96 96),Z986,Z986⟩,⟨Z1928,(R Z6304 u16 16),Z1928,Z1928⟩,⟨(R u57 Z2946 57),Z7059,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4390,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1171 71),(R Z5499 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2177 108),Z6524,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u63 Z3230 63),(R (R Z7401 u16 16) u28 28),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u107 Z529 107),(R (R Z4793 u26 26) u90 90),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1479,Z5874,Z1479,Z1479⟩,⟨Z2403,Z6741,Z2403,Z2403⟩,⟨Z3506,Z7637,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5144 u84 84) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1746,Z6080,Z1746,Z1746⟩,⟨(R Z2660 u116 116),(R Z6837 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3762⟩⟩,⟨⟨⟨Z163,Z4248,Z163,Z163⟩,⟨(R Z1073 u117 117),(R (R Z5365 u26 26) u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1975,(R Z6340 u16 16),Z1975,Z1975⟩,⟨(R u121 Z2962 121),Z7084,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4452 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1276 121),(R Z5582 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6576,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3333,(R (R Z7444 u16 16) u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u108 Z579 108),Z4857,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u63 Z1563 63),Z5968,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),Z6766,(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3589,(R Z7747 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5196 u26 26) u90 90),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1765,(R Z6132 u28 28),Z1765,Z1765⟩,⟨(R Z2687 u56 56),(R Z6858 u104 104),(R Z2687 u56 56),(R Z2687 u56 56)⟩,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3825,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R (R Z5202 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1791 u43 43),Z6148,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2729,Z6866,Z2729,Z2729⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4257 u26 26) u90 90),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1079,(R (R Z5371 u26 26) u90 90),Z1079,Z1079⟩,⟨(R u7 Z1986 7),Z6354,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7134 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z366 71),Z4484,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1341,(R Z5602 u96 96),Z1341,Z1341⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6596 u116 116),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3352,(R (R Z7450 u16 16) u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u108 Z585 108),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1574,Z5978,Z1574,Z1574⟩,⟨(R Z2504 u104 104),Z6773,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3611,(R (R Z7757 u28 28) u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5299 u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1834,(R Z6216 u104 104),Z1834,Z1834⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6892,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u14 Z262 14),(R (R Z4284 u26 26) u90 90),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1115,(R (R Z5403 u26 26) u90 90),Z1115,Z1115⟩,⟨Z2048,(R Z6410 u28 28),Z2048,Z2048⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7217 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4575 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1378,Z5685,Z1378,Z1378⟩,⟨Z2295,(R Z6654 u104 104),Z2295,Z2295⟩,⟨Z3424,(R Z7499 u116 116),Z3424,Z3424⟩⟩,⟨⟨Z638,(R (R Z5089 u84 84) u96 96),Z638,Z638⟩,⟨(R u1 Z1672 1),(R Z6012 u104 104),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2579,Z6795,Z2579,Z2579⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3988 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z967 u84 84),(R (R Z5328 u26 26) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1898,Z6268,Z1898,Z1898⟩,⟨(R u120 (R Z2926 u116 116) 120),(R (R Z6941 u16 16) u104 104),(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩⟩,⟨⟨(R u7 Z308 7),Z4316,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1143 7),(R Z5435 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2126 121),Z6468,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3202 126),(R Z7322 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z496,(R Z4762 u84 84),Z496,Z496⟩,⟨(R (R Z1445 u84 84) u96 96),Z5768,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2345,Z6722,Z2345,Z2345⟩,⟨Z3455,(R Z7590 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5125 u84 84) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1723,Z6048,Z1723,Z1723⟩,⟨Z2623,Z6817,Z2623,Z2623⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4176 u84 84) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,(R (R (R (R Z5348 u26 26) u90 90) u96 96) u117 117),Z1032,Z1032⟩,⟨Z1940,(R Z6313 u16 16),Z1940,Z1940⟩,⟨(R u121 Z2951 121),(R Z7069 u16 16),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4405 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1187,(R (R Z5517 u96 96) u117 117),Z1187,Z1187⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z6538 u28 28),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7412 u16 16),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z546,(R Z4800 u96 96),Z546,Z546⟩,⟨Z1496,Z5918,Z1496,Z1496⟩,⟨(R u63 Z2415 63),Z6748,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3524,(R Z7733 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5172 u84 84),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1754,(R Z6094 u116 116),Z1754,Z1754⟩,⟨Z2665,(R (R Z6843 u28 28) u104 104),Z2665,Z2665⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),Z5216,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z1805 107),(R Z6176 u16 16),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2740 u61 61),(R Z6872 u116 116),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R Z192 u84 84),(R (R (R Z4263 u26 26) u90 90) u96 96),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1089,(R (R Z5377 u26 26) u90 90),Z1089,Z1089⟩,⟨(R u7 Z1993 7),Z6376,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3018,(R Z7150 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z389 1),(R Z4499 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1362 u28 28),(R (R Z5628 u96 96) u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z6612 u104 104),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3359,(R Z7458 u16 16),Z3359,Z3359⟩⟩,⟨⟨Z589,(R (R (R Z5073 u26 26) u84 84) u90 90),Z589,Z589⟩,⟨(R (R Z1601 u96 96) u127 127),Z5988,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u57 Z2518 57),(R Z6780 u16 16),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3616,(R Z7798 u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z921,(R (R Z5313 u26 26) u90 90),Z921,Z921⟩,⟨(R u108 Z1853 108),(R Z6236 u16 16),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u126 Z2816 126),(R Z6896 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z285,(R (R Z4290 u26 26) u90 90),Z285,Z285⟩,⟨Z1123,(R (R Z5410 u26 26) u90 90),Z1123,Z1123⟩,⟨(R Z2055 u56 56),Z6424,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7270 u116 116),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u14 Z441 14),Z4644,(R u14 Z441 14),(R u14 Z441 14)⟩,⟨Z1387,Z5700,Z1387,Z1387⟩,⟨(R (R Z2316 u46 46) u61 61),Z6672,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3430,Z7513,Z3430,Z3430⟩⟩,⟨⟨(R Z647 u78 78),(R Z5096 u84 84),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u65 Z1689 65),(R Z6024 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2585,Z6800,Z2585,Z2585⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4128 u26 26) u84 84) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z973,(R (R Z5333 u26 26) u90 90),Z973,Z973⟩,⟨(R Z1920 u117 117),(R Z6288 u116 116),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u120 (R (R Z2930 u104 104) u116 116) 120),(R Z6993 u28 28),(R u120 (R (R Z2930 u104 104) u116 116) 120),(R u120 (R (R Z2930 u104 104) u116 116) 120)⟩⟩,⟨⟨(R u7 Z316 7),Z4340,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),(R Z5441 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z6486 u116 116),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u126 Z3206 126),(R Z7354 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4785 u26 26) u90 90),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1461,(R Z5779 u117 117),Z1461,Z1461⟩,⟨(R u126 Z2380 126),Z6732,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3491,(R (R Z7595 u28 28) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z733 71),(R Z5132 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1729,(R Z6062 u28 28),Z1729,Z1729⟩,⟨Z2651,Z6823,Z2651,Z2651⟩,Z3739⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4190 u26 26) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1046,(R (R Z5355 u26 26) u90 90),Z1046,Z1046⟩,⟨Z1957,(R Z6320 u16 16),Z1957,Z1957⟩,⟨(R u121 Z2955 121),(R Z7073 u16 16),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4422 u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1207 u56 56),Z5534,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R (R Z6550 u28 28) u104 104),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3318,(R (R Z7421 u16 16) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z4821,(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R u126 Z1535 126),Z5942,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u107 Z2434 107),Z6756,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3546,(R (R Z7739 u28 28) u116 116),Z3546,Z3546⟩⟩,⟨⟨(R Z809 u96 96),(R Z5181 u84 84),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1758,Z6108,Z1758,Z1758⟩,⟨Z2674,Z6849,Z2674,Z2674⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z877,Z5261,Z877,Z877⟩,⟨Z1819,Z6192,Z1819,Z1819⟩,⟨(R Z2745 u61 61),Z6884,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4268 u26 26) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,(R (R Z5391 u26 26) u90 90),Z1103,Z1103⟩,⟨(R u71 Z2016 71),(R Z6384 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7161 u116 116),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u1 Z405 1),Z4524,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1366 u28 28),(R Z5641 u96 96),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 Z2282 108),Z6630,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3380,(R Z7471 u16 16),Z3380,Z3380⟩⟩,⟨⟨Z593,(R (R (R Z5078 u26 26) u84 84) u90 90),Z593,Z593⟩,⟨(R Z1605 u127 127),Z5996,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2542 121),(R Z6784 u16 16),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3632,(R Z7817 u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z35,Z3883,Z35,Z35⟩,⟨Z940,(R (R Z5317 u26 26) u90 90),Z940,Z940⟩,⟨Z1876,Z6248,Z1876,Z1876⟩,⟨(R u63 Z2839 63),(R Z6932 u16 16),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4296 u26 26) u90 90),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1127,Z5420,Z1127,Z1127⟩,⟨(R u57 Z2091 57),(R Z6444 u116 116),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7295 u16 16),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z470,Z4688,Z470,Z470⟩,⟨Z1391,(R Z5728 u117 117),Z1391,Z1391⟩,⟨Z2322,(R Z6688 u104 104),Z2322,Z2322⟩,⟨Z3439,(R (R Z7529 u28 28) u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u14 Z657 14),(R Z5107 u84 84),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u65 Z1698 65),Z6032,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2607 u116 116),Z6806,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4140 u84 84) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z980,(R (R Z5338 u26 26) u90 90),Z980,Z980⟩,⟨Z1924,(R Z6298 u16 16),Z1924,Z1924⟩,⟨(R u57 Z2940 57),(R Z7020 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4372 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),Z5462,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2171,Z6508,Z2171,Z2171⟩,⟨(R u126 Z3210 126),(R Z7398 u16 16),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z4789 u26 26) u90 90),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5841,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2391 126),(R Z6738 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3501,(R Z7616 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z742 71),(R Z5140 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1741,Z6074,Z1741,Z1741⟩,⟨Z2657,(R Z6829 u28 28),Z2657,Z2657⟩,Z3758⟩⟩,⟨⟨⟨Z160,Z4232,Z160,Z160⟩,⟨Z1054,(R (R (R Z5359 u26 26) u90 90) u117 117),Z1054,Z1054⟩,⟨(R Z1972 u104 104),(R (R Z6330 u16 16) u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2959 121),(R (R Z7077 u16 16) u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4439 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1235,Z5561,Z1235,Z1235⟩,⟨(R u107 Z2232 107),(R (R Z6564 u28 28) u116 116),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3323,(R (R Z7434 u16 16) u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u108 Z576 108),Z4844,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u63 Z1557 63),Z5962,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2454,Z6761,Z2454,Z2454⟩,⟨Z3574,(R (R Z7743 u28 28) u104 104),Z3574,Z3574⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5193 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1762,Z6114,Z1762,Z1762⟩,⟨Z2681,Z6855,Z2681,Z2681⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z909,Z5266,Z909,Z909⟩,⟨Z1825,Z6206,Z1825,Z1825⟩,⟨(R u62 Z2781 62),Z6888,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4272 u26 26) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,(R (R Z5397 u26 26) u90 90),Z1108,Z1108⟩,⟨(R u71 Z2022 71),(R Z6396 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7189 u16 16),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4540 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1372,(R Z5659 u117 117),Z1372,Z1372⟩,⟨(R u108 Z2286 108),Z6644,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3386,(R (R Z7486 u16 16) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u14 Z606 14),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z6004,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2560,(R Z6790 u16 16),Z2560,Z2560⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3918,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z958,(R (R Z5322 u26 26) u90 90),Z958,Z958⟩,⟨Z1893,Z6260,Z1893,Z1893⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z6936 u16 16) u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4306 u26 26) u90 90),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u7 Z1135 7),Z5426,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),(R Z6456 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3198 126),(R Z7300 u16 16),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z490 u90 90),(R (R (R Z4752 u26 26) u84 84) u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z5743 u117 117),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨Z2336,Z6714,Z2336,Z2336⟩,⟨Z3447,(R Z7578 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46),(R (R Z5119 u84 84) u96 96),(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1704 65),(R Z6041 u16 16),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2612 u116 116),Z6811,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3708⟩⟩,⟨⟨⟨Z87,(R Z4167 u84 84),Z87,Z87⟩,⟨Z989,(R (R (R Z5344 u26 26) u90 90) u96 96),Z989,Z989⟩,⟨Z1930,(R Z6308 u16 16),Z1930,Z1930⟩,⟨(R u57 Z2947 57),Z7061,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4391,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),(R Z5509 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2187,Z6532,Z2187,Z2187⟩,⟨(R u63 Z3231 63),(R Z7402 u16 16),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u107 Z532 107),(R (R Z4794 u26 26) u90 90),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1484,Z5878,Z1484,Z1484⟩,⟨(R u63 Z2404 63),Z6742,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3517,(R (R Z7650 u28 28) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z749 71),(R Z5146 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1749,(R Z6082 u104 104),Z1749,Z1749⟩,⟨(R Z2661 u116 116),(R Z6839 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3763⟩⟩,⟨⟨⟨Z164,(R (R Z4253 u26 26) u90 90),Z164,Z164⟩,⟨(R Z1074 u117 117),(R (R Z5366 u26 26) u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1976 u104 104),(R (R Z6342 u16 16) u116 116),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2963 121),Z7096,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4455 u96 96) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1277 121),(R Z5592 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6580,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3337,(R (R Z7445 u16 16) u28 28),Z3337,Z3337⟩⟩,⟨⟨Z580,(R Z4864 u117 117),Z580,Z580⟩,⟨(R u63 Z1566 63),(R Z5970 u16 16),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u108 Z2481 108),Z6767,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3591,(R (R Z7749 u28 28) u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5197 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1771,Z6136,Z1771,Z1771⟩,⟨(R Z2689 u56 56),(R Z6861 u116 116),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3809⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37985 ok37985)
