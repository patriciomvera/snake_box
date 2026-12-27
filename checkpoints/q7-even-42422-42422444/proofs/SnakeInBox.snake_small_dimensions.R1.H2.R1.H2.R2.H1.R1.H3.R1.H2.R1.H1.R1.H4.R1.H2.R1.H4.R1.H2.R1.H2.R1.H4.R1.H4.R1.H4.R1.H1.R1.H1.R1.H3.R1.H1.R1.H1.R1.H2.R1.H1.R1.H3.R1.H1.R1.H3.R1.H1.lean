import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s30514 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080949681804935196) (lf 57349) (lf 57349)) (node (lf 12819095707) (lf 8855337974269622157364) (lf 12819095707) (lf 12819095707)) (node (lf 12953575599) (lf 134701181108260) (lf 12953575599) (lf 12953575599)) (node (lf 131407143297191) (lf 972886377069330500) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 13490069641) (lf 13422362631) (lf 13490069641) (lf 13490069641)) (node (lf 127005875298467) (lf 8486529194683838267446) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729259987013) (lf 8191075019440519381000) (lf 57729259987013) (lf 57729259987013)) (lf 62129386946608)) (node (node (lf 3288604689) (lf 136347495776267) (lf 3288604689) (lf 3288604689)) (node (lf 12819226795) (lf 8412670172889455689804) (lf 12819226795) (lf 12819226795)) (node (lf 7449862223) (lf 7453205258689818394636) (lf 7449862223) (lf 7449862223)) (lf 7919747134)) (node (node (lf 14563942551) (lf 7379508371979579588652) (lf 14563942551) (lf 14563942551)) (node (lf 101717107859607) (lf 126459138850916) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909840411) (lf 972878685588357156) (lf 52232909840411) (lf 52232909840411)) (lf 3195179))) (node (node (node (lf 1335429) (lf 94567328989228) (lf 1335429) (lf 1335429)) (node (lf 12953329821) (lf 119858847760436) (lf 12953329821) (lf 12953329821)) (node (lf 106115691323553) (lf 16443179076) (lf 106115691323553) (lf 106115691323553)) (lf 66527500738633)) (node (node (lf 81000834017446539126980612) (lf 1117004865827602439) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101166211170440) (lf 8412670166292385923136) (lf 101166211170440) (lf 101166211170440)) (node (lf 57729796874249) (lf 891813890416492552) (lf 57729796874249) (lf 57729796874249)) (lf 2007251)) (node (node (lf 10403094675) (lf 810733701947621404) (lf 10403094675) (lf 10403094675)) (node (lf 12953460911) (lf 9150611993433217990732) (lf 12953460911) (lf 12953460911)) (node (lf 6107603027) (lf 828753600833699860) (lf 6107603027) (lf 6107603027)) (lf 3211529)) (node (node (lf 972878685320429716) (lf 9150449846254446313516) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 136901614297269) (lf 1117019159479009382) (lf 136901614297269) (lf 136901614297269)) (node (lf 52232909938767) (lf 999900283486847014) (lf 52232909938767) (lf 52232909938767)) (lf 3211591))) (node (node (node (lf 4630585349) (lf 1035926879670681652) (lf 4630585349) (lf 4630585349)) (node (lf 15235113123) (lf 9150666023434607001652) (lf 15235113123) (lf 15235113123)) (node (lf 14161600707) (lf 16442523728) (lf 14161600707) (lf 14161600707)) (lf 15906676909)) (node (node (lf 139271) (lf 136348770959446) (lf 139271) (lf 139271)) (node (lf 26391299309604) (lf 8855355999663247949896) (lf 26391299309604) (lf 26391299309604)) (node (lf 120410282221763) (lf 7453376393276635529224) (lf 120410282221763) (lf 120410282221763)) (lf 8121147479)) (node (node (lf 10182981059645083369476) (lf 9150485866255372320796) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3557187619) (lf 8486529211176512684116) (lf 3557187619) (lf 3557187619)) (node (lf 48933972254741) (lf 891813891356016662) (lf 48933972254741) (lf 48933972254741)) (lf 3178773)) (node (node (lf 18143888236565) (lf 11543429164) (lf 18143888236565) (lf 18143888236565)) (node (lf 2039993) (lf 134699302060040) (lf 2039993) (lf 2039993)) (node (lf 6913024035) (lf 1071953475720249392) (lf 6913024035) (lf 6913024035)) (lf 3211609))) (node (node (node (lf 581639) (lf 1035927979182309430) (lf 581639) (lf 581639)) (node (lf 15369347237) (lf 9150503894947532996662) (lf 15369347237) (lf 15369347237)) (node (lf 56630687899719) (lf 7010438362724686807048) (lf 56630687899719) (lf 56630687899719)) (lf 132507192058063)) (node (node (lf 1695883) (lf 16107044875) (lf 1695883) (lf 1695883)) (node (lf 1433647) (lf 126457259802696) (lf 1433647) (lf 1433647)) (node (lf 130305886871693) (lf 5903624713299868942348) (lf 130305886871693) (lf 130305886871693)) (lf 8121024600)) (node (node (lf 7822230220957683957892) (lf 1116978477548617756) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557064724) (lf 16643981398) (lf 3557064724) (lf 3557064724)) (node (lf 4353854988144777773126) (lf 828753601639006240) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3293467)) (node (node (lf 1302559) (lf 7379517383576880857140) (lf 1302559) (lf 1302559)) (node (lf 12953559221) (lf 1103500666028621846) (lf 12953559221) (lf 12953559221)) (node (lf 134155788370084) (lf 999907981276201030) (lf 134155788370084) (lf 134155788370084)) (lf 3219847)))) (node (node (node (node (lf 548869) (lf 1116978478823964700) (lf 548869) (lf 548869)) (node (lf 14966841503) (lf 8486421107193269551156) (lf 14966841503) (lf 14966841503)) (node (lf 12819292335) (lf 1103500667102363686) (lf 12819292335) (lf 12819292335)) (node (lf 1071983720075411622) (lf 118753162035268) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 221195) (lf 1035937874786959432) (lf 221195) (lf 221195)) (node (lf 12416508069) (lf 9150666024534118629430) (lf 12416508069) (lf 12416508069)) (node (lf 44535120453641) (lf 828753600028393480) (lf 44535120453641) (lf 44535120453641)) (lf 1153054011731837104)) (node (node (lf 10805715085) (lf 6641602571436743295004) (lf 10805715085) (lf 10805715085)) (node (lf 16040583343) (lf 9150539935839179931724) (lf 16040583343) (lf 16040583343)) (node (lf 14966972615) (lf 7010528436916257636364) (lf 14966972615) (lf 14966972615)) (lf 17249018049)) (node (node (lf 10805747849) (lf 8412526040109193527340) (lf 10805747849) (lf 10805747849)) (node (lf 105015642742935) (lf 15435907174) (lf 105015642742935) (lf 105015642742935)) (node (lf 50033282596890) (lf 90165322743844) (lf 50033282596890) (lf 50033282596890)) (lf 3211569))) (node (node (node (lf 1335431) (lf 1116987274916986924) (lf 1335431) (lf 1335431)) (node (lf 1335331) (lf 125356405981236) (lf 1335331) (lf 1335331)) (node (lf 9445602264933595545776) (lf 16443179112) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 13282196226605860028488)) (node (node (lf 112710479126669) (lf 14227767307) (lf 112710479126669) (lf 112710479126669)) (node (lf 10994466657705893576714) (lf 1116998268757917760) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13490503816) (lf 101164197412872) (lf 13490503816) (lf 13490503816)) (lf 2023603)) (node (node (lf 12013723795) (lf 100066027552796) (lf 12013723795) (lf 12013723795)) (node (lf 11879686289) (lf 9150666036628746534988) (lf 11879686289) (lf 11879686289)) (node (lf 5839151171) (lf 101165002424340) (lf 5839151171) (lf 5839151171)) (lf 3326217)) (node (node (lf 1269787) (lf 8486403088396713525292) (lf 1269787) (lf 1269787)) (node (lf 1515703) (lf 1103463281693196296) (lf 1515703) (lf 1515703)) (node (lf 12913148743045081579550) (lf 7010555475006696325162) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3342663))) (node (node (node (lf 2483200005) (lf 1080962875944468532) (lf 2483200005) (lf 2483200005)) (node (lf 55528894275619) (lf 9150449851752004452406) (lf 55528894275619) (lf 55528894275619)) (node (lf 1017928978064261315) (lf 1103512765488545886) (lf 1017928978064261315) (lf 1017928978064261315)) (lf 62129856929895)) (node (node (lf 647179) (lf 119856096428122) (lf 647179) (lf 647179)) (node (lf 97318390292645) (lf 8412670170690432434248) (lf 97318390292645) (lf 97318390292645)) (node (lf 981897982156300426) (lf 891787499989942280) (lf 981897982156300426) (lf 981897982156300426)) (lf 974903)) (node (node (lf 117108525670547) (lf 918820093004709916) (lf 117108525670547) (lf 117108525670547)) (node (lf 12148170915) (lf 1035944469642133588) (lf 12148170915) (lf 12148170915)) (node (lf 48384216432660) (lf 8191210135125922136086) (lf 48384216432660) (lf 48384216432660)) (lf 3293461)) (node (node (lf 17594132414484) (lf 9150566939844758159404) (lf 17594132414484) (lf 17594132414484)) (node (lf 12819259547) (lf 1103469879031496716) (lf 12819259547) (lf 12819259547)) (node (lf 15369789635) (lf 972881985465417790) (lf 15369789635) (lf 15369789635)) (lf 3244383))) (node (node (node (lf 1630343) (lf 918839886428602432) (lf 1630343) (lf 1630343)) (node (lf 125905692565637) (lf 9150539923744552026166) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821735768159698950) (lf 675614716265152520) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1080995317645164718)) (node (node (lf 1433759) (lf 16644137080) (lf 1433759) (lf 1433759)) (node (lf 7449485359) (lf 8486529204579442917448) (lf 7449485359) (lf 7449485359)) (node (lf 129756131049612) (lf 6493920523659648335884) (lf 129756131049612) (lf 129756131049612)) (lf 1121531563521802424)) (node (node (lf 10256777031044682629126) (lf 125354795368476) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9002857884217955877012) (lf 1117018059967332438) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526426882121) (lf 972878685319921696) (lf 66526426882121) (lf 66526426882121)) (lf 3277089)) (node (node (lf 6375612447) (lf 8486322028001467220020) (lf 6375612447) (lf 6375612447)) (node (lf 12685058205) (lf 1103492969715548186) (lf 12685058205) (lf 12685058205)) (node (lf 61029942616135) (lf 118759604551760) (lf 61029942616135) (lf 61029942616135)) (lf 810733698323546123)))) (node (node (node (node (lf 548875) (lf 900814492802809900) (lf 548875) (lf 548875)) (node (lf 35736342732817) (lf 8412670159695316156468) (lf 35736342732817) (lf 35736342732817)) (node (lf 35738356162593) (lf 1103500667370799146) (lf 35738356162593) (lf 35738356162593)) (node (lf 62129454243941) (lf 122052770775108) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1269899) (lf 1117002668079775816) (lf 1269899) (lf 1269899)) (node (lf 12416508041) (lf 8412616123096857378880) (lf 12416508041) (lf 12416508041)) (node (lf 48933703852101) (lf 8191102041038283653128) (lf 48933703852101) (lf 48933703852101)) (lf 974931)) (node (node (lf 11879587985) (lf 8486276978811053899804) (lf 11879587985) (lf 11879587985)) (node (lf 62126769446957) (lf 125358016593996) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843418185) (lf 8781442889593360089100) (lf 62127843418185) (lf 62127843418185)) (lf 3187075)) (node (node (lf 14563844233) (lf 7379517379178834346028) (lf 14563844233) (lf 14563844233)) (node (lf 9076653869361651925158) (lf 16643981418) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245001371) (lf 828759099599880230) (lf 122610245001371) (lf 122610245001371)) (lf 3309887))) (node (node (node (lf 1597579) (lf 900818890849321012) (lf 1597579) (lf 1597579)) (node (lf 3422871587) (lf 136351522422836) (lf 3422871587) (lf 3422871587)) (node (lf 9445602263833815416992) (lf 16442327108) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 60480320979018)) (node (node (lf 112711552835717) (lf 1080980468130512980) (lf 112711552835717) (lf 112711552835717)) (node (lf 11611234467) (lf 12885770304) (lf 11611234467) (lf 11611234467)) (node (lf 1663051) (lf 8191210127429340741640) (lf 1663051) (lf 1663051)) (lf 1108019663920054450)) (node (node (lf 7748434236364146507923) (lf 7822284264148849655836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030833297) (lf 119860995244116) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916739) (lf 81369229721620) (lf 14295916739) (lf 14295916739)) (lf 3293453)) (node (node (lf 10671595675) (lf 918828889097732140) (lf 10671595675) (lf 10671595675)) (node (lf 12953526453) (lf 1103473177297993736) (lf 12953526453) (lf 12953526453)) (node (lf 122610177917086) (lf 891813893100847152) (lf 122610177917086) (lf 122610177917086)) (lf 3342667))) (node (node (node (lf 10000343173) (lf 864791193341919286) (lf 10000343173) (lf 10000343173)) (node (lf 10773348923200854310916) (lf 8412616117599299239990) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55530505183301) (lf 6051162634893771505672) (lf 55530505183301) (lf 55530505183301)) (lf 7584211023)) (node (node (lf 81605370723245044590002182) (lf 15301959780) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915460010125) (lf 9150539933640156676168) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388921925) (lf 909801898499457032) (lf 44535388921925) (lf 44535388921925)) (lf 16712130791)) (node (node (lf 14295474325) (lf 8486457122796149047324) (lf 14295474325) (lf 14295474325)) (node (lf 12282388627) (lf 1117009263874359380) (lf 12282388627) (lf 12282388627)) (node (lf 134154915848340) (lf 7453223280784909303834) (lf 134154915848340) (lf 134154915848340)) (lf 3227927)) (node (node (lf 88521223397517) (lf 131952938975276) (lf 88521223397517) (lf 88521223397517)) (node (lf 104466222563482) (lf 1103503963892465676) (lf 104466222563482) (lf 104466222563482)) (node (lf 1876069) (lf 108863999754308) (lf 1876069) (lf 1876069)) (lf 3211625))) (node (node (node (lf 9740205138888510980100) (lf 12886007872) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10846928735012479320070) (lf 119858981978166) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 927851487757353094) (lf 6272586614173472079880) (lf 927851487757353094) (lf 927851487757353094)) (lf 1974385)) (node (node (lf 1187857) (lf 1080989264223535204) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 1035937872572366920) (lf 4228243495) (lf 4228243495)) (node (lf 5436465223) (lf 7305577262904345001996) (lf 5436465223) (lf 5436465223)) (lf 2105533)) (node (node (lf 12282224791) (lf 136349911810076) (lf 12282224791) (lf 12282224791)) (node (lf 34638307581975) (lf 1117024657037197398) (lf 34638307581975) (lf 34638307581975)) (node (lf 1549304248486494280) (lf 828753601907441700) (lf 1549304248486494280) (lf 1549304248486494280)) (lf 3309861)) (node (node (lf 4228112407) (lf 8412580087702768582708) (lf 4228112407) (lf 4228112407)) (node (lf 35738356211743) (lf 134702523744288) (lf 35738356211743) (lf 35738356211743)) (node (lf 61029808136231) (lf 999917876880851032) (lf 61029808136231) (lf 61029808136231)) (lf 900805696709787676)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026915282369413164) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1297071879269629968) (lf 12080300084) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 4362469408) (lf 134701986218032) (lf 4362469408) (lf 4362469408)) (node (lf 62129454243913) (lf 111057654382666) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 42333143932933) (lf 112157300195339) (lf 42333143932933) (lf 42333143932933)) (node (lf 12416589961) (lf 112163071557696) (lf 12416589961) (lf 12416589961)) (node (lf 48933166948361) (lf 8191120055436793167880) (lf 48933166948361) (lf 48933166948361)) (lf 679987)) (node (node (lf 1812111379) (lf 7822230220953321111580) (lf 1812111379) (lf 1812111379)) (node (lf 11216124835161333678096) (lf 136353133035596) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12396716465226540187664) (lf 7453340366678639755276) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3260675)) (node (node (lf 14564139169) (lf 9150404810258172526636) (lf 14564139169) (lf 14564139169)) (node (lf 9076653868811560468630) (lf 9150621013826612281444) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122060489179290) (lf 891813892429758502) (lf 122060489179290) (lf 122060489179290)) (lf 3227973))) (node (node (node (lf 7158066364012550996100) (lf 12080734260) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013838499) (lf 9150611980239078457396) (lf 12013838499) (lf 12013838499)) (node (lf 5570601027) (lf 134703462809670) (lf 5570601027) (lf 5570601027)) (lf 16175177957)) (node (node (lf 7527046280383705464964) (lf 1138774) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055131685) (lf 9150620994035402981440) (lf 26941055131685) (lf 26941055131685)) (node (lf 99740291179273090748661770) (lf 74772159954952) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2007221)) (node (node (lf 46732801187861) (lf 7527172387765978988572) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607889) (lf 126458065109076) (lf 132504104607889) (lf 132504104607889)) (node (lf 981901281160872082) (lf 81370840432660) (lf 981901281160872082) (lf 981901281160872082)) (lf 3244303)) (node (node (lf 14698143899) (lf 8412670155297269645356) (lf 14698143899) (lf 14698143899)) (node (lf 16711622837) (lf 134699301765128) (lf 16711622837) (lf 16711622837)) (node (lf 6913040483) (lf 1071957878195994672) (lf 6913040483) (lf 6913040483)) (lf 3260753))) (node (node (node (lf 11074183301) (lf 12214919222) (lf 11074183301) (lf 11074183301)) (node (lf 125905692565667) (lf 9150485880549023481910) (lf 125905692565667) (lf 125905692565667)) (node (lf 97926090784102505085681668) (lf 8191020976244990836744) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 7449960495)) (node (node (lf 1433745) (lf 1106026) (lf 1433745) (lf 1433745)) (node (lf 8707655931444491223180) (lf 1080973869248593992) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 43985633099844) (lf 972852293282758664) (lf 43985633099844) (lf 43985633099844)) (lf 2039929)) (node (node (lf 99516339626117) (lf 981870486714236956) (lf 99516339626117) (lf 99516339626117)) (node (lf 29140480991253) (lf 15301640278) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232641470487) (lf 84667764604954) (lf 52232641470487) (lf 52232641470487)) (lf 3162395)) (node (node (lf 846764701413228692) (lf 9150611975841031946284) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1581245) (lf 1103500665894404116) (lf 1581245) (lf 1581245)) (node (lf 57181383442468) (lf 12348883012) (lf 57181383442468) (lf 57181383442468)) (lf 3309935))) (node (node (node (lf 13490004101) (lf 1080969471201902603) (lf 13490004101) (lf 13490004101)) (node (lf 88859811120685952352403462) (lf 126456051843126) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035941177349128326) (lf 693629114774667272) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 62129454063665)) (node (node (lf 5435957261) (lf 1080990363735162982) (lf 5435957261) (lf 5435957261)) (node (lf 11879702695) (lf 1117002666804592712) (lf 11879702695) (lf 11879702695)) (node (lf 6375989323) (lf 8191020978444014092300) (lf 6375989323) (lf 6375989323)) (lf 140753864851644)) (node (node (lf 12416376981) (lf 1035913683316555804) (lf 12416376981) (lf 12416376981)) (node (lf 531454995955236886) (lf 131956025983066) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 16711885001) (lf 7010555471708161441828) (lf 16711885001) (lf 16711885001)) (lf 3260711)) (node (node (lf 10805829783) (lf 7822320306140008218676) (lf 10805829783) (lf 10805829783)) (node (lf 4228309039) (lf 1103478676735262756) (lf 4228309039) (lf 4228309039)) (node (lf 131407143526567) (lf 1071978769453793374) (lf 131407143526567) (lf 131407143526567)) (lf 1026906483658555403))))) (node (node (node (node (node (lf 90117) (lf 1116978477548142599) (lf 90117) (lf 90117)) (node (lf 14966579355) (lf 9150485879449511854132) (lf 14966579355) (lf 14966579355)) (node (lf 12953575583) (lf 1103478676869480486) (lf 12953575583) (lf 12953575583)) (node (lf 135805189808295) (lf 108858631045188) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1646729) (lf 13422878792) (lf 1646729) (lf 1646729)) (node (lf 127005875364007) (lf 1026920777712959542) (lf 127005875364007) (lf 127005875364007)) (node (lf 40136939708425) (lf 7010501413119470108680) (lf 40136939708425) (lf 40136939708425)) (lf 140753663541484)) (node (node (lf 5436088337) (lf 136348770959466) (lf 5436088337) (lf 5436088337)) (node (lf 16040452267) (lf 8486457149184428113996) (lf 16040452267) (lf 16040452267)) (node (lf 13893198023) (lf 7010501415318493364236) (lf 13893198023) (lf 13893198023)) (lf 7919616062)) (node (node (lf 12416376969) (lf 7527082324569524437036) (lf 12416376969) (lf 12416376969)) (node (lf 135802102669463) (lf 15301689444) (lf 135802102669463) (lf 135802102669463)) (node (lf 51683154083914) (lf 101166076461092) (lf 51683154083914) (lf 51683154083914)) (lf 3244331))) (node (node (node (lf 1597573) (lf 1080958476085461003) (lf 1597573) (lf 1597573)) (node (lf 106113677893777) (lf 8412697181293080428596) (lf 106113677893777) (lf 106113677893777)) (node (lf 141300197744817) (lf 16443179088) (lf 141300197744817) (lf 141300197744817)) (lf 66528037642313)) (node (node (lf 81000834017453136398098442) (lf 1117004867103031372) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 101166882275464) (lf 954868681233039424) (lf 101166882275464) (lf 101166882275464)) (node (lf 57730333745161) (lf 909828288926007304) (lf 57730333745161) (lf 57730333745161)) (lf 2007219)) (node (node (lf 12013707411) (lf 9150395794262824747036) (lf 12013707411) (lf 12013707411)) (node (lf 16174686383) (lf 1035940071595622476) (lf 16174686383) (lf 16174686383)) (node (lf 5704933443) (lf 6494019607249497178132) (lf 5704933443) (lf 5704933443)) (lf 3227913)) (node (node (lf 972878684649324680) (lf 7822320301741961707564) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12953526455) (lf 9150666050922397696102) (lf 12953526455) (lf 12953526455)) (node (lf 6376087639) (lf 101166210678822) (lf 6376087639) (lf 6376087639)) (lf 3227975))) (node (node (node (lf 1409392645) (lf 98963160465419) (lf 1409392645) (lf 1409392645)) (node (lf 8338730055520019054755) (lf 7379562420672666271798) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235342531) (lf 134706147213392) (lf 15235342531) (lf 15235342531)) (lf 15906480301)) (node (node (lf 253969) (lf 14630838362) (lf 253969) (lf 253969)) (node (lf 26391299309580) (lf 9150503904843137646664) (lf 26391299309580) (lf 26391299309580)) (node (lf 120410416439491) (lf 891787498379329544) (lf 120410416439491) (lf 120410416439491)) (lf 8121147447)) (node (node (lf 10537312403) (lf 112160655638556) (lf 10537312403) (lf 10537312403)) (node (lf 3557187603) (lf 1026937270387376212) (lf 3557187603) (lf 3557187603)) (node (lf 48384216547396) (lf 101165136740374) (lf 48384216547396) (lf 48384216547396)) (lf 3195157)) (node (node (lf 18143888236557) (lf 94565114232876) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819341467) (lf 1103512759717183496) (lf 12819341467) (lf 12819341467)) (node (lf 7181459523) (lf 104465953226814) (lf 7181459523) (lf 7181459523)) (lf 3227993))) (node (node (node (lf 1122439) (lf 100064887128118) (lf 1122439) (lf 1122439)) (node (lf 12148056197) (lf 116560447045686) (lf 12148056197) (lf 12148056197)) (node (lf 98530627489893313900199942) (lf 675614715459846152) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 132507192058031)) (node (node (lf 1302663) (lf 16107266160) (lf 1302663) (lf 1302663)) (node (lf 3288719403) (lf 13422641224) (lf 3288719403) (lf 3288719403)) (node (lf 15839371466) (lf 6051198665889813790732) (lf 15839371466) (lf 15839371466)) (lf 1153058410315284696)) (node (node (lf 1237015) (lf 119857237147676) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759972) (lf 1035953265466703958) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777753) (lf 7305703374689027883040) (lf 1777753) (lf 1777753)) (lf 3178785)) (node (node (lf 2214846491) (lf 8043600170231632674868) (lf 2214846491) (lf 2214846491)) (node (lf 12953559213) (lf 1103503964563554326) (lf 12953559213) (lf 12953559213)) (node (lf 1099008066820260004) (lf 108864000032838) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 94567328481287)))) (node (node (node (node (lf 155655) (lf 810742500255236140) (lf 155655) (lf 155655)) (node (lf 8191210140627843104918) (lf 918833287144243252) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819292319) (lf 1103503965637296166) (lf 12819292319) (lf 12819292319)) (node (lf 1108012517094375590) (lf 122052099571780) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 352267) (lf 109960491778120) (lf 352267) (lf 352267)) (node (lf 11208532105) (lf 7527172407557188288576) (lf 11208532105) (lf 11208532105)) (node (lf 57730333745223) (lf 747672309497905160) (lf 57730333745223) (lf 57730333745223)) (lf 140753663541424)) (node (node (lf 11879456909) (lf 7822194192156302082076) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 13690912844) (lf 1450033) (lf 1450033)) (node (lf 16040714439) (lf 7453250294686092181516) (lf 16040714439) (lf 16040714439)) (lf 17248952513)) (node (node (lf 12416458901) (lf 8486313016404165951532) (lf 12416458901) (lf 12416458901)) (node (lf 135802505322663) (lf 131956831289446) (lf 135802505322663) (lf 135802505322663)) (node (lf 423388398255423514) (lf 1071946878650187812) (lf 423388398255423514) (lf 423388398255423514)) (lf 3244337))) (node (node (node (lf 1597575) (lf 864790088797028363) (lf 1597575) (lf 1597575)) (node (lf 2617548835) (lf 126455917625396) (lf 2617548835) (lf 2617548835)) (node (lf 9445602264933595545760) (lf 134706147819630) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 61030076801099)) (node (node (lf 112711552868493) (lf 14228217940) (lf 112711552868493) (lf 112711552868493)) (node (lf 90068884478223274941366282) (lf 119859653066816) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 118760746303624) (lf 1071957875511640072) (lf 118760746303624) (lf 118760746303624)) (lf 1859795)) (node (node (lf 14161207443) (lf 8412535038512355262492) (lf 14161207443) (lf 14161207443)) (node (lf 16174686381) (lf 14227783764) (lf 16174686381) (lf 16174686381)) (node (lf 6107586627) (lf 101165002522644) (lf 6107586627) (lf 6107586627)) (lf 3178765)) (node (node (lf 10404098780955983101962) (lf 9150485875051465343020) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 16711622839) (lf 1103464381204840456) (lf 16711622839) (lf 16711622839)) (node (lf 14967062734) (lf 7305703380186586021930) (lf 14967062734) (lf 14967062734)) (lf 3162443))) (node (node (node (lf 4630683653) (lf 1116991671687872519) (lf 4630683653) (lf 4630683653)) (node (lf 55528894341157) (lf 7527172402059630149686) (lf 55528894341157) (lf 55528894341157)) (node (lf 46734412128323) (lf 134706147213416) (lf 46734412128323) (lf 46734412128323)) (lf 7584211051)) (node (node (lf 385055) (lf 1117012563684425818) (lf 385055) (lf 385055)) (node (lf 97318390292621) (lf 8486457146985404858440) (lf 97318390292621) (lf 97318390292621)) (node (lf 981896882577490058) (lf 8781541966586139164680) (lf 981896882577490058) (lf 981896882577490058)) (lf 7986798679)) (node (node (lf 117110136283283) (lf 9150503880653881835548) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170899) (lf 8855473099850629562452) (lf 12148170899) (lf 12148170899)) (node (lf 134154915848402) (lf 891795194960723990) (lf 134154915848402) (lf 134154915848402)) (lf 3326229)) (node (node (lf 15944663597068) (lf 125355869110316) (lf 15944663597068) (lf 15944663597068)) (node (lf 12819194011) (lf 1103472078054785036) (lf 12819194011) (lf 12819194011)) (node (lf 15369789603) (lf 999903583229689918) (lf 15369789603) (lf 15369789603)) (lf 3277151))) (node (node (node (lf 1122313) (lf 954868679756480523) (lf 1122313) (lf 1122313)) (node (lf 125906229436549) (lf 12214517814) (lf 125906229436549) (lf 125906229436549)) (node (lf 127007083520195) (lf 8191029983444245594120) (lf 127007083520195) (lf 127007083520195)) (lf 131957436039342)) (node (node (lf 1695903) (lf 1035953267949748324) (lf 1695903) (lf 1695903)) (node (lf 3154468903) (lf 1026930673317609544) (lf 3154468903) (lf 3154468903)) (node (lf 15839371404) (lf 828743704692031500) (lf 15839371404) (lf 15839371404)) (lf 1153058410180837560)) (node (node (lf 10256777044239291965446) (lf 126454307012636) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9002857885867424645268) (lf 1080990361923141718) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526426865737) (lf 1071957877122252832) (lf 66526426865737) (lf 66526426865737)) (lf 3326241)) (node (node (lf 2080595991) (lf 9150404814656219037748) (lf 2080595991) (lf 2080595991)) (node (lf 12684992669) (lf 1103503964831989786) (lf 12684992669) (lf 12684992669)) (node (lf 61029942616103) (lf 122058139484240) (lf 61029942616103) (lf 61029942616103)) (lf 810733704162213916)))) (node (node (node (node (lf 286739) (lf 11543830572) (lf 286739) (lf 286739)) (node (lf 10625612834976808796176) (lf 8486457135990288580660) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4362584112) (lf 134701583761450) (lf 4362584112) (lf 4362584112)) (node (lf 66527500755045) (lf 972886377069412422) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1400971) (lf 954875280517398604) (lf 1400971) (lf 1400971)) (node (lf 12416589989) (lf 900825485704495168) (lf 12416589989) (lf 12416589989)) (node (lf 57729796874309) (lf 8781397851398063046664) (lf 57729796874309) (lf 57729796874309)) (lf 974899)) (node (node (lf 792721505079361672) (lf 774704904928591900) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 62126769446929) (lf 126457528238156) (lf 62126769446929) (lf 62126769446929)) (node (lf 62127843418129) (lf 909828289194442764) (lf 62127843418129) (lf 62127843418129)) (lf 3195139)) (node (node (lf 14564139157) (lf 7822239236948668891180) (lf 14564139157) (lf 14564139157)) (node (lf 9076653869361651925142) (lf 136355548954736) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410684874907) (lf 8781442903887011250214) (lf 120410684874907) (lf 120410684874907)) (lf 3350935))) (node (node (node (lf 1335443) (lf 918833289358835764) (lf 1335443) (lf 1335443)) (node (lf 6644097059) (lf 8486529193584326639668) (lf 6644097059) (lf 6644097059)) (node (lf 1597507) (lf 16442523716) (lf 1597507) (lf 1597507)) (lf 60480320978986)) (node (node (lf 112711552966797) (lf 1117009263874179083) (lf 112711552966797) (lf 112711552966797)) (node (lf 11745452195) (lf 131954281152576) (lf 11745452195) (lf 11745452195)) (node (lf 58829979623499) (lf 8781505937789120135176) (lf 58829979623499) (lf 58829979623499)) (lf 2040053)) (node (node (lf 1220629) (lf 105563585773596) (lf 1220629) (lf 1220629)) (node (lf 12953460881) (lf 981901274113589332) (lf 12953460881) (lf 12953460881)) (node (lf 14295916691) (lf 891794095449096212) (lf 14295916691) (lf 14295916691)) (lf 3326221)) (node (node (lf 10537361555) (lf 9150503889449974857772) (lf 10537361555) (lf 10537361555)) (node (lf 136902151184565) (lf 1103478674856214536) (lf 136902151184565) (lf 136902151184565)) (node (lf 14966964382) (lf 101166881570864) (lf 14966964382) (lf 14966964382)) (lf 3178833))) (node (node (node (lf 11074084997) (lf 900819990092513334) (lf 11074084997) (lf 11074084997)) (node (lf 11611185315) (lf 8486403093894271664182) (lf 11611185315) (lf 11611185315)) (node (lf 55531042054213) (lf 8190984947447971807240) (lf 55531042054213) (lf 55531042054213)) (lf 7584210991)) (node (node (lf 1187979) (lf 15436144742) (lf 1187979) (lf 1187979)) (node (lf 130303739076749) (lf 13422477384) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388921869) (lf 972852292208951304) (lf 44535388921869) (lf 44535388921869)) (lf 16712130743)) (node (node (lf 12147925125) (lf 954848890023739420) (lf 12147925125) (lf 12147925125)) (node (lf 1466531) (lf 9150666041026793046100) (lf 1466531) (lf 1466531)) (node (lf 52232775721031) (lf 828753601236353050) (lf 52232775721031) (lf 52232775721031)) (lf 3277079)) (node (node (lf 86322065875085) (lf 136350985551916) (lf 86322065875085) (lf 86322065875085)) (node (lf 104466222497946) (lf 1103472078591655956) (lf 104466222497946) (lf 104466222497946)) (node (lf 57731139264549) (lf 12348686404) (lf 57731139264549) (lf 57731139264549)) (lf 3309929))) (node (node (node (lf 1188989884648439812) (lf 12885426187) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 10847144907794593103878) (lf 8412697182392592056374) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8486430125394151096454) (lf 7010456377123196321800) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 62129856913489)) (node (node (lf 1140957193) (lf 1117018060974129252) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 8855473093253559795784) (lf 7449468967) (lf 7449468967)) (node (lf 6376005711) (lf 7453151215494289850380) (lf 6376005711) (lf 6376005711)) (lf 2007277)) (node (node (lf 819742003734659206) (lf 8486529180390187106332) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 65424633159703) (lf 125358956118106) (lf 65424633159703) (lf 65424633159703)) (node (lf 136903762026697) (lf 828755800930730020) (lf 136903762026697) (lf 136903762026697)) (lf 3162407)) (node (node (lf 6375596055) (lf 8486367063997741006900) (lf 6375596055) (lf 6375596055)) (node (lf 4362592311) (lf 1103500666699710496) (lf 4362592311) (lf 4362592311)) (node (lf 4353927054535982596166) (lf 118759604682840) (lf 4353927054535982596166) (lf 4353927054535982596166)) (lf 10470088732)))) (node (node (node (node (lf 1106053) (lf 1035922479140667399) (lf 1106053) (lf 1106053)) (node (lf 10805829789) (lf 1026919677798563892) (lf 10805829789) (lf 10805829789)) (node (lf 106115691421873) (lf 1103500667773452336) (lf 106115691421873) (lf 106115691421873)) (node (lf 66527500755017) (lf 118754235842640) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 42334217805837) (lf 112159515033676) (lf 42334217805837) (lf 42334217805837)) (node (lf 828759099600830600) (lf 9150503900445091135552) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729259970569) (lf 8781442887394336833544) (lf 57729259970569) (lf 57729259970569)) (lf 64877763379250)) (node (node (lf 5570207763) (lf 98966515908636) (lf 5570207763) (lf 5570207763)) (node (lf 11879702701) (lf 8486529206778466173004) (lf 11879702701) (lf 11879702701)) (node (lf 12396716465226405969936) (lf 891789697402585100) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 3293443)) (node (node (lf 14564139145) (lf 7379562415175108132908) (lf 14564139145) (lf 14564139145)) (node (lf 106115288719541) (lf 1080989262411546724) (lf 106115288719541) (lf 106115288719541)) (node (lf 120410617757850) (lf 909828290939273254) (lf 120410617757850) (lf 120410617757850)) (lf 3260741))) (node (node (node (lf 872488965) (lf 1026919680147488820) (lf 872488965) (lf 872488965)) (node (lf 15235063971) (lf 8855473082258443518004) (lf 15235063971) (lf 15235063971)) (node (lf 5033746499) (lf 1103503968053215306) (lf 5033746499) (lf 5033746499)) (lf 16175177933)) (node (node (lf 7527046286980976582794) (lf 131950724382806) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055131661) (lf 7822338331533634011208) (lf 26941055131661) (lf 26941055131661)) (node (lf 99740291233317385788735498) (lf 972852292208853000) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2023543)) (node (node (lf 46732801122309) (lf 7822320292945868685340) (lf 46732801122309) (lf 46732801122309)) (node (lf 8855301943827497320592) (lf 14227947604) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1744981) (lf 7010456384819777716246) (lf 1744981) (lf 1744981)) (lf 3260687)) (node (node (lf 14698111123) (lf 8486457131592242069548) (lf 14698111123) (lf 14698111123)) (node (lf 1581241) (lf 1103492968507588616) (lf 1581241) (lf 1581241)) (node (lf 7181475939) (lf 7305766433879904206896) (lf 7181475939) (lf 7181475939)) (lf 3293521))) (node (node (node (lf 73735) (lf 12214255627) (lf 73735) (lf 73735)) (node (lf 125906229436579) (lf 7822338321638029361206) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926681079912863791333380) (lf 666607518621007880) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7449927759)) (node (node (lf 1695889) (lf 868363) (lf 1695889) (lf 1695889)) (node (lf 8707709976289488486540) (lf 119860189937736) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 43985633099788) (lf 999873891047030792) (lf 43985633099788) (lf 43985633099788)) (lf 66528373178456)) (node (node (lf 117108525670533) (lf 10469687324) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557179428) (lf 15435874390) (lf 3557179428) (lf 3557179428)) (node (lf 65427317907527) (lf 84669375217690) (lf 65427317907527) (lf 65427317907527)) (lf 3195163)) (node (node (lf 846764701413228684) (lf 9150620983040286703660) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1548469) (lf 134700107366420) (lf 1548469) (lf 1548469)) (node (lf 55531914428452) (lf 130854232637508) (lf 55531914428452) (lf 55531914428452)) (lf 3342703))) (node (node (node (lf 13490004101) (lf 1080969473014235200) (lf 13490004101) (lf 13490004101)) (node (lf 12282290339) (lf 12214681654) (lf 12282290339) (lf 12282290339)) (node (lf 1646665) (lf 8191047997842755108872) (lf 1646665) (lf 1646665)) (lf 62129789796432)) (node (node (lf 2214731785) (lf 1117019160754192486) (lf 2214731785) (lf 2214731785)) (node (lf 12819243183) (lf 9150666034429723279432) (lf 12819243183) (lf 12819243183)) (node (lf 7449731147) (lf 666609717644263436) (lf 7449731147) (lf 7449731147)) (lf 7986864223)) (node (node (lf 14563860629) (lf 9150620974244193681436) (lf 14563860629) (lf 14563860629)) (node (lf 101717107957911) (lf 136354072559706) (lf 101717107957911) (lf 101717107957911)) (node (lf 136354006204616) (lf 8781442902787499622436) (lf 136354006204616) (lf 136354006204616)) (lf 3309863)) (node (node (lf 12819112095) (lf 109963242962996) (lf 12819112095) (lf 12819112095)) (node (lf 4228309023) (lf 134701180911652) (lf 4228309023) (lf 4228309023)) (node (lf 127008828350631) (lf 130854232637544) (lf 127008828350631) (lf 127008828350631)) (lf 1035913685531148316))))) (node (node (node (node (node (lf 155653) (lf 1116978478555529244) (lf 155653) (lf 155653)) (node (lf 12819095703) (lf 7822338320538517733428) (lf 12819095703) (lf 12819095703)) (node (lf 106115691372719) (lf 134702523793446) (lf 106115691372719) (lf 106115691372719)) (node (lf 1108016365720846534) (lf 111056043720772) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1138699) (lf 13422911560) (lf 1138699) (lf 1138699)) (node (lf 8486322024707295297670) (lf 9150611981338590085174) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852103) (lf 8191093033839028895752) (lf 48933703852103) (lf 48933703852103)) (lf 1153054011731837104)) (node (node (lf 5436219409) (lf 1117024657037197323) (lf 5436219409) (lf 5436219409)) (node (lf 12819226791) (lf 954875278302806092) (lf 12819226791) (lf 12819226791)) (node (lf 14966972619) (lf 7453223273088327909388) (lf 14966972619) (lf 14966972619)) (lf 7382745150)) (node (node (lf 14563860617) (lf 7822230229749414133804) (lf 14563860617) (lf 14563860617)) (node (lf 105015642841255) (lf 131956697071716) (lf 105015642841255) (lf 105015642841255)) (node (lf 51683154083866) (lf 1071957877390688292) (lf 51683154083866) (lf 51683154083866)) (lf 3309867))) (node (node (node (lf 1138823) (lf 1080958477897957420) (lf 1138823) (lf 1138823)) (node (lf 12953329809) (lf 981883681927544884) (lf 12953329809) (lf 12953329809)) (node (lf 141300197744801) (lf 134704671424600) (lf 141300197744801) (lf 141300197744801)) (lf 13282160193960349040712)) (node (node (lf 112709673787525) (lf 14227767303) (lf 112709673787525) (lf 112709673787525)) (node (lf 101166882259080) (lf 9150539929242110165056) (lf 101166882259080) (lf 101166882259080)) (node (lf 119310502125705) (lf 101164197216264) (lf 119310502125705) (lf 119310502125705)) (lf 2023651)) (node (node (lf 14161191059) (lf 7527091322972686172188) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607919) (lf 9150621000632472748108) (lf 132504104607919) (lf 132504104607919)) (node (lf 5704933395) (lf 7453277320681902964756) (lf 5704933395) (lf 5704933395)) (lf 3260681)) (node (node (lf 972878685320429704) (lf 109962706092076) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12953526455) (lf 1117024657037197418) (lf 12953526455) (lf 12953526455)) (node (lf 6376087631) (lf 1071957877524906022) (lf 6376087631) (lf 6376087631)) (lf 3260743))) (node (node (node (lf 2483134469) (lf 98965375500340) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 105565330604086) (lf 1351717) (lf 1351717)) (node (lf 14161633475) (lf 134704670769240) (lf 14161633475) (lf 14161633475)) (lf 1080994217999302828)) (node (node (lf 647185) (lf 14630469643) (lf 647185) (lf 647185)) (node (lf 24741830492172) (lf 954873077937373256) (lf 24741830492172) (lf 24741830492172)) (node (lf 8043708269824413548682) (lf 7969885227341442498568) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 974951)) (node (node (lf 12147925139) (lf 8412634117704157593628) (lf 12147925139) (lf 12147925139)) (node (lf 12282405043) (lf 8855464092651374805076) (lf 12282405043) (lf 12282405043)) (node (lf 48384216547348) (lf 972878684648833046) (lf 48384216547348) (lf 48384216547348)) (lf 3227925)) (node (node (lf 15944730714125) (lf 1116987273641639980) (lf 15944730714125) (lf 15944730714125)) (node (lf 12684976283) (lf 1103463281961631756) (lf 12684976283) (lf 12684976283)) (node (lf 7181459491) (lf 891817192172601406) (lf 7181459491) (lf 7181459491)) (lf 3277145))) (node (node (node (lf 1237127) (lf 1116992772475125814) (lf 1237127) (lf 1237127)) (node (lf 15369412773) (lf 8412670160794827784246) (lf 15369412773) (lf 15369412773)) (node (lf 98531217785703672605851654) (lf 7305586267904576503816) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 131957436235982)) (node (node (lf 1433735) (lf 16644104312) (lf 1433735) (lf 1433735)) (node (lf 3288719399) (lf 131954818023496) (lf 3288719399) (lf 3288719399)) (node (lf 13758972044) (lf 6124985642184786214924) (lf 13758972044) (lf 13758972044)) (lf 1153058410315284664)) (node (node (lf 47832447049751) (lf 981870487788011548) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857885867424759956) (lf 125351439925334) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106603593) (lf 891813892027105312) (lf 48934106603593) (lf 48934106603593)) (lf 3211553)) (node (node (lf 2214846487) (lf 100067638165556) (lf 2214846487) (lf 2214846487)) (node (lf 12953559197) (lf 1103469879971020826) (lf 12953559197) (lf 12953559197)) (node (lf 134156258156708) (lf 1071965575314260038) (lf 134156258156708) (lf 134156258156708)) (lf 774704900767711243)))) (node (node (node (node (lf 155659) (lf 864785695783780396) (lf 155659) (lf 155659)) (node (lf 1318945) (lf 9150503893848021368884) (lf 1318945) (lf 1318945)) (node (lf 864796144030826654) (lf 1103478677137915946) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1108016365720617126) (lf 6979977284) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 614411) (lf 1080973871060746312) (lf 614411) (lf 614411)) (node (lf 12416589991) (lf 7822320312737077985344) (lf 12416589991) (lf 12416589991)) (node (lf 48933166964745) (lf 7305658325498614562824) (lf 48933166964745) (lf 48933166964745)) (lf 140753663525040)) (node (node (lf 10805715081) (lf 94568469331996) (lf 10805715081) (lf 10805715081)) (node (lf 35737416622125) (lf 1117004865827684428) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040845519) (lf 7010555458514021908492) (lf 16040845519) (lf 16040845519)) (lf 141303889133760)) (node (node (lf 14563942549) (lf 810742498040643628) (lf 14563942549) (lf 14563942549)) (node (lf 135801968320663) (lf 136354877866086) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245066955) (lf 891802891542118436) (lf 122610245066955) (lf 122610245066955)) (lf 3309873))) (node (node (node (lf 1204363) (lf 864790093830291508) (lf 1204363) (lf 1204363)) (node (lf 2885984291) (lf 12080463924) (lf 2885984291) (lf 2885984291)) (node (lf 9445602264933595480224) (lf 1103500668712976446) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 61030076604459)) (node (node (lf 95118293049477) (lf 1035944471856726100) (lf 95118293049477) (lf 95118293049477)) (node (lf 10994736874783047434250) (lf 125357211287616) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 118760746303624) (lf 7305766411889671651336) (lf 118760746303624) (lf 118760746303624)) (lf 1859763)) (node (node (lf 12013756563) (lf 9150404801462079504412) (lf 12013756563) (lf 12013756563)) (node (lf 106114751766673) (lf 1026937269984608340) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107586579) (lf 101165002719252) (lf 6107586579) (lf 6107586579)) (lf 3195149)) (node (node (lf 85232590831888008332066826) (lf 112161729380396) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622839) (lf 1103469878763061256) (lf 16711622839) (lf 16711622839)) (node (lf 122610177917086) (lf 8781442906086034505770) (lf 122610177917086) (lf 122610177917086)) (lf 3195211))) (node (node (node (lf 4630814725) (lf 1116991671687872523) (lf 4630814725) (lf 4630814725)) (node (lf 55528894275589) (lf 7822320307239519846454) (lf 55528894275589) (lf 55528894275589)) (node (lf 55531042021443) (lf 5460866824533992112136) (lf 55531042021443) (lf 55531042021443)) (lf 7584211047)) (node (node (lf 647199) (lf 15301640199) (lf 647199) (lf 647199)) (node (lf 130303739125901) (lf 954873079279550536) (lf 130303739125901) (lf 130303739125901)) (node (lf 981897982089117834) (lf 909801896888844296) (lf 981897982089117834) (lf 981897982089117834)) (lf 7986798647)) (node (node (lf 10537312389) (lf 116558702215196) (lf 10537312389) (lf 10537312389)) (node (lf 1499315) (lf 9150621005030519259220) (lf 1499315) (lf 1499315)) (node (lf 1098997070630109332) (lf 891795196571336726) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3162391)) (node (node (lf 17594132365324) (lf 126455380754476) (lf 17594132365324) (lf 17594132365324)) (node (lf 12013887643) (lf 1103475376589717516) (lf 12013887643) (lf 12013887643)) (node (lf 15504007363) (lf 104465953521726) (lf 15504007363) (lf 15504007363)) (lf 3318163))) (node (node (node (lf 1188959098322862084) (lf 105558888153099) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8412526040113556504708) (lf 1026920777310191670) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127007486189767) (lf 6051225685288554807304) (lf 127007486189767) (lf 127007486189767)) (lf 1080995317645164718)) (node (node (lf 1695919) (lf 125351439925259) (lf 1695919) (lf 1695919)) (node (lf 4228243499) (lf 8855464086054305038408) (lf 4228243499) (lf 4228243499)) (node (lf 1695823) (lf 7010429357724455305228) (lf 1695823) (lf 1695823)) (lf 2105589)) (node (node (lf 84023517546408279781031942) (lf 10469851164) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1499191) (lf 1117019159478976598) (lf 1499191) (lf 1499191)) (node (lf 1549287205854937160) (lf 891800692518862880) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3195173)) (node (node (lf 4228112411) (lf 7379562419573154644020) (lf 4228112411) (lf 4228112411)) (node (lf 1564735) (lf 1103472079396962336) (lf 1564735) (lf 1564735)) (node (lf 57731273252903) (lf 12348883024) (lf 57731273252903) (lf 57731273252903)) (lf 819740897712504843)))) (node (node (node (node (lf 548883) (lf 11543085067) (lf 548883) (lf 548883)) (node (lf 1297054836638056464) (lf 954862084163272756) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 4362584096) (lf 134702523875376) (lf 4362584096) (lf 4362584096)) (node (lf 57731273498697) (lf 108858631127110) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1663115) (lf 112159514869836) (lf 1663115) (lf 1663115)) (node (lf 11879620745) (lf 8855337980866691924032) (lf 11879620745) (lf 11879620745)) (node (lf 44535120437257) (lf 7305676339897124077576) (lf 44535120437257) (lf 44535120437257)) (lf 811091)) (node (node (lf 1204243) (lf 9150359765465805717532) (lf 1204243) (lf 1204243)) (node (lf 11215908654132681342992) (lf 13691076684) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12396576851988690042896) (lf 101164465651724) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3227907)) (node (node (lf 12416458889) (lf 100067101294636) (lf 12416458889) (lf 12416458889)) (node (lf 9076626847213796245654) (lf 1035953265735155812) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122060489244874) (lf 855785095410728998) (lf 122060489244874) (lf 122060489244874)) (lf 3178821))) (node (node (node (lf 1597587) (lf 954862086377865268) (lf 1597587) (lf 1597587)) (node (lf 11208532131) (lf 1026919678201331764) (lf 11208532131) (lf 11208532131)) (node (lf 4765294659) (lf 134703462613062) (lf 4765294659) (lf 4765294659)) (lf 60480320782378)) (node (node (lf 6346382602072256233604) (lf 1117009265149542484) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 783720904639398026) (lf 136352327729216) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 58829979607107) (lf 891787497708224520) (lf 58829979607107) (lf 58829979607107)) (lf 2007269)) (node (node (lf 29139004465171) (lf 8412580074508629049372) (lf 29139004465171) (lf 29139004465171)) (node (lf 16174817457) (lf 8855419056655101018196) (lf 16174817457) (lf 16174817457)) (node (lf 14698569923) (lf 891794097059708948) (lf 14698569923) (lf 14698569923)) (lf 3162383)) (node (node (lf 120407060603027) (lf 8043735273822407524396) (lf 120407060603027) (lf 120407060603027)) (node (lf 1515701) (lf 134702523547656) (lf 1515701) (lf 1515701)) (node (lf 122610177917086) (lf 972878686393663536) (lf 122610177917086) (lf 122610177917086)) (lf 3211601))) (node (node (node (lf 10000375941) (lf 900819990360948790) (lf 10000375941) (lf 10000375941)) (node (lf 12148056227) (lf 900819988146356278) (lf 12148056227) (lf 12148056227)) (node (lf 55531042086981) (lf 7305577260705321746440) (lf 55531042086981) (lf 55531042086981)) (lf 7449960551)) (node (node (lf 1187975) (lf 15435874315) (lf 1187975) (lf 1187975)) (node (lf 6936768500368374268044) (lf 1026930672914841672) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 42336231399437) (lf 999873890375827464) (lf 42336231399437) (lf 42336231399437)) (lf 16577781943)) (node (node (lf 14295408773) (lf 8855392004271011168284) (lf 14295408773) (lf 14295408773)) (node (lf 1466515) (lf 14630469718) (lf 1466515) (lf 1466515)) (node (lf 52232775720983) (lf 101165405175834) (lf 52232775720983) (lf 52232775720983)) (lf 3293463)) (node (node (lf 88521223348365) (lf 8486529189186280128556) (lf 88521223348365) (lf 88521223348365)) (node (lf 103366039781530) (lf 1103478675661520916) (lf 103366039781530) (lf 103366039781530)) (node (lf 57731139018789) (lf 118759604551748) (lf 57731139018789) (lf 57731139018789)) (lf 3342697))) (node (node (node (lf 1188989885118226438) (lf 1026926277485690944) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 10847144912192639614982) (lf 9150566945342316298294) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1035937878814244998) (lf 693629113969360904) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 62129856913457)) (node (node (lf 2214731789) (lf 1117018061242564708) (lf 2214731789) (lf 2214731789)) (node (lf 7449600047) (lf 9150620998433449492552) (lf 7449600047) (lf 7449600047)) (node (lf 7449747535) (lf 666609716033650700) (lf 7449747535) (lf 7449747535)) (lf 2007229)) (node (node (lf 10805764245) (lf 1026906484061798428) (lf 10805764245) (lf 10805764245)) (node (lf 531458844581576742) (lf 126458467762266) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 14564368585) (lf 7010528450110397169700) (lf 14564368585) (lf 14564368585)) (lf 3211559)) (node (node (lf 6375858207) (lf 9150449850652492824628) (lf 6375858207) (lf 6375858207)) (node (lf 4362592303) (lf 1103503965234642976) (lf 4362592303) (lf 4362592303)) (node (lf 4353927054535982596134) (lf 1071975470918910040) (lf 4353927054535982596134) (lf 4353927054535982596134)) (lf 10469212171)))) (node (node (node (node (lf 1138821) (lf 1035922481624170540) (lf 1138821) (lf 1138821)) (node (lf 12953329823) (lf 98963160743988) (lf 12953329823) (lf 12953329823)) (node (lf 106115691389105) (lf 134701986414640) (lf 106115691389105) (lf 106115691389105)) (node (lf 66528037642341) (lf 122052770775120) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 80999653353768227677749252) (lf 1080976068271767563) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101166882275492) (lf 954868679890862144) (lf 101166882275492) (lf 101166882275492)) (node (lf 57730333810761) (lf 855785093397463048) (lf 57730333810761) (lf 57730333810761)) (lf 2023669)) (node (node (lf 1812127763) (lf 8412526031313100505116) (lf 1812127763) (lf 1812127763)) (node (lf 106114751783085) (lf 1026932872340865100) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728595) (lf 7453178241490100633620) (lf 1728595) (lf 1728595)) (lf 3318163)) (node (node (lf 828750302433935496) (lf 7822284272944942678060) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12416639157) (lf 1117018059967381604) (lf 12416639157) (lf 12416639157)) (node (lf 999919527894007962) (lf 101166210482214) (lf 999919527894007962) (lf 999919527894007962)) (lf 3342661))) (node (node (node (lf 1409359877) (lf 1026919677798285323) (lf 1409359877) (lf 1409359877)) (node (lf 11476983971) (lf 9150620987438333214772) (lf 11476983971) (lf 11476983971)) (node (lf 3615931174303144902723) (lf 134703731245130) (lf 3615931174303144902723) (lf 3615931174303144902723)) (lf 16175177901)) (node (node (lf 7527046286980775231620) (lf 136347495612423) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 24741897609229) (lf 918844280918343752) (lf 24741897609229) (lf 24741897609229)) (node (lf 113813212455107) (lf 999873890375729160) (lf 113813212455107) (lf 113813212455107)) (lf 991351)) (node (node (lf 10182836931262867980292) (lf 109961632350236) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1466419) (lf 131955623329876) (lf 1466419) (lf 1466419)) (node (lf 48933972369429) (lf 8191048005539336503318) (lf 48933972369429) (lf 48933972369429)) (lf 3293455)) (node (node (lf 8043492070650799079562) (lf 954857686116761644) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711688377) (lf 134699301863432) (lf 16711688377) (lf 16711688377)) (node (lf 7181492323) (lf 891809488611885104) (lf 7181492323) (lf 7181492323)) (lf 3342673))) (node (node (node (lf 188423) (lf 1026920779927552054) (lf 188423) (lf 188423)) (node (lf 12148121765) (lf 112162400469046) (lf 12148121765) (lf 12148121765)) (node (lf 97926681115943860034904068) (lf 5682272789415183171592) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 7449927727)) (node (node (lf 1302667) (lf 16107044871) (lf 1302667) (lf 1302667)) (node (lf 8707709974640019669132) (lf 9150566955237920948296) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 42336164282380) (lf 5534689831825006821388) (lf 42336164282380) (lf 42336164282380)) (lf 8121139304)) (node (node (lf 117110136348821) (lf 1026906483659030556) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557179412) (lf 868438) (lf 3557179412) (lf 3557179412)) (node (lf 52232641372183) (lf 891797393983979546) (lf 52232641372183) (lf 52232641372183)) (lf 3244315)) (node (node (lf 846763051944411276) (lf 1116987273641803820) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1548461) (lf 1103478675795738646) (lf 1548461) (lf 1548461)) (node (lf 57181383196708) (lf 108863999836230) (lf 57181383196708) (lf 57181383196708)) (lf 3252619))) (node (node (node (lf 1187977) (lf 1116998270033264704) (lf 1187977) (lf 1187977)) (node (lf 15503581351) (lf 131953610063926) (lf 15503581351) (lf 15503581351)) (node (lf 44535120453701) (lf 693629116385280008) (lf 44535120453701) (lf 44535120453701)) (lf 62129789796400)) (node (node (lf 3288473609) (lf 131948912394251) (lf 3288473609) (lf 3288473609)) (node (lf 16040468655) (lf 8043735291414593568844) (lf 16040468655) (lf 16040468655)) (node (lf 6375989319) (lf 8781316788803793485836) (lf 6375989319) (lf 6375989319)) (lf 7449862207)) (node (node (lf 10805764233) (lf 1116978477548781596) (lf 10805764233) (lf 10805764233)) (node (lf 105015777091751) (lf 1035947768177016922) (lf 105015777091751) (lf 105015777091751)) (node (lf 1794139) (lf 909828290805055524) (lf 1794139) (lf 1794139)) (lf 3326247)) (node (node (lf 14966595743) (lf 8412616116499787612212) (lf 14966595743) (lf 14966595743)) (node (lf 11732417495893667069982) (lf 1103500666968145956) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 135805726941383) (lf 891817185193279550) (lf 135805726941383) (lf 135805726941383)) (lf 85769020735499))))) (node (node (node (node (node (lf 286725) (lf 1116978477548142603) (lf 286725) (lf 286725)) (node (lf 14966579351) (lf 112162266251316) (lf 14966579351) (lf 14966579351)) (node (lf 106115691372703) (lf 134701315129382) (lf 106115691372703) (lf 106115691372703)) (node (lf 1108016365720846502) (lf 111057654333508) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 106507) (lf 1026930675532202056) (lf 106507) (lf 106507)) (node (lf 11879637157) (lf 8855473083357955145782) (lf 11879637157) (lf 11879637157)) (node (lf 57729796874311) (lf 6272640657369000624136) (lf 57729796874311) (lf 57729796874311)) (lf 132507124990128)) (node (node (lf 9731940489) (lf 1117024658312331376) (lf 9731940489) (lf 9731940489)) (node (lf 16040452263) (lf 8855392030659290234956) (lf 16040452263) (lf 16040452263)) (node (lf 16040714443) (lf 828753600296828940) (lf 16040714443) (lf 16040714443)) (lf 17249018097)) (node (node (lf 14564139159) (lf 98967589650476) (lf 14564139159) (lf 14564139159)) (node (lf 105015642841239) (lf 136354743648356) (lf 105015642841239) (lf 105015642841239)) (node (lf 51683154018330) (lf 891802890871013412) (lf 51683154018330) (lf 51683154018330)) (lf 3178801))) (node (node (node (lf 1204359) (lf 1116987273641295879) (lf 1204359) (lf 1204359)) (node (lf 864779649745649808) (lf 8855419039062914973748) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 7121298999747529801888) (lf 134705074077790) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 13282196226605860044872)) (node (node (lf 95118293082253) (lf 14228185172) (lf 95118293082253) (lf 95118293082253)) (node (lf 1400875) (lf 12885606464) (lf 1400875) (lf 1400875)) (node (lf 14497161414) (lf 999900281473581064) (lf 14497161414) (lf 14497161414)) (lf 2023635)) (node (node (lf 10403111059) (lf 7822239228152575868956) (lf 10403111059) (lf 10403111059)) (node (lf 12953460909) (lf 1117004865827848268) (lf 12953460909) (lf 12953460909)) (node (lf 6107619411) (lf 8781442893991406600212) (lf 6107619411) (lf 6107619411)) (lf 3293449)) (node (node (lf 972878685320413320) (lf 8412616112101741101100) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 136902151184567) (lf 1103458883646619656) (lf 136902151184567) (lf 136902151184567)) (node (lf 6376054863) (lf 891803991053746214) (lf 6376054863) (lf 6376054863)) (lf 3293511))) (node (node (node (lf 4630618117) (lf 1080962874132037643) (lf 4630618117) (lf 4630618117)) (node (lf 55528357404707) (lf 8855301946572114755638) (lf 55528357404707) (lf 55528357404707)) (node (lf 15235375299) (lf 134705073422430) (lf 15235375299) (lf 15235375299)) (lf 1957999)) (node (node (lf 385035) (lf 14630871130) (lf 385035) (lf 385035)) (node (lf 26391299260428) (lf 116561655005256) (lf 26391299260428) (lf 26391299260428)) (node (lf 927853687049044106) (lf 8191246156226359771144) (lf 927853687049044106) (lf 927853687049044106)) (lf 974935)) (node (node (lf 14295408787) (lf 8486421093999130017820) (lf 14295408787) (lf 14295408787)) (node (lf 1482931) (lf 9150611997831264501844) (lf 1482931) (lf 1482931)) (node (lf 46734747664404) (lf 1071957876451164182) (lf 46734747664404) (lf 46734747664404)) (lf 3277077)) (node (node (lf 18143888187405) (lf 119858310889516) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819259563) (lf 1103466580496564236) (lf 12819259563) (lf 12819259563)) (node (lf 15504023779) (lf 104465953325118) (lf 15504023779) (lf 15504023779)) (lf 3342681))) (node (node (node (lf 1368199) (lf 900825487919087680) (lf 1368199) (lf 1368199)) (node (lf 15369281669) (lf 954863183674900534) (lf 15369281669) (lf 15369281669)) (node (lf 98531217821735768226848774) (lf 7453160220494521352200) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 131957436235950)) (node (node (lf 1695879) (lf 16643981323) (lf 1695879) (lf 1695879)) (node (lf 4228259887) (lf 136352864600136) (lf 4228259887) (lf 4228259887)) (node (lf 129756131049612) (lf 6272559594774731063308) (lf 129756131049612) (lf 129756131049612)) (lf 9445854497302812229816)) (node (node (lf 10256632915856606773254) (lf 9150566931048665137180) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9002839869819446395028) (lf 1080989262411497558) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426882133) (lf 101165807829024) (lf 66526426882133) (lf 66526426882133)) (lf 3244321)) (node (node (lf 4228128799) (lf 8412535051706494795828) (lf 4228128799) (lf 4228128799)) (node (lf 12685058221) (lf 134702523695130) (lf 12685058221) (lf 12685058221)) (node (lf 1892455) (lf 111063023091786) (lf 1892455) (lf 1892455)) (lf 774704907143184412)))) (node (node (node (node (lf 286731) (lf 900814488306286599) (lf 286731) (lf 286731)) (node (lf 35736342749213) (lf 116560312827956) (lf 35736342749213) (lf 35736342749213)) (node (lf 1581121) (lf 134701583564842) (lf 1581121) (lf 1581121)) (node (lf 9076870067985174806694) (lf 118754235842628) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1155211) (lf 1117002667811340360) (lf 1155211) (lf 1155211)) (node (lf 11879637129) (lf 109964048269376) (lf 11879637129) (lf 11879637129)) (node (lf 57729259986953) (lf 7453232278088559411208) (lf 57729259986953) (lf 57729259986953)) (lf 974947)) (node (node (lf 11879456905) (lf 8412490002516081475612) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446959) (lf 119860458373196) (lf 62126769446959) (lf 62126769446959)) (node (lf 62127843434573) (lf 7453277316283856453644) (lf 62127843434573) (lf 62127843434573)) (lf 3162371)) (node (node (lf 12416360585) (lf 9150395803058917769260) (lf 12416360585) (lf 12416360585)) (node (lf 7010591510958326464662) (lf 16107044970) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245066907) (lf 828755801064947750) (lf 122610245066907) (lf 122610245066907)) (lf 3326257))) (node (node (node (lf 1335435) (lf 900818890580885556) (lf 1335435) (lf 1335435)) (node (lf 2886000675) (lf 131953475846196) (lf 2886000675) (lf 2886000675)) (node (lf 9445602264933327044768) (lf 1103503967247908926) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 58830516477995)) (node (node (lf 112710479093893) (lf 1080980467862077524) (lf 112710479093893) (lf 112710479093893)) (node (lf 11745468587) (lf 126456722931776) (lf 11745468587) (lf 11745468587)) (node (lf 14497161352) (lf 7453340364479616499720) (lf 14497161352) (lf 14497161352)) (lf 1728691)) (node (node (lf 14161240211) (lf 7379562406379015110684) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607917) (lf 1117009263874195540) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698586323) (lf 1071957876316946452) (lf 14698586323) (lf 14698586323)) (lf 3244301)) (node (node (lf 10404368998033136959498) (lf 8486421102795223040044) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953526453) (lf 1103472077786349576) (lf 12953526453) (lf 12953526453)) (node (lf 14967062686) (lf 891806190077001770) (lf 14967062686) (lf 14967062686)) (lf 3244363))) (node (node (node (lf 9463472261) (lf 1116991672963498036) (lf 9463472261) (lf 9463472261)) (node (lf 10773132750418740527108) (lf 109963377180726) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 46734412161093) (lf 5534653800828964536328) (lf 46734412161093) (lf 46734412161093)) (lf 62129856897071)) (node (node (lf 647215) (lf 15301640203) (lf 647215) (lf 647215)) (node (lf 97318390243469) (lf 8855392028460266979400) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 8191264170624869285896) (lf 1679437) (lf 1679437)) (lf 7986667575)) (node (node (lf 12147990677) (lf 8412670146501176623132) (lf 12147990677) (lf 12147990677)) (node (lf 12282388643) (lf 1080980466318524500) (lf 12282388643) (lf 12282388643)) (node (lf 134154714497172) (lf 7453205266386399789082) (lf 134154714497172) (lf 134154714497172)) (lf 3211543)) (node (node (lf 88521223397525) (lf 11543593004) (lf 88521223397525) (lf 88521223397525)) (node (lf 104466222563498) (lf 1103478675124649996) (lf 104466222563498) (lf 104466222563498)) (node (lf 15504007331) (lf 1071961177267748926) (lf 15504007331) (lf 15504007331)) (lf 3342687))) (node (node (node (lf 9740205138888510980100) (lf 981890277923356683) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1368103) (lf 1116992771199778870) (lf 1368103) (lf 1368103)) (node (lf 127007486173379) (lf 6125012661583527231496) (lf 127007486173379) (lf 127007486173379)) (lf 131407076245678)) (node (node (lf 7600842271574581133446) (lf 1080989262411497483) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449468971) (lf 9150611991234194735176) (lf 7449468971) (lf 7449468971)) (node (lf 5436465227) (lf 666609715228344332) (lf 5436465227) (lf 5436465227)) (lf 2105581)) (node (node (lf 12282159251) (lf 131951865233436) (lf 12282159251) (lf 12282159251)) (node (lf 30239992635415) (lf 136347495776342) (lf 30239992635415) (lf 30239992635415)) (node (lf 1549304248486510664) (lf 891800694129475616) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3227941)) (node (node (lf 6375596059) (lf 105565196386356) (lf 6375596059) (lf 6375596059)) (node (lf 35738356211759) (lf 1103478676466827296) (lf 35738356211759) (lf 35738356211759)) (node (lf 65428391780423) (lf 130854232637520) (lf 65428391780423) (lf 65428391780423)) (lf 864776894657298443)))) (node (node (node (node (lf 548899) (lf 11543863340) (lf 548899) (lf 548899)) (node (lf 10625612834976808796176) (lf 9150539922645040398388) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 35738289045536) (lf 134701986119728) (lf 35738289045536) (lf 35738289045536)) (node (lf 66528037642343) (lf 972886378143219782) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1155085) (lf 1026932871938015243) (lf 1155085) (lf 1155085)) (node (lf 12416491657) (lf 9150485886046581620800) (lf 12416491657) (lf 12416491657)) (node (lf 57730333745221) (lf 7453250292487068925960) (lf 57730333745221) (lf 57730333745221)) (lf 811059)) (node (node (lf 1543675923) (lf 7527082315773431414812) (lf 1543675923) (lf 1543675923)) (node (lf 11216124826914795126800) (lf 131955086458956) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 101553901283135817486237712) (lf 1071957875780075532) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3252619)) (node (node (lf 14563942537) (lf 819749697295401004) (lf 14563942537) (lf 14563942537)) (node (lf 9076653869361651826838) (lf 8855473108646722584676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122060489244826) (lf 101166210383910) (lf 122060489244826) (lf 122060489244826)) (lf 3195205))) (node (node (node (lf 1597603) (lf 12080701492) (lf 1597603) (lf 1597603)) (node (lf 11476967587) (lf 8855464075059188760628) (lf 11476967587) (lf 11476967587)) (node (lf 5033730115) (lf 1103503967784779846) (lf 5033730115) (lf 5033730115)) (lf 58830449360938)) (node (node (lf 7526974222789667537028) (lf 704523) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1417261) (lf 9150611986836148224064) (lf 1417261) (lf 1417261)) (node (lf 99739700883462732043010058) (lf 909801896486141960) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2007253)) (node (node (lf 46732801122323) (lf 9150449837458353291292) (lf 46732801122323) (lf 46732801122323)) (node (lf 16174686353) (lf 125358553464916) (lf 16174686353) (lf 16174686353)) (node (lf 14698569875) (lf 909808493958610964) (lf 14698569875) (lf 14698569875)) (lf 3211535)) (node (node (lf 14698127515) (lf 116559775957036) (lf 14698127515) (lf 14698127515)) (node (lf 16711622837) (lf 1103486371437723656) (lf 16711622837) (lf 16711622837)) (node (lf 1859683) (lf 999900284157935664) (lf 1859683) (lf 1859683)) (lf 3244369))) (node (node (node (lf 11074117765) (lf 918834388870463542) (lf 11074117765) (lf 11074117765)) (node (lf 15369281699) (lf 8855337975369133785142) (lf 15369281699) (lf 15369281699)) (node (lf 55531042021381) (lf 666607517010395144) (lf 55531042021381) (lf 55531042021381)) (lf 7449960527)) (node (node (lf 1302673) (lf 15436177510) (lf 1302673) (lf 1302673)) (node (lf 8707709976289488486564) (lf 1035937872303800392) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388872717) (lf 74773770665992) (lf 44535388872717) (lf 44535388872717)) (lf 136356019617974)) (node (node (lf 14295670933) (lf 9150539909450900865052) (lf 14295670933) (lf 14295670933)) (node (lf 1482805) (lf 1080983764853276758) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 8191210137324945391642) (lf 48934106488855) (lf 48934106488855)) (lf 3326231)) (node (node (lf 720662262378037388) (lf 1026915280154820652) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 104465551409306) (lf 134700107071508) (lf 104465551409306) (lf 104465551409306)) (node (lf 57181383442500) (lf 122058139484228) (lf 57181383442500) (lf 57181383442500)) (lf 3285391))) (node (node (node (lf 1122437) (lf 1035933476740448320) (lf 1122437) (lf 1122437)) (node (lf 10847144912193109417990) (lf 125356540198966) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1035941177416278150) (lf 7305604282303086018568) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 62129856716849)) (node (node (lf 3288473613) (lf 126453166194790) (lf 3288473613) (lf 3288473613)) (node (lf 11879702699) (lf 1080973869248757832) (lf 11879702699) (lf 11879702699)) (node (lf 5302214727) (lf 7969660049559096819724) (lf 5302214727) (lf 5302214727)) (lf 1941693)) (node (node (lf 10134659209) (lf 9150611967044938924060) (lf 10134659209) (lf 10134659209)) (node (lf 531458844581576726) (lf 14630600794) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 16711885013) (lf 765702101170208804) (lf 16711885013) (lf 16711885013)) (lf 3227943)) (node (node (lf 10805829787) (lf 7527172400960118521908) (lf 10805829787) (lf 10805829787)) (node (lf 4362592287) (lf 1103475378200330276) (lf 4362592287) (lf 4362592287)) (node (lf 131407143526599) (lf 122058139566174) (lf 131407143526599) (lf 131407143526599)) (lf 10470121500)))) (node (node (node (node (lf 1204357) (lf 94565113888779) (lf 1204357) (lf 1204357)) (node (lf 10805813393) (lf 1116991671688151092) (lf 10805813393) (lf 10805813393)) (node (lf 106115691389089) (lf 1103512762401538096) (lf 106115691389089) (lf 106115691389089)) (lf 62129454227529)) (node (node (lf 81000833945388945089052676) (lf 1080976070084001868) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 96768164659336) (lf 116561118134336) (lf 96768164659336) (lf 96768164659336)) (node (lf 48933703852041) (lf 101164197117960) (lf 48933703852041) (lf 48933703852041)) (lf 2007267)) (node (node (lf 10134659219) (lf 8486313007608072929308) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849709) (lf 8855464088253328293964) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839167571) (lf 7453205263087864905748) (lf 5839167571) (lf 5839167571)) (lf 3178761)) (node (node (lf 972865490509791368) (lf 105564659515436) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12416639157) (lf 9150666049822886068324) (lf 12416639157) (lf 12416639157)) (node (lf 1826911) (lf 972878685722574886) (lf 1826911) (lf 1826911)) (lf 3162439))) (node (node (node (lf 2483101701) (lf 1026919680415924276) (lf 2483101701) (lf 2483101701)) (node (lf 12013887651) (lf 1116991671688314932) (lf 12013887651) (lf 12013887651)) (node (lf 13624729795) (lf 134705073340496) (lf 13624729795) (lf 13624729795)) (lf 15906676941)) (node (node (lf 139275) (lf 136348502523990) (lf 139275) (lf 139275)) (node (lf 26941055082509) (lf 112163608428616) (lf 26941055082509) (lf 26941055082509)) (node (lf 120410416455883) (lf 74773770567688) (lf 120410416455883) (lf 120410416455883)) (lf 8121147495)) (node (node (lf 10182981046450943836164) (lf 8486403079600620503068) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3691421747) (lf 136353669906516) (lf 3691421747) (lf 3691421747)) (node (lf 46734814781461) (lf 828753600967917590) (lf 46734814781461) (lf 46734814781461)) (lf 3326223)) (node (node (lf 1286173) (lf 9150539918246993887276) (lf 1286173) (lf 1286173)) (node (lf 16711688377) (lf 1103503963624030216) (lf 16711688377) (lf 16711688377)) (node (lf 6913024067) (lf 8781541988576371720240) (lf 6913024067) (lf 6913024067)) (lf 3178841))) (node (node (node (lf 319495) (lf 1035927978913873974) (lf 319495) (lf 319495)) (node (lf 11611185285) (lf 918834386655871030) (lf 11611185285) (lf 11611185285)) (node (lf 1630279) (lf 6272568599774962565128) (lf 1630279) (lf 1630279)) (lf 110620845065368920025317422)) (node (node (lf 1433739) (lf 16107233392) (lf 1433739) (lf 1433739)) (node (lf 8707709976289488437388) (lf 125357748158536) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 43985633050636) (lf 5682263784414951669772) (lf 43985633050636) (lf 43985633050636)) (lf 8121139288)) (node (node (lf 117110136283269) (lf 85769021210652) (lf 117110136283269) (lf 117110136283269)) (node (lf 29140413874196) (lf 16107044950) (lf 29140413874196) (lf 29140413874196)) (node (lf 65426780905495) (lf 84669375315994) (lf 65426780905495) (lf 65426780905495)) (lf 3277083)) (node (node (lf 846764701413179532) (lf 9150666019036560490540) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1548445) (lf 134702523662358) (lf 1548445) (lf 1548445)) (node (lf 134156258156770) (lf 972886383511928902) (lf 134156258156770) (lf 134156258156770)) (lf 3187075))) (node (node (node (lf 13490069641) (lf 918844284475113544) (lf 13490069641) (lf 13490069641)) (node (lf 15503646887) (lf 136351656640566) (lf 15503646887) (lf 15503646887)) (node (lf 48933166964805) (lf 6051252706886319079432) (lf 48933166964805) (lf 48933166964805)) (lf 62129789599792)) (node (node (lf 5435957257) (lf 131950724382826) (lf 5435957257) (lf 5435957257)) (node (lf 11745452199) (lf 116561923440716) (lf 11745452199) (lf 11745452199)) (node (lf 7449731143) (lf 7453178237092054122508) (lf 7449731143) (lf 7449731143)) (lf 7919747166)) (node (node (lf 12416458903) (lf 9150666010240467468316) (lf 12416458903) (lf 12416458903)) (node (lf 105015777091735) (lf 9150621008329054142554) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909905995) (lf 101166076264484) (lf 52232909905995) (lf 52232909905995)) (lf 3162411)) (node (node (lf 10671579287) (lf 8486403092794760036404) (lf 10671579287) (lf 10671579287)) (node (lf 12953575607) (lf 1103503965503078436) (lf 12953575607) (lf 12953575607)) (node (lf 135805726941351) (lf 108857020432452) (lf 135805726941351) (lf 135805726941351)) (lf 1080949679992307723))))))
set_option maxRecDepth 524288 in
private def p30514 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25426344cb812a132a142c06705090ad604982b488e701a4239417380ca05ca05bc08f016d02d604780b48177023c05d45df8d6a177a2f2c6b50bc9178635a85e08bc71ad42f145518d6e15422a6c6b70a99153e35b854e86cb1ae41b2436b8d720daa1b1c6b906c51b9635986e48dd31acc37446e78d661b9a718c0911c6106f604881bc88eb01a423a447780d211da7abc6d11d1d396635c8e589cab10fc72a4e2780ce389a036cf0300d901d624f80749eab1c3437c4ee381fa3b8a68fc64305ad340668081c3038233ca680cd01038a347a3c4c2e70202104418a47818f121e023bdc64309c511e603484788ec307f42d9442f8ec21dea213c42f0de2109a3d8c7930f611d663ef87589df3006477c877a9ea7045c0b34f5183f203ba7a7c16f02613b862438ee09e9b1b2434d473b8d8e1c02139c05f04e5034639d80d09e97017c1b88ed09e93149c71c47738ee602827a3c32101dd3d1619180ee8e8f1f5c3a34f438cee145a7a0c41104253cfe761871e9e7b1d6c3d04f3b800a3ce602d806c96fb192c5be44bb887612ea768ced101a13ab61758eac8f5b1f843d64f3781260bdc07744c9812a132239ac10b01dd01c602d80d10e6a1f7c38f8071000e3aba198c33101dd3c8602d8f209e6b19c428c4ed781a23b5c0b44f219e42118a266c09509993cce33b85188e47125428a40758e4601d2797c1ed01123cba798c3711d753cbe08e83711dcd3cb6367869a9e5700ec0504f299dd21e0a792c4ef00b610ec7924f2780b63c9624484649e471ecc28b4f21801201ba39fc73f01a13c7e02d8168897718b425d479f8f3e1f7c3d985189e3b3ba43db4f1b891e1c5e02d87169e331cd40684eaf9d5e09ca76cc3711db11d363a687df0ec6086278bcf0f0e471c8c3ee876704313c3e02d8f0e9e2b3ba43c54f1381f63c4602d80749e1f00fc0364f0d80b63b2a785c41106313b661788ebb80b63b643e6877b04e2004c0038eba9db3016c39387551db13b4676882769e1306fc10a4ebd81a23af410c4f078ea21d7275fc01901a23afc38947858f9a1e123d4c2fd0cdd0ff60f6808907f91e663ee87988f231e4c3d443fd87fa06ac3c887618f9a1d823b9c77301a11cde39b80d09c87034428c8e430e693c1617e86829e073bac1094f019dd21cba154c08b05513bfe3a887669dfb1ef43c987328e631e143e687309dbb023c08582cf1db93bee3c280191df31f3438d4ea981a23aa4037473d8e7a034277bc3a907213bd61f984129de70eec2144ef18c261b72777c43103ab04240ea47438e861f843904eed8a421a6a38ec1070e393a9e06b80dd1d4d1dfe3ef877e8eef1f743bb4eeb8ece3ba63ee87229dc7017c7714ee780ba034476b816c9dcb1e043c483169dc700f4036472d8fc21cb23c3c787062d3b7602b80b49dab1f843c04ed19daa1dda3d1c05f1db91dce39a87df0e551c76047804f01691c463b9877b0e221c7438f87a71da11ce639c80d08e2f034439a87390e221c5c38f87a31da33b440384ee181a2119439c8edf8fba1e8a76ec22f04e53b6e21d855d08d13b66036800502cd1e263f087889da73b4c06847518fba1d4276bc7511dab1f7439c4ed38e76396c0b3478d8e3a1e32768c00908c9075604781d51d4d3b3e3ef874c9d9b017401f80fb1d9701b4764c0d11d533aa438f475f8fae1d7a75bceb70ee53b1e0f581669d8b1f7c3b9475b8fc21d6a761c7df0f3d3b063d985149d7f1f8439b4ebd9d521d8a3bcc0d10e6a1c443b182148ea71d4c3eb87789d77059c0368eb98e9a3ade3ef871e8ecb1d9475ac7e10e85394e04a8e529d671c743bd4eb18b7618c2757c77b01a21c7439e4ead845e09c2755c3150f0f03443c38ea98fbe1cd2753c05501693a9636287009d471af436e4ea18d7a1c0274fc6c90e013a7619a868c8a971adc2a54e7987ca39e2371c6b30ae61b8a74dc6bd0e053a4e35c8e929d330c2c2094e978a3e151274ac6cb08c21582749c34506c93a4635987070dc93a3e35987070dc53a3635983ad0dd13a2e11d80389d131b1c3814e8587be053c7424e8781da16ca742c6b3068e0ee41b24e8382c6067a740c3db076a055a73fc6c90e05055e35b834702ae0d9273ec12f025a1ac273dc6b30dc50ce61e883d306a60ad2192c339064a03ba73cc2230152076a73bc3e50df139d617f82b49ce718fc2714e718a4214b422c80190f2a1f7c3874e6f8d6a152a736c6c907e60dd2735c5651cd3147c2a14239847208dc1ea4e6787a20f54049823706020ad2720c43f1c81399604a8503087e1332731c6b9075e0f841b14cd39cc6334c2438cc49cc7397c66b848b198539861ee83d49cbf12742428cc888e301a42384e5d8f4a396e3eb87529cb30f6c1a383629caf03840738038847708e411d86b09cab01a428184709ca714142664e518a1a03ba727c1fd0b591bae38486ea9c9b1b443744e4b81aa038c1134e498d661baa723c0e9044d3916088833a9c871f7c3d94e41812a140c26245af8d7209942f245ab8b5e03ac2d54e3f84d6096c01c4e3d8c861a8471dc3eb0df138e625985829c6f12cc31a4e3589661622719c6011c4d38c609781bc9c5f2cf42b38b5e9c5b1b0c36f4e2b8a6214cc01c4e298dbe1a4c1ad4e27847a0bfc1424e25954e15a45474e2394d615a45274e2186220b0270fc5111631) (ReplayFast.packedGroup 6 0x426e18582c6a13318e437c509787ca023c048822103b542563238700a12718ec84450918d861b72847c26105a942361f1808f01260cbc841508b867e0d726bcc13303b9343615e82b91a19340e68182bb1af1422604a808f09cd421e2dd85d8a10b0254048852f0b35420e31e82da9f7713dc7dd4f01852a10c23ecc03b00de3c043ec5081844210aa83fc02d01ba05ca83ec5210a8941ee75c8166a0f31a3c34a8560a0ef19547525075847e090435850738d6209041ea507181160b8c39e506f80be08ac387506d823a3b5a835c08d09f21f52834c2f103ea1ce2833c10b059602e2832c11103f603ba831c11120c307f4077505f8a1611da82ec6210c3a2bca82dc6170c36184c57650598b76176a82bd04d01de02441ea4d2789a613446774d258622104a691cd251a4e18b46914f3f9e7e118a82ac10919e9414e27884891e7e119a772c62d1dc941463008284a09f07ac08e81aa9ecf012c7b3504d81260c040774743893215043a1806ea097045c08e8cde8e871d0c09f4ed780ba3b5a783c1eb03563c1c0b44f299e520aa2824c22f0551411e11682bd055141162e690438daa1ac23c0c2e3062a1e04154504185c608b415c82aaa07f13fc2f48464a07b19dc18c503b83fe049c0b950198a06406226fc09b09bd40e6319903787da0a9c1e7503587923dfa819c3ff069a0f3a2d2c5a50cae1bfa818c5b90bb140be1db8364a05b0ef4375502b829e0d92814c25d06c5409e38486f8a04b192c38050239ff6152a810c3ed0855407e180840ca03b14bc2a5501b8a1a19b280cc43f08e5405e38386f8a02b021c045901384960b12808c6970bb5403e31c868ca01b14bc2a6500b868e0f522c5c5a30b154026297854ea00f021c0458fd2a00b02cc2755003816606dc0ee50018e160cd43424fff8d7a3f5a7fec33f07e60dda7fdc6ab0bbd3fe612b80389fef187436e4ff58ace15127f9c64b0c693fc60db85969fdf1bdc37886829fdb020c2574feb8d7a1b7a7f4c70b1fcf0cd42184fe58a8a1a4436f4fe382b6153a7f0c5cb0b9200e27efc52f0b290cc618f83309fbb159c7164fdb87ba1be27ecc6c10dbd3f5e2b186de9fab158c0a8854c9fa70c441614fd18272072a7e7c5670dbd3f3613283629f970fb420a4fc983260762747c5731d1d3f1e11b82b49f8b02340458fbe9f871aec36f4fc1841a10b27dfc5bb0c6d3ef629085889aaf017c3d38edf1d661ce400782729a93023427d87d49a7b023c08480ee9a7734ec0f58d489a7734f469d81f31aad34f60f881ed03ea34f26a4c1ef03da35227ddc43b091e3ed22c7c50903ee163c2d64fb9808203f424d806e9f6f01042418fb588ca3cfe79f806e9f67013c05b4e318b1e38c27d8c0db01b219aa7d7c6730bd2197a7d6c6eb044d08ee358823b007217241364fab875205ca7d4c1f106e2059a7d3c0f9008e135c0504ee5857208b47724fa58e3e01ba7d1c03f00dd3e8601a8123024a11e47cfc5f70bfa1ac27cec5e708ed3e6e17d833a9f33110c22086b09f2f3adc1394f9584563c3c75b82709f271a943724f91868a0d8a7c7c4f30fa93e36032820501dd3e2e01d849509ae01bc7c4cf01013d3dfe20683df1efd3d460328f509f0f16e42ed4f858afa06ba7c1c1ed03553e062068f7f869a0f527bec40301dd39461048e509ef710d42314f79823e05ca036c03b038601b27bbc50d1ec93dd628484789ee70b942f586750cbd39461848e509ee3142423b4f6f9dd608527b6c50908e13dae26b809e85a705a472d871885a30b4c16886f89dff155410a8eff02d13da62ae816c9e471f547914f678a8204fa7b2c3090cd90e5e15b83969ec708242d647318e6202727b0c5e708f13d7e11d826c9ebb3ba40374f5b8bda3d6621a84649ea70c2416cc50b01dd0b5616c86f705a93b961718ee505553cbe3bb87b69e573ba479c4f279e723ae47634f1f8612103278cc33f06b51dbe3838e48849f093c3b78782872f06fc05a438f871e1aa41cb407580b601d23b9c0870ee53abe02f8eae9da3017c7684e718a5639c2388c0610e213b360f28ecc8e4703fc3914f0b89e6146276dc2e71e1512ee04684ba9cbf0bc47974e2589f23b6a3f0ce2515691f7e0f28f528fbb079478f47db89e23c9a3ecc0871e551f5e24f8e5e80e7016c039406f80b601ba0d5c089035509c602f82708143021c05042ab81160aaa0d6c089035906be04481ae88cb0184232409d810e027225cc08d0971118e030846288d30184234446780c2119a13ac05f04e909e602f827884ef017c13b416d80ba05b20b4c05d02d105ae02e816a82cf01740b344b7811a12da04fc087013d028e04380a2855b022c15647158fba1c523e1c7dd0f851dbe3ee876e8e8b1f743a247d58fbe3c62387c7df0e1d1eae3ef87aa8f271e4c3ed47d38f261f523e7c7930f9d1f1e3c987c68f7b1e4c3de479d8f261e723e6c7cd0fb11f2e3e687d28ee31f343b847c58fae1f2a3cbc7d70f891da63eb87688e271f84389476d8fc21e5a38dc7e10ed9006638d80188e331c6400c47158e2a0062389c71300311c3e387801880db03ec02d806c9d5b017c7564ec7823a017476346e38da21b8a0abc3db02ad39d60498e749c9b1acc72646eb8d661baa262c095098902f604780bc8173023c05c43678d720d9a1b4c6b906d138ce0338e32898f)) (q (ReplayFast.packedGroup 6 0x4562718c2031c6145b68b680b6817718f431d88ed22f6036c05d80b922e6008c265517b8c7a18ec47684c9098e45cc01180bc91db23b442380b8a2cf132426384451fe1211e0108023107b0ad407684c6904717c4388481f907a458440f8847099e459c411881f0c723f1446751798d2a16228bbc769042945d60db8598a2e71bdc8b8c1b722df165c35783d4903f021c045881ea2db008c02a9009099523b606c80db056a00dc263481f91fa207c31c901311d945ae286830301dd45a62de86369047208c322808d010e022c1628637048a16dc2f051678c8218f47e288eea2cb05442a7481f91fa18f440f5161a02a236a44ec45509b922660998360912f06dc8984847811a022c42386390c7e22647f9889c908f211c44b863b11de23b480ac08d01163fca423d01522c2190c4235163869a0e42724c3c11c9145867e2881e908f3f1444c48438d8e1bfa41ed161108e18e44218fc510794586046808b1fe6210a8afc6d122bb0f04372515b8da2427a8acc3db079d05062a08140a2af1ab4305515581fa1c428a9ceb900dd45461a383db07a1453e7bc81a6a29b0ae43c44fb58a0e0c0c33447119f6a1c428a5c7b71e653d8e2868f62a19f08bc867514988aa4162591d0310bb216ec59151458b463d2269ac61f0c32188c5cc42cf82160b3c19d4cd98912352a578c64d0c962bc2669c4a319a51f5e2518cd70fae3362251cd3509452c965a684551649416e308861f0c3a2bd2577caef20b62ba289cc22b05e209c27d9c1071f6544de4e58455136d44c62978596a23f173c01c511b8e161a22886c43709a212da86ec40d07b20f5273ac23d1ce941c602684930baa116a824c50522290ee638383b90dc93ca654f85671569199e11a82848ccb199407686669dc719e47214dfd8d7e1b726dec33f0d3536ee2f890dc9abb071c6ae4daf8eea09ca6d5c5910379369e0f281011dad3636154878520e1035689c80d5091e12246b7c4831c191dc63b882509adb07cc656c55d02d103566568069223e035488d8cac81ab066406a4d5d857e02726a6c3110831352e88684950936385268dc2930bc531560f88ed881ab32b406a80691ada01a42508d6e81ab346c65684a101aa315407d803d226e01a40328d4c9a3703546568c5500ca01a48a28d4a81ab32b462a80fb01aa01a40338065003606fc0e381c11b76369c6a58d1b1aba079405a82b71b563b741658d8d1b5e3c3c11582eb1e5136ae03280691a96019c6d38dbd1b563b8c798871f1bfa1dfc1e590491b5d36ee65684a1092a44c26d5c06905ca0bc41758dbb079636aa89bc1e5226d451e0f28214a28b00f40f280fb226d3cae7958766a283071c8a05143811608bc389514181ea027a89fc06300ca067a89ecffb0a9d32b6033806900c632340328c651942039407183a90776103442c8371195944ee2f682e50202355c2348011002e43a289cc06900c644ec89c8cb4a27732e465f847d19ad44e66618493199132e62438cb8a26f3dbc79c5135857e0282886d10d1bfd44ce31c90b4a26301a4701512f8b521f3c3ab512d845609c2895c64d0be5448632683f31d491b8631086e0a23f447c6ee4f3b81fa0b943ea8ed70e3e3cea662c71f1e7131566628c55224144a61178eaea24f092c1b047a385d61e8a890cd35223701a42514d358912123c2468e1a998b3154034806319a63324034806319a63364034806319a6121466b4cbb998a32ec2408cd898ab31548908d352236018c0c98ca8a24b06dc891c34d07a1446e0318487223534d68908d3518a9448662a8069032644846ee848f1bd944860348489223f12846f1510d8942380a69ac06900c6064c6504d338d260d72251c4a3093e128470b44a39c26128c70a4c5580d2018c8868c551a66128469a510da21a12242478d38846708cc118869aa21b018c8868c569973120465c511d8b8e178a88dc1931949183638590c68c1318343528608a233004423451178d7a1bfa88ac5910b6140163219004a22708ac874506d83d641b2888c5210a85443e31d84c6a21b01a40318c5b090e31527dac017000e3ed287bc3df21ed442e31c85dea2130104037845b0eda1c82883c6d3074e4272878c6410df10e8636983a121e13ede21a8fb6a20b3c5418b51038eda1162880c66b0c1943fe362864d0dfd43f613c875302d943ee1a68394a1f30fcc73f50f7836e076287ac33f0a3e3cb2879c3db0df143c60338065068a0e52877c6410bc943b6034806721d7171c3054e958a3e3a52790c7250f4a122479050e985ca3aba388c71104e5439e15a90e5869a438e1ee83d0a1c310d423f8462a1bf08ac86ec2f304e5436e28a8f5d9eba1eda86cc0db01b219ba86bc3df0df143562c081aea1a7111c35850d18b223902867c2eb04f11a2e11e82b48d0f1a1c377868aa19b141c865c447098d40ce1ec9032a19312c431850c787b21be236dc6bf0db5431630e8ea2a1871a5c1af50c188a642fe2dd85d6a17b114431085d6a17707ec82650b98d7a1b6a29fc6950a7e176a85bc6f703b6076402a80b8a16b171c2ef50b38c9216f431850b187d6190c05982daa15f0fcc20a50ad8da24272855c13306bd1b9e38485770dcd3e5e7cb806ea153020c15250a78d9a16f434d50a58a2219ea851c09501221662036c1e300d9428636886e4a13f0eec84ec7090dc9) (ReplayFast.packedGroup 6 0x220e10081bc81ab0354441401b882e38f491b83dd22de006c8cb90031c9601a4031913f095215ea91bc095082e12fc1ee916f037206ec260833105ae0b6c058825300711fd67e887f4a46b141c8ea522981ae48a2919c7092331489e4298416a44b1b44307485390a6082c015922d056202547159164a3670254913420b90a60ac404a802b245a38ac105854f028e48927e1c5a30b05082e7e182b1012a214c015922d1c560a9c10584b12365280630e8621140148be36392238b461c0a7e1d233245e3f0c2ba856324462e42919c577245f0ac404a8853005648b4913ce2b0a953a363698e8c9f870ac404a8853005648b47158fc2a4472e3c9138b828417214c15792231c7a0f7491690031f86152c015820b006a0d5426690e301d610340a38f4e841712c41538fbf0ac60ac415786b7012a00e422384bd0a9e06340bd8191245e082c1e386b10d761b7c5c35231a39e13327e1c85307ba400c911854b17223f0c0c6854e9f870abc1588e3d245a00ac04a8fc3099a00e40758355028e438c098816f08193f0e2b182af0d6e025422384bd0a9e05ec0c8922f04160f1c7e186b0a45f03bc19880ab022548b605884eaa45703ac20652238562214c0158095244238ac91151178c96168c88b5227a43a42e2911c853244200ac1539227244548a60de80db006a1332911d22309623efc0d48b730b162d62913c2b1012a153c0909225a3ee00e2911c1a909622d742c58b76a443007c011921f837a03ac266521d8c3a187c57c48538a5e214c2cb521b8aee1532453c5630a95223e2b48b5c90a712fc04a83cb114e14bc8de921900ce01942a5854f0ac6064c1c7888f01aa38b4429488f81aa223a90cc5770a9546f62ba854a914f46f4453521781da1332900c68f0c6d28fe9008a3e943b168c50e521587da0dd2909c33f06bd46c634c858881cf46c45c1402b8056039a908c3ed0e05105e8028416a41f0a9c7df520d8ace2d62905d003170d48260d48fbca40f1af48f886dea40b400c5c852038d920fcc38052019f7e28e28ffc21b01dd47f613f8608a3f7087c0ed40e781ce13328fcc1b3028607728bcd1790c6d47de22385dea3370bdc8cd518f8482463a8fac6171d4547ce2b58ae2a3e3159c5ae51ef83fe049c0de51ed827218dc2db869706be09142f151e98a0e19aa4afc56712bd237e1f68700882f237c20b91a123d147ae2e391dea3d30a9c25891b316762ddc290858323cf168c5ae51e58b7218442eb51e38a42151a8eed1dd169d47862058392a3bf1b4430251dd8c9a2d228edc9ed07e627828ecc64b0caa2bca8ebc64b0caa2e2a5a5c64b0caa2d2a46fd1cf11bd47561958688a3a7168c87c51cf8a0e334e19586868faf334c3eb518d8b462d6a46fc32b082e133422385df082e405c15384b1231a237c7df91cf166d237e59d896d16ee2e4446f8b5ca39f2dcc4b48b8716b2237e29088dea38f04e40e6514f820a3c8a88dc51f11bd409e7df8aa0a02f1c1c34650038d66405a71ec70b115f0cbc34647f38a0e446a20bc4170fe521c68a781a4884b1acc813441781660fac25f84c1012a06dc158900303b6165c0998125041a1abc71e90e307da10944578837236a0b7c185841710e122be01c906500b20b7a3f9c7f3115d471623085f2a33f114c7354af195e22bda8c7c2370bc522be2cb85370d5e1aac35083dd21c61be445791c49feb159c7ec48df82723fd2457c2b1055e0a9c8e784c1012a12c446f8b3b233e471c01c8ff3115d237e8e784bf09820254258918f2366471c01c8ff311bd463e1ee88d9007202c44b6918f027203bc205908b14f5474609c908aa39f1c1c25f809509820f748de84b1239200e482b91c7081647347df8b371fbb2d6453b8fdd170d473659d8b5d17223f7453d51cb827215128e4c0d500d2018c2548882a38b165c15885370d560a9c51684c109623efc8e28a29238f09a42f151c5812a20be01c806300d212a441751c38d2e0d728e0c6950a8546fe4bf813916a546f605584eaa377193475251b983ee03ba8dbc32f2235463e59d896d0272463c8dac24506c146ce7df8ff3170946c68628b8ea35f0a9c258918ca35b3efc31b8b3712d21a5c8d5c13906b946a630d8b80a34f177c8d2c5b70c6d468e09c8360905f035441751a184c217928cfcfbf1fe62d128cec2610bc5430630f90c0a3370c0c3425199864e0f8c7795197824205828cac5630a91464e0fb8226a3230cac34647f38fe613aa8c7c32905bd1fce25f8097015602540d487f3114d46365148fbf1459229e15781b901dd1fce41b87f31fa2229a8c5ca111f7e28528c4c545230f1a641ae5185860619aa86dc0ff21b544ae10381729dff07a477f407581fe01d20a0c04b028137f63098dfc9abb04046ae4f218d8a44aa686c0ff1e41340e6868d02a07b041481e506980be41a28c1c0fb0429414e07f90529f5f13fc7d74fa18a163e8289ac0452269450e02f91429973123c65c50d583de435282ec61320b93dae07c8f6aa0cb0bec8324f07823a3c1a2c5c5270b15400e1ef9002a30318ec3464f8b81f23e2a8bfc2ed05513c2e0818f0a9db7040476d44bb89ee12ea712c0611c494436277910ca093080c824502b840636aa1f4c3e92055450602191408dcf0efc373517d8c2240c2828c30720a145ee1048f1e8fbf01743ef5159868e))) (q (q (ReplayFast.packedGroup 6 0x49bc909891e922f12c448b8920923b1aa484f4917922e24744c6c4551f7e137415e9148914b0f7c8b8489d865e02b4452898d113a47dc26389cf233a49d458a81a901363f4244ec0ad114a263425890cd02723f7425889b113ae026c44e84dd089e2bac2538b650ac63a5a4ebcb1d164e297c359834d0da6494426389c3888a434a4d8c9b113ae11542a3851f1385433636c8139037e433489b809b09ba115491b5137a24e2c72866c1391362275c22a85490ace270a4c6c4b1131a433454e48a5865e3f7405688a5226e47dc93584c6a4e7484c4ed526b8a0e49bc935927301363f440d4919d24eb1bc48b75273896249c69098b12a4df4474936c609050e1a1a935c4b1242604e41b089cd048a447289bc8a5065e02b489b926b027212c49368b1b013646bc7e881a90b2e11142639251170d2c6e2589213224e2c849258b1aa4db1bc4383916f03523f4404d8b18a4d704e493584b1235e2764909924b13a949ae38389d2a26f44dc09c912724d2026c7e881a90b2e14749068544a4d304e41b0824b16214956751836106ba175492a5137935a04e41ae913724a9229605688a5130e4336503809b0bbe179486682452137426c34352138b7a195431851afa4a63ac28b3c7070d05093e1278fbe9c7b191c80048ed8c8e1812452c4b11c7a28a4503824f88aa3ac417784dd2292026c04c822d049e411a41ec83d108e23b473a809522ce0f7c0db81db01da03ac2618e570b2e077419c823f0d4e05d40c582211149462e2cb86a10df122961ca840c865f02b441e88a5065e462c59d82a7096246bc38592131f7e253a8d7c2a709623efc4768095129e2a848b383df036e076c076820d082a0fb419c518b865e02b441e88a5054e462c8d78e75054e3f742589268a31712c405682a7107a2294197918aa35f26f458291af168549a67df91690c6a2d043238608a42706dc86386a10b2d297e4d88a5f0496484a918c50701dd28fe1ec834d07fe0f424eec6d522c50cbe056883d114a23b473a82a71fba12c493489dd065e28fc4be8b27173a0f7c0db81dd08aa165c099851d0a8d28fe7df86370c6a25dc2db85bd0c8e06dc51f8b98865f02b441e88a5065d3ca60998fe4865f0cbc7f54a3f8c1e1a9c2cb49dd815a3ca4934883d114a0a9c7ee84b1147e48c44ee52698e0e494426380372337466c15a49dd93ba2c9c8d78b9ca4a31c1c8ce52319cea0a9c258923d20060f14918523d9f7e2e1a918c4b11f7e3f742cb86a70d56111491884c70a0e183a51fca3f153a3efc31a8637247a191c2db91dea35f092c8cbc09b05893ca6056883d114a46bc09c8fe5065f0a9c258832e9c7b3efc514483d806600d441e4a9d931a28d4505845501361372452c84723ee131c8c78e56815b0f7480180ac863f0c7c71e840c85a30cfc92240ada4a22cec16880ad24a225341689251232e38f45078b3f114a1af436f8f29153922961ee80ad0ce212c492c83dd114a0cf41a6835b048a0b5c18588a988260fcc53148a587ba0adc1e783ed0826105445288a9235a2cdc74d820f04220b8c75885010f0d499e19582d6a4cb0914931c30b05ad27a68458a7e8db738b44f389e90c261b6a930c13924bf47c47f2525d84fe182a928c3dd232e4964928431f81b203b418f84c705b6008c05b525b848a179292cc32b1f0127ce32a89f2a4a3465c16880ad096249445c1896d162a28b48c3c4550272461a92ac6990a8d49461ee9255170e494458c5255a4aa495e89f8feaa4ab0f7492a813906c20d74122833d05ba398404b81a91fa149565148a0724a3115426e925120b1494e3238682a4a3091404b82dca49f0cac12282d6a49b1954758524b9eae491e2b19188a33b141c3415197a32e491c8ce82a7216a2cec25891691671491e3839190a33b46749238b90a4930fb42095247a33a481a922c24506b546768cb82a7096218dc2db919ca48714dc0dd8596a48312c47df4a83a1162a0a4aec56712b948fe385868ca47b28d48b48a32a30f461c2a35197854e12c48cb8b371f7e2cea8cbc3dd2006465a918cb8122d22e0a8cbd197054e0b4405684b124623efc91c832f12fa2c9c5b7813908aa147c2a352399f7e48e409c8fe5164e48ee22a8548a4733fac4be5231a32e0b4405684b1054e48c41978b86a46f2e745b2911b12e948c64b48b8702723f92911c34d2089465e25882a719a6191c31a8a2c9fbb10fc28184c6865f159c5ae8fbf16b102b61ee81b70b2e45bc29b84450562131c72b80ad029a0772168c3dd082e45c400dc2d100360cbc07584cd088e46727c0c26105ad392e0de8f8085a30f74801841700360cbc78f82d1141e2cec5988b37167e298c59585bb0d7a1fce19f85270d35161e1e981a90b0d0b4620b83dd065e006c27580971e3e400c1688e4b0fe608041ea833d232e14847ee85bb0d36473635e86c914fd465e4b18b5522362dea3f9c3dd07a606a43f986bd0dbe3f4489fc56712b5392e20b83dd1c963c7e1a6840b079d392e1ee900323990b4600d83dd2006105c16883ed146228847258a1885a30f7480182d1079e0d344f78a3113ca288450c86bd07e6488a197c3dd082e006c168832f07a60f541a68f1f081a0c7c343432f80360cbc0de4e4b8b463a6a3f9cfd112e10cbe01a923085a30f74385832f05ae0b6c3f982d1099a1a8c01a8e61079e) (ReplayFast.packedGroup 6 0x2a7c3eb832514ce2cec19785e5048a44dc37885e5037e1a3476e84eaa197106486582c6a26f12c41ad8697067a18dc31882a70c8e434e1e7868707da3a62533c325141d1f5e19280ad0962299c3eb50cb838e0d82533ca67219526ee4dc924d1375299e38390d3137a2d0c1258f191606299a869c707235e2cda865c707142a46bc5084ff99e32299a7a6c33508513c163858f4c8faf02b41978325141e2cec3eb89b70ac606fc7828b470496421c82c849715062b42782c5630d7a1b747f6897b966e188456347d79fd62cfa204cf050d190c967fc83250fae25ec20447a98f521a324bdc0ad217a2a044b6895b1252147c19f90a7216a25aa204c0ad065e0c9485e8095248610243eb897b1fd615ac49e497b896225f490990b512f542f61ef81b70b2e1aac3578e670bc5102620485df0bca0f7c0db909b8d5a399a68dcd1b0dc938f61a688058daa0e523ebcff9027202b41978e3d012a490c19281bf08121f5c8458a81100a293c2b28a6a900b2a0474b8a6a8faf12c45c88ae72116484c53f8b8d0af6447440286f11caa1f5a7fcc325096228b490990b514553f062a2869924b60d7a71ece3d02720254056832f24860c940df84091fca3ca62b3856b15a538f604a80ad065e490c19281bf0812130441b89fb0ad642e430d8a2b223a099c7fc47d78d1a0a543eb440989d6177c38e86ad095201a42044a8389d61c742574805869a1ad4402491f8b8e1b5492e48058b8e447436a8e670b261ac2204c6b509d6177c2f286ab0d4a015c11d432595060c9419780ad0812201448f83df2409247e490891312fa092c383918109d60c2c04b82c6900b2e744ba83df200510265418325065e02b42588f291c7a102239aca7f163a274a204c4b1123e3f0412591af097e025425886f10e0e20147df8eb1054e191c93a8f19037224b41a683cf08121a1c39a84ea9f8324543838eb10caa457c488491f92461c1c758865522be247a794c96907be482a541c325065e12fc0568a831e513d3619a91809e5325b41ef81b7114a165c35783d106020ad401480a921760764099925e95070c9419780ad097e12c454192571c7b483c4524a8392d206dc45285970d5e48341ef83d106020ad401480a921763ca40ec499787be06dc8c5483b82161a1a054c0a923f50c9619780ad10760c949308e3d02722a0c7a2908b132d3d1612591a29c7b2e44540c707160523ce73a9162864b02b4197883b096238f44798325027212c48458a852426492c540432589620c94479cfbf054e46bc93a81a91fa2025c2754325827212fc04a8f451e9a426c1ec8a3f07fe400c0d481b911e607241928fc0a1372c0c55b4f4d9e8a0d342588f4d02720d841ae86970c6e0a9c15e82b91fa2104c0d4905787da0f5a7a6cb0313b13d163838b869c7b0cbc41d813924aa0cbc44e883a964f04e4582d08b14ed227609c920d1fc920ee41d8a2c8dc315ac370483b913a2c1459384b11c7a12fc04a883b13ce27c436483d90c1a1a84351859703720c9434286470c6a3bc681b87009c7b46bc4f3925324052c163838b0496cb0cdc7a24b05946227945668e2c913b22745824b27896246ba58dc3a522c52c1625891af14512c0e369892a959b159c50c49798caa28aa495c3ab0dc9227692184bf098202542588a291f7e3ac415392750b261bc41a682a7079e102478f86ed106e195482b8a2b0daa1ac42e78039014a13aa366c6cd1de11afe3238630865f0cbc452889d0d7e24644a98fdd0962484c4a8892b129e47dc263850724dd24ae2588953242625447ee8eb10c8e1824137900104fe24c44bc89268d7f22747ee80ad096224ac4de8b0501362c0c8fb84c70a0e49bc8b38b4916a21afc26e86df16023a8c24b8acc960702b444e892b137a2c1404d8a151fba12c45a1824b058e13741858451159a2c0480b8b5096031af436f8ac98ac6129a495c89d1fba12c449591f7098e141c93789f9a4262ce2495c89d015a24aa05ec057017924ae2588fdd125627e45648b011c7a3ac2580c3d9084a2d1a564c4b124262b24580824b1d62191c581809b21352c0e7ee8b031612477c92890ca96033f745a38b4115421acc92884c7088a111c91191df219a2992564c4b113722c9c4df49f994222c9c50b492b92561af490989f912bf2c0404d84dd12be1b7c36e8563092e129c5644b0196022c0c1258eb106b6191c19f860904fe296a4fcd213137226ec75886470c12275c800899c93af09bc13f899312f30cfc736495f8496251e75882c70c8e251618586869257281450885bb1d62191c32a8a13217a245e4fc86870c120a3c254489d865e229444e891712d924961258455124a25f42ed86950b72150c4bc85631ead24962ed869512be150a48bc32f114a22747ee891723ee131c283926f0962484c4b54917815a0cbc452889d122e12c44eb891709622d944959033124a26344bb921322b625ca492c945163624942dd824b0a7e24d619f8f4c92573f742588947131a24d44bb92130d6649444b984c70da2111422392230c0a24ac866c6472405251e7ee84b1129625149288eb12426131c3238947088e477a5b2c4b1121e2454593c707235d275e452895d13ad2c761258f1892bb2c744c6895d1fd52c764a28a5f8496449c7f5854120b1275e452890c922f3f7425889091242245c8fb84c70a0e)) (q (ReplayFast.packedGroup 6 0x2ec0df9271131a1362370d2131412262a0e6c0ad003618ec31c8e65039a2ddc2908b91162a2e0c22a86e10a862b2457141cd896202b4732801b0dee18f431c863b0992141c265803701da0ad44ae80eb0de607344a49033130a274c4c68b18930b16ec35e89850a4226e44c689bb8d360cfc52e49b98b7636f44ca4985961e26344e34949806e0ad422384451cca2614911840d079e105e3548604839b105c5c3401b8036252438386b3039a435c4b64949803602b47328b910d7a252436f49afa0220d6a00dc01b039a02b44d789b1a3ee494426649af8e0e1acc25890d7235e25a24ced2131701264e2298542803702b400d8e6523ee1334283926f130b12c44ba8521242646342c1498383520a9c1ea4975a4262dd2489c6550d8a1bfa488c5830a7b168c5ac435984fe277200dc01b039a02b425889130a7a14841ac8b870b763ac47df82a70b063ef44b886fb03520f7c488869a86b3148435e89730b7649541ac8fea92e748347f5453d9cca12c429e89c9170e092c75886470caa2dfc78c860904fe29d229ec6bd16e616ec92a8feb0a7a0d6634d854106b24162489ca211462148435e891b14520f7c2dd86370d360a9c19e891292bf092c714495d9452261c4c68a06929f0cf41e744179fd62c042b58ade803702b400d91cf0991006e00d8417128f0cac85841cd815a07344a3894f23ee132c266850722ce28b45c88139037e3f942b18a8323e5254607680370569253e0e680ad128e253c09c8b83224e273a4a7c4b1144a148450e8582928f06fc056801b0996111c2ef83dd039a481425880ad039a06fc00d84c90a0e46dc4a383dd099600d407680eb01760a9c73286d9170648e44a4cb0123e5251e5128a0b146a148422a85471f7a071426e4931866a405a48cc1a907a507360568e65096224640e691f7099a141c928926f1243484c5c641cd923206fc490801b039a02b409c84b1126246bc73284b1170e494426684472426251c32391c30c61251e8ef8b80926304e43788707170e3efc15389d304960d7c19e83d503523ef45bd49278496421a48cc1cd027202b425892551232191c28384cd088a47dc01a81bf164e18d4153892524261bd49118b80923302b473281cd027224840df801b24aa12c448c926f1f82158c2b5921315062b8248cc4b112321a0a492c34d07aa3c7c0de49198de22c9c1a68919054e0f540d48fbd16e5248605684c9099603b42838037006a248415a90010a0e03ac07681bf1035248605684cb006a132428380eb01da07340df83dd236e02ec15384b123da24660df91ac922f1a7434f8604922748241ea4911867a0f52485d1f7233a13320e6c0ad1cca12c40e68fbf1d62191c127890f0d061bc4485490f8d521ab4302490b854e0f540d48fbd144122767df82a710373fbc05dc1bd017507360568e65096207348fb84cd0a0e49bc127d2131455073651185210b06168c50d40bb9c960f4a056c0bb16760734056863d0c76299c05d824f0c72253c2588eb1103619544a8481b8c72253c31e890b049612c475886471e3224c449347318aba33e2127c24f039a02b405d86390dde12c4398889d0496206c31d8b09049618ec3778b031e32296a44ec63b1fba18e431e86f7096226fc7df8eb113760a9c32391df0c1224c4356826f13260f3c19f86c924291cc65a3921322be2d02127c1cd017602b431d86390c7a093c398481b8136251a127c24f1fba12c435e86dd0c26257a398c63d0c7218ec1278fdd09623ac44dd86470c12275c4c4899c849f3f7425889b90d7a484c4af41cd815a18f431d8a67017626145028919013618e45088a150c7628147ee84b11d62191c32a84dd1426114448b40bb815a18ec31c863d0962299c05d81cd12ea248448989251291073631d86390c7a2e0c54e8139224e04e44d840bb89621cc440d898d015a18e431e863b14ce02ec12787310dde12c49098973039a457c4bb41cd8962257205dc81b049e1cc4056863d0c76299c05d881f0dee026c09c924309623f440d484db039a165c8b781e3020611141538e75108e131c8b482c3058a0584276911319c9206e056863d0c76299c40d863b1285206e1278731015a18ec31c92688e63093c40d889d121e12c426cc4551d623efc32c914909ba1364126904701f21cc2487c81b113a461c127489d815a18f431d89ac903702b431e863b14ce093c40d8639121e04e444e924b13b1206e40f863d0962260c4d7881b2426244240dc4550c7a12c409c84dd013211547588fbf0cb2195440d91490a8e092482385230a4a3bea1d3c34d20660ffc36983a71cea0e424d7c63b0c7a49344d749838c7218f490989d4849f02b431c84b1049e28a44c689829f973ac43238989866a1a1a4c1c63b140d24262bc902c849f02b431e863b14ce02b431e84b10c7218ec4848989049e260a533c83d22e52826504898d146524c631d8fdd23f91f5e2b486de865f08347e54325a1162a12056c0ad064a1f5c19790bd12990cbe3eb832509620cbc383899712a646bc4a7432f89620cbc19287d714ce24c44a98aa30e16265a498c931114a265c153870b204d24c6782893094cf02b419287d7065e12fc04a894d07be06dc45285970d5e0f441f68301056a00a405480ef0816104c1858a67226f191c3434a678e02480c35e8a688faf1f5c35a860d064a) (ReplayFast.packedGroup 6 0x251405686bf006600dc26680ed01d6082c1ee82b1128e02ea105c0ad0d7e006c4a2820b0c7620ec44e84b106a60f7c01b84cd0a0e03ac0768e6509d6279c35386ab0f9a093a504ce75079d279e1ef83530962153c0e9920f07a9227644e8a28924b06a419c47cd8c1e0a0473a87cc85031aac3538280913b18ec4fc483b815a1afc01b84cd0a0e03ac07680330036251410584b109b2227451446bf803602b431d802b012a1afc9168e2b22ca006c04a80ad005618ec35f922d1c560f7410588531076152c2a785630db646f4504483b8c760254015922d1c560f7450e854b0a9e158c36d8e2d13cd1b6e1a6892502420f5235fc01b041602b431d802b012a20ec25e8a671452299471591b30ac616ec25e86db1fc60f7c31d802b1cca025425884eb0a9e05240e98039088e1afc20bc4171445299e1ef863b005602541a68a2314b638ac532c0af09d5296e27581d30a9d288e1ea83d1114f0c0415a44bd87be251431d802b23ee262c45384eb099a0d3405784bc914f0f7c31d91f7131613ac26683d5015e06cc72b483b8036251410580ad0056025425884d914523ac47df8647054e229c41d86af0a62288c71584cd244203b407590dc907720ec00d4a09a172188471689e0914f12c400d8945041602b426c8a291f7e0a9c7588647114e14cc7f78924841702b400d820b128a132c22283d90e16153c2a58193031a3f9a4a2c6b70c761832488c6a907a1082e05685871222006c056820b128a296c2588e651411296e2588eb11f7e191c15389f307be296a504c5bb0d7a484c5578a6514122a3a532c4a90c62191c304828f0d0d220e35785331446220c7304945928a24ca50dc699063d25162588fbf054e3ac4323801b1fd6158c4a283ed1446152a488c01b1222286c5564a1194220f4a50dc63b12631af45244911815a082c00d863b143624444298946922302b41058a1b003624c42588b73122227ca498c6bd07be18ec4c591f7099a24c42838a5b8d5e434a524cffb126128d67158930943718ec4b484d9244e286a4c5d1f7242e262a140c2810c1d285605d8a11854e18da105c0ad0416161e265844513e6006a105c20b015a12c4758864719a6161a493c3ed07a5161e0df8e650b0e249a41dc63b09d6153c02a883b0169249e31d899f124e188450a8a8e8b0f1af42588eb10c8e16ec31b82a7037e399450889451fde0fb437e8586944b1bc43444a238d5e14c4299921f07ad27ce2a5854f0ac604cc4f94a118c761b743108a1515b5082e0568e65041613242658a23037e03ac076803507ba02ec50882a70c7a12c48d34a23841606fc509c4cb006e132407682b5006a141c075881a841706fc732801b0c76284c1058a1d1421122e24e8497091637fa488c51d1221287631d8a1b87ba496250ac4eb0e3a12a2509c1bf1cca1364508cb010d7a2b7c36f895d8ad22d6226cc63b09b247dc37884eb099a03b406d80eb131602d400f80ba815b257400d80ad09623f2c508431f863e0d7a508c6b70c1a18e45c34a0b8266072a504c6210db902b64ae80ad09622816899892093f3172c12b85e293e734cc36f49f18b9609642f140ad803602b44ae8a3113e2274c125852f136127c64ae8b8693bb0ea41ac49b1863e0d824bdc09b03960c7e099854e815b257405684bf003614bc2cb81b9012a12c4472831f170d229e4538fea863f0cc489b8eb0815b18f400d83dd0a5e490c44b84b1063e25744bd8ab70b7618dc75882a70caa493c55c80ad1492153c19f90aa92f70f74258897b170e29fc7df8f1907e60a9c1229263082525ee35b852f09620d344bd82a7124202b61a683dd0a5e1adc36a92230d62131c2e780db015a395a4bdcfbf22d218dc5cc85b7208525764ae801a92f3040488946cda1161b34716495d8d7a14bc498c8a70dbd1b3609985630a990c7e518801b112e14bc2cb81b912621b344f88fdd07ba18f42588eb11f7e191c4f982a7063e243c1e746cd8d7a18f47ee83dd037212c451489e507e61b347588fbf1456191c153895d063e253a498c34d0c7a006c35b83dd2486225c2978095096220dc5148eb11f7e25e415386d524461ac426385cf01b600e4056d16d05ba14bc02c854e8037006c0568b3a8f4f18e48fb41cd86163bd2056c0ad0f4e073431d89b1039a1e9c4bd863b126125ee0e687a70e0e006c056915f0c7649442668445088e2724258897b0c8e3ac45508b4114ca0fcc83b497b8c76459a0e6c0ad12f607324ebc63922cd073605684c901da1e9c07584cb088a111c4e4840d006e073415a92510dee0f3c35489d58e0e45720e6c70703992726359834d0da61ac24c5d18f056926163858e9c92f71324283898892bb0dd41378608929318f48db4945928a104a3d3c7a72266006c25889f88f9b10341e747a7803602b43d387cd167d242e1a683d68f9b12c4732890b0f9912f604a80ed01d612f401c840d06aa0f3a485ceb10c8e3fac751856312f61a1c304828f09591f366fe8b388f4f006c59b46e1a41e0f3a26cc6391215073631e92348037006c31e80ad0c76132407684cb006e0ad4011863904da10cc2838e65039a28b45c18b1508aa273c1258d8b1b0e36246bb85dd090e0bbc81f8faf0f9a1e9a0e6c0ad003618ec26584470992141c73281cd23be18f40768037056a18e401a80eb0dee12c4370899d1312)))) (q (q (q (ReplayFast.packedGroup 6 0x9fc2e38606923324642c249bd8966484a3ebc6c10fad262631c9002923306a41e844cb899624641278b7a924b480c5384919924a24645bc495387fe2c6a48cc6bd1186231c751861716ea171c2f0826704ae28d2265c919124a132c4a983df1312192c11d8b0b1087168c421423b8c9612cc71b823b0c620a9c1f6869507a606a471a498b9532480c52e4989962e12cc44e8b5e92a718fc27483df12a2074c49849518bbe426c2f249318c7e44f2493c4b31fe60a9c4b683ce923324945c78b77124e2e441ef8b5d0b461b1c293891915620e9c53d833f0e061a6c1f685b721fe1bfc2c28b890c8e06a436886071cea0f4a48ccb5d0d8e168c87c8703123229ea493cfeb13e6158c35585510bc204cc8da492587be249431c900312622dea492c4cb1ce60f7c4938639200624942598b190d7a18e452449258c72400c4928a04928f182c303850b08e1249631c8924924f0f7c31c9003172224967fd89f289970f7c04a84cb0a0a41242d8888381d2082419c44cb86ae132a073c98301ce132c2c38882914b1ad431f90d691070f7c2588b3d1106229248cc3ed082d22963258b31012a12c42648aff01da18c411d869507da249471a4883967a18fc85990b51671169615389268997161c44b80e70b4a132c1ef84b1114a0cfc4a9833f0c7e220c92285e2914b29f448c8a70899740cc45284c912a2132a441c6ab1105229631f898b2065169644b83df096216944528aab1233192c7f9823b0c620a9c1f6869507a606a42c448a58962225c2d283df128e26247f9823b054e0fb448c88a4931312c420b896d87da08ea4a3c6b50e1a251c37c833f0c7e254e1ae84cb026611142a749478d6a12c438686f90c7e132c22289f31242488c53f45a58d6a23845bc8ab324262e2c2e3894714fa0cfc36483f321f20ddc90185a508260d7420a85a3022e19646d34947869a1b543588b5f0a3a3f0a20bc6d3069a0f7c1e78e75082d1cee325873a914b0fcc538858b14d51b6e31f90b4849f15dc36d423b8c9618c4347870081cf039c2c3823b049e22944e7896d1e8a2e0a452cb4f137a254c5a1824b114a3fe41d390c516a1229655184478622432a162c35f058a025c6bc40e78b0e08ec4e78b830496039c5c888a51312111422389c9103522964e7824b0962251c5c788a522fa2e22452c6d1036e229425f85971cea461435586069313132c41e88a492930fb489144a7862219fa11dc9490b0e2624127809509622cec5c789cf12da04e411d8fdd162a026c26d851115c6129c2b185450a3e2d7211dc1390c7e490c4f38b910c7e236435a908b14f60d3436984eb0bbe179402b86ab0475279e09c91f11f81275e122899d8b8e17824c4c9491307229441e897b8c7e42f2479d03307fe23ca127c24f129214bc90c8b90849f093c4a449758c7e27e24a4c4b1128f2ddc5ae889d8a4e3f0a447c88f0c3a188c575488f9736188457b48838a9e18fc35685cb088e288c266812101d6296c0de485380aa02d241dc63f0bbd1b8612282c68b0f161c0568a2c8b0f082c37084c90a0e02b441d863d0b0e459c5c8483b84161b8426580ad0f4e161c2658445088e2e444e78b8313921fca40dcf1914f51fce58e8a7a8b0f1b8410585868dc302b400d820b0dc22e447328feb111e2c0457146db82a21542192c5772059082e00d86b70db61c1c3f98325112e02b429785970352082a192c6db003618ec80184bf0aee18ec3838f5706491b6e05686db14591fce31e8fda8db702b400d8b91049f14bc4f9420b962a25b44bd89ce815b1b6c00d80ad0dc2132426584450a0e275c2238e6523be2724258899d049e16ec4ba820b0d9249343f98b5a8dc318ec92884cd088a486236dc01b015a14bc90c4417875a458a192c7a91fdd082e9098a78815b082c51880ad064a132c222801b22ca02b419284c90a0e105c4a483dd099600d407580ed041612c405d82a7247a02b419284c90a0e105c4a480eb099600d407683dd0c7a111c222801b0962178c122854f0266430c50a4417815a0c9400d8417099611148b246bf851e182225ec24b063d105e05683250416132c01a84c901d606f401b84470a0e39942588a1307b2105c4904325841628c41929005064a0f7c00d89450c76082c056802b012a12c425e86af0a62133407680eb14ca38ac36d86bf081a1b8235fc531099a141c357851d07be399425882810d7e260c7df46db8d5e147410586db22662e1a36dc0ad041618ec25886db13160f540d486bf8b12206a25ec83b097a1cd45c344bd897a0d4c35f483b87be1adc258834d14ce1afc2e786db1f7e0a9c93983d5049606a418f91b11037484c5bf46dba4262e622e7c6d50b9e1ac235fc3df0c76262c2a784eb03a60f52192c01b0c76082c05683250d7e0f7442988830a9e04cc36d89e88d7f25142588eb11f7e191c153881b0a6214cc35f84cc903712c475886471036251431d80950a9e13ac02a8ea7016a0364914810b081a1a243788338903712c47df82a71d62191c31d854f0db61bc4275868909b3015408580b4864b02b4105801b0c761364429888307ba153c09986db143a0c923e6c5a316c1136600d8945041602b426c8b86841702b410584c90a0e2624056820b0992141c66980ad0416132c2228035006e1324076801b056a459428386bf81d603b440d420b8036) (ReplayFast.packedGroup 6 0x17240d9883681ab03541198b1911ca05641ef8347124e2e4a06ac0d501ce0f7c44b8a0f0a42056a44bc3df09970d1c265415987be0d1c54181591572442a42cc5050991132e1db8fcc874309942f0426b91ca0f7c1a3863f02b22a0c5bf425b9cce0d8a0d9c63f162a0f7c1a3915907aa08040d985e504b638fc1d080e587be0d1c541803909960394206915882b30564135836881cf0d5c0734847877a3fa235dc6bb0dfd1e9e0db83df0056260c315834d0da6288c44b80210dde1e9c6c5818b0dc9204e377915c8e33192c90146fb87aa407c1e846e18d8a2b5a31bc3110cf908ee0cc8fc881cf0f7c01580e70c6e1b8440983a70e32192c37d823b108e260c2cf88d2908f29c436483bf0e0242741f689108df70f7c06a802b01ce18dc38488a50dc2204c38c864b074e2bfc52e86c9146a1c042cf83ed13060f4c58782a70df616047f94719805618dc38488a507be039c370881322b61c62409cb8f213e1aa436883d117120fb48dd4719908e2e2c69989828dc318e448e88968c6f1b84073802b07be18dc38c88131306167c48988590c96234e37f87050d1e0fb472548598b3e0f7c5598b8b12a243e436886ef125629f2409c3df0e32035442c88d30c9623644c5823b102523661a686d3144600dc50e48d38e322de458b8521118638e242ccaff167a08ec598484796f22c5c4de8b8a8e332d0c31c88970bc60cf4922463781ce18dc4e78ab1171e0c441ef8b430e320a9c16082450bc11c661e983ed14b518de1ef86368dc30f7c31f80e712a118ae31f83df12a1039e01580d507be06a40db80e70e120e9c45286e10e321c240d486fb14e21b241df898916f2192c38083ed2101039e0db81a9005603541ef80e70dc21c64315834d0da61bec5098b75216a1bbc49546fb8a4238d42c285a3161518ae31588c5155629c419f83f324063c6487c90af1cda41dc209865703d225e2315c5211f7a38d42c28a4913161bec315471996622bfc71a852716551b8659d8b770a4238da073c1b700560f7c31f900301ce211c46c864b0e321b84409c92515551b863258a65035202442908fbd0b0a12c42d18aa7240621644ca8ab906221b8238cc34d0c7e29941ef9003108e23640d480910e323ef425888131426234c85a8aae9027204c5bf48d387be284c18886e10b8e234c55c48d9836e06a45bc85210b0a230e2d18b5e8c5718ac6de484787be18fc80181b714ca06a40488b77139e23645588b8f0a422ae4188858909621b8631f84e70bc6025c37040e781ce39ca38cc091036e29944618ab9107500ae015871914611e9e1ef8b27216e036c2d9471981aa1c64015c02b04661e9c0db8949147e260c2cf88471e51136e25884da9e532e445c98a3514fd3c1e20683389293211c55a802b04661e9c5c98b91036e0f7c4c1859f0c9643e4382894914fd1e9e0db83df0c72260c44b86af0b361e9c77dc505098d3a9e2278e6a908f08cc01589830b3e211a74ec3ed1d35211e0db83df1d360fb41e983d10d5e0cf42cd88471d4d260e0db89830b31392e1e982a70c6508ce1198a310466035438cca0f1fea28620adca2d140e056c11d81a9145e18de31c8950846700ac1198b7b0c6e2e442908b190f9a38e231bc0d5167d08ce11986368cff08b438a8783055118de06a8b311fea2d52119c02b04661c622e1c4d30cfd08ce90386371c96148471a81bf1fd6159c7838e35011206fc35e8a6b067e0de41ad835d00be08cc02485c29c9729747258e2c8c6f0d34903852107be3a742598e3503520f5415386370d2e3bea78fc63922393bee1ef8a2300423a9e1ae81331b153a767f58e4b8ace2c2a71bd1e70b09171678c8049067e36f42e285c29c5318e42f24dff8776069a38cc0d51bfe2bfa2e1ce390d3638d40f785c302321c626ffc0d5167612cc1ef823b24262cf48998b388e3306ac3af87189b1707640ee8109017136262908e349b0f12cc8bc4d798d6a171c8214d7790723faa699c59f1225334e13385e496ff177c55cc5cb0b922ae2532c63f14c92d3e19f86c306e9039e82480e696871ab42e58a2296832dec2908b3e963728c44fd856b141d25ee531856b149d00ae31f802b12f60f7c0db8b27163616ca593c0dd11052c6e25f84e2841714cc1054b018122009457b4a1d806614e450e42b3953a0f3a121c02904860acc077483996023ca441c4b15a31e132e2658ab896032cac59f8569158d2a0e048802f144520e6573856516c100ae31f802b015f17242ef402b8c7e138c31f84eb015e023c01589f9157120de41c88371571225e511918f07a920be2de86490c6503561ef889701a914ce28285b2849f182c302827d0cd50356127815101a9132e07282b482b728845038e35145903560ad854f0d562814299853107be2a0c26585e101aa288450c8a2d1462445c517415b89960f7c31c85df0bca1aac35685cb0b92153c733814902b60574048882e81ab035471f4af787a20f4c0498a9c9593024404983d295730f7c54e8039154706cc5114aa18dde178a54ec35306aa00e2541c091011e077253ac2f70569299e13385e094b72e3c4e78d25156129265388e3514b9132e1ef84cb112f14bc8428897036e166c28288830b6528d632586c90dfd287635a83530b961ac250ac2890dc9284e2de865520723a92502c15113e715d42a849e78daa)) (q (ReplayFast.packedGroup 6 0xfb41e8835b03521a642c247a78ac6092c1b081330aa1132e32584ca8c570e8c3858f4c8a67020c205c3a90541006e06a83df036e14cc1e883d50df61a8459381fb0b3218ac0ed801b09c23d5218fc24b13610b16297853281cb0954131839d01c90b0612a826300710a0636a827f0b9a11ac3054243881a086e18483050c1102a606a802b170e03540ac89d3146202a4125834d1e3229fa054c0a901aa05645188b910b760f7c10d8b41126a284c53f8b8d20661b5473a8952843703544e9824b07be06dc51f83d1058a29fa054c0d513a60564518824b17221e9c1ef81bf156a02a45bd831f210e4524509905908a6115c10d82a707aa06a47de84b111ca138c31d8b92815303544e981591462092c5c887a70152452458c424187763fa210dc24b20263884160862701ee027c39687d0815b1abc29940a981aa05641ef8a83036e0f441ea82a7144600a41208e7507da399c05480ad0816090c25f859b22ea167c7288509084a0a0432a8e8916d902b61ef8a83036e035437d821b110616644cb80ad0e19206e31d84ea858b0fb40db86c9067e0f7c1628703054e167c8b747a781aa2cfa39dc973166d1b9e7ec8a6c8b8b184c818457f9dfa1452265c61d082f421c33e82b908490ece1718d8c874f092c82c854106c10c7e5c88b7b13a624ac58c423388aa114c560420b88aa114c55f40d5863e00ac11980d50dce2cda06ac23307be0e9c0db841701aa082a1d3c31f005608cc1d38a7717062dcc29083b314520cfc853915b17010ece18f802b16e608cc38483df068e0ecc06a8b5906ca073c810922e882f00ac18f83df114a2e1411983a714ee2e0c364864b07be06dc3d386af11be0f42119c31f0056105c11988970afe2dca119c31f0056105c5888b83119e23340df8a7704662cdc39d8b73099628a45ac833f06ba149c36785c48e770c7c0158a770466260c59b4233863e00ac20b8b1113962ab45c188cf119a0f7c0df873b16e612cc77a85211b1206a41198a29067e3c641ae82b92402171239dc417112d15fe18f802b106e2d6220bc02b063e0f7c4528b8517062d642bf841707da1cea2bfc31f005629dc55683df114a2e1438c8b82863f0c7c4e78e85145a092c2bf83a71035082e38486b30056431c10586448aff0c7c4e78e85145a092c2bf8b771e3229ec5ae8837882e0fb4917457f912e0c7c0db8ab1139e3a14516824b07be22945c783110f4e1abc1ea82a705810ff61a68a0922c50c7e41b85bb124e0e9c1fe857f1292262c4e08a6b14322c2c12586c9067e12cc34d898d0a3a0c7c595498b8b761b1c29385a31c7226ec503457f87fa0f7c49387090d6600ac1a383b301aa0d940e790c708620cd432243fd906e249c1d383df1d0a22944a481bf081e16ec1fe8a6b14322d7c364833f0c9628d434d857f1d610ff636385270b4648bc34d898b0dfe16141a1833f0cb20ff24a4c5bb1442271c5aa8a7104961b1c19f869b1292147c5984927906e0f7c74289d1148a0d34369841707da284c52d922f13822864585824b124e452482c8b5f165611447478ad294b728844e38b0f15722dd412591491eae4164598857314b5291674288370b762b5c52289c71382474c4ca4a45906e3a144e885bb15ae29141258a651e3229748a28a6a948b2bfc51049d19d0a20dc1ef89d1082e0fb45224aa38ae627ea524c3df00662a8a522c3df114a291455c922f16be34944e04a45955648bc55349d1914a291452489d10e322652524ca4914ca192c901884314d52bfe4f291d3143129165558aa7156629142d18a3495af2aac55389ef07d2291255ccb550e762de2532ca21163a29c252dcb0f08a22b6a524ca7d163a28ba50ecb1d14c5262e4f28a35145d20de0db86b300560f7c41b870901aa431c10585330c8a1aac3578e7915060f441ea8a23080610041538e75005203bc25f91750a1a1424912898a906f06dc1ef8533112e1aac35788a515060f441ea8a231cce0a9c73a8301015220dc7838243097e45d428685090502262e8eb8424906f06dc1ef85330d5e0f541538a83110620da4c1c52f11a5252619f89830a3a0c7a105c3df036e14cc35783d108061acc38490c7041622948ba89490b65260e19f8f2c92f3167c381495186aa288a373c6e70d4e234a4a4c22101b642da495c4b3131924961f68d2492230edc37448e589620c44163809709c923661e086e891a7054490d48a58c76400a44bc1b707be14cc35386af14460f540108e751b1618ac59385b30df6036c1d680b9072a05d40ed483da0e6288a41bd2410b3118ae0db883d0b3114ce0db83df1fe2166c5938532843706dc1ef8a830df6086c441862a8f4f06dc1ef859b1fe212fc59385b28c57166427081da89970f7c1a3815d205d10962dd863285b301a416c43e9867e149c796425b9f3211e2119c3471cce0edc72c40d5868e0ecc12d402b81aa06dc315823301aa0f7c0db8983164e00ac3d386fb0d5e09ae299859a8057260c01583df084a1c240db8b270b66038407680db0a0a0ce485b859b083e1a9c372423387be03540db83471cce053c1b441b384ca0ed472c415b8d7a38bc36f40d581aa1b641198159868e039e1da83e881ab039c06a8a2d1d0a2e4206ac0e707be035451084cb16f5035607380d514ca0564135823282b318fc45283df0e1225442ef80910b96) (ReplayFast.packedGroup 6 0x389c15049298dd6246e0cb82a4921b1fdc4b58985121a47d44b7490d8c7237f44b447f7930a1714499915b12e21fdc31e83350c7224344b4891b054a0a7413f8929010624f47b490908fef24cc4c285c512de456c3fb899d12d11fde4b8861d1d4625c22e2c933048a3d5c4b485c512d6456c4b886bd0fee3fdc4b747f78b8a25ac8ad89710d7a1bdc37787f7239218f419a890d0dba188449e891b1eaa10a248dc3a3075e24a458e891a9eab0cd47f481fb0d0e2cc43308feb01de158c08684ad0c020a8a2e2d17d12de3df42e289711eaa2a047b5891a9efb0ef46fe89709eaf1bdc377864104ae099448d8f57067e24a41d183ff206629d42144f5784ca491448d4f558dee132c84e86eb0d5206341b24407843a101c2134d8384de0a724c2c9331eaa24347ab898512de360c4b88ea323ea18744b5911d12d1360e8ad83bd213a25ac35486a51cc6178c48d8969049618446c14f698c2a18844b5915b12e13d5e1228f5712d61b147be896f0e160cd47b489711bfa25a434282650c8e246c38083ed06b60f6419f8429074624a27b4c33507b23da27becf5712d609148fa89711efa45f44b44f7d848a099448d91071ed73c644944f57a2b625c4751898512de187485a8968929b44fc4a64ef3866a1c2c7794f5587c60c9c7ab89691ed23d544b84f69a2b60ef4384896b08520fb48dd868d12dd3d56751861d1ea93d5e19383e304c20b5c7a689711d46178c2e3896b0c2e3d5691f896e9e9b456c1de91071c4e0a721cdc39b1d25370e2dd8dc30bb1183631e860c9e8717c42f58de29e7f0b948aa43979f060e5c8bf4f3b820a3d0a754c05b1d512a0e01e8119038203ec0d68a8300dd3cb626890709e5307cc2aa89ce9e0f13f48704ef989e2155c8704eed89ee10ec2314ed383d2460a747c12720553a1605b8023098d1d0e01e87429cf307cc7b44e73886a11fc2a084589b93367c1b88dc89c9703f40374e3f8f4a396c0b44e37848a0a7a71ac0fb04263bac0374df18ac612ba6ebc03f20de3e926e1c425048a0a9c16b4db58c1a45ea6d4c30320ea439a6c6c22b1df244e26aec0431ab93626174903c89970f842654d758c8246826b4c63f0bc503de07b913493e319044f84a0387b6280a699c05d1da5343624a804100dd1f7668684891cb61f7400a80051e7d3426044906c865b0cb418e80ee9a07098488e4cbb87ce40a25c7c17306960d925c4c2fd20c51ea63d4868294cf1b5487685c70502299c4a94b7f81d203ac3354b77812202542cd44a3894632ea1ccc39305120e625a1c16f07292cc619186630d0d2c9e31c898496030f7c048809301ba037c7bf8b00962b18e48d0801a9623171c57fc6d504fe251a05cc10701712b5e0cb81de959b1bc43464ac18c72334a55cc38f050e178c35686a507252ac643b861b10cd2a0e3ad872094f703742d947a78d7a1e9a536c5ff0d6129961d482a494bf1b54305497b92f629fa52ec1fb0df5296e1a29044949314c42a74a458122024c1ea4a3b8c72178a51acdc31bae1bf46ed4a1d9a0636a468482bf1ae9229610483d0836b06d44524a098b661662502c0471ed5280e1a3836493a305a400687d4939f045c0b442ab8c5a0aaa4e0c7cd16f502b606b80ac8f4f1b1c3d349bb861219ba4dcc6c91ff926c62ae906c932f130427149959b9237c437e8df4931b1b544a986b0931704ac358498392a60e421a4c349069600e24a9c34f12a525ce10381a492a70d4401c49498a1a1a1a49ac05f1e750526715803902921532493cab5153e15ac54749199b9236d42088d6891cb2cf45af856515c9087e10f91fe814f029c0ed48a58a6e165a44bc26105b9220e2008f7c906f3f1c8ac47f38c26187451d47d18b3616d23d3c6c516d914ce520861f1405148630a8ba289970ebc7f444bd85f6103220bc2c106c50e9e07d806e858b19248e2415d93be092c52040e58f5a1ed206ac61f082d02b606d85b4805718443248416803702b42b1801b005603545c380e50d5e0cf41a38a2906ba04cc906854d166d039600d802b07be05741628b7301ca2d620aec0ad003600ac06a8b87241a2cda056c01b005603545c38fd916b102a62de86328037006c1a380a9145a273c1a687f28153006c35780a91faa3fac06a801b068e28c435780a913a60cf425e40a989960574054801b069a02b41d389b7132a271c361852113710e9e1d38a1c899702a42dd801b069a0d1c19e89e5141e1b0c0568eed144102b6056801a81cb168c265401b8a66006c35e80e513821f4436f40e58a66039400d87a71fd51f462b48a0513491cd62e6911e8b0b18ec271453381aa006c1628b7b01ca1cd407280d50036274c12587cd16c21b1c1ef8533075248441fe45338d4e26c2265c527245e0fb448c401b803602a49038b3a8037057400d80a901ca0f7c11082411c5e14cc2b384cb138114ce30e85bb136e06c612585d880370f7c07280a9003605740d8856714be27020d8c9b716562cc42d1858482bb3fac054401b81aa02a4072835707be06dc73383d5003639d47f585331071039e04182a081cb039407387d1106e28642b48a0513f5039607383df02ba0d941d787d107be039c0ae83650d7a0da473381b114921b7c2b1854d0a620392073c0e7141e1f4456688379fd61f4606a8a3107be02a40ae83b506c9161635e824b0e06))) (q (q (ReplayFast.packedGroup 6 0x33041a68809148a398437b88291faa09b446484e71145232604a808f013634148a484b3199622d2460c091147e21f207ac0f501be0374049809112163304819834d1efe291473086f1003a00bc13680f501ba034c0478091160620247ea8c6d18a2070c1138c7e81eb03d446480df01ba230412185ed11d623ec4308a7b213e103253dccc110823cf458e881c8487037c070866f01be00bc1428095191e024c1218c930bd223da460c6a901be037404980910f5f43741eb4243990e18b464940f581be0374049809101ea090c35486d521b9090e07a80df01ba024c04882430abe1ebc30286ad14f51ebe12180e101be19aa2afc0e101be4402121c7af01ea0fb446480df01ba024c04882430d5a437454088c10abe15743814243989e31dc3d780f51192037400e802f0c1631641c28243211a33048ad8fd504da23042ae8c8498b3024c30580f501be03740488a7a989f03d406f80dd012a024c048859b0d4e1aac357860b14f709fc86e47af81c203742d980f5012a024c04887af18e2325c62f8c990b02313a3d7ca7b01ea037401687af02e602541bf8ca28f5f03d462780e101be037401687af096605cc36a837f071218243358e911205313e06e802d02e6038406f809501221b541bf83890c12297c33586ab0b3a3a4446547af919210ec27b80f50bce03740168c4f096e1ebc76f877708ca12040b9836d0712433c6454c4f887613dc2f380dd005a02440b98c4f0efa1e44232848118ea160465e4c4f86da0e248678c6f0b02324253dc5e7119202540488c5d18d6319c2c084fd087629ec25b87af1dbe11942408c6294f70254633808f189e134c63440f58bce232404a808f010a024c0488c83208641fc53d8c591a7603d46278c5f18d6319c17684fd087631a403080f91dc1316663b8c53812a024c048859b0d5e0f5a07ad04320da41fc53d81f10bce018404a808f010a024c0488c61199e314c63d8c9909ee0bb463987a11dbe1d6c39c904f01ea0714640818b18b131ce04a8ccf087613dc2328481197931862ae88b894f7179c04a8091195e31cc53d8c611c4a32c253dc0e114f538960f5811d0aba38fc712506d8da200c4012801d01222bde37286f115ed410e36883ab2015320e82183a9208621941dd887d07e60ed4427833f248a0ed46418f3d1fa9410e82186d52015410e4328c9d198e21f264ec3f31939331e0498091198d402e13f860b0d5a0e4279ec09301220f741e94cc787b20f4a660c09301220f6c8054c959c4a3cf486a48c9998e23244744c7781c203742da48c9812231dc0498c95012a330407080df01ba1b441e088c8998f410c47483c1198d332e84288ca998f024463b8093192a025466080e101be037483688c98dca1c1c33585b30b32332c663862d119141b607080df005e1b4c3378285191b332c2f58c8ca08723ec1e08ca0a07b1bc437b9190a00718f48015039807206ec57b50298c3e429209ac343026a0d72519cbc114663102813c495186528de37686f30d1928ce2448c388fe71fcc5198617146d40862c88e4ea03f03fc07e8c18846308ac118835aa02708ac13a4fef8d2e0d6a6ffc10506292db635a86b30d7228e409c8976843f087c3598ea316c12cbe07f8d0c963725c409c8b3e92b71ae435986b716361ad44e9824b170d22fe35a86b30d6e2d1c5a9861f15a110261108dfe843f158c09986b50d661adc35c895b143e2cbc4608b69117e04e44b08b2d01063fbc2048b710c222db4809821f08da12b2809c6b30d72287c34f869d0d4609f4303830905fa3bdc14f82d114dd102635980831fde22fc46086ed0de6404c204821ea0271bb437986830a1612b2596c6b30d6e20e24adc6b30d6e20e44ad86b5165a2d7c30e920c92b7407c35a8b59117247244ad861320262d6a80fc5630266256c0418fef9fde069c0cf83a920752cb62b186b50d6e2cb43108fed1589405e5c48682a0271bb437984090d06198410f4e73809639ca4adc6b70d72256c50c8139165540461858dc28b1b11142c684cc9c1b144470650018c82178a5c4c50d1711229610188a4858b18641624c6580b631927fec34106b9319602e806118c93fee02d80fd05c6034278acf151e1d3fe635b86f88173013c05c4ff78c9618ca681c6411a053fc631f85e4824b048409285969f230e747c84fef8dea07627f3cdc50bda36527f2c2f104ed3f8e2f68f82904713fc4114fd981e601ba5f2c3a3179309fc14e4bc797922f940e38bc6979307140e08bc89fab23d4414824b109d3f36184866a813b00ec04e4f2b80763caa7e5c11d02d13f2605680ee998f331c2c08cc09c6b079471a4fc38afa06f278acf1506293af61738ebc9f831e3476d4781845a0ae43c0474d83ca1d340b34fbd8f3a1cca7d7c6410bbd3e9608182149f27140c21f84789f07355c2328f7d80223dae00b8eae9ed3121428a4f578c7240026d7d1431b5d3d5607e910500dd37f611083e504812a86277851694b71bbc85a49858cc2181a1b1c3b704ca24a41b186f70de23e4c2f149298d521ab455086e486930d2401c814506c9243637b85e28b5f18e42d7437586ea0de40f88168898b141426247f78d72296a2e2c933130a1bdc2e287f7121a25c44948dfd12dd24a61de83351252211a6fec6ef0dee25ac32683bd220e427437586a91d4a0fb42158197079e) (ReplayFast.packedGroup 6 0x215c1f686c3204919a60128c51103a185c06f80d3067621041888cc10cd12076012861710f62072420c8690db621da334c02503ae19a44498ff5112919a601288410832083430b81d7011e024444380e101be0254016801d0126058436d8669115a1fec09c8d2290832104419487b8db626b23f8c02511fe185c47b41d7911221ec0eb87f110fa219a3f8c87b077621f484b888b115621d443f84b3102222343f8487b83ae21d445580250c46231c43d83bb1172425c40048b991fe227c2598825111b0254047809b1a25075e0eb888990fa22220ebc1d702a204cc2078cc110ea22ac06f80d3012a023c049833b111a212444f88ff104a2004259809b1a1e342c15c8360911b00944558617111a202c40e89d706c1223643a831110ca024c048835d1a4a0cf482b4865812a023c42288330fd612cc04d8d0e83af023c04889f3111222e443281d7041a22ec6a6888c917722ec012486593e6222401288651002188c3f84889804a231c44686171a062222463c0250c36188c68188f890cb22ac4f9802510ea22e443288bb8c461f5c45d4865911a0c4443f888b083212cc1068864917300944128623102221f6041887c910f0f7c0ed4829804a20a4443861b11d522ae4638025012202542cc859f1d3a314a2b3c8ab0ace22e245ac0250c42188c47848a3804a223430e88869123026c8e3487d8aea12ba43ac63f2111219604a808f012234044328d4f038e33fa432c095011e02446808d1c90830094424861d0c2e20fc36d8840909f009443a861d10f520a601286210c26222240cc025104a187440c4025804a23a22afc0e101ba02540488a08804b0094070803108f20094070803108e21b442bc88d8884304e4679440b87b22912168c6431c75090e195903d1121009666082d111ae0b44012806b003a00bc12186d504fe43ac136840a8487090c47d824312062434168c243084221f42af8907109e2194047809311460fcc209831110520b4416a48a390fa037c069830b067620269248f3c8abf090c45a832b084221f406f80dd0abe0f7c40488ed081a20a404a808f012602441eb86af16ee232c48190931146026c2598d1891db0fcc43248b58486108443e886507e6090c2af842107ba219406f80dd081a213c41482d11439224604780932105157e049842101be0374048840d07a51086012824310ca01ac00e802f198e0eec1f688ed08420a942af908d04da3d5c3238e9e8abf0eec012806b198e090c4768421054a091406f802f05460a141ec80e1003a024c048855f04da0f542e38a7a8abf241c012806b011e024c2af82db0c8623d448188a30c3e452444888b50aea12b2476c3d91fd2241c66383ed10ca037c06e80930122437436486a90d5a46ec38088ed11f5225e21883270035090e44b83c101be03740498091048610341eb83d30d52285637886e4923f123c6a5489781be03740498091220e427c66386a921b9090e36988970dc9009612180251606225e378824f869a2912012c025112e157c414891f10fa285412788fb1206225c12180e101260244485834d13760f5437b8655125203d41888906942b247c43e8025112e157c414824f11f6240c07080df011e024c50a8669120e19241888dad1a22326c15e828b1af528560128897049e090c31c892981c2024c048890b069a26ec51283d4923f090c0488a3e912f090c0488a3f004a090c44b824f120623ec486c0930122242c1f69076912f037c069808f01262c0c54086ef0de2225c19d48d7812602441a68e60849f090c48f80248487009407080df121a090c1278295051e3c7c494424f8b8e3ebc12780df01a60cec46b8f1f050e313a127c5c701c2037c06e80930122331c86e86a9066a093a494c66b0c11235e06f80d306763c7c1498a1510ca327443e4243804a034c06f8c5d121a090c19d86390126024449488d707ae1c1c35486ad1a3524a606f8c5904870094486892901260244663841b04860f5262ec02518a3024c0488c509253024c048892918a33ebc3568e6092530a5414c80df01a624a419d86390bc61ab406f80dd0126024420683d69253024c0488cc708360cd41f683d5125223ec8dd8906921b037c06e8093012224341f68c5118ba4374354909f120641dc47d4c5d81be316606e840c8487090c354909f11f53146486802501c2037c06e80930122171c20690dd0d52093c31c923e989f037c06e809301221ebc86e4a7b8d52093a486c90d11af235c012490d804a24346638a7b142a090c43b4a7b804a243407080df142a19bc1218a7b0e0e2bde31c86848487037c070866f005e0a141218c8c94f7037c070866f11f2218447b864b07e632ca50ac0e101be47ac33586390e0e2852121c5ed048528562e386d10c16285488e490d921a235a50ec08f01262872486c09301220f5c1e986a90d5a1bdc37886e5052e178a46bc8650126024446b83d707a61ab448648d7848a099478c884e8abf023c049908e81eb364c2f68dbe804b03d42af802511d11ebe3549156804b009438380df01ba024c04883c10dca1aa43d748c199c617546774025804a1b444644025803a024406f80dd213e1034012803115ee066c46c455f91822a04369855f1193235c471861111a1157e13f855e9183024c04889031182242c20788f501be037404a808f003a024c01780911efe)) (q (ReplayFast.packedGroup 6 0x1edc3d9875113a122b6031810f01dd229e04582ed0e7101e603c88ab114e05fe0bf8cea901b13c42798cf1101a33e2455c18719d501fe75b827680f333d40c1806509e213bc27a8cf119e633f404a843f1f26395403f86d50c0201e44c148a7834e0e046728c4d06da03142768cf7178a069c1c1837b06fe33b467a84f1093e33c4788825b0e3e179c7628fe480ff13b404a84f109e613d46788cf919fa10fc238807f1ca1228e675838119c9227e675838119b9226e0f2818519b922562438cfa9127061467b488d88ca222e2f68cfa9113215c6748105007e01bc38f8ec303ae33f4286850719f233cc776855d0aa633740c08cf6910f00fc434487f807e3eea43dc4f519f91cc6728873090ef004c138486981fe01ba433c19519d521966748863853233aa430c1050cf2146242ec79f19f5215e2448485189a065c67b4855870233aa2c6c5050b190df61be8cea90a3022c894484f8be213fc76f877708ca212600b8dba908b33dc420c19b19d520fe08282f30912208a41ac01d19f520ce2c88e649063030c2f587a30efa1e4c418862d103233ca418cf73105b13d467a48298cea17ac41088258116022467383cb19bd2086172805f1d5e1e1c114822f056e229c673481d852e33aa40cc5eb019a078467a879f19e201a4281843f1cca20746768819209a339c3d1877d0f7a3cec26784c6903b07d40f68cf90b22337a40cccf5061619d4137881919be078c0f58ce119ba04340bf82a2903317ac06683cb19ce1e8c3f1877c902f000c0078f96902302342778070901b07f428485b2901733d4404c4ef1caa33ca400c4cf1fb91fee7888c4c8fd73cc466e479f8bd2121c33b810509e21fac3cf84648fd719dc082848709e21fac3db85188fd7005c004867705d204143f58317056e17a42438ee90eee01bc1398c4d19ca0a2c67182b91cea339a3f5c4870cee041427887e30f1d075e67482e9020a12244118ce503ae1f9e1448cea83af33a4244867709e20414671803f03ad1f8e3de85188fb333ac370c183030e31342468cf68ba713c467a45b18b6205fc67045b183c640ec66f45679b7633c229cc18319d501ee03d84ae8a57199c152421381f6084a275cbb308222eda25acaa5126e04e44fa44ad895a34dc26a8cf4895b135c2688cf2868303fc7ae834089572c945cc443d89e2121428c442181e61f621bcc05502c10d0e26883410c5a1ed43d684b886831344550424383d645da0ebcf5d0a31038677e851681bf005423140dd8b62157c07740bb8e0e3922042c6c70dc100c6244847d197d00962498e12803b02ec01280dd010a038406f8031003a19bc12186870616104c1f988550c36218200ec01d226602ea018c0dd003a00c458880850176037407080df0126024433786870616075c121cab10049037605d801d0c7222ac2be80e1006200b404180dd0486093c1a686f10a7235e43d440dd810a02ec06e801c848715d489984790955037606f80dd081a18e4049809107ae1ab42ef408581762c9c00ec0bb004a007401788d10c42090c0428341101a20441dd833501060a94660826c86830074017824306820d5c13688d10496021401286210c260d0c43b886701060de41d48b1d10a10de6150827f1e3221421a1c01d005e090c1a0835704da234412580250c4202ec1dd8335054a020c4148be51e3221521a0c02511a218841a08cc110610d060428243017600740178083198209b441683bb033f0cd415240858486205c0cf80851982009445588d1012a023c1a08845106a24ac27288328683159c4af419f803a00bc1218cc104da009445588d10c42184c04a8093105220444188b1d0496222c42a835b06c241641d4827f06820d0c0258d711ae635f417584b51b5d021600e802f0486330413688ab0176234404a80830aea16141bc819f10161f9c4d68135104212cc7df8eb105de021404a808f01220d8468281c51aa10216455824311a2208425985bb0fc602142ea8249049a0aa43c184ad0e2a117c295843c833f22ac05d88d1048633041bc80950b0a0074017826d01ba034c047802d033e20cc42287eb013612cc26e85d51a09067e2ba8083081e092c1b08133033d0de605d80950b0a090c00e809102a20f7c6c54243848602ea0ebc41307da242a05dccc1017622d4451802511c6187404188c9107e0de442783bb03ae09bc13f885d198e0fb45a741d7803a00bc0eb437981760094471861d107e22d445180831192037c069801d005e103c210881904da0cec188829f04de09fc42e833f0d8638b420c835d0ac608340998e8306f1108604780930842091416a830b10111086049809106b60cf473043a18ba61a6a0cfc227034e3eac0cf41d785460a84193826c817722ac0eb8c5109d602ec47f84b3104a22c404a808f005a0074660801b10920584400809b084102ee45584eb18a2075c06f80d3012602441d084b3103a0cec05d896d121502ee45584cf1982006c42080250c2e02ec456886123a21fea05dc57d01752106405882d0622219205dc0df01ba00c4016801d01260244580840d01760f5c37b833d248a447240ec96d198d1fc6041866984fe0a8a1d0c7f10b8e0e8485a899d108a1bdc1228f19049e218a275c4eb11361b6c3f844eb811e19a444f863f09d519a6334881d08161ab441d481d8cd200940488a3f198e) (q (ReplayFast.packedGroup 6 0x19b44208c4c870333d407182c90cda3134063838119c200a4672805f03c20bc4431c0d10ed208643eec41110c909e60148ce519ea038c06381e105e23d2a063ccf501c607e4678802919ca03ac0468089018e33cc66f843f03fe08041018cdd19da33e413c855508e2129467b466d99ea038c0148ce50cda0224001800d19be07fc1008cdd19da454c7d4466d8702338467a80e3059200a467281e100e20bc41728f110e4a1da42098218870333d407182c9005233940f0886703ee07ec6268cdf19da0224178807081c703fc08180e28593179c0fc8cf119f633bc1c081f919e23e4c67a802919ca017c0f080e919e612b421b85150f6e1ecc3cc87d51e5a0bac1728ce319ce33a411b82c905690e060468380801301bc004846483f300a467287dd19ba081467682f119ea07e4670810310c6313424484f10e2217c467e8cf50fba33740fc8ce1020607fc66f808903c200a4672805f040a33b4178820719f2218c6268489117219c407580e90cd9218e3ee8cdd10c60614495495f88fa3dea495ccf50fba33741038cf919ee12142a98ad290c733d427887dd19ba07fc66f808903c200a4672805f03f23384081820519da0bc439c8edf10c51f7667a84f1005233940f0892b19c2040c3ee855d19f208241018ced19be412c1788371011234ca431c47b19f63d6c67747dd99ea24ac670810309e200a4672805f03c2257c676820119be02244c587dd0e723b7c44a84668fbb00a467282e519d233d44958ce109e2040c3ee8862931700a44458ce492bf33d44958ce109e2040c0148ce505e2222c13c492b99ea13c40148ce510ce07dc0fe81fb189a337c67c8ced01fe157472f486390c63132336c5e70cd9243623b8cf0920700a467281e1040e082466e868b9db233b22d0cf8509990e067c98cf2805323dc0148315820203f4071cce110ce3132014c0e919d60a441448c4d19c6257c393878d005233b40718cdd03f233848a6878919ce0adc34540e399d60a440148ced05ce31344af87270f1a24ac67c8ee900b60e041448ce313161d6476780e3120633f467081f70b42412c18a8d6d057233c47198ce68053262c767838103c2081410089ad19ba412c67880e302d233f401490508b4307840fc81f703f6243466e8cdf209633b41f78169011206bc2d08738935b07841028201041233748258cad19f1262e38f895f12d923ee17488fa92bf33ec47b8fb919dd0e063f38ce3070223da486c1f903ee24321c0c89b189a00fc1b680fd1e721c7c767898b19d60e0466e8f2712bd262e1028201121b243466e49838eae1e44233492b841207f449548eb8aba119a071c8eb03f6038c670496d91363132475c89b11d602244afccdf03ee24ae4818ce091d7313467682f5120633840fb81fd19be33e4280892b007e338c14388eb01fa33a2495c1fd19f2140417a805d03c23b2c07e88f791fe33a2071c89b041233e4280820119be078462680fb01c623da481c8ff120524367638cde920703a46748c4d19da104417380fb0fce338c78a82b705721a2c67348ff851a33aa47dc675063123ae04481e111d63c32071c0eb01ae038c17782f505d2339c6768ce92176081447cc28d033923de04488319e1a0104677478f8faa001c662473180d20074077904d060a0bec6738ce519d2022c117878f01fa43a43c98830870b13b467a84a101fe146218bc0ff1d5100a611e8ce7046a338c0178029070a180418b873119e10e1611e8ce7046a338c01b802f005223c4678855d19f2143472883850ec2044a47ac60111e3142c23c48ed840a05ca475c03f1169238e10c83ef082523662ab816719ee07940cc8ce091af04447a848c1851e2174674489b852233aa3c9c49b19dd1e3e00e85ed0bd633c47a98cfc8cbf0bfc673808b05f233a41838cfd00ba0b8407680e9020a13d433b873f0e6e1e4c3ad865f0c5a1bf46798cf90b6a15f42c88cdf209606ba13cc1f100ba0dc43c787391dce1ddc00982788f1f003400790fc8c4b19dc8a745ff99ba0e24676431781161804678806119f603c406d80d701b2034c2ff8c4d021a22b467a8ce119d213c433c82e305721e1c18b878f0f7a226c21e8cf68bff18046788cfb01e200fc247806f0e3e1c9c2ff878d19d20b8c15c83170cf233d22ffccf50bfe13c427a8cf10c0233f22ffc11119c233d407880d71d9e3b0c01f85e701162f143128cf10912414c3ed8869002a1c943b488c101960bb41778ced19fa17e42ff88d719ba15740b38cf906da45ec207821891af0e240b981291315230602d8ecd0faa33740f181e719be33b41c4903a8c4b33d401f8cfb094221a42f382450e3e1c9c76287cb11ae33943008cfd19f6128433988c10c49235e11682eb04e5232e75b806e870b33d446b80f1021e313467a811119c2232c672808b01b603645e288e319e223641428ecd05da33b41c2838b04b5238e0888ce1021e31340f2808b00b633d407884890fba15747d18cf90e3e1ca477487d50f7a229c1778ced19fa3cd47bb48d9806e036c23c48d789de13c4468ccf31f2633c2465c08b03ca0bac7ca8ecd1db20db427984f519d633b467c8cfd119310748bd42a985c60ae4154488983e607a466e8ce102fa222462648c79d860df47198e2719e2179c23388bb891e33ea45cc4f31c8522d6675828919c5207640e8ce29163) (ReplayFast.packedGroup 6 0x1d7c626886719c23b6c33a8cfa8ebf16c402f812719be02241988739001203b401a875f19e21f64427475f88f211c42f3847b00e11cc618a85f9905233ea2d8c00901da03640938cdf0662009c01680c3019a07bc0f181ed19f233846768e5110ce0c1467e8c4d19ca16c467888bb104516c601484fb8e6233ea004c035004e00b401485f919ca16c407780f110c633f427d8cf30fa233c43af8ce111ae33a4004847108f6206467d4009805a009c01485b101de1d7c670905510c633f446b8ce90cee13d4078800919da17e4672812719be022444988208ebf218c67e882d0ebd224e3e88cf109f621fe43f8cf28ebf049c66f81e30ebd21fe2f38f928ebf17e4672805f024e337c0448331005a009c01485b101de03c4068875f09f633cc08a80350b4121262be84cc8fa3218c67e802d004e00a42d880ef01e217e4672812719be0cc42f884ff0fa233840f188488fa303c443390550c07215c4118c4c89f7218c67e84fb096200b401380290b6203bc07885f919ca049c66f812b0662045430187d119f1218e0168027005216c407780f1001233b42fc8ce5025604a40938331006a2f144dd866b0bce3e7c3388cf119f621fc6798863098e443c2678db519ea0db427884870a2e3cbc13b487f805a009c01485b101de03c42fc8ce5024e337c19884f71092078c670886720aa215c3888c4c90931f647c1460380be0224301471786fe33aa2d8c7dd0b61180e0f780d10ebe43522d8c00919da180c675837f0b61180e27685f919ca017c0938cdf01120cc4068873d0e721d7c7598edf0c0633f438b850319e233d42f8884909da11943ed84851126313238bc12719be022419884ed0bf2339402f80d10ebe180c67e87391dbe045467990d519f2142467885f108761f642324603822a21fa004c12719be045400487170ebe180c43fc50d0a0e0e32301c7170ebe00243ee812719be0fb42fc8ce5025604a40198bc510fe179c7cf8cf10c0623c60f68331022a00d442888d1835e13dc446c57d099a33ca43fc66f0011218e2cb84cc8f4323c4678471780121f740938cdf03da17e4672805f011204ac0948331178a034467a84f109de33c46798f9f1f251afe2798cf480131f7400446038c06339a004ccfd0d7e0022370cf6b08d1002600486fd19f1002638b80351eea33c467585f919ca17c402f812719be022419881ed0e723ba476f81830dc20024626471789fe13ec46846bf8bce33f40938cdf03da0fb42fc8ce502520cc4019860319ce20b44284603a1c60ad22fcc855025604a40198bc5050a17e467885fb8bf6180c35845f9978a04ac0948033050a17e467e812719be0cc422f87a1113631343ee871703de33e42828cf319ea1afc0eb47dd81c633d238bcbc50bf2226c6268cfd09fe179c04487168f432f14095812900660a142fc8cfd0f4231344608cf48f4300b4013802901de03c45e2812b025200cc14285f919fa13fc2f3812719be022419887a10e2f22ec38b47a1805a009c01480ef03de078c67c8ce120aa418c0eb46bf99e20a1414385e70d7e338c626887f19f50e2601a88f486630cc41c48cfd05d223da1c6ccf921aa33ca0b6c38d02d90e2619882e1022a00cc431850b0a1a141c67a8cf119f233cc3d0828506da22541c48cdd0aba39e41c6ce5d1dd90e26019833105c21e841428bc5024e04ac1c6838919da36a43ee47a190c6142c678850719e610ec2868cf919ea0cc40678115006a007c013802d178a179c67d848708ca1e843ad8a9d21aa17e40978cde90c700b41708027066200d400f8bc5153a218c33785f98bf229b2431c03506620b8408a8029025614dc0978cdd099a337c679866f0bce18046788c95108b16d467c433185c2009c01680330052339417982e505d633f46748ce7108a0ad4198866a908b33941798cfd0a0e33cc2858cf10876143467c8cf505d6339c1788ced019e04541e58cdf21aa1d7476f8895111921060f981e919ba20d60bf8ce0900307a445c43858bd60bcc139877d0f7a0e123eec2ed19cd1e1e2f386010fb633c23a6c79119de11ec071853919e20184278843d086a4384338867708ca154c67e85e719f23ed47bb8ce719da022c0f384111d7914e623d80e319f619e4400851a88e7038c67984ad09de1452164c50b00520bf441a88ac85570b944338ce10202142c0f2805f094a0aac2f3847320323dc42198cf319f233bc8358d270f2a41c467d42ab85ca08ac13987750eda142c72a847119e633bc2198f2d19f509e617782aa840b022c15c878683f333ec7b6843f19de13942568cf509262afa063c53919b900a60148ce519ea038c3a68c4d10ce33840638cf9040e08241018cdd19da412c1b882c8818f33d43a68c4d10ce338427980e30052339402f81e1018e337410281ff19da337c178808910c5031e67a84f30e9a3134063847b03f233c407587dd040233b47ce82788fbb1d34626802919ca1f7417288648fbb337c67a84f30e9a31340718d090aaa21123a6c0c719ea0e0624a8cee818f33d407180c709e633e41c08903189919b62528e54870300a46728cf5018e13cc67c820919da081c66e837103fa3384101904b01c60b263ee874c818f33d4071802919ca0784164866d189a031c1c08ced040a08041048cdd209633e44208cf70aaa3b5c0b482f30eae1f1c750856e9083)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcc41b688ff19d233ac18a829105120ab46268ce3007e01bc39485671d521e442f39118855b0a4467d848f189906be3ee81ae825b031466f8035011a04b467941af801233740f9807119e21574198812f91160342096c50703761332068cd571efa11a2062c07119e2002466e805d066202240f580c519ca0344674812f062a179c0968cf90aba13f439f87910dc104b60388cf10ba600b40688ce9025a009c0148315055a03bc0048cdd03d6022402e8331022a1cdc3ad81af0afa02b2068c0d119fa0314672800919ba07ac044807119e20cc408a87dd19ea13c467589b11a6633e41b68371119233b2156c0d119fa002466e81eb011201c4678805d066213b4283850d0e7e33cc67c8cf50f220b22097c0d119fa002466e81eb011201c4678805d066233a418a82ad0e7e1e4409785070a1a33cc67c8cf5059310ec2ae889508c504be01480d119fa33a4096802d004e04ba156cce9025a034467e8027005a00a4276812fa1b203ba096c31501a233f40628ce5001233740f5807119e20cc408a802901da0c241818ced19ce0dc4156812d035e13f42be884481a31f740388cf109fe0314672800919ba07ac044805d06621cf475980d119d21f446dd878f189903460048cdd018a3394675807119e213fc0f583310112017439e8eb30be20a4c86f8ce2818b1f740d480c5025e002466e81eb011201c4678833101a233f4675829119f631342f48f1a81a302240048cdd03d60cc402e81a9018a04bc0688e5b022a00cc183828506da059a097c07119e20024013802d006600a427684ff09fa33f467c8307050a03bc1a881310a6e02b2062c0c519f504b60048cdd011207ac08a83311a6503160388cf10ba61f742f3800919ba07ac044807119e20cc467582911e363132038c00919ba01740628bc508e601c4672812d19be07ac19880890fba1cdc3ad8115006a007c013802d00522a742fd8537035e10bc73285b5071904b6096812f0bf501c61c48c4d08e6179c164800919ba00d41b8807119da030c0f981eb19f2337c28483cb19ce1e8c762871f0ebd01c60048cdd05920dc4676833108e6179c062830106da00a4675807119d2107420640718712313406284730bce0cc401a83150bee142c238847b102e01c22fbc315018a002466e82c906e233b42fc8cfc86030bec1808ce919ce0c5442843898592002466e874d08f211cc062800919ba219c67081e519ea038c2f38bc519d60a6414b8ce919c633ec8898829011233f466f85fd0bee39f2062c0c5189a0b240048cdd07121d36676837108f3226c6724389818a31342768027005a00a41c480ef061220b467e43898102202a062c389018a13b401a875e871301ac27682c906da002466e871f1d8a33d427a84f3101a33f467c838919ca0dc423c8ced19d62324089447988e6179c164800919ba009c01483710f4633b48268ce688e700d423984788a2f010407183410a2e33cc26790d08e630f2c67345678662389c673808b1d5111ce0048cdd0662045427685090a0633e46798cf503e602340718ed719ea038c0048cdd00ba13b42848cf903e60cc42818cf3011a1f5438f80350aaa11d467b84a505ef33bc6868c4c85930b242848cf90012337427681f319ea038c08a83310a0633cc0468d32859300d4238847b0ace396c39282c9189a11cc67282f719d20c54788438989ea0e2217bc2f7105a0e22239c2c9189a159c72d87250eaa3acc23d83310efa1cc467480c505ed0b262b387570f7a11ec43384a519c233d46778cf708e61d3467482f7059221ea398c47b06621cc4037477d9c961cc600382708acf11ec0048cdd006a00a45e2873119da1e0406180cd03ca07ac6708cdf10ce04b40978c4d0ace339423c877d1f3e415427dc4fb19f91df617b8ce9066200d45e284790bce3e7c13b8cfd0efa19dc3f147818012337408a81668e63002466e811503e2059a2c7c8171da10bde0048cdd022a163c17e82f905f60bdc67e8ce519da339c67d85eb219e3acc3aa8fa88b1f002466e8331022a009c016802901de22b4078811119ea313467081e502ce34cc72d80030e4a0e0403745678012337401a8bc503e607940f58cf919c2337c2c7812d0acd18b647f8ce487130e2467e45b18dfa33f22b3c5fb08f110be284850319f2160467942ad8eba1ddc117812786e209c2004c035055a33f421787a100120ab467e830719ca0c0c673822f0662049c4458272824f00241568cfd060e339402f812719be0bf467483150b6203b40448331022a00d43ba87770eb6234439c442f80120ab467e830719ca0c0c673822f05fa33a418a830919da03b40938cdf025604a41988bc50bce3e7c67888f1085e09ca156c0090e6233a417b82f919ce339415687750ace179c3d14567855a1dd4004873119d20be467282f719ce08bc2b3800901da00d423c42ad824e337c004873119d20bdc67382f919ca08bc2d880ed0662045401a8ed50eb60ab40d7862d11191cc63c08cf10e62339400480ed006a09f423c47818e6233943c08c4d00b6049c66f8009060a33b418a85b101120cc427f873d0f1a2064208883490330c5447d8cfa8f0300243988ce5060a0bfc6738ced10ce338420883150f020a2c67147d1862a17c4889881c8ebf3c4423d84708e6320b402f83150b62049c66f808906621cf43c6873119da) (ReplayFast.packedGroup 6 0x140788063189a33d424a907b00dd01a60048cdd03e20196002802981e2018c4188c4c80130024014817311460194678888b00d233a41728063189a01946788009005205cc03c800501e21f643884069801200a40b980690e2e33b2034c06519e20024014817300f20db40348ce5111600140788063189a0bc40888ce103ce33d4244858e80d30024014885502e501964558cf519ee0024014817300f20db400280f101b6018c6268bc5093e0194674811119c2069c146837f07060dec6728ced04b60bc40f385e70b1d01960318005061605fc0894005818a33c406480050a12210467c4005818a33c40318c4d0192001466e81f119da02b401481eb19be024403481f319f2394427d400599ea02b40628cf100d201940028ce505ca018c6268009005205cc1b680e30e3e3b14756827104ee339c00385e701263e4c0778cf319de0c0c0388cfc81c733d40318c4d165e33ba064ccf5015a03146788065000a33941728063189a0c546778041092a3aa440b808d10fd031e23d8e54815b33d435f8cf900ca001467282e5062a018c62680c7015a33b40628cf100d213d42778cfd19e6025472840c7801200a403c8172818b33d4032800519ca0b940318c4d062a1224278888b0e210016002830719fa019467a830519da018c62680090052217467880d10bce0a0c0b98cdd03e2197a002ccf500ce01941858063189a00a467d801d094203bc06381af19e21e7c67e81d70a1a141c1428cf919e60db4097889f0aba05b477680050f221ca406240c780c6313467d8065001200a40648cf10c0214242818cfd19f233cc13f8173018e04b2064c5e700c631342508065062a1e7c67e85070191031e0f98cdc80cb019467440c5891221a2032c06519f501c624a84ad068210dc43486490e3e1eac25c40658c5a019400e80290bd617b467e8cf105fa0b62032c063189a031c032806700d233743ee8ce519e2123c03880e310be0dc46768ceb0526338c115803f00de1c7c7618ec5018a09cc67e80cf119223ac67c40e3818e018c626806919e2123c0338ce50fba0db40718ce3052633aa038c063189a031c0348cf1091e019c67280650fba1ebc038836d0daa0e541498ce301c7404c01f88ca80e333ac06380e300d2019c3048063189a33c4247806519ba232467c84fd00e223aa071c063189a019c67280650fba33b417880ac818f18b40718cfd005207e479b8ce70fba1e8c762871f00c631343c980c683f30bcc0318c4d09da1f740fc8cf10a12140c67a8cf919e619cc2508811070a07bc0fa822f19be1cc467641f9891e1c42071c01d00c6313401482fd19ea03bc07184a10a16141c67880c999e63c943c88729018f1fec031c86519ea11e406382e5062a33ec4338ce103ca018c67884f1090e3f8a031c86719c20794172805f19f619e418a80c900c633dc25288090e7a1e3476d8ced19d620a414b8cfd0556338a031c0c910ce33840f282e500be33ec33c8315003a018c24e88b919f207e4040823509ea13bc67e8cf31ca214e46768fc10f7508d6172805f1dc503261728cfb011a03240078cf3087e140c11a8cf7093a21843db87771ec209ca11ac08d0cda33ca102c4f108fa3d620ebc30b19fa141c679850d19f2225421d808d00c2038c276826f046a08f46718ce705c62224102873d0e7219e43c28edf2082118c232862f0ab617d20d7cce90cf20c54285850319fa33cc0d78235047a338c7728ce6835f140c679850919f2142c67e8285025e25b4096c4a1025904be0f981f50bfd04b602d808d05d213b46938624822b19e467d40d1870233bc7c9804119e633ec47f8ce90cf20d02062cec51d8636ec00b903e815b33740f887ea80e3123c3d287911cb61ca46b6800500e500b62088218804f3b64672400980e233c42e98cf50fba03140568ce500e233c40048cdd0662009c67081e5025d009e0388cf1015a339442b802d004e034467e81af19f22e246748867189a222c79f40d199ea01c467880ad19ca17c43ee80c50012337419880d103ca33844338602818b1f740388cf1001233740568ce5035e33e40628cdf022a04b40f2816519c2219c1648c4d055a33f467985f1087633d43ed87a51cb62364675412d815a33940968ced00e233c444580ad19ca031466f833110a21cc2096c07119e2002466e80ad19ca0dc40eb8cfd025a222c19880ad1da233920ebc1d7015a33940388cf1066217c476881af19f2031466f8027005a00a40468cf30a0a16447e441d7835e33e40628cdf005203b40eb808d222a33ca0ebc0ad19ca002466e805d06621ce43bb81d719fa0c0c7568ce683af01c467883310be209da056c0ad05fe339c045833105f233a418a800919ba01741828ced03e21f543b181d719c210440f8821883af02b417f8ce701160cc417c8ce9062a002466e805d060a33b40f8873f0f620c1c67e80ed035e33e40628cdf00e233c41568e4f19e615f425d40ad835e33e40628cdf004e00b401481d719fa143407781bb0159075e67a8301189a01c467888ff03ad0c0603888c119e10b262868760855b141481041af835e3394156831511ed0ab60628cdf055a0f2c673808b001233740f9807119e2157419881151dad0ab63ee8ced00e233c408a800919ba0ab40f9855d06623b9c09685b0855b06bc672800919ba07cc0388cf10aba)) (q (ReplayFast.packedGroup 6 0x41923c3d1c91a791e168e48e5081df47240774039a39200e23c0d1c91c551df61a383b519751d9635c8345045d1d7e12582708eb7404433e475594ae187452c4753952a187454b42358c7a08d23a6ce111c0e16046ad473f828a105e8e484168e6327dc55d813912710b162de82c48e2f10d422c471187be4492370c14f14051afe6e48d448d173ffc0d242238c9219ea053c223014d197e1e686b0844b0eec11240318062335c6b78e148c9f0ec40ab4241841a0902018ccd9006233222b9c5731cf61bbc811462f8d4e15cc737462d8de61bb434146259f661dec38e4603911e2e7490e8ba4812302448dc45ff8d421a8c09845678ace2882012c481004917f67078e1708fa386a27fc1050206358a0b4c98302d1119e27f8466870b13d41c245fb87ba0f3a050c4ef09a6145477e80a08a9b38ac2a74445883a15320a9c095088a054a2fcc6b10bef14dc29a8038888b11143fb45f183f6089a2ecc4f51e65174e7178b928b9f0dc43c482e706f61e2a2dac507098d16c6049916a8b1f15541be45678b4628622adc4d10c6114e61ec83ce8a67161c7ef452b9bf63d0c6d1452189ea189228bc9db13be18444ec44fb807a03ec79c44bb8d521ab430344b986a23d3a256c09709d111e6195900e88e719d42094469811e0b52232c0350046058212fc0091be5094e129825f0071118e5008532887b2e344898b9085db0bc41768d8e885f09847144423825223b220fc511161d10760a3815500710ce65648338855b1b14156441b83c62a0a109c0410425049e1788126880f040c21e4031890e00c21f3c08b1ff50e9607e8f10873f128444343498d3e0d220fbc70b03ed04b61d6812c873713c44af438d80763f621c4c5531e0d073e1d28406835f073c0d743858202452a1a7c34f0b9d0e0e89789ce870314ac151437f80b23a2a1bec1eb1f95039627c84d1221a0394391437b8ea21ddc43b8fa8813b0aec04e43698836108c37c43678b22394a1a4c6a50d5a05fa1a0cfad10e10cc6187864f0cf90b46168801a862b1ad484c4303875a0d62180c57901750bfe15883d485f3171c6b442f78c863f6a175c6b521e10b6632083e3064e3e02164c2771c4e0f3a163c2c7174619545d242c78c9619345d04153873e0d240a98e92855b16f432a85f48557026c16342a9a02e1a32141c3df036e288a13bc305050909ce100840c844b089411e4047808e11647de809e84e33fbc2ec425d80ca181a12dc3df03bd08ce1198acf08a22c1a11ec333086108d638391d4845f3e64238421389323b4c77583a683f33e943b28f6683ef0f8c31e8ff883af04840de41af824207dc0de41a780aa02da0bfcf9908e900260048d3502fe188430d8b9682ff34d45cf85d11a6a14820b6cfe10bc1059e2988afe825f177c6698fe0825b15e436986e8822b05c41a691e082271c2c31e88ae81c717842f286ad0dee0da2068c345073e054c1b340cd82160a8a065c3eb03b103261f3825d1f21019e04a8067060e48c2062c0950a0a4182056c6ef0dee10a203cc3770aaa39fa038c2090b6501a637784e280cb1ab4352839080c713cc0fa87d48053045c1b88d8c804f0dc43ef87531fc900460818f8e801f0f841cd400995de417482d8afa800b001467288ff00c60044013400599d6003c1758ce705e233b400282e5001233740318c4d0022338406580f10052338c01f8f0f0e4a1da41e58cdf11c63c9a014c00f05ca0a4c6744011801e00140888ce905ce33b41718ce705d233f41728ce5019e002466e8063189a004467880290e3e231c2ae82c919f100a603480048023003c1738ced05c6339c1748cfd05ca33941be8e32801f00140078011101a4152008c0630022009e08980048023009c00780cd0012337400280f100c631344168cf519fa13cc0088cf919ca33ac464868a804f003c066800919ba00140788063189a0db40138ebb19c9009e67a80118ba633c40318c4d09ea33f430080d0801f00a4038871f0efe002466e81eb19be003c0138ce5104a004467483cb19ce22d411682a88053003c4128064804f003c0048cdd000a03c40318c4d00b6009c20780290e3e1c9403c876919c2079410987d50112072a014c00501e2018c6268f3900e2000c0144079883e33aa013c02719d2003c0048cdd000a018c6268825005207ac0f981e519be33e4670905500e21c7c3948ec50f7a01e4678883f19fa45ec1b68ead0e6101e6002800919ba0794670905503e633e40f58cdf00c6313403c8cef022a145a03cc005001233740f28ce120aa018c1c08c4c80e300140048cdd03ca3384034d05501e2018c17b4029804e33a40048cdd000a03c406d8063189a016c3ea87391d9624d438f8777000e3c44139847b08c2179c4864027801e2094008c00919ba00140888ce103ca00a2007c00919ba00140788063189a33b40f8802711ee002466e8ced03e2018c626805b000a03c400787d50e3e038a007cced00123374001800f0022338c034871f1d8a049c3f38ce480d3001407880631e723132008c30b00c6091414f800519da01a403c8ce120aa022c6738e2700c63134008800d001233740f8800501e23c3c038871f0e4e3b0c3c6878719fa0fcc6c4407980c631340048cdd03e2001407884111e2d01a6676806919dd01c60b38eb91e1d01a6034800d00060db40048cdd03e2) (ReplayFast.packedGroup 6 0x85e0f4821685672b2415942c58d960b122d7cdd91bc611f46f6444988921a9c3054569815e3a8a2a7c0af0db9118e231801a89771bbc37882d6893b0ed41ed873f140511160999008860f161c2cc42cfa31a2dd2139c1bb12a102b619a82a50546199c1838305015905261a383db1cb205241398e6682930d1c1ed8e591f8e0f3a0a1c0590071038e1dd8335215102be25d80e3015e050c36c81b3001102be0a185af015e1b9a0a1c14301c60524570861715c905260a4814313f505260a4842f02861b9a0a4c1490be20b3c36686ab1e32091451d42cf80a6050c52741498292184c0a185f100a62bac528833f214e14743664149828617c40718053059e18e40a48563088905260a180e300a638b452941438c36188c0718053015e2a1c36186df0ad22daa057c5f1093a038c00e854f0c7202bc0a186210ac627e40a4449d893a038c217862a893b153c30d80e30eaa1ebc24b849d12d6273426f8b128f5f038c310ce2d0c411d5631c87550be1188630d805314f1153e07186210c36153a373c0e315c2184c56f42cf94a61fdc57440e381c6340c02985f1059e293c36186d90f5e1b7c2b187e1203a1b9a3d7c2cf01c6044c3a946e787e61fec74d40e38be20b3c373875301c6202440582cf048a1eba405c2cf0dce26743a94809859e014c52747d78352072a373d1330dcd1ebe78c89fa8dcf0b3c2f88feb0dce2b7c74082cf134a2c744fd46e780a6388a345c6431ff10b3e16786231fd615a45af466f923e32e465a849319850b3e89982cf1c5a188402986e68cd3099417c434f81d2100c41b4167889e2c7a0adc18d032610aa097c0db0675038e13280e280a7056c43e8053025e056c33786170c462b8435a801d0daa171c13f89e702ce2bfc73790eb1f622dfc1a7802308de03bc2a682fd03260644334466f82b621f4097866f0c362b92337c12f0cde2dac3eb8af28cdf056c09780530d16059c35e8fd71cdd0cde1f6902482b719bc0ad83370c2e2ce219bc623025e014c36a85c704fe279c34590eb0c8e2dfc57f8ac51caa142c22086c1066d19be0ad866f0d7a3f3c30b8b5a8cdf04bc029866f0d17279c36a827f21d6142c7e6801d14ce3bda337c6bd00a6279c36a827f21d6142c0978b7f0c8e171c3118aff1caa110419bc5b30b2a1fec37f415b825e056a113c2651f2105c61a68a128297099c12b803881c700742f080e30b92172c0a54143803e179405786b5003a177c35586a502e104c60418a64825f089c02981310c7200740978083075205bc0a18fff0345089e09880530c720074097816f0752020c593866f0d160cdc113466fa266014a113c2270d0d04c6029863913f22c5400e83a9164e17c40578ac10f0210743d7803902de04c47ff81a1034601f48c945f18db235da113c7eb21b2089c3374445815e00742ef86ab0b96111219bc63915720cdc2f84755803a02bc49885df0b961072113c0eb044d1cee195863d0d19153e2a78ae88c5718848d4454f8fae2d8a202cf990951014e20280530c362b7c43e84050e75097612e871080a710140298b80880b101425dcfeb0ac63fb2202c0530c261884570439587b20ffc315438f8a7a2dca056c70b015a1a121a8c6b70a5e1ac2140c6f71599057e15882d68297057c0a5425b8a9614c420e8550839f16cc101859a82e30dfc2a7405384b60a041d183350cd22f94029827f0daa00741a88171039e01f439a8405130a03ba197c4b11fbd0a06140832f155a1884547432f84b60ea413f80830cd20a84185832b048a006c76e8933133e0aac40d8a988503096c36c801d05023fac2b188390d6e059c1a6834f208a1112167c62112b90a060b883ed0752020c1404171875209fc36a801d1dee402c1c784bb0a1605c433180ef0fc601f433442819d3219a212ec32f21ed096e1ca86130c3a2e2c1ca861d0c422b9412d86d5003a09fc14083a901060d4415082c110fa0e5430e8b5f145e446c59e425b872a18744b786d504fe0ea41a8801d0502020c15082530cd209741ac82cf1c8a1d540a8825a8eab0e5436c861d0ba63faa0a5c14b0071097636a82fb05fa09721a8c35116850e565c287550c2e2e041ca835987fe0e8c1ac43958c2e2e041d48aad04fe1b54140834d06b20e541f6801d010605bc15082531a4a272a13dca5f1f322bfa131c27b04aa0a82068c26301a11d5656f862317091d4e751880b15bd118e1a383af197501e63aa8809212220343a98463067e18741f986c30dbe01e456c480d952227f41f9833f0d8638b403c8ad49013202454887531d4520263aa88091d46202e30e8ae490130fcc576877d1a4a269a3fdcadb0b462b4a3aaca510eaa3a8a3adc64b0eb51fde4ff8b1d13510ca678c8a4286370c6c19480ee8fd7036472347e781fe3eea0b3c6ab02cd1f4619987d08a9b47242a645b1a39216c2048d1c9012117e68e485f88bef47242fb4153a392054a222d1c908890dfe8e4837e84a74724129441da3921072154d1c905511f8e8e48b6482db47240b640c5a392031239ad1c90e691f768e4898c8fb7472481c47d9a3923f8206ed1c901b91f468e48f4685674724159432da3920cb23ddd1c9171104be8e4812e8f6347244414149a39205223d7d1c912a50b068e482c08f47472454e47a1a39242ea3cfd1c91e6d1e4e8e490628f234724826478fa392))) (q (q (ReplayFast.packedGroup 6 0x8405a402582b20ed4012834707b60ebc0188a811722284c5c640319d020f6c1da8e59068e32ec7338a031982110c0dd82c1004a04cc1328245075e1ae41f186d308520ff47cc83ed0dd20644018838b010a1c021f1c2c707c61e9c7784443876a0d1c65d8e5904aa280c1ed834087c70f8c22184ab22fa2e1a1f1c3e3164225dc8cb89d8880b1bc458143e38bb61a542dc854716990ee628889428763014c36e43af86760dae0298ea286cb09bc2dc85f4869f193431b43419446075c07482b506450cee1da802486470f3c10083d4850b03b414243098aca255a164c5770edd00961ed80248467270c01c40258dc200920b3c23302cd09f6076922a84172d2c8ee41b38a9214fc2a14157807e1f9a0a4c0b915ad02ee2e6844880f322942d94025804a33041f1877d069e01e401a8347076214d42ca833b0b6500960128cc107c600d43be8347069e13041d8807981d20522012ccc107c600dc501877d068e0d3c03c80251d2202ec36881910365009666083e3068e1ae4012815708820daa0abc079004a020c66083e3006e1df41a3834f02ae06ce164832282af01e41a7877d036609f4304402580f233041f183470d72082c1a08cc107c600dc1a3807904160b240ab834f140639643be836503220a540c481770d0e191c012830912f6480c493430987720c240a44025907200942fe436599820f8c01b834700f2082c164834f0efa0c8e151832302910d0636b8f9884171df41a78b31029106ce331814880f31df472c824519820f8c01b8a030366055c1a3834f075e0b2403c8463041611dc19dc0ed0291082e2318133067606441b2834115be082c7c38ae0868310142fe856506822c2c70688e486cb0d942d78405891600960128e09090e38021a0c49108fe385219dc33b054600c41b284050682044443844058ac615242a2851f157a115456a436595962b3c5469121149901e666083e3068e0ebc0ab8e59048a06cc1a786b900f2020c36b840480f3002403c857b04be25ec2359091170d01e603c8364875f055c501813319820f8c1a386b90b9a0ebc23186d11c9a1ac47cc8563032200c428e8545158d09f613e8148875f06cc1a7870d0efa1ae41d744298af224421f0c3e108522d1a235c5dd21220f82231c0830af212ba214c44f08a62c821f0c45108a62c221c0ce1f15cd0cee074833b070101e603c8a9707e62962097c0ed025d0ee635f891914850cee07480d706750ec60de86fa875f191437c434f801e020c1d78cc10efa0f8c01b834f08de40ca1a7c64f0366003c48484630efa0ebc1f08cc107c63964501834f006a0d1c73381bd076200dc099808308520ee4057844308de0f3c1f691cd08d511be53a8e75054511ae8128b908887174c5a98b9f24762ca2214c00f01060ebc23780ac877315a4231877d075e003c1f08cc107c63964501834f006a0d1c73381bd076206cc484864f0852396412283b888530ebc0078083215a37c42b481b3075e39645018133048a2e1c84386e716dd0ee61dc8b86876313041d84409858e37e21dcd0870bba2c8c818845516910b3e167875484d709ac2cb43b180d20ec427242cf859e18441c7436b88d6110c36b86b086cb1d4c57d91bb15e9059e0b38b448697276430f89de833f350c6e383711b39053e2c08cd0801f0ee424e819f0852053c1d783b9033e0f84007836b06ca0a541a58221084e23b40d043b9833e102438483b888131024214c64f0af510260cf814f08110ee6110814f0851067e327819e87633b74777438ba3b22bc21b1c3171d5203cc68a427784ee17ac2f68de484ef36642f48da4844b180482f419f86c60f841d8819f0d820ec438583e10d86280a0cfc3b106c6067c1b183b9028a0ec438583e100b23bcc2658335044a095410e818d05463eb441c846f04ee0e2c39f866f015e128c573446f87c23bcc1d8833505460c14265821d0e1608940a28cc1058203bc237866124d90ee61d8870b07c20d9435483b9085208742bd860288530ec41f0842908551b061b581891fd1180e7498764893b0ec41f086eb213a0644354902e86c70ebc24e83e10d9a0d8c301836b026615a436f4603893a1b341b1857b04ca180c39f4363893a0d8c3608ae28dbf1b7c5b74765971e068a39fc3af1be512762b4840f093919be1a286b90eca3e6472b442986ca0e1c0ce4277854609dc214423d81f60862018c66f006107560ea823d016919a62ae8de4893b0ec439f849d15ce2e4c2bd8839167e43045c38de90cd2387a24ec3b10af620e424e473f87621bac1d890ad0cca1cfa3aacb5f0b462de239fd1d70e120ec41f0909d0d52398c1b2818d032205ec2188d6b1956351c76e80fb03ca345c79582188e6b37946d285ed1bf51276163849c8dcf193c36fce9716a11b365718b3b0aca2d72361c1891e011b065ae8b3b233e2e0a33fd1c10bad199e3f1900e8a5b411439a87dc86ef024c04782dc85df14b47e28eb11f7e0bbc33f416587e205941bb415f806e0cac129863d07ba057a315c6c10a9d188e7298586893b19946fa43e3868e1272131c39d04c5029e1f180a68bb304142ec409d81e602722f8c1030be1085e08182168847172441d4387870e108a014c05f00510d0e27783428c430174458452185d21482008c1e90021186e25090268c2f314c3ed461381fa3c522f8c4f11ed1) (ReplayFast.packedGroup 6 0x13cc078802d1b22043c644805b0286229a016c003079a363c04583c91b2a0bb40408da103ea03c40eb8c89021a3584069802c83af36740408da109e618dc01d831680c7018c6838d9d01023684279863701e205ce6cb812989ae15fc50240d3810236846ce86370ed61ef478586fd0ce23ec46d240639b3a02046d0800301e2041c0858109191236446b0805b01a60e1c6ca842708220b9c10b876310e6018a069c1091ac2041c0788d3f228e1d9c77482c0819b15f48864081810201f4644408181a6358406b806b025234fc0f282c10e4a1ca43b487bd230602046cd8173019a341a0b9c1c703ad02066ce84ef010104a600180d702520d340b940d39b2e034c06d80d90f26364406b87871a0e043464480030d521abc31b8d9d01e2301426b85931aa63e2c21081c5056e0afc6908d71024601641bf822708661744884459381ae036406d87871a0e367426b80d30f2636440868c890c6e108428dc0030d5a1aa43578c050576197c6c742c1991218dc7894161837e00940b0400380060282092c4af1ca9000e17480d301b6000c06c82c11ac21e4c6c88125191218dc35f84208583365c0928c89007618dc1d387290f7a1c843968d9d0006035c26b8a05083a450432041d78bf23482092c0030c6e367407880d7020e04346838d611b2e135c09281bf038e070c6908d530bf2075c6cd857d09de0b048864125820e341c6ce8d9709ae043c6c8863701e2281439987bd024a146a269c55702ee34fa07bc1d71aa502860508d06800736840018d990142341c07b8d61021a322401d8d9d09e618dc86d82e98cc6367207bc08700c23674279863701e207a407b81590e72050c644810f024a364207bcd9d09e60ba4644810f1b220b9c1718d951b1e19bc3da872d1b3a03c406c866301ee35c47e382b707961b0405142e99b3a13cc31b80f102861edc33441438c6e194a092c6791b45028608581070545000e6ce8da109e6000c6838107021632246c8866f0f6e3ba405040039b423674279863700061cbc3998ee90f7a19bc6c8810f0bd1000e6d0800309a6366c21f80d30b263224087810d1b22358417482e31b4a363c2da84cf1cca03dc8a08d711a42049411b81428b27367427986951b2204442c946958c6e19bc3db86539dd20e322c9c4d31b363674279863701e230146b086950e4a1ca43b487bd0a2a14642678e410ca63e4c6d28f9f0b263b4c360c1c31aa51a5631b838c89a73674279863701021edc3da8ee90f5a134c6c8810b021e17a468344d39b3a0b9c1718d951b1e365c88685810796354a050cb2f1b2d020631b8d9d01e214542698d07021602846c840039b3a368427986370102341c083810b021236440508c891ac2367431b80f100b61edc3d98ee90022000c037466f8c6e02846ce40819b3a3684279863701e2021c0408d3f00ba07cc3ea866e810336746d084f30c6e03c406d80d901a602046b0810d11ae32246c8803b00de1ca43de80a190c2368a040c0871b3a3684279863701b21a54008805b000232240878d910102366c05086bf856e0afc15d8d711f8e363a040c05b1912020472a46958c6e3674078866f8f6619a628a866389ae365a327cd9f0c8b12446cb46419a4217e46cd46379b3a368c2498d968c5f121c6d14603830a34fa2fec49b1b4517e60df81c31aa604846d545e9871a32222eecbdb0df1176e8ad8b388b9b19946fd45af8fc60a021edc5651d290dde2d780b307d61904130837723f20f6a2d7c5c91f5d15ce44c854c8a970a9c4a74545a38618ca29fc0fb0ef114466fc86691a8d132e496813914d111fe2a9847f07121e943cb856e898b16442624345868a28e2255c0fb1e063c4a251c569151112762be85aa84bf20e42bd825e89170e044c7446f815a1bac0cb884688d71b4440944698da227521a0c3c1068109a64f0824b13210966134825900710aae497899b05562a2a22ac94d12e111263d183d68433040c28c8219061e104a16dc2e52259093e12782da888715a44e04431846e009413644298aee234c35386e8883b13bc268872281bf3b3c761855d09fa037c6b6441794ba438a204c6650b56270420443e38162206a1edc9f1007209a47f843b9927a0ee44b743b7854e20ba1dac63913f22b042118038875f25d4211841d12610e761a485de87071b4c52d86e4870326fc09c891486f71bbc37b8430868b29043088a3c86870e045c9402f805e00e21a0c5771c990cee2bb8e8c85b70d3429640938126023c16d42f1812611a2164cf1d1e2103f608280fd1949047e1f283bb023d0b063d58ec0836316e40d8426588ca11d20afc33517c900be017815e82930dc40a4426387820b2212ac5310a9508ce3178572844f00947af4029809200a20acc1031001054e21b834282930bc41bd4145907215ec0a240a181f202820a2c3a91be5047e110843081a306440a440c983e60e0a05dc7d90bf102164e2809b1619009635c802519820f6c1a3833b073a1b5413f88051d263e4408f8255082e054c7cc80ba804b03241db80250d720cec1a286d302b203440a28b030dd20644131808482b3032419d86d3076e285474940c98676032400d833b073a03240ac80250c760f6c7c882551d260d1c66083411cce04844cb841682b30ebc1ed833b044e3e441228b87172645f45c640858dde01a484482328063)) (q (ReplayFast.packedGroup 6 0x367400181bf1d1e043a04ec0f900de3684644801d013a354c00181bf1d1e068a04ec43f003a34840e280c7013903e60908d970a06367c00e8d211b3a000c26b81c51aa605f469f80f91066368207cc0f909e6155408541219b3e36646ce84851b32367c00e8d211b3a000c07c81bf038a354c0be810f9a7e0074690810f1b4204462c8902b006a394a087c557022e13c40f980df02d21ecc3df851923ea15ba04fc01d1a42025e0e3800280df32240798042808f142421f84cc8087367c00e8d21191200f46ce849f00de1c7c7618d970712027c6cc40159d86366c28185071b3236942a9867308ce17bc36e856e800736746cb80451b3a365c502872f0e8a3e2c64484d7003a348402180970006367c00a813d008e36642528e5509ca2afa023ca050e5e1e6476f872b09ae021c0308047086a081422d870f014309248be4015803a348408b860280072814397874501f215047b380150005027604a801d1a42010c1c680a1099e3904262857d013a354a023c4f1008d04360cb8d60808f135c23e80468217021c00e8d210002045c0f98ed7139e0b843a780910e5a45046b0409d803a34840e281190e3e1c843ac872d035a007469081c5000207bc0f68da11b2a14143d0878f0139039638390a081c304047a040db8aa615743018d9e81a70074690820703fa080c69f8d611aa607048a340cf965e3c7420e409f895e027a066cd9f0147125c6d1404180820e9a04ecd8f013a3642050c38d01e63e2202cc2e101dd007600e8d9680a3040c164401d803a367c6ce805108f601646d084f3014635840668d3f02ee322459782130e5206fc3de80a10e4503360f4810309e6155406685a90afa033c6a9811d0b1e3bfc3ab81bf0f7a028428a40cf8242033c05081bd0a2a08043db86211b2a1d441fc816a819f06fc0e981291a0d033608187c50f9e1ee43b58515019e451a051cd9d00b23684279801d1b3e05d469f8555014607cc6a981af0afa16a40c487c919123ba459740a380b2368400e8d9f1b3a05d469f858f1cb61c9459781891911016602c8d61031200740518d9c80b3007402880591a7e05dc257405980a201640418c8880b3058c00e820d00d6069200ecd9d00a211ec0008563031a06440bd8d61191234fc0698d991b2e368c597801d0e3e1c9c77487ab0f1a036c6d080cd1aa601646c886791db636541c287851b49036e59787290f7a1c943b4810309e6451c39180cf837e0282066c5092092080c6cd80cd0b59016659787210eda1c7c767801d008236640f2805b02063014044811d06fa3b1c36780cf00221f5427a84ef1b4a366c7d0843f01b61c4c114803900b205346b880a120e1036e21c8560819f2cbc38f8ecf1d8e1ca43de87250ed201040f280cf043200041f782ed1c6a06fc0e18d070596214a069c19108be12a402840a18002133c26b81a71a0d014602880a1031a3582050c051032232246cb80a101b617f406940db9b2e000426781a71a0e135c6ce40d395a6365c06d843501a5036e02881911912365c02080fb00de1c843b6856302663a5c22c40a180a206446448d97037e36740508f8b1a0d02860df81d31aa6078c0c8810319123dbc597405180a2028441c8d9e8143367c6cb80a11b3a124456980a309a636647268f70814716ac2be8c89165e1c7c3d5910d1b3614143b089730b6502866d086d91b3e365c23f8d991caa366c0508c8909321fec2be80e51b3902866cb81771a7e36742aa849115a501460288c891b3a028406d8d991b2e027e59787290f7a107405140519b3a027c6cf80a10c8a01440a38d9d1b46038414a8d910cf22b943b780f78ad22b9a070cda31b2e22146b8816d0baa2b7a06dc09f1b3e367424280a1180a2b4c2a985571b4234fc0aa8147040e3de444285ab0a5e0d342968ae10b6614346d2865515c502867f6809f8aea0284267809e814336746cb80a10a7606446448041165e1c843b6871708b2034e6cc8437014739546cd40a1892a0644644409f9b2e367429d80a11b32064472a8c891b3612540208b2f09a210dc04f40a19b2e367429d800108fa10d40a88191034e32246838041165e135c04fd1030e4102062b4857080c71e3c151404781f2038404f40458926368a01dc1811a7d00b627a84f31b4a1eec6d0400389ae011a000c0a1010236840018d611b3a13cc31b80f1010e0ba428a87b50f661ee43968769005a085c04f8001008a00ec0088d7119120a546c8830d014500b60318d210006358401680d7037e070c07b40639b3a02046d080031ac213cc31b80f1038e05ca001c0811b42036c06b80d90f0e04446838d9100063484031875d01a6146c6a981ef038a04640d540d380c61cbc06b80d901b61e1c6838d9d1f4e365a031c0d701b2036c3c38d07021a050c6444003805a02046d081af1aa607bc00180d701b2036c3c38d07010e0434644803b022236446ce80811b4213cc31b836305ce0b8c6ca83c71b1d00b6031802d1aa6034c68381c3038a3584690810d0222042c02c829a8217000c031802d1aa6034c68381c51a42048c040913102c1034e0408003005a44c46a98063037e04246b081c11a42048c1a38378805b36740408da109e6000c1e48d95079a07d46c7802d1a0e041c0858109191236446b083e708221da411e402d80060f246ca83cd1b1e02046d081f51b3a) (ReplayFast.packedGroup 6 0x6fc0e091ef1aa500c600880cc802700446cf80a30022367c00b8d95002600b60818d9c8027000c6cd808d03ce0bd40168c89086e0074690854100961ce439b8d490e8a1e6476a876308b2133c26a8d07009e3ecc05c81bf056e03847b38d910026419c13c8d8e805b016c24c80fb1d92010200bc0111b3e36740008da1013e341c04787851b4a193c08180171b32000c6cd843b1b4619cc81f8edf0f6e101a00bc001011e1e146d282090006366c28480ef0f220bec6c78d910cee054c6cb40119b4200446cc80170c5e367200bcda11b2e000c6cd80111b3213dc00e8d211b3a040c26880cf0a2a32243da87b90e5a1da48a08d070c4a06fc0c291471a7d00460018d9b1b2e367400884a5002b033c64440118a1211c42208003001b073c2d54003803a34840068d610006025c6834003802236740068d61005a368427980171b32040c2678003002a395428a84a500a23222016c0171b3200346b08003003a348472a883308f612946a98c89083615f40234017801a35840088d9d099e00746908d970076354c044811903c607040218059002e00b404a800105c203bc1048d9505da0b9c6c882cb00620ad202cc01d001a00ec1ef81d8808711f4278843500c2040c02587d50e723c8c75f87410f2a3b7c09e845b0142081201dc02d002e080c88a4017802236746cb847d09e200346b08103099e368428a87b700a23b7c00b8c88805b00446ce8d9708fa13c40068d610206133c00e8d210a0a12fc6d0802d03d2085428a81bf03821ecc6a980df23de34fa008c00d1ac2365c6ce8103002213b428185050a0e36646d0802d1b4a11f40f48215037e3ecc6448fb700a219347854011807636740068d61000600746908015002236647208e5521a215f42528d5308363222008c03b001a00740218c891f6602e400880ca808736746cb8b2f0e4a1da42788061007600346b08103012a0074690800101a603bc1708043222a354a021c08903c6070429f403b801a35846ce8103000236840f4802d00de0852016cd9700061d9c7748b2f191200b43368d98805b365c3b38ee9165e322476f8da1002f036c1cd40159b2e11ec23e8e551b3100366cb8003012a00046ce800d19122cbc38f8759002a005c6cc8503087e00b4077809103c216846a9402d812a000c6ce800d002e366428181811a7e365c6448b2f1dd203a46ce8c8901fe016c00080631b2a07c4151802d0f3e229c6c74017800600ec2788003002a365c0068c89165e1c7c7678ee901fe016c0008d6d1b4241240628d5305c202240f58738802b00746908117007500360cb80039b2e00540df800d1aa6000c6d081ef003a348408c8d9f0a823d9c3a0874b0eb21f1c0d68d9d0922168c2b64015802a000c6d0800d1aa6367c00e8d210aa236746cb84910a82005c2b685710aaa1b6469f845502fa07046b04017803a348408c87c10f7e3ad47678f671e52070469f817d1ac100560018da100863672001c01d1a42367c00a84cf1b3a365c0018c89165e1c843b68e73024a3662001c0150006341c00b80b3003a34846cf8d970a82012c6ce849109c2133c0068d53023201646b880811ece1d2c3ce8da30baa1172040c01d1a4207046b081fd003a34840e08d611ae2367c6cb85410aa200046d185e51f5a17540578b4680b300540018d07002e02cc00e8d211b3e365c6ce8491001a354c0008edd1b22368c33c80590382358406287eb0226020c57240599b22000c68380151b3a368c33c8017016600746908d9f1b2e15042a8800100b225546b081130fd6031200bc01d1a42367c0018d07002a365c2a0804b1b3a12442a884cf001a354c08c8001010202d40df8f6700b21d043a4874b0e8e35843bf87590f1a1e7439280c508ba116459782e10ba2005c644809d052a10c46c88d8f1b4604141cb8679082a0c6204ec01d0006341c00a85511b2e0004690800d1aa604642678d9d010202d40df8d9f1ece012c24885410e961e7422e8d710baa368a040c01d1a42367c2a0804b0922013c02b8c891ae22cbc390876d1d6a11740a0824b01ce268a00ac01500463bea00acd970a0a0074690800d1aa604640018d071b3e000405b81bf1ece1d043ac80591ac213242be81ad018607ac3a1801480b300746908d9f001a354c08c81e303f2367200acd3f02fa3222006c00d1b4200540df8110802b36746cf800d1b42365c00e8d21002a34fc08b8f670e823b0c77c88331b3100560018d07001a368474781d11ac2365c6ce8d9f002a133c1b38491003a34842a0804b086610fc22c8d990f321edc2f84015801a3684008c59110b100366ce80031a0e367c00e8d21010202740e88d6103d2040c10a87670ea23ca469f81ff1b2e040c0f482150ed61ef43b387c30e8a1d8c04a84b1003a348400084911ece3c2c005800d002a0164008409d810236740218d9f003a34846cb85510a821244041893a8103000c6838d9d0086367c279801d1a4206fc7d984cf1b2e1504248809d0a2a1edc3e18080813b36746cf80031a0e06fc25880431f66365c248801d1a42012c267871d09e606a406080bf020604146b08d9102fa0b2c76e8d3f1b1e35c42aa822d019239c42c44043991203fc021406f837e3a12001c01d1a42000c04b8d6080070074690806f1aa60714001406f81f201bc6d08c891b3e02746cc848d01e6)))) (q (q (q (ReplayFast.packedGroup 6 0x28bc4c38a2d005628aa042c569146204b45168013145e0164514864b130e03544fd40598ad228c402c808513ca023e1d58382810b28b40098a2f0ad228c402c8081a2b61c644f740598ad228c41e08a2b14321b2c0098a2f145a19242de8569146219946fd861913f608cc00587010c66147c1f682a70d360cf429c89ef00b201844f24013802628ac2b484691461004e04085691462004c18089fa8027002c3838a191d4e0f6c50380130acd02062b48263146101ee8fa8a2a80df1144551901c80c73ac433d84d10bad018650c806100ee018c005812d13f64304162806e80ef28643158a3080df28a436d8a2a80c728643158a310d8e1bfc2b3852f00b616dc4e44061945a018c00580610b6e1a3c2de86ff0e0228ac1f989e50daa0d341a8856680c7281c90189e50ad228c450c8ea7025a27ea030ca07145a286436391451442016e37f859f065e18c202cc9ef00af0fcc36480518e02192c516404f8496111a025c32705e2103c8838a3f20660d641ca83ff07460ac4213804b009e02bc0988144809f199415b82c7081236146dc8dcf03760b9c3098cab010601dc12f87d92001012e48d825a808b28ec35289d480871c1c23c4041810a258201dc01f0c4500b61ee81708043132c4f5401f8c76138c009855f005a012c00f86f100760104012801b097e0ed4378858700460d9c38385690042288c19e859f096201145c686c50e060fb41e982a70ad22e1c7df80428097029440d40458de22cc406e8209067100b6012802c808300948048155005b18ec01684e2807700cc139403984ee14aa016c0130de2161c2af84bf09820d9c03887a307a1004e02585850b1a00b400f863b007201040098367097e013c01d86f9008a089c02b881a809f08dc8cd404b8c7600e42c385848083010485192430769010631d801f005a095c8cd82670082157c2fb4041884600b4133831516ee1e8c1da81bb0b360f5c25f8040805b007c31d802d0d6a28ec56086ab0d5a1a942e5919b16ee02ec0dd92430b360f5c25f82090ccd011e3d8853880631be435183ce805b1614016863b007212fc2c3859100761be401880458b0e025435483d7008308242d740318c7600b401c85870b2200ec37c90d7098212fc04a84b1003e00c415485af04120f5c22482810c761a0c323833d0ad2081c2cf881b0e3a1364804804100f612a42b1845f22ba010c758863120f22da2021c97d145a46ac5a840418d5a23e44a3403b8dea1a8c1ea4031897e18ec3d4402d8c761614018802c80731ae48794031878a164437c86b90b0d00b600f85850c7600b42c6859f233608fc341864704d6229437a86bb20e900b62cb85870d4243ca00fc01f0abe00c4016803b016602c401c8e31001900ee1958949005900e61ee859b0d5e0bfc2fb401f805a0f7431d8591097e00e400f86f880730f7435188a521c60f543c880ab1035007e195801f0982025431d8253005f0f7416f84bb01620ac401c401f805a130425f83dd0066007c0388616805b00b492190a30b2a14d401880b1005d00c631d84e6805b00942c3401d95121844542401787b20abc20083d2802b04e44b44013806e008c13640118fe60d12005c0150016004454f400b802e005400589b70026298c5408b3d005a2c0c68186ef0de2007459b402d802a004c5318a81167a0eac00b8b390c9a1732009c031167200b400a83c1001626dc00986e48063005436883c122ba3a4459e800b136e340c59b80170dde1bc400e402d802a1c1c8908b3c803b1d6c59d4017802a002c4db801d153e005c1f683f314c62a041ee834d06062cf41e78b39076e2cea00ec0150023002c4db80110bb5005e0128a0f002a005c00e8a630756104c380830b0d261b141ad8b39048a2f2200ece9f002f005400589b70c8e08d42398b3c8017005400b8a9f220e298c59d86c900162cf43258017153e1c042ed83ed105e0a9c48e85388017005c54f801d14c60f6400583bd22b611ba005c6c90015005e00a802d167a1c1c0128a0f002e298c1f986c91e323bd4380824b0616191c57b8b36805b0c444548017803a005c595401d9502005200bc0170c562cfa00bcb3d06220adc36983ad08260fb420283fc802b15a459f401380221b4c53186c5153e0fcc8908b3d212a08d2008d23302260fb48dd8b3c8017153c59f40039fce3732000cd9d0006366c6cb80150002367c6ce80031b3600746908d97009610dc24884d10a8211643cd87971b4602bc2b84001821a365c04f8d07000236740018d9b09f207a426880cf1912011408185150f721da410a81bf0c4900060018d9b000213bc6ce40019b2e00446cf80a30026369400b8d9503ce36840018d9b011a007469080010016322401e80fb074e00c439282ed0ed2034c2d8400b8026369400b8d9500223684106801d000200b4005804105da010c2d8400b8022367c0018d9b003a348402e800b1a7e36746cb854109a200ea021c207034101066d080131b4a143400b8d9503ce000c6cd808d003a3484000873d0f1a027c683808f009e01040df81c1016a354c15b820301de0bf43c48d908083079c0018d9b011a1f543b18fa51b3900c602d8ec9074d004e6cb80111b3e000c6cd801d1a421504009805d001634fc018803b09a2367201dc0031b3610dc00e8d21009611643ca879b0f561d1c25b813f0afa) (ReplayFast.packedGroup 6 0x20407b407b80f6031c1a685e707161b1438083ed0bce0e2c07b86d306da1b141d5803b0722027c1b240c7804a003c0168a2c80f72a0407b400f81ee01ec0228ae5001e031c07f9121149d03fe07b804515ca2c0c1d586f1124a03dc36983fc818f01ec00780f7008a2b942e88025024a260203dcadf0252203c03d800f01ee036c4c88a8115ca027c091864d0cfa46ec198831301fe0fdc75980c681b71b142dc8dbd2406422c1f989b921f2105477a811b0cba196c2ac80da82532b7c03d824b025203dc5408f19149d01ee0078025130201ec572809f069d01ee012840f00c603dc3838a8123b627847528647039a1a12007c00f00f504a604f81b080f703dc4cd807b15be00944f681b10496027c540832880f701ec07b85d100c600ec78c82450bc61ab43528a9314261bc48ae41238b72193436285f309fa43fa031c025025203dc0918ae500c6003c51689ff1502476c83b412988d603da091c0250dde048c0318a2d00c6278400791db0c963a7a031c00f151e1bdc07b806315be2624572812580ee00ea031c063134a03dc0928ae515022c74527412586ae018c37b86ef024a01dc091899104d23494710835b07da152a092c063001e266c37780f7163a2c0c5214063801e1bdc37780f720062b940318a9300ee2c0c52a40638dee03dc8018ae50c861bbc092806300ee2c0c52540638dee03dc8018ae50c9604a42dd806282531bdc07b90030dde027c8af8ae0824b003c5474123960603da007cae3024603dc8ad8ad3001e293c57085bd00a20c9487a8ac68247441c07b41218d8a409203bd12100ed04662828760818307cc2ae80c0822315ac005410f8b8216fc00cc771003104368e88970808b1c1c086804505261b94352910a821b1c1c80740dda40643e428083f3067e104c20a8f191cda04040f480dc821715a45c640ff8d8a193430885b922fa0b6c2fa4087820603d203bc08700ed03e604382d281eb021c3bc4029810e00a2079c0871e19039e043815881c3021c29040df810e375a06ec0872225036e0438da681ab021c87440d3810e41a2066c0870e25032e04387d48193021c39c40c7810e1cf200cc0870031031604387148187021c76840c1810e3b9a05fc0871d5502ee13e807081734284377911c816b02d415e82bf181902d65fb82bb17f102ce0578626815702ac6dc86791bdd02ae33986751b65029e6fb85ed1bc102364bf864b12f9022e8d586992395022616185c30c69012e130804a810f15a4012808b0172029c4738263068221e446a864d010e21bc421886c810f022c01280b911ce15dc0468089010e282c806408b816a2054043808b1fa6009402888e7078223840558e91163a1a9488588ce81572384540885a811b02cc04687ed014e1fbc05a87e511ce2a0405d408d816600943f480a70fde02d43f280ab1e320c443ff808d0116091412587f9147646943fe40ab816602d405587e48177401c3ff40b98166029c04480870fde20ac7e8886a816b45841ee88e7016a400c47e40b587ba239c05a9003011a022c7df82eb11dd02d638388e08167239c00d83eb2006023404588db1fe62382055c08701160b0a053c0a701120234462858b116d029e0448087014e1acc384902d004a01442bb800b103e39dc3fa40a792020094055880707ca0224046801b036e005c0539015120a183418386a317d2229428280dc815702ac012884c815702240438fd1116611140e540a593d20142051cdb11b8a10446b240a18f620f4201bc47508ee00dc142409f8c221854572409d804a016a04bc02500a1021630e8b8c81031c1c39d407b804a27b203bc3f31dea10541898076808f102c02340698b8e4002032c875075d016e2b48a4080ab01540ea40538d9e059201dcadf149e00ec03d834d0d6a016c88585e10bbe3ebc12b86f7148a2b4c032805305060e2c315884315b9019636a827f04f5014e7d785e1017a095c133824522160e2c332857306ae0d8439883a91bf6376c68b805309aa248457c405b80f60d3435a86ab0b6e1a942e385cb00ca0e2c04285e50ad243bc37b8af9171a26ac561883d0d8a06a44de8add0506250404d805b1fa22b42032c5c90b8e1a94355834d0c720e5458a8e29085e09141b0813300ca24a40a5856902de12e457c8b8d07320f0c5094065848a0c2c149828705564924032403b95be0d5c31f80810b92025c58a8e29007601a476e84e880d301a4807409795be293c040863f0bca02162e3866507161a9403d834d0d6a098404280971bf636e40298287171a0d2439a409785260a246e08053171a05fc07a40858cca0e2c572809707460dac04240979bf623cc0298085952e0c444d5408190762b7a03dcb030dde179454083ab16061bc41c1838b0da6091413083fd07da0d6c349870080ef0cfc90190f91e3239b428081e9222501be53c83f3155d01460288061145e044c0094061945a004c0308a2900de28c4681807a80df004c0308a2900a20c9c16c82611e9901862b48a311432018435980510e1201dc503864b205245144fd8a210dc601bc8f28a2a80ef01440098643218d018600590c113f62424028c9ef00c227941f986c900ee01445174061945a01dc517864b00c227ba03bc077150227bc4f2801300b3433411a40138ad228c402c8a2d002628bc042808113c9016602c8a290026)) (q (ReplayFast.packedGroup 6 0x19c78c8a8480e31ae40284067a2fa09c433c8c071e32019a02dc03100220a8c1d4805b0d66128a02dc031002238dc35986b91e32016a031c03100220a8a01fcbb5007e2ea401d800f032612ba01fc07100c600fa038c03b095e003a031c199176900fe099803f177200740088bb105ca017c5de803b175a039c5df8063099e134426b8bbb174e025401d800f002200c437a829f054612bc2548187087e434411d85ff04a602f2031c03b007e2ef40088bb100be00741728bad01ce2efc0078031054612bc1d483bb030e2eac0f280e1178645ec5db84eb06e2291a01fc01d177a19e45e0403b80762ee401d8bbd09262f0201dc61b1862018c6204021802201fa00ec01d00622ecc0088c030062306480f8c15032605e40c58c1b17ba2fbc62a81e5082601d200ec03117aa15a401f801d0d6e002a00ec03117661adc01d86b90d6600840188c19203e00743928769182a0eec25a841307e2106410a813900a101b635a86b30d6e2db45a3403f8ad200ec0188c191766407c376811f0d6606fc00e87250ed22ad453f841307e2085420c403b80620ea460a401d80622cbc60b401180da00c435a86b30d72007460c8c41002202bc05980df0076092c15c8b9f181e0c4471383a3156d00ee018806d003a310405982890dea1bcc063803f05ad0076036808b016600ec01f86b50d661ae40388011015e2e3406783a91e320072067c0af0d721ad435980110062092c5cf86790ce6199460f40718062307460082b9182500ee059806d007600fe1d48e268077022c018806d0dea1bcc16b80c7007e11ec01d403f806201b437a86f301160b5c0638c1d18260b8c0388c01007e3d5433b86651895031e35a86b3015e145a059c08b00620a92039c6b50d661ae40398ab6811701b41448c290d6602bc045407180e20a245da4071978202bc35986b500622ecc5de8679018e2e7a036c0b300da033c03886011882312c0788c01051230a2078d027007e392c39487bd0bb101c60368070819f01b45e04071946601c2059c06d00623072036c0b3006201b41448c148167033c018806d1766306425085e717f20e7c39387cb0165033e018806d17663064250800f0ce6307c30084a880db033c03686750cf2310c3008c35091e01c6254800e80db179c067807108f602cc3e9806c81bf2fec1448c2280e301c400740cf977a19e40678feb177a19e435a86b3173e2ed414480c6819f1acc35b85d2810b184404240c7975e17545dc40b5806202d45e78bcb05722f3204fc2090819024600786b70222256a03fc031053d01ce12589f4803b1ad4359801c80db1ca41d2406785ca01fc72540558ad22d4a018c031001e019c02a806d00c62ee2036c299184600c414c8055011e003a02ac05500cf00c40338e5500d6003c03680718942018c618406d987a31040678c3280cf01ac018800f146600c400784a1091e30d2031c49b09262ef202acbc1053230a2018c0310dea1a8c52240318d661a84018806708da018c281850900a9019e04184a880ab142c2ca856913820b1c624403180aa019c01885690fc61acc5c986b313821ad418d86b90d6e01440058ab5170e274c03b8d2514fe3d141f6871112e100c602a806701061a8c37a86ed0de616cc5df806d097a30bc01886fb0f3e40ec0788be318aa302c1468c2680db0ea461340678d3a019c1d4811480cf035c0748055010611ec3508067051a0a4c036878f1f1a08241008597013e082410083ed08f61ad43598bf517c62efc6238c0b17fe2fac07d8f13007e08ac08e871f0e421c9c79380df1d9e1c6c3e5836f06e60df4294856900e501b6036807080e70e841288ab71a4a18a2038c6a30dea229435186f5185e2efc6058bff007e08ac1e8807320761c7c5f18ec5024d01b6350859f013e06e42cb406781ae03a435986a100ce1e4c0488597088601c2033c06700da01c635186f5114a309a036c6a30dea1acc1e881b90885019e06b80e9010611ec7c682010d661adc35c8bb517e22f7c5f380fb1e261c7c392805100163b3c1218ec706fa06fc88d810c80ab020c23d80550776020c6148333066a019c25486b50d423e4c2848595059e309a033c0eb0d3e1a7435085e708da182c48b82870a1a019c2ca809f177e311c61b8bff187e055c61d405587760ccc1938321081e1bd437686a10fa2078410e842b00e23e34100819d0b2e027c5fa8bbf17d612ac03681bf00aa2f4204fc6b30885023e2498c20811719941638c2a80f7195403d4081972a192c5cb407b8c9a2e6a031c50b0c5900ee6208bc1204e003e040800f067603da007c081004a018c01d8adf00f622040288adb00160db400780f7075609fc72680010ac608c4888907d04ea115c2268137019a1dd201dc00f0116020401289ff06da174401d408b8102023c07b4063810203dc1d5800f15c2018c07b80971c9a158c045800a80c7003c03180f70d66027c384915b1cee24fa04fc08101ee025c0078ae1151e24f40058e4d0ac64624099825c810303dc03d915b151e293c007808080a70fcc7368053082643e490182f30202169c07a408181ba025a03dcae1001f003c03d86c50bce03dc08992330716237a03dc5e701022b941c591bb07da027c15380a900f629548908a92813f003c1ee85e707162b9403185fb0d5a3ebc56f809f22fa499433e4081801e) (ReplayFast.packedGroup 6 0x5b20e0c1b91bd9003e23e800e837f121c00741bd890a003a0ddc483001d06e6244800e836f125400741b58942003a0d8c48f001d06be249800e835b120400741ab8936003a0d3c497001d0696230800e8347187c00740098b2e00220d0c599001106762cd8008833716740044199897e00220cac1b90011064e2618008831f1304004418d837600220c5c1b70011062629a800881f314dc00440c189fa0302050c3d90141017602e80f8814b0f7420b403b8b8e1b5401d4061814a05bc03041879fee40dc812405387e6014c20a418388a2003a0bfc42502d905f609283e9025905ce093824b0251019e0128174803f007c1f680250226058c0bb8e8900cd007e0be83dd0c7a499c00f8245012a10bc0b6811d2292002a00fc025003e0cac3438f6302e505f619582a7012a10bc0b685bb226e18ca0bcc16303ee04f20b1c1770042058c363870321f20fb44ee80da82ef167c299844282eb007c2d581738b0e1dea02dc05b01b505c63218253063600ba008c6c708261054381870102020c3c0f4801082df15a458d416d8ad22e1a046c569011902962b480a4808315a4020416b8ad2122a0aec56902b905a62b4838082cf15a48df41658ad20d0a0b1c569087905862b482c682b315a425a41578ad21f320aac5691095054e2b4880282a315a4413414b8ad223a20a3c569117905162b48906828715a45b841418ad229ba09fc569143d04f62b48ab4826315a4584412d8ad22982094c5691365049e2b48a0c824b15a458641238ad22a6a08fc569165104762b48b18823715a445041158ad2252a088c56912e104362b4897e820f15a448a41038ad227d207fc56913d503ee2b48a1681ef15a453440f18ad226fa073c56913a503862b489a081bf15a45c940db8ad229fa067c5691331031e2b48936818b15a44e240bd8ad2263a05ac569124502ce2b48960815f15a449640958ad22e42049c615001d02462b483431bdd02060da800880f701ec040408f8a5e002201dc34d0075021e2d380868117402400440838b2a002203fd131001101d6062878280e7113c00740718aca003a036cc750b0232da033c56915510016002824e80c700144e14059800a0da202bc005045d00f60028fda807700143584013863e0142008c50101e90026009801100120c94005400996aa002401d8ea7001d0026002800900221c241688b0e8077004448480139556009401d801313c600445408061144d004e012803b0026015c51340138022016401d8025002500ee01e805b007500f60088a7115020044538812d14e200f401d800f00220cec59a919f16ad00f6538803b0022018c30f803c80c729c401d806700c60c44008812d001e01b485f8b331cd62d52036c00908a2114c57e90051369019e00883ad08520022031c011007629c41d6841908261a0433e810307ea0fdc37e864d0ca2030c0008271049a03cc2d58db7051e329a01dcb7300760044022807716f100ee01d8a7080871864007403b80c600ec0088b79138e010c5b94063807600245b989c706ee018c007841f0ce2004468183ab0cca37b46f7861916f9018e096801080770adc00d80088063114c0074009804a01440048031002201140318a81007629ca031c03100222a040048a7100b7036c06e400980122aaa01ec12d001d00c60188b7900122aac012807700a100ee1c790f8806329c41a6836b0076259c369803d00620e4c8f7840507a100f601d8b7907da259432587010d8e256201dc36b004a01445bd833b001604e49238e8c80630eac4b3401d800a0bda004c01d16f61af41d88008803b441c00440118ad22dea004c56916f60c94012805112c629c48e8800a800b016c004800500221a7c34e803100760a443034009801e002461084971851002600280110d6a1a7c34e86b3007a016c00e8c450012181c1488c24807b00f402d8031800a245c01886f30dda1a1435a86b3001e00246208c3908fa30ca01ec011094a39540cd800f0de6138c35a86b30d6e15a41f08c208077003c00280310dda1bcc34486b50d661adc0049019189630746208c3309c619dc0b3400580b6018c00886f50dda1bcc007819b031e00145ec85dd092e2f5a002c0630022066c0338005165a00c46228a37117d00160318011007a1bcc01886f5000a0b7c148810705ae024c15b8183033601d400780670d6a1acc35b86a100762fcc60d8be11812173c61687850796165c5c38b41132500f614b8010800b0044031818f0336003c03380310d6a1acc35b8005137e00f401d8c45146e0d2a01ecbd301222f62002c0750022018c0c786f5000a1c740ec83bb0336019c01e8073012200c460d807105720f2c60840058022018c0c7819b00ea003c03386f50d661adc0ef807f016a00140368bed17962ff40e38309043d01b637a801100c6063c03a81df00ce01b40cd807f001e1acc35b86b904960eec50b892313ea2f1c1e5803b00e100160188bd317aa0afc002407f801e1acc35b86b9137e122c5ec8565138901d60318195002101c60188c2d183610445f9406780b62cb47f540639846016c007808f1851016e0418010807f1244007403d965a2ff201dc565043d00862b48b608023004400ec031146d00460188011053e007412286b906c2014200ec06300760ea402d803f003a00440108569048a00f435986b500e2))) (q (q (ReplayFast.packedGroup 6 0xac31f90c909c500ae008887d02c20f6404a810b004a05b40e1802b064e190c6e1402ba10e057401580e680970194008404790fa0242020c18302e500b60478082803b03a47434011804a0144008802d003a006c005811123a2036a01ed245002d00b6073801b022200f4122824b02da00b4005801107b219c409c899d015100f6005801b23460442016c02d07760042016c0df002200f40898041012e09141ec8395015e0cfc0164041802237f406f403d8022037c593816d004a00f407d811301e2092c07188390af6360201ec0df0022038c593816d006220e473480df0022038c593816d0062044c6fe8025066a15240b581b30a8619fc024824b048e1a4434c85230a4a070c0aa80cd053a057c3a7826f06ea03fa008c0470036004402a809d02ce46242b181431fda01c2017c031005d004604a8011004a006c023810302b2192c01e80e103c60182008c047003600f40208153020e023405984a700221b1c6a683f707ea021c37f4041804a002c04a8047007a010402581cd0252018c093813903c5012e0128047007a002c04a804b02da0144026804f0189013628f85bb0c961b1c4218eb10d361bfc258833d0b3e06840c381a90dee12b47e8404b804a002c7f8824523460142020c00b027a011c04a803d00824094363814c808304f404a864b24060fdc1fa802500a2011c01e84cf0036012c0d4804d0a3e01047e880b2809b006c02684a70a26143c6a6805b0272054c07a405b8a8e0d7434b855a809b006c0a8810702d23f441b08547026a3ff42a28099208e112c03a404b87da006c023803d009605a406781db1215012e1f6831101120a9c48583d7018e0cf48d5404780360014005802500a204440738f45234605b41228e28805f068c33f402d82de0d7a011c3ad004632a41d68ded036e3762011c3ad004632940d78c9e80470eb40d581b51ba5007e00f81b1037e329200fc1c1195100761ac9107022640cc0b08095054e012c0bf4017800a005c0ca80d701d60284357840307ba0f4c04a82a70d5a067425890011f7e05b200bc01f01b2001418e83dd055e347c00b82d5016e008c076801d008d007e002801f005a0c9c00ec005003a1abc02686ef005e0f248cc404d8d5e0f7416b83cd005f067477d8008805b016c011801f0d5e005c017802d01de02dc0c9804d05a900b600281131f62025435686a90d5e0f74016816d00ce12ec16a8109085a0f240ce84b11fba484c0e340678d5e0a9c1e681de80b70c9c002402f803e1abc00283dd0c8600740c7819d079a0c9c16b401d803a190c1aa86af07ba1e8c01780b1065a0b740cc804d879a0672016c6ad2001007e002811301be025400f806902da16ec325800507ba109415381872066473200fc095000a103c15b801f21de05b200fc10b0b7a192c0428121055a421c111867d1e42017c1728dff020a13c43c580bf0eee0fec89c4005804a00f407b816d012a0f7400286af1426042c028801f13ba016a002c0f702da025400b803d009a0144033801f07ba016c088800b21ca00b48c3818d021604741f1800480cf00f40128178809b00f4033803d003e04341a685fb054e02040d480f702da025400b82b71b0e048c21286570cb200940288163023604540f0813123c607240e58361009a083c1088772821b009407b80a582da016c0284081812a00f400f80f702da0f748a890e507a601441538175010100f606f80f702da025401e834d004a192c2dd83dd056e01447588425054e061c2fd86930d8e0fb41ad8aa7028e1c142098415045a13e418980a4807b025406f864b01ee05b42dd83dd239a3ac437f84b10b3e061c0ee86af007a020a07bc42f07ba0752063c0c7021902be05780f703b23c1409641d9819e090444840a9812a042c0ec80a9057a1f5a0f1d12702da0d84122835d0d2615141538337069a0f3c37b85e4818f02bc03b80c683c304c409c811483bb1a5c19e8693030d076e153854483af42fc04a41d39abe38742c08e18806700cc1a98239046e0c8c7e14189999a160466a417da0b202520a6cd250189046671c809481f3451404a40a98caa1b1405485a50e01006e00b801a814b07a41d940818b763efc259817c80c707340919203025900f68e6869b0a4e050c55387190281005e8028d7502da02542dd81e303160f7c00b801f07a21abc0ce84b11421005e0f1818b007a28fc8e6806307da005c4bc81d2802f078c0c5803d002e02542588fdd23d2484c08581e10d4e1aac3024063807a02540f1818b07be0f44357819d03c212c4909810a807b078c0c583df0e1a00f403183d307a20b3435781db033a0464004406383c6062c1ef81d705620b341e381db03ba02940fd806303a606742d9818901f20532031c0950962484c08586d500c63bec2638081029b053472b41d7812a062c1ef83d50d5e1aa4356834d033a00242588fdd03ae45ec90983050c1e042a0f1d005023a0254259889d0041078600b83df033a00247ee91e90a0a243c03c41dfa48206720ecc0950216058405441d787be0f541e982092069075638682ea817b02f46f341d38316068202dc05b027901c60388e9683a306bc69541cf806239a20e6c64b023d053e66d814f18f9071e302810a817b37ac2c08d54801b003404140b5817a137c05a41c596b6024c5b340ad877a02b20e1c10b0126) (ReplayFast.packedGroup 6 0x144923800e809b00ac0074019837e3732007c0070032003a01fc0591ec9007600e901a801f013c026803f1baa003c6ef84771ee2142c02c8994807f013c026803f037a374423b8059037a374428585091469008e72a8f71010500160118004808b0114002405f8172001200dc01b01750176072800480b7006c0374059803609f202bce91000901565818004809f3a34002404d9c9a0012025c579000901263698004808f006c557403d80362a9a01dc01b155900ce3728004805b006c559402b8aee0012014c01b025d009e1e080048033118c0024007800a118c00280070046001401480070da600ac0c290fa800f001401480010056006401e802d030a06440cb8d431a56359c00385e70da203940138dc70066395402b86af0792011a019c609043619aa003c01b005600b40c28d43032e359c0f28ded003236cc01d803d0052000401984771bce377427b85ed2276012c003401980320a54016403d803613b46d9803d04fa371a01ec03b00520004172805f005600f406580c90e3e05246a1818502f606046528d2b09f6359a01ec02b03e2079c6a181811acd00ee01580fd0202065c6b3400780520004172802b01aa030c003819f01e60614652402980320a2c0164019800a00640728a81007a001400d802b005a06146a181911a56045c6bf8049032e359c0f280191502000411580331bce00ec6ee843b005201746e3804b8aba02ec6f5403b800a006c000802b005a061400c8ded1502039482f84771bde09f42f5819f14f1006601d826f0542006c0198de71afe00ec115805f005606140c881971a8634ac6b381e50092045c02580191bba10ec01480cd00ba371c3a7855d05f61f7c6f5836d013d006600d804b1bda00ac0c28d43032234ac08b8d7f0092065c6b3807d0066379c01d822b00be01342f380271b8e374c7cd85d5086e0adc00c404d800a00ac2bb905f069237bc2f0801f1ba5012e6c1803a806739546ee80331bd900ee0008005005a00ec05c8ded051e35fc6e985d5035a377411280ab1709011e0ce849d017900ee002802d051e36cc01581971ace06146a181911a5637b46bf803d06da2c0c3ef874f0ea21cb43b38d5d1a2a00ec3778db30056065c6b38101030a350c0f284e31e123eca01dce55007500f66f6803700773774019c1ad1ba500b66528ded0356374a015cde91ba6069c6f6401f80f600c4105401b800a0ef40028909000a006c8168563008e002c015804b0a9200ec01e8025003606bc0db801f04ca316a015c04d0036002c023802d007600f4012804b009e119423a805500e600cc5898b17008600aa02ac0050036002c023919520590136002801b0016011c81685630099013e69c8c57035634c2026c0710a9200c45ac404b808e001481681911a5a07446944015802a002a023c03d012e006c207800b02721712020c6c50d8e2d6a01ec221000a0f943848896805b00141df902d0e120cd4016819706f61a3201dd15b000900ce002909f0d4a20ea016c005150200148ad80ac803f007c0da81af037e32d200fc01f197e003c664402b9c2a06ec66b4021804200ac01680330356062463c40339c0a16046ac402d836a06bc036402b805606d40d78cbc805733540d58e0a8043053c3a681b703a5007e0db81b91c05004600f80111941006e19280048023007c0088de2802f0d040024013800a296c8504011836a3772006ca6b22422d7a002c005004a0044006813c8023014400d80110116005c009813306c2091478f8046802f005c008801b011e00848de81648043005c010809500561b1c027402b8022006c04791648037005c00d811d021626f404a401b802e006c09f80f9024d006e2f380170026006c09280dd028200ec28e81570231006e2d18843002602547a491330399005e0258013800a039c00b816d00420044012922f011e004a00bc017000a05b404b875f01cd005e1f68025002221f40e189dd001a0292002c005001b0104006877b002200ac020800d10fa009402882b70962395400b84330a620954524818f026606440bd815718ca006c8da82f8803702540b6803d0b0609341774017896200ac020800d0c86422404a802500a20f6400b802d0332055c00d82f902da3efc15382b300b2347a00dc011003609140198781007b004450d8582805b00443219089002e1e8c345884900f201fc0ca818d02e1005e321922c801b0254012804100a20f64026800d002e050c251833f005a451408f402d828a009401e8050802f00448e6864b03ba052c37f859f02ae00b403f818d002e12c41228eb106be05b40998a4904b1013e008811d01be192c08886ff0b3e055c073802d0136136a020c041009a00940b6805101b62c7407340418056171c2ef8011009e095c133804107b201348e686ef012a192c0a587810a9a39bc46f815a809f2674015404d86b200aa020c0df001b00344a28010801b0034015833500820e8c3f840418022009419a8177239a44dc37f400d866a01046fe8095004a044c593816d009a00ac02781af0d0e1984006812702e626ba006c011004204448a2809b011e1374258800c809f04740c1817d049602d2020c095004a044c593816d03ae0104843404d8226039a015c0250056011e085809500221b1432a81770dfd00ae01581610cca00441dd80468057058408580950b7a)) (q (ReplayFast.packedGroup 4 0x66a000c0610012004c004801504c2003400b8001001e00ac0228563004a0e7423a8441000e1bdc31f802301a201441dc85272396002a000c017001e00540cb828b052a00340008007003213cc00e801b034a000c6a084ff0292034a00dc015048a009400d401d802a005c14582450012011401280591eca00e400dc0511e3229e200cc019003637dc0df8de08033003c0048015002e065c1458295008a00a400e8039008e016c00c80a28053005400b828b0002372c053805a802f0044004801504c2011401b847700520a8a00ac0090bca002437780330d4a1782006c03d0012003402f8245004a286478c8a6a801b2d6c0308009008a2d7c535864d00860fcc6e6803f1bf5002600b8009002a2d6c006803c802b00240278017001e010402580250ac60054028802d171600bc5c0402d834a073c0298b85119a2c14021864d069e04ec09b8f19021e17ca00ac02d00750026027800f0096158c004803d039e00ea004c00f0096013c0048031002e158c7348b5b01263762004ca77004a014402b86a7009a43e42cf8b050a7a00540c58008809f0134005402d801e158c0e74017801e158c02e8061002e002c029802500a200b4027405394fa00bc53b402d801604e419f802d005e01dc01d402d91ba00b40298b5e80c3012c007404f804a) (q (ReplayFast.packedGroup 3 0x241f680410e0500260078185000201241a683928007000c000804900ae1992001c0010092003c0018009030a0a2c87d40098002003c003c04b0009000e000800f0096000c00280010092003c0c2828f21f5000e000804900ae003c0258003000e32ac6dc8df9030a06440cb8d471a5e35ac08b81011bf6002423a8441004602ac46140098002351c6fc836d1bca1444060803d061e0712003c003001e000402480570056012c2b1807b003e082c017867f0a86147c0e240038002015437785e48003003c025800700220004007903b0096001c001912b1caa00840d040078002061400740039caa00d40958f6d0042) (ReplayFast.packedGroup 1 0x9c000800f000e000c0078185000209fc71e40038002003c025800300d60012001c001001e012c00280030b3e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30514 : (runProg 6 (evenMask 217) (s30514,get4 s30514 0) p30514).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3906 := (m.poolC true [21] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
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
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h54 h58 h61 h63 h64 h76 h84 h93 h98 h104 h107 h110 h112 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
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
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s30514 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4112,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z745 71),Z5360,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u93 Z1581 93),(R Z6394 u116 116),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2658,(R Z7799 u98 98),Z2658,Z2658⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z4485 u48 48) u112 112),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z958,Z5494,Z958,Z958⟩,⟨Z1821,Z6790,Z1821,Z1821⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z342 7),(R Z4715 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),Z5711,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1997 7),Z6940,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u76 Z579 76),Z5196,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1375,(R (R Z5838 u48 48) u112 112),Z1375,Z1375⟩,⟨Z2310,(R Z7527 u28 28),Z2310,Z2310⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4240 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z796 76),(R (R Z5390 u48 48) u112 112),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1640,(R (R Z6538 u28 28) u98 98),Z1640,Z1640⟩,Z2680⟩,⟨⟨Z270,Z4545,Z270,Z270⟩,⟨(R (R u84 Z1020 84) u116 116),Z5611,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1837,(R Z6841 u28 28),Z1837,Z1837⟩,(R u121 Z2952 121)⟩,⟨⟨(R u65 Z418 65),(R Z4948 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1213 84),Z5741,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2089 57),(R Z7097 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3352⟩,⟨⟨(R u76 Z595 76),Z5245,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1424,(R Z5864 u117 117),Z1424,Z1424⟩,⟨Z2412,(R Z7594 u28 28),Z2412,Z2412⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4296,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z856 65),Z5415,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1700 65),(R (R Z6682 u104 104) u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u7 Z303 7),(R Z4616 u107 107),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5660,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1902,Z6863,Z1902,Z1902⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z464 u12 12),Z5000,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u57 Z1244 57),Z5774,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2151,(R Z7250 u28 28),Z2151,Z2151⟩,Z3412⟩,⟨⟨Z653,(R (R (R Z5278 u48 48) u107 107) u112 112),Z653,Z653⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z6022 u116 116),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u57 Z2522 57),(R Z7732 u116 116),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3726⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4352,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z903 84),Z5462,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1773,Z6755,Z1773,Z1773⟩,Z2857⟩,⟨⟨(R u71 Z326 71),(R (R Z4663 u48 48) u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1129,(R (R Z5688 u48 48) u112 112),Z1129,Z1129⟩,⟨Z1960,Z6886,Z1960,Z1960⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z491,(R Z5027 u107 107),Z491,Z491⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R Z5800 u48 48) u107 107) u112 112),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2210 u171 171),(R Z7413 u28 28),(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3447⟩,⟨⟨Z705,Z5315,Z705,Z705⟩,⟨(R u126 Z1539 126),Z6218,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2610 u98 98) u116 116),(R Z7751 u28 28),(R (R Z2610 u98 98) u116 116),(R (R Z2610 u98 98) u116 116)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4116,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z751 71),Z5368,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u93 Z1590 93),Z6434,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2662 u116 116),(R (R Z7808 u98 98) u104 104),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4496,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z998 84),Z5506,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1825,(R Z6808 u28 28),Z1825,Z1825⟩,(R Z2928 u104 104)⟩,⟨⟨(R u71 Z362 71),Z4921,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1175 71),Z5715,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2021 71),Z6973,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u76 Z583 76),Z5202,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1384,(R (R (R Z5843 u48 48) u112 112) u117 117),Z1384,Z1384⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z7541 u98 98) u104 104),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4248,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z811,(R (R Z5397 u48 48) u112 112),Z811,Z811⟩,⟨Z1654,(R (R Z6562 u28 28) u116 116),Z1654,Z1654⟩,(R Z2692 u20 20)⟩,⟨⟨Z288,(R (R Z4563 u48 48) u112 112),Z288,Z288⟩,⟨(R Z1044 u29 29),(R Z5623 u107 107),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R Z6846 u28 28) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u65 Z427 65),(R (R Z4959 u48 48) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1220 84),Z5750,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2097 57),(R (R Z7129 u28 28) u98 98),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3359⟩,⟨⟨Z599,Z5253,Z599,Z599⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5958,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R Z2423 u48 48),Z7634,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4304,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z873,Z5441,Z873,Z873⟩,⟨(R Z1706 u98 98),Z6706,(R Z1706 u98 98),(R Z1706 u98 98)⟩,Z2826⟩,⟨⟨(R u7 Z310 7),(R Z4636 u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1103,Z5666,Z1103,Z1103⟩,⟨(R Z1921 u117 117),(R Z6867 u116 116),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z473,(R Z5008 u117 117),Z473,Z473⟩,⟨(R u121 Z1270 121),(R Z5779 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7262,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3418⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5290,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u93 Z1485 93),Z6042,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u121 Z2541 121),(R Z7737 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3753⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4428,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z909,Z5471,Z909,Z909⟩,⟨Z1791,(R Z6759 u104 104),Z1791,Z1791⟩,(R Z2874 u117 117)⟩,⟨⟨(R u71 Z330 71),(R (R Z4668 u48 48) u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),Z5693,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1975 u98 98) u110 110),Z6890,(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,(R Z3121 u116 116)⟩,⟨⟨(R Z515 u12 12),(R (R Z5036 u48 48) u112 112),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1339,(R Z5805 u107 107),Z1339,Z1339⟩,⟨Z2250,(R Z7449 u28 28),Z2250,Z2250⟩,Z3472⟩,⟨⟨(R u7 Z714 7),Z5322,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1545 126),Z6270,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2619,(R (R Z7759 u28 28) u104 104),Z2619,Z2619⟩,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4208,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z772,Z5376,Z772,Z772⟩,⟨Z1614,Z6478,Z1614,Z1614⟩,⟨Z2667,(R (R Z7815 u98 98) u116 116),Z2667,Z2667⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4508,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1004 84),Z5592,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1829,Z6815,Z1829,Z1829⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z368 71),Z4932,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1197,(R (R Z5732 u48 48) u112 112),Z1197,Z1197⟩,⟨Z2042,Z6991,Z2042,Z2042⟩,Z3318⟩,⟨⟨(R u76 Z587 76),Z5210,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1389,(R (R (R Z5848 u48 48) u112 112) u117 117),Z1389,Z1389⟩,⟨Z2336,(R Z7578 u28 28),Z2336,Z2336⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4268,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z825 1),(R (R Z5401 u48 48) u112 112),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1658,(R (R Z6610 u98 98) u104 104),Z1658,Z1658⟩,(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨⟨Z292,Z4580,Z292,Z292⟩,⟨(R u93 Z1054 93),(R (R (R Z5634 u48 48) u112 112) u117 117),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1871,Z6853,Z1871,Z1871⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z436,Z4981,Z436,Z436⟩,⟨Z1224,(R (R Z5761 u48 48) u112 112),Z1224,Z1224⟩,⟨(R u121 Z2117 121),(R (R Z7147 u98 98) u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3378⟩,⟨⟨(R u93 Z628 93),(R Z5264 u117 117),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u76 Z1432 76),Z5978,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z7690 u28 28),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4320,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z887 u20 20),Z5448,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1724,Z6717,Z1724,Z1724⟩,(R u63 Z2833 63)⟩,⟨⟨(R u7 Z317 7),(R (R Z4652 u48 48) u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1119,Z5670,Z1119,Z1119⟩,⟨Z1925,(R Z6872 u116 116),Z1925,Z1925⟩,(R u121 Z3046 121)⟩,⟨⟨(R u76 Z479 76),Z5016,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1277 121),(R Z5784 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2188 u98 98) u110 110),Z7314,(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,Z3425⟩,⟨⟨Z680,(R (R Z5295 u48 48) u112 112),Z680,Z680⟩,⟨(R (R u93 Z1496 93) u125 125),Z6090,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2560,(R (R Z7741 u28 28) u98 98),Z2560,Z2560⟩,Z3794⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4442 u48 48) u112 112),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z938 u20 20),(R (R Z5481 u48 48) u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1813 u107 107),Z6767,(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z2878⟩,⟨⟨Z334,Z4684,Z334,Z334⟩,⟨(R u7 Z1146 7),(R Z5698 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1984 7),Z6894,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u76 Z525 76),(R (R Z5040 u48 48) u112 112),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1358,(R Z5814 u107 107),Z1358,Z1358⟩,⟨(R (R Z2268 u12 12) u48 48),(R Z7491 u28 28),(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,Z3495⟩,⟨⟨(R u7 Z722 7),Z5346,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1559,(R Z6310 u28 28),Z1559,Z1559⟩,⟨Z2632,(R Z7763 u28 28),Z2632,Z2632⟩,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4232,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z783 u12 12) u48 48),(R (R (R Z5383 u48 48) u107 107) u112 112),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6514 u104 104),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2672,(R (R Z7835 u104 104) u116 116),Z2672,Z2672⟩⟩,⟨⟨Z265,(R Z4539 u117 117),Z265,Z265⟩,⟨(R u84 Z1013 84),(R (R Z5601 u48 48) u112 112),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1833,Z6826,Z1833,Z1833⟩,(R u57 Z2947 57)⟩,⟨⟨(R u1 Z392 1),Z4942,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1207 u20 20),(R (R Z5736 u48 48) u112 112),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2055 u48 48),Z7003,(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3323⟩,⟨⟨(R u76 Z591 76),Z5220,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1393,Z5855,Z1393,Z1393⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7590 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4288 u48 48) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z845 65),Z5406,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1668 1),(R Z6646 u116 116),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u126 Z2809 126)⟩,⟨⟨Z296,(R (R (R Z4596 u48 48) u107 107) u112 112),Z296,Z296⟩,⟨Z1077,Z5645,Z1077,Z1077⟩,⟨Z1894,(R (R Z6858 u98 98) u104 104),Z1894,Z1894⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z459,Z4991,Z459,Z459⟩,⟨Z1228,(R (R Z5769 u48 48) u112 112),Z1228,Z1228⟩,⟨(R Z2131 u107 107),(R (R Z7165 u104 104) u116 116),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3385⟩,⟨⟨(R u93 Z641 93),Z5271,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u76 Z1436 76),(R Z5998 u98 98),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u57 Z2509 57),(R Z7696 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4342 u48 48) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z897,Z5452,Z897,Z897⟩,⟨Z1734,Z6745,Z1734,Z1734⟩,(R u63 Z2840 63)⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4658 u48 48) u112 112) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1125,(R Z5677 u107 107),Z1125,Z1125⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6879 u116 116),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,Z3071⟩,⟨⟨Z483,(R Z5021 u107 107),Z483,Z483⟩,⟨Z1296,(R (R (R Z5796 u48 48) u107 107) u112 112),Z1296,Z1296⟩,⟨Z2202,(R (R Z7372 u98 98) u104 104),Z2202,Z2202⟩,Z3441⟩,⟨⟨(R Z701 u110 110),Z5301,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6154,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z7746 u28 28) u98 98) u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z3824⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4459,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z943,(R (R Z5489 u48 48) u112 112),Z943,Z943⟩,⟨(R Z1817 u107 107),(R Z6774 u104 104),(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2897⟩,⟨⟨(R u7 Z338 7),Z4700,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1161 71),(R Z5703 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1992 7),Z6898,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩,⟨⟨(R u76 Z575 76),(R Z5047 u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1365 u28 28) u155 155),(R (R Z5820 u48 48) u112 112),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u76 Z2288 76),Z7513,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3503⟩,⟨⟨(R u71 Z736 71),Z5353,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u63 Z1571 63),Z6358,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2652,(R Z7767 u28 28),Z2652,Z2652⟩,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4113,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z746 71),Z5361,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u93 Z1582 93),Z6406,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2659,(R (R Z7801 u98 98) u116 116),Z2659,Z2659⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),(R (R Z4486 u48 48) u112 112),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z961,(R Z5495 u117 117),Z961,Z961⟩,⟨Z1822,Z6797,Z1822,Z1822⟩,(R (R Z2925 u104 104) u116 116)⟩,⟨⟨(R u7 Z343 7),(R Z4716 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),Z5712,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2016 71),Z6950,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u76 Z580 76),Z5197,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1377,(R (R (R Z5839 u48 48) u112 112) u117 117),Z1377,Z1377⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z7529 u28 28) u116 116),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4243,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z798,Z5391,Z798,Z798⟩,⟨Z1641,(R (R Z6550 u28 28) u104 104),Z1641,Z1641⟩,Z2683⟩,⟨⟨Z271,Z4548,Z271,Z271⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5613 u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1838,(R Z6842 u28 28),Z1838,Z1838⟩,(R u121 Z2953 121)⟩,⟨⟨(R u65 Z421 65),Z4950,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1215 84),(R Z5743 u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u57 Z2091 57),Z7107,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3353⟩,⟨⟨(R u76 Z596 76),Z5248,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u84 Z1425 84),Z5866,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u63 Z2413 63),(R (R Z7595 u28 28) u116 116),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4299 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z859,Z5431,Z859,Z859⟩,⟨(R u65 Z1701 65),(R Z6686 u104 104),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u7 Z304 7),(R (R Z4622 u48 48) u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5661,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1908,(R Z6864 u104 104),Z1908,Z1908⟩,(R u57 Z3022 57)⟩,⟨⟨(R u76 Z467 76),(R (R Z5005 u48 48) u112 112),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u57 Z1245 57),(R Z5775 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z7252 u28 28) u104 104),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3413⟩,⟨⟨Z654,(R (R Z5281 u107 107) u117 117),Z654,Z654⟩,⟨(R u93 Z1476 93),Z6026,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u57 Z2524 57),(R (R Z7733 u28 28) u98 98),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3727⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4356 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z904 84),(R (R Z5466 u48 48) u112 112),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1787,(R Z6756 u98 98),Z1787,Z1787⟩,Z2858⟩,⟨⟨(R u71 Z327 71),(R (R Z4664 u48 48) u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5689 u48 48) u112 112) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z1971 u98 98) u104 104) u110 110),Z6887,(R (R (R Z1971 u98 98) u104 104) u110 110),(R (R (R Z1971 u98 98) u104 104) u110 110)⟩,(R Z3118 u116 116)⟩,⟨⟨Z493,(R (R Z5029 u48 48) u112 112),Z493,Z493⟩,⟨Z1336,(R Z5802 u107 107),Z1336,Z1336⟩,⟨Z2242,Z7437,Z2242,Z2242⟩,Z3469⟩,⟨⟨(R u7 Z707 7),Z5319,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1541 126),Z6222,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2611 u98 98),(R (R Z7752 u28 28) u116 116),(R Z2611 u98 98),(R Z2611 u98 98)⟩,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4192,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z754,(R Z5369 u117 117),Z754,Z754⟩,⟨(R u93 Z1591 93),Z6438,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2663 u116 116),(R (R Z7809 u98 98) u104 104),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4500 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z999 84),Z5587,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1826,(R Z6810 u98 98),Z1826,Z1826⟩,(R (R Z2929 u104 104) u116 116)⟩,⟨⟨(R u71 Z363 71),Z4927,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1182,(R (R (R Z5718 u48 48) u107 107) u112 112),Z1182,Z1182⟩,⟨(R u71 Z2022 71),Z6976,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u76 Z584 76),Z5203,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1385,(R (R Z5844 u48 48) u112 112),Z1385,Z1385⟩,⟨(R (R Z2321 u61 61) u173 173),(R Z7545 u98 98),(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4263,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z814 1),(R (R Z5398 u48 48) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1655,(R Z6566 u28 28),Z1655,Z1655⟩,Z2731⟩,⟨⟨Z289,(R (R Z4564 u48 48) u112 112),Z289,Z289⟩,⟨Z1046,(R (R Z5625 u48 48) u112 112),Z1046,Z1046⟩,⟨(R (R Z1868 u98 98) u116 116),(R Z6847 u28 28),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u65 Z428 65),Z4960,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1221 84),(R (R (R Z5754 u48 48) u107 107) u112 112),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u57 Z2100 57),(R (R Z7132 u28 28) u104 104),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3372⟩,⟨⟨(R Z620 u29 29),Z5256,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u84 Z1429 84),Z5962,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z7636,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4305,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z882,Z5443,Z882,Z882⟩,⟨Z1717,(R Z6710 u116 116),Z1717,Z1717⟩,(R u63 Z2827 63)⟩,⟨⟨(R u7 Z314 7),Z4644,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1105,Z5667,Z1105,Z1105⟩,⟨(R Z1922 u117 117),Z6868,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u57 Z3032 57)⟩,⟨⟨Z476,Z5010,Z476,Z476⟩,⟨(R u121 Z1271 121),Z5780,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2183 u98 98) u110 110),(R Z7273 u104 104),(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,Z3420⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z5292 u48 48) u112 112),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u93 Z1487 93),Z6046,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u121 Z2542 121),(R Z7738 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3754⟩⟩,⟨⟨⟨Z141,Z4431,Z141,Z141⟩,⟨Z910,(R (R (R Z5474 u48 48) u107 107) u112 112),Z910,Z910⟩,⟨Z1794,Z6761,Z1794,Z1794⟩,(R (R Z2875 u117 117) u127 127)⟩,⟨⟨(R u71 Z331 71),Z4676,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),(R Z5694 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z1976 u98 98) u104 104) u110 110),(R Z6891 u28 28),(R (R (R Z1976 u98 98) u104 104) u110 110),(R (R (R Z1976 u98 98) u104 104) u110 110)⟩,(R Z3123 u116 116)⟩,⟨⟨(R Z518 u12 12),(R (R Z5037 u48 48) u112 112),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1340,(R Z5808 u107 107),Z1340,Z1340⟩,⟨Z2256,(R Z7452 u28 28),Z2256,Z2256⟩,Z3475⟩,⟨⟨(R u7 Z716 7),Z5325,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1546 126),Z6282,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2620,(R (R Z7760 u28 28) u104 104),Z2620,Z2620⟩,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4226 u48 48) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z779 u12 12),Z5377,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z6486 u116 116),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2668,(R Z7823 u104 104),Z2668,Z2668⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4516,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1007 84),(R Z5594 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1830,Z6817,Z1830,Z1830⟩,(R u57 Z2941 57)⟩,⟨⟨(R Z386 u104 104),(R Z4933 u117 117),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1202,(R (R Z5733 u48 48) u112 112),Z1202,Z1202⟩,⟨Z2046,(R Z6995 u28 28),Z2046,Z2046⟩,Z3319⟩,⟨⟨(R u76 Z588 76),Z5212,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1390,(R (R Z5850 u48 48) u112 112),Z1390,Z1390⟩,⟨Z2339,Z7587,Z2339,Z2339⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4272,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z827 1),Z5403,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1659,(R (R Z6622 u98 98) u116 116),Z1659,Z1659⟩,(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨⟨Z293,Z4583,Z293,Z293⟩,⟨(R u93 Z1060 93),(R (R Z5635 u48 48) u112 112),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1879,Z6855,Z1879,Z1879⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z440,(R (R Z4984 u48 48) u112 112),Z440,Z440⟩,⟨(R u84 Z1225 84),(R Z5764 u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2119 121),(R Z7153 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3380⟩,⟨⟨(R u93 Z631 93),Z5266,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1433,Z5986,Z1433,Z1433⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R Z7692 u28 28) u104 104),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4322,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z891 84),Z5449,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1726,Z6728,Z1726,Z1726⟩,(R u63 Z2834 63)⟩,⟨⟨(R u71 Z318 71),(R (R Z4654 u48 48) u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1121,(R (R (R Z5673 u48 48) u107 107) u112 112),Z1121,Z1121⟩,⟨Z1928,(R Z6874 u104 104),Z1928,Z1928⟩,(R u121 Z3048 121)⟩,⟨⟨(R u76 Z480 76),(R Z5017 u117 117),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5786,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2194,(R Z7322 u28 28),Z2194,Z2194⟩,Z3427⟩,⟨⟨Z683,(R (R Z5296 u48 48) u112 112),Z683,Z683⟩,⟨(R (R u93 Z1497 93) u125 125),Z6114,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2564,(R (R (R Z7743 u28 28) u98 98) u104 104),Z2564,Z2564⟩,Z3799⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4443 u48 48) u112 112),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z940 u20 20),Z5482,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1814,Z6770,Z1814,Z1814⟩,Z2884⟩,⟨⟨(R u7 Z335 7),Z4686,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),Z5699,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1986 7),Z6895,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3204 126)⟩,⟨⟨(R Z545 u107 107),Z5042,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1361,(R (R Z5817 u48 48) u112 112),Z1361,Z1361⟩,⟨Z2282,(R Z7502 u28 28),Z2282,Z2282⟩,Z3498⟩,⟨⟨(R u7 Z723 7),Z5347,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u63 Z1560 63),Z6334,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2634 u179 179),(R (R Z7764 u28 28) u116 116),(R Z2634 u179 179),(R Z2634 u179 179)⟩,(R (R Z4094 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4233,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z785 76),(R Z5384 u107 107),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1634,Z6518,Z1634,Z1634⟩,⟨Z2674,(R (R Z7844 u104 104) u116 116),Z2674,Z2674⟩⟩,⟨⟨Z267,(R Z4540 u117 117),Z267,Z267⟩,⟨(R u84 Z1017 84),Z5606,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1834,Z6838,Z1834,Z1834⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u1 Z396 1),(R (R Z4945 u48 48) u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1209 84),Z5738,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2056 u48 48),(R Z7017 u104 104),(R Z2056 u48 48),(R Z2056 u48 48)⟩,Z3325⟩,⟨⟨(R u76 Z592 76),Z5235,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1421,(R Z5857 u117 117),Z1421,Z1421⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7591 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4290,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z847 65),Z5409,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1672 1),Z6662,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 Z2812 126)⟩,⟨⟨Z297,(R Z4612 u107 107),Z297,Z297⟩,⟨Z1079,Z5653,Z1079,Z1079⟩,⟨Z1897,(R Z6859 u98 98),Z1897,Z1897⟩,Z3018⟩,⟨⟨Z460,Z4992,Z460,Z460⟩,⟨Z1232,(R (R (R Z5770 u48 48) u112 112) u117 117),Z1232,Z1232⟩,⟨Z2136,Z7179,Z2136,Z2136⟩,Z3386⟩,⟨⟨(R u93 Z644 93),Z5272,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z6006,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u57 Z2512 57),Z7698,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3694⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4343 u48 48) u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z899,Z5454,Z899,Z899⟩,⟨Z1735,(R Z6746 u116 116),Z1735,Z1735⟩,(R u63 Z2842 63)⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4659 u48 48) u112 112) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1126,(R (R Z5680 u48 48) u112 112),Z1126,Z1126⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6881 u116 116),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨Z484,(R (R (R Z5022 u48 48) u107 107) u112 112),Z484,Z484⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R Z5797 u48 48) u107 107) u112 112),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2206,(R (R Z7375 u98 98) u116 116),Z2206,Z2206⟩,Z3443⟩,⟨⟨(R Z702 u110 110),Z5305,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z6162 u116 116),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z7747 u28 28) u98 98),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z3825⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4460,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z945 84),(R (R (R Z5490 u48 48) u112 112) u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1818,Z6776,Z1818,Z1818⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z339 7),Z4704,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1163 71),Z5705,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1993 7),(R Z6899 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u63 Z3228 63)⟩,⟨⟨(R u76 Z576 76),Z5049,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1370,(R (R Z5821 u48 48) u112 112),Z1370,Z1370⟩,⟨(R (R Z2289 u107 107) u112 112),Z7521,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,Z3505⟩,⟨⟨(R u71 Z739 71),(R (R Z5356 u48 48) u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u63 Z1572 63),(R Z6382 u104 104),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2655,(R (R Z7768 u28 28) u116 116),Z2655,Z2655⟩,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4114,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z748 71),Z5363,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1584,(R Z6410 u28 28),Z1584,Z1584⟩,⟨(R Z2660 u116 116),(R (R Z7803 u98 98) u104 104),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z194,(R (R Z4488 u48 48) u112 112),Z194,Z194⟩,⟨Z969,Z5497,Z969,Z969⟩,⟨Z1823,Z6803,Z1823,Z1823⟩,(R Z2926 u116 116)⟩,⟨⟨(R u7 Z344 7),Z4723,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),(R Z5713 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2018 71),Z6953,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u76 Z581 76),Z5198,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1378,(R (R Z5840 u48 48) u112 112),Z1378,Z1378⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7530 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4244,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u76 Z801 76),(R Z5393 u117 117),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1642,(R Z6554 u28 28),Z1642,Z1642⟩,(R Z2689 u20 20)⟩,⟨⟨Z286,(R (R Z4561 u48 48) u112 112),Z286,Z286⟩,⟨(R (R u84 Z1022 84) u116 116),Z5615,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1853,(R (R Z6843 u28 28) u104 104),Z1853,Z1853⟩,(R u121 Z2955 121)⟩,⟨⟨(R u65 Z422 65),Z4955,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1217,Z5745,Z1217,Z1217⟩,⟨(R u57 Z2093 57),Z7122,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3355⟩,⟨⟨(R u76 Z597 76),(R (R Z5251 u48 48) u112 112),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u76 Z1426 76),(R Z5869 u117 117),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u63 Z2415 63),(R Z7596 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4300 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z864,(R (R Z5436 u48 48) u112 112),Z864,Z864⟩,⟨(R u65 Z1703 65),(R Z6694 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2821 u117 117)⟩,⟨⟨(R u7 Z306 7),(R (R Z4623 u48 48) u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5663 u107 107),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1919,Z6865,Z1919,Z1919⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u76 Z469 76),Z5006,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1265 121),Z5776,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7253 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3415⟩,⟨⟨Z657,(R Z5283 u107 107),Z657,Z657⟩,⟨(R u93 Z1481 93),Z6030,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u57 Z2525 57),(R Z7734 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3729⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4364,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z905 84),Z5467,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1788,Z6757,Z1788,Z1788⟩,(R (R Z2872 u117 117) u127 127)⟩,⟨⟨(R u71 Z328 71),(R (R Z4666 u48 48) u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),(R (R Z5690 u48 48) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z1972 u98 98) u104 104) u110 110),Z6888,(R (R (R Z1972 u98 98) u104 104) u110 110),(R (R (R Z1972 u98 98) u104 104) u110 110)⟩,(R Z3119 u116 116)⟩,⟨⟨Z512,(R Z5032 u117 117),Z512,Z512⟩,⟨Z1337,(R (R Z5803 u107 107) u117 117),Z1337,Z1337⟩,⟨Z2244,(R Z7446 u28 28),Z2244,Z2244⟩,Z3470⟩,⟨⟨(R u7 Z710 7),(R (R Z5320 u48 48) u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1542 126),Z6234,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2612 u98 98) u116 116),(R Z7753 u28 28),(R (R Z2612 u98 98) u116 116),(R (R Z2612 u98 98) u116 116)⟩,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4204,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z758,Z5371,Z758,Z758⟩,⟨(R Z1604 u127 127),Z6450,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2664 u116 116),(R (R (R Z7810 u98 98) u104 104) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4504,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1001 84),Z5588,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1827,Z6811,Z1827,Z1827⟩,(R (R Z2930 u104 104) u116 116)⟩,⟨⟨(R u71 Z365 71),(R (R Z4930 u48 48) u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1184,(R Z5723 u107 107),Z1184,Z1184⟩,⟨(R u71 Z2023 71),Z6983,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3315 u112 112) u127 127)⟩,⟨⟨(R u76 Z585 76),(R Z5204 u117 117),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1387,(R (R Z5845 u48 48) u112 112),Z1387,Z1387⟩,⟨Z2332,(R Z7547 u104 104),Z2332,Z2332⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4264,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z817 1),(R (R (R Z5399 u48 48) u112 112) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1656,Z6586,Z1656,Z1656⟩,Z2735⟩,⟨⟨Z290,Z4572,Z290,Z290⟩,⟨(R Z1049 u29 29),(R (R Z5632 u48 48) u112 112),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R (R Z1869 u104 104) u116 116),Z6849,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u65 Z430 65),Z4964,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1222,(R Z5755 u107 107),Z1222,Z1222⟩,⟨(R u57 Z2102 57),(R (R Z7135 u28 28) u116 116),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3373⟩,⟨⟨Z621,(R (R Z5261 u48 48) u112 112),Z621,Z621⟩,⟨(R u76 Z1430 76),Z5970,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2449 u107 107) u112 112),Z7642,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4307,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z884,Z5444,Z884,Z884⟩,⟨Z1720,Z6713,Z1720,Z1720⟩,(R u63 Z2830 63)⟩,⟨⟨(R u7 Z315 7),(R (R Z4649 u48 48) u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1112,(R Z5668 u117 117),Z1112,Z1112⟩,⟨(R Z1923 u117 117),(R Z6869 u104 104),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u76 Z477 76),(R (R Z5014 u48 48) u112 112),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5781,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2186 u98 98),(R Z7276 u116 116),(R Z2186 u98 98),(R Z2186 u98 98)⟩,Z3422⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z5293 u48 48) u112 112),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u93 Z1490 93),Z6054,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u121 Z2547 121),(R (R Z7739 u28 28) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4435 u107 107),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z915,(R Z5475 u107 107),Z915,Z915⟩,⟨Z1797,Z6765,Z1797,Z1797⟩,(R Z2876 u127 127)⟩,⟨⟨(R u71 Z332 71),(R Z4679 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),Z5695,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1977,Z6892,Z1977,Z1977⟩,(R u126 Z3200 126)⟩,⟨⟨Z519,(R (R (R Z5038 u48 48) u112 112) u117 117),Z519,Z519⟩,⟨Z1341,(R Z5809 u107 107),Z1341,Z1341⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z7469 u104 104),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,Z3489⟩,⟨⟨(R u7 Z719 7),Z5340,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1553,Z6294,Z1553,Z1553⟩,⟨Z2623,(R (R (R Z7761 u28 28) u104 104) u116 116),Z2623,Z2623⟩,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4227 u48 48) u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z780 u12 12) u48 48),(R Z5378 u117 117),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z6494 u28 28),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2669,(R (R Z7825 u104 104) u116 116),Z2669,Z2669⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4520 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1008 84),Z5595,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1831,Z6822,Z1831,Z1831⟩,(R u57 Z2945 57)⟩,⟨⟨Z387,Z4935,Z387,Z387⟩,⟨(R Z1203 u20 20),(R (R (R Z5734 u48 48) u112 112) u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2052 u48 48),(R (R Z6996 u28 28) u104 104),(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3321⟩,⟨⟨(R u76 Z589 76),(R (R Z5215 u48 48) u112 112),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1391,(R Z5853 u117 117),Z1391,Z1391⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7588 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4276,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z840 65),(R Z5404 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),(R Z6634 u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨⟨Z294,Z4584,Z294,Z294⟩,⟨(R Z1072 u117 117),(R (R Z5636 u48 48) u112 112),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1888,(R Z6856 u98 98),Z1888,Z1888⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z446,Z4985,Z446,Z446⟩,⟨(R u84 Z1226 84),Z5765,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 Z2126 121),(R Z7156 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3382⟩,⟨⟨Z632,Z5269,Z632,Z632⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5990 u28 28),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7693 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4324,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z892 84),(R Z5450 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1729,Z6741,Z1729,Z1729⟩,(R u63 Z2836 63)⟩,⟨⟨(R u71 Z319 71),(R (R Z4655 u48 48) u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1123,(R Z5674 u107 107),Z1123,Z1123⟩,⟨Z1931,(R Z6875 u104 104),Z1931,Z1931⟩,(R u121 Z3059 121)⟩,⟨⟨(R u76 Z481 76),Z5018,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R (R Z5789 u48 48) u107 107) u112 112),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2196,(R (R Z7357 u28 28) u104 104),Z2196,Z2196⟩,Z3428⟩,⟨⟨Z689,Z5298,Z689,Z689⟩,⟨(R (R u93 Z1498 93) u125 125),Z6126,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2576,(R (R Z7744 u28 28) u98 98),Z2576,Z2576⟩,Z3800⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4448,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z941 u20 20),Z5486,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1815 u107 107),(R Z6771 u98 98),(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z2885⟩,⟨⟨(R u7 Z336 7),Z4688,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),Z5700,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1987 7),(R Z6896 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u76 Z573 76),(R Z5043 u117 117),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1363 u28 28) u155 155),(R (R Z5818 u48 48) u112 112),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u76 Z2283 76),Z7503,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3500⟩,⟨⟨(R u7 Z725 7),Z5350,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u63 Z1562 63),Z6338,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R Z2635 u179 179),(R Z7765 u28 28),(R Z2635 u179 179),(R Z2635 u179 179)⟩,(R (R Z4095 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4236,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u76 Z790 76),(R (R Z5386 u107 107) u117 117),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1637,(R Z6526 u116 116),Z1637,Z1637⟩,⟨Z2677,(R (R Z7846 u104 104) u116 116),Z2677,Z2677⟩⟩,⟨⟨Z268,Z4543,Z268,Z268⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5608 u107 107),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1835,(R Z6839 u28 28),Z1835,Z1835⟩,(R u121 Z2949 121)⟩,⟨⟨(R u1 Z398 1),Z4946,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1210,(R Z5739 u117 117),Z1210,Z1210⟩,⟨Z2083,Z7062,Z2083,Z2083⟩,Z3326⟩,⟨⟨(R u76 Z593 76),Z5237,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u84 Z1422 84),(R Z5858 u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2347 u125 125),(R (R Z7592 u28 28) u104 104),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4291,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z849 65),Z5410,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1680 u161 161),(R Z6666 u116 116),(R Z1680 u161 161),(R Z1680 u161 161)⟩,(R u126 Z2813 126)⟩,⟨⟨Z298,(R Z4613 u107 107),Z298,Z298⟩,⟨Z1082,(R Z5654 u107 107),Z1082,Z1082⟩,⟨Z1898,(R Z6860 u98 98),Z1898,Z1898⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R Z461 u12 12),(R (R Z4995 u48 48) u112 112),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1235,(R (R Z5771 u48 48) u112 112),Z1235,Z1235⟩,⟨Z2140,Z7185,Z2140,Z2140⟩,Z3388⟩,⟨⟨Z647,(R Z5273 u117 117),Z647,Z647⟩,⟨(R u84 Z1438 84),(R Z6010 u104 104),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u57 Z2518 57),(R Z7713 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4348,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z901 84),(R (R Z5457 u48 48) u112 112),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1738,Z6748,Z1738,Z1738⟩,(R u63 Z2843 63)⟩,⟨⟨(R u71 Z324 71),(R (R Z4661 u48 48) u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1127,Z5685,Z1127,Z1127⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6884,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z485,(R Z5023 u107 107),Z485,Z485⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z5798 u48 48) u107 107) u112 112) u117 117),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2207,(R Z7378 u104 104),Z2207,Z2207⟩,Z3445⟩,⟨⟨(R Z703 u110 110),(R Z5308 u117 117),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6190,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R Z7749 u28 28) u104 104),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z3854⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4464,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z950 84),(R (R Z5491 u48 48) u112 112),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1819,(R Z6777 u116 116),Z1819,Z1819⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z340 7),(R Z4711 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),Z5709,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1995 7),Z6900,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u76 Z577 76),(R Z5052 u117 117),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1372,(R Z5828 u117 117),Z1372,Z1372⟩,⟨Z2295,(R Z7525 u28 28),Z2295,Z2295⟩,Z3506⟩,⟨⟨(R u71 Z740 71),Z5357,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1574 u29 29),Z6386,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2656,(R Z7777 u104 104),Z2656,Z2656⟩,(R Z4107 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4115,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z749 71),(R (R Z5366 u48 48) u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1585,(R Z6430 u104 104),Z1585,Z1585⟩,⟨(R Z2661 u116 116),(R (R Z7806 u98 98) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4492,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z997 84),Z5500,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1824,Z6806,Z1824,Z1824⟩,(R (R Z2927 u104 104) u116 116)⟩,⟨⟨(R u71 Z361 71),Z4724,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),Z5714,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2019 71),(R Z6961 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u76 Z582 76),(R (R Z5201 u48 48) u112 112),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1379,(R (R Z5841 u48 48) u112 112),Z1379,Z1379⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z7539 u98 98),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4245,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z808 u112 112),Z5394,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1653,(R Z6558 u28 28),Z1653,Z1653⟩,(R Z2691 u20 20)⟩,⟨⟨Z287,(R (R Z4562 u48 48) u112 112),Z287,Z287⟩,⟨Z1023,(R (R (R Z5618 u48 48) u107 107) u112 112),Z1023,Z1023⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),(R Z6845 u28 28),(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u65 Z424 65),Z4956,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1219 84),(R Z5748 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2095 57),Z7127,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3357⟩,⟨⟨(R u76 Z598 76),Z5252,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1427,Z5954,Z1427,Z1427⟩,⟨(R u63 Z2418 63),(R Z7613 u104 104),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4303,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z871,Z5440,Z871,Z871⟩,⟨(R u65 Z1704 65),(R Z6702 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2825⟩,⟨⟨(R u7 Z309 7),(R (R Z4624 u48 48) u112 112),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5665 u48 48) u112 112),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R Z1920 u117 117),Z6866,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u76 Z470 76),Z5007,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5777,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7256 u28 28),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3417⟩,⟨⟨Z663,(R (R Z5285 u48 48) u112 112),Z663,Z663⟩,⟨(R u93 Z1484 93),Z6038,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u121 Z2535 121),(R (R Z7736 u28 28) u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3732⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4424,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z906 84),(R Z5469 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1790,Z6758,Z1790,Z1790⟩,(R (R Z2873 u117 117) u127 127)⟩,⟨⟨(R u71 Z329 71),(R (R Z4667 u48 48) u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),(R (R Z5691 u48 48) u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1974 u104 104) u110 110),Z6889,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,Z3120⟩,⟨⟨(R Z514 u12 12),Z5034,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1338,(R Z5804 u107 107),Z1338,Z1338⟩,⟨Z2245,(R (R Z7448 u28 28) u104 104),Z2245,Z2245⟩,Z3471⟩,⟨⟨(R u7 Z713 7),Z5321,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1544 126),(R Z6254 u28 28),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2613,(R (R Z7754 u28 28) u104 104),Z2613,Z2613⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4205,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z761,(R (R Z5375 u48 48) u112 112),Z761,Z761⟩,⟨Z1606,(R Z6474 u104 104),Z1606,Z1606⟩,⟨Z2665,(R (R Z7813 u98 98) u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4506,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1002 84),(R (R Z5591 u48 48) u112 112),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1828,Z6812,Z1828,Z1828⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z366 71),Z4931,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1191,(R (R Z5725 u48 48) u112 112),Z1191,Z1191⟩,⟨Z2033,Z6986,Z2033,Z2033⟩,Z3317⟩,⟨⟨(R u76 Z586 76),Z5206,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1388,(R (R (R Z5847 u48 48) u112 112) u117 117),Z1388,Z1388⟩,⟨Z2334,(R Z7568 u28 28),Z2334,Z2334⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4266,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z823 1),(R (R Z5400 u48 48) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1657,Z6590,Z1657,Z1657⟩,Z2738⟩,⟨⟨Z291,Z4578,Z291,Z291⟩,⟨(R u93 Z1051 93),(R (R Z5633 u48 48) u112 112),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u116 116),Z6850,(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R (R Z1870 u98 98) u104 104) u116 116)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z431 65),Z4979,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1223,(R Z5759 u107 107),Z1223,Z1223⟩,⟨(R u121 Z2115 121),(R Z7136 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3375⟩,⟨⟨(R Z625 u29 29),Z5263,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u84 Z1431 84),Z5974,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z7668 u104 104),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4308,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z885 u20 20),(R (R Z5447 u48 48) u112 112),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1723,Z6714,Z1723,Z1723⟩,Z2832⟩,⟨⟨(R u7 Z316 7),(R (R Z4651 u48 48) u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1114,Z5669,Z1114,Z1114⟩,⟨Z1924,Z6871,Z1924,Z1924⟩,(R u57 Z3034 57)⟩,⟨⟨(R u76 Z478 76),Z5015,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1276 121),(R Z5783 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2187 u98 98) u110 110),Z7301,(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,Z3424⟩,⟨⟨Z679,(R (R (R Z5294 u48 48) u112 112) u117 117),Z679,Z679⟩,⟨(R (R u93 Z1495 93) u125 125),Z6058,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u121 Z2548 121),(R Z7740 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3757⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4439,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z917,(R Z5479 u107 107),Z917,Z917⟩,⟨Z1803,Z6766,Z1803,Z1803⟩,(R (R Z2877 u117 117) u127 127)⟩,⟨⟨(R u71 Z333 71),Z4683,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1145 7),Z5696,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1981 7),(R Z6893 u98 98),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u76 Z522 76),(R (R Z5039 u48 48) u112 112),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1355,(R (R Z5812 u107 107) u117 117),Z1355,Z1355⟩,⟨(R (R Z2267 u12 12) u48 48),(R Z7472 u116 116),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,Z3491⟩,⟨⟨(R u7 Z720 7),(R (R Z5345 u48 48) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1558,Z6306,Z1558,Z1558⟩,⟨Z2630,(R (R Z7762 u28 28) u104 104),Z2630,Z2630⟩,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4228 u48 48) u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z782 u48 48),Z5380,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z6502 u98 98),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2671,(R Z7828 u116 116),Z2671,Z2671⟩⟩,⟨⟨Z247,Z4531,Z247,Z247⟩,⟨(R u84 Z1010 84),Z5596,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1832,Z6823,Z1832,Z1832⟩,(R u57 Z2946 57)⟩,⟨⟨(R u1 Z389 1),Z4941,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1205 u20 20),(R (R Z5735 u48 48) u112 112),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2053,(R Z7000 u28 28),Z2053,Z2053⟩,Z3322⟩,⟨⟨(R u76 Z590 76),(R Z5218 u117 117),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1392,Z5854,Z1392,Z1392⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z7589 u28 28) u98 98),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4286 u48 48) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z843 65),Z5405,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1666 1),Z6642,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨⟨Z295,(R (R (R Z4595 u48 48) u107 107) u112 112),Z295,Z295⟩,⟨Z1076,Z5641,Z1076,Z1076⟩,⟨Z1893,(R Z6857 u98 98),Z1893,Z1893⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z450,Z4989,Z450,Z450⟩,⟨(R u84 Z1227 84),(R (R Z5768 u48 48) u112 112),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u121 Z2128 121),(R Z7158 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3384⟩,⟨⟨(R u93 Z635 93),(R (R Z5270 u48 48) u112 112),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u84 Z1435 84),Z5994,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2507,(R Z7694 u28 28),Z2507,Z2507⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4328,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z894 84),Z5451,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1732,(R Z6743 u104 104),Z1732,Z1732⟩,(R u63 Z2839 63)⟩,⟨⟨(R u71 Z320 71),(R (R Z4656 u48 48) u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1124,(R Z5675 u107 107),Z1124,Z1124⟩,⟨Z1937,(R (R Z6876 u104 104) u116 116),Z1937,Z1937⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨(R u76 Z482 76),Z5019,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1288,(R Z5793 u107 107),Z1288,Z1288⟩,⟨Z2198,Z7367,Z2198,Z2198⟩,Z3430⟩,⟨⟨(R Z700 u110 110),(R Z5299 u117 117),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z6138 u98 98),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z7745 u28 28) u98 98),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z3823⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4452,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R Z942 u20 20),(R (R Z5488 u48 48) u112 112),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1816 u107 107),Z6772,(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z2888⟩,⟨⟨(R u7 Z337 7),(R Z4696 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),(R Z5702 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1990 7),Z6897,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u76 Z574 76),Z5045,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R (R Z5819 u48 48) u112 112) u117 117),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u76 Z2284 76),(R Z7504 u98 98),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3501⟩,⟨⟨(R u71 Z733 71),Z5352,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u63 Z1563 63),Z6354,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2651,(R (R Z7766 u28 28) u116 116),Z2651,Z2651⟩,(R (R Z4096 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4239 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z795 76),(R Z5388 u107 107),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1638,Z6530,Z1638,Z1638⟩,Z2678⟩,⟨⟨Z269,Z4544,Z269,Z269⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5610 u48 48) u112 112),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1836,(R (R Z6840 u28 28) u98 98),Z1836,Z1836⟩,(R u121 Z2951 121)⟩,⟨⟨(R u65 Z415 65),Z4947,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1212,Z5740,Z1212,Z1212⟩,⟨(R u57 Z2086 57),Z7076,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3351⟩,⟨⟨(R u76 Z594 76),(R (R Z5240 u48 48) u112 112),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u76 Z1423 76),Z5860,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2401,(R Z7593 u28 28),Z2401,Z2401⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4292,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z854 65),(R Z5413 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1698 65),(R Z6678 u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 Z2815 126)⟩,⟨⟨(R u7 Z302 7),(R Z4614 u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1088,(R (R Z5656 u48 48) u112 112),Z1088,Z1088⟩,⟨Z1899,(R (R Z6861 u98 98) u116 116),Z1899,Z1899⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z462 u12 12),Z4997,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1239 57),(R (R Z5772 u48 48) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2145,(R Z7217 u28 28),Z2145,Z2145⟩,Z3390⟩,⟨⟨Z652,Z5275,Z652,Z652⟩,⟨(R u76 Z1439 76),Z6018,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u57 Z2521 57),Z7717,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3725⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4350,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z902 84),(R Z5460 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1765,Z6752,Z1765,Z1765⟩,Z2848⟩,⟨⟨(R u71 Z325 71),(R (R Z4662 u48 48) u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1128,(R (R Z5687 u48 48) u112 112),Z1128,Z1128⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6885,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z486,(R (R Z5025 u107 107) u117 117),Z486,Z486⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z5799 u48 48) u107 107) u112 112),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2209,(R (R Z7390 u104 104) u116 116),Z2209,Z2209⟩,Z3446⟩,⟨⟨(R Z704 u110 110),Z5310,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z6194 u28 28),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R (R Z2607 u98 98) u116 116),(R Z7750 u28 28),(R (R Z2607 u98 98) u116 116),(R (R Z2607 u98 98) u116 116)⟩,Z3866⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4472,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u84 Z952 84),(R (R Z5492 u48 48) u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1820,Z6779,Z1820,Z1820⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z341 7),(R Z4712 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),(R (R Z5710 u48 48) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1996 7),Z6926,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u76 Z578 76),Z5054,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1373,Z5830,Z1373,Z1373⟩,⟨Z2306,(R (R Z7526 u28 28) u104 104),Z2306,Z2306⟩,Z3517⟩,⟨⟨(R u71 Z742 71),Z5358,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u93 Z1580 93),Z6390,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2657,(R (R Z7798 u98 98) u104 104),Z2657,Z2657⟩,Z4111⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30514 ok30514)
