import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s26247 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 98966247473176) (lf 155653) (lf 155653)) (node (lf 123708011454623) (lf 9150611983537613340730) (lf 123708011454623) (lf 123708011454623)) (node (lf 119860459299010) (lf 134706147213416) (lf 119860459299010) (lf 119860459299010)) (lf 2056371)) (node (node (lf 81000834017446539126980612) (lf 1026906483658768412) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1515657) (lf 8855473099850629562452) (lf 1515657) (lf 1515657)) (node (lf 48384216432660) (lf 747680006213517334) (lf 48384216432660) (lf 48384216432660)) (lf 3244301)) (node (node (lf 117108525670533) (lf 9150539918246993887276) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550824099) (lf 1130534357481406472) (lf 12550824099) (lf 12550824099)) (node (lf 15101304989) (lf 8781532989073698357310) (lf 15101304989) (lf 15101304989)) (lf 3252619)) (node (node (lf 120407060603027) (lf 12080463924) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362584096) (lf 138001058627616) (lf 4362584096) (lf 4362584096)) (lf 135805726941351) (lf 112157300195339))) (node (node (node (lf 1597575) (lf 9150449835259330035736) (lf 1597575) (lf 1597575)) (node (lf 12013838499) (lf 8412724209487914467392) (lf 12013838499) (lf 12013838499)) (node (lf 13758931085) (lf 828753600028393480) (lf 13758931085) (lf 13758931085)) (lf 2039929)) (node (node (lf 1433735) (lf 9150539909450900865052) (lf 1433735) (lf 1433735)) (node (lf 102266259726498) (lf 14630600794) (lf 102266259726498) (lf 102266259726498)) (node (lf 135254830104726) (lf 7969741125347505913888) (lf 135254830104726) (lf 135254830104726)) (lf 3227927)) (node (node (lf 10256632915856606773254) (lf 9150666019036560490540) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638307581975) (lf 1103464382010146836) (lf 34638307581975) (lf 34638307581975)) (lf 1008928926708908190) (lf 1116976279532273688)) (node (node (lf 17594132414476) (lf 1008922871206674486) (lf 17594132414476) (lf 17594132414476)) (node (lf 14161584323) (lf 134701181108260) (lf 14161584323) (lf 14161584323)) (lf 60480320978986) (lf 1080983766396960858))) (node (node (node (lf 9463472261) (lf 9150593950447406153752) (lf 9463472261) (lf 9463472261)) (node (lf 12148056227) (lf 8412670172889455689804) (lf 12148056227) (lf 12148056227)) (node (lf 14966972619) (lf 6272559594774731063308) (lf 14966972619) (lf 14966972619)) (lf 2056429)) (node (node (lf 12013707411) (lf 9150620974244193681436) (lf 12013707411) (lf 12013707411)) (node (lf 4228243495) (lf 1035953265735155812) (lf 4228243495) (lf 4228243495)) (node (lf 15101272217) (lf 855785095276511268) (lf 15101272217) (lf 15101272217)) (lf 3260711)) (node (node (lf 88520954929301) (lf 8486421107193269551156) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638576115755) (lf 1103469879702585366) (lf 34638576115755) (lf 34638576115755)) (lf 9445746397716005191840) (lf 1008900880973791243)) (node (node (lf 2214846491) (lf 15033172022) (lf 2214846491) (lf 2214846491)) (node (lf 14295867589) (lf 138000118366250) (lf 14295867589) (lf 14295867589)) (lf 131957436235950) (lf 15436144742))) (node (node (node (lf 9739988966106397196292) (lf 136349643374616) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10846928735012479320070) (lf 131955086458956) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6107586579) (lf 855760899712466956) (lf 6107586579) (lf 6107586579)) (lf 3187075)) (node (node (lf 83417800140907063963435012) (lf 954857684640120876) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1974447) (lf 1103464381204840456) (lf 1974447) (lf 1974447)) (node (lf 51683154083866) (lf 101166479114282) (lf 51683154083866) (lf 51683154083866)) (lf 3227975)) (node (node (lf 7969822190145161576584) (lf 9150566944242804670516) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 35738356211759) (lf 1130491477735243802) (lf 35738356211759) (lf 35738356211759)) (lf 57181383442468) (lf 112155286749191)) (node (node (lf 14966579355) (lf 8486421110491804434490) (lf 14966579355) (lf 14966579355)) (node (lf 14564237449) (lf 138001460543550) (lf 14564237449) (lf 14564237449)) (lf 974899) (lf 85772107743256)))) (node (node (node (node (lf 286731) (lf 1008889885857595416) (lf 286731) (lf 286731)) (node (lf 864779649745649816) (lf 1116994970223198266) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 5167988804) (lf 5903624711100845686792) (lf 5167988804) (lf 5167988804)) (lf 9224480056518695862450)) (node (node (lf 94568470126724) (lf 10469425180) (lf 94568470126724) (lf 94568470126724)) (node (lf 58827831877675) (lf 14227947604) (lf 58827831877675) (lf 58827831877675)) (node (lf 9003002018649834406084) (lf 101165136658454) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3162383)) (node (node (lf 7822122132367603810436) (lf 8412724198492798189612) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3557179412) (lf 1130488178260787212) (lf 3557179412) (lf 3557179412)) (node (lf 1826911) (lf 1071967769371164742) (lf 1826911) (lf 1826911)) (lf 774702707851493400)) (node (node (lf 837756402579759250) (lf 981886979388424246) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 141300197744825) (lf 137999447277600) (lf 141300197744825) (lf 141300197744825)) (lf 135255434215590) (lf 13690830859))) (node (node (node (lf 873787397950718084) (lf 8043735262827291246616) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15235080355) (lf 123158187999296) (lf 15235080355) (lf 15235080355)) (node (lf 130305886822541) (lf 882806691161735176) (lf 130305886822541) (lf 130305886822541)) (lf 8121139288)) (node (node (lf 1695919) (lf 119857237147676) (lf 1695919) (lf 1695919)) (node (lf 3020242956) (lf 8486529217773582450784) (lf 3020242956) (lf 3020242956)) (node (lf 66526426865689) (lf 882806692772347936) (lf 66526426865689) (lf 66526426865689)) (lf 3195163)) (node (node (lf 711652314142883974) (lf 981883680853508148) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 531454995955236886) (lf 1130491477332590612) (lf 531454995955236886) (lf 531454995955236886)) (lf 53332622901280) (lf 774704906874748956)) (node (node (lf 88521223397517) (lf 1080980466318344246) (lf 88521223397517) (lf 88521223397517)) (node (lf 1017928978064244931) (lf 134702523793446) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 16175177901) (lf 1117015860944044043))) (node (node (node (lf 13221601413) (lf 8855464059666025971736) (lf 13221601413) (lf 13221601413)) (node (lf 12148121765) (lf 8412724216084984234060) (lf 12148121765) (lf 12148121765)) (node (lf 15101190349) (lf 666609715362562060) (lf 15101190349) (lf 15101190349)) (lf 2105565)) (node (node (lf 14161207443) (lf 9150666010240467468316) (lf 14161207443) (lf 14161207443)) (node (lf 1433767) (lf 1117018059967381604) (lf 1433767) (lf 1433767)) (node (lf 15101272277) (lf 882806693175001126) (lf 15101272277) (lf 15101272277)) (lf 3244331)) (node (node (lf 88520954929289) (lf 8043735278220454035508) (lf 88520954929289) (lf 88520954929289)) (node (lf 34088820228122) (lf 1130496975025029142) (lf 34088820228122) (lf 34088820228122)) (lf 7181492323) (lf 98965106638900)) (node (node (lf 2080595991) (lf 1117018059967332406) (lf 2080595991) (lf 2080595991)) (node (lf 14295801989) (lf 1130534359763107882) (lf 14295801989) (lf 14295801989)) (lf 1974385) (lf 868359))) (node (node (node (lf 1188963496839159814) (lf 8855211860285916020764) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 88859811120685952352403462) (lf 8412724220483030745172) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14295916691) (lf 7010456383720266088468) (lf 14295916691) (lf 14295916691)) (lf 3260675)) (node (node (lf 99516071190675) (lf 1080958476085542956) (lf 99516071190675) (lf 99516071190675)) (node (lf 1974465) (lf 1130493675550572552) (lf 1974465) (lf 1974465)) (node (lf 122610245001371) (lf 882809992917844030) (lf 122610245001371) (lf 122610245001371)) (lf 3195211)) (node (node (lf 32437539397651) (lf 1008905279691817012) (lf 32437539397651) (lf 32437539397651)) (node (lf 11732412989545260630046) (lf 138001058578458) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1099008066820260036) (lf 126452897726518)) (node (node (lf 8191210140627843104918) (lf 8412670162993851039802) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 50032947060803) (lf 1130534361105285182) (lf 50032947060803) (lf 50032947060803)) (lf 64877763379250) (lf 8043555118842196099096)))) (node (node (node (node (lf 548899) (lf 1080947480969265176) (lf 548899) (lf 548899)) (node (lf 1008911880453062808) (lf 9150503900445091135552) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 13758980293) (lf 6124994647185017716744) (lf 13758980293) (lf 13758980293)) (lf 2007221)) (node (node (lf 918828892453707908) (lf 9150449837458353291292) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 90068884532267569981440010) (lf 8412724223781565628506) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 9003002018649834291348) (lf 82470351978518) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3293455)) (node (node (lf 7822230220957885309060) (lf 8855464070661142249516) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 99517816152213) (lf 1130496974353940492) (lf 99517816152213) (lf 99517816152213)) (lf 1576312102422429726) (lf 864774695634010123)) (node (node (lf 981886983952621714) (lf 12482723894) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 17248559289) (lf 1103473179177041956) (lf 17248559289) (lf 17248559289)) (lf 66527500755045) (lf 1035944471588290644))) (node (node (node (lf 2483101701) (lf 8855392002071987912728) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 1035933474525855808) (lf 1351717) (lf 1351717)) (node (lf 6375989323) (lf 8781505937789120135176) (lf 6375989323) (lf 6375989323)) (lf 1153058410315284696)) (node (node (lf 2214731785) (lf 123155772080156) (lf 2214731785) (lf 2214731785)) (node (lf 11611234445) (lf 8855473106447699329120) (lf 11611234445) (lf 11611234445)) (node (lf 1549304248486494232) (lf 101165808025632) (lf 1549304248486494232) (lf 1549304248486494232)) (lf 3211553)) (node (node (lf 48929945346069) (lf 98963160481844) (lf 48929945346069) (lf 48929945346069)) (node (lf 16711622837) (lf 134702523645972) (lf 16711622837) (lf 16711622837)) (lf 15101321433) (lf 1116978478555529244)) (node (node (lf 121506840682637) (lf 1035947767908483126) (lf 121506840682637) (lf 121506840682637)) (node (lf 11953940561512599404548) (lf 137999849930790) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1080994217999302828) (lf 1035953267681312868))) (node (node (node (lf 73735) (lf 8855473066865280729112) (lf 73735) (lf 73735)) (node (lf 15369412773) (lf 8855464088253328293964) (lf 15369412773) (lf 15369412773)) (node (lf 1974477) (lf 666609717644263436) (lf 1974477) (lf 1974477)) (lf 1153058959936815324)) (node (node (lf 29139004465171) (lf 7822230229749414133804) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819226795) (lf 15435907174) (lf 12819226795) (lf 12819226795)) (node (lf 16711950553) (lf 999900283486847014) (lf 16711950553) (lf 16711950553)) (lf 3277119)) (node (node (lf 119307280507017) (lf 954862084163272756) (lf 119307280507017) (lf 119307280507017)) (node (lf 1126004372998078634) (lf 1130507970141470742) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 15369789603) (lf 1026919680147488820)) (node (node (lf 6375596055) (lf 15435874358) (lf 6375596055) (lf 6375596055)) (node (lf 8412670172895966150788) (lf 16845832262) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 925800) (lf 16644104312))) (node (node (node (lf 221195) (lf 8412526031313100505116) (lf 221195) (lf 221195)) (node (lf 1368229) (lf 9150593983432754987092) (lf 1368229) (lf 1368229)) (node (lf 14698569923) (lf 720657311219318804) (lf 14698569923) (lf 14698569923)) (lf 3178761)) (node (node (lf 117110136283283) (lf 105564659515436) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959857203) (lf 134702523547656) (lf 3959857203) (lf 3959857203)) (node (lf 9224362949183415074970) (lf 999903583229689918) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3211615)) (node (node (lf 50031738707987) (lf 8486529193584326639668) (lf 50031738707987) (lf 50031738707987)) (node (lf 105565935583390) (lf 1130514567479771162) (lf 105565935583390) (lf 105565935583390)) (lf 1099008066820014244) (lf 442379)) (node (node (lf 53328528777241) (lf 8486484160886587736122) (lf 53328528777241) (lf 53328528777241)) (node (lf 58829979607107) (lf 138003608223814) (lf 58829979607107) (lf 58829979607107)) (lf 2007251) (lf 9150359763266782461976)))) (node (node (node (node (lf 1335429) (lf 9150422813661565763608) (lf 1335429) (lf 1335429)) (node (lf 2886000675) (lf 116561118134336) (lf 2886000675) (lf 2886000675)) (node (lf 112713566560397) (lf 828747002958528520) (lf 112713566560397) (lf 112713566560397)) (lf 7986798647)) (node (node (lf 647199) (lf 8043735265026314502172) (lf 647199) (lf 647199)) (node (lf 837765199746654370) (lf 125358956118106) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 122060287918230) (lf 828752501724708890) (lf 122060287918230) (lf 122060287918230)) (lf 3277077)) (node (node (lf 84022336846697872777953286) (lf 126455380754476) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9002839869819446395028) (lf 137998105100300) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 15101321423) (lf 1026904286984699928)) (node (node (lf 15944730714125) (lf 954875276826345526) (lf 15944730714125) (lf 15944730714125)) (node (lf 4765294659) (lf 1130507971080994852) (lf 4765294659) (lf 4765294659)) (lf 1621361843598311524) (lf 1117009263874179083))) (node (node (node (lf 4630618117) (lf 119856968712216) (lf 4630618117) (lf 4630618117)) (node (lf 55528894341157) (lf 1116998268758081600) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449862223) (lf 5682263784414951669772) (lf 7449862223) (lf 7449862223)) (lf 1153058410180837560)) (node (node (lf 5570207763) (lf 9150611967044938924060) (lf 5570207763) (lf 5570207763)) (node (lf 1433647) (lf 15033253984) (lf 1433647) (lf 1433647)) (node (lf 16711885013) (lf 972865487422292000) (lf 16711885013) (lf 16711885013)) (lf 3309861)) (node (node (lf 18143619751945) (lf 102266661453876) (lf 18143619751945) (lf 18143619751945)) (node (lf 136902151184537) (lf 1130514567077117972) (lf 136902151184537) (lf 136902151184537)) (lf 141302345490593) (lf 810742499986800684)) (node (node (lf 990879889489084556) (lf 1035951066443415606) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15369543875) (lf 1130534359494672422) (lf 15369543875) (lf 15369543875)) (lf 13503521126143398363182) (lf 15301927012))) (node (node (node (lf 1122439) (lf 1116976278525526040) (lf 1122439) (lf 1122439)) (node (lf 125906229436549) (lf 9150621000632472748108) (lf 125906229436549) (lf 125906229436549)) (node (lf 1728595) (lf 7010483400919983849484) (lf 1728595) (lf 1728595)) (lf 17248952545)) (node (node (lf 46732801155093) (lf 8855247897879028072492) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040583343) (lf 16643981418) (lf 16040583343) (lf 16040583343)) (node (lf 1794139) (lf 909818389160575014) (lf 1794139) (lf 1794139)) (lf 3227973)) (node (node (lf 119309428072601) (lf 8265123228703135580212) (lf 119309428072601) (lf 119309428072601)) (node (lf 9224227823600260169882) (lf 1103492969447112726) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1876069) (lf 1116991671687872523)) (node (node (lf 12819112095) (lf 1117024657037197366) (lf 12819112095) (lf 12819112095)) (node (lf 1468229558850871302) (lf 16443179112) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 1974509) (lf 8412417942723020161048))) (node (node (node (lf 24740152582149) (lf 98966515908636) (lf 24740152582149) (lf 24740152582149)) (node (lf 1368201) (lf 8855464092651374805076) (lf 1368201) (lf 1368201)) (node (lf 48933972254741) (lf 828750302432985110) (lf 48933972254741) (lf 48933972254741)) (lf 3293449)) (node (node (lf 99516071190661) (lf 8265096202707324796972) (lf 99516071190661) (lf 99516071190661)) (node (lf 3959840787) (lf 137997836664840) (lf 3959840787) (lf 3959840787)) (node (lf 14832853197) (lf 111063023288394) (lf 14832853197) (lf 14832853197)) (lf 3211625)) (node (node (lf 85232590957989897410068490) (lf 8855473082258443518004) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1581121) (lf 1130493677161185312) (lf 1581121) (lf 1581121)) (lf 61029942616103) (lf 954868679756480523)) (node (node (lf 87045020344130017658339344) (lf 8412724206189379584058) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 120410282221763) (lf 138002266128458) (lf 120410282221763) (lf 120410282221763)) (lf 2023635) (lf 8412526029114077249560))))) (node (node (node (node (node (lf 286725) (lf 864774695634255896) (lf 286725) (lf 286725)) (node (lf 106113677893785) (lf 125356808634426) (lf 106113677893785) (lf 106113677893785)) (node (lf 119860593516738) (lf 138004682096744) (lf 119860593516738) (lf 119860593516738)) (lf 1859795)) (node (node (lf 95118293049477) (lf 1035913683047727132) (lf 95118293049477) (lf 95118293049477)) (node (lf 101166211170440) (lf 9150621005030519259220) (lf 101166211170440) (lf 101166211170440)) (node (lf 117112149942421) (lf 7969741119849947774998) (lf 117112149942421) (lf 117112149942421)) (lf 3260685)) (node (node (lf 117110136348821) (lf 116559775957036) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550824083) (lf 1103463281961631756) (lf 12550824083) (lf 12550824083)) (node (lf 14832804045) (lf 909831583300108350) (lf 14832804045) (lf 14832804045)) (lf 3187075)) (node (node (lf 120409073885339) (lf 9150666023434607001652) (lf 120409073885339) (lf 120409073885339)) (node (lf 532512) (lf 1103486373048336416) (lf 532512) (lf 532512)) (lf 135255904018658) (lf 1080976069815566412))) (node (node (node (lf 1335443) (lf 105563317338136) (lf 1335443) (lf 1335443)) (node (lf 15235063971) (lf 8486511185782886891584) (lf 15235063971) (lf 15235063971)) (node (lf 14832738445) (lf 7969741112153366380552) (lf 14832738445) (lf 14832738445)) (lf 66528440295513)) (node (node (lf 1695879) (lf 116558702215196) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 9150666044325327929434) (lf 1417261) (lf 1417261)) (node (lf 1777753) (lf 747685506053357600) (lf 1777753) (lf 1777753)) (lf 3277079)) (node (node (lf 10268893331) (lf 136350985551916) (lf 10268893331) (lf 10268893331)) (node (lf 65425170161703) (lf 1130485979774369812) (lf 65425170161703) (lf 65425170161703)) (lf 1843297) (lf 1116976278524854283)) (node (node (lf 15944663597068) (lf 1026937269984591926) (lf 15944663597068) (lf 15944663597068)) (node (lf 15235326147) (lf 137999715991588) (lf 15235326147) (lf 15235326147)) (lf 58830449360938) (lf 1117012562409111563))) (node (node (node (lf 10000343173) (lf 123155503644696) (lf 10000343173) (lf 10000343173)) (node (lf 15369281699) (lf 8855392030659290234956) (lf 15369281699) (lf 15369281699)) (node (lf 16040714443) (lf 828743704692031500) (lf 16040714443) (lf 16040714443)) (lf 2056413)) (node (node (lf 14161191059) (lf 126454307012636) (lf 14161191059) (lf 14161191059)) (node (lf 7449468967) (lf 8855473108646722584676) (lf 7449468967) (lf 7449468967)) (node (lf 2040025) (lf 8781505953182282924068) (lf 2040025) (lf 2040025)) (lf 3309863)) (node (node (lf 84122774184073) (lf 8855355988668131672116) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638576050203) (lf 1130491477466808342) (lf 34638576050203) (lf 34638576050203)) (lf 1859683) (lf 1035922481355735084)) (node (node (lf 2214846487) (lf 1035953265466703926) (lf 2214846487) (lf 2214846487)) (node (lf 15369609413) (lf 1130514568553513002) (lf 15369609413) (lf 15369609413)) (lf 131957436039342) (lf 15435874315))) (node (node (node (lf 9739988966106397196292) (lf 6641602571436743295004) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10847144907794593103878) (lf 136353133035596) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1745107) (lf 5903633724897170210836) (lf 1745107) (lf 1745107)) (lf 3195139)) (node (node (lf 83418980732527781374738436) (lf 981879282806997036) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16174817455) (lf 1130485978969063432) (lf 16174817455) (lf 16174817455)) (node (lf 50033282596890) (lf 7231979454286396899370) (lf 50033282596890) (lf 50033282596890)) (lf 3260743)) (node (node (lf 7969822190145161560200) (lf 119858847760436) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 96111964126363120197550110) (lf 1130493676758532122) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 55531914428452) (lf 112155286749195)) (node (node (lf 12819095703) (lf 918836585679126586) (lf 12819095703) (lf 12819095703)) (node (lf 1777801) (lf 1130514569895690302) (lf 1777801) (lf 1777801)) (lf 811091) (lf 6641602569237720039448)))) (node (node (node (node (lf 548875) (lf 1026904284635512856) (lf 548875) (lf 548875)) (node (lf 1008894837821505688) (lf 12483117114) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 5167988748) (lf 828743704423596040) (lf 5167988748) (lf 5167988748)) (lf 2040053)) (node (node (lf 112160656171140) (lf 837755299711893532) (lf 112160656171140) (lf 112160656171140)) (node (lf 90067113590792198824411146) (lf 9150666041026793046100) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 9003002018649834406036) (lf 972878684648833046) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3211535)) (node (node (lf 7822230220957885309074) (lf 1008900881645305900) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 29140413874196) (lf 1130491476795719692) (lf 29140413874196) (lf 29140413874196)) (node (lf 53332690034767) (lf 1071967769371410506) (lf 53332690034767) (lf 53332690034767)) (lf 774702701744422923)) (node (node (lf 981871590655615122) (lf 1035930175722176566) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953575585) (lf 1130514567882424352) (lf 12953575585) (lf 12953575585)) (lf 135255904018598) (lf 1008922871206674439))) (node (node (node (lf 1089541) (lf 8265096191712208519192) (lf 1089541) (lf 1089541)) (node (lf 12013887651) (lf 1026926275271098432) (lf 12013887651) (lf 12013887651)) (node (lf 8707854107422429315212) (lf 101164197134344) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8121024600)) (node (node (lf 113261375897734) (lf 8412724189696705167388) (lf 113261375897734) (lf 113261375897734)) (node (lf 24741830492172) (lf 1026943867457142880) (lf 24741830492172) (lf 24741830492172)) (node (lf 66526963769369) (lf 101165807747104) (lf 66526963769369) (lf 66526963769369)) (lf 3244315)) (node (node (lf 1253401) (lf 1008905279020384308) (lf 1253401) (lf 1253401)) (node (lf 12953526453) (lf 1130493676355878932) (lf 12953526453) (lf 12953526453)) (lf 6510329888) (lf 810733703893778460)) (node (node (lf 86322065875085) (lf 1117009263874179126) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613893) (lf 138001058676774) (lf 1613893) (lf 1613893)) (lf 15906676941) (lf 15033171975))) (node (node (node (lf 11074183301) (lf 9150611964845915668504) (lf 11074183301) (lf 11074183301)) (node (lf 11611185285) (lf 9150593979034708475980) (lf 11611185285) (lf 11611185285)) (node (lf 1843407) (lf 7453151215494289850380) (lf 1843407) (lf 1843407)) (lf 2007277)) (node (node (lf 14161240211) (lf 131951865233436) (lf 14161240211) (lf 14161240211)) (node (lf 1564847) (lf 15301689444) (lf 1564847) (lf 1564847)) (node (lf 123709622493337) (lf 101166210400294) (lf 123709622493337) (lf 123709622493337)) (lf 3260715)) (node (node (lf 101715631349911) (lf 8265096207105371308084) (lf 101715631349911) (lf 101715631349911)) (node (lf 32438948806682) (lf 134702523662358) (lf 32438948806682) (lf 32438948806682)) (lf 7181459523) (lf 864790088797028363)) (node (node (lf 4228112411) (lf 15301640246) (lf 4228112411) (lf 4228112411)) (node (lf 15369543813) (lf 134702926594110) (lf 15369543813) (lf 15369543813)) (lf 7584202856) (lf 868363))) (node (node (node (lf 1122437) (lf 94568469331996) (lf 1122437) (lf 1122437)) (node (lf 15503515811) (lf 8486511196778003169364) (lf 15503515811) (lf 15503515811)) (node (lf 1794259) (lf 828750302298767380) (lf 1794259) (lf 1794259)) (lf 3293443)) (node (node (lf 117108257235091) (lf 1116987273641377836) (lf 117108257235091) (lf 117108257235091)) (node (lf 131954281660588) (lf 1103473177297993736) (lf 131954281660588) (lf 131954281660588)) (node (lf 9224371956933029675210) (lf 104465953243198) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3178841)) (node (node (lf 50029725442067) (lf 8855446060660679245876) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115691405471) (lf 1130507970409906202) (lf 106115691405471) (lf 106115691405471)) (lf 1099008066820260004) (lf 131950455947318)) (node (node (lf 1318945) (lf 8486457139288823463994) (lf 1318945) (lf 1318945)) (node (lf 58829040083011) (lf 1130525565414785092) (lf 58829040083011) (lf 58829040083011)) (lf 2023669) (lf 8412490000317058220056)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116976278525100056) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 8412670166292385923136) (lf 1335331) (lf 1335331)) (node (lf 14832738507) (lf 828744803935240200) (lf 14832738507) (lf 14832738507)) (lf 2023543)) (node (node (lf 253969) (lf 105563585773596) (lf 253969) (lf 253969)) (node (lf 102816082665643) (lf 9150593986731289870426) (lf 102816082665643) (lf 102816082665643)) (node (lf 16577716441) (lf 1071939182068809750) (lf 16577716441) (lf 16577716441)) (lf 3178773)) (node (node (lf 1237015) (lf 9150611975841031946284) (lf 1237015) (lf 1237015)) (node (lf 101716973625493) (lf 138001058463756) (lf 101716973625493) (lf 101716973625493)) (lf 15101321435) (lf 918817895927611416)) (node (node (lf 1286173) (lf 1026926274868150326) (lf 1286173) (lf 1286173)) (node (lf 17248559265) (lf 1130494776941264932) (lf 17248559265) (lf 17248559265)) (lf 66528037642343) (lf 1080980467862077524))) (node (node (node (lf 4630585349) (lf 9150539907251877609496) (lf 4630585349) (lf 4630585349)) (node (lf 29140078338083) (lf 8855473088855513284672) (lf 29140078338083) (lf 29140078338083)) (node (lf 7449731147) (lf 972852292208869384) (lf 7449731147) (lf 7449731147)) (lf 1153058410315284664)) (node (node (lf 1204243) (lf 8486529180390187106332) (lf 1204243) (lf 1204243)) (node (lf 11611185293) (lf 126458870415456) (lf 11611185293) (lf 11611185293)) (node (lf 1549304248956297240) (lf 855771897110446112) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 3244321)) (node (node (lf 18143619768329) (lf 1080962874132054068) (lf 18143619768329) (lf 18143619768329)) (node (lf 136901614280857) (lf 138001058529300) (lf 136901614280857) (lf 136901614280857)) (lf 123710025179297) (lf 1116978477548142603)) (node (node (lf 121506572181645) (lf 1080983764853276726) (lf 121506572181645) (lf 121506572181645)) (node (lf 11953940565910645915652) (lf 1130514568285077542) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1957999) (lf 1080989263955099748))) (node (node (node (lf 188423) (lf 9150620972045170425880) (lf 188423) (lf 188423)) (node (lf 15369281669) (lf 9150611993433217990732) (lf 15369281669) (lf 15369281669)) (node (lf 16175079629) (lf 8781316788803793485836) (lf 16175079629) (lf 16175079629)) (lf 17249018097)) (node (node (lf 46732801122323) (lf 8043591158634331406380) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040452267) (lf 131956831289446) (lf 16040452267) (lf 16040452267)) (node (lf 15101272217) (lf 101166210678822) (lf 15101272217) (lf 15101272217)) (lf 3350935)) (node (node (lf 88520954912905) (lf 8855392017465150701620) (lf 88520954912905) (lf 88520954912905)) (node (lf 1126004372998078618) (lf 1130511268676403222) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 15504007363) (lf 1035926879402246196)) (node (node (lf 6375858207) (lf 131948912394294) (lf 6375858207) (lf 6375858207)) (node (lf 1468216364241534982) (lf 138002266783818) (lf 1468216364241534982) (lf 1468216364241534982)) (lf 16175194349) (lf 16643981323))) (node (node (node (lf 352267) (lf 8486313007608072929308) (lf 352267) (lf 352267)) (node (lf 12416508069) (lf 123159530176596) (lf 12416508069) (lf 12416508069)) (node (lf 14698569875) (lf 828753600833699860) (lf 14698569875) (lf 14698569875)) (lf 3211529)) (node (node (lf 86321931657349) (lf 8855355984270085161004) (lf 86321931657349) (lf 86321931657349)) (node (lf 3557187619) (lf 138001058430984) (lf 3557187619) (lf 3557187619)) (node (lf 9224371956382669815962) (lf 104465953521726) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3277151)) (node (node (lf 85231410240267290920763402) (lf 8855464075059188760628) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864796144299262110) (lf 1130525562596212762) (lf 864796144299262110) (lf 864796144299262110)) (lf 1892455) (lf 1116994971229945914)) (node (node (lf 53330676293661) (lf 981886980462428218) (lf 53330676293661) (lf 53330676293661)) (node (lf 99739700883462732043010058) (lf 16845176902) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2007219) (lf 94568200896536)))) (node (node (node (node (lf 1597573) (lf 102264782405656) (lf 1597573) (lf 1597573)) (node (lf 3422871587) (lf 981890278997311552) (lf 3422871587) (lf 3422871587)) (node (lf 121509793849485) (lf 828750301493461000) (lf 121509793849485) (lf 121509793849485)) (lf 16712130791)) (node (node (lf 647215) (lf 8412670146501176623132) (lf 647215) (lf 647215)) (node (lf 95669055742114) (lf 1035947768177016922) (lf 95669055742114) (lf 95669055742114)) (node (lf 1108007568621060246) (lf 828753601236353050) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3326229)) (node (node (lf 10256524826167014998022) (lf 1080958476085968940) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1098977826827436180) (lf 1130514566540247052) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 15101321375) (lf 1035911486239457304)) (node (node (lf 18143888187405) (lf 1080976068271767606) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033730115) (lf 137999715713060) (lf 5033730115) (lf 5033730115)) (lf 61030076801067) (lf 14227767303))) (node (node (node (lf 2483200005) (lf 8412724187497681911832) (lf 2483200005) (lf 2483200005)) (node (lf 10773132750418740527108) (lf 12885770304) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1695947) (lf 5903624713299868942348) (lf 1695947) (lf 1695947)) (lf 2056411)) (node (node (lf 1812127763) (lf 125354795368476) (lf 1812127763) (lf 1812127763)) (node (lf 3154468903) (lf 9150666047623862812768) (lf 3154468903) (lf 3154468903)) (node (lf 14564368537) (lf 1071944679627227168) (lf 14564368537) (lf 14564368537)) (lf 3162407)) (node (node (lf 48930482233365) (lf 105565196386356) (lf 48930482233365) (lf 48930482233365)) (node (lf 16711622809) (lf 1130525562193559572) (lf 16711622809) (lf 16711622809)) (lf 15101304993) (lf 810742494416699403)) (node (node (lf 990878240020267148) (lf 123152416636982) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 117111747289283) (lf 138001058709546) (lf 117111747289283) (lf 117111747289283)) (lf 132507192058063) (lf 15301640203))) (node (node (node (lf 1237127) (lf 10201415704) (lf 1237127) (lf 1237127)) (node (lf 8412526040113556504708) (lf 126457528238156) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6107603027) (lf 828753600296828940) (lf 6107603027) (lf 6107603027)) (lf 17248821441)) (node (node (lf 29139004465157) (lf 9150395803058917769260) (lf 29139004465157) (lf 29139004465157)) (node (lf 1433773) (lf 136355548954736) (lf 1433773) (lf 1433773)) (node (lf 52232909905947) (lf 909818391173873702) (lf 52232909905947) (lf 52232909905947)) (lf 3342661)) (node (node (lf 7969714099905612644488) (lf 8412697181293080428596) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1564735) (lf 1130514567211335702) (lf 1564735) (lf 1564735)) (lf 57731139264549) (lf 12080701492)) (node (node (lf 14966595743) (lf 16107044918) (lf 14966595743) (lf 14966595743)) (node (lf 12027736546106338197510) (lf 134706147819630) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2105585) (lf 8486204919017992585240))) (node (node (node (lf 42334217805837) (lf 837755296490635292) (lf 42334217805837) (lf 42334217805837)) (node (lf 1515685) (lf 9150611997831264501844) (lf 1515685) (lf 1515685)) (node (lf 48384216547396) (lf 7969714098252183502870) (lf 48384216547396) (lf 48384216547396)) (lf 3326217)) (node (node (lf 117108257235077) (lf 8486457131592242069548) (lf 117108257235077) (lf 117108257235077)) (node (lf 12550840499) (lf 1130514566271811592) (lf 12550840499) (lf 12550840499)) (node (lf 14832853149) (lf 1071967774337515594) (lf 14832853149) (lf 14832853149)) (lf 3342697)) (node (node (lf 102815008792731) (lf 9150620987438333214772) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362584096) (lf 1103473178908606496) (lf 4362584096) (lf 4362584096)) (lf 57731273252903) (lf 1116998268757737483)) (node (node (lf 87046200935750735069642768) (lf 8486511182484352008250) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 981897982156300482) (lf 1130534361910591562) (lf 981897982156300482) (lf 981897982156300482)) (lf 2023603) (lf 8486313005409049673752))))) (node (node (node (node (node (lf 548869) (lf 954846689523843096) (lf 548869) (lf 548869)) (node (lf 123705863938201) (lf 1035930175990972474) (lf 123705863938201) (lf 123705863938201)) (node (lf 1679437) (lf 5460866824533992112136) (lf 1679437) (lf 1679437)) (lf 1859763)) (node (node (lf 112710479093893) (lf 85769020948508) (lf 112710479093893) (lf 112710479093893)) (node (lf 1400875) (lf 126458065109076) (lf 1400875) (lf 1400875)) (node (lf 119311307415701) (lf 855785094336987158) (lf 119311307415701) (lf 119311307415701)) (lf 3293453)) (node (node (lf 117110136283269) (lf 8855419034664868462636) (lf 117110136283269) (lf 117110136283269)) (node (lf 1482805) (lf 1130484879725854732) (lf 1482805) (lf 1482805)) (node (lf 14832803997) (lf 1071961172301643838) (lf 14832803997) (lf 14832803997)) (lf 3219847)) (node (node (lf 102815008776339) (lf 131953475846196) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953575609) (lf 1130507970812559392) (lf 12953575609) (lf 12953575609)) (lf 1108016365720846502) (lf 1117004866834595916))) (node (node (node (lf 1597587) (lf 9150503878454858579992) (lf 1597587) (lf 1597587)) (node (lf 11476983971) (lf 8855446067257749012544) (lf 11476983971) (lf 11476983971)) (node (lf 15906480269) (lf 828755799051681800) (lf 15906480269) (lf 15906480269)) (lf 66528373178456)) (node (node (lf 1433759) (lf 8412697168098940895260) (lf 1433759) (lf 1433759)) (node (lf 24741897609229) (lf 131956025983066) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526963769429) (lf 828755800662294560) (lf 66526963769429) (lf 66526963769429)) (lf 3293463)) (node (node (lf 10671562903) (lf 864790088797044788) (lf 10671562903) (lf 10671562903)) (node (lf 531458844581576742) (lf 1130488178797658132) (lf 531458844581576742) (lf 531458844581576742)) (lf 53332690018337) (lf 10200743943)) (node (node (lf 17594132365324) (lf 1035944469373550646) (lf 17594132365324) (lf 17594132365324)) (node (lf 14161633475) (lf 1130534359360454692) (lf 14161633475) (lf 14161633475)) (lf 16175177957) (lf 14630838362))) (node (node (node (lf 10000375941) (lf 8486529178191163850776) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565667) (lf 9150539935839179931724) (lf 125905692565667) (lf 125905692565667)) (node (lf 16040845519) (lf 7010429357724455305228) (lf 16040845519) (lf 16040845519)) (lf 2105589)) (node (node (lf 10403111059) (lf 1080949679992946716) (lf 10403111059) (lf 10403111059)) (node (lf 7449600047) (lf 9150621013826612281444) (lf 7449600047) (lf 7449600047)) (node (lf 1777817) (lf 828755801064947750) (lf 1777817) (lf 1777817)) (lf 3326247)) (node (node (lf 101715094462613) (lf 9150503893848021368884) (lf 101715094462613) (lf 101715094462613)) (node (lf 34088820293674) (lf 1103473178237517846) (lf 34088820293674) (lf 34088820293674)) (lf 6913040483) (lf 94565113888779)) (node (node (lf 4228128799) (lf 125351439925302) (lf 4228128799) (lf 4228128799)) (node (lf 13758931077) (lf 1130525563669954602) (lf 13758931077) (lf 13758931077)) (lf 1080995317645164718) (lf 131950455947370))) (node (node (node (lf 1188959098322862084) (lf 774704901438930972) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 10847144912192639614982) (lf 8412697198885266473044) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14698586323) (lf 828744804740546580) (lf 14698586323) (lf 14698586323)) (lf 3227907)) (node (node (lf 83418980840614172431630340) (lf 1008900880973873196) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1581229) (lf 1130488177992351752) (lf 1581229) (lf 1581229)) (node (lf 122610379350171) (lf 855777392386883626) (lf 122610379350171) (lf 122610379350171)) (lf 3293511)) (node (node (lf 1269787) (lf 8412724202890844700724) (lf 1269787) (lf 1269787)) (node (lf 11732417495893935505438) (lf 1130494776270176282) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 57181383196708) (lf 116557292929078)) (node (node (lf 14966579351) (lf 9150503897146556252218) (lf 14966579351) (lf 14966579351)) (node (lf 14497120392) (lf 1130525565012131902) (lf 14497120392) (lf 14497120392)) (lf 811059) (lf 7084324427007554584600)))) (node (node (node (node (lf 286739) (lf 1035911484024471576) (lf 286739) (lf 286739)) (node (lf 1008911880453079196) (lf 131953878499386) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 42336164282380) (lf 7969660047360073564168) (lf 42336164282380) (lf 42336164282380)) (lf 2007269)) (node (node (lf 112161729912964) (lf 102265050841116) (lf 112161729912964) (lf 112161729912964)) (node (lf 90068884478223274941366282) (lf 131955623329876) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9002984002601856041108) (lf 101165136936982) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3244303)) (node (node (lf 7822230218758660702340) (lf 123156845821996) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3557064724) (lf 1130493675819008012) (lf 3557064724) (lf 3557064724)) (lf 53332690034719) (lf 810731504870522904)) (node (node (lf 981886983952629915) (lf 102261695397942) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17248559295) (lf 1130525562998865952) (lf 17248559295) (lf 17248559295)) (lf 1108016365720846502) (lf 1008922871206674443))) (node (node (node (lf 872488965) (lf 8412670144302153367576) (lf 872488965) (lf 872488965)) (node (lf 15235113123) (lf 8855464081656258527296) (lf 15235113123) (lf 15235113123)) (node (lf 1695823) (lf 972878683709308936) (lf 1695823) (lf 1695823)) (lf 141303956299961)) (node (node (lf 1140957193) (lf 8855446047466539712540) (lf 1140957193) (lf 1140957193)) (node (lf 3020193804) (lf 8855464099248444571744) (lf 3020193804) (lf 3020193804)) (node (lf 1549304248956297300) (lf 909828290536620064) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 3277083)) (node (node (lf 18143619768341) (lf 1026919677798301748) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115288703129) (lf 1130494775867523092) (lf 106115288703129) (lf 106115288703129)) (lf 6510280736) (lf 864776894657298443)) (node (node (lf 88521223348365) (lf 14227767350) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042086981) (lf 1130507971215212582) (lf 55531042086981) (lf 55531042086981)) (lf 15906676909) (lf 15033491552))) (node (node (node (lf 13221666949) (lf 125354526933016) (lf 13221666949) (lf 13221666949)) (node (lf 15369347237) (lf 123158993305676) (lf 15369347237) (lf 15369347237)) (node (lf 1974479) (lf 7969660049559096819724) (lf 1974479) (lf 1974479)) (lf 2007261)) (node (node (lf 7748434236364146507923) (lf 136349911810076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1958063) (lf 131956697071716) (lf 1958063) (lf 1958063)) (node (lf 16711885013) (lf 909828290939273254) (lf 16711885013) (lf 16711885013)) (lf 3309867)) (node (node (lf 119307817394327) (lf 8412670159695316156468) (lf 119307817394327) (lf 119307817394327)) (node (lf 105015911211163) (lf 138001058545686) (lf 105015911211163) (lf 105015911211163)) (lf 15504023779) (lf 954862086109429812)) (node (node (lf 6375596059) (lf 126450951569462) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311429) (lf 138001461477438) (lf 125907840311429) (lf 125907840311429)) (lf 7584202856) (lf 1117024658043895920))) (node (node (node (lf 1253513) (lf 810733698457960476) (lf 1253513) (lf 1253513)) (node (lf 15503581351) (lf 1008922871877861460) (lf 15503581351) (lf 15503581351)) (node (lf 1728707) (lf 7010483405318030360596) (lf 1728707) (lf 1728707)) (lf 3318163)) (node (node (lf 99516339626131) (lf 11543167020) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466419) (lf 1130494775062216712) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675162) (lf 909831590682116158) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3227993)) (node (node (lf 50031738724379) (lf 9150593965840568942644) (lf 50031738724379) (lf 50031738724379)) (node (lf 864796144299262110) (lf 1130511268944838682) (lf 864796144299262110) (lf 864796144299262110)) (lf 1099004218327990436) (lf 136348502523958)) (node (node (lf 53330676293663) (lf 8855392020763685584954) (lf 53330676293663) (lf 53330676293663)) (node (lf 58829979623499) (lf 138002265882694) (lf 58829979623499) (lf 58829979623499)) (lf 2056437) (lf 774702705905336344)))) (node (node (node (node (lf 1106053) (lf 10200989720) (lf 1106053) (lf 1106053)) (node (lf 2617548835) (lf 8486457142587358347328) (lf 2617548835) (lf 2617548835)) (node (lf 15906480331) (lf 7969669054559328321544) (lf 15906480331) (lf 15906480331)) (lf 8121147495)) (node (node (lf 385041) (lf 8412634117704157593628) (lf 385041) (lf 385041)) (node (lf 102815948431523) (lf 123159932829786) (lf 102815948431523) (lf 102815948431523)) (node (lf 14967054487) (lf 972859989864153110) (lf 14967054487) (lf 14967054487)) (lf 3195157)) (node (node (lf 30238247673875) (lf 125355869110316) (lf 30238247673875) (lf 30238247673875)) (node (lf 1098979476296319140) (lf 1130507969470382092) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 123710025195727) (lf 954846692946640920)) (node (node (lf 18143888236565) (lf 1080969471201902646) (lf 18143888236565) (lf 18143888236565)) (node (lf 1153027620231119008) (lf 1130496975964553252) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 66528037642341) (lf 1080980466318344203))) (node (node (node (lf 1409392645) (lf 116558433779736) (lf 1409392645) (lf 1409392645)) (node (lf 55528894275619) (lf 126456722931776) (lf 55528894275619) (lf 55528894275619)) (node (lf 6375989319) (lf 8781623031379431981064) (lf 6375989319) (lf 6375989319)) (lf 9445854497302812229816)) (node (node (lf 1543675923) (lf 1026906484061798428) (lf 1543675923) (lf 1543675923)) (node (lf 15906218125) (lf 1080987063388291168) (lf 15906218125) (lf 15906218125)) (node (lf 15101272277) (lf 972865486348402720) (lf 15101272277) (lf 15101272277)) (lf 3277089)) (node (node (lf 48930482233367) (lf 1116991671687888948) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953526425) (lf 1103486372243030036) (lf 12953526425) (lf 12953526425)) (lf 17248821471) (lf 10470088732)) (node (node (lf 720662262378037388) (lf 14630469686) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13758931139) (lf 1130525563401519142) (lf 13758931139) (lf 13758931139)) (lf 62129856929895) (lf 1117018060974129252))) (node (node (node (lf 319495) (lf 126454038577176) (lf 319495) (lf 319495)) (node (lf 125906229502117) (lf 125358016593996) (lf 125906229502117) (lf 125906229502117)) (node (lf 1974497) (lf 7010456379322219577356) (lf 1974497) (lf 1974497)) (lf 17249018081)) (node (node (lf 29139004497941) (lf 8264952087519248678956) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226791) (lf 136354877866086) (lf 12819226791) (lf 12819226791)) (node (lf 136904298930329) (lf 1071957877524906022) (lf 136904298930329) (lf 136904298930329)) (lf 3178821)) (node (node (lf 101715631349909) (lf 9150539922645040398388) (lf 101715631349909) (lf 101715631349909)) (node (lf 1126004372998013082) (lf 134700241305622) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 15504007331) (lf 1080962875676033076)) (node (node (lf 10805829787) (lf 136347495776310) (lf 10805829787) (lf 10805829787)) (node (lf 12027736546106338197510) (lf 134704671424600) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 17248952559) (lf 6346382606463792283672))) (node (node (node (lf 614411) (lf 8855247889082935050268) (lf 614411) (lf 614411)) (node (lf 11208532105) (lf 8486529211176512684116) (lf 11208532105) (lf 11208532105)) (node (lf 1744981) (lf 855785094202769428) (lf 1744981) (lf 1744981)) (lf 3227913)) (node (node (lf 99516339658901) (lf 9150503889449974857772) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557187603) (lf 1103486371437723656) (lf 3557187603) (lf 3557187603)) (node (lf 15101305051) (lf 1071961177267748926) (lf 15101305051) (lf 15101305051)) (lf 3318163)) (node (node (lf 85232590831888008332066826) (lf 9150611980239078457396) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105565935485086) (lf 137999044902938) (lf 105565935485086) (lf 105565935485086)) (lf 61029942616163) (lf 12483354682)) (node (node (lf 53330676293657) (lf 9150566947541339553850) (lf 53330676293657) (lf 53330676293657)) (node (lf 99740291179273090748661770) (lf 138004682096710) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2056439) (lf 7527082313574408159256)))) (node (node (node (node (lf 1204359) (lf 8412580072309605793816) (lf 1204359) (lf 1204359)) (node (lf 6644097059) (lf 9150566950839874437184) (lf 6644097059) (lf 6644097059)) (node (lf 14832738501) (lf 7969714090555602108424) (lf 14832738501) (lf 14832738501)) (lf 2040055)) (node (node (lf 81605370723245044590002182) (lf 8486457122796149047324) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 102266259734699) (lf 126458467762266) (lf 102266259734699) (lf 102266259734699)) (node (lf 135254427451542) (lf 828752502127362080) (lf 135254427451542) (lf 135254427451542)) (lf 3162391)) (node (node (lf 10256632912558071889926) (lf 1116987273641803820) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1098979476296204436) (lf 1130525561656688652) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 14967070927) (lf 83571944275992)) (node (node (lf 144131132739452940) (lf 1117004865827602486) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 5033746499) (lf 1130514568150859812) (lf 5033746499) (lf 5033746499)) (lf 61030076604459) (lf 14228185172))) (node (node (node (lf 4630683653) (lf 8486511163792654336024) (lf 4630683653) (lf 4630683653)) (node (lf 10773348923200854310916) (lf 136352327729216) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1827023) (lf 6051198665889813790732) (lf 1827023) (lf 1827023)) (lf 2056379)) (node (node (lf 10134659219) (lf 1035913683316555804) (lf 10134659219) (lf 10134659219)) (node (lf 4228243499) (lf 131956428636256) (lf 4228243499) (lf 4228243499)) (node (lf 1843417) (lf 828753601907441700) (lf 1843417) (lf 1843417)) (lf 3211559)) (node (node (lf 48929945329673) (lf 8265060178308352278580) (lf 48929945329673) (lf 48929945329673)) (node (lf 1116998273120764056) (lf 1130534358286712852) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 15101272225) (lf 954857688062918700)) (node (node (lf 990879889489035404) (lf 1080987063388209206) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125907840311491) (lf 1130507971483648042) (lf 125907840311491) (lf 125907840311491)) (lf 132507192058031) (lf 1080990363466727526))) (node (node (node (lf 1368199) (lf 9150666008041444212760) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 1117004865827848268) (lf 1368103) (lf 1368103)) (node (lf 5704933443) (lf 855785093665898508) (lf 5704933443) (lf 5704933443)) (lf 1157561459784024256)) (node (node (lf 46732801187861) (lf 98967589650476) (lf 46732801187861) (lf 46732801187861)) (node (lf 16174669997) (lf 1130480481410842632) (lf 16174669997) (lf 16174669997)) (node (lf 52232909840411) (lf 8781559997477323096102) (lf 52232909840411) (lf 52232909840411)) (lf 3162439)) (node (node (lf 7969822190145161576596) (lf 8486484157588052852788) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 35738356244535) (lf 1130525562327777302) (lf 35738356244535) (lf 35738356244535)) (lf 57731139018789) (lf 12080021515)) (node (node (lf 10671579287) (lf 16643981366) (lf 10671579287) (lf 10671579287)) (node (lf 1777861) (lf 138004682702958) (lf 1777861) (lf 1777861)) (lf 974947) (lf 8855139800492854706200))) (node (node (node (lf 80999653353768227677749252) (lf 918820090991263772) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1351817) (lf 125358553464916) (lf 1351817) (lf 1351817)) (node (lf 48384216547348) (lf 828752501456273430) (lf 48384216547348) (lf 48384216547348)) (lf 3178765)) (node (node (lf 117110136316053) (lf 954857686116761644) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170915) (lf 1130525561388253192) (lf 12148170915) (lf 12148170915)) (node (lf 15101305045) (lf 1071975470918910040) (lf 15101305045) (lf 15101305045)) (lf 3285391)) (node (node (lf 120407194837147) (lf 126455917625396) (lf 120407194837147) (lf 120407194837147)) (node (lf 532542) (lf 1130494776672829472) (lf 532542) (lf 532542)) (lf 61029808136231) (lf 12886007872)) (node (node (lf 88521357631641) (lf 8855446063959214129210) (lf 88521357631641) (lf 88521357631641)) (node (lf 113263389532354) (lf 138003608305758) (lf 113263389532354) (lf 113263389532354)) (lf 2056419) (lf 810731502924365848))))) (node (node (node (node (node (lf 155659) (lf 981868287690719256) (lf 155659) (lf 155659)) (node (lf 123708011454621) (lf 126456320278586) (lf 123708011454621) (lf 123708011454621)) (node (lf 42336231399437) (lf 5534689829625983565832) (lf 42336231399437) (lf 42336231399437)) (lf 1728691)) (node (node (lf 112711552966797) (lf 1080949679992520732) (lf 112711552966797) (lf 112711552966797)) (node (lf 32438747504683) (lf 1080980466318524500) (lf 32438747504683) (lf 32438747504683)) (node (lf 121510330671253) (lf 882806692101259286) (lf 121510330671253) (lf 121510330671253)) (lf 3326221)) (node (node (lf 6641530511650192507012) (lf 119858310889516) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3557179428) (lf 1130485979237498892) (lf 3557179428) (lf 3557179428)) (node (lf 14832738461) (lf 111057654333510) (lf 14832738461) (lf 14832738461)) (lf 702645113813434392)) (node (node (lf 120409073868947) (lf 136351522422836) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691389089) (lf 1130511269347491872) (lf 106115691389089) (lf 106115691389089)) (lf 130857387704486) (lf 13691314252))) (node (node (node (lf 1597603) (lf 112160387203096) (lf 1597603) (lf 1597603)) (node (lf 12013854883) (lf 9150593972437638709312) (lf 12013854883) (lf 12013854883)) (node (lf 121509793800333) (lf 855785093397463048) (lf 121509793800333) (lf 121509793800333)) (lf 8121139304)) (node (node (lf 1695903) (lf 8855419025868775440412) (lf 1695903) (lf 1695903)) (node (lf 3020242980) (lf 136354072559706) (lf 3020242980) (lf 3020242980)) (node (lf 53332287332377) (lf 855785095008075808) (lf 53332287332377) (lf 53332287332377)) (lf 3162395)) (node (node (lf 10671546515) (lf 918833285130797108) (lf 10671546515) (lf 10671546515)) (node (lf 531458844581576726) (lf 1103469879568367636) (lf 531458844581576726) (lf 531458844581576726)) (lf 6510329944) (lf 10201653272)) (node (node (lf 88521223397525) (lf 116555346772022) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235375299) (lf 1130496976098770982) (lf 15235375299) (lf 15235375299)) (lf 16175177933) (lf 14630469643))) (node (node (node (lf 11074117765) (lf 1026904285038542872) (lf 11074117765) (lf 11074117765)) (node (lf 125906229436579) (lf 116561923440716) (lf 125906229436579) (lf 125906229436579)) (node (lf 1695949) (lf 7231790286609372577804) (lf 1695949) (lf 1695949)) (lf 2105581)) (node (node (lf 12013723795) (lf 1116978477548781596) (lf 12013723795) (lf 12013723795)) (node (lf 1433771) (lf 126459138850916) (lf 1433771) (lf 1433771)) (node (lf 16711884953) (lf 855785095410728998) (lf 16711884953) (lf 16711884953)) (lf 3195179)) (node (node (lf 119307280507029) (lf 112162266251316) (lf 119307280507029) (lf 119307280507029)) (node (lf 34088820293658) (lf 1130494776001740822) (lf 34088820293658) (lf 34088820293658)) (lf 7181475939) (lf 1116987274648551468)) (node (node (lf 6375612447) (lf 1080989262411497526) (lf 6375612447) (lf 6375612447)) (node (lf 15369674949) (lf 138000118644778) (lf 15369674949) (lf 15369674949)) (lf 131407076245678) (lf 136348502524010))) (node (node (node (lf 1188963496369373188) (lf 7822194192156302082076) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 10847144912193109417990) (lf 119860995244116) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14295916739) (lf 7969669061156398088212) (lf 14295916739) (lf 14295916739)) (lf 3252619)) (node (node (lf 86321931657363) (lf 94565113970732) (lf 86321931657363) (lf 86321931657363)) (node (lf 1974445) (lf 1130491476527284232) (lf 1974445) (lf 1974445)) (node (lf 122610245066907) (lf 8781505956480817807402) (lf 122610245066907) (lf 122610245066907)) (lf 3342663)) (node (node (lf 50029859676187) (lf 8486511179185817124916) (lf 50029859676187) (lf 50029859676187)) (node (lf 11732417495893667069982) (lf 1130496975293464602) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 130307497435301) (lf 125353386082358)) (node (node (lf 14966841503) (lf 112162668904506) (lf 14966841503) (lf 14966841503)) (node (lf 1663051) (lf 138001460822078) (lf 1663051) (lf 1663051)) (lf 679987) (lf 7822194189957278826520)))) (node (node (node (node (lf 548883) (lf 83569997692952) (lf 548883) (lf 548883)) (node (lf 1008911880453079192) (lf 136351925076026) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 5167939596) (lf 5903633718300100444168) (lf 5167939596) (lf 5167939596)) (lf 2007253)) (node (node (lf 112161730035853) (lf 8412580074508629049372) (lf 112161730035853) (lf 112161730035853)) (node (lf 90068884532267570048622602) (lf 136353669906516) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 9003002017000365523092) (lf 972859988790263830) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3260687)) (node (node (lf 7822230220957683957892) (lf 1026915280154820652) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101716973740197) (lf 1130494775330652172) (lf 101716973740197) (lf 101716973740197)) (lf 12913153249393756454942) (lf 83571943850008)) (node (node (lf 981886983818403986) (lf 1080966172666970166) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953526433) (lf 1130534359092019232) (lf 12953526433) (lf 12953526433)) (lf 62129454243941) (lf 1026937272333533268))) (node (node (node (lf 1409359877) (lf 8486457120597125791768) (lf 1409359877) (lf 1409359877)) (node (lf 8338730055520019054755) (lf 125357211287616) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5302214727) (lf 101164197412872) (lf 5302214727) (lf 5302214727)) (lf 141303956054201)) (node (node (lf 2214731789) (lf 9150593952646429409308) (lf 2214731789) (lf 2214731789)) (node (lf 11611234469) (lf 125359358771296) (lf 11611234469) (lf 11611234469)) (node (lf 1549291054346960920) (lf 972878685319921696) (lf 1549291054346960920) (lf 1549291054346960920)) (lf 3178785)) (node (node (lf 13745439023113) (lf 1035926877187260468) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416622745) (lf 1130496974890811412) (lf 12416622745) (lf 12416622745)) (lf 15101321437) (lf 954848891969896476)) (node (node (lf 121506840682645) (lf 1026940568519524406) (lf 121506840682645) (lf 121506840682645)) (node (lf 11953868503918561476612) (lf 1130511269750145062) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 15906480301) (lf 15033171979))) (node (node (node (lf 1105927) (lf 1035911484293300248) (lf 1105927) (lf 1105927)) (node (lf 12148056197) (lf 8486529206778466173004) (lf 12148056197) (lf 12148056197)) (node (lf 1843405) (lf 8191020978444014092300) (lf 1843405) (lf 1843405)) (lf 1941725)) (node (node (lf 1220629) (lf 810742494550982700) (lf 1220629) (lf 1220629)) (node (lf 11745452199) (lf 136354743648356) (lf 11745452199) (lf 11745452199)) (node (lf 14564368537) (lf 972878685722574886) (lf 14564368537) (lf 14564368537)) (lf 3244351)) (node (node (lf 101715094462601) (lf 8486457135990288580660) (lf 101715094462601) (lf 101715094462601)) (node (lf 102816351084699) (lf 1103486372377247766) (lf 102816351084699) (lf 102816351084699)) (lf 15369789635) (lf 1008905281637974068)) (node (node (lf 4228112407) (lf 1080990361923141686) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182341) (lf 16443179078) (lf 125908377182341) (lf 125908377182341)) (lf 925806) (lf 16107233392))) (node (node (node (lf 106507) (lf 8043591149838238384156) (lf 106507) (lf 106507)) (node (lf 1035923583015338118) (lf 8855446078252865290324) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728659) (lf 7969714097152671875092) (lf 1728659) (lf 1728659)) (lf 3326211)) (node (node (lf 117108525670547) (lf 864785693569187884) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691421747) (lf 1130496974085505032) (lf 3691421747) (lf 3691421747)) (node (lf 9224371956933029609626) (lf 972881985465417790) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3277145)) (node (node (lf 50031738740763) (lf 123157382692916) (lf 50031738740763) (lf 50031738740763)) (node (lf 105565935583406) (lf 137999044624410) (lf 105565935583406) (lf 105565935583406)) (lf 9003074083391570215076) (lf 1105974)) (node (node (lf 35736342732825) (lf 116560715481146) (lf 35736342732825) (lf 35736342732825)) (node (lf 58829979639883) (lf 138003205521478) (lf 58829979639883) (lf 58829979639883)) (lf 2007267) (lf 8855211858086892765208)))) (node (node (node (node (lf 1204357) (lf 8855274908481676066840) (lf 1204357) (lf 1204357)) (node (lf 2885984291) (lf 8855392024062220468288) (lf 2885984291) (lf 2885984291)) (node (lf 13758980237) (lf 675614717875765256) (lf 13758980237) (lf 13758980237)) (lf 8121147447)) (node (node (lf 647185) (lf 8855355975473992138780) (lf 647185) (lf 647185)) (node (lf 102816082649251) (lf 8486529214475047567450) (lf 102816082649251) (lf 102816082649251)) (node (lf 135254830153938) (lf 7010483408616565243930) (lf 135254830153938) (lf 135254830153938)) (lf 3227925)) (node (node (lf 30238650343447) (lf 9150620983040286703660) (lf 30238650343447) (lf 30238650343447)) (node (lf 1098979476296319124) (lf 1130511268005314572) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 123710025195679) (lf 1008889888475185176)) (node (node (lf 18143888236557) (lf 12885426230) (lf 18143888236557) (lf 18143888236557)) (node (lf 1597507) (lf 138001058660388) (lf 1597507) (lf 1597507)) (lf 1621357445551800420) (lf 1117009264881107028))) (node (node (node (lf 2483134469) (lf 981868288764755992) (lf 2483134469) (lf 2483134469)) (node (lf 29140078338053) (lf 1080969471202246720) (lf 29140078338053) (lf 29140078338053)) (node (lf 7449731143) (lf 5534689831825006821388) (lf 7449731143) (lf 7449731143)) (lf 1121531563521802424)) (node (node (lf 1812111379) (lf 8855464061865049227292) (lf 1812111379) (lf 1812111379)) (node (lf 1062944631225090188) (lf 1117015860944126048) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1777877) (lf 87967910117408) (lf 1777877) (lf 1777877)) (lf 3195173)) (node (node (lf 48929945346057) (lf 12080037940) (lf 48929945346057) (lf 48929945346057)) (node (lf 16711688377) (lf 1130507970007253012) (lf 16711688377) (lf 16711688377)) (lf 15101321377) (lf 10469212171)) (node (node (lf 990879889489084564) (lf 1026943867054456886) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14295802051) (lf 137999850209318) (lf 14295802051) (lf 14295802051)) (lf 62129856929839) (lf 15301640199))) (node (node (node (lf 581639) (lf 1080947480969691160) (lf 581639) (lf 581639)) (node (lf 125905692565637) (lf 8855473095452583051340) (lf 125905692565637) (lf 125905692565637)) (node (lf 131956429406412) (lf 828750301761896460) (lf 131956429406412) (lf 131956429406412)) (lf 17249018049)) (node (node (lf 46731190542357) (lf 8412526040109193527340) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040452263) (lf 16107044970) (lf 16040452263) (lf 16040452263)) (node (lf 16711884953) (lf 8781505954281794551846) (lf 16711884953) (lf 16711884953)) (lf 3195205)) (node (node (lf 119307817394325) (lf 116560312827956) (lf 119307817394325) (lf 119307817394325)) (node (lf 1126002723126591642) (lf 137998776188950) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1035953273856082082) (lf 1116991672695062580)) (node (node (lf 10805829783) (lf 868406) (lf 10805829783) (lf 10805829783)) (node (lf 1468229558381068294) (lf 138003608961118) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 1974511) (lf 8043483061248158040088))) (node (node (node (lf 1155085) (lf 9150395794262824747036) (lf 1155085) (lf 1155085)) (node (lf 1515687) (lf 1026937270387376212) (lf 1515687) (lf 1515687)) (node (lf 48933972369429) (lf 972878684514615316) (lf 48933972369429) (lf 48933972369429)) (lf 3260681)) (node (node (lf 117108525703317) (lf 112161729380396) (lf 117108525703317) (lf 117108525703317)) (node (lf 3959873587) (lf 1130507969201946632) (lf 3959873587) (lf 3959873587)) (node (lf 14832853205) (lf 130854232637510) (lf 14832853205) (lf 14832853205)) (lf 3178857)) (node (node (lf 85232590957989897477251082) (lf 125356405981236) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015844126878) (lf 1130534358689366042) (lf 105015844126878) (lf 105015844126878)) (lf 61029942616135) (lf 12482723851)) (node (node (lf 53330676293649) (lf 119859250413626) (lf 53330676293649) (lf 53330676293649)) (node (lf 99740291233317385788735498) (lf 1130525565817438282) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2023651) (lf 8043591147639215128600)))) (node (node (node (node (lf 1335431) (lf 8855301930079440338968) (lf 1335431) (lf 1335431)) (node (lf 11476967587) (lf 119859653066816) (lf 11476967587) (lf 11476967587)) (node (lf 15906480325) (lf 828752500516749320) (lf 15906480325) (lf 15906480325)) (lf 2023655)) (node (node (lf 1302663) (lf 8855392004271011168284) (lf 1302663) (lf 1302663)) (node (lf 102266125508770) (lf 1117012562409242714) (lf 102266125508770) (lf 102266125508770)) (node (lf 135254830153878) (lf 828753601639006240) (lf 135254830153878) (lf 135254830153878)) (lf 3211543)) (node (node (lf 10256632915856673923078) (lf 11543593004) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 34638307680295) (lf 1130534357749841932) (lf 34638307680295) (lf 34638307680295)) (lf 14967070879) (lf 1080947482513244184)) (node (node (lf 17594132414484) (lf 13690830902) (lf 17594132414484) (lf 17594132414484)) (node (lf 13624713411) (lf 1130525563267301412) (lf 13624713411) (lf 13624713411)) (lf 60480320979018) (lf 14227767307))) (node (node (node (lf 4630814725) (lf 8855446045267516456984) (lf 4630814725) (lf 4630814725)) (node (lf 11611185315) (lf 8265096220299510841420) (lf 11611185315) (lf 11611185315)) (node (lf 1958095) (lf 6124985642184786214924) (lf 1958095) (lf 1958095)) (lf 2105595)) (node (node (lf 10403094675) (lf 8855473069064303984668) (lf 10403094675) (lf 10403094675)) (node (lf 7449468971) (lf 136354475212896) (lf 7449468971) (lf 7449468971)) (node (lf 16711950553) (lf 828755800930730020) (lf 16711950553) (lf 16711950553)) (lf 3227943)) (node (node (lf 48930482233353) (lf 8412634130898297126964) (lf 48930482233353) (lf 48930482233353)) (node (lf 1531963) (lf 1130488178931875862) (lf 1531963) (lf 1531963)) (lf 17248821409) (lf 1008900883591462956)) (node (node (lf 1302559) (lf 1117015860944044086) (lf 1302559) (lf 1302559)) (node (lf 125908377182403) (lf 1130511270018580522) (lf 125908377182403) (lf 125908377182403)) (lf 131957436235982) (lf 1117019160485757030))) (node (node (node (lf 1122313) (lf 131951596797976) (lf 1122313) (lf 1122313)) (node (lf 56628540203047) (lf 9150666036628746534988) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107586627) (lf 909828289194442764) (lf 6107586627) (lf 6107586627)) (lf 3162371)) (node (node (lf 46732801122309) (lf 918828887084285996) (lf 46732801122309) (lf 46732801122309)) (node (lf 1581231) (lf 1103463281693196296) (lf 1581231) (lf 1581231)) (node (lf 51683154083914) (lf 855785095679164458) (lf 51683154083914) (lf 51683154083914)) (lf 3211591)) (node (node (lf 7969822186296669536392) (lf 8855419039062914973748) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35738356244527) (lf 1130534358420930582) (lf 35738356244527) (lf 35738356244527)) (lf 57181383442500) (lf 102258474139655)) (node (node (lf 12819095707) (lf 105565599039546) (lf 12819095707) (lf 12819095707)) (node (lf 1613961) (lf 1130511271360757822) (lf 1613961) (lf 1613961)) (lf 974931) (lf 9150287705672744402968))) (node (node (node (lf 81000833945388945089052676) (lf 954848888547098652) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416491657) (lf 1035944469642133588) (lf 12416491657) (lf 12416491657)) (node (lf 46734747664404) (lf 828753600967917590) (lf 46734747664404) (lf 46734747664404)) (lf 3195149)) (node (node (lf 99516339626117) (lf 8855392013067104190508) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170899) (lf 1103512759717183496) (lf 12148170899) (lf 12148170899)) (node (lf 15101305037) (lf 130854232637544) (lf 15101305037) (lf 15101305037)) (lf 3309935)) (node (node (lf 102814874558611) (lf 1116991671688314932) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362584096) (lf 1130496975696117792) (lf 4362584096) (lf 4362584096)) (lf 131407143526567) (lf 12885426187)) (node (node (lf 123705863954589) (lf 123157785346106) (lf 123705863954589) (lf 123705863954589)) (node (lf 119860593524939) (lf 1130534363252768862) (lf 119860593524939) (lf 119860593524939)) (lf 2056403) (lf 9150395792063801491480))))))
set_option maxRecDepth 524288 in
private def p26247 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28ea2f6cba317ce0df42fe85ed04f619042b5890f04ee17d44778a2b05ce28dc2c785891461243e172833705d2246c487859512392e8e5d18d8385ca247a5d1ca3b0a7e2f341ae89d681c3038429f42f98c7a0be234ac1df06ed0be614f829d004602941b840e181c20be41a582f713ad0be617c89d6868300cc03242f985f20d7451d834104f62da21a0c5ed0c0217f43208b6314b2260411c856b15950be61a0835b0bda18042fe864113ae0d7451d82f914b2260434a833715b20ba456b856b159608e42ca8ba28d2b18fc1ca81d51b5a2c4c1528b9685f318ec2f686010bea18fc31e82310d2a0e540ea86330322063456c80bf0406081c18b885b15720be44c046958462383217cc4ab1a250a1e2c8862681c30d1c1a482f905ee0bc4143869501c238d4572828116d103861518b6b15ee1aec5a88d83162a37cc71c81a9166e2e1409686bb16a237cc0d48b85038638e459b805302321a7435187030dfa1a4c36080e11b0200ec5d682751731360e152827d17311a5631d863d1c6e2dac35d8b511b062e140ea81911b5a02fc58a8b37015a04bc34a4d838d762d4405881330d291aee0ee8d828d2b38ec02882a300c219c433987030e0a1aec34a8d81175a038458a82a504e22e62070c63b0c7a38e459b80e10326063c00b80889c7318ec31e8e389c7718ec31e802d005e2c5459b8e39817e06ac0c74e3780a201cc31e82cb1c6a38dc1b980a7037e078c0f381d9167e2dcc5b080b10266046434e86a30e061bf4338868f013a10d42188e2116e138de5b4832b126138d6165863d03be0dcc0ef863d05be0dda719c421011938c634a87050ce538be17883469c5b2d9c2ce8b7095fb2bf45724e2b8c7634b2714c5fd0bea3892713c43f01552ca62228520964b2ca45928b05032a2c22592c19b032e2c92594cb2916c206645854e258b12171a711c05b03c604a2710ce0f16ae00b409980609c3f18ec1ff8e0f080a00b403f4e1d8e021afa70dcb49165e2bbc70cc12f0231385e35986758e0219d2333c0530ccd369605980bb1b49385617883069c2714f41074da59b4a2d92708c0a706ed383e31d83ff082e2c62706c32b060e2602333c09d0d1a199c35081209c170f8c24d4dd38c7a374a704cbb31c0f15f45f6467f8e0a19fa702cbb10aee2eda701cdc7161d2fce2be857917e52dd65b2857916e9380602380889bff1c143634dfd80aa378a6fdc1c1032e027403f8df98d121c0c33e4df7884237d6024808c9be701040444df18c7a281a6efc6430082010c0dd4dc78876377a336c433086e2fb2330c6bb0d86198433686710dca371a6f7c68d013937b604e86890d1a198433386710dc2371e6e380649bd71c043704de98d861bd43724de780aa015c5d84de584260a826f1c21904c537862be8ddc9bbf18ec6c94ddd873a0f6a6ddc63d1b75376e2be83d49bb3008c1504dd78b3a0e7426e83f69bab15f41ec4dd383b20dda6e8c43717e1373e03080010231373621d80aa9b971c043504dc98d421c043464dc7800a0f526e2c07100e62d9a6e1c1ad1af13706381869c9657064c0ca8089008a2caa6dfc0611afb02746be86709b7b17f42fa858304dd1ab637e86ac9b770b441bb4db986f20dba6dbc2d506ed36b60d48dac9b6b1c0c35d4db38e0a1aa26d8c7030db936be0ec863d05960e2c1b94bdd9b562f726d4c0bb00a636a26d6c63d0c7606326d5c63d070a0dba6d4c68d1b4f199c350811a9b4b077c1b84da3817a04a26d0c6a30dfa1b026cfc11900c2367634e87030ce1366e3588d998e0a1a526cbc63d1b2b0b2c1bb4d93882e0ffa6c8c6a5043209846c7c66d0d8536362848d8b8bfe17d42504d898a8e167a6c3c6c3013a19b43484d858c7a0dba6c1c63d0c7635fa6c0c21904c135fe06281909afb1c0c3444d7b832606540cb8b3d163e35e602280889aef10d45fa4d758c7a027c05083769ae7190c2ff85ed078e12226b8c25114b10dc631e863b03210dbe1b880a506dd35be30783c10a061222114c60f097218d2113c22704521822318c60b099a18c26b6c60b0ca618c26b5c2230051359e30584630972359a270c45b09c135a60fa837e9acf040c2454d658c1e118c25d850501ee122a6b1c1f306fd358630586309abf18f41a9835506020a6a171c2e30155155e01180250aad357611682d30535356e2fe85ef1a41356616882989aaf0b3c14d4d558c1a15a432784889aa7088410f83569aa30d4c1ab821f1a9f0b4414d4a5f862203040834a598c220cac18a4a57817a041a529ca5314ae163c2ca8a5894af297c2c88a5694a7294c5288593149d18e632a863886af18f41ab4d4d814e082a6a5c6e31a931bf43514d4785f60c526a2c1db0a41350e05180288447088411186089a8311042014d3f8c3a18c269ec445015534ee2fb8603093534e632b86389a6f075c0a4820a9a6b02f40844d33813e0832268c4d10c7134c630586388a7f18f4505449f893e17e424c45358a7e14ec328452f8a6a14bc3284afd95f6137457e4d2f8c2209442b84d29873e34a2696c1db0a6e34ae21e85209a531044693c43b07f5091e12c82470051349630b8d23895618a2690c5070ca1347e1f684de9a3b0fb42714d1b889602aa68cc0cb0315345e30b86289a2b119c23480289a2718a4688c5e1060d343e17b835d0689343611282cf04dd) (q (ReplayFast.packedGroup 6 0x29c31e80a502aa37945a445ed9b0e098a0aac35f014e0294727835f168e0aec1b28b5d1c96395459f863b02aa2d6c2e3c4dd0a7f1674550415586ce395459f8071037e029c028863b07fe100c5ab8405004a006c1cb839f0afa2d4c01983d50dba1b7c37087030e0a1c0436a86630d1a0ebc009809d08ea02dc05880ad16462d0c5838b4d02aa06b4084436586be07945a381e716a2076c5a180a7014a0d9429f8b2d1c9e0d9c72a8b3f00e20b0405881bf014e01442e386c30dea1a4433c809d07de10dc7108b5a8b8f0b041bd826286cb0d7c0f28b4706ce079c5a882c1014e0294028836504c615cc2e38b5f06f715f45ab4367814a18f4109821905422d221b2c1e506be395459f8b4703ce2d4416081bf0d861bd435f87010d9e1a141b38b4906860d921b3ce5503ca2cfc03881db168602c4052863d053a39141518e5f160d0d7e1af868306f623bc190836701760b041ad81131caa06fc02885ed03d2286c10a8dce8bdb0c846d48367858239540df80a50bda1afc38086cf06cd2e5e05380a5146d286e5e9834314360e3c4cb4a1b977638f45cb48ef9ba60d7c5c28683014a360c6d2837b179a0e3c4778be9014e029471448ef9caa2dac03888ef037e0294028863b058610e45f382630d861bd434886e5013a37cc0568be3162a13747228a1b0b3a2ef26e9c0a506be374c6c2cd85070a2e026c1c1db03ce2e121bdc35f1b060dea6f9c0a70c76100c5f08397086a0f6a5f3c57917cd373e6e782609bcb0a7417385c29b9f1b0c37a86a5024136965f28dd31719360e341835f1caa0c847288da51b4e36a4190863d132201c416080a500a218f41a1816d178a0a8414e8e4504260a8c58e8261015a00b403e8d830d8536a619082c103b602ec0df805102421a8c37e86c11bc9369e5b981db16c136960898d8c97a718f44c84b2d8c7618f4728835d13ed1a7631d8a1e8d070d7c5be81db0226362a1afc69d06be1a0c6d28e668d07079c09980b11caa06fc0288dab16d22f5c05d8683172e39c436446839caa2da40388133016206fc05380511c7a38fc5dd81f91b520aec35a809d0dfa10c421a86831c3e2f4a364c0511cc91a761af8133016239540df80510d922cb45b580bb152e37cc34e8193032e1c0c58a867100c62e8c0188b98965b06fc3648b2d026602c41608d9e965b1b2472a835f026606fc052805116ca2eb454b8e690d422c3c38086cf1c8a2e9c15e836386860d8a364ce5506be04cc0df80a500a2373c5b28bad00e202ec7348b0f1cd6064c0ca8b2d1af20a8c7228ba7057a0d0c5d18b93042e0a2c6d386c89cd739a45878e5516ca04cc0df80a500a239841a18e45174d39a672a8b6500e20d7c09980b1037e0294028863d032e07e473086b506861bf45d38683053a0a8c016807c9cc302ec0388e609b9f395409980b1037e01441908b6b0176373c0c98e6b03f1373e1908e6e86bf0de41af8e691b9d39be72a8b6b017604cc05881bf00a239bc0318e718ce21c0c34e811a9cdf00ac0168033162a39b45ef48ef814a18f4109821911dd39b6210808a9cd7369c3594e699caa18f41b7832116d602ec733c133037e014408d869d0e0619c409980b100d301440344dcf86f218f41af836f026639540df805116ca2eb403880bb06ba373c0c98e6182e6369c3554dcf9caa2d9431e888d032a065c0f98b2d161e27fc022844f01150d7e09980b11caa06fc028835f1b9e2d9454b869d0e0619c47308b931ccb00c40304e6181620144030802d17462c3a72fc02d1cc9373e09980b11caa06fc7308dcf16c638f472f8b669b9f04cc0588e55037e029c0528051042a367c6e782c30dea2ddc3618e669cc3014409981bf152e1a8c37e86c10d3a1c0c33880b1014e02947308d9f00c20b0c00180311cc6399e13285730b8d39960cb807c9cc72f2471e8ba49cc304cc0df80b11cbf0aec6cf435f86be190c0f58e550372014409981bf1cbe2a5c34e87030ce21a8c37e86c1026602c40df80a7014a01446cf806105760b0c00182651c8a15cc2e38bc89cbf04cc0588e55037e02946cf82bb1c8a2d9a1afc64303d639540dc8193026602c40df80a700a218ec5b2807101762a5c34e86a30d421c0c37e87010ce21a3c355817302ea0d7c5d983ff083239645d7435f80e206fc26e8bb503ce2eb429f835f07de027272ecbff0b3a2fda72dc0511cb300cc0314e57858a2f2272ac1e10d76362a6f2c0a50c7a36041308de516fd367e0288dcf0dea1b0c130800d0006367a6e7c0510cf21a946e74e53887235da728c63b1369393e51b8b5e9c9b39145834e4b886a2d5a724ce4916ed38f610f8e3c9c930d0c5e446d98e021b62723c2c7174d388e05e8e228dcf1b4c3734e458c7a0ac414e4df99bf20272721c68b013939061dc82469c7f064c0cb8ba3162538f631e82af053d38ee70b81f89c7319d43404a9781760462527ca9707da293a71bc5bb0bfa17d42c14e0d858e0a82167c63d059d3806251815a9be7014405881c303f204646e586b29b071bd43424ba385663802167c225059e0a82366c6cd00261bd43354a378bae170a518c691013928ae1788308921f100c5f148ef85422ef229fc37911de14fa1a5c2f1069517b602a863d1b0209846f28b6681c303842f68e3501c217b431e836f070a2da22f6c53f0bda360c477c9d706ba) (ReplayFast.packedGroup 6 0x136c34487030ce20554167805103262e8c33c8b94851f2e5c58b8da51caa05541678dc51aee06fc0288b25013a1a2c38286c706860d9414582a3051d0d965cb8e5502aa0b3c6e28d77037e0144592809d0d121c0c3388364851f0a3c5cb8b171b4a0d0c72a8155059e37146bb81bf00a22e5c592809d0d161c1435486890e0619c41388065000200b4018817316f22cac586428f972e2c5c6d283431caa05541678dc51aee06fc0288b25013a1a2c38286e90d8e1aa40eb81db152e36345f58b5d17fe2fdc1cd80bb0b3a05cc14783f503260a8c202807b011e2c7254bc1db03ae2e5c58b8da5068639540aa82cf1b8a35dc0df8051164a027434587050d522a5c02680491b1a2d7459d8b1d017606640b94a9783b6075c5cb8b171b4a0d0c72a8155059e37146bb81bf00a22c9404e868b0e0a1b1c54b82130522363472e4a9783b6075c6c68b97162e36941a181bf1caa05541678dc51aee0144592809d0d161c14354809f152e00a40598173032639b437486c71b522fdc58e839d1b9d2a5e5cb8b171b4a39540aa82cf1b8a35dc0df8051164a027434587050dd21b1c35485fd0c7a17fc00d839707522a5c1a18bbf1b522c4c0ed8dd096270d0c31e8b1303ca37465918bf696270d0c31e8b1316462d6a589c3431caa05541678dc5037e014404e868b0e0a1ba436386a9017605cc0c98e6d16262c2c5c58dcf8b3a0a3c03d83f4962705540df805102662c4a6d4c34302aa06fc0288bff03b607945c78b5f02662c4c73081931cd92efe2fa85ff0a122efc0eb84a09b4b05541678e551b0f03847168b76977f0d6c0df8bbf032639b46c3819706be2e3a6c3cb1b163e13746bdc59d07ed2efe1a186430c7a05cc006828b0546223471981b8952f17f458b85ff0752006c72a8155059e37146bb81bf00a22e5c592809d0d1e1bf4379868d0e021a8434487030d5e2d9c5e18b3f16fe22a4210808b0326136e26d8e5502aa0b3c5b381bf00a22a5a454c155059e2dfc72a8b67037e01443218b110372065c4548bc5152f07945a48133152e39841ae81f8915318ec26e88a8967f06fc0ed84db89b62f12592c2bd1cad2c5e6bb8b971caa05541678dc5037e029c028863b07fe100c2088dc7080a2c5c5e48bbf058a0d0404e4b17872e006c0128d771caa05541678dc5037e014415e809d164a0d045b68b17005a36346fd81d7170d0d0634487030ce201441a04b259caa05541678dc51aee06fc02882bd013a1a243818671164a076c1a08bea964b39540aa82cf1b8a35dc0df8051057a027434487030daa19c433e864303722cfc5c38b0b00660ebc03f806308ea2c940958108967f0af46bb8e5502aa0b3c6e28051167e07945b98beb1b0e2c7259fc2bd1aee39540aa82cf1b8a01446bd8b53160e2cfc6c3c0331bf535ee72a8155059e37146bb81bf00a20af404e86890e0619c40998b131cb22db2589c3431cc2065c13b8b129aef2e5c0aa82cf1caa06fc0288437086a19b45bb8bc917ba2ffc6e38be903b6079458f8343171e2d7c0cb8be7826639825e9c05107b12ebe6d58bd6973f36ac5a64b238b3a282a50dc2bd0686003c008817907e20a42487c0511bd923be0eb81db09411b460aa82cf177a39546e280a700a218ec018821700260a341cb859d121d19b63368bf5085e2fea342cbe503ca2d42341c68901390d9e6e38be286cb000c0324155814e0294714815482ef0b9c14e415582aa078c0bb831f863e0b0c1628bac863f2ee41608be882ef0d9c0aa81d703c60d9472a81bf014a014431e831f17722ddc5c78be917fe35dc038809d0d121c0c338817717920a8410f8ba50cf300c403241779caa2ddc03881bf00a235dc04e868b0e0a1b1c35480a70c760d0c10c828b054635ec0b98177000213745fd83ff080a37ec2e3cdc7163d0c7e1b3815503c60d9472a831f176a2f945b985c7178a0d0c6e885c7178a086472a8b7300e206fc05380510c760274345868d0e0a1c0436386e1052216745fb840317e20e5c6ed45c79caa2dcc03881bf014e0294028863b0c7a0a84013821f08062e7c5fb80310866166a18fc43906ce39540df80a700a218ec18f80e10b8e3714716809d08061a345ba8b6f072e1c0437083d48b8f39540df80a500a23914584806f005a166e04e83238d121c0c3388064863f10e41b3815503ae06fc0288071013a1a3434787010dfa1b84379831f0646166c26d8b8a8b3710e41b381bf00a201c404e868d0e021b8418f83230d1e1bf437986890e0619f4052863d0b3613745e1829d1c8a0a8c72f8b1a8b3706fc28844db89ba14421bdc63b1786137454e4323814e0294028863b0c7a100c013839705422e9c6ed8bc0863f10e41b381bf00a201c404e868f0dfa1b4434687010d7e1b8434487030cfa05540eb81e3014e18ec18f83ff080610141cb839f1b8e0c8c26d837b1632065c70f44db80e22ebc5878033032e01fa1bdc0510afa378a191c05116fa376c5c4431f837e18ec18f85c717c50c7e31d863d068627dc1b48a0b09ba136c2cd8bb306460c7c2f4435f8c7618f41af8b8486cf05540eb81e306ca3954052863b0c7a02c40568b61170a2e345c78b0b1c8a371c5bf835f97160d0c2ce84dd13e505561b2835f1caa06fc0528051167e2d1c5ae807106ce392c0aa8b490cf22d7c161837b0bda02b4726467986be))) (q (ReplayFast.packedGroup 6 0x2f92332c57d0bd90d9e332807103960d9a332c0ad0cc90d9e5ff8bf1086e0afc028809d0d1a1c04370836717fe2fc421b80511baa2ed22e3c9e302d22ffc5f8843700e22f141678bb5058615f458b85c717ca072c4874b1782d22f141f482c7167d243e4878bf087d3278c0b48bff0bfa17d431e8bf707d202c40568b8d163a36bc5f286ff178a16741a18bf10b062ff4505c577140927ce5da8bff0bfa17d431e8bf10b1a23be2be8a048dff0b1c72243e982d22fdc1f48be502d2055431e82cb13e60dca2e3c1551b750fa64f1816917fe0fa4167834117890fa64f1816917fe10cc03881cb00a20b1404e868b0e0a1b1c5da83e9178a16741a1821905210fa60b489e317fe10cc03881cb00a20b1404e868b0e0a198c34487030cfa05a403880510c7a0b1c722829d05422c741518213005a0d7e58b807d07d205ae0b5801282d305a41b3835e8b370b243684367859201740aa8dcc86bf0d7c0b489e30b36171c37f80ad05960d9a37fc9e302d20d7c2cd85c70c7602a420183970572394c0e6807100a2027434687010dc20b2c4f185b900a22f846ed8bac8b8f18ec0548403072e0ae42fa85fd0b1a394c0e6807100a218f41a186ff013a02b470785c7140e15f470146ff8bea17f42c6863d0dfe281c50585b505c2283237fc68d0e021b84729805107a62fd22cdc59b02d11b4621d88ee8b3718ec0aa843b0da10d7e0aa863d06be166c1678db71779166e2cd82c70b3605a431d863d167516e65ee8be88b37278c5e48ba70586166a1afc5b9059216e416389e317921bfc056835e8b7305a44f18b3f0b720b3c5e082cf1ca601c40e68051164a027434687010dc22f245e98577178d2cfe0aa863d015a0d7c150801f1b9916e64f1835b063e18ec0b48e53039a01c4028863d013a1a24381867d0b721bfc59dc2a1004e2cae21d8402962f00b404046ff93c6394c03881cd06b60c7c028809d0d1a1c043708bc1174e15f45e945b980e218ec31e8bc9053a0a841518027043e10045d28405082e00c40408b1e82d313740b48b1702d20b244f184dd0b722f0c348c343162516e6163816989ba055431e81690b721b345e1863d06861dd405545b993c613745fd816917860afc72981cd00e201442dc809d01622e2c6d78be306862cac5f6863d1c6e2fe42bb8a068b73278c26e81691786055431e86cd0d221bd437f8bfb057e394c1a18bed17f62cac2e485b9166f15dc5fc4b2b8c7a282c2fe85f5141a16d42c18a0696272fec2fe85f50c7a2c4a0b4c9e309ba2fec72981cd00e205a40568e4516352c5e1658be2962716347048a0682d3014431e82cf05422ecc10f82c302d12a5e02883d493e70e145eb49e3859a22a22cdc1cd00e201441af8bc1015a00b421a859a91df18ec36848a9887e28da368c403004202aa366c37717c51a1631e82d30542009c31d8443080519e62b985ec86470b4c1504169973a0274018832282ab02940538e5502d202b40aa8b091b8e28dc6d2415591520552332cdc716390d9e5f28b1509ba0d9a1afcbc5162213746e38bc282ab05a40588d8502d202c40568b0b1b8e2e2c0aa82cf16fe2e5c5c7859d0c7618f45c2835f06860e6c4f98b8707d210844f1435f82d202c40568b0b1b8e2e2c0aa82cf16fe2e5c5c7859d012a39546e28b8506be0d0c5c681e5168602ec332827116f119960288031042e1b34148453f8a7e2f8a26dcbe106cb18ec31e828f868627da0b4c169051e05521a0c3430c7a2c8a147c27717a107a6380866482e32c9458b41699caa05541678dc5037e01445cb8d7702d22ddc5b384db057e02720b4c28f172e0554167863b0c7a05c40b481e913e60d040f38bbd17d223bc2ce8be286832c4c6c541e982e205a4589828f037e014433c81e903ce360c5f38b5083d305c45898d77172e39540aa82cf1b8a06fc02881e917ba0d0404e82bf06ca02ec5a443418cf205c41a0467982e22c4c6bb8b9702d61b440f38365152d05c6589867882d305a4589828f1aee2e5c72a8155059e37140df805102e21a1404e8b2b1b151a16589828f1caa05541678dc5037e1a2c38286a902ea02ec5cf8b5082e305a4589828f1aee2e5c72a8155059e37140df805102e21a1404e83651657079c58bcbbd057e2fa21b2c155059e39540df80a700a218ec0f48bdd057e2dfc5a48bc509ba0d945e186a308061bf41cb86e307a51a1614781bf0d1a1c0435083410a12079c6c183650d090d0634487030d5e2c4c72a81bf0c7a07a46d58b81068204cc6dc81f886832c4c053863b16ba13745ad840306820e7c5a94b13851e35dc5cb8e5502aa0b3c6e281bf00a2044c0f18685177a2fa415f809d0d161c1437488ef1bae2f8a477ce5502aa0b3c6e28d77037e01441478b9717d22ef415f809d014e18ec2018341073e2f7a0b4c5f50bfe05a447786d103ce1b440f18d8a952f1b440f181551b5635dc72a82cf1b8a06fc028809d0d1a1c043508b8106ca2d32368c193051e35dc5cb8e5502aa0b3c6e281bf00a22ef45f48b85057e06540cb809d166e2c543458ba31af21c145cc82a30cc61b1c36848a983ae19e60ed8d8a89b72e5c72a80a70c7636942018341073e2db21b2c0510266046a147ce5502aa0b3c6e28d77037e01445cb8b25013a1a3c37e86f30d1a1c0435086890e061abc58b8da5051e2f0c59f8b7f1152) (q (ReplayFast.packedGroup 6 0x2d6c4458b38943701445af8b3d11162ee20bbc42d0152014402f8177174e2d2403a8321013a372470d490f8b3a2d22445c3211c311ba65c78dad163d1b1e5e4857d174d1aa65d38b490d130c844e8453f8d76128226dc2c1174d0dee0c8801d01550d7e6d8867082d7059c0aa863b0c7a2dac0b58bbc82ef059c0aa863b0c7a2dc45e1816b9bb206420b4c1cf03a62d7435d8b7282cf059c0b580b106bd059e0b4816702d602b44f1863b02ee2c542dc8dc70a7d0a3e5d685b90c7617f42fa858d17c215f454d41778c7a18ec0b3828f02d305540b3816b015a278c05885fd0bea1aa4363816902ee0b3c1648bc50da2136c5e385830aee0dea0bbc16b015a114c4f186a902aa059c0bb8689143505de0b389e30bfa17d42c681770afa18ec54e469d9b661b7a345cb2d0d3905c631d8aa482d705540b5805d059205c421680aa82e305ac164815502e2072c4458daf1c560dca0b8c16b0592055431e837702e205ac167816709b7136c5e04367887e2fd20b8c16b0592055431e837702d60b240b8805d02aa02aa0b8c16b059e01c4028890f087e05c404e8367087a2f921b3c68b0e0a1ba421f816b059e10f41b3490f82d60b3c21f817100e20144487809c86cf059c0388bff178a0d9c5fb89f7873a35ea487c68f0dfa1bcc59f4373839607345f2416b82aa18f46ca816a86bf0554165863d06e60e146d78b8082d7059c0b5835f085a243a1afc16b02ce0d7c5f2843d121d0d7e0b58167039a0d7c487c90f17c21b762dc8bad0d1318ec2fe85f50afa163454e435f82d62eb40388051087610fc5f18be1063e16e41ce835e82d7059c0aa816b085a1a2433c863b085a05542908b170cd91a2621686891ca62ffc21b8a1a8d1310b4487416b8dba10f40e5807100a2055433c831f013a1a3438086e102d62c7434487030d5e19c431d85210a4634b42988b8917de04fc0fd86c90326065c5cd8ba3163105ae028816b17e91b760b381550c7618f436e8b3b13ee1e9405583431c8d2cee0e5807100a21b74487831f1676027259fc1670a212cee0b381550c7617f42fa858d14362d4459d46dd887e0c7c0bb81cb00e2014404e868f0dfa1bcc0b385fd0bea163436e81670c762cfc5a8c57d15392cfe0e5807100a2027459dc1670c7618f41478b3a961f1b7c51bc7050dd1286e31d863d13ee1e941a18bc113cf0b1c05546dd8a222ed2366c049011505de05481670c7617f42fa863d17ea16344fb8aa1153a0d0c2da8bc102ee2a92229cba70dfe2c3a0b5c3d307b20e5c1ce8b531c122fea0b4cb150dfe2ef20b3c15502d205ac0b380b108a60b2c21e8b3e82cf059c2cdc1551b2d059e0b5816717c1114e31d8d2d1709059e0b4815508a605ac03880510c7a059c2cd82c91c5628dc2dc866d0dba0afc445809d14361b32445c63d03820ddc5c246dd859e18f41bb8bbc82cf114c0b5816900e2055402886790b7210dc5a88b1d0dc21c04346809d0382059c7158b8b170a0b2c368416782d6114c33c85b9086e01c40aa8b5100a205a458e86e10e021a3404e816702de070436e87030cfa0594321863b0c7a0f9c4f386c700ee00b403f83ed111634b40dc4b1d886e014458e8397073a2d4c70483d896a718ec2014b5185720c7c59fcd7501552c7621b8b3e94371a3438086e116a105ae0b4863b02d602c450d8b1c966f0c84585c59d1319286e0b4816b016202b450d86c7068605542298a971b8e279a54bc05d059202aa50dc63b1a5a2c2a4f3c63b0bfa17d431e86790b1a34b45c58b8f16fa167447746c78c7634b45bf86ff16151aa65e486ff163d114e21e816882d705ac31d8b5302d105ae229816a8cf317f42fa8a1a88a7278c336416b82d61aa4229834117d9114e3548169152e2fd451b8bed0c7605a40aa8a970a4205ac15e80710396014404e868b0e0a1b1c1a1863d1762086414883ed17ea19e42df845313cd19e602886788b8f072c03885c6952f11145fa46a982d60af4354834100e2072c028809d0d1a1c0437086890e0619c45bc8b37152d2de6028800500c922a602380908d532de43548bfb05ae22a25bcc16b057a01c40e58051013a1a3438086bf0d522ecc6f1857b17f1286e1668e248d5305ac15e80710396014404e868d0e021b8434587050d8e1aa450d8b3e82d705a40b5863b16a711040aa8521162f113c1ff416b82d22c5c3368b53058a072c0388051013a1a3438086e102d60b3c5e18b51178105ae5a982c5039605ac5bc4b1d9a5a2e22586c09d0d1a1c043708b1c86bf027434687010dc2376a0b5c07100a2027431e82c71c7a1bfc14e82a10546084c0b58bed0d161c1433186890e0619f4038805117362c64018835e82d701c4028809d0d161c1433186890e0619f458680310cca2ecc587839d02d519960288664961b1a2c38286630d121c0c33e807100a22e74586839d005a05ae0b5807c96f30b1403881cb00a2027434687010dc22f0c5d38bc100a237825a9c169162e2fec3368bc9059e0d6c18f81cb00e2014404e868d0e021b845fa8b51873a2cfe02883d296771a3438086bf0d121c0c3388bc9059e2ee41ad831f02aa014431e8e63058e085436482a104c204ac00f8023064204a45af4a3785ae28da592c3211b3d2c761ce83d2962f1114487c2cd146d171e05d83e98642199a0b4c9e302d20fa42e38367175e) (ReplayFast.packedGroup 6 0xddc053836f0c7617f42fa816b05d2170c08e416b80560b2c31e837703ce36ac0b5411d8b0a2f7408e817080f31c0c353402b823200ac13b827915e500de01283d0805700ac01b863b0c7a07540c8802302de059407086bb0bea17fc03c81691a5a382a03cc28100f105be31e8e0c82d30464579407982322bec577859d13c62c0201bc11906f600ac01b86bb0bea17fc1f1849c806f059407086bb023218ec5768afb15ce2b8c02a82c100ea071419089e3160210cc2ce8aef05f238f437f82a315d22b74057803700f20fb44da402b805609e408c827715e50546092849c823b16d454e409d80aa098a040c68f013900ae08c85f50c7a17fc01580a5037e02045b58b7115ca2d9403a80550582278c6c38b771c7a1bfc14e843316c62c241518037023a01e40578da716c214240eb8e0a823b0464572840707be2db2040c08102320dea040c5f50056029c33c85fd0b1a02045d98bfb1c1205bc053867917f638242fa85fd0b1a190c31d81d716262a741a1816d1786230c37f81b8810300ac0538679063e17d42fe858d0cda379c03881bf014a190c31e815102ee076c0f48081050a38f437f829d054206e4151821302d209845d88b4716fa114c5c9839d0176065c01b80af0026047403e426186422d5c5a18b070afa02bc2f6416982d238145f981698c7618f44c589b102da220a040c5f50bfa163431e808102d22ec45d38bb70686167450541e98bea17f42c686430c7618f45dc8b5f17ea0c84601857b131626c4724816d0dfe06e444141779b16054601580a70cf218fc0eb81e502a20a041ca816b0d1505be3448b5a82d30c842cd83431691020631e83d506862c2a015c63d00560b1c150801f02aa362c31e802b058e0a8400f808102ab10f4055408193c618f401582c7054202040a8c5f50bfa163408c863b15da2c0457c8afd16a104760f486808103008c00f85f50bfe04a40a8849680f337e4040402b8bfa17d431e802b00f2361c0e58be3175a2ef42dc859d0b1a2f84147857d02de281203cc07916d605540b4407982aa0dca015cdc502320d941b88d8704c20dec31e834300562ecc5ad8321132100ae0bb834309b600ac03c8341177101e61908281169900ae1a1863b0c7a1d7c4c4898d07de04742ce83f101762ee410c85c702421a8c35086fd0e0219a436586ab00260a2c0b9802b00f20a8c0c98089163d0dee1bd8af68b3718f41908b5716be047447744db823218f45768ae3166e2c02130c3711b0e0d940bb811915de2ef45d38b4900aa02ec19081210d461bf4360827d172a085413043d58bfa17d45e0858d0d8e27421b8c36506e10dee1408bcc86e317d42ff815509410d961b889e31b0e136c1ea863b0bea17fc1b2859b06f634b424b459b80b60d9e16f80aa86cb17d42fe858d07aa016c321863b0c7a0d945f18bad17c216e436e857d0b3a13745028be5015605b429088bd1bbe0d9c0dc43658bea17f42c6834306ca2ecc5f68bfb0afa37c229fc2e101550d961a185f50bfa163431d863d06ca148429f859d140a2fcc702453f8bea17f42c6863b0c7a2ee45fa8c030af627c450283ed089e27821b2c3430c7a2c8c5ff84dd06c9136e1b889e3087a136c3488be289b7136c5f28bff068616744f944db89ba0d94147859d0b710f5608c85fd0bea18f45768af715f62c041a1859d0b1a23bc57c437b8292384a1b8c11915de0a045dd4367889e0b6c046417782ee0af415d8bac82ef136c5de416b89ba2f5a0b3c6fd0d31055622286788233166c08c411d921e2d7a08cc16701c2055431d863d13c604645b585b90322009408e859d16562f8a08ec11902d60b1c5de411993c605540bb8119059e0b241bd8366823305dc0b381550c7618f41b8811908062dbc012819082330dc44f1831f02ee059c070815500a218ec31e83d50d7606441bd80b3017e0b1c29f81190b3a2ecc5ad8b3904320c84097811d0d461bf43608e0704d1046635d8bc31692073c08c453f80a22d7c5e48bb9039e0c846c88a1a823318ec31e8155032202fc05986bb02ce03840288075086616745d38b2f169204bc19081190d461bf4347809d016202b45bf8dad16210f560b38b6e86e3278c18f817702ce0554028863b0c7a0f542018027004a0e5c1b88b7716ca2dd421b83db0dca1bd43618e0d02ce01446f18b6687ab05dc31d815507aa14844f1831f0bea17fc29f86bb097a127229fc66d02ce01445bb8b6516e21aa42be839d1c7a0f6c5b186e5042a1bd4361826287ab17d44f185fd0b1a0c7c0bb816702aa014431d81690a7e100c012839706e22ddc5ba843707aa1f0c37087010d1a02740568dc7161114fe2fa89e302ee17fc29f85f50bfa16340b3815516ee2d94354857d058e1f04055437b8c7618f41bd46a982ce361a0bbc1770152028c4f182cf06ce18ec31e81550322008c6de466580e6199a1b3c16701c205545bb86d11c5905de0b3843d015203840aa863b0c7a05dc1b38b6f0322008c1508bc10b3a1b445f6417781520554368816702d2278c18f80a901c2055431d863d0cca1aec0c88023016602fc1508177016202b435486e90b3a2e2c6d68b1a8d5317d42fe858d0d8e1aa2332c42d0152059c070863d16ee2d945b88e2d00ea1bfc1508b09042602b43324177885a059c070805102ee01cc04e868d0e021a8450d859d1766)))) (q (q (ReplayFast.packedGroup 6 0x129457e4bdd87da167a5cfc4a7173d2f5e1f685a297a7116c25380d908f92f1617b8bc0868f0bdc1a34bc3978a2f0c636819918b12f165e28c9697a31844328434782da0d1a5e6c46b09112f261ae837e978f129468b43518c3a131c32b8350978b31a40cd8c54978706540cb8c4497830a241a2422b845608b43044bbf8c1208b41ab43f7885e0e741ed8b0f07ed2ef602a821509e110ce219839d0afa0f6a5ddc57d07b12ee610a823a976f0cb45dac0f906392ece158808c97630b1c157821f05312ebe30a8626975b16542b24b9d8b26189a5cdcb9b067a2e740ec8209041e14dc25e81d906de2eb40548374975b2e9c0ec8b8f06ae05fc130849e974f016c24f4ba58a0212d44f9c46313e52e8e2a38562973f116c23e4b9d85f60dba5cdc1d91733083c25fc61d097d2e5e6268137186d2e566488c930af232025bfc04b021912fe25f8b7e9727116c68f46a3807a1a8a5c7c2d101552e3623c84ae971311e45c48062971702d405d8c38971338c40714b87884a02342d48456970b07640554b81839219e4355817296ff19546b04b7d886e15dc1ed4b79869a3562207c07b081d2dd62d0835b050a0be25b9c395035e19425b6c507010e06f25b5c5450ac12da6198831696c70cdc26d4b6181ea0c5a5afc24906292d76197831696b703f4196831696af13f43284b5189fa0d92088c0bf0311042e088801702152d361e183f096930d9430183f0968f0b441ba4b4388ca0d9259fc6530ca10aae037807304720aaa59ec5e50ac52cee1778306967313dc232848a95c701d40378ae306e1095612a831a966f0f1c597c46306e12cb6252862896470f1c1b94b1f84a20c7258ec4a90c512c6e32c8650963301b40b14b1788c6122a58ac1231a752c4e32d820707292c2e27d8b0a9623153c1f84b0b8306123a584c3c71aa92c1e2a88028960301c403a89f095fb11f457dc5df0c512be60fa852c95ef17742af466d8aa219b2579c46508a52bbe0c1846b091d2bb616e80aa95d307fc0554ae7894618a2572c0dd03452b8e1d5840c95bb094418a4a9b843e0a6a52fc07500de102a50dc07500e627da505c07100de28160f981a093ef151c2d149f38206122a4f8c45b09c51a56168834d0d29278e02a86e51bd6363c6f780090139278603a84330c65264627c8488931b0f6c4c5c35f00c926260ed8154921f014c31f8d4b024101f60cd807c91df14040de48bd86be018a445c04101151d7e28e846b08a51c162d7842a8e07139c68c46b180fa1ac40fd470188d613d428984528dff04a424a81628dfb02fc0ea81a703111bee0eb838b041d0ad637a8dc3035a011415a82b304221b0c30785348deb0e3c6e181ad008a0ad4159808b0d86140c30786ec8de70b2c175441f883e1bb2377c00100cd1bb61c986508dd3118c1b24691856a1a42370c45b09bd1ae60f1837484cb1ae413246dd8a6e083a36dce3900fd1b5e02580bd06261b4e0a281068da3079409445db8bae0baa2ecc5db0bb21942367c0ad005a018a365c53704191b1e16581e702a91aee0f386ba8d87042408880c106291b0625b84631add1afe1cc83d28d6319fc35846bb85b234f235ccde907b11ade6e0868c8d6b046c211cd490a6506ce0d9842301151aa617b83468d4f03b412080288d4711e407146a185b217120b3c1670a651a6619f836c8d2f1844305833c8d231094046468f817a04a2346c1c90176046a345c023018e0c5c12d4689878616ac6ad83f08d070d6c1bf46799b96046a1d0c3a307421822337cdc1023519b62a780288cd71b046a481208cd3099c331cde907b5198605d81208bdb01542f6465f80ae1982288c07513ed10e621c85108c7f10c46ee46398c7a3542268c60b09a10196028806480cf0144033406380a2018a0b9c07102e50a36039828c82eb01c40ba417980e205e21ebc05707ad01f6037807c87eb01d41fa43d380ae0f4a1edc05707b50f6602b83d884cb0154132426980aa09a2133c05504cd048602981208237014c08d411f80a6047a1f9c07507e501fe037807e852301cc14843f780ea0fda0b8c60b02e118de38086ec8c6b1c0434b46338e061a0a278c70309e117fe36986fa8b8f1b4c36d45b98dea1ae22cdc6fd0de515c637e86ee8adf1bf435a44f38e0a13ca2b6c7050dad15ae38286b6802719bc00945698cd6004a299c669002513ce331801289e3197c00940618162014403041e9838207a2277c5051acd08a630e822889db182c31c44eb8096297a26dc60b1a711246306856a8633184418c431b8c220c6a137c05d04dd0d4e31e83528917183c245448f8c7613b2246c63b09dd122631d84f088a718ec275412980b604a21f8c60d0ad10fbe306857087ab18342b6437b8c1a15ba1b9c60f09210dc6307848c86cb183c24443638c1e123a18bc611062d0c76308831c862b184418a43598c1618ca1aac60b0c6d0d463058634868318f41ac431f8c7a0d5217cc63d06a10a7631d84f281c30f9c070428f8c22351a145c05d1a19046608c8afa84c704fc0fd426180b6075c0a5812880c338ec030421383ae016c0a08da283d301c405b819502e505de02d81d7029204a20b8c4c31a7d05be0ed8533041505ae6e586ce823b0b0402a81cb06c6360435f87010d9d03860158e350c760474550811d02d6038208ec02b1b562da401582cb0c7a) (q (ReplayFast.packedGroup 6 0x8e46894ec186ea357a75fc4a5136d3af614d82f897c308e45f04ebb81ae200275cc2ed06ad3ade21d83fe9d6b17ec30285828bcf179c1854eb3894a259a583c3ef09220f345834eb184722cec4d34eaf83e60e0a756c6050c713aae11884909d5318746b64ea7814a0822752c077055926ae0f58382920326ac7508900850f18641434ea387ce102a750c23916753a7e23c8ba29d3b0eb44fb840d054a382a329c65302e13a6e03d840a9d33011c0454e9785de3a3a4dfcbe7137d3a562528d5a9d270d6c1be4e9181ba2f7a747c231060d375e06e847f9bae11fa57ec0dd15f93a3617c81df03153a2e1ba82f89d1307cc0f7883a9d0f07cc5e44e8582fe06ea6fccdf9111d3a0e05383749d0302fc0834e7f819e28aa73ec0250036043273dc60b0caa194273cc46d005139de0b281eb037139d624b8e738c061702738c0cf061139be68b89d683fb07f40554e6d8c3e125a735c61f0b1939a606e8a2a89c7138c2d14e67845a087c2484e6588de00a2731c4c1092d39862a685c09cbf180c2fb84969cbb0f0c6404e5983ba03140c54e57915a129472acd17110d394e4a884a51263345c4984e51843a189a727c3c31c6506960f981a49c9b15142c7855e9c97037406c87e09c9304a42504e4780520c0c722c46f0c112cfe3058b3e9c7f12942404e3d8b6a2a1271dc0dd17cd38e606e847c9c6f08c41864e3581ba0c32719c24d07dd37e60f8881c9bcb01b40ad4dd988fa375e2f383089ba7185c49b4d5b9a2e24da5ddc1f30a591ac605786b08dff079437f46a7849e1a9a345c0bd0d152ebe2c88bae84c702c4131490f83a2243a5dcc0b71ba52e1602a8dd8970307346ad4b7780622ee25b8c43717752dbe1658b848a2302ec5c0407d806a01f221cc42f0a21074e0e984388c7f015c31f4b6789fa2fb23a2c4f70e892d960f08df8963f07846f245b997c616e2577c0351bad1f0e2c78b6a8d9713ec577468583b61b2a2fac32b163d0b3e038807516e22dbc0398b67059e2d943428b770bfa17d43e1418f8c7618f40c78025031a029c20181df005538c631e80a1013e008431d80a308060ddc01544d185f60be2065c1e101950d4632a84d086730ce41a8470383c21c0a0d9c045036538b6046801900360a6c05483fc9c5715f400144e38bc6138a714c43b07f9389630383568dd312dc3744e21888a0b4c0554a1b8a92168a3e1c57d0b1a1f0a155c2ab0eb91e06067830c8e8b060c70142ab94be0aac2d5878885571eec15587450b5e1e023a2ca1b0e891e0650d87809c3f16543154e1b896e0d9270cc4c5093d383e3028588964b04cc5924e0d85f60d4a32fc39907ad000e001865e9ab308646ac4cf98096043a670ccf919fe16746704e0b875a2e8a704c3ad081d139e27e848a8197032c2734e079b42047a702c043017a050c0844e0388ca123a088c1e1022137f630483a11bf715540144d57894a1892112c2251aad37e622084e90a4136de28086591b6d170630f85828b7f16fc05485c09be70bbc2f447178e2e12946c687209aef15f46bb4df18a0e06f26f6c1a9011537a635e809c9bcf033c5f14de589d2062a6f1c0a1066a0baa2dcc05b093e028c04f8b390a4108f62dc823c9bc3070c6efc0b5023537760e8811a9bb704e40178061838601826ebc19b1bad3766039821909e5375e057807e9bab141458b4dd3806a06640714dd1880e01fa6e7c05d1b93187c2c44b9b870e2e6a6e3c5a519010e461c886509b8b0a246874dc380b6180c2fb84a09b7b08642f64dbb84720c326dcc2bb1bf936de2d486508bc3007400a86110c1e043210ec5e10611086e10e821b0bd136b62a684909b57180c2fb849c964b0b04592458b8c3e36422c3c58b0bee161a6d4c503162d321e643813319510fce1ce83f29b4f116c23d4da58e8e1d5c11c87b4931b027c095820f1b05000e00880031319368e2d283f09b3f0ec42b686729b07016c02c8d829b2f19c4649cdb107a530d630e8c929867016461a857d186536366c6861d0986362e051809f00b6362c2904d9180b6118c24e4d8d80b6130c24f4d8b88d612726c3cc2d026a304a6c1c72f1b06302c02d80591b0b04b46094d8380b61cbc02c8c1a8e5f1cbc099813918c91cbe635812f18f119ae33582688e571cac3974cab80b601646448c2b026632aa6c0c05d1af715342c4465f8cbe02726bcc2151aef0b0c04e4d75821a041c28283649acf0e7c1fd44e789ce06426adc4dd02f10da60e982c506d119860e486609ab30aec1344d5183d60dfa6a3c4bd174e346a69fc1ef06fd25364a68d3f0fb2036444d4d3f81aa0374416494d8ff221c406b894c8e5f1c1c38a80dd0e191cae69f872b01b21cba69fc0d701aa1d32406c80d0b22202a69dc07b034934e631e86509a5b196c3284d198a8e157a686c5df08f9325e2b085dd0c4d324e19b8bf89923193c0dc81b7008a0232640c54d07e131b62a2855e98d316d42a4859e98b30ee41e58028806f005c01b4c5589962ce2626ccc5199a167466a4c03878e0f925ffc6190a9217a25fdc0cf08f9195e32b8bfa97fb15142f44bfb898634c25fcc65706b12fde1d6847a97eb01b426283e497e7131424d4bf181ba0c225f7c0cf17bd2fb6264836497d7185c3134be985de03541844be785de0c225f2c61f09392f8e27e84b5162d2f862a3856097bf) (ReplayFast.packedGroup 6 0x2cec1188959092115d64d881ed1e3215d459f859908b61eac52d8a3513a23d240b28f3314351eae3e482ef0f551f265ff87ab93b62ca44cf4599954a2a742da85ce8aeb16ac79b896702f60f0c58883f11cce181479e8f2f05f107b63d588070c423c642ac86530aea15cc2a68a8914761f2456b8aa113ae17442e78a1b07060df42cc816503ee07b41b086f713c227c246fc8070c3615342d58f3711bd15d63298f1915122b5c5688aa113ae186422d85d10b9e15d46f949678b56259a59fca4714ce2a145468b2987da31a257dc357168e0d4a54ac5b50b9929b61e583d4949b2dfc1ea47ab900e30d43d58f331452270450dc2ef16760e0c184823103d6033c248864f036d26c6329880692cf3ab41e683bd013e02841ba8f3092c336341e6c5ab1d5a0f3476d47ab8306059478c87ab157223e453949598c8e05c247cca4d1e922a523d5c8070c7a16ac2838b3f0f562ae455e81831e6e16ac0b287ad121a2a5479e89f10b9e167475582a691bf36046404807881a261c4038f1902ce060c20684fb0d9614244ab88df12ae1294294480792de10365a681670d9614242068abf030613ec531852b03d606e423580771d461222206c1670d961424206818309f63c6440384a50a52237e0f58bef036d201e29589ad03d63b7a206c16703062d3479989c10f5a0bbc206830706020c0c1188c5907a91eae78c8a728f3711041fe478d8152115a271c2850b41059e0b384e312c2256478c8949094a3cb2271c16709c6261a288c5090a4d138e5a681671e32138c74a895689c73c644a5845b12d224f41f68d1f0a123c740b28f330f1a24ac2888d1712ce128c27147638b4a086e7a28ead06020c0c62c4167969a059c10d8aa68ec309ac2c4421b84361d8c56c84a308b63d2c0b28a631a3e3b8c284876113b91d8e10d845b08fa03640678da707562b647a5816506f60bb45318d1f0a12277443084c50ec32ffc2718ad484373c64547416782ce086a13ac1251651086e54a821b094a2bec68b847b08fa0eac06c88070c52184c30a89b10a9a13141ea858904ea0f92278cd171369086e78c8a6682cf2d340b3821b094a116c68b8da7075611f406780d301be13c43b081651e660dec1768e8e8ec3129422d8d1d0c52344c77c8efa89e30eac252855911be13c40b28f331dfa344a278c7610ec612944f8839b07621b5427882331a251e362ee86170c2a167c4dc85b30b8114462a48a1b0bd20a1475c44e39e66187c2c48497044a389210dcab9149a116c68e807103260cfc78284a90a221eac4e082ef0c2e0ca41838309043600ec27145e38b4a36b2206cd4f00320c240678f511e8908de2d283ee82cf178c2068f1903260cfc54483ed12061e7c3cd89ad05de185c68b830909560c1c11b823309c6117c0b3840a8f170cd40b145e39e32291a2d1c26b1e2911860fa8382881b3c640c98559067e1e343c588f914da28fc1f689a105de185c1848307046e08cc27185e308be11842d184f1054a1b541d9840c89c7347c2f48d1d039a152c05b8f5282cf0c241838233054a138c05b816717713d4e0b986ad0a650dee79986391a9e0dec00c8f518c9e3d327a7c9f1128e0fb44c04f4d811a06ea7a5c9f114c60fb456c4f4988b634727a3c6290bbe11ea7a2cf330c7212427a1c3ed08113d0612983ee9e7f3c941f84f3d8aa2153c78a4f259e4a3cca6c0c3bd1b013b6e79985ab07e212441de8d531e2936066c08edb1e293cee22d8bfe9e73185c30a89a4969b16ac79c8f3316993ce62d581831e6e3c945a64f378a0e16ac00d8085079a2caa79ac2ef0c2e0c92792c17f02f6060c2a8854f1a863c9478a4f338c0a15446a74f3186a60c7c1808f209e5f02841ba4e679cce3c8214bcf1105f108be00f822f052e02aa790cf211e291d3e3a78f149e5b345c4944f2b8a9216d42d04f298c2e1892793c5890b0609b42e14f258a42370a791c0a308ad3c86050829a9e3f09ec1ca4f1d92b224f468e89689e3707640db4f19878e386a78bcf1106a53c5678880291e2705fc6a74f1186020c0c0144f0f841e06da595cb2b08553c36163829a9b37038c6cd81fa9e17183431e83010aa2182270dc4630a0a386a784c50501ee133c1b94f0789460dca782cd1713813a3e74783d49d5b0fc475683ee9e071414777c4631ddd38de0678e368b97164c2e54f01814a079c6af4e5d8b56397277fc60d0b563482774c2ef06120e0c06781eb036d1ae61a9835705a21ae2485cee91215069603d81a49dfb08c41ea4efb8c2a185c4e64ef984623bde2a683d49deb2a242528e6e9dbf3b7c0db4dfd8c7a00a41808dfc88030e7c2004ef38c2e275a10ec4a304392eb611c8bac9de316ac1f84eef899a0d92776c91f1dd708e459d89d69dd308e459d89ba8b4f169c59f4ee7918e28e455b8a0512393b9611c8ba2861708e41854ee385de2772770c1f50a51353e1ab8d4f06a53b36067821c86170c2c76685629dbf033c5f34edd8aa23b6e1218490843b08743144ed98c2a2b9a76bc551048a124276ac36307562e8a502c07b14093b4e30f86089da3184c3144ecf873e38a2766c3ab019e0d8a46bc93f00f6235a758cbe71a2e033c251848a91fb3ac447e4ecb875a369a59ecb3d060d3b164c0891f15b23b1455c4d218c7a3482764c6150c2e2742763c23916762772762c4a51d87))) (q (q (ReplayFast.packedGroup 6 0x143425287fd08b60cac5fd83168ffb278441c8d2513691436116822e870308bc0ab89030ffa278441a89ad0956185c312859505d22a32117c157010a0e0411784a50a1a3b144b384df1d96251c2288a4d9c3e26124b3c907149a258a365cd5b1a2e2934476450d845e129473784a50c5616542868d170b4f267c22889da86730dd4153c2d905aa161a117c9030ffa26b469285a31069055e042815902ae2b3a116c18306ae18e46a7822503060d5c116835306d61b2c28e822e82af02144918085054e3b1c4c340f389f6060c30385fb06062c2c244851d0a3e3b04050833901e60ff400d8f4d011a06e40ab8966854f02141538abe8703060c57d8f010d950a9e57c82a70702021455382fb0b4e2bbe195831687030bec58842a7810a248c0428af915b22bbc1c084d1050a0bec55385a7063608c415345a7819e03d45cf886087032bbc1ad8a3d154e169c531838108a22b6a577c2fb030613ec706835715f60d6c1428f01091a0f9c4fb8aee9623060c31c8a5895f302145474a4d847236ec74f8d1289bf12946898da70aba18aa1c0c4df070113867618f2c89bf141c22d81eb09be2be42e844df83d6116c29284e109be173c0b2859d149a06e257cc47d08f6033c2ae8ea51be114361d6850c92b316cc4ac4aef94720dfc0fa85a310b1287e68b892a8f6f2e8c23c830c810b1edc0428159155d1ede042890d143e02143db89c1167625ba550c0231e251ede11c896e8a173a844d040f389f6060c1fc80f31e210ce61078338810b30d4042446182ca06da0fbc4b9162d02160ac808503ee142c5178a9914aa2b2c1f6861d08c2102c2638d6500ee29f46b083831e92192473b46319dda26022dbc61d0c61169e1f68e9c8a1b120470580cf04620c6a285c1f7143e142c28688f7123e0fb420483ab075a3c0c481450d8a1a3bac4c0450d8a1a08e459d8ba30756267c7058f030ff914364a383ed08123a741d58f0312ad142e0428a1f120e0e1e4b18239167626d20fbc1590c7a141c2d38387159a0e1c0ac8507080a021450f8aa1145e2a646b2833f159624544bb8a7d03ee13840b28ee9139507de22d87bb0f6e143428585cf0b6e0e0c0fb85251c8611f46d9867f03d22bbc4f8859d05512a861c38159145e1186230884c953b129c06c8dd894c3130c1aa4a1f8c3a130c1988354870f187450d838693af131c30e89d68ffb255c3d5c239167626b21c3c7ab010a287c1c387fd0fe623743608bd312051ff61c387ab08c22004277c239167620521c3c0850a0e1eac50f82fb09de1ff41c387f309de240c25381f509860cc418b81a7195d1ff617d838303d607d441a845b0ffa13840b2835703720a14526c07705511ff629287fc943f118441c47ab8c3a1eac50dc4c713af0cec1aa47ab810a287c41187ab12761b045e98a188f57208c17d84ef14321eac5cf49b18756158a4b0c1b71e1e02940ec8d5e810b182c0c184fb010a1874365846b0a3a12244b083fd05f60c0c00d839f1e9a3bbc086808d098e06e44b3c1410939021627d81830c161874365846b0a3e26446c683f912c23c4404280f3041e06e24b0c63d177e353a079c0f3010a06ea4acc5470b4123e61e08f08900f111c05547fd88fa1eae0678b688f0f08e418347639aca1ff22ccc0d917cd103611c8e0a87130eb468c438785f618e4198828e867306dc0dc81ed808a04320acc15903060e1c4038961070e0564403818309f63c643658f0103da2bec30385fb0606122422083fd00363d3408684c7093a05141aa41ed9e321b2c40381831e6613ec306863d0c3a0ce4235851d0c12122418181ec870f0e240ac82fb030618e4706835705a20a3c30683870d963c041ba438982b2060c17d8d4f003e10321c3c4fb03060e241c38c911a710dee68b8764843734944184167841e029c22b415993623c6410d81590c42059c17d8a7306f635c4514437b9572259c47c421b8436114410d8eff02b218840b382fb1ae2197210dc1591e323bd478c81590c42059c17d821b0b4a1d8c7a281650f4a1e1c7a4879c84373c640ac821b14ce1294278421b9e320564310816705f6096410d8a470f3a0fb479e85990811086e17d8d71094a0bec10d837b1a2e267a1bdc3ed12b20dec17d85a3865e2d821bdc4a518d20dec2e78af90b66170442a437b85f60964306863d0efa28d430f86090b1211b42d1421b88b629846d383ab1e920dec23e415984362a9c0ac87ab12c5086e10d89d702ce0bec6b849e1865a2d824ebcc350437086c4d8c3c31e6e16ac79f421b9e32086c0b38a3d151e3d2c4b3c1651d26383210dc1591e32086c3d58956843705643d5875b1e9e05c40b286470435256617d82591e491f262538ee08f570bec3e4476385f6096479e85a50ec6368c3d5849091bf11041ff47c986622b723d5c17f1c8116661d5857584a20f52206c2fb0b563d140bf82591e7a0fc424883bd048d0f366cc86de86f7033c0b2837a86b300a479080a106ea134212cc0ff04b20c6a0f6c3fd003604347a64159860a103461a88071e3207b427d81830d963ccc7808d8d079a2bec30385fb06061224220821b07fa191c648801b073e0d646b08159149a3d320f6c8071e3207b42ba854d0c36237c2cc89b514ce0bbc59d83090462036424888390c8e0cec1ac45998a9a16641f68409075625646404599933e) (ReplayFast.packedGroup 6 0xcd40b04ae78c3a2b9c3ab876d0f2e13142cc87208ee728ac3b94ae78c262b9a68fc2ef0651320617b835d064931ee2d28c75878e3202637c12d1bc11c1604387048e9f13ec3a74c698b5a38ca03ec0af00f91f1e27d87c698cf16b476b4b4389ee2d0a33cc1310cf1198e2be86631aed2cfe59f8084985b09346d64c1d87e23b7462c4c1585260c7a606c4cb09cd11f622d80d708f92fee63b8c2d025e322a5f7c0a5014e170a2ddc5bb0b812f862fc85fb01992efe788802901ce05fc2378b4c877f153c1df83f08ebf13ec3af4b9f898236aa304cdb30ce516062c0860891fb081c47747e98b4a183424885fd11f91d7e3f484890ebe07840554b7f824a05825b4c1d503212d4e026810c949b293451e4b4d824603325a3c2b705ba0a8251fc4ab147d1cbe3978c1b1b0a302a59fc63d11f92c6e30f8e449623079c1a947c783021f1a585c2fb062d2be60ee80c502512bbe1cf8028956f2adc6378c0d0266319a55bcab7182a04e463d4ab7825a04bc60e428d8b3a0a32550cb53005525e64bc8922949b283c1ae89dc93e713ec239818113e6287e3cd848893e713ec3f4848f07fa06046a1417d82fa123a2c2c2c90b0925fe1788bc092f32b641448a0e92d303b4014496185fa0bfc01449519d9218a2498c46b0fd11fd63fa8f0e925304a424f479d8f3a1f4425287ac9217141468a802901de122a47ec5011635239e4f78e1512ad238e07a831c91a70d7440d4837984e31d409c8ca68ffb030406186088ff3029c10747f583b606da382c5070e091fa627d84528f8f11cc24747b78a0234b23d5c015004201641e883e48da3127436884968f0f185c4ed47638b2216544bc474f830612223a2cec90c491cfe1d5871d897a0f92365c2cb06e9142e286831489e3115404244e1924208e44c144df889e02121d0c17b1e010d6622480aa86171414245415984ba044c19440f388c63ac2042c0f302b22abc04285fb0c0e137c282835909462c5c1b28d9102020edc78840858616056426f8505010a03cc2318d6506b212ac4058eb10ff10d660ac80f302ae0212185c30b09c2137a185c08501e605641ac860705f60c2c2828d6507410d6604280f302b2137c28284631aca0d641d0c97702ae3ac4255880a86b3137c081831b08c614141b18d6512c205ec58b84a30c1e2a84042863d06b23b441d044df810a03cc0ac830b82ae129453e422d895620b20abcd17139502160ac80f3010a2b3a079c0f3045a0bec0ab890b12d1055e079822d06060c0430381570a0a0c2c251848b06ca04041d584f11dca1cfc26f44f182ae08b430385050616128c245810106ca03cc17d8301076e1d3a185c30b02ae141411682ed0f6d0c2e11682fb01e6287c3f441578616055c07984f101e62432278c7630a150c2e079822d05f625ba0abc1571e0a03ce11683030602181c04280f30616141427884a309160d9407b81010d9612ac1db871d1e211b2e3e384de89e308b407986cb0e8a0bb4183823909e11d1636580f3010a24741858505045a181c4d846cb81e608b417d8085126225fa185c0f3045a0bec0ab830b094a23f44a8430b81e639bc0ab40f3845a0bb430387e901e61b2c18587f48d9703cc3f486cb094a1eac48146cb81e61fa411682ed0f0e1ff2079c22d06060c042fd86070d961d1407987e9045a0bec1748a4c8feb359441b40f38fd208b430380f30a0a35943fa89b1106f1ff425587f28feb0bec18183010bf6181c6ad87458a0a128c6c8848b06ca040426fc3b7005103ce11680f30fd21b2c3a2890709be240a3a2c6cb045a0bb43c346cb845a0bec3f486cb094a255a365c6cb12ad03ce17d874501e51fb668b87488fd31fa40ab822d05da181c0428923061714142a3830a8fd308b417d8085130d1d166b2850506060c0430387450306122428f89611d8204040508029041e0fe404681b88f6f12dc7388b168ec3187c304822f8aa637ea116c22f045a1d823b1c2390f6d1d864868ea1138115562aa87608c63060c1a9422f8c6208b4117896f0a0a128c4f9422f8c6208bc1168a7312de12a42d188428c6308bc1168f0489c3040c577422f845a02144b6822d010a055c55b8103063608c42828630845b1fa459f84e1095608b411787631d42359440747e9967e1384255822d045e14143f48d650fe51fa62518239061a2e8c0678b108ec735943f644f19a2e239a270c22f0a0a08b459f8ecd0b4d08b659f8af909c212ac11687631ca508b659f84e10956128c1168af9045e14146b2846306ca1b041d58f430fe9138659f8af91ab508b659f84e1045a08bc2828d6508c6234c27884a309560d943f4883707563b92278c4e1045a13c459f48d395f21384116822f1aca1fdc59f8d251251138659f822f09c235944698b0b11c634943f44b0b88c614144d844e1845e2cfc57c8d6509c2234e3a281831615138646987f7095613824d8c23913612cfe0ab8505010a2be44c38463136208e44914b298a1214a24d8c30d060e033c2f289b106c52c461d583729617147c57d4af993c208ba1acc241049e0d624f0c10312cf14142d3463188c63b522d3c4b7162d1436120824f00510e062a98588845f055c1c0822f0a1a18c425287fd0b4e2f8479489368b4f1ff42ca896704723a8470585a692cf258c4c28ecb08a2251a3fecd1711d908be1c0822f02ae)) (q (ReplayFast.packedGroup 6 0x1294481428790c2215442682871029218e09b813d027e318a30ccb310c322f523f3ce4b10691f8e092815e8fab1f543f1886701b2218a3f1c0d501ae23423eac7e70faa03743f1417d89f605f2643cc87185122761cc8b7c90e7003c1e947db86ae077c17c44e58fb6227406c8872831b0784272818c9c97392c75d887891cb24ac4728239136d27be4d689ef06ba286218cc50d06312f762a48bdc9e53118c76945e58bca033c2b18f2587562cba790c50703713c761ae8bc09e2b07bc0cf4b2389fa13245914f138992139a787c3c70dd10d7e016835f19b53c16653813319093c0e30283d49c1f17ec7074f0188c612d424e4197832e07ea34ec63f0d3a2e0214ec46b05393bfe30e8354960f16ac58349918492238a229c0eb024612ec0af4189804a11c44c8818908a5061e0c38295052d061e01481871e2d3bee04582b685eb0bd406883089633131458c4ef98b22214277ac76312e2164c4b947498c1e18443b2870f01b21d22777cdb10dd53bb6033835f1b193b9610385408c3318645ec4ed786be019a738c52308ad351e1f28bfd88421b324b6c1cf1bbd214e76486268c33128c306860b0c2218645fe822d12da351c73888529a8f1834305860f150525b62518bfd045a115476b8d470c16184425380d912d93b5e30588609a8f182c3078a8e9a7b17ac2f881db03ae126a28ccd3d15d207fc28c8d469a7b3b5c32686450a82146c68d422d8c1a08b42548ee508aa34f44228ee98b262122772c4a9094a20f42c8883a845b18343078ee508aa29ac2c8822d14d129ae53584ab105d0ca609883289ce339c44ba858f130520f625284a91079228645080d910ed34f677285950b2234f241fc4a5095220fa541ca7b1516163c5414e718c1a182c42980d910ba163c4254d3d895221425feced70bde17ac2f885830b12127424b82d703ca34f230cc5ef0bd639c430c826d0b111866738860b0c322b5430682e1158e2bfe2ca8ad28c3339c43058ee91dd6163c30c82e113b118667388eeb0b1e182c308861905c2260a30cc06d1ce20b2430c8aeb0af20b3457f4619825600bc03386770ae212c423b86188f17080c3c5461985de18645fe8eeb8c1a182c5674ee98c1a16442c98ee9094a3bac22a8acc9dd718345574ee985c23b96306860f1dca29d62c9859514e93b96306860f1dc729e42c88a809dbf22b4252889e9db717ac2f8843d092d39c62518e711daf17ac2f8805b093939c625185eb0be2125c21e85f10bd639c276ac8c10b1e2322429c60b0c22214c06c897a9a8700f46a14cf399a632341908cf2963f02fc58f4df38a8e37ca768c239192d3b3614a8356812301140484ecb849a3b1e2d684909623078458848b38b2a22ca6cdc0b50386366a729c5051ca53b16020808c8da7118c58b8365009a1b4a761cbe309fa12d4760c04d06c930b62d68c2c9b0f11146c34eb98b560fba715c0bf0186123a6cfc50506c5342e675857b198d099e16082668cd315ec16086689a13187c2aa83810051341e21b8e2a99bb00cc1cd84071b3e336e056806499b3336466d8d070afa342a66ccd0919b215dc66e4d098af615e46844663843210dc3314d8785b2170a645cd87027e04cc6454ead8046041a755c0bb02e91b4e05e86d2831307840c44ea599960c8467546878b8e1a1a751c5ad07e13a7e0eb820e9af307946954ac59e1e075c0db4a578086295a4f1c043021917fe5548a75094a2b122f6c5791af21b142ff85968017278c1ed800b002217b274ece9d1452208c0f888929d3b3a7445881ef10853a760fa81f30fc13a561cf879a9d27014c02a83289bd32e146f4442386520c9402984229d1f03f418e4e778946345a738c497093a07940554a618c3a2982737c961005203a418b4e6781fa133c1b84325864a0ca40e7811a8de3181c2fd849a8a1f143c0ba8db30de1394e68a83649c8b11bc24e4d419a82125a720c989092d389614980849c3f07546e64e0383621942299c39b007e14ca304c02f016e065405881750c12018a6fdc1d11bbd378621a86be81cb1a7c6cc80e49b1b10bc1ce83d29b0b14940e382629b03031458f4d5f8116006c1fe4b89805e2e226adc1d10241350e1cc8479075d34ce21d84170116006c1fd4c7789ee380a344c6891e452b9e02e85868f3b08c414146318c3a18c43ce8d330f5a2b9c3e884ab094a128c051809f003a005430f8ba70a4231dc08385b90e2931de02d8059003a00540ad810f16861f041e38baf0f711e763d68ae70fa212ac3ce8d650e4d2b9e7688d8d0fa11dce5d787188ea70f1c6d146318c3a18c43a987570c3a1db417784b71ce216e23a9c6310c3e17e4051809f0ea61dcc3b484b7174e148427b8eb08ee718c430f87530146027c25b8ba70a422d0c1e3877309ee17e47584773975e1d9a3a9c7ad0146027c3a9877309762e9c2908b43078e2ebc3a847738e92349438646318c3a184c3d686310eae2cb43a6463195ce1eb431887730c26016c02c8d5b18ee05846a14d5b8c26016c02c801d002a350c101810f18ee057a6a1cb2d0e2931de3098b2d066a1c523b9c7ad0c62184c69146318146027c5738ba70a4218742fd87ad00b601643cb8d431ab61c8406c84a7156e1dcc63b8b9b0c62082a6adc61d0eda0bbc02d805902b6080c5f887309a87016c02c801d002a043c08682031a5b) (ReplayFast.packedGroup 6 0x952040c3c706e2180c6d140658bee17e4584405588321002005c2cd0bb5002620c8df4800f0bec18d400580e2068a001cc510012000c2bd8c48800722f4602800300b601740038c3f1892310c13d8c3d042a00c403286711b6236d404e809b07b1000e004805518a622f460281bf05860014055800b189210dc0014005858622f4602842d000a000c6244005917a3014002800680ab06fc15f40058162001461d400780aa30dc0df805f0016312404b8093012a001c627815500ba30fc2bd8ecf1b7a0f6a003c055186e017c0058c49012e020400383d900ba15ec61f40818dc61b9c6a4867b0dde377202ac0b1187606fc0958b9716e2384a005cc05016230ec0058005829600140df8128801702c461d81bf186e310c1c7800b0256384c5cb400b859230fc1658c45059a314c2bc809304c9001e0df82bf18a602ac624843b16fa0e746254005804a31240628c39000a10b421a842f189e312c27483fb089e2d92002c05502f230fc6248005186e0ae40b5800b039e314c2be8007188a0b446208db90d8a1b9c2198f31189634a4623400b815205e461f800b189e31240028c370166024c04082cd058e04846298c410d4a15f40ec41cf82f230fc0028c37057202cc16c82d3188a31040e783210cc905ae0bc8c3f0016313c0628c39000a30dc15c80b309d2312c03a816b03a6314c16c8c45039e0fa20e9c16b018a30e40058c4f09d2312c26c8179187e31240028c37057215f400383f7188a16741688c4082d702a40058c4f000a30dc059809301020b34163812118a6310434f8a3702d505e6164805482d7031461c8c4909b213a421c8c4a80ab002c627801d037e0552005c00900aa30ec62481d318a615f40028c370572310c00580b10431002e0e8800a80ab31240e98c530afa01540028c37037e05ac0bc832106ed01560028c3701660b1c1658c41188a0c8402a8d5a82d7074c62980c51872001461b80b3067e05fc13082cb188a0c841b4816b1ab5098662481d318a615f40028c3703a2031461c82b9003a06fc0bc83211c3e31146218c4b070a18fc104812b1b7908661408c04818b031462981d3859a074a062c2191892031461f857d000a30dc16386611881086662480c5187e15f40028c37016600740df817901560c8421e843b188a310c6278c4b070a1a6434e41799892001461b80b3003a06fc055843d0876313c4878c4a818b008c06280c9859209ba062c00502ca031416b81d2818b2f8475a85830c060332040c005186e00740df86c7188a2a5c1908c3e80ab36846ac4009801230fa002c00500aa0b346294055800a0b1c1648c41187e015435e80810ae636e2040c005059230fc0628c39059631141638c410686031c1a08c510af2281a02ac0c5187200141658c45058e31041a182c9187e086402a80a9057202cc0128dff1b660a440bc859d0575015600280c518720ae400e8093039a072c6278c450d7622f416a8c53180a30fc6838c48800b00740df80050155014e26c8402800b31240648c3f00a60014620842d00aa031461c80710572020462984450886313c62581cd1619020610c842d018a30e415c8d770afa1b1420886e7039a15fc627839d0882312a029c053188a22f460280b11876048c22586fa800b001421680c9187e01540628c3900e20ae40408a311bde1ab46c78deb069a314c624857d04c215fe21683da869b02cc01184450886313c2bf8c4a857713642018c4a80a7014c0e9c01d037e389a029c0c51872032461f801d037e314c055843d087631246278c4b09ba10cc02981d2819331245818b050192031c011826f0576314c2b980c518720d3421b80b3004610ec21e8c4b189e31441ce84dd07b6198c36f8c411b6615fe5c0833f05410ae600482b886ef0ddc622434d803a06fc05542bb8afe160215cc2b9003a008c0df8c3f05860aec6298c41069a0a6c57685c2869b30fc1608c45057206fc1bb82c318a6110c6258c49073a111462782bb18820b04622809b01660cfc1a68c3917021aac6f58b9a857f0b34713428d816204fc0314269829a384a133c2bf051909961908e0704cd07666c78d58837f06fc45e8c04837f31440048c3f0b3606fc0588c3b03ae30dc0ec8c4518920046190857b0cd2004413241bf8b36002461f81bf189215ec00582c1188a199c1348d9d00d1199e0ec81e3187604cc61b459b812e199c2cd8c4e8ccf002461f81bf03ca079c0ed8c37188a2c9461d459b886a3122134c1bf03c6077c61b8b8b0235014e2cd86e2801309dc6214007839e014c19080071bde199c70e800d04d1001e00380090cd5198615c82c9059630fc6228219064209a46d086609d9f003c008811b1b4202726dec6e30dca35246c7811b001a02720a5c14b18852e6e1ed857b18a12dc61c78c42917b0a0462146638aee16741fb441180e636f2130c0111aed053e2088ece800b310c0028c3b04c2052c0628c3903962e6c62240058382071c0e28c39189e31140028277187d001634a8c4118922be40a78c050256016c00286bb18a500163318b71000a22f2798c57d073210dc1ed4f2f856637da796c04b02113aee25484ab14d1284e51084a51425318e5018a35175e293251aca35140e0d744e84a03939628bc1ae8a0291a720544698822983732bc60d813718f12f5650c8a29094a28f2468c923121a))))) (q (q (q (ReplayFast.packedGroup 6 0x26ac008832f0ace0b1c3b784550f5a131402d805902b60f9406783ab1c7e1c6e5f387568d0b18c402d84c51b1638622b3c567058e1f422b3c4c50ede185c05180a100ba016c02c8e191b562e04289862707ca373c2278d290b8a1f042c98cd90f061e841f687c486db024c03142c786760042104c2510505047e27e84c90b163c3c3b9871a802300443938209058e047c04f84c50eea2c9410680cf01ea1d345f38764858f027c02d8059099e2c940b080f70419082602c805b09a60584102805b0d0a386208fca610fa2004439387c90f5a11d42698b25041203d402c805b02c2047c70c877d06b6144c1638e0d0e69047e008805d00b601641b68c8519d6331c6138d4718ba1a1408f8cf086db1844050809f06da0a3c7188059004200541f2844f0a6a159c1e847c98f922634252805b165238624c6c4a50022092a3e4c4a5002207ac125877580b60164262816086f71c8438b824b9a2e1c3a104c05b00b2092c0b0401180b6016400e8015025600441048475021a048425e898c841329843e8801100b601641bd8b9b013e1dbc095820900b6016410784c90242069c0f5877d1e0217ec57d877486f704ac02d8059003a0054086812109460dea008cbfb17923014008876500b6016473b80c480232f2402c805b00221df406284bd0f921eb2008c05917921df402d80c5097a1eb40fa84a3180a31e4655843500ba18fc050809f06ea097c008862a980b2f2402d805900ba18fc530877d0142027c60287ad03ea31e43b683750642097a602c05b00b22f2425e80c49793027c095820f097a1b745d3477597921dd25fdc12b013e016c02c8bfb041e0824264810302412fee02d8059173712dc0624b978206367c5c5c607062d2e0659687ac849708141254b7180b601646434b5b80ba01641414b57894a11543d64b5180ba016c6794b498b4a34ba5a3c4a512dd2cde25d8aed81fa0cb45768b2580b2016c0af4aed96b6181c1968b250d3239bc1db8aec964b0bf45ad44cd878e13346b086470c922d2258cc50506e52c262fb85f9099a2c22587c60d0c7a3c2c72341b58c1e1ff424186ac832313ec0da808503212c3626484fd06e52c1623c83d8960703ec1b84af388f200f41d94aed9a2a399a446c2bb08da39922beccbb196e15f46514427884e1b32239c47301991fde3fb888c94db2b5456d858f159d29ae5698baf1599295e1b78f1115f528fe01780b10272018a4aac6bf00663b5a1f9c3f3161e36320c6c5ad12aa319c62c40cb819604440c6848a946311a4083447d894e11f2503cc2d125d228e45884a511451e961ae837c8e6b1dd43b787350f4a0d741a349fb826a301a4aac95507e11f9e72587e7114603544ab4991804a006c087424b802a007402c824a92ab19b412b83ee905320a43594893911203744d6424b821e057a11fc23f049600a2414cdcb0d191fde4c8889282d705ac41480dd0fed22862318b508fff1ffc45080d701aa25523ffc8330fbe03743ff49f393fa164c4fd49eb93da164c4f5499186ba22224a4c4a9147d0af616082bd19891aa63188d90868b1aa41a2868d1b4236e207dc0eb01f600a20cbc1c1032d199e27b86668577187c15d421584a2085221cc1c108710da60198368921f183c794418987f2062236ec1db0db91af601186bc87e710bc1f94699899e1a62276c65b09d9238e2d78e4e839f187c0e7426983ae09a2465c32f132122f60a18a56913300b466d486f82923a7a1c0c61f070120f60988dfa905f12dc59b47fb89ee2bca3afc1ad05850b1e0d382c68df7118c76141dd83ba35fa33cc0b50cf11bbe235875e8d8b16a45a346bd802e27ca345c0170d151ab60258d6a832f02bc0cb46a5820e042c0268b42871b0e34328469d810a16bc690469981f60f241b846878a9a35ec2c182d70b0119ae3638b1288c3033c23046698c3e118c24b44ed8a023b9226ac4d5067613b2333cb43029e2bca332c5af1a71198e30f8f27087e1702130c60f04c105b6552816d11950f6e56a8adb0b6a2b6212fcf05184d074627c85ab07f20ef4215411f815a00b403186711b8236c4037805103a210d46ee8dbf001e047c12f83da82fb147c0be42ad80f60ab2330c50306c9196624e80bd0da10d5626383548c7f327c63f813318410d0e6628343198d18de0ef83748c1303d458c45db80720ebc343807e8b3732f4660832118f9160622285c289cb070c0fd406182660182221c13b0d4510e609c860888670f0c75c442d8032008c084441181fe03b411743fb89ca0fec06b80dd0ff50fee41780d5129d0fde32d8d3887d312bc37586371b621acc1e98099012e07ea1ecc4350a4a0f4c77784ae86ef1b7c33983d3012e018a1b4cd851c2e0a321a6c0b717110d060dc8045036d0c664c58d8c85b3030c73c42d3865e13f407e848b0c0e119c234831885a30fc42a78b2a859b02fc0c542c7817e07540c542c3808a022a15dc4c509390ae6013829e85230cbc47142658cda0f52130c65916ad095660e8edd0cda31647a0421992c20c6a10acf031ae107661ea86050635074e2a68a6c839f154c2c141bf897a127a0bcc17901ae036443a4179913e03544a9416b82d6226406a894882d7035c06c886e82ab10ec6c9414b907a29aa090cbfb0242319409e8c12824304dc0988c0a818b322c60d409d89762c5a04dc2ff01da) (q (ReplayFast.packedGroup 6 0x5400f82c680130044172805d00b2005400f86110c1a096c004838f0505002600a861100220b9400f860d04b6017402c8009070a0a0a004c01105ca04543268089037a0024306861107560ba40878059009e018408b83830e421c7c3848719175a1c3208bcb2717060c843a44061802a184400882e5003e183412d808903260de402e805900c1045609080110112064c174810f06f238c4051805d00b2007400a811506560e3c1c2827b021a045c79185071d7237c41258b87082e0e44027811d064201865bd8aeb172200c4030411d802204541c78385002a043c090801d0656043402c82e9022e3c8c0448df1082e141c71880a3170e0e44027819306f22e0c59a8ddb15e9013e02e805b00b2013c5ac8b4116422d545708b4f00ea10bc058802f027207146df82c11689045e08a8015021e048400e80110656043404482e5089e023447e411580ba016c0ad8161043a047408a8c8918fe32342bd811715ce05ce00882e90af9045e26b87be822b01640ad821d0022085402e8319185e30a46158c210af60e64125805900ba308461580890326004417280a1003e0c8408a811707ae309c36f86e51b66363c6dc8c2505322de419f817318310c6602c815b043a0044308808905d2043c718805d00b604bc196863f19963324639838b0726081c37a803316e63c8c62d8415015a0c64666432d843a00440ad821500b204cc12581150c22022417282e90142017402d801f06420cb45898cf31d4a097c6748f231a160e641c980330d3a0f5c14c86df170a337a196c21d00220b94050801f07162dc46558cb100660e642bd83d70dbe2e1414d8ca484970044174876d0ece1dac2ca85d0823b004404482e506f2028402e805b00b2007c18e828f18fa32f460f8299026632fc64e838b034e33042cd811d19310876008815b05d2043c390871f066a17420b0c05d00b21e720adc567094600540878121003a0434044801105ca0ba402e8059003e0a0c12d815b1b060e4c103868882b7043c12587208243022428286e90022048419584b701120b9400a83c1011a14141c781bd09060f1c2c5875b02b61ee45d789b10e85056e00882e505d23694199412187820f1c00882e500ba016400a801f058e00441728015011a022417480a3020623f422b411f821e1c8419a8b510e1d0226087872700220224195810f013e016c02c801d002a048408484b7174e031429b820a811316e400a801d021e041c00882e50112047c39087310eae0354001807b0f0a1b043cb85990ed9048604f805b00b204846c184bd0415047e0ad810f02c2047c196416182b6043c00882e50e0e16e400a801d020e022438a872b17be000c3d6807b089e1c4a0adc10f02b605843a684a90fd9058600a801d020e05820adc015003a043c083815b02c32f8c196415b8022005400e810f020e016c02c872b043a04840b0838f02b516e600a801d021e041c00882e50e8e1ce4384872901aa16e40b084bd096e1eb45ef873c8b73128c25485b90e790cd6087801105d21c7c195805d00b2165414182510e310cb625b86a882c3004402d805902420e3c55b410f8022016c02c84c5021e0cd4308832d15da058420fc0111c6201641f287ab083a107a19ac10f0022017402c8015003e0b9419a82c784b60a0a087c4c50b8a004402d8059003a005419a8d2d164a080c163810e8b8b004402e8059065a082226bc25100220ba42e284d70ee617162c885950f79135e00882e904a21eca1c1c133025a2b7a0adc86313f61c6a008c38309ae056c00884a31a2e1da21c1c15b1db200420adc01109860e0c008815b0efa1c840fa84bd0f59135e3be80110946056c6e78dc30a121c9c25e8ee10f59004626b801100ba161c2bec0a30142170a008c0110f81135e00887c10bae2b9a008c6851d5200443dc84d70d0a02842b980a30b8a18c40ad809f00ba2e642be46318b1e1f3a26bc0a10ae6028c2e2805d00b6016439a84d70c622e5409f8c170af6304239ac15b0e4d135e09a813309ad1a16008868502b61df405087210f6a1cd41c181f50f5a115417547358ae60b9c3e687510ba11c6e02d805910c6303c0988c0880231a1400887d08c63017402d8c83191e15ec64a4011802201641f283c3014612fc22b401180b20f941e3868500221154318809f02b6083c3d6877d00ba1c843cb81f5094e1c6a318cd6d066218c2342c615175e1cd45ce86848e6b2ebc30a815b00b218a41f28b5708aa1eb42558719078e1c5238dcca1196a15ec65c468582b6016438f87b307ca0f1c58e87928acf01641f244d780ba01646198c2286671f343da87c30f7d0b1e02c84d682b70b1c3b7801100b6016400e80150ace1a143b2815b065e378c2d68e33078e0ccc0878e011a2d135e2678c0282b71d9434282c70ede004419d815b0f261e3c3cb85950e69056e008832f0676016c02c84cf02b6033c26b8beb0e35135e067805907ca121c24184d70eaa3ac43e644d797ce135a3b9c5930f611d462ca858f0f7d135e3ab85950ea10cce02d8059003a00543cb84d70666043c0ad476583d60e0e1c1877c8e6b2fac3cb45678ace1a1622a8011065e1a122b3c567058e00446b2833b0f2d159e163876f0146016c02c85670e6a133c07b88f902b6081422b47358c2e1e4c31385950b261e3c61687908acf378c00842c78efa) (ReplayFast.packedGroup 6 0x127449c869917ea048c1db829881b701b430f846308a61a645fa85550be9034606885e511763a8443540d18bca103422882e905de15cc2e483610b2e1be437b8d170612370425180cf01aa034406d83071672108c119891488470bbc18386171d262b2c3dd8a55153213cc1f683250a9617b42cf43619d4223dc11acea105de185c68b83090946033c06a80d101b60c1c59c82350ab617a422c84e715c623c4486891f120e358c1f6845f08460d846f489f68bcb272c476840d0472344c186830709461792206c40d12ae1034342887f11363a844334685881a29f420684510d0a3a84481468591c2266411c82ac881b103443c875108a210343a684a508aa1a123a6c451081a345c3a64751881a1d44252875708aa25923abc4510aba11543aac8d5081e24f23a8c9770aba3d1a3a6c927125a3824467440d8e9a11442068b3b0e9a21ac11c88ba881b21f44408885081a21923a6ce3b1c6a2bf4252845511c91d2630f8d7a8e8f0bbc5ff84591d611d0e1778f1c8e0f2a043838ab082db05b4506473d8f0e18a204ec0fb01391ce648a840f14a91cd64558909081e2922398c2051bee23ba394cd1304621ca2395c3ab1ded1346474888709a2266a2f3c0dd0bce38e2394c7291ded134603d80dd00050ce6268863903be0ce2394c3ab1e8d03a619786110c7a0bec1478b0b0482093c074822f0b891c9e1de8ef08e431ff4084471f93021c242c9894107da257238dc14b0b261c3212dc5ab04b51c4e1e387128e3309440ec424387aa090c1b2471784620f5238ac4b7105e38dc1ea471389922d9c1ea824388ce11a4121418181ce0602387c85f09522a32386c83f14de12ac4184709928626041f6895e8e0f3a4445f424384a6090c01446bb822e0d8a343c39502b615022dccef707ba36b432786470d0e15021eac3d507de180c2dc41d987aa07642a7855102090d8e07d8c0c802f005c1e786bb077e18341f886030bfa17dc1b146f581de367a377c4b709391b961e38f08882b0f1c26784148d8f344c4ab4415877e0fc4301855108291aee1f78491079e0e1212dc3ef077a096a356c0a704191aa62ab87fc8d4f235c43846a5949e2b02239c4cf167211cc5a1468990761294416432d876e0cb21fdc3fb0b2225320bec46b02f91a164c0894b12ca382c49e466d929a08e43ea466b9aba161a330c0490379195e25b83708bc311340554105820a17821e0cec109150d8e1e083628c63035c68645f5876e00a2044c6290bbe022468945e181e200a2239c3b701f506060c084728a7f01b407b84cf0f150e3e45b8a791d2225ca1c6c32b16160bec52c8241049e14fc308863d05b217141c7838d01e203a42c545c585b23b4a2dcc64f06c9166e236838e8b170bec52c832b049e15f631c8b0b0acf02fc084453f85f60cac5af412d825a366a25ac4b51141132e0438f2087270e4c27641dd8a0208140db81dd02b90b4e26582d28a330c0c368450d8756033c783450b9c561a9226bc2db0155120e2828b39091611a400ec01d037511ee57c8ac48853077c78d41b5885a0c6a004c0090369107e0048e20882b00245814411801222321ebc009161d0f0600486ac847f002411f40fb801203ea0c6c00903190eee0048a56872700243354391801214fa169c00905a5099600482648433002410c42d980120b62117c009045d0e3e0048760871b0024208438b8012373215fc009057d061e0048186870b00243364383801214621b3c00906cd0dee0048e5286b30024684429780120a5a1a5c0091c4d0d160048e40867f002473742558012095219bc009177d07f600481fc866b0024377433380122bba196c00912150c9e0048960864300241ac43198012201a171c0090a190b1e0048f108583002478b4299801237f212dc009160d092e0048c58848f00244f3421d80122e3a10ac00916dd08260048ae8832300244c4417380121a9a0b0c0090d75056e00486c682430024171411f8012091a055c009015504760048d1a8053002401441178012345208ac2fb065e2d7a087c5af17a1028e5f380cf13562db2050c3ad15ee355a04fc165050a0d2a044c55d08f501862d78087056d017657b862680b70bdc1ae86171902345c19384a90689016617b86170bd1013e25d8b38804303a400fc0090a1500765b481bc802b0eec3304011801203fc4b440098022002419b80090cae0042004c01100b60164010801d002a043c090811500120434195801f07a2018402784a3018a1c542278716809f0054090810f001205cc573805d003a013c086406180ba048408780090bc2007c20f84a3002a004400e810d05d2028c05085c315ce013a02ec01502420044087801d001204341958b5a803f004400a810f02420074004810d0656017402c82088013004404482e5013e007400a801f0012023447e819103790026030801f0012045400880891c62141c6f8842907210186030801f022a0eac00882e505d2043c6c187210e3e1c243868117175a1c6208bc121021e007c6c18715022a022400882e5002a0f0c04688fd06f5018600f8009022a048400880891c62008400a832b0bea360c1e885071be2047c214838c803f0024090801100ba0e3c00f85f5063a0c5c707841f0946013e3e884d70e89007e0088089040e045417480a3003e0f0c22b401f80220e3c172805d00b2))) (q (q (ReplayFast.packedGroup 6 0x1a9670488748d1329e45f888b68d0b178c1e285fe871f005c1c7870d0b220f143838762878b187c1e2408185ca0202208c0170e790f165fa8555076a0f1401481230821111e53b8a411e8629921fdc9b7134624b47488880846b25ac25289528227107425289bc82233a4444340818226044422786c111c60202088c23502220f1c6344111846a044c25b8111088e22843a883ab0e020fea088c235002e044425b83df08ae2cbc21e88bd093d044600b878d046a118c25b87510d0a13dc3fd8b3916862f341e0851f02220edc1ba81868d0b044c11a84b707f617f61d583e487f7005c3108a530812005c37c8aff0d4908d60898017046a18346348ecb0b5a0f742fe8e5f087a14bc22b42359d92188400b8a530c52128c11a806d0ea21be434483fb0e021a12344ca8508f20eb44b88be713850fee00b862114a61a2420483fb0df316442c98acc87f7005c38f8a850d4a03742ca88be846b005c7648629046a0fec37bcbe71de91a2600b862114a6102438f830908fe0bbc20e438f871e2ab2089c017022611ce25b84630c3e19a424e8555087a3c9c2a984731af213f41b1846c88e713dc239846c8c4717e43018f26888f01b403583df16ce28c45864113802e044c225861f097a3c9c72f851b05b6047220ec9a90b2a268a089cc2d002e188432e8113088e16bc30f8f270bfa17bc328841d17ea1bdc38685950bc5044e00b878d0b8617042c3825d0dee128c6d581130c45170e21f85c28c47188c45185970d12347c4ab46f78c52185c44489ad15fa24da37ac4b7165d18de1e382368b4b164451a44e782fe00a20fec6170c2a270a040c6850101005e1738016830b0c0c2378127030a0332081c12516223862068c0e703fa13140918de4810318a430b86151e7218dc4418e91125d005e22a80810206005c30685a5167e034476486210c52165c1748bd509ce0df200bc5a50a0a1d4c1e380170c061bd41c24483901212a44d0419f8496368a081c45501a21be404087550a0a02140cf84a308a2040c241859115961d1c4bb44838dee2462081c10309051d56068819f08aa1a1211ac80d046a12a42c889a28297052c2c885e28ea3053c1f2408188aa020237bcac71d4225f22f2ca7d0952213220aca850952215211ac9a509522032040c0d11d92179436082350b4a0f1c20a82e91a5e084474e8621078e08dc11887530bee180c2d283bf067a32a431484a3011e02045a18d4118ae033c6568407061a251a11ac0d10bca0ba44a88235041a1bdc3a6cab30956215211ac2e9046a16445178aaf1d5e22ea11ac0d10df20ba42f286c1158e296c461823512f91be64e5859113a11bde2c88aaf09562132106c32f04191b1e55484ab108918de4dc8591136d179606886210bca0ba40cf84511146165c4688bd50d0a169412a8edd060618dc3448957148e29cc5f48be7140a11bc41a80cf02ca2d32344c4a51c7625ba31bc3030c6d1a16342859114fa12945574685950a1294559463784a2353c05f80068c133acc4a745f5937212944d245e58c420ba40cf88a30b2e23445ea84e71ac62ae46e289fe8bc73aec344419f92a203460cf80d10ab714146b2846c89072c646fa84828a97040c5cb8317099f0f241db832688db187c25b8463084719642d3440d9bea06f219ac4cf049e09042a5429182fa11ac3e38e4884ff049415d419f88aa03440cf827f0bc608c41288623010a156c4738b3b168d09fe0688451033e0cd413f81eb05d20214211840d06fd09fe251861f0aaa0a442ef827f004a11b4368427f849e152c1e8827f07c9177e197860885230a442de831b01fe172616c86588b7b181c17f86d08b2f270425289ac866b0344042819f05d2113422886230946108c2ad84e70b2e097430f83350b1216f472f8dab03ca02aa2cbcc811e6a24e22adc9c1165a26b219ac61f039e39d42c1858707fa36ac13683351af1067e0cf8dc70bc60eac11882511e8e1b1a0cfc451033d133e18a831d01fe0c9a008c61f0aaa133c2c38273039e3ad4008831a833f18a468b85df033e272a2a5c011064e0c5a267c1cf1d6a004418b440d89ce133a1ebc1e703c6127a0cfc99f17ee26b20a8c61f02a1034622a819f01a2222445886170c52228c255845f0fc1067e22a82e901a20f5c206854b065e0bec74e837f06b60be41a9822502ca067c0678007153616f42c3454b81a20ba41eb840d065e0bec4cb86170c52128c229c61f0aaa353c57c8be50e06127a1ebc2e901a20f5c2a5845308be3a741bf835d11a634944ff445388a60f5a2a5c3d705d2114c68b857309ce358c539805b13fd139e1ae89ef094a27fa267c9ef094a2702229ceaf13810f5e17480d10846117c4cb845307ad117e19780da88a7234c6928a28884718844cb861717aa18a2206c3610b7a09b42c3420d80da03f4267816302be075c10643d793be265c4788bc514750d8617d828f06c218dc31c436185f60a3c54d82f8853309b42f041b585fa06d2068c29910f2034414c8c7b1cba371c1d5836108aa255c30b8629094a1d521b0c92710da103c467429981a2169412a85e30462371c1dc83cb05322cec2a68e1510f6187c23783d6853303442f182311b8e0eac72e8c7b167608c471a88e1081e2662068c40d01a20ba449b845511ba26044b786170c52128c3078d25127620046e2861f08c6) (ReplayFast.packedGroup 6 0xee00b81450d0a016410686e51a2e08d417785590326185c0958be7167600ec15d8a870f2a290c540854917fe02e407186931b820c945de85ed07d6167a15dc4a508ee2ad45ff8ab0841b051402c80810576083422f8110841b02040a280590bbe2cdc10645df8576005c0a2838f871e2f1c7714533867e008c00f42bb80b210440404145802e276c227805900da1a942ef8081040a359400b86a70d12187c299871d089600dc3118f27057608bc0a2804911dd1a2600b86891dc51a9e26987510e011a9602c85df010235942698017046601b43a88701151a1a264c28ad715a62a941778f3a8bbf016416980590d1208142ef468980b20bd4342801714d51a1602c841184a21164197831480b3005c02c84110d4a1a9c352868900b21044282801708da1a141c746a580b23c6420846898822016400b86890d4a1a9e2ad808e8d4b005c208868900b22e942828be308da033c37b468980b210442648505078e090a144c9d3010a23a4144898e8823005c54680170822217a336c1e71b29199e30a89ce8c6309ac3a444598c0a0bf417f824b0ae9114e159808c80b30164040801704361e1c2298458882312a42084459802e19b43144453802e0164040821b0e1e345a10dc3c70e3105b60da85c50635016602c801702da094c294801708a505b622c821b0d12005c31886a500b213240408be3019e199c69f8f1506b60594706816c8d4b28b42c88a328ccf144c333468980b21164294c4fd08d9116602c80170a5226f4408808f03e212ac22c4529802e185c294838f1a4618c2294c0590102005c23184b70d8211b430f86430b7a19644878b2f0636150c1d582310492158c344448388c612dc294421b80b2020424180170436114e3ee88ad0956114a10dc08100b2086c241c4c906562f8c37d88a101e20edc241421b802e086c1c7808f0d0b3494318cef91091086e040832b00b2086c25184630a53187c32c85bd062d086e00b80590436345c4de81f108b314a4284838d896e19a210dc0171a2e204202cc21b0102005c1958411094619b431884a9150e29e42c8854715020e3430f89ed0b7a016418b84590cb118c600b885e88a7005c72a421b8822086c00b87870c62005c33684a301021a1425488ff150e29e46e2859113da114c54046858102005c3f78857109237142c8881710a2114e17d84528437005c10d87870c62020412481b5082219b454684a3095221242c8885100b6187c40b80070cb20b64021804d0e3919b64d484a9102118c600b881f163a285a10dc0170e1a086c72a80171a2e2044318866c8437107410d8a6e8cdb348c4de42f581020bd404080e90bcf005c197853380da134c38e861f078a00dc2258f27045e2e7c72f804d0a6e1bfa010c32f00422c2a074c08101d20bd62a6832f03a615d456e83b9064d03a6088859501d222ac44d8bc7110103a604081110b2a15cc00b83c501d22fd401b853305ea284c2e18a69083a3a1c4f445c3894a26dc02d89f88a670f143c68447045e13462e185c085eb345c4db8bbb1325044600b811100da0204197801705ea107453c8a870a8e13140748bf513da0eac02c8ba308b208c47368151050610f454b42f5802e02042b983c501d22fd43c682f5088e0f442e181ce85eb005c17a8113094a289402d89fc85eb345c17a4483864e007a223c24f176d0bd64de8bbb1329094e17a85931165074e12981d28817120c25284ab10090ece4de84a513510e3e556859115610bd645f8591116d05661d58bf48027004c2e383b2811f271c2c889ce810302043608159010210cc1188017089e3974047859312fa2cec44189a50bea179a047c231130a023c088ce57113d023e59d89bd135212942f3408182b2023c0408593078e005c1c7811105e90e3e2c9801704662742040c01702b2023c2058081071e23644a188750e123a6a205c4f71e1d0e3e1e387148223345c17784a30e2e0c1a047c08f0b26005c0ac811105eb08cc4be4111811e164c040801702b208cc17a88c3167608c471d811085eb005c0ac8233011e164c4e842339cc21d2416b85c28223240c5238a850e56103a047c01701020444047823311b2250c43a807b08160f9c38087088467148c3c38d1705de2f9c59d8e9302f208cc44f8897118a11e420483e707da1c0445342339c760bd447f8795148612bc119840f00f615c4299840a811f023c47489331352221c4cd89d309a201ec4c8840b1c520fb438089b2822304441c78953178e25aa1c7cd171dbe38ec5464111926626f408889a882b30564360838f0b2a25dc0ac8081071e165445d8595096e272c5f380cf165e0eac39c4159871e056422785950b2618841fd86851a2d0566040838f0b2a05642238981127e1a9c20583e707da1c044ad444782b202041c785951396345c59d8be70cda01b425e87510e02111c71d8479112a22d47a188a4888f1cfc2234159871e16544bb80170f1a170c1c785950b2618841fd86171a2e0bbc25185ff0c3e160c2c381591b550e3e35286c1071d1a9600b8985002e02041c789db1a2e2f9c25180cf16723c943448ea1123623cc7a189048d13294438388b6871f005c0408689089e0e3c20846898e3e1a2446c894312e61a944a9468985de2cec34482390aba21a46eb88fe8e3f271c474841d110e38244cd4707881e244237cc0cf1619)) (q (ReplayFast.packedGroup 6 0x56622a815884c3022c362425d84ba00de0088627006e3b2212ec0e904c2004412e862b126e26b423c8e5084c3056413282d301d200440ac89371bce39420d2c231192d05660ac8261034a03a4008862b0c4e185472e85f482b309840748265002203440ac82a084c31b040d2c0e900220a641308265034a03f441741a58022099407482611aca0b4415d82891ca224ac493886d034a233a168c01101d2098441780cf0c4e394430a8a06857724947288289819e20ba130c28901d20044313862b0c2a0aec00880e90c56128c144826501fa098459742bb806e17d2150cebf13450a26074826500220a2415083fb02b3056468c42a181d2004449b825d08c639441d580cf0cad0a26074801105120a662cb862a8513359413240f781ee03ec180829504eb0d5c3ed82cc84d7119450f8c7684cb034413280e9101e12a425589a7137613f42948f0f139a2ebc4e2426581d2205407480d1095226b406884ab01d2128c00882650e260f1c06686270c2a26e2132c0d1095603a4251801104ca14a44294265936e346431383ab0c2a03344dc42618756097668c89ca84b304040778384848716fc67e418d8bf616f204dc09b031906060c08e891bf22882010c2fb0041062627c8188846b009435e42338a9e1c9a117c1cd0a1d086e09e834c841b12f41c141d3827a2e220c0c88f0fb207d4455416d809a1b0a0b1c5a904c1055e1da8bf482a31f6c74540f981f20ada0a2c06101f30b6c15040f1841206da044ce9d1965016630f8463096e1b4201bc08901e2115401b404f849e2ed201bc04f01e201645fa8451006e1134262806d065e03e43f1839081f3187c2aa84c501f20b641ac81510531013e02c80fd065e187c25d8463009e3a3c18b824f064e073c24b827517c9038e06d8b6680b303c422a805901c503c60788787011d047e30286628227154c33140b98c3e155405c411180223bcc31340f3865e0c9c29940f180221742074c01117d5038e00880d117d6102a00fc32b0c0e11a4233801e81b70f241db8105022e3c4a02cc01100b218aa068c0110c55016625180590756033630f84630cb22cba02cc011011e177430b855f00b1023e0088626810312f4276851b05be047202dc05f050500ee136801797de160472440118076164c00889d100b6005c119405b802200ec2c98595002e270c066808100b6023c17a405b80b60332040c0110076165406685931386005c4db80d10102107417a806d098a2fd43a88527075614246d38931135d0206068803b002216542c9808113850346066801100761654252805b1345033601d85950022164c4e1805902ad020623184b70a2239b202cc80b095212ac4d18529136d004602c801100b7359423180810d32399c07e83b7064e2d7202cc01100b602042828059002e156c066405b80b6004402c803b0b2616544f086c108c612dc68b86c70cd2187c24185090b7a196418d8b2f07560cac1248735095614ac3ec81f31039016e008805b05a6359404040cd81e63bd202dc03b0022016427e85930b2a11b456340119a2e016402d803b0b2a178c2c986210bfe2fd41d583c500da128c3a88011010229f42f184a3094a25945558a4917ce102406783ed0f162a44509846b0e9e170a02dc0cd0022020402c803b002e016c047c06d040a140430f83c50e3a112c01b8f27045e0134330401180b200ec2ca8017011e034468b84a30bc603a407a832f00da00441e287e30f1a0d2a068c08f00b2179c066cd1700b200ec2ca85e4817316f41958a59062e093c2e4408f8076016402dc5930b2a2b1a02cc05900b631d432783c7011d016600b805900b6033404080d11cba1d24730878d087e09ac05c8bf481a3345c02c805b019a185c3a4825d01a2036c692883481b7252c41582ef06522f9a068c4a50952210a066c05b011311641288dad063619040e9854d0c1a1d2413585c480b70224040805b078e1414047ce770485016e047806d002e00ec2c980590112020468b84a30c120bbc59d8be70462033c3c5805b142a03440668a7e81a3319c7658c690f4a153c1e5833713d503362c98017010a23ec3a189ea80b700ec00b859300b202240408617094a11dc51185e900b6150c4f98ec70109023e00b80590e36345a044c01700b2185c208821b0e3618a202cc0170466016401d85930112134c040820512fa2f9c0678de5024609542d6873117e90226389808e80b3022402c825108b20c6c076825904ca092c2088631011f00ec2c984151a2d022602c845904a210443068d17011215340e98dad0c8205b2044c03b0b26105202cc3c716462d9c0ec80f108ce047a01dc01700b2051401d80cd011e02044998d65138e26a40898088811f005c01d80cd138e023c4e9814500b203442d188cb0bf6181414489590b05034600b803b019a0164197808f028a036c08840cd828a005c01d80590822020437283b30dca26a420889330c521ca4333403b841a01646b28017028a00ec06686171a2e08d45f380d1094a2a32068cab5155a29bc23b8df2819b00ec106814500b2005c07a832f0b46181c2fd80cd1d6a383c16b8d1700da128c1a28162819b0cbc2a5838e8077083402c803b0e923984135826d17ea10fc05cc0d1049500ee02c820d1a2e128c01d83c30b56141c77882550c06181407381231bca060406681a905a1) (ReplayFast.packedGroup 6 0xbf4151801f06de013c095830502220984526806d023a0f6c2df8cc3186200c4033c0670ce615ac11d8b77042e335c1458ce6823b005401b824916be0bf40278261023d044e0888978820b2fac4e540e382222b6454782d70712298a044cee3151500de01b80891dfd03260648282811300dc2638014806f007c00a803704620904128824f00da02240888a4d00d6038c1948ba3098a17f2044c03704a2007c00a808902222934035806d04620f941d58ba3123a231c2078a5c80d728044e48ac905ee01aa071c189067d00de00a8037062a0bf4036828305c209bc30285fb0bae160a01bc01f06de00dc526831505fa0a7c302866307b616fc06bc97919cd0226262801480d728045e08912802b005403582fb051e2c2c5af824f01c501ae044835100d603845af406b8112115400a806b04a2007c1b78089097a0ab41448c63022216fc08e406b80d6005418a860502da15d418e8089097a044c144828680d70054044832500d60c7400f84bd0226031475382ea81132984044824f0492005406b82fb0af9038e2b3863881af0224124801f01c60414044801f06de094400a821101ae09f412f82bb062220da082c0890492007c071801503160f8c0448249003e0dbc0828015042206043978af908a204444548a4d17862332082c089049e092400a801f020a077c052836083e307c40f78a268267163c42e4105803e022412480e3011209f409940d7949a27bc25487f7149a04144f780d702b1062e15682888267007c1b7808904a20924108829d01b6062c099810504bd0ab60c682ba853b022400f8211002a187c0c083170403181c17f840b1c1d06061b78311057605cc12f4089802a0c7418a81b502da0c94300860500d60804173828305b609bc53080cf07ca007c32e8575051e128c2e085b3087e115c08784f90112173c19b408986de0a740c0826b0422022214eca0313de0564135c5950e7906061b78211030108060358605003e0a0c164826f001617020c0c181194d041650185a51499005625b8201049e09041358317020a045c1db8b43002a19642fb8eb7075109ae18884cf0699099642081f31041080618a84b70319077e17d8b0b0ace2bea0c5c68b025105ce0888a4c82d3293408ec3db19e9044e00f80db0d1d038e088881910260bdc08888d30fe220645e0885881b7029417540b983162bea01dcaf91c460d4a00fc01f05d200ec5b1826506d5007e00f844701e60ba4089403b898a007e01d8455065600ec00f80e1062d007e071825104920cac01d8611003e140416f827d01720a740b983f6817305a40ef401f81c609f4071803b0482007c124858b01c6093c01d8241003e0424124832b06220aec128823105be2ec406d80b904020e0408e42018cb619b429b8f1e823b09ac100811c84d70d44012865b072a031434382d10d4213fc693826b19c20044529885d055a212a1c0c4f51c55036e25e803a803f13f406d801f17d9038e3088a590c0a00ec30382fd06560a3c07185fb0c020e04390806b05be0cac25e80b907050e0617281df9626081c28087b71b2a077c0dc84251921038625e818c80770ba419583eb04a2038418b82ff031a17ec302860700762fe425182d70b7e0e3a01dc58900761702070c2e901c10c662da8ac685c70b641ac861f0076073a169c923119a0b4c69d8a62853b05ec14e4173863216c2070c3eb01c205cc076827d05c60f941da8457014e10f449442e387d60384138817306560b8c530838100220dae20e8ada85c70fac070817309460fac1958a6104e20e043158adb07b61732099cc2f196204cc64642d7802229b2156c58f0b2a23041568916853b0dac706414b8b1e04662ca8ad481c30fac20882e306560924128868b0482093c16b827d019e08c40708b6307ca0eac14484150232052c53640e18946130c070849307d60b7c138832b0492094420882e30d16030c2098241049e0b5c14e8951066e10761ed85ce866f23245458aa310ba11f455d429d817e38ac19b829c81c30fac16f827106560924128841105c61a2c06184130482093c16b84c30946184425082df04fa107407085570e41107628483e7088202ac28f89510a4e29c43708a92882b10544a88a6c882b1d14240856514f5104e30f85870b021282208c3eb04fa093c0128109076e0f941f5824f004a12dc08443eb86560c541f583e30319102e136840a87d70ba41f5440b802e3ad21fdc43f08ad0fae19583150bf62fe419582df07060c5430280b90b82128c2d983eb0b9e2b6a1f5c5cf0e79046608c83c58b9a214c1ed4119957a1c3454684a710b9038608c827101c10ca619489d4871f1d141ed8cfe86e30dc42504383862a0a0c17e826e86e3051c24b43279636166c01440e5816a03946ef42d7864e0b5a1a6cb8b06e10d2e2fc83a8826f333c09b8c7e868f0d1c2bc857b19ed0d1e665857719a90d1665e8c5b054a331219bc4131c5109ae42b826b109d0ca64638a09068e2a7a192c6c306390c0617d80071a9e01342b34003805e00b400142f58c0a0ea216bc105062d0b4e4308abf03e22332168c0a91c210aee18a8317009634d2144c61f0b7a127418a831708de3cb2135c7c3108d090e1ed824282db05b418e425d88ca09ac1cf848882b3343431241118222056412e80110c4e1e1c7648e610b661732132c01110a5)))) (q (q (ReplayFast.packedGroup 6 0x104348852e833f12145a9411f823e25d20c6c0191d59062e1f0828283133444313418184ae091401440038006018a0b6c05700ea10bc6f7416b8472001c49a41698c3e19620accdc11b6210d44398ddc822b06f408a81ba82af332c21a8cd0828b319c014825704b504560ea820e820312dc08a81010792367a08fc9830b1e25ea08eca63075a2a3a08ac32d06f5044e6b78a311b5102060408110821f05fc1ab40818022020206bcaf90935032673e8b53165502e651584611c5d0206040862b01720174282853f08da2ebc3a640b997d6165a040c08100bb004400380d70172017406440d781ae032202ec50300b903b61388e6a817300440d2803080bb18ac02e850d1ca100c60188110814315140504031802200c405481048063004401880ed05d202e41c680e1887a115a05cc2e501722fac4e88b6b047223b205cc2e9000e26144be80070b9616d44c040a184721582018c011014203b4054803101c2028405488bb017229f2070c0a1000e02a44bb40a181da0ba4050810f0b2a0b9413583b31d420382087c2e5021e02861748007014216544a9894305ca0eb408940a185d203b400385d1014103b600880ed17c6033c25a83ab1ca20b9400388dd128e103c43c411390ea250c20788d881db02a408280a901da0b94087ced11ca2240c06e886a81db0b94003897701da2372081c4f704b903fe58484cc81eb118c37740f18a0203c2079c4f70a162ce2050c94312d602844a940ed8c4e3b446e940e982d61f5a071c60304b2367a054c0a91e32038c07480110531038e0548111040e038c00886270c2616e476440e38fd202a2070c8ff1c7621a2054c0d10152004406bcbeb11263942068c007002203266e98626817303740ac40a981a2128c00b40a593ca0fb44fa409b942228e41f68a1c808f011c229406794962914253882480770e140cf401f8876115a00bc3c707a900561d586f4800f007c00a8331000e044400b80c900760b9c4bc404f822228f201dca0f1a1e2772013c1f1009e07d44574007800e0b9c00b4007802e13c400b8015065e001c12882370c6e06d41804007802e00541978331003e009c36084550076033c13d8006807704441694027803e0054198811105f6005c0138007046218e40b2845108aa298c5678a8f1c163b9a013c2fb002e0054197801f062610b4013803a809f20840f8889080770bec0da8391014a0a6c3ed4017803e00ec00a8331009e005c12884330b5a026c6348c670796022c07c404f803e044400a833105f60324027806707b62b5456c854916ea0df2033c03b04a2026c033404f8076094406b801f022200541988ad901522b542a4803b04a20f6c00382fb065e168402782850171035e1e381d88193007c0888015066228f2054c01f002a00ec61682fb04a23bdc003832f078e013a01dc01f002a0cc401d80a881730bec00f82db02a102a60888adb02220b5c56c8a9515a901ae57c86b8807700ec12480a900d60c6a054c61f002a0cbc100406b8076005413b80150c3e0cbc2c485870c062fbc34782db082500ee00f80150662005c00a803b061e09cc1278241003e18f430883270cd60ce201dc01f002a0cc400b803b00cf007c17d8067000e03b407f83588077007c17d8015065e001c02784b70075013e2168f0d0de60be201dc015065e0bec003803b009d019e136822502a1013e5f2849f1b5617042228622804f02a40138ebc806f09943ef40178222248c0888ad9141e28f46e289dc802b005c22a8037051e094400b8351003e005408885bf07b60b5c67f4037802e0d4400a85bf003e04441b78168802b005430880370c7a0bec1478b0b066a093c076859a806f005401b831516c20c5c120824f01da0b8c19a40378c3e005c00a8607009e00dc0708016809f144c7318290806f03d426081dc802f005c17d801516be0212013c0a91d05005e00a8335006e0b9c01b802714c2005a013c3b91691005e00f836f002e009c14f80b9039e0444567804f07560e7c1da8df500ce2b542a2855f0ac615dc6818ce518c21674152891c80cf0dbc06b404f802a007c01b81110a9602e4013829f08a20dbc5678a0f151e013c1d6811319c5013e508899d11ea371452e4037803e005c01b8015004e019c05c804f02220dbc530806a8173007c0888a61149901ae1ed82b901ad019e1248144809f005c0e74037802a013c0338a61004a009c125854b003e044401b8b5f0492232c06483e10319019e02783a3002e1702027c04f002e01ac530806680d7154c1a5858280cf007c08883db149a009c1b7806716be0a7c06b40678c0e0bd2027ca61073e0e9c00f8111002e0dbc5268575009e0f6c16b8d04809f0e9c2e04037949a038c035403197d60a8200bc01f002a005c465800a802f005419a802500622d7c30385fb05b60b9c00b4031803e002a010ca8d1c7a2a2200ac037006200540ab8020806f005401b8031009e134c0368021004a009c17d801f020602e4380833307c900de01b801500620bec2268103072100de0188015022a007c3c682ea8063005401b8b5f0bf60d54033844f0061019e01b82e7002a013c01b803101e62d7c17e86050c02181c12482a3003e0dbc09583050cba043c03683b5022204745268eb507b6330c6808c31007e019a08ec5af06460adc20d83a88063005401b824916be) (q (ReplayFast.packedGroup 6 0x13463f83ab032600040d38c9f19960e6402d8405080e33340338c2106d233442748eb680cf12d409f405b8072004c08485db184211d409f404d8002128c1c9819300b61b8c0268cca80b7064c0008523002635242b7868d09ca326c0d38c9e809b0e6401c8523002637841e98cd1013210dc29b8cd5193e1ac4151800a8003004c089804d1992000402d819300d2101420b8c5b00720424610813f199631fc033807f0d0219f46e581590d1a33445b28c9a80cf004c02d819300d21014000841718b601346648039021230846658113027e31fc04b80af0d7e327c37181a71a92019a084c6cf015a1b6a034c00100b601a464f81af08760482034ccd3000210ec22b806918b60134664801319960e640848ccf07c6308436786711b622df408dc5d719a9042602681130002016c0c9801309460f9409f8c7f0386127c5b28c9b0d1a1a7c6d98eab09b2237a034cba9175606cc2ec405b8002016c20b82c280b7044c02d8c2100da039a02dcc5b00261b3c3388dc100b602f405f813c80b7044c02d8043800e33e2000c04d1992044c6668001017a04fc6108043199e051c669806902120114025814118b501a60268cc90226000409f8c2100663334009819300d2316c36780ad080e1b6a034c0010086333c05e81470226001c0f640438226000409f8068800333340268cc919a6046c6678001008a010c0258c5b1842050665e855d19b9046e0268cc900260f8c6108ccb085e2552000cc7f199a0134664801300d2332c6c686df0dc619fc6a4868d193600040c981a70356327c62d8039015e3742000c013199636343718d490d1a326c0268cc90226159c0a98c9f0386046c0008141080a101c4458c5a8283363437185710dbe15b40268cc90736004c1f983b109b2017416684b303c20512034c4a307ca013600983df1842332c0268c7f029e33340168d8d18b61b8c5fe8d490356019a026c14f199a0f7c6108113009a327c0588ccb1842004c6c686e70cf601a2026c0bd009a05040f8400f9b6237041e9800f023505be1098c7e827f02f4021814303e104f60338c7e827719d472d413982ae1afa09bc213193d04ce0998ee9109504ce2c881328227044c09b8ccd19920e6c23a86e90366316c01c8407075e1b546d88d8d199504de09b84b7199d04de360811309462d0c75b4113829e0f7c61086c119961214667848708ea33340898cd1087a048622b8ba917561762089c39d00260f640168c9f0ebe316a061ceef0961019e3468c9a80bf3084016c39d085e365c367401380be327c0338c210026333c09b813d03a1004e0098c5b00ce308402f8c9f025600b40b783dd1996055c0ef8cc8805b064c02f8c9f0a7a004c62d8067184200b40568ba91756030c0d783dd1992176444c8cd3199619c433983991b6219fc5be807f19aa10141fd40c387ba017c64f8067184231cc0978c7f03ae09a40098c5b199222646698ccb0ce20afc1b383991b620d1c2bf406787c604ac1ef805f193e019c29d811302420dcc021800701850486089805f193e019c29b8cd1199e0f7c664845506a2334c66583991bc21b7c2b680070256042c639817915e616543ff4113999e0f7c664811318e611e4033805f193e14dc668852319a6332c6f086e30ae2004425641138326017c64f80670a6e334429d812b07be33240d3844f000e326c66581cd1bc2386c36f89e31cfa36cc0598e2b1a4e04e40ba406782560f7c02f8c9f00ce31cc02180070226030c70d89e3017a04843e386dd05be0642090c05f193e127c21e8d448187042c08380c306c9044e00381af04223534085811305d2115a033cccf07be332402f8c9f019e04c463f81d71a6e21bc58c813b0c92141c0338ccd071610ec090878c80cf333c0098c5b0256101c4a48d3100cd04ee09580cf00be327c667813118fe34dc0098af90375004e02f8c9f027606b46398013080a105c2108ccd19920e6c09f8c2107c6333c665842f1a86324c36a413f8026109402f8c9f027606b463981b117522eac097813d18fe333c37682688027004c02382828027017c64f813b0352326c03881ad18e602dc02083df07c633246678cd3199611e402b8399002504ee02f8c9f025604ec610813f041614f4667813d18e6113c3af413f8276308402f8c9f02562eac0eb8c7f025e0ad4639413b80be327c095804111160f8c003844f199e044c0858d3718e604c463f413989ba333202fc05f184204e463f8135027d004e13e8bb3197a331401f855d042e004a09cc05f184204e4639813b027f0f8c667413980be30841ef80bd0256017c6108043000e041c70d89e281cf001c085405f80be07ac09f8ccf01ce055c665813918e618fc05e80b10256001c0cf8cc90066262c35f41f1800e04320efc39906be0f4a0eec0bb18fd07461098c72828b149466840e7892a18fa04fc49518fd009604f81ba803b00742658b6d017e093412d401d803a009404385070b5a0934633814501f2039c7424025877a153c751401d810e141c2d6860d03ba001c0ef802500360ef40e887050a6a14f41d2863d1aea00720efc1dd0b5a183422485351b5e2a820eec1dd0466051417287f908060b9436e87c683bb0f0c38241d987ce10220eac29509bd02e605c837e839f39fc6a88b6c817307ac05c41bd929a02043ff41b59bc21b8c2b884b2834b) (ReplayFast.packedGroup 6 0x46398013033601f40fc82a306f2002a01fc051007d003601a8cc7058a071400d8ccf0006333403a800118e600346108051005e02c401fcd7d0519003602d800d0073015c665400d8036333c01a8cc7001a02bc62d8cd300661b546d8889d199500ce0018ccd073600046398479007a2bcc1d7855d080a011c65e400d8006333403a81c5058a00cc610839b000231cc23c803d002637bc72186350db237fc1d78405080e316c020888b1d8a064c15186a3001a2ecc1338cc4806701440588d7d006500d60ad8cd0803733446658003199a000463984951b1a00d463f40038036000c62d401b882e006a01acd4b18dd006e01a8c9f00ce006a01ac00118e600d4664803d00362ea45d5800318b610ec20b853d08ae332c1f18cd3007e335401c889c807f105c21d85d50ba6380c6af40399842004c76b400380360f8c03b8c21015a308401a8cc90036000463980131996000c3388db11b821afc04c81571bbe027a01ac3dd003700d462d803f0082006c20b808a8037006c6688ccf199600046398045193602dc01a8c5b0026064c01c8055199100fe00d8cd1008a326c01a8c5b199e0f9c5d48bab184202ec0588c9f0876105c0238ccb0086064c0d8803f0bb239c2021c00118e6004c5fe8031199211e40618de0803700d462d84170086006c3cd4043809a3324220800118e6011464d80b7006a316c66780130116064c351869300f2010c64f83ff046a13640ba80930392074c63f81771841010e0008c73199e011464d80b700261a8c31a805d03ca010a026c03500aa316a022c03518b610ec20b80450326357a022c03518b6105c21d8d5f006a316c0228cd1082e10ec66781a9193e0ff4292800118e6004c1cb839f1992332c23c83e8808b13a40aa4035999e00046398077006a011464f80af033601fc668804d193613a46948cc908f201a463f812d0a462d92034cd8111de2d92026c045193e01fc668800118e6066c667804303ca017431a804c808b333c0008c730026039461080ad0d9e039c64d8199043601a40228cc881cf03946108013199e332c36786770ae219cc2b686711b620f9c0738cd1000231cc2748d29199211e41cc865f09622ebc57940e59996333c0008c7300260f7c6648cd308f2039463f8149022633446f086df1b322ee457c8c9a8227052429b86dd1a6e136c58c8011106503966658399000231cc23c805703d600d40378013016a044c66881db02361afc32f8099068e039435a841f05e6331410b8306823711e437185710a5612ba089c83d1a96378203fc3e701ce00046398ccf002602bc0e3819b0a4a07ec1ef86b3199237ac03f40e7984202b405dcccd000231cc610802f0026018c3388db1029e332403fcde1199501561ee84190d9a00046ea804908320e7c1e886cd1bea01fc02a85ad0f8e06041c2849080ff106474a4069800231cc0cc80b70ce201e40ba81cd0396334466384410429019e03383e31841019e0338ccb000231cc05880690ce219dc6d8856f00fe064c0cd8c5b1a662ff42748139199101fe21d83dd199201fc22b8cd3113a046a03fc0130a4614c40fd81c719a101a60008a3f18e5019e66583e3184202c40008c73005e326c00983dd00c6332433886751b62370402e868d0d7e31fc0f28156809b00046398195016e004c667804d0d46016c610405d871610ec0008c730d5607a412382cb068501360008c730162086c6648d2909b210e2021c1c1000231cc05b8c7f00863084058867904361aac6648175008b13646944043800231fc63980b700260f7c66486a30d6e1a4a01fc00118e602dc21a8013045e13646948cc9007337841e686a280030004665403380660a32000c0010072013425a40398072113c000403980863334217803f0586316c0268cc9080e00e41cc8045199e000429180130d7e1b7c371856d0ae20ec402e84b2808700fc1618c5b0002148c009806718fe010c0ab8537193e01a458f8c9a80d320a40cb4067809a332401f80131c0a308436786711b6237846688d8100d1010e01f8045199e013466480010a46004c35f86e31a9215c434684b3193600c405f804280bf004c016404d807e004c6658bfd18b6053c66683df00bd011600084c9007e134c073403f80ce33240268c5b035a327c0d58c9b038200040c98523002600fc61080b100fd00fe0008ccb089e019c664839907c6333c02b804d18b606b464f81ab193601c4022800100262ea45d5808d0d220acc5d9852f197a3314668803f042e37841ec86df08ea13cc09f81dc80cf013462d81ad193e06ac64d81c103260004033809787be3082033c523002602c40fd86b30cea3cbc3648cbc809b025c64f8067184201346648001017604261ee8cce817702b40c9852300261b3c33b856f03f636140e28cd102b6331a04bc067034e326c0b780bb0392004c3378c21002619c43674067809a016e1ef8cc8809b01dc00085230026013405680af1842327c1f1820503fe14dc667827d19a2112c6698cbd048e332c2ae8345036a135c05487ea809b00040268ccf00b631fc1f181930a46004c610853d193e019c272405b809a333c00081930a46004c24a8cd100b6308429e8c9f038e01fe0fd806782761aca02dc4c9027d01361d58001009a31fc02d806900ce3082034cc9b0002148c00986cf0cee15bc0cb813680b7))) (q (q (ReplayFast.packedGroup 6 0x1f4a006c0070eb1000e001802908da19240b880590026031c01883c9024e2be425b846302d22ce41c685290ab60edc2908d4d05ca010c0888027008d000e172802b0006058c01b8029008600c425b86c108ea148c088824307b616fc25686eb1b6200342008cfb1b1a33da006c14f0e01000e0188007001a00dc014804307920edc25b86c108c6044401f8003061600cc0678401004a0b1c14a82dd02a100961b78a4d00ce261c67682f10049000e01b8111007e00c4014804307920edc25b8211004e32bc026848718d6000c0138211058e010c0358c7902622182026c0290086001c088803107920edc36085a7020e030405f8047014e359c656800305821a0c04d400386de000a01fc1110062001c014804307920edc25b84f7167200fc0798211020e009c02a851f0182011e1dd8afb000500fe25b8b39019e044401880070052010c36080ef02fa04a408181830dfa0dbc5268ca7190a33bc09a8050801b044401f8037000e00c41e383ab00522b540238e4d13b231b40068be6808f39344c2403f806e00a401883c7000e12dc231803f12ea212c4e482ef0612033c06a830b117100fe01f81fd155a2e74554403f83fa18a425580470c4d00de01484b708c618740b88649084500c61728e1b0dea12dc5a18029006213ac157827504fa012c11886e90c92118c25a821102e2010c0038d75017a031403140318dd219240b88029007e1b0470d84b505ca084401880270086327463482e70422010c0138ca91962011c2ae804d000e27245f4897480532fd41728029076e118c34c803701fa086201bc6c11aca12dc0148031078e0eac231807717ca00dc30e8068806f12dc231807717ca35943608057005200c41e383ab0d3200ac307822b1df6191c2d485b715aa00dc56d40779aca12dc360805700520f1c1d584630d3200ac30780770456089c77d864f0b4e1b4c0a1828280ef00c430e861f00d32b545678e4d05ce2b6a02bc3b708c60d8c1db809d00520edc6b284b7090e01a4091807700ae1ab46f240778c9e109c07c4057830a135a014c077076e118c34c8d65096e00a41608297030e396410f80f700ae1aec0c28d2b093100a601583b708c61a6425b860f00fa088c0148123093901f66b284b700fa048c0758be10196386203ec3b7047d01e601482c71d9901de25b83d705ca1b2a02bc057005100ae31e86c10c76190c374840100560b941b740698dea0f2401440678612261a031c81b1c2a200201bce4d159d009e013803680bf181c28c405d96622ccc328405b937e25ba02bc221043e3a346a940558e060f04740848a80a32004515881a809300440c4400d808e001c00680d900920354067805112ce094a028c967009b3b5445c4049811229d454140478266214408c8844808b118c32c4043800e0cf2020c1f70c9208a201fc4b7019900f60fb86490b6d00e62738d4e806b11fc1d58efd061900ce2318100805f3a5c054401b803623aa016c4ff0cc900960528a08803705ac4e440138c3e016425b8e44801f141c043802500c1003677a811e800729346534001801a327c0018ccd000231cc0098ccb085e003c00d8193005a0f7c66483e3199e1afc36f8d990d4602cc0bb402d98420004639802f0006333466580131dd9006e0078ccb001a327c0018ccd000231cc009801b0a4614f429b853b199e33440198149184200b462d8d8d17fa1b8c6648571171900ce0068c9f03ae000c666800118e6004c0948af9162e1c040638c9b062e1374074401b801a327c00781d700063334665839d000231cc0098d37041630840a6802f199e00b462d8d8d06ee2ff4371856d199215c46a18479080a12c474c8030801f003c63f8003199a332c6c6800118e602d40018ccd073a10bc00986df0dc628dc6a483f51bba1a344b68cd11936331c0b086951899003e0008c7318fe000c6668ccb085e004c202801b1992101c62d800f184200f435f86e30dce352433d836d1bbd003e0008c73016a000c666842f001a327c0098041111637b41f181931936333c0e486a3001e1a4a00dcccb0036316c04b800300be333200dc405001a327c0008ba917562ff40d880491e5e1a4437685d90a6a059c0c583df02bd003600681c7000633340008c730026006c664803d006600d41f18c21199602c4031867502d900d66678003199a006c664800d000231cc23c839b00260f646654033812a00cc610800118e6006c664803d0006333400684310026018c3388db10d7e332a019c003199a006c664839b001a0004639801307c6332c5828cce8037042400d800d038e00046398525012e00bc1468e1704c5006e0008c730326066c5fe8c5a801b000c666800d085e332a006c00d19aa00d466381c50036333c6688003199a01d40008c730066308401780b1051a00fc3398677057a19fc2b7841f0086078462d8c9b0562065410d8df7199100ce0068cd5006a331c00d8ccf19a2000c666800118e6011401c8033057a107c13e81e1197a326c05b819507be334c664855d0736110c57985c70d35011666884450036333c0f5800118e6004c5d48bab015e316c02082bf0bae1a440f28cd304fa05741ef81a5197a0fbc66484570aba36a423c882c8067003466a8035198e006c66781c50006333403a8e430cfe18cc357804318b637bc36c83df19a600cc6644043838a) (ReplayFast.packedGroup 6 0xa4016801b0c0e022c1ab8d4f03aa0ff2016c089013602a2014c0850037006c172802902f61b2a014c00300520be414980310036023c016804702f6059468e832100ad00a600d808f005200b622d804c80530bec021801b069e0bb40478165008e0c1c68e823100c2015a00dc0310c7a01cc008802900360c7c14280470a8e00b403c401b806200fc019801b0a72132a019c63d006200cc172803f03ce361c0148afb06ea17ec30282d50b1a011c037806717ba015a01fc003007d00b62d7802c807f00c41728075040a010401f8afb0bf60c0c724407997ae015a03ac0310a0206dc1a08041007e0b9457d85fb05f60c0c1b8810c8083078c0df8030807f00c4280860706ae0a5401f81ff08520d0416c403f8c0e0b9457d402980621404054803105ca140401f81b9008207fc03a8029013d0106280831f06a60a4c30382090136009201fc0310a02020c020809b00f2026401f40798062140417280830082079c03a80b1077501060208025011601e203ac03105ca01cc03a863d0066004404d879b1b0e079c1d380ab15f60b542fd80590b1a052c1e24075816a00c6018805700e6004403a807b011201fc001809f00da076203dc031008e015c1f680730022015c204800300d901d604781650062011c001807a806300c422882e50cb901ce0398c6905ce15cc03380470a92319c12584e300e902de6d6806e814b023c04480a4816b18f42d7808f005b00b426540b3894e376202ec05d1b762612058c08b013d02be5f38034815b010c06e8048815301fc01240a789b21482012c48f004902962468024813f1224012409d87f2009204dc5150049026628b8024812f147401240958a3e0092049c5130049023e0c18024811711c4012408989f60092040c4f7004901fe235802480fb001c021407b809a3d2402b4077860e010a03ac303021d01ce616806e80230044567401d80220072009c011002501c6008886080df004456a406d80220472034c01109c1019e00883da80c700444a2405d8022248202dc011124501660088ada80af004453140558022283a028c011157d01360088a8e80930044466404780222b6201fcc15015500d600889dc801700441748a8f000e010c1ed800b0a9a00d400882e907b616cc2a6800700860b9406780dd01b22334430820301da36b477b864f0b561032005c011000e010c547800b019e037406c88cd007e2182005c01105ca002a021c011130d01063e38024802301040408010808302a4118804901a100fe03684c50f1500e65f3880a806f141c0bf8183019100460088104801f08c4007400180021aa2019c0011b6d00c6000869c805f0004332402d800214d2011c0010ca1002e005830c803b261c1788a0e80370004016401981c6153c2a883cf0071000600d8001003a0b7c00c401d85d2006e00085ef003a0444000801b05ce0b842f785bb01563bac2f88023005e09fc32686450c16183c325861110c22a7406c805d0216083402d402f8c16183c48040238c1618444c3401b8036000406d85ef0bd60afc2c282ea803b09dc6e4401b80020b6c00cc5ef09a1002e5f3801a8003002c00080190c1616fc1ed8c008033182c000860d05ad002e00080110b7e30040058ad10c1a020418c8ac28017183400585b501022b32005c60d01022b2a000c01d050200047648bd900da08b431440018032007414082e90c162b54173800117b215e40058bda803b0064305801d05d200bc56a802300621a5c000857b179d00be017801100632e8413d8bd8805f0ba400e8019004708c434b8282803b0ba417382e10c1617ac2f986110be217840928bf316220444526802e803309e401884c504ee0ba413c82c90c9a18342f986450c16183c325861115e209bc00c8023021a01740de8033169604bc00e836f11a62f2a019c64d02522be423d80a701e100c6164827704de00cc0188edb072100ce01180190c1e18440868618806334f45bf4005842e08f4002402f930e248c56c897f141d00ae296896e8053181c57d4009877e03ec2a883f100121242002c0050ad100960128003120e00a4553802501fe2a640038386804b00a4553802514ce001c4b18599136900a60148081153200bc4da4029800e258a012c9d710710076164828b02a1003e067800e802b033c00a4013928a21dc03d88da801b0c4c36b804b001a042c0c681171aaa17dc07a400d86260f1c0854005800a023c00286170ee100160128013001a1c44003874b00de00cc06a8004801b001c012801d00660034038806f0676068c0678040804b00940158029000e1cea014c033004a00ac0148a0b0e8100a60158033004a01c403780310e1607bc014403189aa0032015c06f00e60aa2014c0d50339007600e801300e201bc396802b0e950096012807100ea1e9c0018028804b0094018402b95ca1de2012c03300261dfc50587af060a003400e8025055600aa019c01d0e6d00c6003875c805713d473d400d8056004c3bd801d0e6601c403781a30342282c06781ef0f521c8c62a800c8057007439980130ef601c403787a314161ea40d180cf16022f8c3cc400d8f322b94006401d8fa6004c25f801c804f0364539401d803a02143bb807100e60d243bf877706ba1dc200ec027003a01d403987bb13ee1f2a014c9f10f3d009e52f8788804b063c1674013986a)) (q (ReplayFast.packedGroup 5 0xfe0018956807b01140b4804f17c900ee0018be7002626b405989c0801b0114009803d00be01440068be5093e38942c08e72804b009404b809509ad009603f80450032192401e80d70049004600180108063129c005400180022d4a00bc03f002d00b613b80168037005c016801b003100b601d804300820054024802d008200cc3248030805b00f424e849f005a01fa018c213009d0036006803080ab003408a4051801a01aa027c00d08f5013600688d2809700344f74049801a1fe2023c00d0fe900263298008808b130c00440439ac20022020c655001100fe3168008807b1874004403b8c36002201ac00d143100ce00682108053003440e4027801a208a011c00d1275007e0068802803b00343f2401b8c5e002200cc1710011005e5308008802b275c0044013897e0022008c00913ae001c4ab87e717ce26b2006cc350011002e013896e8013000c00680090016173a006c05905d20026008804d001201f40248e6900a9002600680088023004400d80088023013c0b9805500fa007405c400d800e0034001804c801b006c021804901ba02ba004c07d006a000c0048085008e00a400c85ab0c9e191c00680710b320132006c0030982081402680570a8214245c980928013002403e8003060a02b40264009815e01f2001c4b70012000c41787530c6e01942a8804b01ea02f401d40038046004400180070086005402d40098006008c00484b50e260eac008847300de001c01e400980120e3436080e0801300cc25b80030d82008c003803f1e323c3c6b980170122193c04080650462011c00f804100c6004c00483ed001a317a020c781006500fe00380230006004401980cf00ba01bc008814b00b6028402140338046000c25b882f165e00441d58007006601bc01ec5450ac639340344033896e2c5c040846317c62f941c681e5087a029a011c023007900b60ed80a68047187450d861d0972011200ac239061a005459e401d81120074011802d1726011a016c5050099008e2838056803b142428080890c9e0064282850700ae0144027804d08b6001c00e801117ee14940b9837e803b14040288505009a0224021864f003200745e9807100ee08c42628255162a124200cc0230032013422d8029008e00d4003804316760bbc1188bff016d0066014802d0462006c2488605003100b6003802d008500c617c82a702a100a6014800700860044019823900622cf418683ab0df201b2019c01b00b500c600d84de805b2cec01a4023811e00a401180930149008e014802d0c7a0224011801b006200941d0853903720d040198357058e027404640339c5a027410e82c08063) (ReplayFast.packedGroup 4 0x480150026002c42f80030016001c000800d001e0a8c39288351002156440a8c69185a0bbc1d5885510b611fc7958bff01be034c22e80051675003e4008815000620d43d28e3b103602143f0400d8016009a000c00b000e200400b80290002007411c8b3b003d00060058017002200340038801003e000440d8be7001e3852000c0030001005e00c8011001a002c0038801002e206c02681ce802f000c00c8001801a004428380070b5e021c009863d005e005c01081b90376006c0248e7d00020094029842a8043000c2d780870a0e00dc02a40198016001c40087f309de2132008c01300160034008884d104e000c41a83ad0032393442a40198032192401e8603005a3722008c00b10bd00360058007001a000c008880101ba042c01c801101ba375c00980331c6a2f9c2ae801f101207cc638400d8fc2002e00380030056008c06c89ad02561f9c005835b00962cec0018013005603644d68035019e04ac02280190c8e19240278031011e05fc12a8a7d0472240c0518a47001a2a241f680211b11002e00180230056036401a80131ad2002a018c353008e1bc2011c0030056004c011803112ad008e00980228057004c01d800712de00fc2538007004700ac4b781f50045))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26247 : (runProg 6 (evenMask 217) (s26247,get4 s26247 0) p26247).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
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
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h69 h84 h88 h91 h94 h99 h100 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u88 (R u71 Z370 71) 88) 104)
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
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
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s26247 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4798 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z794,Z5575,Z794,Z794⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6710 u116 116),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R u121 Z2960 121)⟩,⟨⟨Z270,(R Z4960 u91 91),Z270,Z270⟩,⟨(R u88 (R u84 Z1013 84) 88),Z5780,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z7220 u99 99),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3375⟩,⟨⟨Z484,Z5275,Z484,Z484⟩,⟨(R u121 Z1279 121),Z6028,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2390 126),Z7775,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3854⟩,⟨⟨Z632,(R (R (R Z5414 u63 63) u117 117) u127 127),Z632,Z632⟩,⟨(R (R (R (R Z1630 u24 24) u30 30) u64 64) u160 160),(R Z6312 u28 28),(R (R (R (R Z1630 u24 24) u30 30) u64 64) u160 160),(R (R (R (R Z1630 u24 24) u30 30) u64 64) u160 160)⟩,Z2657,(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4836,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),Z5632,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 Z1963 104),(R Z6808 u28 28),(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3071⟩,⟨⟨(R u71 Z328 71),Z5019,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1075 u69 69) u117 117),(R (R (R Z5834 u63 63) u117 117) u127 127),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u107 (R Z2241 u99 99) 107),Z7419,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,Z3425⟩,⟨⟨(R Z519 u43 43),Z5310,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1358,Z6102,Z1358,Z1358⟩,(R Z2451 u127 127),Z4042⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5466 u91 91),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1694 65),(R Z6394 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),Z4638⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4887,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z892 84),Z5711,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u71 Z2018 71),Z6889,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u65 Z421 65),Z5049,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1146 7),(R Z5853 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2275 107),(R Z7522 u28 28),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3503⟩,⟨⟨Z573,Z5368,Z573,Z573⟩,⟨Z1458,Z6174,Z1458,Z1458⟩,Z2503,Z4227⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5493 u63 63) u91 91) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1749 100),(R Z6468 u99 99),(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R (R Z2873 u117 117) u127 127),(R (R Z4706 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4903 u63 63) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z938 u20 20),(R (R Z5751 u63 63) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u57 Z2102 57),(R Z7002 u99 99),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3318⟩,⟨⟨Z461,(R Z5212 u91 91),Z461,Z461⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5962,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z7650 u28 28) u116 116),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3645⟩,⟨⟨Z597,Z5395,Z597,Z597⟩,⟨Z1558,Z6236,Z1558,Z1558⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z4325 u91 91)⟩,⟨⟨(R u71 Z746 71),Z5537,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1859 100),(R Z6576 u99 99),(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u57 Z2941 57),(R (R Z4750 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4806 u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z805 u72 72),(R Z5582 u117 117),(R Z805 u72 72),(R Z805 u72 72)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z6733,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,(R u121 Z2964 121)⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R (R Z4965 u63 63) u91 91) u127 127),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1032,(R (R (R Z5785 u63 63) u117 117) u127 127),Z1032,Z1032⟩,⟨Z2183,(R (R Z7250 u28 28) u99 99),Z2183,Z2183⟩,Z3382⟩,⟨⟨Z488,Z5292,Z488,Z488⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6040,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2401,(R Z7822 u99 99),Z2401,Z2401⟩,Z3982⟩,⟨⟨(R Z646 u69 69),(R Z5423 u91 91),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1639,(R Z6324 u99 99),Z1639,Z1639⟩,(R (R Z2663 u99 99) u116 116),(R (R Z4551 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4860,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z853 65),(R (R Z5637 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1969,(R Z6840 u28 28),Z1969,Z1969⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z332 71),(R (R Z5035 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R (R Z1100 u24 24) u30 30) u54 54) u150 150),Z5838,(R (R (R (R Z1100 u24 24) u30 30) u54 54) u150 150),(R (R (R (R Z1100 u24 24) u30 30) u54 54) u150 150)⟩,⟨Z2258,(R Z7445 u28 28),Z2258,Z2258⟩,Z3443⟩,⟨⟨(R Z540 u91 91),(R Z5319 u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R Z1365 u28 28) u155 155),Z6112,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),Z4054⟩,⟨⟨Z680,(R Z5470 u91 91),Z680,Z680⟩,⟨(R Z1706 u99 99),(R Z6410 u28 28),(R Z1706 u99 99),(R Z1706 u99 99)⟩,(R u126 Z2813 126),Z4667⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4891,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z901 84),Z5732,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u104 Z2058 104),(R Z6894 u99 99),(R u104 Z2058 104),(R u104 Z2058 104)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u65 Z428 65),Z5054,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R Z5858 u117 117),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨(R u100 Z2279 100),(R Z7589 u28 28),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3521⟩,⟨⟨Z577,Z5374,Z577,Z577⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6188,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,(R u57 Z2518 57),(R Z4254 u91 91)⟩,⟨⟨(R u7 Z716 7),(R Z5497 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1753 100),Z6492,(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2878,(R (R (R Z4717 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4934,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z943,Z5768,Z943,Z943⟩,⟨(R u121 Z2119 121),Z7059,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3323⟩,⟨⟨Z469,(R Z5219 u91 91),Z469,Z469⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5976,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2336,(R Z7733 u28 28),Z2336,Z2336⟩,Z3663⟩,⟨⟨Z605,(R Z5399 u117 117),Z605,Z605⟩,⟨(R Z1579 u63 63),(R Z6256 u28 28),(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R Z2607 u116 116),(R Z4350 u91 91)⟩,⟨⟨Z754,Z5545,Z754,Z754⟩,⟨Z1876,Z6600,Z1876,Z1876⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z4776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4810 u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z810 u72 72),Z5606,(R Z810 u72 72),(R Z810 u72 72)⟩,⟨(R u104 Z1951 104),Z6751,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R Z298 u69 69),Z4989,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1049,Z5817,Z1049,Z1049⟩,⟨Z2188,(R (R Z7276 u99 99) u116 116),Z2188,Z2188⟩,Z3388⟩,⟨⟨Z492,Z5300,Z492,Z492⟩,⟨Z1322,Z6056,Z1322,Z1322⟩,(R (R Z2427 u43 43) u63 63),Z3999⟩,⟨⟨(R Z651 u69 69),(R (R (R Z5430 u63 63) u91 91) u127 127),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u88 Z1650 88),Z6350,(R u88 Z1650 88),(R u88 Z1650 88)⟩,Z2668,Z4570⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4865,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z864,(R Z5643 u117 117),Z864,Z864⟩,⟨(R u7 Z1992 7),Z6855,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z3118 u116 116)⟩,⟨⟨(R u7 Z339 7),(R (R Z5041 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u88 Z1105 88),Z5844,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R (R Z2266 u36 36) u43 43),(R (R Z7451 u28 28) u116 116),(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,Z3470⟩,⟨⟨Z550,(R (R Z5323 u91 91) u117 117),Z550,Z550⟩,⟨(R u84 Z1435 84),(R Z6130 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u104 Z2485 104),Z4114⟩,⟨⟨Z693,(R Z5483 u91 91),Z693,Z693⟩,⟨(R Z1735 u36 36),(R Z6424 u99 99),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R Z2821 u117 117),Z4674⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4895,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z905 84),Z5740,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u104 (R u100 Z2068 100) 104),(R Z6899 u116 116),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨Z446,Z5198,Z446,Z446⟩,⟨(R u71 Z1169 71),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z2285 100),(R Z7594 u28 28),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3610⟩,⟨⟨Z581,(R Z5378 u117 117),Z581,Z581⟩,⟨(R Z1495 u94 94),Z6200,(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u121 Z2542 121),Z4290⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5502 u63 63) u91 91) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1763,(R (R Z6544 u28 28) u99 99),Z1763,Z1763⟩,(R (R (R (R (R Z2904 u24 24) u40 40) u54 54) u64 64) u184 184),(R (R Z4730 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4946,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u88 (R u84 Z997 84) 88),Z5772,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u121 Z2126 121),(R Z7080 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3351⟩,⟨⟨Z476,(R (R Z5246 u63 63) u127 127),Z476,Z476⟩,⟨(R u57 Z1242 57),(R Z5990 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2346,(R Z7738 u28 28),Z2346,Z2346⟩,Z3752⟩,⟨⟨Z618,Z5403,Z618,Z618⟩,⟨(R (R Z1602 u91 91) u127 127),Z6272,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,(R Z2612 u116 116),(R (R (R Z4367 u63 63) u91 91) u127 127)⟩,⟨⟨Z771,Z5561,Z771,Z771⟩,⟨Z1888,(R Z6644 u99 99),Z1888,Z1888⟩,(R u121 Z2952 121),Z4782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4824,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),(R (R Z5616 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1957,(R Z6769 u28 28),Z1957,Z1957⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z315 7),Z5013,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1070 u69 69),(R (R Z5827 u63 63) u127 127),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u107 (R Z2237 u99 99) 107),(R Z7310 u28 28),(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,Z3417⟩,⟨⟨Z514,(R (R Z5306 u63 63) u127 127),Z514,Z514⟩,⟨Z1338,(R Z6076 u99 99),Z1338,Z1338⟩,(R u107 Z2432 107),Z4026⟩,⟨⟨Z657,(R Z5454 u91 91),Z657,Z657⟩,⟨(R u1 Z1663 1),Z6368,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2690 u20 20) u36 36),Z4583⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4882 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z882,(R Z5648 u117 117),Z882,Z882⟩,⟨(R u7 Z1997 7),Z6885,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z3123 u116 116)⟩,⟨⟨(R u1 Z396 1),Z5045,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1129,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1129,Z1129⟩,⟨(R u107 Z2271 107),(R Z7484 u116 116),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3495⟩,⟨⟨Z557,(R (R Z5339 u63 63) u127 127),Z557,Z557⟩,⟨Z1439,Z6148,Z1439,Z1439⟩,Z2490,Z4190⟩,⟨⟨(R Z702 u94 94),(R Z5489 u91 91),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u100 Z1741 100),Z6448,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R Z2850 u63 63),(R (R Z4690 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4899 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z910,Z5745,Z910,Z910⟩,⟨Z2083,Z6937,Z2083,Z2083⟩,(R u126 Z3304 126)⟩,⟨⟨Z456,Z5205,Z456,Z456⟩,⟨(R u71 Z1175 71),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2295,(R Z7612 u99 99),Z2295,Z2295⟩,Z3635⟩,⟨⟨Z591,Z5390,Z591,Z591⟩,⟨Z1499,Z6210,Z1499,Z1499⟩,Z2560,Z4307⟩,⟨⟨(R u71 Z739 71),(R Z5506 u91 91),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1790 u36 36) u43 43),(R (R Z6562 u28 28) u116 116),(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,(R u104 (R u88 Z2920 88) 104),Z4745⟩⟩,⟨⟨⟨Z259,(R (R Z4951 u63 63) u127 127),Z259,Z259⟩,⟨(R u88 (R u84 Z1002 84) 88),Z5776,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2151,(R Z7192 u28 28),Z2151,Z2151⟩,Z3357⟩,⟨⟨Z480,Z5270,Z480,Z480⟩,⟨(R u57 Z1254 57),(R Z6004 u99 99),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u126 Z2382 126),(R (R Z7757 u28 28) u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3794⟩,⟨⟨Z625,Z5409,Z625,Z625⟩,⟨Z1606,Z6296,Z1606,Z1606⟩,Z2620,Z4431⟩,⟨⟨Z779,Z5566,Z779,Z779⟩,⟨Z1902,(R Z6668 u116 116),Z1902,Z1902⟩,(R u121 Z2956 121),Z4793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4800 u91 91),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z796,(R (R Z5576 u63 63) u127 127),Z796,Z796⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z6712 u116 116),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R u121 Z2961 121)⟩,⟨⟨Z290,(R Z4961 u91 91),Z290,Z290⟩,⟨(R (R u84 Z1020 84) u116 116),Z5781,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2171,Z7223,Z2171,Z2171⟩,Z3376⟩,⟨⟨Z485,(R (R Z5276 u63 63) u127 127),Z485,Z485⟩,⟨(R u121 Z1280 121),Z6030,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2391 126),(R Z7776 u99 99),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3866⟩,⟨⟨Z635,Z5415,Z635,Z635⟩,⟨(R (R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64) u160 160),Z6314,(R (R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64) u160 160)⟩,(R (R Z2660 u99 99) u116 116),Z4542⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4837 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z847 65),Z5633,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 Z1965 104),Z6814,(R u104 Z1965 104),(R u104 Z1965 104)⟩,Z3079⟩,⟨⟨(R u71 Z329 71),(R (R Z5020 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1076,Z5835,Z1076,Z1076⟩,⟨Z2242,(R Z7421 u116 116),Z2242,Z2242⟩,Z3427⟩,⟨⟨(R u107 Z523 107),(R (R Z5312 u63 63) u127 127),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1359,Z6104,Z1359,Z1359⟩,Z2454,Z4043⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5467 u91 91),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1695 65),(R Z6396 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),Z4643⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4888 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z894 84),Z5714,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u71 Z2019 71),(R Z6891 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u65 Z422 65),(R (R Z5050 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1148 7),Z5854,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 (R u100 Z2276 100) 107),Z7538,(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,Z3505⟩,⟨⟨Z574,Z5370,Z574,Z574⟩,⟨Z1461,Z6176,Z1461,Z1461⟩,Z2507,Z4234⟩,⟨⟨(R u7 Z710 7),(R Z5494 u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1750 100),Z6472,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R (R Z2875 u117 117) u127 127),(R (R Z4707 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4921,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z940 u20 20),(R (R Z5752 u63 63) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7038,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3319⟩,⟨⟨Z462,(R Z5214 u91 91),Z462,Z462⟩,⟨(R u88 Z1217 88),Z5964,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7652,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3647⟩,⟨⟨Z598,(R (R Z5396 u63 63) u127 127),Z598,Z598⟩,⟨Z1574,Z6240,Z1574,Z1574⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z4327 u91 91)⟩,⟨⟨(R u71 Z748 71),(R Z5538 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6580,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,(R u57 Z2945 57),Z4768⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4807 u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z806 u72 72),(R (R (R Z5583 u63 63) u117 117) u127 127),(R Z806 u72 72),(R Z806 u72 72)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R Z6738 u28 28),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z4975 u117 117),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1044,Z5786,Z1044,Z1044⟩,⟨Z2185,(R Z7253 u28 28),Z2185,Z2185⟩,Z3384⟩,⟨⟨Z489,(R Z5294 u117 117),Z489,Z489⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6044,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2403,(R Z7842 u116 116),Z2403,Z2403⟩,Z3983⟩,⟨⟨(R Z647 u69 69),(R Z5426 u91 91),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u88 Z1640 88),Z6328,(R u88 Z1640 88),(R u88 Z1640 88)⟩,(R (R Z2664 u99 99) u116 116),Z4561⟩⟩,⟨⟨⟨Z35,Z4861,Z35,Z35⟩,⟨(R u65 Z854 65),(R Z5639 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1975,(R (R Z6841 u28 28) u99 99),Z1975,Z1975⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u72 72),Z5036,(R (R u71 (R Z333 u69 69) 71) u72 72),(R (R u71 (R Z333 u69 69) 71) u72 72)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5839 u117 117),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2261,(R (R Z7446 u28 28) u99 99),Z2261,Z2261⟩,Z3445⟩,⟨⟨Z546,(R Z5320 u91 91),Z546,Z546⟩,⟨(R u84 Z1431 84),Z6116,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z4058⟩,⟨⟨Z683,(R Z5471 u91 91),Z683,Z683⟩,⟨Z1712,(R Z6412 u28 28),Z1712,Z1712⟩,(R u126 Z2815 126),(R (R Z4669 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4892,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z902 84),Z5736,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6895,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u65 Z431 65),(R (R Z5055 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u88 (R u71 Z1163 71) 88),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨Z2281,(R (R Z7590 u28 28) u99 99),Z2281,Z2281⟩,Z3522⟩,⟨⟨Z578,Z5375,Z578,Z578⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6194 u28 28),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R u57 Z2524 57),Z4263⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5498 u63 63) u91 91) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1754 100),(R Z6534 u28 28),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R Z4719 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R (R Z4936 u63 63) u127 127),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z947 84),Z5769,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7072 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3325⟩,⟨⟨Z470,(R Z5220 u91 91),Z470,Z470⟩,⟨(R u88 (R Z1232 u72 72) 88),Z5978,(R u88 (R Z1232 u72 72) 88),(R u88 (R Z1232 u72 72) 88)⟩,⟨Z2342,(R (R Z7734 u28 28) u99 99),Z2342,Z2342⟩,Z3725⟩,⟨⟨Z606,Z5400,Z606,Z606⟩,⟨Z1582,Z6260,Z1582,Z1582⟩,(R Z2608 u116 116),(R Z4358 u91 91)⟩,⟨⟨Z758,Z5546,Z758,Z758⟩,⟨Z1877,Z6620,Z1877,Z1877⟩,(R u121 Z2949 121),Z4778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4811 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,Z5611,Z811,Z811⟩,⟨(R u104 Z1952 104),(R Z6754 u28 28),(R u104 Z1952 104),(R u104 Z1952 104)⟩,Z3018⟩,⟨⟨(R u7 Z304 7),(R (R Z4990 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1051,Z5821,Z1051,Z1051⟩,⟨(R u107 Z2221 107),(R Z7277 u99 99),(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3412⟩,⟨⟨Z493,Z5301,Z493,Z493⟩,⟨Z1328,(R Z6064 u28 28),Z1328,Z1328⟩,(R u107 Z2428 107),Z4006⟩,⟨⟨Z652,(R Z5437 u91 91),Z652,Z652⟩,⟨(R u88 Z1652 88),Z6352,(R u88 Z1652 88),(R u88 Z1652 88)⟩,Z2671,Z4578⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4866,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z869,Z5644,Z869,Z869⟩,⟨(R u7 Z1993 7),(R Z6865 u99 99),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z3119 u116 116)⟩,⟨⟨Z387,Z5042,Z387,Z387⟩,⟨(R u88 Z1114 88),(R (R Z5846 u63 63) u127 127),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R (R Z2267 u36 36) u43 43),(R Z7459 u116 116),(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,Z3471⟩,⟨⟨Z551,(R Z5324 u91 91),Z551,Z551⟩,⟨Z1436,(R Z6132 u28 28),Z1436,Z1436⟩,Z2487,Z4115⟩,⟨⟨Z696,(R Z5485 u91 91),Z696,Z696⟩,⟨(R Z1736 u36 36),Z6428,(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2825,Z4682⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4896,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z906 84),Z5741,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u104 Z2070 104),Z6900,(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R u126 Z3301 126)⟩,⟨⟨Z450,Z5200,Z450,Z450⟩,⟨(R u71 Z1171 71),(R (R Z5867 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u100 Z2286 100),(R (R Z7595 u28 28) u116 116),(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3613⟩,⟨⟨Z583,Z5379,Z583,Z583⟩,⟨(R Z1496 u94 94),Z6204,(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u121 Z2547 121),Z4294⟩,⟨⟨(R u7 Z725 7),(R (R Z5503 u91 91) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1787 u36 36) u43 43),(R Z6548 u28 28),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,(R u104 Z2907 104),(R (R Z4731 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4947,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z998 84),(R (R Z5773 u63 63) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u121 Z2128 121),(R Z7097 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3352⟩,⟨⟨Z477,Z5265,Z477,Z477⟩,⟨(R u57 Z1244 57),(R Z5992 u28 28),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2347,(R (R Z7739 u28 28) u116 116),Z2347,Z2347⟩,Z3754⟩,⟨⟨Z620,Z5405,Z620,Z620⟩,⟨(R Z1603 u127 127),Z6284,(R Z1603 u127 127),(R Z1603 u127 127)⟩,Z2613,Z4414⟩,⟨⟨Z774,(R Z5562 u117 117),Z774,Z774⟩,⟨Z1893,(R (R Z6648 u99 99) u116 116),Z1893,Z1893⟩,(R u121 Z2953 121),(R (R Z4783 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4825 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z825 1),(R Z5628 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1959,(R Z6783 u28 28),Z1959,Z1959⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z316 7),Z5015,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z5828 u117 117),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u107 Z2238 107),(R Z7322 u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3420⟩,⟨⟨(R Z515 u43 43),(R Z5307 u117 117),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1339 u94 94),Z6080,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u107 Z2434 107),Z4030⟩,⟨⟨Z663,(R Z5461 u91 91),Z663,Z663⟩,⟨(R u1 Z1666 1),(R Z6376 u99 99),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2732,(R (R Z4585 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4883,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z885 u20 20),(R (R (R Z5649 u63 63) u117 117) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6886,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u1 Z398 1),(R (R Z5046 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1141 7),Z5850,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2272 107),(R Z7488 u116 116),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3498⟩,⟨⟨Z559,(R (R Z5351 u63 63) u127 127),Z559,Z559⟩,⟨(R u84 Z1440 84),Z6160,(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R u104 Z2495 104),Z4191⟩,⟨⟨(R Z703 u94 94),(R (R Z5490 u91 91) u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1743,(R Z6456 u28 28),Z1743,Z1743⟩,Z2857,(R (R Z4691 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4900 u63 63) u117 117) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z915,(R (R Z5746 u63 63) u127 127),Z915,Z915⟩,⟨(R u57 Z2089 57),(R Z6961 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3306 126)⟩,⟨⟨Z457,Z5206,Z457,Z457⟩,⟨(R u88 (R u84 Z1209 84) 88),(R (R Z5872 u63 63) u127 127),(R u88 (R u84 Z1209 84) 88),(R u88 (R u84 Z1209 84) 88)⟩,⟨Z2308,(R Z7621 u116 116),Z2308,Z2308⟩,Z3641⟩,⟨⟨Z594,Z5391,Z594,Z594⟩,⟨Z1553,Z6212,Z1553,Z1553⟩,Z2564,(R (R Z4310 u63 63) u127 127)⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5507 u63 63) u91 91) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1791 u43 43),(R Z6566 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u104 (R u88 Z2924 88) 104),Z4746⟩⟩,⟨⟨⟨Z267,(R Z4952 u91 91),Z267,Z267⟩,⟨(R u88 (R u84 Z1007 84) 88),Z5777,(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7198,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3359⟩,⟨⟨Z481,Z5272,Z481,Z481⟩,⟨(R u121 Z1268 121),Z6008,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u126 Z2384 126),(R Z7758 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3800⟩,⟨⟨Z628,Z5410,Z628,Z628⟩,⟨(R (R (R (R Z1627 u24 24) u28 28) u30 30) u160 160),Z6298,(R (R (R (R Z1627 u24 24) u28 28) u30 30) u160 160),(R (R (R (R Z1627 u24 24) u28 28) u30 30) u160 160)⟩,Z2623,Z4463⟩,⟨⟨Z780,Z5567,Z780,Z780⟩,⟨(R Z1919 u69 69),Z6672,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u121 Z2957 121),Z4794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4803 u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z797,(R Z5577 u117 117),Z797,Z797⟩,⟨Z1924,Z6713,Z1924,Z1924⟩,(R u121 Z2962 121)⟩,⟨⟨Z291,(R (R Z4962 u91 91) u117 117),Z291,Z291⟩,⟨Z1023,(R (R Z5782 u63 63) u127 127),Z1023,Z1023⟩,⟨Z2177,(R Z7248 u28 28),Z2177,Z2177⟩,Z3378⟩,⟨⟨Z486,Z5289,Z486,Z486⟩,⟨Z1288,Z6032,Z1288,Z1288⟩,⟨(R u126 Z2393 126),(R Z7796 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3868⟩,⟨⟨Z637,(R (R Z5416 u63 63) u127 127),Z637,Z637⟩,⟨(R u88 Z1637 88),Z6316,(R u88 Z1637 88),(R u88 Z1637 88)⟩,(R Z2661 u116 116),Z4546⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4857,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z849 65),Z5635,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 Z1966 104),(R Z6819 u28 28),(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z330 71),Z5030,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1082,(R (R Z5836 u63 63) u127 127),Z1082,Z1082⟩,⟨Z2254,(R Z7424 u28 28),Z2254,Z2254⟩,Z3428⟩,⟨⟨(R u107 Z526 107),(R Z5314 u91 91),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R Z1363 u28 28) u155 155),Z6108,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,Z2461,(R (R Z4045 u63 63) u127 127)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5468 u91 91),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1703 65),Z6400,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 Z2809 126),(R (R Z4646 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4889,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z897,Z5715,Z897,Z897⟩,⟨(R u71 Z2023 71),Z6892,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u65 Z424 65),(R Z5051 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1149 7),Z5855,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 (R u100 Z2277 100) 107),(R Z7568 u28 28),(R u107 (R u100 Z2277 100) 107),(R u107 (R u100 Z2277 100) 107)⟩,Z3506⟩,⟨⟨Z575,Z5371,Z575,Z575⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6182,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R u57 Z2509 57),(R Z4239 u117 117)⟩,⟨⟨(R u7 Z713 7),(R (R Z5495 u91 91) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1751 100),Z6484,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R Z2876 u127 127),(R Z4710 u117 117)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4922 u91 91),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z941 u20 20),Z5762,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u121 Z2115 121),(R Z7043 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3321⟩,⟨⟨Z464,(R Z5215 u91 91),Z464,Z464⟩,⟨(R u88 (R u84 Z1219 84) 88),Z5968,(R u88 (R u84 Z1219 84) 88),(R u88 (R u84 Z1219 84) 88)⟩,⟨Z2325,(R Z7653 u99 99),Z2325,Z2325⟩,Z3649⟩,⟨⟨Z599,Z5397,Z599,Z599⟩,⟨(R Z1577 u63 63),Z6244,(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z4330 u91 91)⟩,⟨⟨(R u71 Z749 71),Z5540,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R u100 (R Z1868 u99 99) 100) u116 116),Z6592,(R (R u100 (R Z1868 u99 99) 100) u116 116),(R (R u100 (R Z1868 u99 99) 100) u116 116)⟩,(R u57 Z2946 57),Z4771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4808 u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z808 u72 72),(R (R Z5585 u63 63) u127 127),(R Z808 u72 72),(R Z808 u72 72)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6744,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z4978 u63 63) u127 127),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1046,(R (R Z5787 u63 63) u127 127),Z1046,Z1046⟩,⟨Z2186,(R (R Z7255 u28 28) u116 116),Z2186,Z2186⟩,Z3385⟩,⟨⟨Z490,(R (R Z5297 u63 63) u127 127),Z490,Z490⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6048,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,Z2405,Z3986⟩,⟨⟨(R Z649 u69 69),(R (R Z5427 u91 91) u117 117),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u88 Z1641 88),Z6340,(R u88 Z1641 88),(R u88 Z1641 88)⟩,(R Z2665 u99 99),Z4563⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4862,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z856 65),Z5640,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1977,(R Z6844 u28 28),Z1977,Z1977⟩,Z3104⟩,⟨⟨(R u7 Z335 7),Z5039,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R (R Z1102 u24 24) u30 30) u54 54) u150 150),Z5840,(R (R (R (R Z1102 u24 24) u30 30) u54 54) u150 150),(R (R (R (R Z1102 u24 24) u30 30) u54 54) u150 150)⟩,⟨(R (R Z2263 u36 36) u43 43),(R Z7447 u28 28),(R (R Z2263 u36 36) u43 43),(R (R Z2263 u36 36) u43 43)⟩,Z3446⟩,⟨⟨Z547,(R Z5321 u91 91),Z547,Z547⟩,⟨Z1432,Z6120,Z1432,Z1432⟩,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z4071⟩,⟨⟨Z689,(R (R (R Z5472 u63 63) u91 91) u127 127),Z689,Z689⟩,⟨Z1729,Z6416,Z1729,Z1729⟩,(R u126 Z2816 126),(R (R Z4670 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4893 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z903 84),(R (R Z5737 u63 63) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6897,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,(R u126 Z3205 126)⟩,⟨⟨Z436,(R (R Z5056 u63 63) u127 127),Z436,Z436⟩,⟨(R u88 (R u71 Z1165 71) 88),(R (R Z5861 u63 63) u127 127),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨(R u100 Z2282 100),(R Z7591 u28 28),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3524⟩,⟨⟨Z579,Z5376,Z579,Z579⟩,⟨Z1487,(R Z6196 u28 28),Z1487,Z1487⟩,(R u121 Z2535 121),Z4274⟩,⟨⟨(R u7 Z720 7),(R (R Z5499 u91 91) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1757,(R Z6536 u28 28),Z1757,Z1757⟩,(R (R (R (R Z2900 u24 24) u54 54) u64 64) u184 184),Z4722⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R Z4937 u91 91),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z950 84),(R Z5770 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7073,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3326⟩,⟨⟨Z472,(R (R (R Z5221 u63 63) u91 91) u127 127),Z472,Z472⟩,⟨Z1235,Z5980,Z1235,Z1235⟩,⟨Z2344,(R Z7735 u28 28),Z2344,Z2344⟩,Z3727⟩,⟨⟨Z609,Z5401,Z609,Z609⟩,⟨(R Z1600 u91 91),Z6264,(R Z1600 u91 91),(R Z1600 u91 91)⟩,(R Z2610 u116 116),(R Z4362 u91 91)⟩,⟨⟨Z768,Z5548,Z768,Z768⟩,⟨Z1879,(R Z6632 u99 99),Z1879,Z1879⟩,(R u121 Z2950 121),(R Z4780 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4812 u63 63) u91 91) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z814 1),Z5612,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 Z1953 104),Z6760,(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z305 7),Z5006,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1054,(R (R Z5822 u63 63) u127 127),Z1054,Z1054⟩,⟨(R u107 Z2222 107),(R Z7288 u116 116),(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3413⟩,⟨⟨Z496,(R (R Z5302 u63 63) u127 127),Z496,Z496⟩,⟨(R Z1336 u94 94),Z6068,(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2429,Z4010⟩,⟨⟨Z653,(R Z5440 u91 91),Z653,Z653⟩,⟨(R Z1655 u94 94),Z6356,(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2677,Z4579⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4867 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z873,(R (R Z5646 u63 63) u127 127),Z873,Z873⟩,⟨(R u7 Z1995 7),Z6880,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3120⟩,⟨⟨(R u1 Z389 1),(R Z5043 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u88 Z1118 88),(R Z5847 u117 117),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R u107 Z2269 107),(R Z7470 u99 99),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3472⟩,⟨⟨Z553,(R Z5325 u91 91),Z553,Z553⟩,⟨(R u84 Z1437 84),Z6134,(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R u104 Z2488 104),(R (R Z4118 u63 63) u127 127)⟩,⟨⟨(R Z699 u94 94),(R (R (R Z5487 u63 63) u91 91) u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u100 Z1739 100),Z6440,(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2826,Z4686⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4897 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z908,(R (R Z5742 u63 63) u127 127),Z908,Z908⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6923,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,(R u126 Z3302 126)⟩,⟨⟨Z452,Z5201,Z452,Z452⟩,⟨(R u71 Z1172 71),(R (R Z5868 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2287,(R Z7596 u28 28),Z2287,Z2287⟩,Z3632⟩,⟨⟨Z584,Z5380,Z584,Z584⟩,⟨(R Z1497 u94 94),(R Z6206 u99 99),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u121 Z2548 121),Z4302⟩,⟨⟨(R u71 Z733 71),(R (R Z5504 u91 91) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1788 u36 36),(R Z6554 u28 28),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u104 Z2912 104),Z4734⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4949,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z999 84),Z5774,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2136,(R Z7128 u28 28),Z2136,Z2136⟩,Z3353⟩,⟨⟨Z478,Z5266,Z478,Z478⟩,⟨(R u57 Z1245 57),Z5994,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u126 Z2377 126),(R Z7740 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3756⟩,⟨⟨Z621,Z5406,Z621,Z621⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z6288 u116 116),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,Z2614,(R (R Z4418 u63 63) u127 127)⟩,⟨⟨Z777,Z5564,Z777,Z777⟩,⟨Z1894,(R Z6652 u99 99),Z1894,Z1894⟩,(R u121 Z2954 121),Z4788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4832,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z827 1),Z5630,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u104 Z1961 104),Z6789,(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u7 Z317 7),Z5016,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R Z5831 u63 63) u127 127),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u107 (R Z2239 u99 99) 107),(R Z7401 u28 28),(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,Z3422⟩,⟨⟨(R Z517 u43 43),(R Z5308 u117 117),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1340 u94 94),Z6092,(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R u107 Z2438 107),(R Z4034 u117 117)⟩,⟨⟨(R (R Z673 u30 30) u142 142),(R Z5462 u91 91),(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨(R u1 Z1672 1),Z6380,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2735,(R (R Z4586 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4884,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z887 u20 20),(R (R Z5652 u63 63) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6887,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u65 Z415 65),(R Z5047 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1143 7),(R (R Z5851 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 (R u100 Z2273 100) 107),(R Z7491 u28 28),(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,Z3500⟩,⟨⟨Z561,Z5366,Z561,Z561⟩,⟨(R Z1443 u91 91),Z6168,(R Z1443 u91 91),(R Z1443 u91 91)⟩,(R u104 Z2498 104),Z4214⟩,⟨⟨(R Z704 u94 94),(R Z5491 u91 91),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1744,Z6460,Z1744,Z1744⟩,Z2858,Z4698⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4901,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z917,(R Z5748 u117 117),Z917,Z917⟩,⟨(R u57 Z2091 57),(R Z6992 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R Z3315 u127 127)⟩,⟨⟨Z459,(R (R Z5207 u63 63) u127 127),Z459,Z459⟩,⟨(R u88 Z1212 88),Z5956,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2310,Z7622,Z2310,Z2310⟩,Z3642⟩,⟨⟨Z595,Z5392,Z595,Z595⟩,⟨Z1554,Z6224,Z1554,Z1554⟩,Z2576,(R (R Z4311 u63 63) u127 127)⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5508 u63 63) u91 91) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z6568 u28 28),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,(R u57 Z2939 57),Z4748⟩⟩,⟨⟨⟨Z268,(R Z4955 u91 91),Z268,Z268⟩,⟨(R u88 (R u84 Z1008 84) 88),(R (R Z5778 u63 63) u127 127),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7205 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3372⟩,⟨⟨Z482,(R Z5273 u117 117),Z482,Z482⟩,⟨(R u121 Z1270 121),Z6020,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2386 126),(R Z7765 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3823⟩,⟨⟨Z629,(R (R Z5411 u63 63) u127 127),Z629,Z629⟩,⟨(R (R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64) u160 160),Z6300,(R (R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64) u160 160)⟩,Z2632,(R (R Z4466 u63 63) u127 127)⟩,⟨⟨Z785,Z5569,Z785,Z785⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z6704 u116 116),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R u121 Z2958 121),(R Z4795 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4805 u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z800,(R (R Z5580 u63 63) u127 127),Z800,Z800⟩,⟨Z1931,Z6731,Z1931,Z1931⟩,(R u121 Z2963 121)⟩,⟨⟨Z293,(R Z4963 u91 91),Z293,Z293⟩,⟨Z1025,(R Z5783 u117 117),Z1025,Z1025⟩,⟨Z2180,(R Z7249 u28 28),Z2180,Z2180⟩,Z3380⟩,⟨⟨Z487,(R (R Z5291 u63 63) u127 127),Z487,Z487⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6036,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u126 Z2394 126),(R (R Z7821 u99 99) u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3974⟩,⟨⟨Z644,(R (R Z5417 u63 63) u127 127),Z644,Z644⟩,⟨Z1638,Z6320,Z1638,Z1638⟩,(R (R Z2662 u99 99) u116 116),(R (R Z4550 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4858 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z851 65),Z5636,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1968,(R Z6839 u28 28),Z1968,Z1968⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z331 71),Z5033,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R (R Z1098 u24 24) u30 30) u54 54) u150 150),(R (R Z5837 u63 63) u127 127),(R (R (R (R Z1098 u24 24) u30 30) u54 54) u150 150),(R (R (R (R Z1098 u24 24) u30 30) u54 54) u150 150)⟩,⟨Z2255,(R Z7444 u28 28),Z2255,Z2255⟩,Z3441⟩,⟨⟨(R u107 Z532 107),(R Z5316 u91 91),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R Z1364 u28 28) u155 155),Z6110,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R Z4046 u63 63) u127 127)⟩,⟨⟨Z679,(R (R Z5469 u91 91) u117 117),Z679,Z679⟩,⟨(R u65 Z1704 65),Z6404,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 Z2812 126),(R (R Z4647 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4890 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z899,(R (R Z5716 u63 63) u127 127),Z899,Z899⟩,⟨(R u104 (R u100 Z2057 100) 104),Z6893,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u65 Z427 65),(R Z5052 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R (R Z5856 u63 63) u127 127),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨(R u107 Z2278 107),(R Z7588 u28 28),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3519⟩,⟨⟨Z576,(R (R Z5372 u63 63) u127 127),Z576,Z576⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6184,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R u57 Z2512 57),Z4246⟩,⟨⟨(R u7 Z714 7),(R Z5496 u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1752 100),(R Z6488 u116 116),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R (R Z2877 u117 117) u127 127),(R Z4714 u117 117)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4927,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z942 u20 20),(R (R Z5767 u63 63) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u121 Z2117 121),Z7049,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3322⟩,⟨⟨Z467,(R (R Z5218 u91 91) u117 117),Z467,Z467⟩,⟨(R u88 (R u84 Z1221 84) 88),Z5972,(R u88 (R u84 Z1221 84) 88),(R u88 (R u84 Z1221 84) 88)⟩,⟨Z2334,Z7659,Z2334,Z2334⟩,Z3651⟩,⟨⟨Z603,Z5398,Z603,Z603⟩,⟨(R Z1578 u63 63),Z6248,(R Z1578 u63 63),(R Z1578 u63 63)⟩,Z2605,(R Z4346 u91 91)⟩,⟨⟨(R u71 Z751 71),(R (R Z5541 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1871,(R Z6596 u116 116),Z1871,Z1871⟩,(R u57 Z2947 57),Z4774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4809 u91 91) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z809 u72 72),(R (R Z5586 u63 63) u127 127),(R Z809 u72 72),(R Z809 u72 72)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6749,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4985,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1047,(R (R Z5788 u63 63) u127 127),Z1047,Z1047⟩,⟨Z2187,(R Z7274 u99 99),Z2187,Z2187⟩,Z3386⟩,⟨⟨Z491,(R Z5299 u117 117),Z491,Z491⟩,⟨Z1316,Z6052,Z1316,Z1316⟩,(R Z2423 u43 43),(R Z3990 u91 91)⟩,⟨⟨(R Z650 u69 69),(R Z5428 u91 91),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u88 Z1649 88),Z6348,(R u88 Z1649 88),(R u88 Z1649 88)⟩,Z2667,Z4566⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4863,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z859,(R (R Z5642 u63 63) u127 127),Z859,Z859⟩,⟨(R u7 Z1990 7),(R (R Z6846 u28 28) u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3116⟩,⟨⟨(R u7 Z336 7),Z5040,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u88 Z1103 88),(R (R Z5842 u63 63) u127 127),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R (R Z2264 u36 36) u43 43),(R Z7449 u28 28),(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,Z3469⟩,⟨⟨Z548,(R Z5322 u91 91),Z548,Z548⟩,⟨(R u84 Z1434 84),Z6124,(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R u104 Z2482 104),Z4082⟩,⟨⟨Z691,(R Z5482 u91 91),Z691,Z691⟩,⟨(R Z1734 u36 36),Z6420,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u126 Z2818 126),(R (R Z4671 u63 63) u127 127)⟩⟩,⟨⟨⟨Z88,(R Z4894 u117 117),Z88,Z88⟩,⟨(R u84 Z904 84),Z5738,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u104 (R u100 Z2067 100) 104),Z6898,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,(R u126 Z3207 126)⟩,⟨⟨Z440,(R Z5193 u91 91),Z440,Z440⟩,⟨(R u71 Z1167 71),(R (R Z5862 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z2283 100),(R Z7593 u28 28),(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3609⟩,⟨⟨Z580,Z5377,Z580,Z580⟩,⟨Z1490,Z6198,Z1490,Z1490⟩,(R u121 Z2541 121),Z4286⟩,⟨⟨(R u7 Z722 7),(R Z5500 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1758,(R (R Z6542 u28 28) u99 99),Z1758,Z1758⟩,(R (R (R (R (R Z2902 u24 24) u40 40) u54 54) u64 64) u184 184),(R (R Z4726 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4944,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z969 u91 91),Z5771,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7078,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3327⟩,⟨⟨Z473,(R Z5243 u117 117),Z473,Z473⟩,⟨(R u57 Z1239 57),Z5984,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2345,(R Z7737 u28 28),Z2345,Z2345⟩,Z3729⟩,⟨⟨Z615,(R (R Z5402 u63 63) u127 127),Z615,Z615⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z6268 u99 99),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,Z2611,(R (R (R Z4366 u63 63) u91 91) u127 127)⟩,⟨⟨Z770,(R (R Z5550 u63 63) u127 127),Z770,Z770⟩,⟨Z1885,(R Z6640 u99 99),Z1885,Z1885⟩,(R u121 Z2951 121),Z4781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z817 1),Z5614,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 Z1954 104),(R Z6762 u116 116),(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z306 7),Z5009,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1060,Z5823,Z1060,Z1060⟩,⟨(R u107 (R Z2236 u99 99) 107),Z7298,(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,Z3415⟩,⟨⟨Z499,Z5305,Z499,Z499⟩,⟨(R Z1337 u94 94),Z6072,(R Z1337 u94 94),(R Z1337 u94 94)⟩,Z2431,Z4022⟩,⟨⟨Z654,(R (R (R Z5442 u63 63) u91 91) u127 127),Z654,Z654⟩,⟨Z1659,(R Z6364 u28 28),Z1659,Z1659⟩,(R (R Z2689 u20 20) u36 36),Z4582⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4879 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z881,(R Z5647 u117 117),Z881,Z881⟩,⟨(R u7 Z1996 7),Z6884,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z3121 u116 116)⟩,⟨⟨(R u1 Z392 1),Z5044,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1127 u94 94),(R Z5848 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u107 (R u100 Z2270 100) 107),(R (R Z7472 u99 99) u116 116),(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,Z3489⟩,⟨⟨Z555,(R (R (R Z5326 u63 63) u91 91) u127 127),Z555,Z555⟩,⟨(R u84 Z1438 84),Z6136,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u104 Z2489 104),(R (R Z4119 u63 63) u127 127)⟩,⟨⟨(R Z701 u94 94),(R Z5488 u91 91),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u100 Z1740 100),(R Z6444 u116 116),(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2829,(R (R Z4689 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4898 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z909,Z5744,Z909,Z909⟩,⟨(R u104 (R Z2080 u72 72) 104),(R Z6936 u28 28),(R u104 (R Z2080 u72 72) 104),(R u104 (R Z2080 u72 72) 104)⟩,(R u126 Z3303 126)⟩,⟨⟨Z453,Z5202,Z453,Z453⟩,⟨(R u71 Z1174 71),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u100 Z2288 100),Z7604,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3633⟩,⟨⟨Z585,(R (R Z5381 u63 63) u127 127),Z585,Z585⟩,⟨(R Z1498 u94 94),(R Z6208 u99 99),(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R Z2556 u117 117),Z4306⟩,⟨⟨(R u71 Z736 71),(R (R (R (R Z5505 u63 63) u91 91) u117 117) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1789 u36 36) u43 43),(R Z6560 u28 28),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,(R u104 (R u88 Z2914 88) 104),Z4743⟩⟩,⟨⟨⟨Z247,Z4950,Z247,Z247⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z5775 u117 117),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2140,(R Z7133 u28 28),Z2140,Z2140⟩,Z3355⟩,⟨⟨Z479,(R (R Z5267 u63 63) u127 127),Z479,Z479⟩,⟨(R u57 Z1248 57),Z5996,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2380 126),(R (R Z7753 u28 28) u99 99),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3793⟩,⟨⟨Z623,(R (R Z5407 u63 63) u127 127),Z623,Z623⟩,⟨(R (R Z1605 u91 91) u127 127),Z6292,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,Z2619,(R (R Z4419 u63 63) u127 127)⟩,⟨⟨Z778,(R (R Z5565 u63 63) u127 127),Z778,Z778⟩,⟨Z1897,Z6664,Z1897,Z1897⟩,(R u121 Z2955 121),Z4791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4835,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z843 65),(R (R Z5631 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 Z1962 104),(R Z6796 u28 28),(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u71 Z327 71),Z5018,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5833 u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u107 (R Z2240 u99 99) 107),(R Z7413 u28 28),(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,Z3424⟩,⟨⟨(R Z518 u43 43),(R (R (R Z5309 u63 63) u117 117) u127 127),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1352,Z6100,Z1352,Z1352⟩,(R u107 Z2440 107),Z4038⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z5463 u63 63) u91 91) u127 127),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1692 65),Z6392,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z4587 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4886,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z891 84),Z5710,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6888,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u65 Z418 65),Z5048,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1145 7),(R (R Z5852 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2274 107),(R Z7502 u28 28),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3501⟩,⟨⟨Z564,Z5367,Z564,Z564⟩,⟨Z1447,Z6172,Z1447,Z1447⟩,(R u104 Z2500 104),Z4226⟩,⟨⟨Z705,(R Z5492 u91 91),Z705,Z705⟩,⟨Z1746,Z6464,Z1746,Z1746⟩,(R (R Z2872 u117 117) u127 127),Z4702⟩⟩,⟨⟨⟨Z141,(R (R Z4902 u63 63) u127 127),Z141,Z141⟩,⟨Z935,Z5750,Z935,Z935⟩,⟨(R u57 Z2100 57),(R Z6995 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3317⟩,⟨⟨Z460,(R Z5211 u91 91),Z460,Z460⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5958,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7643 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3644⟩,⟨⟨Z596,Z5394,Z596,Z596⟩,⟨Z1555,Z6232,Z1555,Z1555⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z4313 u91 91)⟩,⟨⟨(R u71 Z745 71),(R (R Z5520 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6572,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,(R u57 Z2940 57),Z4749⟩⟩,⟨⟨⟨Z269,(R Z4956 u91 91),Z269,Z269⟩,⟨(R u84 Z1010 84),(R Z5779 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7217 u28 28),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3373⟩,⟨⟨Z483,Z5274,Z483,Z483⟩,⟨(R u121 Z1271 121),Z6026,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2388 126),(R (R Z7768 u28 28) u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3824⟩,⟨⟨Z631,(R Z5413 u117 117),Z631,Z631⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6304,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,Z2652,(R (R Z4467 u63 63) u127 127)⟩,⟨⟨Z788,(R (R Z5571 u63 63) u127 127),Z788,Z788⟩,⟨(R (R Z1921 u69 69) u117 117),Z6708,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,(R u121 Z2959 121),Z4797⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26247 ok26247)
