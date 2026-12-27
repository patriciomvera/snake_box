import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s29283 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 981868287690752024) (lf 286725) (lf 286725)) (node (lf 11879620745) (lf 1035927976967716918) (lf 11879620745) (lf 11879620745)) (node (lf 112713566560397) (lf 134700509429786) (lf 112713566560397) (lf 112713566560397)) (node (lf 2040055) (lf 7453340374375221149722) (lf 2040055) (lf 2040055))) (node (node (lf 7527046286980775231620) (lf 8043645193033766928412) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3691421747) (lf 8855355995265201438784) (lf 3691421747) (lf 3691421747)) (node (lf 14967005383) (lf 1130517867088445482) (lf 14967005383) (lf 14967005383)) (node (lf 3309867) (lf 882802289893998640) (lf 3309867) (lf 3309867))) (node (node (lf 7822230220957885309060) (lf 8486457131592242069548) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 34088820293658) (lf 9150566957436944203852) (lf 34088820293658) (lf 34088820293658)) (node (lf 17181712592) (lf 828744803935240200) (lf 17181712592) (lf 17181712592)) (lf 1008900883859898412)) (node (node (lf 35736342732825) (lf 9150593965840568942644) (lf 35736342732825) (lf 35736342732825)) (node (lf 8412634141899923931268) (lf 1103458883646619656) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129856929895) (lf 828747003226963980) (lf 62129856929895) (lf 62129856929895)) (lf 981901276328181844))) (node (node (node (lf 1597603) (lf 8412616101106624823320) (lf 1597603) (lf 1597603)) (node (lf 95669055742090) (lf 918844280247222330) (lf 95669055742090) (lf 95669055742090)) (node (lf 14966972619) (lf 137999849668640) (lf 14966972619) (lf 14966972619)) (node (lf 2007277) (lf 111063023042592) (lf 2007277) (lf 2007277))) (node (node (lf 401417) (lf 8486484144393913319452) (lf 401417) (lf 401417)) (node (lf 29140413874196) (lf 9150593972437638709312) (lf 29140413874196) (lf 29140413874196)) (node (lf 48933972287513) (lf 138001461477438) (lf 48933972287513) (lf 48933972287513)) (node (lf 3252619) (lf 999907981276201030) (lf 3252619) (lf 3252619))) (node (node (lf 48929945346069) (lf 9150620983040286703660) (lf 48929945346069) (lf 48929945346069)) (node (lf 1581121) (lf 8412724220483030745172) (lf 1581121) (lf 1581121)) (node (lf 15369789637) (lf 909801896485847048) (lf 15369789637) (lf 15369789637)) (lf 100064886734902)) (node (node (lf 15235063971) (lf 1026920777309962294) (lf 15235063971) (lf 15235063971)) (node (lf 8486430125394151096454) (lf 1103489669972656136) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129789599792) (lf 8781587004781436207116) (lf 62129789599792) (lf 62129789599792)) (lf 1117018060974129252))) (node (node (node (lf 13221601413) (lf 8412697165899917639704) (lf 13221601413) (lf 13221601413)) (node (lf 1062946280693907620) (lf 1026937269984591930) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132506252353743) (lf 16845045792) (lf 132506252353743) (lf 132506252353743)) (node (lf 3195139) (lf 7231979450987862016036) (lf 3195139) (lf 3195139))) (node (node (lf 14161240211) (lf 8264952087519248678956) (lf 14161240211) (lf 14161240211)) (node (lf 100617327796375) (lf 8265096218100487585864) (lf 100617327796375) (lf 100617327796375)) (node (lf 50033282596890) (lf 138001460691006) (lf 50033282596890) (lf 50033282596890)) (node (lf 981868290979348504) (lf 8781541996272953114686) (lf 981868290979348504) (lf 981868290979348504))) (node (node (lf 101165338624136) (lf 8043645206227906461748) (lf 101165338624136) (lf 101165338624136)) (node (lf 5033730115) (lf 8855446081551400173658) (lf 5033730115) (lf 5033730115)) (node (lf 9076870067985174806694) (lf 891813890416492552) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 109960223064122)) (node (node (lf 12148121765) (lf 8265042165009354391606) (lf 12148121765) (lf 12148121765)) (node (lf 114912455614601) (lf 134699569905676) (lf 114912455614601) (lf 114912455614601)) (node (lf 974931) (lf 828753600833699860) (lf 974931) (lf 974931)) (lf 9150287705672744402968))) (node (node (node (lf 1269899) (lf 8486276978811053899804) (lf 1269899) (lf 1269899)) (node (lf 4362477613) (lf 1117018059967332410) (lf 4362477613) (lf 4362477613)) (node (lf 1794259) (lf 1130507971215212582) (lf 1794259) (lf 1794259)) (node (lf 3326231) (lf 1071957877793341482) (lf 3326231) (lf 3326231))) (node (node (lf 117110136283283) (lf 864785693569187884) (lf 117110136283283) (lf 117110136283283)) (node (lf 16711622839) (lf 1026930673317609544) (lf 16711622839) (lf 16711622839)) (node (lf 14967070879) (lf 134704133767248) (lf 14967070879) (lf 14967070879)) (node (lf 954848892238331932) (lf 8781587036667273412678) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 15944730714125) (lf 8855355988668131672116) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042086981) (lf 1035951066711900256) (lf 55531042086981) (lf 55531042086981)) (node (lf 2040049) (lf 7674737322161552801800) (lf 2040049) (lf 2040049)) (lf 1080969473014235200)) (node (node (lf 15503515811) (lf 8855392018564662329398) (lf 15503515811) (lf 15503515811)) (node (lf 120410416439491) (lf 137998641659924) (lf 120410416439491) (lf 120410416439491)) (node (lf 2056371) (lf 999900282413105174) (lf 2056371) (lf 2056371)) (lf 810731502924365848)))) (node (node (node (node (lf 1204357) (lf 1080947480969297944) (lf 1204357) (lf 1204357)) (node (lf 1351817) (lf 1116992771199942710) (lf 1351817) (lf 1351817)) (node (lf 130306155323533) (lf 1130496975293464602) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023607) (lf 882790195266093082) (lf 2023607) (lf 2023607))) (node (node (lf 1302663) (lf 9150449837458353291292) (lf 1302663) (lf 1302663)) (node (lf 3959873587) (lf 8486457142587358347328) (lf 3959873587) (lf 3959873587)) (node (lf 16577716375) (lf 138001058758704) (lf 16577716375) (lf 16577716375)) (node (lf 3211591) (lf 936845485422542896) (lf 3211591) (lf 3211591))) (node (node (lf 1252030384833749010) (lf 8486484153190006341676) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 35738356244535) (lf 8486529206778466173004) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181492323) (lf 675614716802023432) (lf 7181492323) (lf 7181492323)) (lf 1116987274916986924)) (node (node (lf 4362346521) (lf 1035926877456089140) (lf 4362346521) (lf 4362346521)) (node (lf 1630279) (lf 1130488177992351752) (lf 1630279) (lf 1630279)) (node (lf 1648379043718709350) (lf 101164465258508) (lf 1648379043718709350) (lf 1648379043718709350)) (lf 1117009265149542484))) (node (node (node (lf 2483101701) (lf 9150485864056349065240) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131685) (lf 1035937872303685690) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 16443179040) (lf 16040845519) (lf 16040845519)) (node (lf 7919747166) (lf 936853181466918944) (lf 7919747166) (lf 7919747166))) (node (node (lf 663601) (lf 8412724189696705167388) (lf 663601) (lf 663601)) (node (lf 101716973625493) (lf 9150611986836148224064) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769369) (lf 134703731900490) (lf 66526963769369) (lf 66526963769369)) (node (lf 702645114081869848) (lf 999913478834339920) (lf 702645114081869848) (lf 702645114081869848))) (node (node (lf 18143619751945) (lf 819754092120686644) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738289045536) (lf 9150593983432754987092) (lf 35738289045536) (lf 35738289045536)) (node (lf 9003074083391570215076) (lf 6272631650169745866760) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 900819990360948790)) (node (node (lf 12013887651) (lf 1116992771199549494) (lf 12013887651) (lf 12013887651)) (node (lf 40136939708425) (lf 1103492968507588616) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194321) (lf 675621313871790100) (lf 16175194321) (lf 16175194321)) (lf 136348770959466))) (node (node (node (lf 7231862348606289805445) (lf 8486511163792654336024) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879702699) (lf 1117009263874179130) (lf 11879702699) (lf 11879702699)) (node (lf 132506252353737) (lf 1130496975964553252) (lf 132506252353737) (lf 132506252353737)) (node (lf 3293443) (lf 8781587017975575740452) (lf 3293443) (lf 3293443))) (node (node (lf 46732801122323) (lf 7379517379178834346028) (lf 46732801122323) (lf 46732801122323)) (node (lf 9076653869361651925142) (lf 8855392028460266979400) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126021967331868826) (lf 134703328460868) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1035911486239457304) (lf 8191291221909447508030) (lf 1035911486239457304) (lf 1035911486239457304))) (node (node (lf 1270064576834265106) (lf 8855301945472603127860) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 14161584323) (lf 8855464095949909688410) (lf 14161584323) (lf 14161584323)) (node (lf 1892581) (lf 999900281473581064) (lf 1892581) (lf 1892581)) (lf 126452897726522)) (node (node (lf 15369412773) (lf 8855337975369133785142) (lf 15369412773) (lf 15369412773)) (node (lf 13490495625) (lf 1130500272888872972) (lf 13490495625) (lf 13490495625)) (node (lf 679987) (lf 936849887495585812) (lf 679987) (lf 679987)) (lf 7822194189957278826520))) (node (node (node (lf 3020005381) (lf 8486313007608072929308) (lf 3020005381) (lf 3020005381)) (node (lf 1369155863667154988) (lf 131948912394298) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 14698569875) (lf 1130514568285077542) (lf 14698569875) (lf 14698569875)) (node (lf 3178789) (lf 8781505956480817807402) (lf 3178789) (lf 3178789))) (node (node (lf 99516071190661) (lf 7822320301741961707564) (lf 99516071190661) (lf 99516071190661)) (node (lf 136902151184565) (lf 8855473093253559795784) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332690018337) (lf 134705073340504) (lf 53332690018337) (lf 53332690018337)) (lf 1080949681804935196)) (node (node (lf 17594132365324) (lf 8486457135990288580660) (lf 17594132365324) (lf 17594132365324)) (node (lf 125907840311491) (lf 1117015860944126048) (lf 125907840311491) (lf 125907840311491)) (node (lf 61030076801099) (lf 8781587002582412951560) (lf 61030076801099) (lf 61030076801099)) (lf 1026930675263766600)) (node (node (lf 8486322024707295297670) (lf 8486484158687564480566) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 981896882577490058) (lf 1130534358286712852) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 9224480056518695862450) (lf 765696601867157530) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 7084369463003828371480)))) (node (node (node (node (lf 1204359) (lf 8043645190834743672856) (lf 1204359) (lf 1204359)) (node (lf 1515657) (lf 954868679756480570) (lf 1515657) (lf 1515657)) (node (lf 1062963875027697804) (lf 1130507970409906202) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 991320) (lf 93464394285088) (lf 991320) (lf 991320))) (node (node (lf 1695903) (lf 8265060165114212745244) (lf 1695903) (lf 1695903)) (node (lf 12148170915) (lf 8265123235300205346880) (lf 12148170915) (lf 12148170915)) (node (lf 135254830104726) (lf 1130512369932877872) (lf 135254830104726) (lf 135254830104726)) (node (lf 3195211) (lf 936853188446388286) (lf 3195211) (lf 3195211))) (node (node (lf 10671562903) (lf 8412724198492798189612) (lf 10671562903) (lf 10671562903)) (node (lf 106115691372719) (lf 1035940071595622476) (lf 106115691372719) (lf 106115691372719)) (node (lf 15504007363) (lf 7305604282303086018568) (lf 15504007363) (lf 15504007363)) (lf 864790093830291508)) (node (node (lf 1335331) (lf 1116991671688314932) (lf 1335331) (lf 1335331)) (node (lf 179227241021511) (lf 1103473177297993736) (lf 179227241021511) (lf 179227241021511)) (node (lf 1080995317645164718) (lf 855785093665898508) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1080983766665396314))) (node (node (node (lf 4630683653) (lf 8855355973274968883224) (lf 4630683653) (lf 4630683653)) (node (lf 26391299309580) (lf 954875276826345530) (lf 26391299309580) (lf 26391299309580)) (node (lf 62127843418185) (lf 138001863180320) (lf 62127843418185) (lf 62127843418185)) (node (lf 17249018097) (lf 891820483057057824) (lf 17249018097) (lf 17249018097))) (node (node (lf 1812127763) (lf 8486529180390187106332) (lf 1812127763) (lf 1812127763)) (node (lf 1098977826827436180) (lf 1116998268758081600) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12691900403601361141784) (lf 16443179096) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 819738704125280280) (lf 1071978769453793374) (lf 819738704125280280) (lf 819738704125280280))) (node (node (lf 84122774184073) (lf 819754095341912116) (lf 84122774184073) (lf 84122774184073)) (node (lf 141300197695665) (lf 9150611997831264501844) (lf 141300197695665) (lf 141300197695665)) (node (lf 531485236082262086) (lf 747672310840082440) (lf 531485236082262086) (lf 531485236082262086)) (lf 1008906381418037302)) (node (node (lf 55528894275619) (lf 8265006136212335362102) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933703852101) (lf 134699301928968) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175177937) (lf 828747003763834900) (lf 16175177937) (lf 16175177937)) (lf 702645108646051864))) (node (node (node (lf 1630343) (lf 8486529178191163850776) (lf 1630343) (lf 1630343)) (node (lf 11745452199) (lf 119853881704506) (lf 11745452199) (lf 11745452199)) (node (lf 1080987069898670280) (lf 1103489671851704356) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 3260681) (lf 7231979452087373643814) (lf 3260681) (lf 3260681))) (node (node (lf 46732801155093) (lf 900814488306401324) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115288719541) (lf 8855419050058031251528) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826911) (lf 1130517868967493702) (lf 1826911) (lf 1826911)) (node (lf 1116976279800709144) (lf 8781650082664010203198) (lf 1116976279800709144) (lf 1116976279800709144))) (node (node (lf 711654513434574986) (lf 8265042163909842763828) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15235342531) (lf 9150621008329054142554) (lf 15235342531) (lf 15235342531)) (node (lf 2040039) (lf 7674701293364533772296) (lf 2040039) (lf 2040039)) (lf 900825487650652224)) (node (node (lf 125906229436549) (lf 8412634131997808754742) (lf 125906229436549) (lf 125906229436549)) (node (lf 50032947060803) (lf 1103490769752735756) (lf 50032947060803) (lf 50032947060803)) (node (lf 2007251) (lf 765694402843901974) (lf 2007251) (lf 2007251)) (lf 9150359763266782461976))) (node (node (node (lf 95118293049477) (lf 7084369465202851627036) (lf 95118293049477) (lf 95118293049477)) (node (lf 12953460911) (lf 7822320312737077985344) (lf 12953460911) (lf 12953460911)) (node (lf 48384216547348) (lf 1130525563401519142) (lf 48384216547348) (lf 48384216547348)) (node (lf 3227943) (lf 909828291610361904) (lf 3227943) (lf 3227943))) (node (node (lf 117108525670533) (lf 8855337969871575646252) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953526425) (lf 9150666034429723279432) (lf 12953526425) (lf 12953526425)) (node (lf 53332622901280) (lf 7231754255613330292744) (lf 53332622901280) (lf 53332622901280)) (lf 810742500255236140)) (node (node (lf 86321998758028) (lf 8486484157588052852788) (lf 86321998758028) (lf 86321998758028)) (node (lf 125908377215173) (lf 9150621013826612281444) (lf 125908377215173) (lf 125908377215173)) (node (lf 58830449360938) (lf 6272559594774731063308) (lf 58830449360938) (lf 58830449360938)) (lf 109960491778120)) (node (node (lf 1368229) (lf 8412724203990356328502) (lf 1368229) (lf 1368229)) (node (lf 44535388921869) (lf 1130496975025029142) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007221) (lf 936833390257373210) (lf 2007221) (lf 2007221)) (lf 8412535036313332006936)))) (node (node (node (node (lf 1335435) (lf 9150449835259330035736) (lf 1335435) (lf 1335435)) (node (lf 1342104577746755618) (lf 1035933474257109050) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 14027448519) (lf 1130517866014703642) (lf 14027448519) (lf 14027448519)) (node (lf 2105595) (lf 936845484885409824) (lf 2105595) (lf 2105595))) (node (node (lf 270349) (lf 8265096193911231774748) (lf 270349) (lf 270349)) (node (lf 819754100241744018) (lf 9150566950839874437184) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 53332287332425) (lf 138000521166896) (lf 53332287332425) (lf 53332287332425)) (node (lf 3318163) (lf 936856486981271620) (lf 3318163) (lf 3318163))) (node (node (lf 6715326495144419672198) (lf 8855464070661142249516) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105565935550622) (lf 8486484175180238897236) (lf 105565935550622) (lf 105565935550622)) (node (lf 6778798148) (lf 101164196823048) (lf 6778798148) (lf 6778798148)) (lf 1035926879402246196)) (node (node (lf 3422904355) (lf 918834384642457654) (lf 3422904355) (lf 3422904355)) (node (lf 15503794375) (lf 1130500272620437512) (lf 15503794375) (lf 15503794375)) (node (lf 1974385) (lf 7231979437793722482700) (lf 1974385) (lf 1974385)) (lf 1117015861950873696))) (node (node (node (lf 11074084997) (lf 8412670144302153367576) (lf 11074084997) (lf 11074084997)) (node (lf 95119232770189) (lf 112157300195386) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858317001) (lf 138002265882656) (lf 114912858317001) (lf 114912858317001)) (node (lf 17248952513) (lf 999913472794427424) (lf 17248952513) (lf 17248952513))) (node (node (lf 14161191059) (lf 9150620974244193681436) (lf 14161191059) (lf 14161191059)) (node (lf 531458844581576726) (lf 8486421118188385828936) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 50033349713947) (lf 1130511271360757822) (lf 50033349713947) (lf 50033349713947)) (node (lf 900803497418096664) (lf 882809986475393086) (lf 900803497418096664) (lf 900803497418096664))) (node (node (lf 84122707067016) (lf 981883680853540916) (lf 84122707067016) (lf 84122707067016)) (node (lf 140750441922736) (lf 1080980466318524500) (lf 140750441922736) (lf 140750441922736)) (node (lf 16577781959) (lf 7674638242969750470664) (lf 16577781959) (lf 16577781959)) (lf 1080963975456096310)) (node (node (lf 12148056227) (lf 8855301946572114755638) (lf 12148056227) (lf 12148056227)) (node (lf 396360752573218824) (lf 1130484879725854732) (lf 396360752573218824) (lf 396360752573218824)) (node (lf 16174948529) (lf 101165002129428) (lf 16174948529) (lf 16174948529)) (lf 8412417942723020161048))) (node (node (node (lf 13490004101) (lf 9150620972045170425880) (lf 13490004101) (lf 13490004101)) (node (lf 16040452263) (lf 1035951066443415610) (lf 16040452263) (lf 16040452263)) (node (lf 1745107) (lf 1130496976098770982) (lf 1745107) (lf 1745107)) (node (lf 3211543) (lf 882796792335859750) (lf 3211543) (lf 3211543))) (node (node (lf 99516071190675) (lf 1116987273641410604) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953526455) (lf 1008916274808094792) (lf 12953526455) (lf 12953526455)) (node (lf 123710025195679) (lf 1130517869235929162) (lf 123710025195679) (lf 123710025195679)) (node (lf 819740903416971292) (lf 936856480538820676) (lf 819740903416971292) (lf 819740903416971292))) (node (node (lf 981871590588432522) (lf 8855337974269622157364) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1613893) (lf 8486529217773582450784) (lf 1613893) (lf 1613893)) (node (lf 16711983305) (lf 7453367386077380771848) (lf 16711983305) (lf 16711983305)) (lf 1008911878976176192)) (node (node (lf 161635054829607) (lf 8043735279319965663286) (lf 161635054829607) (lf 161635054829607)) (node (lf 1486246156249423938) (lf 1103496267310956556) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 2023635) (lf 765694405930991638) (lf 2023635) (lf 2023635)) (lf 7822230218754297856024))) (node (node (node (lf 774704907278172292) (lf 9150404801462079504412) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 132504104607917) (lf 900825485704495168) (lf 132504104607917) (lf 132504104607917)) (node (lf 134154714497220) (lf 138001058709546) (lf 134154714497220) (lf 134154714497220)) (node (lf 3162411) (lf 7231979457584931782704) (lf 3162411) (lf 3162411))) (node (node (lf 7822122132367603810436) (lf 9150503889449974857772) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9150449853405433594008) (lf 9150539935839179931724) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 140752589668560) (lf 6051198663690790535176) (lf 140752589668560) (lf 140752589668560)) (lf 918828891312324652)) (node (node (lf 14966579355) (lf 8412724202890844700724) (lf 14966579355) (lf 14966579355)) (node (lf 125907840311429) (lf 1080990361923174502) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676941) (lf 5682272791614206427148) (lf 15906676941) (lf 15906676941)) (lf 1117002668079775816)) (node (node (lf 12416508041) (lf 8486529194683838267446) (lf 12416508041) (lf 12416508041)) (node (lf 43985633050636) (lf 1130507970141470742) (lf 43985633050636) (lf 43985633050636)) (node (lf 8121147447) (lf 855785094605422618) (lf 8121147447) (lf 8121147447)) (lf 864774695634288664))))) (node (node (node (node (node (lf 1161964990027153412) (lf 1026904284635545624) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1450149) (lf 8855473083357955145782) (lf 1450149) (lf 1450149)) (node (lf 130305886871693) (lf 137999044313114) (lf 130305886871693) (lf 130305886871693)) (node (lf 16712130743) (lf 855768597501820954) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302667) (lf 8265006121918684200988) (lf 1302667) (lf 1302667)) (node (lf 3959857203) (lf 9150503900445091135552) (lf 3959857203) (lf 3959857203)) (node (lf 14161600663) (lf 1130525563669954602) (lf 14161600663) (lf 14161600663)) (node (lf 3178801) (lf 7674737344151785357360) (lf 3178801) (lf 3178801))) (node (node (lf 1237015) (lf 8855392013067104190508) (lf 1237015) (lf 1237015)) (node (lf 34088820228122) (lf 8412724216084984234060) (lf 34088820228122) (lf 34088820228122)) (node (lf 1859683) (lf 7231799291609604079624) (lf 1859683) (lf 1859683)) (lf 1035922481355735084)) (node (node (lf 53328528777241) (lf 1026919678201331764) (lf 53328528777241) (lf 53328528777241)) (node (lf 8412670170696942895236) (lf 1130480481410842632) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7584211051) (lf 7010456379322219577356) (lf 7584211051) (lf 7584211051)) (lf 1008922873824018516))) (node (node (node (lf 7158066364012550996100) (lf 8486403077401597247512) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 94569476931722) (lf 981894675969933370) (lf 94569476931722) (lf 94569476931722)) (node (lf 16040714443) (lf 138000118136864) (lf 16040714443) (lf 16040714443)) (node (lf 140754267570412) (lf 114361557975072) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 663561) (lf 981870487788011548) (lf 663561) (lf 663561)) (node (lf 3557064724) (lf 8486529200181396406336) (lf 3557064724) (lf 3557064724)) (node (lf 66526426865689) (lf 134703329247300) (lf 66526426865689) (lf 66526426865689)) (node (lf 3187075) (lf 1071965575314260038) (lf 3187075) (lf 3187075))) (node (node (lf 18143619768329) (lf 1080958476085968940) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738356162593) (lf 8486511196778003169364) (lf 35738356162593) (lf 35738356162593)) (node (lf 125909316706469) (lf 936823494652723208) (lf 125909316706469) (lf 125909316706469)) (lf 864791193073483830)) (node (node (lf 11476983971) (lf 1035927976698921014) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 1130511267736879112) (lf 1646665) (lf 1646665)) (node (lf 7583957040) (lf 675621310113693716) (lf 7583957040) (lf 7583957040)) (lf 1117018061242564708))) (node (node (node (lf 11074183301) (lf 8855419023669752184856) (lf 11074183301) (lf 11074183301)) (node (lf 1062946280693907596) (lf 1035944469373550650) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123709085556937) (lf 134705073340448) (lf 123709085556937) (lf 123709085556937)) (node (lf 3219847) (lf 7674701308757696561188) (lf 3219847) (lf 3219847))) (node (node (lf 1220629) (lf 8486313016404165951532) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 8412670170690432434248) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066907) (lf 1103490773510832196) (lf 122610245066907) (lf 122610245066907)) (node (lf 1008889888475185176) (lf 909831584239665214) (lf 1008889888475185176) (lf 1008889888475185176))) (node (node (lf 1269787) (lf 8412580087702768582708) (lf 1269787) (lf 1269787)) (node (lf 5033746499) (lf 9150593986731289870426) (lf 5033746499) (lf 5033746499)) (node (lf 16175128805) (lf 909828288926007304) (lf 16175128805) (lf 16175128805)) (lf 119855827861562)) (node (node (lf 11611185285) (lf 8412616117599299239990) (lf 11611185285) (lf 11611185285)) (node (lf 13490512009) (lf 137998104789004) (lf 13490512009) (lf 13490512009)) (node (lf 974899) (lf 765693306419363860) (lf 974899) (lf 974899)) (lf 6715389545532692463640))) (node (node (node (lf 1400971) (lf 9150359765465805717532) (lf 1400971) (lf 1400971)) (node (lf 62126769446957) (lf 126450951569466) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728707) (lf 1103489671985922086) (lf 1728707) (lf 1728707)) (node (lf 3244315) (lf 7231979454286396899370) (lf 3244315) (lf 3244315))) (node (node (lf 86321931657349) (lf 8855301941074556616748) (lf 86321931657349) (lf 86321931657349)) (node (lf 136901614297241) (lf 8855464086054305038408) (lf 136901614297241) (lf 136901614297241)) (node (lf 1008928926708908190) (lf 1103503968455868496) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 981870490002604060) (lf 936859779073704010) (lf 981870490002604060) (lf 981870490002604060))) (node (node (lf 18143888187405) (lf 9150503893848021368884) (lf 18143888187405) (lf 18143888187405)) (node (lf 112713432342723) (lf 8855473106447699329120) (lf 112713432342723) (lf 112713432342723)) (node (lf 1974473) (lf 891787498916200456) (lf 1974473) (lf 1974473)) (lf 1116998269764829248)) (node (node (lf 12282355879) (lf 9150539923744552026166) (lf 12282355879) (lf 12282355879)) (node (lf 8043708269824413548682) (lf 134702523645972) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859795) (lf 882787996242837526) (lf 1859795) (lf 1859795)) (lf 8855247886883911794712)))) (node (node (node (node (lf 1335429) (lf 1116976278525132824) (lf 1335429) (lf 1335429)) (node (lf 12416589961) (lf 9150666024534118629430) (lf 12416589961) (lf 12416589961)) (node (lf 130305886822541) (lf 1130500273828397082) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121139288) (lf 936833390794637338) (lf 8121139288) (lf 8121139288))) (node (node (lf 1433735) (lf 7822320292945868685340) (lf 1433735) (lf 1433735)) (node (lf 3959840803) (lf 954868681233039424) (lf 3959840803) (lf 3959840803)) (node (lf 16577519767) (lf 1130507971886301232) (lf 16577519767) (lf 16577519767)) (node (lf 3260743) (lf 999895880608448560) (lf 3260743) (lf 3260743))) (node (node (lf 152835740336151) (lf 981879283881033772) (lf 152835740336151) (lf 152835740336151)) (node (lf 4362592315) (lf 1026932872340865100) (lf 4362592315) (lf 4362592315)) (node (lf 15504023779) (lf 8781325793804024987656) (lf 15504023779) (lf 15504023779)) (lf 819754097556504628)) (node (node (lf 53330676293657) (lf 8855473082258443518004) (lf 53330676293657) (lf 53330676293657)) (node (lf 179225227747394) (lf 134699301470216) (lf 179225227747394) (lf 179225227747394)) (node (lf 132507192058031) (lf 855760899175350284) (lf 132507192058031) (lf 132507192058031)) (lf 1008926172627337306))) (node (node (node (lf 1409392645) (lf 7822338305145354944536) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131661) (lf 109958276907066) (lf 26941055131661) (lf 26941055131661)) (node (lf 8781650092566125297862) (lf 16845832224) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7919747134) (lf 104459510726688) (lf 7919747134) (lf 7919747134))) (node (node (lf 1204243) (lf 8486511165991677591580) (lf 1204243) (lf 1204243)) (node (lf 1098979476296319140) (lf 8855473088855513284672) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 66526426767385) (lf 138002266783818) (lf 66526426767385) (lf 66526426767385)) (node (lf 774702707851493400) (lf 1071971072872398928) (lf 774702707851493400) (lf 774702707851493400))) (node (node (lf 48930482233365) (lf 7084369478396991160372) (lf 48930482233365) (lf 48930482233365)) (node (lf 4362469408) (lf 8486529211176512684116) (lf 4362469408) (lf 4362469408)) (node (lf 1892455) (lf 828753600028393480) (lf 1892455) (lf 1892455)) (lf 918834388870463542)) (node (node (lf 15235113123) (lf 7379562420672666271798) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852103) (lf 1130514566271811592) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175194289) (lf 6051225691885624573972) (lf 16175194289) (lf 16175194289)) (lf 1117024658043895920))) (node (node (node (lf 1122439) (lf 1008889886529028120) (lf 1122439) (lf 1122439)) (node (lf 11879702695) (lf 1008926169741606970) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322191048) (lf 1130500274499485732) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3318163) (lf 828759099599880230) (lf 3318163) (lf 3318163))) (node (node (lf 29139004497941) (lf 819749697295401004) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076626847213796245654) (lf 9150539933640156676168) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1126021967331803290) (lf 138001863344196) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 83572212711448) (lf 8781587032269226901566) (lf 83572212711448) (lf 83572212711448))) (node (node (lf 120407194837147) (lf 9150449850652492824628) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235326147) (lf 9150612001129799385178) (lf 15235326147) (lf 15235326147)) (node (lf 16712081639) (lf 1071957875511640072) (lf 16712081639) (lf 16712081639)) (lf 9329000506)) (node (node (lf 99517413499013) (lf 9150485880549023481910) (lf 99517413499013) (lf 99517413499013)) (node (lf 14027399305) (lf 134702523580428) (lf 14027399305) (lf 14027399305)) (node (lf 64877763379250) (lf 101165002588180) (lf 64877763379250) (lf 64877763379250)) (lf 8043555118842196099096))) (node (node (node (lf 3020136461) (lf 810733701947621404) (lf 3020136461) (lf 3020136461)) (node (lf 11879702701) (lf 136347495776314) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 1130517866820010022) (lf 1744981) (lf 1744981)) (node (lf 3195173) (lf 882798991359115306) (lf 3195173) (lf 3195173))) (node (node (lf 117108257235077) (lf 8265042159511796252716) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416622745) (lf 9150620998433449492552) (lf 12416622745) (lf 12416622745)) (node (lf 53332689952801) (lf 5460866824533992112136) (lf 53332689952801) (lf 53332689952801)) (lf 1116978478555529244)) (node (node (lf 86322065875085) (lf 954862084163272756) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377182403) (lf 9150666047623862812768) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076604459) (lf 1071931485487562760) (lf 61030076604459) (lf 61030076604459)) (lf 1026930675532202056)) (node (node (lf 11879637157) (lf 981884781439172662) (lf 11879637157) (lf 11879637157)) (node (lf 981897982089117834) (lf 1130488178931875862) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2040053) (lf 792718200034033690) (lf 2040053) (lf 2040053)) (lf 7822239225953552613400)))) (node (node (node (node (lf 1335431) (lf 8412580072309605793816) (lf 1335431) (lf 1335431)) (node (lf 828759099600830600) (lf 981890277923356730) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1062962225558880396) (lf 1130511268944838682) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17249018041) (lf 101166881308704) (lf 17249018041) (lf 17249018041))) (node (node (lf 1695919) (lf 8855355975473992138780) (lf 1695919) (lf 1695919)) (node (lf 12148170899) (lf 8486484164185122619456) (lf 12148170899) (lf 12148170899)) (node (lf 135254024700054) (lf 1130514568956166192) (lf 135254024700054) (lf 135254024700054)) (node (lf 3293515) (lf 104465953390654) (lf 3293515) (lf 3293515))) (node (node (lf 12282175639) (lf 8486511174787770613804) (lf 12282175639) (lf 12282175639)) (node (lf 106115691372703) (lf 9150621000632472748108) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504007331) (lf 7674539163777948139528) (lf 15504007331) (lf 15504007331)) (lf 900818890580885556)) (node (node (lf 2617548835) (lf 9150666023434607001652) (lf 2617548835) (lf 2617548835)) (node (lf 179227241013314) (lf 1130494775062216712) (lf 179227241013314) (lf 179227241013314)) (node (lf 131957436039342) (lf 936849886958714892) (lf 131957436039342) (lf 131957436039342)) (lf 1117012563684425818))) (node (node (node (lf 4630814725) (lf 9150503878454858579992) (lf 4630814725) (lf 4630814725)) (node (lf 24741830492172) (lf 1008918473160097850) (lf 24741830492172) (lf 24741830492172)) (node (lf 62128917192781) (lf 134703462531104) (lf 62128917192781) (lf 62128917192781)) (node (lf 17249018081) (lf 936856480001851424) (lf 17249018081) (lf 17249018081))) (node (node (lf 10134659219) (lf 9150611967044938924060) (lf 10134659219) (lf 10134659219)) (node (lf 1098979476296204436) (lf 9150666030031676768320) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 12691900407449987383320) (lf 16845832280) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 819738704393715736) (lf 7305793463174249873470) (lf 819738704393715736) (lf 819738704393715736))) (node (node (lf 101715094462613) (lf 9150404814656219037748) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115624272048) (lf 1035944469642133588) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504007367) (lf 7231916385199915925512) (lf 15504007367) (lf 15504007367)) (lf 1035927978913873974)) (node (node (lf 55528894341157) (lf 8412580088802280210486) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120437257) (lf 137997836812296) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175177905) (lf 7010456383720266088468) (lf 16175177905) (lf 16175177905)) (lf 7379400274593406222360))) (node (node (node (lf 1122313) (lf 1026904285038542872) (lf 1122313) (lf 1122313)) (node (lf 12819226795) (lf 1080983764853276730) (lf 12819226795) (lf 12819226795)) (node (lf 1080987069898653896) (lf 1103490771363348516) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 3178773) (lf 855775194571587622) (lf 3178773) (lf 3178773))) (node (node (lf 46732801187861) (lf 981879282807029804) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639157) (lf 9150566955237920948296) (lf 12416639157) (lf 12416639157)) (node (lf 6510338139) (lf 134703462678598) (lf 6510338139) (lf 6510338139)) (node (lf 774704907143184412) (lf 7674737355146901635140) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 8043492070650799079562) (lf 8412616116499787612212) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14161633475) (lf 1080983764853407834) (lf 14161633475) (lf 14161633475)) (node (lf 1892553) (lf 855758701897170952) (lf 1892553) (lf 1892553)) (lf 954868683179196480)) (node (node (lf 8412526040113556504708) (lf 8486421108292781178934) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829979623499) (lf 1130512367516958732) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007219) (lf 101165136347158) (lf 2007219) (lf 2007219)) (lf 6715425574329711493144))) (node (node (node (lf 112710479093893) (lf 7822239228152575868956) (lf 112710479093893) (lf 112710479093893)) (node (lf 16174686383) (lf 8265042170506912530496) (lf 16174686383) (lf 16174686383)) (node (lf 46734747664404) (lf 1130534359494672422) (lf 46734747664404) (lf 46734747664404)) (node (lf 3260711) (lf 936849889374634032) (lf 3260711) (lf 3260711))) (node (node (lf 117110136348821) (lf 9150485875051465343020) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711688377) (lf 8043735291414593568844) (lf 16711688377) (lf 16711688377)) (node (lf 53332622835744) (lf 7305541231908302716936) (lf 53332622835744) (lf 53332622835744)) (lf 819749699241558060)) (node (node (lf 10537304204) (lf 981883681927544884) (lf 10537304204) (lf 10537304204)) (node (lf 117111478853765) (lf 1080989262411546724) (lf 117111478853765) (lf 117111478853765)) (node (lf 16175177957) (lf 828743704692031500) (lf 16175177957) (lf 16175177957)) (lf 1080973870792310856)) (node (node (lf 12416589991) (lf 8486511180285328752694) (lf 12416589991) (lf 12416589991)) (node (lf 43985633099844) (lf 1130500273559961622) (lf 43985633099844) (lf 43985633099844)) (node (lf 2023543) (lf 84668301180954) (lf 2023543) (lf 2023543)) (lf 8486322012608304431128)))) (node (node (node (node (lf 1597579) (lf 7527172385566955733016) (lf 1597579) (lf 1597579)) (node (lf 1342130966025822242) (lf 105560230330426) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 14966989007) (lf 1130525562596212762) (lf 14966989007) (lf 14966989007)) (node (lf 2056429) (lf 104465953177632) (lf 2056429) (lf 2056429))) (node (node (lf 401421) (lf 8855392004271011168284) (lf 401421) (lf 401421)) (node (lf 1482805) (lf 8412724209487914467392) (lf 1482805) (lf 1482805)) (node (lf 66526963769429) (lf 1130525564072607792) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211631) (lf 107764488273988) (lf 3211631) (lf 3211631))) (node (node (lf 1253401) (lf 9150611975841031946284) (lf 1253401) (lf 1253401)) (node (lf 105565935485086) (lf 981901274113589332) (lf 105565935485086) (lf 105565935485086)) (node (lf 6778798116) (lf 855758700152094728) (lf 6778798116) (lf 6778798116)) (lf 1080962875676033076)) (node (node (lf 6644129827) (lf 954863182198292534) (lf 6644129827) (lf 6644129827)) (node (lf 13893165251) (lf 134702523547656) (lf 13893165251) (lf 13893165251)) (node (lf 62129856716849) (lf 7674701295563557027852) (lf 62129856716849) (lf 62129856716849)) (lf 1035953267681312868))) (node (node (node (lf 13221568645) (lf 8486457120597125791768) (lf 13221568645) (lf 13221568645)) (node (lf 97318390243469) (lf 1080976068271767610) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085573325) (lf 134704133701664) (lf 123709085573325) (lf 123709085573325)) (node (lf 17248821441) (lf 1071971067906097184) (lf 17248821441) (lf 17248821441))) (node (node (lf 10403111059) (lf 1116978477548781596) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957911) (lf 918844282260521032) (lf 101717107957911) (lf 101717107957911)) (node (lf 51683154083914) (lf 1130512370872401982) (lf 51683154083914) (lf 51683154083914)) (node (lf 918817895927611416) (lf 8781532989073698357310) (lf 918817895927611416) (lf 918817895927611416))) (node (node (lf 101165338640532) (lf 1008905279020417076) (lf 101165338640532) (lf 101165338640532)) (node (lf 140750441873584) (lf 1117009263874359380) (lf 140750441873584) (lf 140750441873584)) (node (lf 15503777959) (lf 792708307113869320) (lf 15503777959) (lf 15503777959)) (lf 1116992772206690358)) (node (node (lf 99517413499043) (lf 9150449851752004452406) (lf 99517413499043) (lf 99517413499043)) (node (lf 114912455614661) (lf 1130485979237498892) (lf 114912455614661) (lf 114912455614661)) (node (lf 141303419117745) (lf 855765297221861396) (lf 141303419117745) (lf 141303419117745)) (lf 8486204919017992585240))) (node (node (node (lf 13490135177) (lf 1116976278525526040) (lf 13490135177) (lf 13490135177)) (node (lf 16040583343) (lf 1080987063388209210) (lf 16040583343) (lf 16040583343)) (node (lf 14698586323) (lf 1130500274633703462) (lf 14698586323) (lf 14698586323)) (node (lf 3227927) (lf 936839987864404006) (lf 3227927) (lf 3227927))) (node (node (lf 117108257235091) (lf 7379562415175108132908) (lf 117108257235091) (lf 117108257235091)) (node (lf 106115288719513) (lf 8855446071655795523656) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101321423) (lf 138002265997386) (lf 15101321423) (lf 15101321423)) (node (lf 85771235573788) (lf 999906875724726340) (lf 85771235573788) (lf 85771235573788))) (node (node (lf 1286173) (lf 9150485879449511854132) (lf 1286173) (lf 1286173)) (node (lf 46734412161093) (lf 1026943867457142880) (lf 46734412161093) (lf 46734412161093)) (node (lf 2040037) (lf 7674728314962298044424) (lf 2040037) (lf 2040037)) (lf 1035933476472012864)) (node (node (lf 1324114369164140578) (lf 8265096208204882935862) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 113813212455107) (lf 1130517865075179532) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023603) (lf 855785094336987158) (lf 2023603) (lf 2023603)) (lf 8043591147639215128600))) (node (node (node (lf 918820095354028164) (lf 864776894657544220) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 16174817457) (lf 8855337980866691924032) (lf 16174817457) (lf 16174817457)) (node (lf 134154714497172) (lf 1130507971483648042) (lf 134154714497172) (lf 134154714497172)) (node (lf 3195179) (lf 855780692129726512) (lf 3195179) (lf 3195179))) (node (node (lf 7822230220957885309074) (lf 8043735273822407524396) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 34638576115739) (lf 8265123241897275113548) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101313232) (lf 828743704423596040) (lf 15101313232) (lf 15101313232)) (lf 954857688062918700)) (node (node (lf 12819095703) (lf 8486511179185817124916) (lf 12819095703) (lf 12819095703)) (node (lf 125908377182341) (lf 1117019159479009382) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676909) (lf 675616915825278988) (lf 15906676909) (lf 15906676909)) (lf 112159515033676)) (node (node (lf 1515687) (lf 1026920777712959542) (lf 1515687) (lf 1515687)) (node (lf 114912724082885) (lf 1130514567211335702) (lf 114912724082885) (lf 114912724082885)) (node (lf 974951) (lf 909828290133966874) (lf 974951) (lf 974951)) (lf 900803493190123544))))) (node (node (node (node (node (lf 1106053) (lf 1035911484024504344) (lf 1106053) (lf 1106053)) (node (lf 12416491657) (lf 9150620988537844842550) (lf 12416491657) (lf 12416491657)) (node (lf 130306155323589) (lf 1130493676758532122) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023655) (lf 8191210137324945391642) (lf 2023655) (lf 2023655))) (node (node (lf 1433739) (lf 8412580074508629049372) (lf 1433739) (lf 1433739)) (node (lf 3557187619) (lf 8265096213702441074752) (lf 3557187619) (lf 3557187619)) (node (lf 16577716423) (lf 1130534359763107882) (lf 16577716423) (lf 16577716423)) (node (lf 3350935) (lf 891809489148756016) (lf 3350935) (lf 3350935))) (node (node (lf 1252030384833749010) (lf 9150539918246993887276) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 32438948806682) (lf 8486511192379956658252) (lf 32438948806682) (lf 32438948806682)) (node (lf 6913040483) (lf 7305586267904576503816) (lf 6913040483) (lf 6913040483)) (lf 94567328989228)) (node (node (lf 4362346525) (lf 8855464075059188760628) (lf 4362346525) (lf 4362346525)) (node (lf 8412670172895966150788) (lf 1103464381204840456) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7584211047) (lf 693631314334793740) (lf 7584211047) (lf 7584211047)) (lf 116557561544788))) (node (node (node (lf 1089541) (lf 900803495471939608) (lf 1089541) (lf 1089541)) (node (lf 95668988559498) (lf 1008916274136809530) (lf 95668988559498) (lf 95668988559498)) (node (lf 14966972615) (lf 134701985955872) (lf 14966972615) (lf 14966972615)) (node (lf 7986864191) (lf 12348751904) (lf 7986864191) (lf 7986864191))) (node (node (lf 401441) (lf 8855419025868775440412) (lf 401441) (lf 401441)) (node (lf 101716973740181) (lf 1026926275271098432) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526963769417) (lf 134703463465030) (lf 66526963769417) (lf 66526963769417)) (node (lf 3219847) (lf 936859785516154954) (lf 3219847) (lf 3219847))) (node (node (lf 48930482233367) (lf 1116987273641803820) (lf 48930482233367) (lf 48930482233367)) (node (lf 4362584112) (lf 1008922871877861460) (lf 4362584112) (lf 4362584112)) (node (lf 15906676933) (lf 74772696530952) (lf 15906676933) (lf 15906676933)) (lf 864791193341919286)) (node (node (lf 12013854883) (lf 100062672142390) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453701) (lf 1103490769484300296) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175194349) (lf 6272568606372032331796) (lf 16175194349) (lf 16175194349)) (lf 1117019160485757030))) (node (node (node (lf 13221666949) (lf 9150566928849641881624) (lf 13221666949) (lf 13221666949)) (node (lf 1062944631225090188) (lf 116555346772026) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132505178579145) (lf 138003608223776) (lf 132505178579145) (lf 132505178579145)) (node (lf 3252619) (lf 855774095059959844) (lf 3252619) (lf 3252619))) (node (node (lf 29138736029715) (lf 810742498040643628) (lf 29138736029715) (lf 29138736029715)) (node (lf 7010591510958326464662) (lf 8486457146985404858440) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245001371) (lf 1130514570298343492) (lf 122610245001371) (lf 122610245001371)) (node (lf 1008889888743620632) (lf 8781560010671462629438) (lf 1008889888743620632) (lf 1008889888743620632))) (node (node (lf 50031738724379) (lf 8486367063997741006900) (lf 50031738724379) (lf 50031738724379)) (node (lf 13356277955) (lf 8486529214475047567450) (lf 13356277955) (lf 13356277955)) (node (lf 16711999717) (lf 936849886690279432) (lf 16711999717) (lf 16711999717)) (lf 119856096297018)) (node (node (lf 15369347237) (lf 8486403093894271664182) (lf 15369347237) (lf 15369347237)) (node (lf 14027399365) (lf 1130494775330652172) (lf 14027399365) (lf 14027399365)) (node (lf 811091) (lf 855785094202769428) (lf 811091) (lf 811091)) (lf 774702702684110872))) (node (node (node (lf 1663115) (lf 6715425576528734748700) (lf 1663115) (lf 1663115)) (node (lf 7583703085) (lf 1080990361923141690) (lf 7583703085) (lf 7583703085)) (node (lf 1728659) (lf 1103490771497566246) (lf 1728659) (lf 1728659)) (node (lf 3277083) (lf 7674701312056231444522) (lf 3277083) (lf 3277083))) (node (node (lf 99516339658901) (lf 9150449846254446313516) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953526453) (lf 9150611991234194735176) (lf 12953526453) (lf 12953526453)) (node (lf 1843297) (lf 1130525566220091472) (lf 1843297) (lf 1843297)) (node (lf 1008892087766876188) (lf 8781587038866296668234) (lf 1008892087766876188) (lf 1008892087766876188))) (node (node (lf 17594132414484) (lf 8043735278220454035508) (lf 17594132414484) (lf 17594132414484)) (node (lf 117111478853827) (lf 9150621011627589025888) (lf 117111478853827) (lf 117111478853827)) (node (lf 2040009) (lf 909801897425715208) (lf 2040009) (lf 2040009)) (lf 1116998270033264704)) (node (node (lf 15503581351) (lf 8265123229802647207990) (lf 15503581351) (lf 15503581351)) (node (lf 927853687049044106) (lf 1130507970007253012) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1859763) (lf 936831191771381782) (lf 1859763) (lf 1859763)) (lf 9150395792063801491480)))) (node (node (node (node (lf 1597573) (lf 7379562404179991855128) (lf 1597573) (lf 1597573)) (node (lf 1515697) (lf 900825483422728250) (lf 1515697) (lf 1515697)) (node (lf 1062963875027697860) (lf 134702523695130) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 991350) (lf 999883785980543002) (lf 991350) (lf 991350))) (node (node (lf 1695879) (lf 8265042150715703230492) (lf 1695879) (lf 1695879)) (node (lf 3959840787) (lf 8855392024062220468288) (lf 3959840787) (lf 3959840787)) (node (lf 135254830104774) (lf 1103489672657010736) (lf 135254830104774) (lf 135254830104774)) (node (lf 3293511) (lf 882809992917844030) (lf 3293511) (lf 3293511))) (node (node (lf 152835740327954) (lf 8855419034664868462636) (lf 152835740327954) (lf 152835740327954)) (node (lf 4362592311) (lf 8855464088253328293964) (lf 4362592311) (lf 4362592311)) (node (lf 15369789635) (lf 693629111553441800) (lf 15369789635) (lf 15369789635)) (lf 98965375107124)) (node (node (lf 6510092321) (lf 9150620987438333214772) (lf 6510092321) (lf 6510092321)) (node (lf 1468229558448218178) (lf 137997836353544) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 131957436235982) (lf 76971719786508) (lf 131957436235982) (lf 131957436235982)) (lf 119855827992666))) (node (node (node (lf 2483134469) (lf 8265060162915189489688) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 1080973869248479290) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 138001460477984) (lf 1712209) (lf 1712209)) (node (lf 7919616062) (lf 999903577189629984) (lf 7919616062) (lf 7919616062))) (node (node (lf 1543675923) (lf 8855446047466539712540) (lf 1543675923) (lf 1543675923)) (node (lf 1098979476296319124) (lf 9150620994035402981440) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12691900407449987481672) (lf 134704134553680) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 774702708119928856) (lf 122058139484248) (lf 774702708119928856) (lf 774702708119928856))) (node (node (lf 48929945329673) (lf 7822239241346715402292) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691389105) (lf 1026937270387376212) (lf 106115691389105) (lf 106115691389105)) (node (lf 65428391780391) (lf 7231871349203642138632) (lf 65428391780391) (lf 65428391780391)) (lf 954863185889493046)) (node (node (lf 8338730055520019054755) (lf 7822284278442500816950) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120453641) (lf 1103496267042521096) (lf 44535120453641) (lf 44535120453641)) (node (lf 141303419363537) (lf 6272586620770541846548) (lf 141303419363537) (lf 141303419363537)) (lf 1117024658312331376))) (node (node (node (lf 1237127) (lf 8855446045267516456984) (lf 1237127) (lf 1237127)) (node (lf 12819243183) (lf 1026940568519524410) (lf 12819243183) (lf 12819243183)) (node (lf 1080978823360118984) (lf 134702523777060) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 3178761) (lf 936849888703545382) (lf 3178761) (lf 3178761))) (node (node (lf 46731190542357) (lf 8855256905078282829868) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651826838) (lf 8412697192288196706376) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126020317460381850) (lf 1130514570432561222) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1080947482513244184) (lf 999903577189843006) (lf 1080947482513244184) (lf 1080947482513244184))) (node (node (lf 120407060603027) (lf 7527172400960118521908) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624729795) (lf 1035947768177016922) (lf 13624729795) (lf 13624729795)) (node (lf 16175128777) (lf 7231979435594699227144) (lf 16175128777) (lf 16175128777)) (lf 131950724382778)) (node (node (lf 125906229502117) (lf 7822338321638029361206) (lf 125906229502117) (lf 125906229502117)) (node (lf 936859236700815496) (lf 1130507969470382092) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2023669) (lf 7231979442191768993812) (lf 2023669) (lf 2023669)) (lf 8264916047727113371672))) (node (node (node (lf 5167620109) (lf 9150395794262824747036) (lf 5167620109) (lf 5167620109)) (node (lf 106114751783085) (lf 1117024657037197370) (lf 106114751783085) (lf 106114751783085)) (node (lf 48933972254741) (lf 134701315194918) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162407) (lf 936842186887659562) (lf 3162407) (lf 3162407))) (node (node (lf 117110136316053) (lf 8412616112101741101100) (lf 117110136316053) (lf 117110136316053)) (node (lf 16711622837) (lf 1080973869248757832) (lf 16711622837) (lf 16711622837)) (node (lf 53332287299617) (lf 630578716770140168) (lf 53332287299617) (lf 53332287299617)) (lf 1116978478823964700)) (node (node (lf 10537353364) (lf 8855392017465150701620) (lf 10537353364) (lf 10537353364)) (node (lf 117111747322053) (lf 1035953265735155812) (lf 117111747322053) (lf 117111747322053)) (node (lf 60480320979018) (lf 5682263784414951669772) (lf 60480320979018) (lf 60480320979018)) (lf 1035937874518523976)) (node (node (lf 12416508069) (lf 8855419040162426601526) (lf 12416508069) (lf 12416508069)) (node (lf 1679437) (lf 137998775877654) (lf 1679437) (lf 1679437)) (node (lf 2007269) (lf 101165404782618) (lf 2007269) (lf 2007269)) (lf 8043600154838469885976)))) (node (node (node (node (lf 1597575) (lf 8486367048604578218008) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 1008911876090232890) (lf 1400875) (lf 1400875)) (node (lf 1062963875027648652) (lf 1130512368456482842) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1153058410315284664) (lf 891809487940616224) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 927837191354269830) (lf 9150503880653881835548) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 12282388643) (lf 981890278997311552) (lf 12282388643) (lf 12282388643)) (node (lf 135254830006422) (lf 1103496269726875696) (lf 135254830006422) (lf 135254830006422)) (node (lf 3211609) (lf 1071961177267748926) (lf 3211609) (lf 3211609))) (node (node (lf 12282159251) (lf 8855446056262632734764) (lf 12282159251) (lf 12282159251)) (node (lf 864796144030826654) (lf 1117004865827848268) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1035953273856082082) (lf 738665108095631368) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 954862086109429812)) (node (node (lf 2885984291) (lf 864791188308705334) (lf 2885984291) (lf 2885984291)) (node (lf 13490512067) (lf 1130496974085505032) (lf 13490512067) (lf 13490512067)) (node (lf 1080995317645164718) (lf 101164465717260) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 123154631311456))) (node (node (node (lf 9463472261) (lf 8043735262827291246616) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292645) (lf 1026932871938015290) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192777) (lf 138001997414432) (lf 62128917192777) (lf 62128917192777)) (node (lf 17249018049) (lf 108857557303328) (lf 17249018049) (lf 17249018049))) (node (node (lf 10403094675) (lf 1035913683316555804) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 8265060189303468556360) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 138003608961118) (lf 1794139) (lf 1794139)) (node (lf 83572212318232) (lf 7453367415764194721854) (lf 83572212318232) (lf 83572212318232))) (node (node (lf 101715094462601) (lf 864790088797077556) (lf 101715094462601) (lf 101715094462601)) (node (lf 1153027620231119024) (lf 8855473099850629562452) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16040911047) (lf 7305703361494888349704) (lf 16040911047) (lf 16040911047)) (lf 100064887128118)) (node (node (lf 10773132750418740527108) (lf 8486367065097252634678) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933166948361) (lf 1130525561388253192) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507057660081) (lf 693635712381304852) (lf 132507057660081) (lf 132507057660081)) (lf 7822122132363240767512))) (node (node (node (lf 1188989885655097348) (lf 8855464059666025971736) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 16040452267) (lf 1117012562409111610) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 1130512369127571492) (lf 1728595) (lf 1728595)) (node (lf 3195157) (lf 8781505954281794551846) (lf 3195157) (lf 3195157))) (node (node (lf 83417800140907063963435012) (lf 1008900880973905964) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101717107974297) (lf 8412724213885960978504) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101321435) (lf 1130534361642156102) (lf 15101321435) (lf 15101321435)) (node (lf 810733703893778460) (lf 891820484265033796) (lf 810733703893778460) (lf 810733703893778460))) (node (node (lf 981871590655615114) (lf 8486403092794760036404) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 15235375299) (lf 1117012562409242714) (lf 15235375299) (lf 15235375299)) (node (lf 16712081637) (lf 8781505937789120135176) (lf 16712081637) (lf 16712081637)) (lf 954868683447631936)) (node (node (lf 161631833481250) (lf 918834386655871030) (lf 161631833481250) (lf 161631833481250)) (node (lf 58829979607107) (lf 1103492968776024076) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056439) (lf 82469277925398) (lf 2056439) (lf 2056439)) (lf 7084360455804573614104))) (node (node (node (lf 112711552835717) (lf 8043600157037493141532) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953460909) (lf 8412616123096857378880) (lf 12953460909) (lf 12953460909)) (node (lf 48384216432660) (lf 1130500274902138922) (lf 48384216432660) (lf 48384216432660)) (node (lf 3309863) (lf 101166881636400) (lf 3309863) (lf 3309863))) (node (node (lf 117110136283269) (lf 7822338316140471222316) (lf 117110136283269) (lf 117110136283269)) (node (lf 136902151184537) (lf 8265096220299510841420) (lf 136902151184537) (lf 136902151184537)) (node (lf 53332220182560) (lf 5534689829625983565832) (lf 53332220182560) (lf 53332220182560)) (lf 819749699509993516)) (node (node (lf 10671579287) (lf 8855419039062914973748) (lf 10671579287) (lf 10671579287)) (node (lf 125908377247941) (lf 1117018059967381604) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175177933) (lf 7010429357724455305228) (lf 16175177933) (lf 16175177933)) (lf 1080973871060746312)) (node (node (lf 11879637129) (lf 8855446061760190873654) (lf 11879637129) (lf 11879637129)) (node (lf 43985633099788) (lf 134702523662358) (lf 43985633099788) (lf 43985633099788)) (node (lf 991351) (lf 7010528444612839030810) (lf 991351) (lf 991351)) (lf 8855256894083166552088)))) (node (node (node (node (lf 1335443) (lf 7822320290746845429784) (lf 1335443) (lf 1335443)) (node (lf 1342130966965346338) (lf 1080969471201902650) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 16040730831) (lf 1130534358689366042) (lf 16040730831) (lf 16040730831)) (node (lf 2105589) (lf 107764488110112) (lf 2105589) (lf 2105589))) (node (node (lf 663565) (lf 9150539909450900865052) (lf 663565) (lf 663565)) (node (lf 3557179428) (lf 8486511185782886891584) (lf 3557179428) (lf 3557179428)) (node (lf 53332287332377) (lf 1130534360165761072) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244399) (lf 936857586492899398) (lf 3244399) (lf 3244399))) (node (node (lf 18143619768341) (lf 1035922479409578028) (lf 18143619768341) (lf 18143619768341)) (node (lf 864796144030826654) (lf 8855419056655101018196) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 55531914428452) (lf 882780298318970888) (lf 55531914428452) (lf 55531914428452)) (lf 1116991672695062580)) (node (node (lf 11476967587) (lf 981884780365168694) (lf 11476967587) (lf 11476967587)) (node (lf 15503777987) (lf 138001058430984) (lf 15503777987) (lf 15503777987)) (node (lf 7584202832) (lf 855760900920426508) (lf 7584202832) (lf 7584202832)) (lf 1080989263955099748))) (node (node (node (lf 10000375941) (lf 8855392002071987912728) (lf 10000375941) (lf 10000375941)) (node (lf 130303739076749) (lf 1117004865827602490) (lf 130303739076749) (lf 130303739076749)) (node (lf 132505178595533) (lf 138002668584992) (lf 132505178595533) (lf 132505178595533)) (node (lf 1157561459784024256) (lf 130849266401312) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 12013723795) (lf 9150666010240467468316) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091751) (lf 9150503904843137646664) (lf 105015777091751) (lf 105015777091751)) (node (lf 51683154083866) (lf 1130514569895690302) (lf 51683154083866) (lf 51683154083866)) (node (lf 954846692946640920) (lf 7674737351848366751806) (lf 954846692946640920) (lf 954846692946640920))) (node (node (lf 828746454143238280) (lf 1116991671687921716) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1597507) (lf 9150666041026793046100) (lf 1597507) (lf 1597507)) (node (lf 127008828350631) (lf 855785093397463048) (lf 127008828350631) (lf 127008828350631)) (lf 1116992772475125814)) (node (node (lf 125905692565667) (lf 7527172402059630149686) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490512069) (lf 1103466580496564236) (lf 13490512069) (lf 13490512069)) (node (lf 9445818464107209818288) (lf 81369766297620) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 702645111867277336))) (node (node (node (lf 900803497552822404) (lf 9150666008041444212760) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8781505959783715651750) (lf 1117015860944044090) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916739) (lf 134702523793446) (lf 14295916739) (lf 14295916739)) (node (lf 3277079) (lf 936849888971980842) (lf 3277079) (lf 3277079))) (node (node (lf 99516339626131) (lf 7822284272944942678060) (lf 99516339626131) (lf 99516339626131)) (node (lf 136902151184567) (lf 9150593976835685220424) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101321375) (lf 1130525565817438282) (lf 15101321375) (lf 15101321375)) (node (lf 864776899690758172) (lf 1071964470836396100) (lf 864776899690758172) (lf 864776899690758172))) (node (node (lf 18143888236565) (lf 8265060178308352278580) (lf 18143888236565) (lf 18143888236565)) (node (lf 55530505183301) (lf 8855464099248444571744) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876169) (lf 882780299661443080) (lf 1876169) (lf 1876169)) (lf 105562445267008)) (node (node (lf 11745419427) (lf 8412670160794827784246) (lf 11745419427) (lf 11745419427)) (node (lf 120410416455883) (lf 1130534357749841932) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056419) (lf 936849887629803542) (lf 2056419) (lf 2056419)) (lf 8264952076524132401176))) (node (node (node (lf 918828891447050372) (lf 981870486714007580) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1080969475564880044) (lf 9150485886046581620800) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1098995421161226388) (lf 1130512369530224682) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3244331) (lf 8781505959779352690736) (lf 3244331) (lf 3244331))) (node (node (lf 7822230218758660702340) (lf 8265096202707324796972) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638576050203) (lf 8412697194487219961932) (lf 34638576050203) (lf 34638576050203)) (node (lf 17181712606) (lf 666607517547266056) (lf 17181712606) (lf 17181712606)) (lf 954857688331354156)) (node (node (lf 14966579351) (lf 1008905279691817012) (lf 14966579351) (lf 14966579351)) (node (lf 8412670172896167502018) (lf 9150666050922397696102) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906480301) (lf 693631310576697356) (lf 15906480301) (lf 15906480301)) (lf 1117004866834595916)) (node (node (lf 1368201) (lf 8855464076158700388406) (lf 1368201) (lf 1368201)) (node (lf 114912724082829) (lf 1130517865746268182) (lf 114912724082829) (lf 114912724082829)) (node (lf 974903) (lf 936849887898239002) (lf 974903) (lf 974903)) (lf 918817891968040984))))) (node (node (node (node (node (lf 1138821) (lf 83569997725720) (lf 1138821) (lf 1138821)) (node (lf 1515685) (lf 1080963973644107830) (lf 1515685) (lf 1515685)) (node (lf 114912724033677) (lf 1130494776270176282) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577781943) (lf 8781505947684724785178) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695883) (lf 8855301932278463594524) (lf 1695883) (lf 1695883)) (node (lf 3557187603) (lf 8412670166292385923136) (lf 3557187603) (lf 3557187603)) (node (lf 14966907031) (lf 134702523875376) (lf 14966907031) (lf 14966907031)) (node (lf 3162439) (lf 8191246178216592326704) (lf 3162439) (lf 3162439))) (node (node (lf 152833727062034) (lf 8265123224305089069100) (lf 152833727062034) (lf 152833727062034)) (node (lf 1564735) (lf 9150593979034708475980) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 7674521149379438624776) (lf 7181475939) (lf 7181475939)) (lf 1116987274648551468)) (node (node (lf 53330676293661) (lf 9150611980239078457396) (lf 53330676293661) (lf 53330676293661)) (node (lf 8412670172896167501956) (lf 1130485978969063432) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7449960551) (lf 765688905285763084) (lf 7449960551) (lf 7449960551)) (lf 1117009264881107028))) (node (node (node (lf 1409359877) (lf 8855337958876459368472) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 1026930672914726970) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 138000520839200) (lf 16040714439) (lf 16040714439)) (node (lf 7449862207) (lf 122058139484192) (lf 7449862207) (lf 7449862207))) (node (node (lf 663585) (lf 9150566931048665137180) (lf 663585) (lf 663585)) (node (lf 99517816152213) (lf 8855464081656258527296) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287234073) (lf 138001998348358) (lf 53332287234073) (lf 53332287234073)) (node (lf 702645113813434392) (lf 114361558040656) (lf 702645113813434392) (lf 702645113813434392))) (node (node (lf 48929945346057) (lf 9150666019036560490540) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362584096) (lf 8855446078252865290324) (lf 4362584096) (lf 4362584096)) (node (lf 15369543845) (lf 1071931485487104008) (lf 15369543845) (lf 15369543845)) (lf 900819990092513334)) (node (node (lf 15235080355) (lf 1080963973643714614) (lf 15235080355) (lf 15235080355)) (node (lf 48933166964805) (lf 1130512367248523272) (lf 48933166964805) (lf 48933166964805)) (node (lf 17248952559) (lf 828744804740546580) (lf 17248952559) (lf 17248952559)) (lf 136348502524010))) (node (node (node (lf 13221798021) (lf 8412724187497681911832) (lf 13221798021) (lf 13221798021)) (node (lf 1062946280693858444) (lf 1080980466318344250) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132506252353741) (lf 138004682096672) (lf 132506252353741) (lf 132506252353741)) (node (lf 3260675) (lf 8781505953182282924068) (lf 3260675) (lf 3260675))) (node (node (lf 29139004465171) (lf 9150395803058917769260) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651925158) (lf 954873079279550536) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126021967331868874) (lf 1103496271069052996) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1026904286984699928) (lf 936853182003937342) (lf 1026904286984699928) (lf 1026904286984699928))) (node (node (lf 1270046982634954770) (lf 864790091615698996) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 13624713411) (lf 1026940568922259546) (lf 13624713411) (lf 13624713411)) (node (lf 15504023753) (lf 101164197281800) (lf 15504023753) (lf 15504023753)) (lf 123154631229498)) (node (node (lf 12148056197) (lf 900819988146356278) (lf 12148056197) (lf 12148056197)) (node (lf 114912455598217) (lf 1130496974353940492) (lf 114912455598217) (lf 114912455598217)) (node (lf 811059) (lf 891813891221798932) (lf 811059) (lf 811059)) (lf 7379472332187444281368))) (node (node (node (lf 1155085) (lf 8043591149838238384156) (lf 1155085) (lf 1155085)) (node (lf 7583834161) (lf 1117019159478976570) (lf 7583834161) (lf 7583834161)) (node (lf 14698569923) (lf 1130512369261789222) (lf 14698569923) (lf 14698569923)) (node (lf 3277089) (lf 855777393594843178) (lf 3277089) (lf 3277089))) (node (node (lf 117108525703317) (lf 7527172396562072010796) (lf 117108525703317) (lf 117108525703317)) (node (lf 106115288703129) (lf 1035937872572366920) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332690018385) (lf 1130534362313244752) (lf 53332690018385) (lf 53332690018385)) (node (lf 85771235967004) (lf 1071971067906162768) (lf 85771235967004) (lf 85771235967004))) (node (node (lf 15944663597068) (lf 8265096207105371308084) (lf 15944663597068) (lf 15944663597068)) (node (lf 117111747289283) (lf 1080987063388291168) (lf 117111747289283) (lf 117111747289283)) (node (lf 1117024664420122824) (lf 936823495189987336) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 954873081225707592)) (node (node (lf 15503646887) (lf 8412697182392592056374) (lf 15503646887) (lf 15503646887)) (node (lf 981897982156300426) (lf 1130514567077117972) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1728691) (lf 738675003700281370) (lf 1728691) (lf 1728691)) (lf 819738698957897752)))) (node (node (node (node (lf 1138823) (lf 7822284261949826400280) (lf 1138823) (lf 1138823)) (node (lf 1450121) (lf 918839882200645690) (lf 1450121) (lf 1450121)) (node (lf 936861435992506508) (lf 138001058578458) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8121139288) (lf 101166210138144) (lf 8121139288) (lf 8121139288))) (node (node (lf 1433759) (lf 9150485866255372320796) (lf 1433759) (lf 1433759)) (node (lf 12282405043) (lf 9150539929242110165056) (lf 12282405043) (lf 12282405043)) (node (lf 122059885166742) (lf 1130511270421233712) (lf 122059885166742) (lf 122059885166742)) (node (lf 3342663) (lf 891817192172601406) (lf 3342663) (lf 3342663))) (node (node (lf 10268893331) (lf 9150566939844758159404) (lf 10268893331) (lf 10268893331)) (node (lf 4228341815) (lf 9150611993433217990732) (lf 4228341815) (lf 4228341815)) (node (lf 15369789603) (lf 828747002958528520) (lf 15369789603) (lf 15369789603)) (lf 864790093561856052)) (node (node (lf 10625756967207516209176) (lf 1080962874132480052) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1468229558448218178) (lf 1103472077786349576) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 131957436235950) (lf 828755799320117260) (lf 131957436235950) (lf 131957436235950)) (lf 119856096428122))) (node (node (node (lf 2483200005) (lf 8412634115505134338072) (lf 2483200005) (lf 2483200005)) (node (lf 26941055082509) (lf 1117002666804314170) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750395977) (lf 134703328296992) (lf 53331750395977) (lf 53331750395977)) (node (lf 7382745150) (lf 1071961172301299744) (lf 7382745150) (lf 7382745150))) (node (node (lf 1812111379) (lf 9150593952646429409308) (lf 1812111379) (lf 1812111379)) (node (lf 9002839869819446395028) (lf 1080969471202246720) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691792317210304249880) (lf 138002669437008) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 810731504870522904) (lf 130854232637528) (lf 810731504870522904) (lf 810731504870522904))) (node (node (lf 48930482233353) (lf 8043600170231632674868) (lf 48930482233353) (lf 48930482233353)) (node (lf 141300197744817) (lf 8855464092651374805076) (lf 141300197744817) (lf 141300197744817)) (node (lf 61029808136231) (lf 7674593206973476683784) (lf 61029808136231) (lf 61029808136231)) (lf 981884783653765174)) (node (node (lf 1351717) (lf 8043645207327418089526) (lf 1351717) (lf 1351717)) (node (lf 48933166964745) (lf 1130517864806744072) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507191877809) (lf 6493947549655459119124) (lf 132507191877809) (lf 132507191877809)) (lf 6715317487938654404632))) (node (node (node (lf 1368199) (lf 9150593950447406153752) (lf 1368199) (lf 1368199)) (node (lf 16040468655) (lf 1035947767908483130) (lf 16040468655) (lf 16040468655)) (node (lf 1080987069898670284) (lf 1130507971080994852) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3211529) (lf 101166210547750) (lf 3211529) (lf 3211529))) (node (node (lf 29138736029701) (lf 9150404810258172526636) (lf 29138736029701) (lf 29138736029701)) (node (lf 9076653868811560468630) (lf 8486484168583169130568) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 1103496271203270726) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1116976279532273688) (lf 1071961172301512766) (lf 1116976279532273688) (lf 1116976279532273688))) (node (node (lf 120407194820755) (lf 7822320306140008218676) (lf 120407194820755) (lf 120407194820755)) (node (lf 14161600707) (lf 8855473103149164445786) (lf 14161600707) (lf 14161600707)) (node (lf 1974503) (lf 7305766411889671651336) (lf 1974503) (lf 1974503)) (lf 136348770959418)) (node (node (lf 125905692565637) (lf 8043699250522946633782) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 1103489670241091596) (lf 1663051) (lf 1663051)) (node (lf 2056437) (lf 828747003898052630) (lf 2056437) (lf 2056437)) (lf 8486276976612030644248))) (node (node (node (lf 42334217805837) (lf 819740897981153308) (lf 42334217805837) (lf 42334217805837)) (node (lf 132503030849709) (lf 7527172407557188288576) (lf 132503030849709) (lf 132503030849709)) (node (lf 48384216547396) (lf 137999850078246) (lf 48384216547396) (lf 48384216547396)) (node (lf 3211559) (lf 891813893100847152) (lf 3211559) (lf 3211559))) (node (node (lf 99516339626117) (lf 8486403088396713525292) (lf 99516339626117) (lf 99516339626117)) (node (lf 136901614280857) (lf 1117002666804592712) (lf 136901614280857) (lf 136901614280857)) (node (lf 53332622901328) (lf 828739306377019400) (lf 53332622901328) (lf 53332622901328)) (lf 810742499986800684)) (node (node (lf 10537353356) (lf 9150539922645040398388) (lf 10537353356) (lf 10537353356)) (node (lf 125907840344261) (lf 8855473108646722584676) (lf 125907840344261) (lf 125907840344261)) (node (lf 60480320978986) (lf 666609712812425228) (lf 60480320978986) (lf 60480320978986)) (lf 109960223342664)) (node (node (lf 11208532105) (lf 9150566945342316298294) (lf 11208532105) (lf 11208532105)) (node (lf 44535388921925) (lf 1130494776001740822) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007253) (lf 855768595756744730) (lf 2007253) (lf 2007253)) (lf 8264961083723387158552)))) (node (node (node (node (lf 1204363) (lf 8855301930079440338968) (lf 1204363) (lf 1204363)) (node (lf 58827831877675) (lf 1026926274868150330) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448523) (lf 1130514567479771162) (lf 14027448523) (lf 14027448523)) (node (lf 2056411) (lf 909823886718533664) (lf 2056411) (lf 2056411))) (node (node (lf 106505) (lf 8043735265026314502172) (lf 106505) (lf 106505)) (node (lf 12282388627) (lf 8855419045659984740416) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568218308758) (lf 1130517867491098672) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3277145) (lf 891820490707484740) (lf 3277145) (lf 3277145))) (node (node (lf 12282224791) (lf 9150593961442522431532) (lf 12282224791) (lf 12282224791)) (node (lf 105565935550638) (lf 9150666036628746534988) (lf 105565935550638) (lf 105565935550638)) (node (lf 1876069) (lf 747672307484590088) (lf 1876069) (lf 1876069)) (lf 981883684142137396)) (node (node (lf 2886000675) (lf 900819985864540214) (lf 2886000675) (lf 2886000675)) (node (lf 13893181639) (lf 1103478674856214536) (lf 13893181639) (lf 13893181639)) (node (lf 131407076245678) (lf 1071957875780075532) (lf 131407076245678) (lf 131407076245678)) (lf 1080987065200279648))) (node (node (node (lf 10000343173) (lf 8265096191712208519192) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292621) (lf 1035940071326974010) (lf 97318390292621) (lf 97318390292621)) (node (lf 6510223433) (lf 134703730999328) (lf 6510223433) (lf 6510223433)) (node (lf 17248952545) (lf 936859778536783904) (lf 17248952545) (lf 17248952545))) (node (node (lf 12013707411) (lf 8855473069064303984668) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 8412634141893413404744) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909840411) (lf 138004682702958) (lf 52232909840411) (lf 52232909840411)) (node (lf 864774700399067160) (lf 7674728344649111994430) (lf 864774700399067160) (lf 864774700399067160))) (node (node (lf 828746454143238280) (lf 900818886352912436) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 140750441922744) (lf 9150621005030519259220) (lf 140750441922744) (lf 140750441922744)) (node (lf 16040911015) (lf 7453277314084833198088) (lf 16040911015) (lf 16040911015)) (lf 1080963975187660854)) (node (node (lf 11611185315) (lf 864791191127326774) (lf 11611185315) (lf 11611185315)) (node (lf 48933703852041) (lf 1130534357481406472) (lf 48933703852041) (lf 48933703852041)) (node (lf 17248952529) (lf 765693303332274196) (lf 17248952529) (lf 17248952529)) (lf 8264843990133075312664))) (node (node (node (lf 10268778629) (lf 9150611964845915668504) (lf 10268778629) (lf 10268778629)) (node (lf 12819226791) (lf 1026943867054456890) (lf 12819226791) (lf 12819226791)) (node (lf 6107603027) (lf 1130514568150859812) (lf 6107603027) (lf 6107603027)) (node (lf 3162391) (lf 7674728331454972461094) (lf 3162391) (lf 3162391))) (node (node (lf 83418980732527781374738436) (lf 94565114003500) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 136901614297269) (lf 8486511190180933402696) (lf 136901614297269) (lf 136901614297269)) (node (lf 123710025195727) (lf 1103496271471706186) (lf 123710025195727) (lf 123710025195727)) (node (lf 810733704162213916) (lf 909834882774548548) (lf 810733704162213916) (lf 810733704162213916))) (node (node (lf 981870491076804746) (lf 900818888634728500) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 8338874188302428700867) (lf 9150666044325327929434) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1974501) (lf 7305793433487435923464) (lf 1974501) (lf 1974501)) (lf 981890281211904064)) (node (node (lf 161635054706722) (lf 8855355989767643299894) (lf 161635054706722) (lf 161635054706722)) (node (lf 1486237360156401730) (lf 1130514566540247052) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 2023651) (lf 1071939182068498454) (lf 2023651) (lf 2023651)) (lf 7379508360984463310872))) (node (node (node (lf 112711552966797) (lf 8486322014807327686684) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686381) (lf 8486403099391829803072) (lf 16174686381) (lf 16174686381)) (node (lf 117112149942421) (lf 134702523826218) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326247) (lf 1071957878195994672) (lf 3326247) (lf 3326247))) (node (node (lf 6641530511650192507012) (lf 8412634126500250615852) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16711622809) (lf 954875278302806092) (lf 16711622809) (lf 16711622809)) (node (lf 141302345490641) (lf 666607513789169672) (lf 141302345490641) (lf 141302345490641)) (lf 900814492802809900)) (node (node (lf 12819095707) (lf 9150566944242804670516) (lf 12819095707) (lf 12819095707)) (node (lf 117111747289221) (lf 9150666049822886068324) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175177901) (lf 666609716570521612) (lf 16175177901) (lf 16175177901)) (lf 1117002667811340360)) (node (node (lf 1450151) (lf 9150593966940080570422) (lf 1450151) (lf 1450151)) (node (lf 42336164282380) (lf 138001058545686) (lf 42336164282380) (lf 42336164282380)) (node (lf 8121147495) (lf 765696604954247194) (lf 8121147495) (lf 8121147495)) (lf 9150404799263056248856)))) (node (node (node (node (lf 1597587) (lf 8265042148516679974936) (lf 1597587) (lf 1597587)) (node (lf 783720904639398026) (lf 1116998268757737530) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13893198023) (lf 137999715434528) (lf 13893198023) (lf 13893198023)) (node (lf 2105581) (lf 108863999754272) (lf 2105581) (lf 2105581))) (node (node (lf 270345) (lf 8265123215508996046876) (lf 270345) (lf 270345)) (node (lf 3557179412) (lf 8855446067257749012544) (lf 3557179412) (lf 3557179412)) (node (lf 66526426865737) (lf 134702926594110) (lf 66526426865737) (lf 66526426865737)) (node (lf 3285391) (lf 108863999901766) (lf 3285391) (lf 3285391))) (node (node (lf 13745439023113) (lf 8855473077860397006892) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015575691422) (lf 9150566961834990714964) (lf 105015575691422) (lf 105015575691422)) (node (lf 6778552356) (lf 891787497707929608) (lf 6778552356) (lf 6778552356)) (lf 1116991672963498036)) (node (node (lf 12013838499) (lf 1008906378532044854) (lf 12013838499) (lf 12013838499)) (node (lf 15503843527) (lf 1130507969201946632) (lf 15503843527) (lf 15503843527)) (node (lf 7584202800) (lf 8781505939988143390732) (lf 7584202800) (lf 7584202800)) (lf 1080989264223535204))) (node (node (node (lf 11074117765) (lf 9150539907251877609496) (lf 11074117765) (lf 11074117765)) (node (lf 792728653582860428) (lf 1008922871206674490) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123709085573321) (lf 16442392608) (lf 123709085573321) (lf 123709085573321)) (node (lf 3187075) (lf 936849888569327652) (lf 3187075) (lf 3187075))) (node (node (lf 12013756563) (lf 7379508371979579588652) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091735) (lf 8043735289215570313288) (lf 105015777091735) (lf 105015777091735)) (node (lf 51683154018330) (lf 1130517868430622782) (lf 51683154018330) (lf 51683154018330)) (node (lf 981868290710913048) (lf 891817185730150462) (lf 981868290710913048) (lf 981868290710913048))) (node (node (lf 101165338640520) (lf 7379562419573154644020) (lf 101165338640520) (lf 101165338640520)) (node (lf 4765294659) (lf 8486511200076538052698) (lf 4765294659) (lf 4765294659)) (node (lf 135805189808295) (lf 882806691161735176) (lf 135805189808295) (lf 135805189808295)) (lf 105562444922938)) (node (node (lf 125906229436579) (lf 7822320307239519846454) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027399367) (lf 1130488178260787212) (lf 14027399367) (lf 14027399367)) (node (lf 974947) (lf 6493992585651732906004) (lf 974947) (lf 974947)) (lf 8855139800492854706200))) (node (node (node (lf 1155211) (lf 774704901707366428) (lf 1155211) (lf 1155211)) (node (lf 1450033) (lf 1080989262411497530) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 138001058676774) (lf 14295916691) (lf 14295916691)) (node (lf 3293463) (lf 101166478983210) (lf 3293463) (lf 3293463))) (node (node (lf 117108525670547) (lf 8043645201829859950636) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416639129) (lf 8486529204579442917448) (lf 12416639129) (lf 12416639129)) (node (lf 14967070927) (lf 1130534361910591562) (lf 14967070927) (lf 14967070927)) (node (lf 954848891969896476) (lf 936857580050448454) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 18143888236557) (lf 918833287144243252) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042054213) (lf 9150612004428334268512) (lf 55531042054213) (lf 55531042054213)) (node (lf 16712081609) (lf 8781532959386884407304) (lf 16712081609) (lf 16712081609)) (lf 1080969472745799744)) (node (node (lf 12282290339) (lf 8486457137089800208438) (lf 12282290339) (lf 12282290339)) (node (lf 120410282221763) (lf 1130488178797658132) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056403) (lf 101165136805910) (lf 2056403) (lf 2056403)) (lf 8486313005409049673752))) (node (node (node (lf 918828892453707914) (lf 1116978477548388380) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1466419) (lf 7822338327135587500096) (lf 1466419) (lf 1466419)) (node (lf 134154714382484) (lf 1130514568553513002) (lf 134154714382484) (lf 134154714382484)) (node (lf 3260715) (lf 7674728336952530599984) (lf 3260715) (lf 3260715))) (node (node (lf 7822230220957683957892) (lf 8412670155297269645356) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34088820293674) (lf 8855419052257054507084) (lf 34088820293674) (lf 34088820293674)) (node (lf 140752589668560) (lf 675614713043927048) (lf 140752589668560) (lf 140752589668560)) (lf 981879286095626284)) (node (node (lf 14966841503) (lf 8855446060660679245876) (lf 14966841503) (lf 14966841503)) (node (lf 7822338331541218279556) (lf 1117024657037197418) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1957999) (lf 6272586616372495335436) (lf 1957999) (lf 1957999)) (lf 1117004867103031372)) (node (node (lf 12416589989) (lf 9150611981338590085174) (lf 12416589989) (lf 12416589989)) (node (lf 130305886871749) (lf 1130534358420930582) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986798647) (lf 101165405241370) (lf 7986798647) (lf 7986798647)) (lf 954846689523875864))))))
set_option maxRecDepth 524288 in
private def p29283 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x82462bc0a117112de60cb8b788a5b3ea47c7852d12170294610452d9ef60f2c183852d121618b25bcc21b0cf219ec31f86430d0619bc7b782b5062e0c842c2826892170f2c7bd852d0c8a15ac30b84b70b0a2d4c2b0860d16a919163228fa8916f00fc03c43cb9f523e3c1e585890c8b0294611458980c6094c1108fb702f6186c30c8209042209041298f66879705ec1e584871eda3dec7d48f8f0b121a6c2b5869d180e1914638469d832e3ec410d866f0d4a19ea322cf7b1f1e3ea41e5817b0b121a6c2b582150c36185c25b890b0482081c1048f968b1309942438f6d0d3615ac2c4869d0c8a19c445b8fb118e122de30b8b790a9e22dc5a64b798c2e2d4c45bcfb1096e301a34dc6171e5e3f0a1e5cf7b1f523e3c30d86190bba17542a083cb1f723f0402f88b7044e08a41328b790b7a155c7be869b0ad6085c6668c57145200fc104807d1756101c1d48cc48d372b9c2c48b6d0d361a7432186450d2219c47d88c6718d20d0c1ec835d0a3d2de67d38b78916f3f047dc8f8f02f63db47bd8fa9116e301c0cb8fb10cde190c33d821b0ad6305c7be891f8152306245bc61b1f720f2c7c785d50bba15047bd8fa90c32247c2de88b70b3631ac0cb8fb10cde190c33d8583043522de0bd8f6d116e3ebc7ca491f8c363ee410a891f048206bc0e28fc107963e3c2ea85dd0a8205ec7b68f7b1f520c1c7be8fc71f9231a40cb8fb10cde190c33d821b0b0622dc7d78fc49f93185c2b58ae714c62d345b681450a3e22d41ae807716213f1e30d82150482185c2b082091f8a15ac5a68b7b096e3d3a7e2c0a11755247e7e08fb91f1e17542ee85411f523dec30d8619123a247c2b585bd1efa3f0e0528c389f833ea47dfc09b014a2f0a7dccf8f1f523efc7dc8fb780c6094c1108fb71f153efe0bd86191f7e094c18d831f057e0cea7dfc3cb02f63db47d4861b1f5e08241208bc710d3017c01a807890c3218443481b311613ef62c18a62916f185c5a78a65028a22da7d7c04d1f5e0174098816c9f5f00d401b817087973ea41e58f8b1ee63ebc5e3c09b178d3ebe7c78faf1f51247e48e8583123d0f2e7d483cb1f753df620b8f7c9f7702940508b8c9f7302845ca4fb780be05ec1298221063e08e415f82128c9719d434c868c8797017c1d18f8f1f5202940548fb31f6e0f2c6358cd11f6219d4325868d07213ede0bd804d1f6e106c04a825318453ede0bd804d190231ac6688253063e025415a842103b2336433a83430c961a341c64fb5832208927d9c5df0baa12327d7c0a51f5e30847d8c19703ad3ebe05286750c961a3461a83a307213eb60538c269f43106c7be8c93090e32442978fa09efb017c30b8f7c9f533ea47cd4fab813e309a7d4c21119113e9e10b8a649f4b18642f085d505963e8e19d83169f430d0c1c94f9f803a08927b6c0611ed93e3e7c78f9f191207f47cb4f9f83f23e6c04d8f9d9786027c5c14f9b984e027c5cc4f998d42196a557caaf0b0e2aaa7cbc0a117393e3e0f88f8e9f2b02a40508bae9f1f095c30c8f8f1f2a312c0528c1e9f2b3e54613809f173207e46444f959ef6095c02f8f931f2e05dc0bf80910c360904114805f0c2e02940548f95187a3df461c4f9783f631e2332c69f0cc93e5630b856b1216029460184b718893e4e0d182249f230cb415ec2bd062d3e3e18f831b057a0cea336c6a30cd93e3618f831b05b20cea7c5c61b1f0f090c123806304a63e1a7c4c2471f0f067411246878d461a1a7bdcf7b196d3e1630b815580c205527b4c5e10baa013402782cb1ed13dee6238f7b193a082c04f8bb69f0705dc7b04f8183aa3dfe32e869f0ce5195635286549ee7018c7b94f7d87fa0f9a78ec0651e393dee0528c469ef3197c0cb81d51eef192c33a4f758a0e15b27b6c6171ed93dce12982209ee301847b64f6f832e07527b6c0bb02b13dae01e80789ed30224045831e9ecf0cec18d4f658bf618aa7b1c1c91e593d8630b8f5f80c205627aec5df0baa0e8421284908633177c2ea8492862f0c6404783169eb7096c2cb809106353d66252860a9eaf17bc1b684789eab17bc30a41a5834a069c2f44f5382260b2a7a8c14502c93d3e2fa862c9e9717c47a54f4d84be0c927a5c28f05593d2630185eb0c6a0b7430a4f478bf618b27a2cf1f00453cf62f584591e793d0e22b84bc9e8317f43164f3f83160c9a79ec0f308f53cee073816c9e7317bc22c80e708f53cde061829e9e6b18d42f582f30c2916962d286229e67007400f85149e63094410f4f2f80ca107c1a683ea9e5b17c417282aa9e5714cc2f44f2980a218141d04f2780a2107c792c3a11e4714cc29c85e89e43021c04680229e3f067c0d085e8891f18142478051083e0e8278ec42107d53c6e21480949e33175c2f184909e2f02cc07c4495892a17642474f158c321402789c4f70c453c4620d84509e1f2eac25b8bb49e1b18ec3114f0b8922123c3028f09883201441dd834507410f0620c83c09e0f106c2714f0580960f1c02e43c187821142781c46308ca179c2e882ab1e0307440df80228c1f12a43074eff8bbe17443114efd87a612ea77dc5df0ba23be62be86229def179c2ec82df03ce0b2a260c3d3098110fe21f80949deb17d43064ef38bf2183a778c45d08be008a777c2630b453bb6144830905fd3bae0d1825103d13ba62188435160d) (ReplayFast.packedGroup 6 0x3f561868fd49faf185c4d7830f14253f4604f8c44820b04147c9809f03f630aa7e7c56b1f6b027c6114f6f8122023c29bc5370b2d04167b68fd300a6041404f8fbb184d2f8604780831ede07547da8c22820b3f44047809f012e2f0c7e78fb717c2308c08f80ad1ede3dfc0824fd58c2e0c2c4ce4fd19fa23db47e9c09f17d93f460bb82b71fa1322e64582b717e53f36126828a9f3302c417e82b7028e315c7cc86629f97247c50d46818d321a0211ac19d04693f1e0ce82428d1f02cc7ca46858d0a1a3a7dbc05f046e08827d4c24f0b5716ac2c94f93813e30827c6cc7505fa322a128c06304a108d603182350445315e0588104989f05dc60dc24d06352c265a283d31611304e7b080b502e52fae18583249247092411248b78bea3d6211dc05f047622da128c1a304a20892470c68100061a6432445cf8bbe1232146c5af0b2507b6141829e81ab035414685cf124607b461680a51915235e0fd8ca0919708445cf41ed9eda186446581ed11c11c16103824683db1c142f085d50c360b3c16481e31f2607b416c824111ad232e38285e10baa186c19088d7123e0b3c16481e31f26232a48fc321123e2faa470c33917f1235e46b830b11c12fe648f8a1a8e0b186c031805f04861c12491cc03051a029460545cf851a173c7b38c0a919707b4120428d81aa17842ea828d1f92232c7b683d902ee1a6c18d82cb04ea09ec0f389230b1e3f1c48e48cb81aa0a344658317065a303a465c0d5051a3f24465827504f63dcc4918c0903ee301c34e852b17f1232e06a828d1f9217842ea831b02f6232c10682ca9197300c0fa809f171114b60fb82ca851b0a342f085d50a5a30444658275123e08347e64be5841a0b1a465c52d18220a342f085d506160c3c47088cb05b23f3248fc30f061626da296c20d1eda0a342f085d5059214b413a891f119514b62f085d505920a3429689b7123f0c3c650452d851a0c2c650428d8bc2175446b827504d6286c1468fa91eda08341648c12851b0c6c0bb852c81ab17842ea80d5051a2f947e4891f1eda0f640bb869b06360b2c13d81e714d2298c5fcc58f1f8d247e5f2828d01aa14b66078c031f9214b41058fb7123e201a5f2c28d01aa2f947d44beb861a26925f2c5e10baa3db410682c9134a2f945fc8a1a97cb186419b428d81aa17842ea8be517d63db460d8c4f1916315c1468a1a98af186419c4c4f8c320984627428d861a0a344d24c1b9eda17842ea8619066a0b2450d8c13934a2fe61868ca097d7303c60580d517ca30443a582270c2e18645f5808f01262fe46028229045e30245df822304aa002c60e807d0c4e306c2718c1314d2098c627c3391435304e30c861b088e16f25fccc0b040a315a5f5c0d50e96089c1108c090452081c6024be5844e3dcc7e485cf1812303c2968fb717ca201c601891f97d6048c5c4469382f60b2a2e7cfc902ee3e3434d8c8887b33f24145c177063d03562f085d501aa0c1c5fc830505160a2414183d91eda0c2c2e7869303da3f2c16789b68d273db42f085d50c32313a2e7c5e10baa173c7e58f2d059224c22e7c5cf0bc2251c4db82d305550f6611386171812018c1118221001600840ce81a3012609241f58c05180e302c60b822f03aa2efc33a807d0d320fb434983d90682304c203891e9f9b07dc1634bf997f23f341038c0e9f9b30141148c0b1f5308346074bf9861e0c1c1858f6d0bc2175430c8bf9189f0b2419b89b697f33db430c8bf9136e083419c4bf98bc21754146c1fb059d03561808303051a0a241418fcd01aa3ea45c48c0f17cb082c1028c0b0452301206ac22718222e7c7b68bf91fa62f347e78be5185a04747b68bf91f9e2f9408286570cba1a8c34f86530ce603547b7802f18c207bc6274fd3845a08ac627820119153f367e68fd1813e30b27b6c1751ed9035603086171f9e2f9406a815b02ae002403c4fcf80c2185c05a816b02ad3f367d4809f18053f2e16c82e512613ea67e481771f1a3ea418d4fc984b6093410d4fa982ee3db47b585cf0bc217547d4827b04e20cb418f82ad0596079c4c7858f13123f1e2c28f7a9f1b05dc30c825f0436096c7c64fc585123ee618783009f5f0a0c1804fa3981215ac60b4f0f9e1e2e227b3cfaf04be18647d18faf1f72097c10d825b0bc2175430c82cb02f63d9a7e0c4270a6a165a7dcc25f0436186419d831703ce3d6a7dbc17b057e0c7a7b5c0b51f052f7e0418f6a97733edc5ef8bb902ba2efa5efc16302be2f7a7dbcbe1180605845e14faf9f2e096c34d8fa781223e962cb854f0b253e56026817b1f293e5e12f821a9f2b0afc08c4c7185060a72633c1970a5e076a62ac11f02091a6e18d82d9063d19e633c8fa88d070d1c20a46798142026c7ca8f7d1705190e048831e8c7f185c0328f2f07ce2f4c1fe8cd087970f2c7d4421b9f520f2c10d45899dea2ac2296c2f105be0c5a1e5c0a5014209a61088b8c84373e3c7d28f8f0b123e3c296821b18d23e3c7d480a9013631ac7be8bc484370f2c29686451f521a6c7bd852f032e3ea46668c5518ce086c33c867b0c7e190c341866f1ede0ad418b832104d2166c04d8cd11efa2f4a633c5871ef531567bd852f1f5208a41158c5517a608247be8f9496f3185c6038c170a5e3cbc60a452d8c8a05ec7b683cb1f523e3c7bd856b0a5a301c5bc8229180a)) (q (ReplayFast.packedGroup 6 0x195c7b783d101562e5463d8c5917e202c415b810d0cba1a7c33982011892064c0ea4657849e0f447e085d50bbe3f4424b43d187a2195c33a8f6e8d2309c404a4675841e02ac30b85dd0baa2e4c5cf8bab176e0bf42b58a511e1e121c2a08a63174d195e7d486538852109c7d943eb81562e340538bae87a302ac5ca820b18f108761078b9e820b12dc65a40ab843a02ac082809f0146307c7d5421d87a203541f582511f7a08747d5828d1f6a15ac7bd43eb815617842ea83eb1eda3eac29bcc4f1f9a0cb416543eb813e0f44601423597ca2ffa0accc9318ea15ac64e40ab81563eaa084c30d03a902ae1e880d5020a185c5a680ab18223dec0308159003e04242b58cbd07d6105c7de410981561a441248c7a81572d34082853701560944125878d149e01947e940ab8a6e0f440828617046a02ac0328f2f07d6305400f8158815708d45a6853707a2035408286170cea01847b68f8502b21e340ad8011003e02ac05a824912461a642b58c69199a2fec5f38197056e009c08f8cdb0212195c32e86a30d3e194c33980d703b611b42958cc5077a0e8234cc69918fd248e5ff8c8518e60adc7bc8bda8d330f447e780d48ceb0f440828c15149e014451b4235969a14dc1e881050c2e08d41e7806507d6008400f833d1ec230746038b7907261a3434c867512460f447d88c08846b0e245a685d50bbe08d47b68492846b0f4460e8c07182e293c2978343046a0e4c602868d03261a6433a81d68f1b185c3c64a4f87a23dba29bc3d1014614dc049808701aa041430b8a4f17862f340ac801d044a2f142b58be91e5e2f846684be99f7a10646664bcd9832106460a45378126021c1e880d5020a185c20d85370842306466c81590ad600741128c80949f17541c480a301260f4408285df179a2f845274bcd87a22d34049808701aa041430b8be902b20074112809f179a311c2b58c38979b2f346414be987a2035460e8fa31f22025c5df4bdb97fe2fa45ed8c7297cb15ac5f84bdb856e31525e6c62719092d361468fbc949f30647b684968f1b01840ac801101291d0e343864c851b1074146469187a2041430b8c1118f601847cf815887a3027c0508c2707a2027c34843d18142027c61381f7185a04141e880a1012e028c7ea8bdb013e185c3a18bcd1ef6017c7be8cbd0ad61e345278419012a09c41948a94949f31847bd86170bba17542a08cbb0a5e2d323a1c1050c2e0f4461682fd0e8a1d0c0518fd50142025c5ed8a4f012a17842ea8be4949f185c52885dd0baa10642a08a4f0b0e2382616c0a1013e309c04b809f1fc12f961388be519a92f6e30b85dd0baa325c65f8ce717b60bf43138a5119ca15ac2c38cd9149e3cbc2108c2d0a813f567de841d051a3eae0508faa9f7b028c0508c97041a32ba7b4c323142533567ea8fd698fb32743138c9a985b3f7466c4bc39786339c20c8cd4978b320420c8c7c978710742138cd08d230414126831b065a30aa146c24f05191a2634486a50d2128de031824901290f9e03283e68b9f31647c88bc487a304142e783d1013e028404b80a3185a309c5e1824d0636017c61e832d083628da60fc24d183d299630b8a3980ca0faa51bcf69012919ee2cc85851f7a299231fc61b00ce0fc42088a390b0e28da1e8c5cf020a17842ea8307013e028404b80a3184e3f8417e8bc300be0f4433d8fd30c7e30e461a8c21090e3ea41678bed188e3f8e15b8ccb8ad6269233dc41b084a33421e8c09f012e028c5e1805f0142309c7f082fd020a014c30b85dd0baa0e2433d8fd31f523f8c1e885411efa0f9c63584010a5e332c1e68a289fa7013c7e9467b8b9e108433d4fe3871217742ea8fa90a8230e46238c210ad6298a7dbccd919ce15ac7db4fe198463e445e14bdb97b63e446404fdf990a3e445ee467b8146025c05085cf083610a429b8cd9192e2f6c7c88c8105fa15ac0fb8fb6833319ec0cc4fb7871217742ea8fb718d53f76032861707d600547e9c24b0129332e1d783a9199518961918a1a83330bf40cc45cb8c4a172a12cc42904b114de20d842919cd096612c85369fa310a47d445cf8b9e3f427dbc54114c714bc5314f9184923eda60fcc3d17c3019430b841717c20faa470c20d196d173e2ea861711c23cbc2e74c0b80c602525f0c0150129238625b821c8b5f106404a421d813e30e2082c08f012204140508097014608746058bbf18323df41468fdc87a32f747be8ce6843b028404f85af184e08747c88c2a843b027c04b8bc3014630f47be8c390b5e09446118be1188e15ac30b8c2d043a0bf41a08a5118620f442038a38843b027c04b8bc3014630f47be8c390b5e09446118be1188e15ac0508c27185a3f4c17e8c4502fa2fb4058821d03d6307a10ec029032a238410e41998ad612e410e862503313f762d78251020a3dbe06a8fa31839066e2ea85df092d06660cd81990b952f867b785af8122023c5f08593013e02840518c270b5e30f27ecc53519213f4e30b8fd918592f867e9817b17c204140478617013e028404b80a3180630b46228c47184e2f0c61e8fb71efa308c7eccc3905fa15ac25b8a509fa73f645f0cbe102fa3f4a7edc091011e16aa5f0c09f17c23f6c0bf8c2c9f27075432fc6750d32197c0864be19f26027c0828c03056e02c4086865d0d3e19cc5f04fdb82063f662ea85df0921) (ReplayFast.packedGroup 6 0x2ac5db42fb81562ed2146c0ab176509a60558baa84c302ac5d1425981562e32125c0ab170d08d60558b88843b02ac5cf420b8af2188a0fcc1f9041634dc04f8e16841707e405080a51a4107e60fc82111ce108162be824083f308440528e2083b718ec77c419b8afa10320ccc2b718ad043627184610999041603485e10baa04147b68536820b083c06a820b020a01a4126832d063605fc12f83070156185c7878325152904160828f9104160432082c20b01562e542b58105176d01a6034819919120294615419980d20f2a0c8c0ab1f762e6209ac06102f20f5206ac0ab173901a6055821d00d2083c0a180d500c202ac5d58105176e15ac5ca8249044a00747b081790469041614683ea80d302ac0348105171207e46074105820a235c03441058c32041419c806904a206446498c3918fe0c8c17e8a1b026a096466f85830b0e28742a78a18832301a40828619067207f412880ab1732197c12c8198820b01a405581db00d202ac0cd819100d207d408241f38732124a082c0ab176e0fac2dc80ab04a22e5417e856b0c3229a433d81f303ce0cdc082419180d2092c0c884290b55064603480ab0322076e0fa8b9e833707d45d5419180d206440fa83d0832301a4128828d03ea02ac5ca82fd0b9d01a60348c0f015608445c4406980d2056665081098156232a082c2fd0ca502c6212854080d301a40cb80b1011e020c30c806906720414055810909a205f40ac8221040a06445c682111855064605285e10baa0b3c66a84b918b632746458191123e3bf4185899900ee160c2c389a70a9e076a0c8ccd5097209845fc41598bc217541678619067205640528c211846311c5f682b7033505660ac8f8d1f9504260348105032231f2058c069032e01a408281090162029461580ab04d109862b482fb1329064603481050cb20f42058c6190c2e316c6138c9d0c4e326c13085cb09c614040c88625090e2fcc64580b11f2518962ea85df1922124c2978fa10473192c0eb419180c606440c982230472312a2e5cc270836029c64b426181322f22102c0630c363e2411041098c3201a419c81050bba175430d825d0212196c0cc804b04c2017c04a841b084a16f42a085cb05fa02a410245cb990a308c64083230b362aba130c0690cb908167db8cd0833302ac5db8b95171a15ac17e86248213185c2f085d502b2316c63a8f8d193a294450d8627061a066448f8c9b0d4a0b3c337848718ce3242082c069021209547d3806304aa08940098095083a0412084c1090122023c7d2410980d204240cbcfc3192506162fd8628826b185c509861919ba134c27e8a14821301a4084890b18b5042630c80690672172c20e86170cb6138c32e864505fa065c09a8fbb0c7e0294620818504c2086433e86a10ce204220c2c41d14360f4c5078407088e110c618858d141a0e9c29a8c34826b01a42e5865b0c320ce420e861709c6197432282fd00be02ac30d8b99184e326402580350c7e195c0c4818519123e645f9813500ba0814221824100f9195e20e8a1b07a6283c20384470886323c2c68a0d074e3f6231fc0350096017c2f085dd0baa177c32b8cd5059e045408984871e0a0d5c102863e8cbb186c121816f0cc63efc17e80ab1732309c5e4815f10be08b432e8c4a8cc72f1c63a465b8c3201a419c865f0cb6196632c84b7014a311232dc65b1935197e0558617172a2e645c68f0f05fa3da232ec2051911196e25b86598422195e2f085d50c320b1c19a8cd48b9701a4082c105192e029461e410581523eb2034c069020a3f6c7b78f91177e02646014105820a172a31fc1ad0045041608280ab1756082c6554105820a3e44107810d81562e3404c8b82820b17842ea8105059e18fc08646538ad63f2a31fcfdb00d1173e30c84ff0156185c7878bb5175e2e342758a4a8b9702ac10e41db8c2e268c4f4814510ed0436107810c820b175403480911f52178430c817d07a2082c1638337020a33520cdc2fd199504360558b9505fa19d2034c0ab043a01a40318249044a004c7c8819b0b5e083c086419b83b601a40318249044a004c7c885e10baa194c167819b07aa172c66c809d17ad172e30d8f910822018c12482250026195c2ea85dd0a8208542e585cf0c7e082c62f463f856e2ff45dd830f0c7d173e7c882150cb219742e7865b18d5196630b865913d119762978cd117a6196e1f8858713a9196650083d313a5172e673809d1fbd066e329819a85f70bec2e54657821a0f541e846538baa076c2ee854100d2018c1248225003a004c7c882150bc2186c7d983d5082204341058095058e046409884db02e22ee465b86530b9e31bc6358c2109da22441f88caa8ca7329c6158caf196614bc27688aa87ab106c04a43d181562edc11ac6271769076e0348653028f018c12482250026302a086c0ab175e02745c1406981560f4432b8f6f0ce608742f085d5059e0bf40348c6917f6337c0cb80b1056e26942c3865f03b501a617e85e10baa0b3c30b8069021a294411a856b056e31ca086c2fd0cea01a40868c7317de31bc0cc80b10d4a196408381251841043615b820b17ed01a617e86170e4226744d282350ad60f540588c73032e043432e865b0d3e1a84323867f0cc6000c10c8147004a01a4113815b00f22f7234cc86f061a21ea33ac0ab17262e1c7f18bb68ce7))) (q (q (ReplayFast.packedGroup 6 0xa7c388475583da1c2a39cc083002e324c39c81190266030c3a6873f0eaa1b643968725028a115c0b284bd030e134427e87308eab040c14485f90eaa1b7636e830905711d5662f875508ae320464184708e73005c041811902661d3439787590dc51c5e00b8083023204cc649874d0e2e1ce4397878b0dc618ec3accc5f0ead1ce600b8083023204cc3a6873f010e021439c87590dca18ec31b86dd0b261ba41848e950b061b9a3acc087010a018462f81450eb218e431d87970b260c3c3c087948eb3021c04280610eb218dc2c98761061e381c2c1875c8e73021c04280610db21cc40a2863b0c6e1c942c9873906161cd43c0c5831c0d1c5e00b8083023204cc0618c930e9a1cfc38b80ed0f021cb43978457093611c2633c4d309791e062728c9300be01846338781061e1b8c7018e2b02be3672649c06500c2324623084cc98cf0c3c49181450dc2126c633492389ca01940348087010601847018def09d20434491471789ca0194034801701061d3439f8087000e018407f8459099a324438587170dae0514086830f09a6248a648c0c303da1cfa647c289053d1e063c0849b0f151e163c2849b0f29322e2f8862299131cb424d873099071d5424d8758990313f42688c7b861e3d3a633c06300c237fc72f82fd1d251cfe39f86db0e9b017c030816e8e97017c03081708e8b0c1c19b473f8e7e319c63d8087010a020c03280610c3218e431d874d021a164c3a384cb0e8a1d2c26985831d6131ee0418085063e31ea63fc25f0b4131f621685a298f71cfc19b8c6698d7180431a84ce8e7f1cfc635874e8e7f31ec38687210502005c0418119020617e4178873f057131ee00b808305d6046263acdb302c6360a639c15d02be35d2637c1611b191cfe39f830d0e4131ae00b808305ee0462634c4d30e89319e39f87210106021418a8c5f80be317c1868c619b22057c70d4c5f80c20c346fc4c5b8226116423c84910926109442f4c598b0e3d9262bc21705fd315630e8619035706a40d585e890bf0d1442f4c4f813602946764c4b832606d2624c2e7188f03a41594c4580720172620c58515e130f61af851e98730e540114c2d809a30b2531c45914c530d6283851c9863098c1924c2d80a21252613c04301f9035e01880d69847018c12980949843093418e4c1f817e3d7a60ec047004508660ca822d0431306628886070bd12fee20f8bfa982b05dc12983149823085c2c18e68981f093418f4c0b8a0a146a604c2750675301e07282ac980b07041554c0381da0b9c1564101816a054207dc101001203ea5ffc5830c552ff622d847897f70d341d04bf98a0213f419d83d5066d2fde30b862297e718c431143878c02133a119c1b304650df61be800d070d2fc60208401068e0dfa5f7c28105392fb62f2852897d3116c23d4be78b8e14625f2c45b08f92f860e682b097bb01dc0b94bdb8c12125a164c60905912f5e24d860a97a707241594bcd8c7613e25e4c6370c452f1e02d8140978b18dc224850097870a0418682b8977f116423d4bbb86ea14a25dcc60902260b225dbc35908f12ed6304811309212ece31c827b0675082e2f6820a975f18e43114bab88e217043054ba78b7e14625d1c50f0a1a008a5cfc45b098d2e7623084c8973317343114b9581e60ac25c9c0e708f52e36069816697130bc419d4b878bde188a5c1c28306092de613a8334969b10cc1fa4aaf8a0e15c2531c0f308f50a2e129828a94a3025402f816e949f010403d468387ce1a0c51c492392463812525c3a9075e3a0251bc03500f5286e26f8a0f88c2131a500c175017605424eac57d0825274e05f8150934f05d44d2c1330231266623084d5098d26560a08118924705440aa80c1098d247e03b816e921714542f4487b86a20d3c2f44199856e3e040cc41f990f607e404f820d1c41235e20c83a09197116423c487b83f2083c1068d4290ef083c6a1486f851e0aaa42fc3bd07411e3609980f68b7705f408c45b58b7616d431146a58a0a1472351c09308950f56126817f07a91a5e0bf86968d4303e408080b705551a7e22c8f568d37196c1c1469784b63c6a347c419089519fe2db85b10c4519f614182fe847b08f4311467b80420e02329c2890601035e23680d68907120c32946759e3e074a339c345074119c619f838c8cd705ec333c0b30231198e1a283bd0705197e29383828cbb0d141c1465b86960d242f4465986ba195e21883f2859b182416342c5858a176c166465380a23c92247c48f092119261a68f268c8f01447ae45af80a216ba322c0ab1e1d190621983f28c7f1a7c34b46258d3e199a2e5c6a50b951856352866a8007192400145cf8c8e000a2e5c641000516ae7e4869a8ad318047aa453780c63cc21f1c06507c5020602f808080fb017c03e42af8be20aba158c5f105610f9603283e487d301941f441e9809e07a2112c0630449087e031821e8443018c110422380c6088a23dc5ef08f5132630b84c88997185c26544cd8c2e1332263c617098d0e8602883a08233013408c405d8096017203dc05f00f501e602f807880ff017c03f45298bda14a223fc5ef08fd11e62f7847888fb17bc23e42ad8be20ab2159c5f105650aae2f882aa899f17ac30a415380c2054a0a8c06102a1055e03081568973185c2674105879e04121f5c1330d1d0f460278eea8797) (ReplayFast.packedGroup 6 0x1bf266dc33f074e0e2a66cc19303ad334601a805c999b003400a801b0042332e778847c998b3c841d04cbf884e0e82261c4c31ebd052625b8148997b118c1aa85e899770ad415b831f1aa132de1ee8a1a996b01dc2be8410996705bc0b980b51ebd1c5600a80050c6e14045e2844707011b7e35386bd01a61aba36ac7150daa034436f4715819a032c38a4ca788b2328630485e8993b180c64dc2e1099d32661af8c978a0e1462649c6090921323e16a8f4a99130d7428c47718ee217142b64c839ef6096c2c74be782de05b401e807c9757141428c492380de0fe23c5c60909191e165f3829e8ef70a4c07082b08ee3134c25d475d8b0214242b6473d8afa01dc1214735861a0c9a398c5851d291cbe19a872d84be167a369c6d300d51c8602f80630af6073412246d380be018c13a81c1047d0f1e0e082b280d701ac1e3874f0f2e1c82035c06b078e1c2436987a90e570a24394c30f18ad1c2e31a85688e0310c42ce46ff886a167237ec5a908a11b6621984ee8b6316c422846d380d61cf41e3c63500da0e1a035c065078e1b4c3a687970db21cc403589990e5d01ae0a2805f00c6018439a821700d635fa37cc4430a011bde02d813e8deb0c3c60846f186c21462373c5730c451b4e02f806102de248c1e3806d0572018c03086ad0da61cb418a872f028a1164373878b1bed1b9e25484a50d661ca47ab872b00de059c061813a8da701b41e385f909ca017c031860b094a1b4c10b806b1b1d1b4e0ad805f00c21e143b8831508b21d747ab877b1b011ab624d8610878f1bd41e3874d0d5a1b4a36dcdb91b62057c6b946ad8bf21bf45eb8fc5028a1c021e3c6f500da0ae436d83150dfe019402f80610d5a1d3436981451b0237ec6e7845908f237fc25581270dee343c7ab83c70df20fc46fe46db80be018436d86d301ce05c236dc3150dc21bfa036c2f300da1b9c36d870b0dea0b9437882f10d5a0a245d586fd1903034414f4bab8e9a2eac5df478f8aea1e3a385c27500be018c11f81af05ca18342fc8c710e1531ce140879098c30a0414f4bab802e001c386c2f105ca03da373c6e70db71b6c39041f38c0a07ca36dc2f105ca1ad438682810e9a1b6c3c8c0cb053d1b9e3a686e68ef701bc3bd478b842e1cd2373c2f105ca0ae43c58791042e1b9a3cac1b318e11e463548017000e03dc03187911b6e36940928dc28f231aa403187911ba204847084791823a04ac6ec478b802e0bc400382e501ee0ae402f80610f16085c5d587910f2a35e46be811d0d952eae17882e51926005c00380f70f16085c3ae4795845608b40b18deb03fe379a3c8c05f00c235b4115822d1b5e07fc6d5478f80ca017c22384108f17018c630878b02be05846db478b98c2017c0318d7102ba361a3bfc0850106019418f80688ebb1d74373475789362eaa39fc49d0dc7115c238431580ca018418a406d8e9e01b437186ed028a324c3c946e38e7a0a2402f806105ca1c7c79b81708dbb141c10b83d30ae11b5e22b849d01a211c2036c05f00c201b40b786ec897306bc638431588b61332036c06d062a056c02f8017000e018c03082f105ca1b4407b871f019635b46d5822d1b590c560ad805f002e001c031806105e207fc17286d101ee1c7c0658d6d1b5e08ac6d6406d85e21c2402f80630dae1b44384815b00be005c003806300c207fc0e0824301ee1c7c2be80cb0efe01b46b642b9862a0214041874d057231cc18f84b88daf09d411f44b9802e020c08c84b918d61bb402f80610e8912e617a86dd0dd90c5663982b90e9a1cfc00b80830232021418a86d709721b7417b86ec89731b8c37682890602051425c87928dd305146fc44b980ca018423084b90dcb13447a046e3810e021404183870c6618c464984e30b261e2c3ab86e30dca1ba437384d30b063b423abc1450ead1e2e032806300c237d47008e031c0a37bc70384e90ad61e523abc7570f161e443c78583030e38ba36bc0170106046436c873d0dba0e1c3198c930dae1cba36ec1330db931ce39f8c730e4931d617b838698e70ae439f8c730c6a31d2639c73f0106005c08c82b918e631d263dc577048531d6187873c98e70bd41c34c6180be018c0308d7f1bd2058c6d64725861e0c2c3924c5f8a1617a2491c6d90f2f17e43064781842e15ba3b0c28918ad1d760a2878e8e03019437f89990e011d66283851a8eab0704122474598c237e239cc7390e891b5e03086d90e4a1cc40a281871bdd0ae60418c930e9a1cfc04286d705721b8c18f8c930e5e0c3c36ec05f0dba1ce66398dbb02c2362a36ec05f00c21d1215cc0830dae1d3439f808500be018415c83150dba1b64392814506161d1236ec30f02061c5c2fc82890db90ae636b8bbf0e9a1cfc15c863b09fa134463d87388e8b31d46f747398db21cb40a28f428dc30a240a28fb88573020c36b8bbf0e9a1cfc043808500ca01843a282b90c320c7c08687390dca1b8424d830f09a63b3239cc639010e02142c98061028a1ce43c287550f2e0c3c3c04755861e248a3a2c6d91912051439c42b98106005c08c810305e20ae239cc05f00c21ce46da42b98e8a0a242fc82b88e2f0a2438b47399be6058c6c246d78106021418f86d68e2f0514180471188a2104236bc7170e9a005c04181190266030c39f83370e7203b43aa8711191e1b5a388c28918be)) (q (ReplayFast.packedGroup 6 0x2ec217dc2fb020e004c08f80c3009a012c6bc866085f7041c68283af0c21041e68282fb074e0eac02581071ab6004c09080c3074616e43618015000a2efc66e46c38096030c026866182721b3a2dcc2fb0096004c09080c3009a127c69b410780260bec0838d0489ef2efc6bc87830932127c3cc410782420e9c05680c307460144026804b0272125418c86c309ee1bbc68e81070cc21a142dc46ef98da334a361c6c31af2129436745b9874e030c1d1808d0116013c025847f1a5a1af424f86cf0b721b242978cf31abd16e6046804b0a56152c1c9844d068602646ac83fd19e10bee0258d2505f6012c37742fb85f6012c2dc8d0519de32ec6a34cef809616e41d180d51736112c67780991a31112e627808d080e112c688cbc9089916e604f80a11c26025c68283a9075e0e8c04682fb0b7211346ca84071d3534160288d111c3e34141068e149a0b02846824d11813e3416028804b002635046b18d8d093234d40258051009a341409080c30112004409c8d1f0d86344424a84d502a534d66c6846b00a2012c2368d571a6a030c0b94d3587460054002837f00a2012c2038d61041a02a469a4d1f809601440268d050242030c68f813902ba1a9a6c6c04b00a201346828121018634de09c8bbf0d791e0e3c184a50f0d34a62f1847c99e716a42ca4ce78662188a670c2171dd914c62c28530999316141868f6499770ebc1d38d3e916f061c27a401380261c562688c2c8d6f3e5c7cd42fb80a222dc17d83af0a4b0eb475342fb9d3e02ae1db8e9c80270bec0098715075a0ebc29280ab041a3a9a055c3a307520ebc65d86b701563324669cc4f0c4533261068e9a8a4b004c38a852505f5292e0d982a28a4b0e8c1d483af19761adc5258524997731b46644a4b81560e8c3118c4f0142292a292c3af07520eb405583a319c23b643118da70a4a32ec6c6471585f6004c35b85010026014438a809f1c69313e04684051b4e113238ac013076a0bec627871519a5316e3048c5a99a702ac0288cc30cfd1c562ab8714989f004c1da8051189e027c7184c4f8746023422682fb00261adc0558c6d080a188a35bc0510142313c35b8cd309ee08347434cd380a2083474183b71d09313e1d683af176213dc6dc8ea697633ab41068e8a8d6f3a7c75083b709ee3a72009c2fb00a2012c00986b71ac2029c68f46b780961adc6b3804b014e349235bc8b70096022c044804d0756341c280863b0c6608346918d39024a1adc77a876306460b7c18e8d508d6f1adc36783231e9d22de028804b1a82351c1d58d4480270bec616804d009613dc009813f1a6e0e1c77a86ce8027004c1d1808d089a2ec418c88b70cfd2ec61d1808d089a00540028db68de715dc31140138096004c69286ef841a029469d401385f630b437988b7040e13dc18c808b00a2013402580131762341468f8125041a34d4311857d0812087c6798cd30d560bac3774bb180960e9c68e820d014a34ca45bc05100962ec45d283a717410c66028804d06311bce1d18c6d080a101c17d8c2d0de63c4c02588b71f351bce0258c4e8ddf1bbc16f8c610de5334e115822f1a5132ee6ec8d870acd31b600a80050bde17b41c148b7811a013c025801514ca041413445b78b860a7a17dc2fb086f35e477a879885f7012c2728c6d116e33f427282fb18da10dc1d1808d00a2012c2db8d61174a339a45bc4e51af231b421b808d01120144026804b094a126425387870d9e3ce424a84e317d216dc2798d4105e2334a2dbc4370b6e13ca37ec5e30bae124a2dbc08d074631b465d84510b6e16c417d86fd116e17bc33f48b78022001464580fc8dfb02341d18c6d1976114437e8d79116e370c25284990f0d370e027804b1ad634c4297854f1ba122de026804b027e35e407382f1116e334e37581870ec532ee21b8d7901160224027804d009634bc6838d67094a12643c38d830c1232ec39d4c6d99a60ebc3088c6c9b7308347444c6d99a60ebc6e18437074602346368451041a02847444c6d99a60ebc1d48437074635e400a80050a9e1e946368db90aae0e0c6c185f30c5136e676c86fd1db931b61d783a305f6013c2978c6d1b72396a669cdcf1af2334c2528499094e1e1c36780ed1b061c743048c610e75334e21b83a305f602340288edf19a6339a6ecc6051b05374630887a49b9f10dc6bc84ef094a12645df87869b7316c46dc4dc3809a370c2538ddf024638926e1cd79009a012c09f86cf094a027c7124dbb87523a6232fc015000a197a6dcc5b70c4536de2ab83809b53048c6d44db3809a012c09c4db18bea18a26d7c57d00ee10521ebc34307ad0bee04680890096185c27182fa9b5b1c1c38e81b30f4136ae0d9851e9b4f005400285750a4a0e026d2cd8f1a81350e026804b1a85363e1d683b31d2d363600a80050a4a0e0a6c5c57b0c45361e3008d829aeb02340448051009a35d42714d8380a201346bfc459092535e66bc8c2c9afb17ec2c286289af302340448051009a138c3008d7588c2124a69bcd37009a012c6b8cd47024a34026a1cd211a8633ec026804b1adb04746804d43809a348469bc04b1a31348669081230252369a690cdb9023e374a676c1231c4d16c604685b099cf19fc22846df861a3d0236ac6d50dbd33962bd81cd17db2fb41554cdf809e013414782ca99bb156c1c146fd811a) (ReplayFast.packedGroup 6 0x8a843c4a90f3142161788bb2a0671824819508388c614447ed508188c630622dfc60b0b7e146a83fc7590b3e08a482d507d8502131414f4b3f8aa22cfa83dc561168141e60398172a0c718d4831507789a218b283ac2f318d541ce0c58734a0e310cc27a4b1b893a03446744abf9636160c37f8565157d41be06882a2a0db1594538432b84c60caa835c3590a3941a62c1905aa0cf16dc316506585c6133a201c40302dd418e1798568a0c306cc82fc29d0b8e146a82ec43509dd416e283856e887310e404a50599e721f821f9c3d307e5415e0688c60a0ab1244249842509c5414e0b6816f007a03f2828c4a71595413e0c587caa09b0bac603504b85ce301a824c42107cd411e23185e88ddf1bbc58a5045808205c2821c42f1f7941062c18eb0a07f098c2c1859ea07b187c19d44f1893613c281dc42107c940e6816829ea06f134427750358866402a819c2df1ea540c617881408657062c195502f828640b6061816ca057034441444c188ae1302814c3690a514086810901ca04f126c24f84a3103d409609f80fca0473cbc2465021893a128456e4d3593ee12644e54951a0422a124a7c94f12b6260424c896e929f254469a84a5129d25464a8849f12cd40862528a70a03f276c24f89c0a03b213c4148499107d1c4602f8065010e1c4280dc0130d714066228840ca02f10cc21a894c9d9314242c0856e9c5b17f431441ff866e07fc19c4e299c523b242768e2c9c5313a42738e289d9b38ac76384eb1d993cc679884969ef33de42095015868e0f92809c5831b6140462558798a01f0f4c3b84fbd894e3ef27d4c3d31f5140362c68eaaa017160c2ce50098b0a1672803cef516851d761e7875ca00b3bd459450038452167a800cef516ad3ffe2c1856d0b7e18aa1fac43300de0fd27fec5850b3d3fee131859e9ff30d1c1f44ff789a618b27fac1b31fb13fce4f78ff19f5a243a7f7c6070a2617a27f6cc6113ed3fae01e80789fd30dd44654fe78a0e3f9622c8bb69fb30a847ec851c9fc70d7464b4fe1868e3f7e02283809fbb030c6304fdb8c0a17a25dbcbb70a313f661ac80c308f93f5e63080c308f53f56023804308f93f4e18683249fa30d841af8aba9f9f12641af846e9f9b161c0c246ef86b612643774445888a36ba224c44909f53f2e1b08f8c9f87158c4ab4fc19dea22727dfc27b06693ef60c584f49f77181c1654fb9836636da7dbc605073212322ffc5ff0c193ed601f80809f6706cc3ac4fad83662fba7d5c1430991317e3028c5e9f5314242c3856c9f4f01bc0b44fa580de0fda7d1c0130e4d3e860d78f9f84be09027ccc5070de13e5e1aa85148847105c21185bc9f27105c1f24f9181a63e362e484729f130d3420f83e49f0b07141204f81861a3d3a7bfc63b09f93df60c38181108d3de651c841708293dbe0c184f49ab335644424f6d81220c727b4c1af0a3d3d7616c82c49eaf17bc5fb4f5586ea11e279bc0130eed1d4600987509e63024408c4f279ebe05ba742c08f01223a12792c0c303d93c6e0a18b829e1f007c00680fc968b161c5a24f05860e18b2775c5eb0c66188a76ec46300453b4613b82469d6317f4186862a9d5b18142a04dcf8c6e373a750cef511753a2e77a8a6a9d0f034c0f64e85844a008451c4e838c0a1232738c5e30bae123272fc0bb02a538d618689309c630c1c3154e278b6e183270bccbd1471385622b84729abf09d46af4e119c222ce2709c601091938462c28b329c0f160c2c38ae89c0b160c2c38b629c03160c2c38b349bff11942f44dfb96d2134c5aa4df981a631826fbc4d31e812fce2f58bf29beb18dc27f4c6788ae319a6f7c30b14c137ae13a82469bd331b4576437986f2379e0e785289bcb171c14f4de3917a034c59e4dd18b0a3d926e7c44709fd370e0d782a29b73034c14f47b781a2034c3db4db781a60a8a6d3c0130e25365624c849b15c9363624c849b15dd361677a89909af70d7c61a4d5f838a091a6acc183102534de009876698870c3c7d74c3f987e139c2768c4299d311c42e4c5c9053d30fe61f84eb19d134d624c849b12b5347e24d849d0fc926560be89948a6317ec2984d1d86ba2eaa3b8c5830ee1329e2f78ca6989700a4625444b82f2112a4d3c0bb134d2f4e1728bd282ab185c0ab801f02aa024451c817700d103060bc80c09a0b18cc1c34c8f81ca323a17ac2f518d5340e2a78563074133ce21684f899e3187c23c85d9099d33be0598009003e2efc1c14cdd8852334e0bf84e2997f0d8461a4c6f81a61f5c24f87e48f671ed43d9849f0f811b0e3618c6f1be532ee605851b0a0e2c42636c5850b062b9a261cb3706c22c4a060c0c10985042e7bf810a989f116c2644bb182f204024d2c51300451e662fa860a8a6f14d465f41a3834614da3c1c1ab04491bce05d8f948d7f18dc379458f81660aec4d2458d8b1a024c2c744f78c2a19ba17dc04100f1092e01d83c900b9041e2fb860c8027013402583a300263414083824b09ee0ebc1d483ad1bc6379417d80971af513de026804b01860e8c68483ab074e341c6818c4f09ee30b4026804b170a092c78946618c0a159a262c0c3177d112e262815285f731b4225410785f6004c083811f1a0a0ea41d780c3009a012c09c87150cc22efc26a86bd0d7e1bbe22b846e8d87058c0ae8d848cc334141d785b98142)))) (q (q (q (ReplayFast.packedGroup 6 0x5745e04db5841e0cea6bbcd771b6a057c6de4d819b1205746c04ded82c237b2154c2a9067545ce12d85929ae335c409781231bbd45c62f78f0ca2df006c1c0516d816e03da10fc1ab043d054e25a8152a2d70d2c1c0516982aa08d23c6c4d11e9d0e36059878c86870d0c1c651678122113280ac417202945960bc8150a2c7008400f82990cb53c1e2b28cd09d9b05f47834e299c523b328b0c03701f9457e5ac8b2b09362dc28aec3472075456e30f8240a2b3334410951578aee09028aac113027d454e07682b2a2a343b401180d90559453e0798f4aa29b179c2ed8490a28f451c3e6849b0f9145264828917093a1f428a3c4a9094623f27ebcfd717fd41f677884789107085433e472d8e5a220a7ebc307228d3e060e48d788e5b3e044568ef5115e154445585850e5a3f5a7c0c5611f011cbe183872ea04711942494fd79f021544179863511560cd41838dd10ac222b27c0cef5115d393e16d83329bc30b447a54d7985a221ba676c5072292146a3a9c2790c720ce2391c61719151c3e78e90228d5b011c69245cf87fa113a278c3410066173a225c53b10bd0f8e1a1838a817702ec225431d882e0ff403d800d07c5022e72782b71d250226300808909e210dc045849b063a1c3c3a98609177e3f74391431d811618243028c2d09a23e040838732811713c46768c2d09a2182436f873a811313c43568ced1af20234045808900a2013c30486051e6e1cec3d2831d061a3afc729852f1d9e158c2ca4ced8c021d8a356c5f30c15183e6f08ced1a9113c630084f10c1e1c74300860920fa1cea307c4f10c0a18242ec860f020e3f5c399460f820e1c62278c437229a183c61684d1009a012c356813f0d7a13c424d809f1a8d1ab617886ad0d7913c627886bc8c1f10dc8a685f30c1d45363008437009a012c3c3914d1b661b3c24e811ea29b01340258011000a03f48a5c2f1027d337e30482d319bd175e2f285d70595452682d81af042a09028a3c25f066945162bd8d290a51450e03b89d486f315f41bc4bbb8af22eea8a0c63309f94196301863320c92fe631d8bf898df0334637426d84da025289fc03700b90dfe022837e8653098c194513d88ae44ee0668470a273091c122826d044944de04780910b2544d602f8065082544ce0308065099944c608a912f89264414248512d822a0b2a879d0e921e544ae0898bb50bce0b223f3c30b0fcd44a60bf831a9437131c2668a1b02f20252539c111027d27064e08a72a1bb0dec86e4c2782e605bc05a8c26a24f011407e5125852e3d7a88fc46306ad411e304904684df0914123826f04493c060e88f009f37085c5c14d6d82e605bc06e911e9a4313545ce4cfb9a4234646b68cfa9ecf3d9c7cd4303842a050c181512384520c92666c36b199944862e183009bff18146ff511f80c2008a692c0651a4944760728172a2370c2c18051199f363d9c034493589a22e720a6c14d126932862308ca09827188c609816ea22f04342655115833a088a889c17501760462888c3371bab05dc7af4da9863205bc0b98061221a02d47b5804500d234961a3802299fb0fa428683470a51047e08f8dbd1b5233f2684c279048d047e08e8d090252375208ec11d023e3492887c253044943d687a88c6a21b008400e86171ebe3e0c048901f94ca01a24e0d01f094a2702866c62d1e824332885c44700f935d66ba8c2ca21305ac0a0510784b6165a882c4250741440e1858326a2030a3c65050ff87be103287dc469029a43ec87ed03b099943ee26384c907ca053479050f982961322211c42307cd27064df89c10936272a780cf0121da43e2863c60721d217a2828d0c720a143e606e82ac932f0c2c4cb50f7868a43b287ac93d042e2642879c6091bfd43c606e8022a1df23ac24d88e8a1db0a441498022a1bb0dac86e50e9852a43a2875c8f3122e126448250e9852e008a873c16b02194396872881d09522b02872c4a30936207a871c6290c5e17ec533830b1559437607990dca1c3116c266816b17d1414650f830f1375408674884ed1c354076810901d20a22ca286fcea70146351a86ec77b05620a4401149b7936e161c4da50db94d6161c53350d981e60aca86bc60908ca0a5c2f450d59de2008c06f847aa1a718bc7b28b5109a62d92868c6091ea5433e08982c49a6b03941594a739a6a278a4a8c95114fa2a3c24c8aa092a3254424f849b14e543362fd8a04a1973a4c73a83231c49371669e8dc50252386a864ca11061e26b2863c30d061626a25edc11717b5431618582fe816f02dc05c85e8a18702d40b740bd817a124a860c30b1ba142fe21790be926b11a4264492b92560c3c49a496192c210bc4ac50bf86b6126476c50bd84060aaa85dc2f31a091bde08982df0ded326e3198c9aa17318dc2238500a16f104434183db1e3942d685a849f09461f1a85ac8e909561f22859c62d2163134427e50af868a42b624985bb091942ae1ac88caa15308541e78570a14f077c16550a585ca2eca851d0890555424e1b09092a143102427f509f924e06cc4c9509d8c76140284dc61f0a0142662688cf2a12f0b84682509583e20b2a849c35f157941fe2c0907ea12310ec04a508f8a1215ba846c47b1fba27fa845c6050bd2269628889a4a0d70d9c23e4fbf8c723efa14ec1b305460a7406185c720d611f2844c1b9038e) (ReplayFast.packedGroup 6 0xe9c1d88ca5195a3174643839f078211340c9895103ae3ddc04d8bcb07fa32a44cc8341000602b40578bf51ee23032012c001004a08446514025800203242e985eb0bde11b4565821103fa434409c40018236009408180c90002009c015803101760154326866d05be17b42f585ef0ace07ec10380d708da2b2c09cc797137d035e2958c6319b2314205dc3b5076e331a018c0c9004a009c0158031076a08340508c8c8063046c01281030192000402a86510c7e193433680310832009c01585ed0bd6159c29d82070a5602ec631846d095e139422840bb8bd617bc0eb81d9032631442368797159500c60648025004e00ac0818001023617b42f58bc300aa1934343866d0ace07ec103852b0722319466c8c528057040c00080310bde17b41be840700560ebc05d8c3301322f4205dc0c30272187420c848709fa1142015c5ef0bda0df420380c302e604e41fd811b0c3a17ac2f885d100aa330c32686870176121c8cb84fd098e253c72f802b1782126c44540bb8176026432a40bb97a20f8c5ea40318bde17b41be811b0062035c1db80bb17e2293a05dc6210822030c2e6861d0bd617bc2f885d1027214040b9894f198600ac246849b01762f0444540d7823600c42f785ed06fa333c1d7820d192a2ef404d8bd8806317bc061861d0bd617c48d28041027214040b98487129e218401583b7187602645ec402b9582034c4464027804a040c06480010236009c2f685ef19460df40158ca5075e028c02a8cad0c9a0fec27c402ba34a010404b8bca804f009406485eb0bde11b41da8030804b0324013802517362e842368b8f020617b42f585670a5600040fd820d17222e5c0c981d70cde19dc342802b01ae0ec45d6823901362e0211cc4190c3a114422683fd17520d042e580ad23322e1206bc5eb0bde00c677a8aca80572e845d28bc30ce100960138b8f020603242f685eb0ace14ac2f78b9b03f608345c88b970326075c33b868501362e0402080250cc62e92013c207173500962f685ef004a0e9c1d58ba1175a101c1be40258bda17bc338838f17420cf41c140018bda17ac2f780250002009c0158031005e2e845c08b8f0ace0df433181f10a56101c5d28b91175a0eac11c83908193030c02d8141040e0324013802f171d032602d811b0186050406b820d179e300413983cd0bda17bc02083a3177a0e1425880c909da333c5d6838b0e860152064c05b0236030c0a080d7041a2f3c2a98c0104e60f342f685ef00820e8c5de8385067a17ac30e85010be23bd459484b313022d7c5b286950192172c0d8c1b1181509ce1de8c2f04e530062f5861d0a02030c09c85ef06b211b41e68487200a218661f886118752f3e1d183bf078a30040188bce980330bc5d04bcf979e2e9404f8c32979f2f3c02a8b8b014a2e5a5e7c64d0d0e336a5dec401149e348c5cb4a4f804e01543268687149e0f8c0518cce949f028c66b44b1808217b42f78c331716009c02a864d0d0e0f8c1c584b1186d218627484ed19c512c62008384845f101c52740d782360e8c02d80c3028208bc01380550ca218fc326868701ae12c232acc3307c630da258c3a30caa11b477a84b08cab025c1d18bcf17aa0ef41f18bd0845f030c0b985ed0bd618842f88b8b1702154c103820d02c62e3c1238b9710c208bc083886281af016c0618139023630048c08bc1177a009c1d180550c9e195405780d7185e0ef404b8bd0a303030c0b98a00985f027c6174c01818605cc02d81390b9a17441c48c0101761232600cbc102360e8c0618173230211b404b8bcf078a028c5ec4bbd980202645de5181804e0154328863f018617bc258879723010e2e19e838a9a0707a410944f98d0e0f8c6544273877a2e82081d0850ac6040c30e91931a0613e44a8809504e613f24a8c61d0b17137427e44f98c3a136c22084f884e71344139857f0b1636c42f590e284e7187413986210b7a040c26a80c309ba25447b8816d090e17bc2f6844706fa2f0c77a8cc38bd617bc2f88acb12b6034c447478d860e1e325e1cbc31986328c1d7821117412f0e1d383b5194a08445d241038186158c08189518272084409d41038bde17ac08989c1020617c44a785fd210a2f0c4a851ad915e034c5944d038b9a174400d80871a06124c08982b89b2b2cc46ca8b5ea353127c8d451ab95aa365456151a9894a2c828d3c03b0cb946962f685ef0cb9468e2f585f10fca12844ad51a1964612a441d519f8fca06cc42b489d8bd617bc2f8896f107e032c44e48498936128c424519d913a0344436519b8936128c4265199890e13f28cbc1110271465624d889aa32717342e8804d00a2124a8c8c85901a226328c7c39f092946362fe830f0c55462e1798b789f3f0c247768325042a3e7a8c4c25f19d9461e2668bb1098d19ee005867aa30b00f40404e8187663a02879d0f30045348e0508d22850b0a1414f4d23814a02a46914e198146027c70c518388b218240898492a3031ed4439888b178f0b7c5e34035806a01f28bfc03f00f945f680f834700d145ee22c8bbf08f201141c64bb588b22ed28bccbbf008a11e28b9c30f05120bfa6f6c5830add36f621491729b0336f46f68d80a2ef02d405c84c8a2eb0b4c4374dbd82c6360250cca19061e26d2511c21714420f4c511425584aa08925e0cbc11802058c5de4bc182c2)) (q (ReplayFast.packedGroup 6 0x35d62bb8f0c9ae715542a589831a3a26226b8c5ef179135be2b08d84977b2ef476f4d678af609d47c2479185061e4264dce611b2e08ac73b4c5b98b62df42c38b7e98b7160c2c28b7a8247048c69e49a38af20f7c1b484129203181424948ed859a0462474c4e121f1232626a8999134613ea437d0211d251f1e24980b321590bbe3e388c905de3f7445f47c78f8e3d2446d47c790de1f1c30188e9193623aa474c18b22062342437c2ef117e030c437855118b521be1718603099e18c4478906511d623a42738ce885df158447688f112021f1c17a82ef11b6341447584e710de193418b8e92920323c46b388db05d218d4480825f0675095e10981e984ae07a26b3c2d711920bb468288d111d60c2479f42d785ae21ba6aec1811ea12ede15585db099d23b622c855b11da15444778505176d34a628286f0869711645df8479008a0e0400f834b068e0d14246849302fa04cc7ca81190b1e01a465349018aca15447fe88ee89cf34a44808d5d09ca126c875855309ce24826b1c42d079a357e1ac8baa9abb1544273856511dd139e2c2859d09ce35f2480cd2911d2159448285531202161480484e71b6134a627283a30932129421a90eb0aa240244804d239e9e1844274832699d70d7c23a4ce38b0e423a66dc2e3070d335e77a8f36999f259428a8f33001603da61ccc930f16045461c4bd588422f520abc05121ed05460a8815702f2131a663c00b003a03e2661c0410d3532a60b7803d02d932560ef90d0991b085c7644c7b81723b72637c4db09f6106424a4c658c6215a2631c5771ead317601e807a98a70b5c7a54c518be243b480f85e8807318140f38f53219e044c2f385e10ba617942488493084a05fc1ce8095218e093402b80390425136626c90f883b717342ea81da987f00841114c3b85d634d261bc4330b3930ce2ba8bc8968b2d145a34c2f8aee070c7684c1da1da0ac2606c37708f90b566bc80431bc10abe14782d501d20aba600c28f05aa2ee201cc043007204f25f9c28f05aa43425f0c1c122e92f662be824697ab0d1c51c4965803e003407b489797aa225c065896497ab0334068886697a3249c48b843311f1212642491a0979f187c19a4bc382f23d7a5e0c63b066d2ef64a783b31ac51d562bb857d08990a866b8875484670a0c0d98f9b042e08cc0b082a0975b0a4c06e8be0975316042ce4ba59f920c6a5d0c57b0a512e4631c8c8a971f0d641e79142970b0d647b44b8186b206bc61a4ac18c3e01e42094a4f811235d23fcc4011ff119be337830d061e1fe21fec3fd00fa00347c945a58b4e169250cc28b0665164629a8590942f149c1094537868a14da0eac2b703a914fe2648a388a7b14f429f85e892a3254404f8d6e92a3254467549b18cb630724d1c3fb2029265e114869c92a308446b94537877a14da4a7c94f1aba0eb476c494f874a0ea46b3489da03a439481384ab094a20da445c2ab1e96218602180f8907718ac2fa90d28fd3128c2548b20819f15dc13b80ce8db7360436d47e79bde2aa23ddc7bb13660c3c50b47bb861a0c2c4d047b394320c3418589a28eab389468c81271ba51d0e4d8830f14291b0e093812d025e368a34aca8f1112034c4a54687a28e4522342c117192519de5b4849d1675130e2618b708ce312bc122419983260662337c7e70fd11956185830d133d194627184ad0129193618689968c97062c881463f801600841c14627830e3d4230ec4591fb5172e079874a8727001c00c81d3095e0e4a259c579096513e602f80630ea913ce3618d7689670dd489a44b18af6357a257c007003212ba1c8c08501060c7c1c8400f862a003c02f801b002e001c00c80f91ada03f2257c27703a512b630b808701060194030911688db017c031861f04890e4e02f806318f5048e70d81231bb50e46036805f00c601ac13a8b790c3e090a036c2d900d90e3e5fd88d708210e2e010801f05310cfe0e08d34867b15dc5f9428786ea34a45dd4147848a051c1234273803e119c11cc4cd22ca131a0ecc0e717b906c61ee84d7098d04e62bd837b1bcd040e03d824481af143c0de8bba819f070412040c7850e031c14f40c9909e10cc4194025804a25ba062c7d30fd6034c3d7402b8a82159a012c36112c50006012800108da00ac0688ef50bd617b405dc857192e216a057c3fd082e1132015c5ed0bd617c401591a3130e154c5d5898c805717c424f84a300561f5a012c5eb0bde17c4012802f9dea25ba012c025000217ac2f7802f025604b46148211171502b627986270b3900c60d98c0a805f02b441f4025800200bc01285eb0bde00c2012c0250002030c095812d02e633445c5402f800217ac2f7802f00633bd441f402f8bde158c2f58553019e03141d185ed1dea2cc459e84ad166e1a5401785cb1756141419f8530805f17ac2f685ef03622cc2012c001005e0094057402f800217bc2f885eb006202ec01787d8815b129440e8553015902ee000803101a602be77a889c815b041c41d40318bde17ac3e087b30aa6041c3dd402f98de00ae2f885eb0fca154c013c1070fbd00962f585f109460344066886c800300040648057004a46942f785ed0706084419e81030bd6159c10481fd0a56313462e8ca50326075c3258392804b000410885eb0192040c00080250bda159c10481fd041e3134017852b1946) (ReplayFast.packedGroup 6 0x158c3d58dc70e4e1e82090c04d00961b0c67f812119ed1c9e39387a68e6f1594162472780a2012c2c08d630b390b1608382c500263cdc17682e10e4e1cdc6c38d368e6f369c39b90572035371e083855d0ab63cda6e0c7151af936c618491231dd91cde16282df058a004c39b8db105ee1dda6d8c0130e6e1e5c3934bd997de1c723afc07717b11cde39b875100a2013424a84d10dbd1cde38a82c50ebe014402686fd0afe1ccc6be85630e6d1d7e17b873a8d9303b404446b19bb2041c36442c59e9a1d7c026804b1b623d343a8804f009a3bcc61684d11e9e0c1c18682c50d6136c609f86ce88d730b42688051009a1bf414d846b009604fc028804f0022001407e8dc71b8215fc364852f1b61022e0458dde9ac3179c6b04f4d809a012c1504ef3809a012c09f477381e61dbe23e85e705591da677987268ec70724109475f8ea21d7c026804f00260b14183804b0ab615942a887690eda302c0d78f4d04251d7e2b0875f0aca1d4400987731d62160c3b7475f8aca3e8a3adc57719151d463af875100a2013461686fd09a21d6c2b287628eb715fc6be875a8aff0144027857f1d591d7e3af85630ea141160229044980703b46018a3b8bce11ea015c1f10055288651d8a21086628b251dc42f086a28ea78ccf190b3941665a584d316bd411e0378950a087020c18d50378c12124c37e85df0bce4082813c36107f128761878a1ca043411c8794f7396be2ddc5ba8771169511a684d824288cf11a423380229ceb3abc2cd8e74856f0b9c1994127824e38f20eace0516cd068e0d18f73058d042e15b810b03a940760bb89d2a02b02442284f1987de15b241ac8351e3123ae24f849b11d5053e0a784e117393fbe23084909fb73744490468982f604621f1c8fd09ce240a1ebc3d70d120f8a7e4c2d31e953f0e2f3845d08be42245ca4bb181822ec423d42fb88220bec2064fbd838a2e827aacf550bc62eea7b8c1ed10fd3d762fd8ff6975310d45d44f57893a44f27a9c35f17553b7622c847923063b745da4f4580b6455276ec34522093b5622c8bbf230632841a284789da710742284ed1800e45ba342c4dd0d0933d60928cf49c330c6c8954e139e4a2efa6e9c0050022012c6e94835a20a1bf234cc8350d31374e07f813c912f06dc0e18022906b0c2c41a4871810a0c6a41ac30f10e11f6e44b883501a61f6a6d2c4591e1611e26d1c3071f5d25be6d1919d019a032c4b74da3907e1f0406987e492530c3418589289b170c24329416386b610bc24c847509ea058c1fc4d85830e440a2e4c0cb0b9244ea640c283190135be2308d6e9b072dac24e8b3c9adf35bc2634d818aa22fea6b9c1f704a208fa044c0891b051efe4268817030e1efa6b7c461173a28042474d618bb6124a0aec15d2205356e26a84fc9aaf0c2c7d74d09976213ea679c30f1e81328606d80eb004518762f7861c84e70f7c139496b803a25aa631c63918c51c8e2be8722867f0bac19f4bbd8142386250dc27922ad173e20b85ce932315dc684498f88b245e24c4c1751ee1260e6d890e292fb118450d49739e9e4332137c57704dd25ae00490fa823b048408e495f8be244024abc6171941253e14a8fee928f010c7a2493185ee3412462c041068e10041c048b7841e351a435c86b129e0ebc1d583a71ab521ae43588b7076a0ec46b048b79da60edc6ab486b977a3b5242fcda51d391f8607880df134904a60948d848a97097c63e41d9869615a2094c85f03b2257c094896b074624c44be8d7308a642fc1dcc55b06f904a60ec854b0772217c498897d12be263c2198129128e22dc821905910d515562bb8b8683b325cc4b5856512ae24c42aa897d0252251c2a5898f086a3ef477787e103b223122a5c55b130615944ab854b1312141476e851892e7156c4c1856512ae0d7c1dc846f88de171428c45558ac2263c4358129128e24c44be83b9116e10d442f43b9926225f430083b90c62157c2aa854b099e255c4c18989094e12643f0896b08b23ce468e895f08f20d9c8bd912e8773263c498897d077225cc2698d7d1ba5217e2b2895687731594498897d12ae129c24c87e112d60ee44c784351b16374a1dccbfd17d2118430085550a9631941a58133196e217c2494129877225ac09484591da2255c498897d20ea26447ab898f0d3e257c2198d6f1f6e368a1dcc129126225f424d849d1b0104a67a9856505ea1f8431a85eb1c263d5c498897d12ae418c4b581291dba260c2bc86230a8a185c4c489730bf6134c6794129926225f47ab898f086a0ee427a812908e9384e4af893112fa3d5c4c78433206e257c498897d1eae263c2198e1312e63d6626984ee9c2718444c88a0f08c23e247094f579eae3b447e14f578ac23d4e30889908dcf17b43734edd86b20d7c465896a9da324c44be84a5094e36066c089909adf13442fa8d6e8aff15fc6d84e3586e611f26b7cd6f19e5360617a87e099e7263c6be8989126225f467989571eb23602679c98f1afa154c4c449319dea264476882f3128e0b844988cf309a238d47a04ed19dea34144c84e778afa2e1a72fc4290b2512f622b86e3205e12f26f7c2d9178133ce67986331b09379e0c091029bb7079c7ae4dd38aa226226d1d0091311365e1cc860508b21232679cd850aa233cc4c48d6f1b1740244c74d818aa226426bbc5ed1b15))) (q (q (ReplayFast.packedGroup 6 0x23ca322c577170e0f6410d8f8b1952017434b8077084619123a9d0a512b6225c30b87530d7e174426c831f04a6286c0d7875915dd314677a8acb17b228bc37e90a512b607b477a8bd90dfa42944ad80d1210a20a237ecef518a22b7453e8a2f13960c3c2fe8ff70c5a2b4c26886fd1739314677a8bd90c6e28bc4e5830f0bfa42ca0b2c3070ea502660b2809902cd30e626a8fee985b05cc35f8c3322fd1e362e5878c891f1254247839d17f5308e5698653861e3d042688c230ca51e1606183590f09308e0a18c4e983b18ec19c4bf985ca0f1a5eccef515e2272c517918d0b062bba5d1c2891b7124d60a189350c592e562c18120941b1d3435849ab81ca05b44c4813a8c9b19344d5864d061e28325c8c1ab044529460c38fa6949f31c451749b185e22de24d2c4590e7525f6135809492a3081c11f49479baa0ce244bc0e7145d152e2a58dae8fc3458c1c040e798e2039c4ad47ab81e63f22073c1b311e503065c980e709fa03040b647a7998e0ac2002c00519951e96002903688cf001423347a1800a40823cec0051da91e6e00289468f1b00147e14787800a225a3bec00519411dde00287e08edb001460e4769800a31ea3abc00513491cee002908a8e67001461c4039800a00e238ec00518a11c6600289b08d5b00143564715800a431a389c0051745194600286508d230014348470d800a41f2136c00504d91c1e00291508e0700144be46fb800a349237cc0051ad91bae0028f008dab001486a46cf800a43b2366c00521b91b1e00290908d7b00148744439800a10e235dc00521111ae60028c228d6300145fc46af800a294234bc0050d2d0f5600283d4826b001409a46ab800a3c0a04ac005012910fe002843e8047001401146a7800a3bc22dec2030b79197e2a888228b630d8440d438595e22af4028838515b911ae5788a7d186223ca21bcfab06010e162198ed886db09d43af4319a05e3eba162c5f11df10a762be8077048904868c4859e81ff06bc8ba408d835e286a044c2f510410146565909315c9013600290a280970d84538401585e20cca009c36708f1004600280ef21e10016162800505e60b1463580058026080c002808901fe004400a808d01f90056025808919ae0054002804d0aba0e12026c04d2326012c162812100260c640b9840b19cd0136026804b06b20b14009827501fe350c35586af00a236ac36340518aba335a026c2c500260b9421b404b80260834025801304060232025c00501fe022400880fd19ae004c162827b04be0144026804b079a33ec21685a30d9902264658cd7058a11ac172812101123dfc268801304ea00141b6807d02e611dc13d837105b2376438c85b10cbe041c14e87028cbf1e746e0879a8b63004c16282751b5a2f6439d446b99ae0b1423583c5213a0222235c013024203cc21bc20305650486009820301fe0b1409082e500a20134008800505663cb407c85db1afd0b9e7b18566824316c4002801101fe03dc00982c504ea01e409086cf0dd61c74065895100de1df479b869f0f0e350c16c90570e75048609080ff0d62048407f901b00260b1413a86af0d4e16c4002801101ee01e435e86d50eae2544235843700de0cc437c86ba8243001400880ff01ee2efc002801101fe03dc026804b0daa048417345b1800a004407f80f700260b1413a87070d560b9c2518bbf0df50b9e026804b023d03fe16282f11de502361628051009a3584796404f85ce2f02009c5b10026293c162863b1efe1e3419c40139e6e16c40278013058a023438685630aa6157416c82070f561e9439d8bd91b5a1d7c2278f7f09a235f2027c5b1058a01340258011000a013c375871d01fe03dc3678cfb05b231cc39d40ff858a0bc43868f36809f0b14027804b01fe06bc32f82130e260b64399860c8cbf03fc0d785b10cbe36cc027804b0d72084a32fc011000a1b2207fc5b10022001407f865f0d9303dc5df465f9b661ae477940ff8b62001400880ff058a012c32f82f1040e1b5467c80a11b7d197e002801101fe01340258dd319f61b54357846b0d7916c616282e50ea2004c04686c90b62158c34f844e8b630b1418c808d08a216c432f46c9858a004c04687150d9242942284715886e10b43b4871509dd1da621b82c5009a012c254849b22961af23b3c1cd048d1d0621990088e6717e42fb85530e65004e77a801300a2012c3a083cd0f42154c6af87a48e831574009470d809e012c109855d0aa606bc3d08c0b0f491b262ae85530f421e9416282e5009e012c10981af1815004e009909d05891ae61628011000a1c3232fc639170d04f62ba8b8680273cdc09e80130d9210dc84386b8827b1c4c16287511e6e1c4c09e84370e82197c3b38cdf09361da232fc713027a1d04028804d009621ac32f8d6105551d06389804d0096004400290248e270b140098d3705e20b9480d871301a207b43a0413d809a012c09e8051009e01340258cfb0d72084c32f886a8ea318ec19d474989a23dfa364c6c9177d15fe079857f17291c6e2ba8b908e331c6c6be87188e6f085c82d41218d8633d4090472781e611f237ec1431b1515fe2f3847c858b004c16287270eda15fc37e4727858a15942a9857f0f491bf62a885530eed15fe162872700a2013461686fd09a215fa393c751185a13447a7830b0e910b160838737058a) (ReplayFast.packedGroup 6 0x36ca19acf1715b5095e12b833490bf217c6c78dbb1a89117e22f847908f60d9c07086cd8d9a0132055c0ab1a8a0eac6a040ab875e02aa88bc45f17a641f423c510186ea114a87fc579170d0d5e2f283568a271794288851314830f8415648ff9482085c47f50fd842e241287dc8b314c227fc38b8b4aa1f310bc58b4f17945a272444b8ad09b1f363c1d28d3e8c87024c321486185560ab40218f1687330e643028dd909260aac156846510c143de6e88b32a1e7316c8c6507d8a4e335c1554ccda0fa0aca61cc35f08dd0a1e30481131871035e30b8d76807f1c4c35e8ca6800b0a1c25983750af233347bc803f000a035c03c50f188b643741a384cc8e2b30643ab8714a1df1d7c14e82490f0505766ab815d03d92e9e5d3860ca1db01ec13749ad935a21cc4cd89d9028a446a871c4b3050e2eec06d80eb0e250de61bc8721039a339415580e921c543ae1ac83f8a05314642e284728edb018c02f824486f307342be82b106f217948144379839a1c84158876d0bca0de2464c8c9119519c62bb806300be19c41214f8584be3e12025c35d00953ef63898fbca1d30bac87485e118092f961ac8be4a1d317c42bb83c7038209dc61980e900f6091a872c37517c9438e1b486cea1bb116c87e8c4ea1ab0da487f50d3842a45ca5c2cb8521b1142e285861ca19b060441a50c7873a42b2859c287177642a607880df0e253d762a481c50af61574606454b8a961d7a4edc9db13be3d744ec50a396e633245b6509b967233245994ac796662bdc68e8ac6a123176c6ec83950d9d36fe30284591b7d3df613b8577181935661e882128f1b17c45e447278f1a1c9a0dfc1c9037d3036120824707a24562443c317043920d6443818b11591ee63dc8f7d1ab22a6a366c5e71819172e2858834837f1b342e581bea117137427d50898c6a462a4b5c01f12d541ae22e906aa10f186c82141d98c0207622c8c4270b21222e147888a91d711848c344a5894a43aa375c6eb1ba522a614e90a922851ee644287b9031622a2252d0ef11d6129447e507d808a1a82255c4ab0946127c40644ab901e12ac53846cd8b961b326b8c5771ae141360f2826b042535ce01e80371ae6084a7d5c6050bca3eac3675043848e40de8128244a05f0a743af902584d608927a6c5e7054a3d32692ccdf07ca02440808d2489ef13dc0eb482b86be0d74415437f8bd2196c23b837ea0431e5c4e0437386e611e2518c35f06ba28c280ec5f108b22efc4c780e10e75406e03980489fdf432418686550c96266a5c2cb850ee507460e889e09faf24545b389f50e56296a41ec49f095620f27e1c08520853eae1ce85408d972ffc3654607851e181c16981e7059617c408a90810d753e9689f82129f47071c02282b29e9b41ac6064f4187c21aec1594f37873a3762606c29107c230343674f038b063f5c2cf457f85d61b3c2bf445f85ca179c22f8f0188ba01321b9c37306ca0f84353847a8aff1c1c00e804c83a32ce4481872b148d06fe079857f08fa07440df4ef38a22447a778c17f181d31260e38c48817b02f42f447ef8fde126c25487ea9dab27d424d89e0965b126c5b0481384ea1cd23f8c7f1061a204a2fcc365119517de2fc85f713f12a1e69e809f1c35211e52089dd165a23fc6708a868fdf1fbc25189da8fd31fa44234bafa03a05dc08082ac8ae715cc2f68bae9ceb374c0e381b91515377e00f8463215937662f382932159374e15582b301de1b3a545c0110d9e0ab2508c17f02f6125246ec8dd14221cac54547a785221e9a6e3c3591f4906fe0df86a6973f13445cf4305828a0c126e0ccdf17d130ee0e48c3a99af0dac14883e0934b17bc4d249d388b2131c2668cd709c2274a6dfcbbf18460e743e34db3a26e0c7a616c5f1209a039461d85e11859297e3958a5e9b5f02dc07c4dad88ca35826d5c1c922e9369e16c8d8b84ea1d426c3c57b1e1935b68cd8b27095220f23b3c57b0ecd358e22c8684995700447e44105820a32aa6b0c609226120d6286883491af235c2074b0996122db26afcf3321ad211e423849b1071350e1b286d490a706ac120484190a621047d4882e9a6f116424b4d25989e108466f4cf982962f9a474c46111d1337e22d918699af17bc30b845b0bd1332e8bc802287c303d41f04cc3998611ec23c83670ef9330e22e86a70efa0ddc23f4ca98a26178c288877d08f532862068cc30821314600881729847263c1c088ca973f0f3c5cf4bd982fe025201cc2df007110fe21f850089af2e9480f43e181c2008a0d8c4d7098e06c45e683e11f250abe0e382ae91e33eb44784ba388c61cea3a9ce751d4d1cd617887508e470bc435840e783021cd2060c39d1d0502365ec8ef5139628bc37e80c101ce2b740468897184502365ec8ef515ca272c51786fd0182223c0738add159602344ad8ba3159502361878df715a6191431c8723212645cc10a808d0a3d039e4478639145e1b846ad8ad281332efc061809881832f6437e8ef5139628bc18785fd01822b740738ff71845039e572875312b60c3c6fb8ad30c2e039c31c857704f2188c6288c7b89721d7a628cacb15ca424c1be8ca320ae0bc441447538c721d4a44bc30f1bed1d4e1878df715a6185c3ad864595de1cac47940c18dfa2f6431c8ef513962b943bc90a512b61d4c5698c51018209ec60e86451f5a)) (q (ReplayFast.packedGroup 6 0x14ee0e682d5051e001c1728de101ba31ac30342e995ce374457641cd800e0b9450682e5000e07342f0904b22de0aac12bc20305d1073600382e50a761bac12b81cd175a339439086ab1a6a0aac6e98703868a176c85646eb8c721d6a12bc6d30a76001c19f82570a75072e6e981bb03962a2a12bc00705ca39d40e08c0504ea008400f84630bb6095a29dc53b0aae01ac00382e50a761bac006801f0d561c0c199833b2262187c3b1817302da375486a807c8ec70084072871703d21d8a381c53b17a601ac00382e50a761bac286801f01ca09c41018f6317da176c6ec8d311f1214a4381861f22222f9a38bc01f0c0a431a060c24f0b1a397c060453b85ca1c5c29d863906751e663cc8b5e8a77001c172853b055a03bc06e871700d60ba4303c5f10ace2e8c73a453b800e213414985db0bce01ac00382e51cea31ac303425784ae084c856853b0acd235e51a89d116161cac47b471784061c5a38dc71b12311bd64f88a5716b61bd4488471b8e3627f238bc27b0e2d217e1ae835f11e91c5e1728007055601ac69a8dd30566037463587168e6f0d741af8af48e37297c5b941d596ba075452d89150e6e2d9a38bc5db0bce181e30390ac8a27232c32d8c22800f0b9400385130ea11aee26d84fa8c0f0e742b345138406144a2d7c8cb068a308a289c00705ca1d442898271000e0b94155903109ba05ec8a6451385ca2f04003445fa20a4532003c2e501aa001a1cfc21710fd087e30b861b00d245f4895400785ca31ac852821f000e36ac2b3421f8a9e001c10f8f811af206bc303805f00ca021c228840f06b23bd428f87a2800f001c38d821e85cf31645b8423b91662d2c53086e113fd00ae38b8a08800f001c42f821f1cda00ac172839d04760acc15682930d7508ee015800705ca17c40f28043054e06e42998dfe83cb14ec10940078056117c10f82e51b66001c0f282b3055a08ec1498d31081e0d3435d41e5843e117c0158db3000e0b9c0f24007800e017c032806b081e1c8432e41e597f609c413a8feb03ca07240e3865d081e40542d741e597f60b9415581e51a62235a173c02b073e1144015839f05ca09c413a80951fd642f410f802b073a0b94698840f1c0e3cba015d0a50da600ac10f82e70bce176c14990ad189215fc66e81e585ca2fb42b3402b8a9e087c17281e50372071c28982ad0bca1b3c0e081af0a921814101802b1cfe3b4c6c78bcf05f539fe1398549079e3bd47b987591caf395c50445138c0a17c415387690e7603643e341e58c0a0b9415982ab0bce0a4c85680e9091a39fc109833303ca144a73fc27103ee397c69c4e6d80d615f4388445f843e0b94369845e8a2705fc18f421f85ca087c6bc828f0c12144c31a82f50ad21a2643090948b230b1c0f583328a27087c8528dab0ace36ac6bc81af0c0e3bd43d487590f45087e1728c6b0d1209c410f85910a26080c36982e505660aac2f385db052239b4074870707360254088914a9cdb1a840068d3ba20a0e84328d13b09211646289821f0d121b4c12f90a505ca080c2b382ab0d56176c24684d10b2237a43288e2d13811946308881f0b462bc22c8c2e508a61492270c421209213843284513843e429417286d3222e159a10fc689214a0b9469d86d3073a144c138860504ea114c2f882030a9207dc2c882b305560df40468fab0bce03a410f889d1dea3e2474f8ee71db239b4771856b2269381e2708d6e8a27144c30e829305223d0269dd0a51a76114c172854906fa381a69dc6d305ca144c30e860518063762344d0a50d12217e42f8cdd8392159a42fc2e50556084c1488e808d131b4c34490a508a60b9466e82b3055a2f4c0e3837d011a1b3c1ce885e99bb1b4c22985f119ba010c15381b90ed21cec06c8f2a99bb0b9410985490a760df4435808c8d1342941728d3b17a61a242b346ad8c860cca344c2b3038e1b4c0dc81f1055a0a4c2f285db0566300c23f86ad13a60ccc36782930d12337269dd0a505ca34ec14882a7042639fc740c1e9066539fe8528d3b01ea1b4c36785db01c2116460190c69a77038407a86d31ec626942b34d398c0a1d5c2a04d319f46055a696cd2d1a6134ce69d8d33076a0edc73f4d339a720ec46994d3b9d0234ea8b7ca63113a0a328b2c50109fa16d48acc41b08994546577900b15e1452679790ad003e1c3a8a3cec707663ae2240c48109f53cae3028f2b0f8d3af61a28f289063451c41883a907663af28a3ceb71a9a0eb47594dff9bfe2e8c01150b5a16a44f648284a10fa144ee04886669a6f007c1c14cdd8bb63eac1ce8cdd1a6d40c66bc831e9e4f298c1be484d81ca40c2057d01508a6007c1ef80af1e4d0e162298384903f2bc455e843315b9206e413881b0866207a418cd4f074a3542292c0ab0a4920b6418884d086220b272bc8bb14d61b845aa4e0790be02326f4ce071bd129063678a40906310bc21a883090533bd441442578c6a154412b4d2d9a5a34bc1da8e569a5b0edc1d88d2c9d3f3ba458b8b3d217e2daa292ce9f0a4a351a174c2e90c6a0cea744c04507053a067408e889cb30aac14882569a6334c472c83b31cb544d659d835b162944c66dd83328e2f22ec535871716a944ae20a83e6a247007c00680f89e2f1a841594dbb8c8611425f6c57906d22fb26d9c41908a11d9e15980e906f201ec3b34d8f84b6) (ReplayFast.packedGroup 6 0x82422a81b9038e290400f86a7043e0ab4381847c843f007c0dc81c70d4e07240088317054e087c15084390c020ca210fc01f0be20464048901517be087c5d185670c0221ec15b445585561dec2f385db052210e47a0444f8bce335c23c4439a15e11e2194c66f1dea1f443e0885d109e20640c38328878b07f47d5438588be42b2197d1471aa50b960e0854f1ef90ade30087c68553193474941e99dea0e120eac08f04f907366a983a91d7d05de13e8d02809f1d646058b7a8023004417281770ea2013c138800700b604fc0bd82032061061613984ad004505de008817722ea07c45f9417782ee07040c2417780223124369857f0d0e4294003855d00b621340bb8273180615940c281af1dea1a6c62d859d039a2f445308b71191a2dd20e6c7590a3e32ec6058361166506160088c490da615fc00383950d0e016c426817704e6008423382e505663cb42ed848d030a07a47788212830b0ccc475827109c105de00890a5000e1594601855d00b621341908177035e07042a9876b0bea182c0e68307030a07546e8915e83ab1d6487b8c0b1659061638d8ed5030a1d6453486e116a50736008817704060ada0bbc01118921b4c2bf8021000e016c1728f2d0aa607340f48213065e05da0e6c011039a09d415b41cd800e00448528c490da615fc79685db0bce0b94601855d0aca016c2a98395091a124c2688ecd079a0ccc1ac825f055207340ea90131afa2d8424d8b3283ab17d438d81d51daa3d3c5eb8c97061e2912154c611039b1a6c62d859e830b465439641778bb6179c1ca848d1de20cda008c2e5000e00446f082b3055a1b4c0e39090829f147c3cf401180220b943a88203002218ec00382e50be23cb48ba85e70bc2176c2f2829107220dcc0a78daf00b205dc8ba800705ca154c72c4177802245d41c882711e5a176c2f39175000e1f1c1cb80950a76422a0a7c75104ea18ec5e087511e1a303c0bb817f02de42845f3401185ca004415682a90382378403581c7039900468528007055206e40e38011029e17e41888553062618242b281c901e60a9c0d785f10d12113c2f1851500360e5432d873309a211542168439078a1d4c29f8c5b03090f160e483c5039211c4277879888e306bc2df445584120f32227c2a90bf2001c0dc81c70022053c2a98689060e03cc2b282a70be21e8422a8471089e14fc3d485fb17fd11c66b68dd11091115600381b9038e154c34480f30aca0a9c06185f112be1e8422a861108e21e22344c58d0406086a2fcc0110c120aa415382e50b2307c4163414f80220aa415382e50c12053c34443c589de1ab20a7c0110552001c22c8609054e07240dc82e50b220c4c5d78203067618644af85f900360194043810d1b2e1452008d0a50552071c0e0806b03721da40a78011000e0e5406e86870dd623a408c83c50aca42b424a85f309a2316c31446eb8552070403581b9029e004400383950eb60b94199866b0c86334c24a43c5829e03cc34383c48d5b2ca45838b5f1a522d92343c553000d14fe42c8b37093a2d92227cd8310b90f16308810710910efe1b08b3c85f7276c5918df71631053e15481c703721b4c3ad82e5067617e407c800703820724153886107320bec8bb84d1029e3a0400f86350c32030c0d785f104120efc28a91150b1a02dc2f98485078a0d641e684391e0a09721e2c6eb078a1a6c28f8d7d22bd0f1628f87e8877f0aa40e381b90da61d6c17285f901f2001c0e081c9054e21841cc82fb22ee02d43b484cd003e40ea17dc33b0d5a1da407c80b5003e18d430f82fb09c612541de83bf078a14fc56043c5835e3ed488a858d0e421a1c3a98c5b19350bee00f81af011e2f7c2ca844f1ef20ef41e2849517aa0bea227c44f0e421dac3a9c7e918162122390c7530e411dae72b87638eb208ea2fcc2e5000e03842fc8f408eb7080c15447218c2222f459e8b5710ba3d5c5b546eb8c2211d428f8b308553001c17282ab1af21b4c154805921210aa60038563000e0b941558d7905220aa410985531d010aa61728d79000e0acc15586d3055203bc848469b924e2dfc536872b14150aa6003856505510f963e187c50f9a225c3e542a984ea0b941598feb04e2097c0038d790da6154c15582930bb6179c15980c31af2001c154800d01ea3e8c29d83e5066e19ac818817f09210f9630f841507c914ee2ed83bf1bb10f9634d853b04720f947c4903b1e611a6e34d859f0d573bd462d469b9fae35b40e8849d10b914ee3088c5b0b3e07443718b5685530aac6bc81cda122001e00381cc84b7311402e80370565001e2f08619000e0b9479682ad04020aa20e6c2e50399095e3c1823e839b001c0e682091af1073685281cd000e095c1048d3484af1b4c73a800d00ba001a0e6c1cd000e1b4c7b181c917a61aac2ed85e5227e04c42498d310a52187c6da41cd84ae001c2f886d3038230145fc85db0bca00dc12d81cc84af001c1048256890721ec2494257800e17c415982ab006e176c2f2825704b718d417a85691b5d095e03581cd8556001c15980370d9e07f410785671f560ccc1ce825b14220c7a003c2e5000e28340e68007191e35e4241825722dd120e85281cd1f02073400382e5229e323c14782d51af217c429d8c6b0c121a6c0438451003606bc44e86eb10d618240f8848305951bae3bc85bf0ed5))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6bc18b800f1dea414434d822306e60e1415680d9030a1d8c0154385a0a209fc149838502ed0dce1be84531dd23adc7328329a26a0e641dd88fe85cb114c74f8ec71d6e0e646ca407985ca158c00782b301d20b9403c8011062e3bd4828869b05560a44111855318b616347238e691b3e08b47ed42e585560a4413f800f056603a406c80c30022048c18b83730aae1bf41729051044605dc19481850056079467584a5138212643958a5c86530df404083bb1c82366475c83291cc50eee1ad835f161d0e661ae835f15f10dce155829104fe003c15980e901b2048c00883171dea41441cc869b04460eec1b981850a922fb40158c5b0b1a1c1c73484378e12085c3a743bb9396191451743998022414418b86fd0d36088c0bb8373070b06140158c9904750dce22980811dd2390c7638d9b1cca0ca611684a485cb408430842398e562dd20f2ca6118ae246a0bbc4711209053e774881e8247003c02cc0ed0871003e00785650022079460285e704fe01643378ef510161fdc3e086e10bfa18b442284d1086d01660078177029e15940f281c11e2e01646028011062e3bd48288293024616ec29d84fa83cb003c2b18011029e003c0f281c705ca19bc11c83991dea21746e8885885cb053c0f281c700220c5c007823907320b94104812285cb414408387b283cb0044172866f029e003c1558f1700b20acc0f28399229a13444b942e5801e053c78b8059056607941504177801e15940bb42a783060604550423990c20ae4848417782ee071c0e481c1029e003c0088553041206bc11c82a705ca302c424885885cb146c308850510b10a9e33782e484730c5c11c8cfb222601e46e286db0d3108e61538861054105de0a78f17056600f400782ab0f4e05dc61780590022154c2b28329047217d430588490bfe1fba194c2b31e2e00f418b82ab0526176c2f085e70be20a8433385bb0a76023c12b825f06523a4c7148373064a2a821b9c7970fdd0ca6828832909463fba172c31705c90ca6308905082ef0164008827f0aa615942b181770cce0a84194423990b21fdc40c8cc910b905de0478176829f003c21c8239039206e40088563041206bc22c88cb06e60d641de82b9029e1f1c15085f30cde1b2a172c7b91c3508e600782ab0ef6179c2ed829105ca08e423c837308da14041dd90ac862b213c0c3881885cb0aac14885e7001e004411c847906e602145e28553079205da11cc00f05560acc07a85db0bce424404182b9062a4152007c25b001d05466f48e9481f33bd453e830d1395003e07c8011062e08e400782b900c20a8433786b50d521ba436040f982a20e1407c8c0503820f1c17285e70bb60a4c8918455229a13748568425220a413404a44558d4200f48918ccd2226199c2dd8d21012213ec3aa8f79089903e60a880f9055a176c22a845f8c66133a22ac011062e3bd48288a8681f30e1489180f903920aac2ab85e70bb615240f2845f0f8d03e61c2912302a23a2468280f888833b0c733856b1d9d03e624d8011070a448c18b815101f2110480f845488e32cec62b8a4881f300441c281e5054219bc891815101f2002423840f98dfa03e405a8d211dea216c87d8c99107d126e00886fd10d60e140a885f11e2a140431b81e50ace0a842998539016e36bc0068471809a09fc194440f881e3cbc41843098a0a146468e835f146227341848a7e88cf414462d8e94870b0e1460283c70bce176c07a847902ae1f1a227c633176d0e161c2843994760ab21f2cec71aa60eb475f438581c20f9423c907d07090f962f38f00870b03840a88d0511960d641c28dbf07ca0a842b386370a023bd421687d10f82248c41943e58cce16ec2c584fb0c6e459a1c2c3670d99054600881511f86096c11c800f0572021c04184e3070a048c307872518d21d1a1c2c6b30d8a1ad444b86c084730ae402f806119f619bc39c86a882a3004477a8151180a07041e385db052208e4350803d08e2133c6b9861f206d08e60a88c050382179c2ed82e505220f1c07a83e1089e004c11c8551099e187c606826b00f6089412242398ace087e2ed8f3682a3087c1c282b3055a08240088ef50936071c36782930bb6179c0e481af002210e42a884cf0406119c6ec8157069a08e40a88ac101020f92233c3170542444c4ca8119202a01e425684671c521ce444c84a11119119e23387ba895b0c5c86584f308ce221221ccef508e10e1621c80111dea0e1424dc56108e3227418b90511d250e1600883171dea17c40f282a10cde11c410e855b0aa20e140e380f91e66180405b438585561a842f385db052600341c244718fa2202c3fb876110b50796663801110c2199c2ed82a703ca3762233c3170a36302c28387b30e7222d21f2c3170cde0f9439c87bd0f621cac3d74439806e08243504259845a217a0f2c08f03aa07940bb421f843e0acc156876f038e179c2ed8293215e1b3a10fc0f500f2087c0088439227e096422ac5f10cfd10e607080c30022087c2b08ef508aa119c21c82090541115610f825b08a9119e77a880b0fee0a241944439862e444c2dd8c65189e41447148a5d0872213a22ac0e10186004418b8ef5055609fc2b0832920a20a8488985bb189e38a452e843996862a846ae88ae86533bd433787d11016315c42d4259862e08748b482591f3a057c34c421f88aa) (ReplayFast.packedGroup 6 0x414407285630aea0c5c44e8cc1032b169c64540e5801e019473a8ef507be007c2c69137032a1544008831720a218f40728c8a832b3d7c20140e58bc2087410482aa811f023c2b080c1011f003c0478d3501ca08240a0408f801e023c0088a630ac616a42ab837d0dfa096c4354147849e09f2047c08f0aa61632047c011001e298c44e8453011e096c008831703a20f92060c5510b1902ae104886a811f0c5c154408ba35646a46ca402d95be2b8c4e18cc914e900ae5628ac914e233244df402986fa07a2007c00f005600a412c81c106f215ec0818c05052240943b34029801e00ac0e09153180a0a44008831704b200a42b08565089e03042be837309f215fc0a3858d005a05440088c05078e15f427c802d0522176c2f381c1062e022c0558131041e0814112808f20a902ae2be85db0bce0654055408b8b1a004476781b50262083c0fe808b219626da0dac5db0bce065424684931d9a0f920cac15717f60e6c80c40ab891a124c76680aa828f154401440c1801e00ac0e08029180a0a441e38259176e187c0818225011e024c62e814680ab355475d83b31d9500b63dd80790c9a3d4c3d94029805630142f081c1001e09642f8805500520b14619846d0afe00b42b3805b08860d8c1ca83cc805b003c01581c122a617c402a8c050bc200a461982c504b211b42bf827300223bd48288293052217942ed83170aa61bf401683c5018103a62c18b3c818315f482682250482091406080e914e61b1a074c40d03ee19742a040c19e5e1bec18e8830805b15f42f3825501820902014c0550056003c874802b0382089c0088317001e046c14d802d0746016c77a90510aa600a2016c05500560f1c061800f0382454c008831706fa1bf40408ef500b2159c60282910bb617842f383c7038209642f8829b0a5603a40168e4081d303a40ca8c5d04ad065630f80930eaa1402016c22704d601ec1128d991cc600b40ca81b50cd219b47d880971ca207d46a640e998ba091a02ac02b078e003c0e08c050522176c2f3825900aa0dcc0748277019e09441128213011e04c482a41d19dea4142074c02b00aa30142f080110c7a0b12040c7bb00f2048c6754055801e00ac0e09153180a0a441138011062e096408d829b1dea43b482880810746016c074802998b616347238d55005201543278615036a312c0ca8e5507a239a2074c00f00220c5c01581c122a63bd4602829104b243b4828855301030df417286fc80b30e641dd8b30805703a42b0855701d200ac0088317001e09642f880590f1e30cc22385750afe185c0348ef507b61a0c828886904390166008800f04b2016407481e50ac61bf41be8081062e3bd41739051073236640e88399197217c41558e410bce09fc2ed8b9102ee398c1168c99124907962a780e9801e004412c80e91dea07942ad81c917da4144155857f04fe1ea43a78c570e11079601581e51a0a0cd221cc7590a3e146c174835f0a0a2cca19ac01102c507962a88011001e03a477a802b20a2154c0f280591dea414437e8335035e1d6472b83e384e613546b7433585660aac061827f07c605da074c00f00220c5c12c808101d2156c0e482ab05223bd411190510a92163462d8d9f1cd2391c1168f65124103a60158d0501d10bbe5308b77155243045b840e9802203a4173c7bb1dea0792074c00f0056016400880e902c6113c2b281d1835e06163ac851f1fa22b1a0b1cef518b641447b282e68247414424f807881d3003c02c80110aa2154c77a90510dfa0e647b482b30556030c13f902902ed01e6864830b061a266a015c02b0ac2004401585650ab6154407487bb03a2048c015855b01d21c6c00887bb001e09642b280790aa2163418b8163037244541b986f5086a211c24c8ecf09de134c5a24163862e17c415982ab018603642f385e10bb60a440c28b910dea10d42ce8847168a126437140e98056003c12c80110aca01e42a8858d062e03a43268de905de06bc0b142ef9ef617c415982ab05de391c06c85e70bb60a440c28b91066a400c73440e9801e096409180110056159403c855101d206bc0dc8c0b06e61ecc61e82fa81d30acc15580c301b209fc148818501d20f8e1af902884b3071c62341d195be316457040e983a226b446e9041213501e6015855b0246004418b837d00f206bc88a85610aa2114c2c6830901d21c6c37a884711ae42fc2198de91d9503a607481638eb20ba2074c51b1816141c45a8b61158e058c58840798056156c091837d00220c5c00785f105660aac07485e70bc209fc2ed80811722158422985510b1a0c2422a80790e361bd421a8e431d8e366c732822d09cd01e6229825900f210e41f18ac703a2315c5d48a4288ab16346f482ef1c8e39a41168d9e8873096424c80799fae1cdc03c8d9917563adc64b83f1162109667228d9d1cce096475c43098c9a1eec18487b280f3196439b8bab160900ae01580790392004477a905103ca06bc2b18c0b0aa60b9e77a8c5b155a3ac450241e594c227fc5ba828903c900ae03c81c7039206e40d780110246003c37e8ef520a20b9c0158373830a09cc00b8706805700ac11d8d7b1652278c58f889714910ca675c83291ccd0b9e008812300f206bc0e486fd1dea41441b9843905ce2dd221cc399070b302c61a8b7a86e7153c008807903921bf409181c70372)) (q (ReplayFast.packedGroup 6 0x102c19740c18c7a0c5c07a80c1058903d60168f4d0562116418b85f1054a038407a8ef5005a414410e873a8053003c17682eb08a6079444e837d0052184474f80591db1079600786050695073640e85b11041071e8918e88832b00ec02e417788ea0612040c177010207320bbceb31a9a0ebc75c402d9dea0214043802c815f395c11d8c9902ed02061da83a71a9d00ae34c807901020334337400f815e158c008800f005617c40578ef51a0a414418b8c2d0c6e06542ba8c330f1e111c5fb8069043a39d41ed8cd10d050656008802b1a0a06540e486fd001e3bd48288a63062e0df402c8e8c836b01f40b94195801e00ac05786370556178437390d90ac200442f88ef520a230cc5e486bf04fe0c5c17381770ac60aac2f885e10ac2436477a837d212619fc2d98eb7015239e2057c02b1a0a02bc2c680111dea054618b846681f303e4235402d8b2600b2057c00f015e0ab406e82ab038e06e42a4802b1a0a00442a9820902a2006c02f86f882a30c5c30380c19dea414410e40af801e00ac30285e7015e44cc4cc84d51cea0d3424640af801e26ac008802b1a0a15242a986fd001e298c10f8e751dea1ea43c48c990f45023e0498f6c8057003c01581e8805b018c18b87a90e121d3c3d69051182100ae015808f00220c5c00785f10ac615842a785570dfa00b40578ef501820d641a38345036a01a433f8151032a436c5d5892116f61cac5024151841234d412540c1805605442ba800f004202bc008808f0ac6088c77a802d0aae158437e854f062e17c43b981b5037e07941af8cb90cfe10341a68eb31062030429781fd1ca1079659d8587166d06fe75d8e6906be06120a8c00f005602bc008808f0ac63bd401685570ac21bf42a783170be205441a3834506fa01a486c867f041206545c28b710b0e2dd20cacec11d960eb46aa41519dea1dcc0da839901cb2eac060cc9716f502be2a781e4805b00442b081d0805700ac0078021011e054461f80c100220c5c057836306d200b4047802b001e02bc0608363037e0d241a283590a3e06bc11240af81ca00ac04780c100223bd418b80af074615941ca8c5b1d820fb40ca8ec507ae12d441d419587be20ea0c2cb3b21fa2922057c00f005600840478151187e03040088317037e156c057802d8e361bd401684350b3a160c55290a313f502be0728011062e3a3407280af011e003c060839b030a004418b808f1bd2114471780a71d9506163b98011062e0d7c74a81639c023842057c00f011e03040df80af0456301c3008dde815f003c04780c101ca004418b80af032a20c46f48d5501463b2a072c0c100223bd4828855b02c60d6407241638022003c77a90510aca19342ad87bb01821dcc03c835f01c905460e0902e81cb1eec5d587b281830e74008800f011e3bd42a890510aa61bf418b80c10692003400f801b1a721c5c0f88d348183144488f8553001a007c00d80af106207f469c402b81ca0e54007808f01ca0d143b9839d00220c5c1a78021037e156c015830902a2030419f81c104b60f1c2ad84530ee62edc30f904302d6133411b8055065e2d140b181850942210211bcad515c22adc571900f159906165848b6d16de1dc45ac41639656161459741518022003c072834f068a1dcc04780c1073a06fc2ad802b067e0f1c18483170382096c1138021176e187c606904303ee08dc0b584cd02a2114c1a2831700aa34b40b1835f1932398c5d5869c82c72b1c2c382fa8057003c07280c1068a0e741a780210446004418b800f011e06fc2ad87730612114c01581af04120614016871b0dea211c24c832e80570c5c3b9845305660aac69a827f0056058c38d86f5086a3b1c24c884680570c5c015845502d613320b1c1631d763adc75c8eb51cc620b4253856b09422c920b1c35f14620d7442f8c5715ed03960088ef5011e0c5c07285650aa6119a072c08f001e03940df855b1e4e003c04780e5037e156c229816300221dcc11582ab035e0824435864d047108ae2f3835680570c5c2298de904b23b2c75d8e69005600b47e883ef1446239a0dfc0111dea0c5c828856718b606fc61d889d1d9d03962a8851101ca15241be822b03e243620b1c1630aca095a12cc64d04d5095e229808f02c615442ad800f068e1dcc1a983cf00220c5c12c826b04ae20c2135c3171bd200ac0168f751d760d8455d4259801e0044326886b04af08241124239887200b20b1c34706aa023c11c80110aa6058a11cc0111dea414418b845301ca316c7608ecb1d760e9440f422b801a007c00d8d38844b0acc69a82b6832b003c1048d3504b5039622980110dfa18142a081fd10d5023e0088317001e023c0608069032a1d3473a834501ca15d464585ad08190656007819503d31d3473a4195801e023c06083450ee606542b0802104aa033c00883951dea41440108255068a003421383170aae1bf402c8eb51cc60e742cb868f00fa093c75b8d991cf20fc411588f883cb070419f85631ef9065604780e5873a1632060c065069a39d2047c011062e023c0728069018215d40ca41b594c227fc11c891a81830304008831701ca01a4007808f0c7a322c2c681b508164474007874d1cea0d2438b41b5801e1d347798e7481cb023c0728561001e023c07285f1036a301c2f085a4836b003c008808f00ca39d477a83470ee6) (ReplayFast.packedGroup 6 0x13c03a802b0c020bb4024407580560bb42b08d05001e15a434f845901c2187c00987110099013e0148c530057003c2f8804f00ea00a41478c8f1f9236ac8ba860901de03740dc802b0aea02043a68cab0ed2158c02e916f0f421c6465e887b046e120c7388413087a045c8734081801e15d48ba828f05a600442238637047101d6531804f80520b4c015804f0aae048c0f2802905a61824024404f805245d40f8802922ea06e4304800f051e0b4c00882c71f8601d2015c0111dea048c0d781c9009e0bba007c02b01ea17c4007828f1b563f248ba80ef035e06e404085610c06341464e85651e4e18643a6845303e21e8473a82c706a20c1c05582e90eb22b8c6e88ade810303d40078be1005645d488a81b9035e3f240618dab0f56323c1478ef5002217c4040856305490206028837d054e07a444e81771cd501260f880ce805700ac30b80f5001e0a3c2f88081055e01246af80ff21a204b60ef81e3038103fe14785f1198e06fa040c0f5001e18240158617051e17c4148812c805703d4040802b1e8a003a015c0f5001e182401581b5019d020607a800f04ae08ac04080f5001e095c0158609051e17c406782d7111621840f781eb1abe3d9c16440cf801e0a3c43082ca81033bd412b802b00a203d400780ff054d01266d5800e805703d40078ef50022055c02485651e96030c13988cb001e3d2c01581b922e9012622c80f5001e0a3c024855b0ad218648bc8ca722d6232a024c0f5001e055c0088be1051e3bd42f88f4b018636ac0408567044a012413580cf0562141415680588563299c45c8f5116a101665778abd1f522b4a028c05900a10a9e1c28080854b0bbc15282a6855f3d2c00742ad99122c1c44a8a3d0c4e2c02154c3bf162d0a9e28e85c50a0a11cc59b42a59816130a149c43508622242148cd25197a337a139c6ed0da21d3c3b28d5d0f2509ae40c87d110661f04528884e809323944448a8300923e9a12dc0230ed202cc2484259905a206a12bcdab0051092e71e823b813e35aa11cc5bd1eb6164211bccbd194108ae0f29174844b182431b8d5b1196358c2b18ff90a26087e5d2806883d3255c7cb899883cb06e42f88c0117e6044c0f181eb03de3d9c09b8d5f0383182414780110be20abc60081131f8644a43d0876900460d4424b41bf92ae3e5c47541b583e2048a0c4c3c908f1055e0768f4a825b3f240144123a2ea00a2084c5f70c1903d61698028805b01040da40298052155c01640cf83160604457402d8022003c01682ed03a100b607a8011062e00a4007802d0aee0422016c02d019e0624193410982121e32016c00f05d60bb477a80cf0052202c3fb88570fa2153c0168858819f00a400782ed00223bd44dd8a1f0512048c067821505fd048e008800f05da3bd455488e5143e00a45588507042e15bc2c3854f155903d60918011001e0bb477a9051005203d45b48a5d13ee1d8448b81c10aee3e7a07ac1230022003c1768ef520a200a417580f5025a033c10a8f3f1dda1fda096c1230022003c1768ef520a23cfc00782ed05d63bd407a885b0fa21cac3fb40f58246004400782ed1dea414417580f48247004400782ed1dea00a455889bb143e048c47290d3019d048e82889bb0ec2287a07cc6550e8503d679f880a815f0a9c024818b115d02065ba8b0f16e23ea45a5407588b2004c1f08bbe809320641538888805300a4024407395de2af41e98ad280ab085484740298a9200a4024c0111dea003c1768c5b062e41442c6820d042239f40508d54805b36c4605402b86ca0f82014c553001e0bb42b3800f042200a4015800f05d6083410381fb005a0ac4531837d052617942ed85e70e9641e40ab8541226e0464249402d8be20a9407980ef01ba3a2400d834722322e8a014c02b0022003c0148ef50382089c393852b05da0a6c10681fb0ebe0c5c37e905100b235347208e511896064c27b4029805600a43a580111dea1c9c00782eb05da17c4106820703f60ac418b86fd20a2179c2f085db1722012421680f5005a0154367852b0102391473d8e531cce14d41a68441132d015680d832880930ac477a90510dfa0c5c3a58049106100a6015800f00223bd4176872700520bac02a842d22a203d418b9051005a354c04f8e2a80ab0a9477a85f1062e1bf4828821d10621204791404980ea14d47d5804900e60c5c02a905100b20cbc75b83b71a990156699831700aa048c3084055865e015441e84ab216a166c77740759dea03e2016d13d09422cf47778a8e8057003c0fd8207041a00a400882ed05d606fc5df86fd062e00ac016837d010214d477a80591b9a3ae46a68ebb025a071a016c2b104fe0a4401680af040a15f4123825500ea3eaa057c6fd00560f8c77a80ae837f003c103820d00520bac1768011054a06fc6df83171dea414410e901d005b018c102802c838f216c2c1885c837f0a942f887a7038e0c5c37e802b043a020429985391b5e00f477a81bf00b239e404d8d98837f0c5c37e802b043a071c04085330a7236bc01e85e90a6a079421d84611c2e08ec4ea82231cae326407481be83cb1bf40158317038e3424690840e81eb216c42b8c9710ae0d7c41f4029801e0bb4014856681830c543e04029801e084400782ed00220bac103802901822274146863d062e1bf46458ef520a2354c04b8d9d0812))) (q (q (ReplayFast.packedGroup 6 0x80c5be855704a1080e2cc820284a3080c5bd8251166e158c5b88c9915d509461288203840643cc50242518406094431c82790aee318c1ea8423089e0d0c5b2444f8bde3c340348643220e086a1eac34321722d921a1c203140a094418785fd18c63fdc5a842519242080c5028b7b0e56299a101c3431242299c1018251191e2634141829f018605b40a18f9b16f50d0e533820304a2323c4c6828304ea40e47278143060e0c02128c1f504a207b4533433f85b23022128c0c31bc246445df8b368407080c533800d03da2632101c00d131a030c5df833e84031634730419d851e0b446bc819d0c1209420fbcde50add07d6006898c831f17b4294861b0bd105f6006812882b7106c5ec40a7a0121f8a029c20f02b6014c178827b0746149420d80a717821142029c2f104e209ec02981350836029c5e08f1100b605f435740a78e9a0f52029c053014e0bc41078d1880a7029c1788053041e35040adc74d0405014e05382f104e209ec72f8053041e352c29781f71a55014e1788053014e046c0ad832106861a2c34686251eee063c0fa84ed116d07d66a281f50402393466c8e3e84070bc4212817d0d21014e053805305e221da053c2f1014d05f60be813e814f027c0518e2280a70bc403284210d2205f40538053027d029e10780a683333bd450540a784f60bc403284210d2205fc0bc817d178205bc2e781f70236080c2278d010332029c6864199814e346c0cc8d16889f34bc6a88d070332344a101c2f100ca1084348827b02fe05e45e0816f0b9e351410180a71a29111e01186bd214d110677a896e887b2c4c6be8b16821b0434463403980723bd45784039887a28b401c8827000e25642208adb03da034456482f3088d10f62208adb0072209c53d818b087a0c9a01cc03913920bd453d8c750aa2113c36f4039887a1dd4171838700722ba42278f4688ab1544882443d8ab62b8c22a89c9061a29ec003895911e211544e4830d08791156516830b1e9229ea227c4d10c662b6c2698ad10c0211842468bfb098d11062208d04888f192c3858a7a88830b8422082f7104d11064e4800d08822562221c4590c02232c23d836b1a761f1a220d05718c21314564443d860e422453d42dd85ba1c2a21dcc4115d5073e53e830b145d06f60e781bd004510e6187880a886f2bac2c38aee882b187c20a440f95aa062c53a43c7878e05ca0c1c8350306433454f400f801e11fa205cd49096e343a04bcd3d012e3642202cc970eb20d640d788a88807160c7ff862f096e355a1f6c58102410fae78d8c9087b706cc1ed43e5862e01a21f1c1b30d490f8631d820a87b70034499412b8fa2085c405411f89aa3dfa08ec11f0d860f6c08e812b19fd0f6e3618cf519ed0f460048d36878f430c8b043c5a33e1f42058c42901610efe21b87a887370e941cd84788193032442e43bb8af6410a149c88d052622b21d2c57b0a1e06f4294439b8bc604e435342e59e3e0b921ccd183072a1df21c2c787047d0c5630483148707085476440d986ea03621bcc60308bd0dce1b987d0802b18ec314862b09a20c1c27f8015085a31fa1b9c83301f625bc03f90470f810d5e2f7835586523b721a9c4d315990d4637d8410869f22ec0698b3a867f2cdc06988b8821b24140698862810b41940438085010601940308cdb0c32043470c43358b061c02197cc97171e15b2194c459129e1e7218fce0510950c760a28976863340ac4ad4315852e44b2184cd7d10090bee4b2906a85670bb415942ef81e2411423e42ed81e238d2175c0130daa0ddc078847e85d30a5c05982d285cf10d4804414f829e2dac87c8af085cb06ac08142d7992e147c5d5812903662472169c1e71f75074e02181d285930a5464a406380c6017c12142c78bc2174c77c42c58d3e3b72128d10f04a20b1a15ec1e70226433c77b868510e200e215bc75902510ace6a1870c856309041288212855f00ec1c142a780ee2f74153816e855b427420284071b523c32153c0b5224d0a961038dea852317545cc40e381c641e2139c31903d909ae1f586f302d9095e30284970bc607ec7564239828a319a11bc2f100b609d412085531ab108ae417883906b620820e6c82b0399089600f8dac8027117400941f18c2e3cbc034817f049a44a419685e1090e1754296831e83df2e94048831703ce441c7c781f5057a03520f5c00d0ce907a60ad87da83cb0a2c0b741e38b063c620e4c3cf169907062c28700837f3b7407f41b985b60cea0dac5e3215211f20bbc2db1e89055e22c836b1ac204ee1bd836b007d04b66e08be917fa0d1c692412388b21824089905481ff2efc4c7845912ca358407b40f585b2084a077c113027503866b382751eba286479d40dd84ea086a06ccba121524512067cdc7119502ae30485e909260afc03440818c6e2fda03ac65b0055013e00c801b0a2901363638500809321141e98832805b2c3c5a583d316e900ae78f890a8053030c002d0e5000900465af88b3030e2aa2006c02905a60a3c00681e70c0a0b1c0088fc3001a0a3c2f880110c0a0b4c0f382c71f76045c5d29081022a0132007c02d02e5003601582ed0092003c682874d1cea00340108f3d0c0215842ad85f100520a3c64e85650c3e186411b87a110f63c447384049805600a4027804918ea2fcc06c8619025901260918029051e) (ReplayFast.packedGroup 6 0x9c25481e2874331c402143058742146a066c2150609031606280cd10e6034443240bd88ca02f21d0c96501f60e8488284590ca1146e28880fa83cb079411f45159dbe3b9c2978e5a8a271cbc31544ad895a22aa23fc00d081d02c60b9847f00ce43aa043c0870eae02c2288c4590f8d049e69381271bad0886110880e8a1f011c0f544f981a23e32184c00d12d109460fa8bab161e2d2c7d48b74808713fc300804305d6094426884d310021184246850f1b02283a128c511101213fc2a88308808713fc2b284f8800b0dd40028f550086094227cc4f91006156c27f44f98a26003401384c309f206cc525851f01860d641af847f0ffd13e627c84fe8a27130c3fe88071fc6200c2ab8335101114462b084fe8a1f159427f42f9801a0be227fcef510150946128847e89f313e4319857d0c0234147758c9d1e6a0844337888689f3130c2a887cf175613e41ac88cb0f9113e61af8bab0aa21f3a27bc55b011113ce1928c7104be06bc44182408987130c41244e789a618ba261c829098618d417985510ac2208c01c85fb1e05130e41484c30bf6197a261c80d098600e42c1862b06161fea270c5610071130e2b088288907037487f444384ce3f4a21dc5591196055c22140f98c6603e21ddc6170775107e17180ee87370dc41cd408585c60212164c2df0591103e77a899286ab0d3420f8a650c91055e1b881568633118c24142dd81a23f2a014c61906a9005616e80890ab600a477a8557145e384c5178acb050600e414d829f063215240fa843b0bf6430400a8a7c8053155c01c8ef5145e2bbc141858309c2223c6dc840f053e2b2c01484c289c3155c01c8ef515de160c517859d029e03642a488f3191a07d2207cef506a7057453e42dd8112156c77a89ca811313842b0840f14ea001c4a98a2705060a7c2078a75000e254c77a8ae505ba2b0c068808885bb13841a989c3081e0b7453a4353881e29d477a8ae50c6a139c2688353081e29d427984e709a2001c4a98c4f144e050c621435386a613f456a44f3881e29d4003895315863bd457282f520ae2082273ccf3144d103e20789c30072139c27b440f89e6103a27bccc915bd103e0068a270616254c1418ad506420a7c1938d230186103c57282e101de2082273cef509cd13ce77a909715c913b616c8b7889cf154457244e19dea2b92267c9f3061a2a720f1c4cf09da04a427084e712f2141c2c18121192e15f40f1895c89db15844bf44e189c213b44bf812912f6139c4bc907f118113b677a85511301139e77a855b1301138677a85611301133e77a898087df3dd42ce83ef0a310ace22c82b289870b642a48453029e4032175cef505d512b606981bc85d729742b28ef514ba156c17544ab8a961e145ee42eb85d63bd452e42eb801a24ec52b82eb095623540d9855118162962255c63505e63022175c55114b2289452b84ad0956003450a84c30ac2296c52c85851ff623542be82e10c0617ac3a384590ad22efc76e80ff0026089430c82eb00ee1e6c62a82448987154426144ad9ea606f2255c4ad14ba2894519856114b610c480484aa895b289451984ad14ad130e2ad8a570aca289452c800d1276267c5d5835906be06f47ee847e895b0d745d340f98c6a03e2255c55114b10ffe22d84cd07fe43c2201c7d1118e034448244018b1610fa1edc3db119d029e8b18fde804f10043eb80270fc612ac3ee8435014e100a255c4030c02100c01386330aa232743e987df0fc63cd466487d4880315942014027804e15843f240a78b32029c20040278a9e009a252c56b0251128e3ec8bef0fd50126024885a893f211458f84a115a5126e006895a892f414423944818b0e04a2239ce931d1e0ebc69e447191b20c2c472446d8bda317a1edc3db13fd11ae0098cca85f7330c17d41ef8b0607ba066c0cd019624b21e3ccd1078d119e2f68d8688130c1c6f740b5807a02d40b580f688073bd43f244018aa21f7a0b8c07702e20a720ded005037a2a142b085510ab6100459041bda00a06f4190840908062c9a204c5612009100e54290c1147d10065918b27080623f4200900488070034018896688032c8c2c285fb1c62422215bd05f056d0f768288e1a874b10a4883432f88320cbc688868e865f10243aa807c859b003407b42c788023172148ce0f013e34ac10780a51c9503f60598037026203f2128c0fb01ee02e423c40fd801a03f2110c837030e1ed20f7c507065d06f62a88b22831f0884049901e82e305c410a8f1a8307060c3df414b8616100a09ac6bd059903762bd85df0baa17742f086170a92155c0e2858d031e037403487f9048e083c10680d481bb17842ea80dd04362e9418b81ef041a1a4a06cc57b0bda01dc06c8ef91df60b1c14885dd1b5207140c740d984a204d430c8bdd123e02d403080770bda03640de83691346450c65e8e85183d036648f80610ebe03640a5820f0749052e3af8249026a18642f684610f0504d648f80610bb209440e2875f0492119c0a5813507ba25f209accb5026a131a233c91f00c207143af820f01b20e964c4800d041a04fc1d2445d838a410a1ddce851ec10e9603b82a7074a0eea0fac1f514cd113e63881af064a19f412f821522ad09460e2829c83eb07d41018aad061609cc12843d597d6097c63d43438b823fda128c8b904060574556420394ce)) (q (ReplayFast.packedGroup 6 0x2efc07880df02d6021c30088cb092636a41a2807500461e6c30f80b4810f2efc079816b01be03c40308f39008e002c22c85ef012e021c302875700ba035430e8299033e06ac87782450af61f844654087810e011c2b38bbf012e021c0788f390016444c0238fe900ba3bd415081f510ba20cc0e084c2812f3ce400582f9177e05ac13a89511e72002c17c8bbf02d609d414583390c3e0a92043c277177e15dc0b580df009e090c043800b182a025c79c863105f2186460a80f101be018401180f3028617bc77a821507160954828908301823a5204bcb87077601a2043cc630c7209e44a3401d9dea007203ace77008e35dc0ec4063863a24f2023c553008d013e7e38246809b0c5c1ee40479dea011c2b288cb06b20392023c56511960dc4006800b08b204248468986807b160c5368cf3141500664ff8b5f1696005e44b8a608017116404b800b002e006434f88cb008e0d9401e861708f60fa40348553001a06dc03d82b307261a2201ec00b0bde018c04b80191196182422c855300e900ae31c85548033002c10385ef08b2182403180970016006400b802b00ea329c78f804f1faa1c32015cc4501a9006600581c3001600640f3802a803300640318017134a2efc3a682cc8057081c18a40198016082410380d4802f025c031845923062ed421280171dba0e7400c86190c2e07c480f8cd308f23e2c61184070a0100668c184590bde14f48194017976a460c2128f390226002c04b80630c1211642f7869f03e60e5401581f1203e11ec62e8f8a8017025c031860908b217bc00581131196005c0f98bbf00320b241cc4017802e002c04b867b1da21e7200bc00b0226116434f857d119611ec1bb80168017025c031860908b217bc01e800b0033006402f804f210e17a2005c00b0156232c1b2845905da2efc06f802303be116400588cb01fe002c465860908b201341de8492809b002c05588cb08b20bb41b2804d022e041409a820d08b2002c02680ab022e021c04b869f177e298c4658365007a0bb406f80230bde18248ae821f0356030c0828359070a455c8ad90e10b1a097420080f4820b0afc60d8189042503d6254825081572efc22c847922f20682026cbbf009a002c031803d012e329c0278d79199e0acc0d388cb079209d407a404d807a002c34f80630c1211642f7861b0c32177430b876d08f23fe403483130622025421f839720aa123405582c3074a041410d403d8aa6002e5df803d012e002c2be845900c6186c2f78c19184500f604b800b010e15dc2b3400b809a002c01e9042809b045446580178eda025c031860908b2124c6498345084a44141c080170c32185c0f8901f0482094c669817f0099005e22c85ef194e1c543bb8016822b1db404b80630c1211642f781151196011402e81570cb60e0401181ab053a0686006807a82af185c0ab83470e1d055e06a8f9500d102d60d58244812f15744c7806308b203742368ca70a1a15ec0e2876d044a00fa043c06308b217bc465808706ea0dac1b880970c32177430b85690a8a3fe403480ab057e191a04bc0870af6232c0318459194e11b4291876d02ad021e83a80630c1211642f780870226336c04282e3059618640d2879c810f2efc22c91791196018c006807b010e18642ee86170ad2025c03b8da8812f182422c85ef06963fe41de80aa810f0b8403186090bde232c32d8ca7177e11648bc800d00f6037c83a8569015e1d3430f81a10356069c09a82410bae093408b831a80f7005c07b40639196025c4c78295052e018c02f802306ca0d148c18cd106ce178409d828f0c121164043827700f602d4878848d09260d2c76682c1089501ee14b8063131e0a5437d85e50c1201ec87089d2818307d486d8b83090101ee4c78295052e018c02f8023068a1164060816d131e0a5414b806300be008c1b3807a810f263c14a829700c6017c01183450bde021c08b87a4810f025c4c78295052e018c02f802306ca0d9c2298345230633442f0813b051e182422c848d09260d2c160845d0a4a25f401c8087085231b41674097931e0a5414b806300be008c1b28345230633441b385e102760a3c2f2860908b217bc3428d7f091a0d2c16084db0d7e341404a844d0a4a02242b38541049e0adc1094063931e0a5c147845900c61a145df88c9196603dc40986f705be0af40df40638c1211644c78295052e09bc011834509260aec1608097051e018c1b2918304b60ba402e845d88a6112e292821301120ade0d782b685d3182422c898f052a0a5c1378023068a124c15d82c1022e025c147806306ca114c2469183052e18244be805d010e10a42928de9059f3aac0518d4a84df096c1478295052e018c4c78ed10dee1d34364425b852a15ec22e4097852a09bc0e2829504de15dc147829700c6178430484590bde19c43c3856104ee0d141b2824309261e0c88782bb04121a8c7df80970a4a3bd40e7406388b21a7c2be846b0966410c38884af00c503fe1de878a81830a5c5e18bdb1ebd02be011874d01ed007e22c80df08f2005e00b81150c12146a00ec0af0181005e2258465022a0a5c00f8009002e0074304800d01f617bc811825b01fe10940f382e9059e0b640bf84d71e45146e1de902288970b7c08a8315003e002400e80170c12408c12d842508950c8e7378e8f0646387a254ce270c22) (ReplayFast.packedGroup 6 0x2ea07ac05d01ea217442b80cf107e216c41980c900920d84082810989fe033c1e7800d07d6009a082c56b07f2026c2d040f590ae02d440c8279019e0f3c41f885b1f3220cc03b875f17022752067c0f5042a216c082885d0aae033a082c0f5042a216c5578ec9016e215a07ac0b5103203d441f805d020a06bc50d810910ae09d4102823f106603240339026821302d440c8d6701e9041607a8105016a359c40c4105816a206407a885704ea216c41f800d004e32fc41982a30e7a25ba07ac85b0256216c0068105078a15c428480b6819f2abc42b405d801a03d4043805d06e601743e880f5023e012404387c1019e20ca02ec0f5023e01244228833010e1f0408480b510321b4408a805d10ae04cc2bb885d008e19642614133a2e205540218145046a305c51b83e9004244e202ec57b0736119c67e85dd04d204e402e4115810e003406bc02712de07b427f408781ea02d440c863b010e045406b896b0fa233e4099845b0362003401387d110b602d440c86d100860a0c62b83070d220ce2099c00d004e216c82981431f36010a08ac0f51066216c05a8819108a045441f84570e923bf208ac0f50092021c2ab885d1066232c1ac83710cae130a043c1152156045405a881910b6003401386d1010e116c0d884d90266050c0218f9b0fa209b46d18c1c82673484043c0f510660124043816f00ce0fda043c14301ea012442280b5103218ec0434115822a030c42b80f5106620fc1b08133016a206407a800d022a3c3c26a89991f262f32099ce151089045642d80f5106605b40a18115005620fc08f84c11089047e05a811f103104560b6814310b6003401387d11f3613fa07ac109016a2064006802701ea0db43e88133022a215a099c0b51032042407a863b0bda082c2bc85dd055a14a207ac4ff01ea00340f68026825f0f3c1ac819a822b1e540214109835e041600683a1004d03fe2ab88571066153c0fa85631a3a130a07ac00d01862efc4b740f1818605c2072c57d172903867ba8b9f0c5102d605a84fe816f15240fa40b5801a009c05a815d0f8102d6185800d04e6009a057c96310da01bc46340ab824e04940978d0a812f03ec2f7916c811f3ee40444087a16212fa02fc2a318e2202c0688a4880b33bd4028404d8b0a144a01ec01512b5004601e84fb007a002c0088fe91196011c4648ef50aae2efc015845918ba459c6d280ab0cce04cc0268e83011e07d424b8058809b1524784403d8022002c2ab84d11dea414431685fd0c5e00f4504401191960044464804d1b9e2f5404b404d802223242be88cb008e013446283fb216e13ea026c00b008e00445df804d010e1374009805f062e023426d88cb080e0f942be8ef520a2159c0578ca905f244fc7498d3d076e3a42057c605131e2efc22c85ef016e1c744be80ae810f0044465840709f5013600583e5002215f42f784111e2600442be84111196011c0058da509fa33bc30c82b9002215f402384590bde11ac2b386051e3e02d2008c011119500767f681e2802300440058bbf05f204cc026804708b2030448085670aee09dc3824011977e011c0058087119603047f080111dea025c00e808c811f023c508844d0d723084234401d862e414400e409780160f946b8401d9d1e11cc74983ab01563a42008c047177e00ac22c801d012e039477a801101c234740fa40e58182240409885250a9e114a070c8951506061c58340979dea2b74447818714f9021e5df8087008e3f844654087809a36245df80471c42021c71183f1012e038470f83ab1c49038671180c11c3a0ec471240c1868a3f7a043c047010e16bc70f4087808e021c6158bbf008e002c6b88e25015634641d7808c815744fc09880a798de1132043c4530bde021a04bcef51579021e615867e80eb125475e8490809b00ac62e8bbe8057116423d802b008e3ce403a845905de0174043800b012e0be477a831720a234f4749804d0986216c42e83b72015013618b90511d2634f4097804c812f00ac22c8479008e025c0798087001617bc053916306d61982053c00b072201d422c8479012e03cc06f82ef008e17bc01180ab0f3606ac8778d67014d02ae04b80470156119c0ed8c22815700ac302858d08b201d417780df00160e440118479008e3ce402e80870156122c2448667173a05bc48f90150ff219ec77a80e118b6080c0a781fb1dca35a477080c10a2902ae01586050b1a116403a82ef008e3ce402e808701560244474901514723ca448f8ef518b6053c7728d6904963b84060c3af00e502ae22c807505de037c0058391004611e405590dd196e0ffc03b826d009d02ae01586050b1a116403a82ef08f2011c79c805d010e0304785848f01550306015858d08b201d417780471e7201740438f1d1e2202ae65a8ef504ea316c0a78bbd1ad100ae22c80471e7201d4177805d012e021c00585ef005635c417c8ef501560c5c8288e931a7a0edc33f8e90815f002c22c85ef0c0a187414c819f10a502ae2618a7d15ba41cc4e540979e72011c00584590efe185c2ea87c7229201a4335913f092207c434b86b6810f3ce4023800b08b217bc3008bbf20ea1f1c04385e1062e0d54034408791963ce45df800b08b218043e3834501be3cf403a82ef008e17bc3a680af0f3606ac14e80a70a8a10ea03acf39001611642f780612226)))) (q (q (q (ReplayFast.packedGroup 6 0x42e2c2918c820f157400a81c1016d03f62ae8014813741d404d90008143229c4f78df9163d026e77a80a1013641d45a580fd04f215dc83a8b550a9e33b42c381f481fb41d47f940a1a0ea3bd42ab8b568137003483a8ef512ed023661c89e680972bfc5a78d291639000605085ef000203f405081bf0095000605082110001012e0da8015038602342f685ef190e073c656804b194a0e9c651837d0136041a025c0a1039e32b40e38015036210646518209011a321c62680a103fa0a440c9811b0bda17342f585ef0c4217440258bf50922042c64f817f0d72090463b8ef50452246c1af8904839f00540e183ab076232940d88ca2838f028489f8000838702841088cb0837f17342e883c3092506d610880a0836302842f685ef234d06ae1d88014834f158c00a41a18aa600520b8cef503e9055677a8ab281d303a459d40a182aa02840528b8a82ab02345cb809f1849041e651840717950336536858314d5023e77a8004811b08341078b9b013e30a2026c587009902265b6858316dd01362c28b72809717bc07e8000807b15f403b83df06c6104a00ac00d007a005485d8155009a29dc044804d009628a4185808d09e623ba046c03d09ee1e54044c04d02aa255201cc30b09a612ec7fb84e70b86129417f4015807a00e42a280390a2e023400682b5009a00544aa4039811200f42b08039011e0134025815520c223bc5ca8ae6811f00f4006804d0aa22552046c155009a2714046811f14ed0236083804d158a001c4aa803d0c6a2b5c02585eb17ee2b3c17a86d709850136046852b019a00e46f4804d042a423c047404d809a14ac6f48039009600f42ad808918163e842cf408f94f24304515404d809a00f42b080390b0a099c2cf404d807a023c31a85fb05e615840268038820f418c01e40a98b0a1674054859e811f236c0478089001a00c449f404b807a186c0b8833d007215ec025800d0252160c2be894d020e02220b8c08d0096003449f8937117e0c2c0668c310071012e0b8804b011a068401e84e10096069c01e855111de430446841a79ff606cc63885831455068683088da8097186c01e833d0afa00e402581a115762b642a88c6d186d0686283804b007a186c19e80390afa160c0d08ab51eea154455c8fcd0a62134c1eb41a1807a186c19e8039033f160c083c50707dd012e01e9097007a186c19e80390afa023402589bd15764104537404b833e00f430d833d020e141c01e851900960d6417b8cf0809700e4283808d0a32012c1b09041137d041e261803d0c360cf404681a1034e041c0d5804a820f023401e81ab09f2041a0d5c4430071069e16e89be834300f428b857d0c3e07620cfc03d0c360cf401c808d138e110c53c4171811e02220aac551007903362b0803c811f156c01e408da0ea00f2039c0cd03c500f677a803c80ab0c2c139403d89360154447803d145e073c1394055945e0d4c01ec00712b60234447815511e60154565808f0a2e034c630803d1395015602a803902aa23cc003895b011a223c3bc8171011200f44e58c6118e62fbc0618005035e438c3918abd029e2b741fa892317ca01ca01ec007056a00f20b8c00712b6055483088f282ab2bbc046888f00aa00e4003895b145e3a1c5658583231a002c4e5408d945e015401c800712b60234479815515de055e64680b682ab0554479408d95de001c4ad828300aa00e40ab829f18e2030c0d781710312023416c802b01e906262a48d67070607d20abc00712b628bc31d8aef02ae05ac19f88f282d70a0c2048c5682af2bbc51780550072272c09cc5fd061e2ffa02ac13911e6003402a895a8273003409c895a82ab1e5404441398aae02240d98a4e80ab2bbc517857718e206bc13b854f048207d421b8054826f0d3c14f413598e229aa099cf7110d904be53081b3127904ae108820f0665014e0298b8880db0ce419b806d0d21047e1868325014a0c9a08ac115020f041c2a88a88820f3bd4547906d020e2a342c2812b023e0452095c10701fe2a3208fd097023e2a240838a8d00f2374208fc551022b3bd454741078a9e2a242b08107151d042606e8466820b17bc78f850f03a611f207fc6ff037900060008cb081eb114c1be814f00a23a6206bca2105d5033e67d81370009033680b8960802f005c5af40c991be413c48340bb893230e205cc551163102d62a8897080bf36e458f400180022f8a024c8bd0b0622ea002c05d0092217400280c92016216a024c0ff000b012442d80b51032001431c805f10ae150c0fa85090b0e120c095856e80bf00340138049016a20640028043050615d431c885b0a0e017c77f8ff51fb21f440d782790ebd017e42d800d004e012405a8819000a010c14187c104661f446388c6304f206bc42280cd0409001642d800d004e21740e3800510ae3ecc2ce8c971eea1f44216812e800b071c024885b016a206400680270da20dd400280d9036a1f445dd8043025644541418c5708721fdc2a482d904010016024800d0009012600680d70172217400680270092010c141885b0fa202d440c80cf079e315c18380690ae60f1402f40b98092216c02e812b0086003401380cf079e20fc5c181431d9207d46488845096e05b482984bd016602e40f9889c809302d440c80cf017603640248d67042a042205dc0f500ee033c1e789d506b2) (ReplayFast.packedGroup 6 0x2c6c4c34209930e080e0f68a60838715dc0e14201801a261a0ffca09061e29aa0f9c4771d1107c643583cd0029046e08d8c2681ff03fc7ef40f198e207b40d780f0800300043f040bd800202f20f5c00105c900a6000802883d3000419741e780020ca20edc0011ae90206000808083a700041bf41cf80020c620e3c0011e45070e0008bf6838300048b241bf80021e920d3c0011df1069600090d6833b0004609418f8002339a0b7c0011e19056600081a482a300042da411b800208f2083c0010cfd03fe000865a8193000431140b9800217a205ac58d1dea0be40a840a180023f540f54099828a026202fc0010c7615f45ee8ef900ee247c8868f6b03fe410a021c05f0172010c05080b9008602d44d785fd14260c3c5ff8a94817341d402f40b580be41d4021805f05c2158454b818f1526046c00a8d0505ce2a42050c561152d010e006804280bb05bc18182428087010c02f80b50086017c2b089751ba2010c18589388097160c0944043823e017c2b0805f0aca017c021804b20ca02845a0819d00ba005479c80bb16390286021804b033a0324050826320be06bc02f90650aca005407f81070a32171405c8fcf167d02e605c805e820f01741ac835d06be2bcc2a588fa81ff16145d5835f01fd032679c805c8143017c021804b05c60c94183841f01860a7c13f8bb88097017c025856113d9012e02f81c30096279402f85850aca1bfc00a404b80be45042b0855109a227b46be89e88087010c830819c8087017c02580a120f6010c02580c900ba00ac0ce80a1037a034427c82a306c206bc2558afa8143032402e802b00be02840838abf1639041e58d804281cf129c00a40c980960c84064910311a5012e025818f121202844868dd10616234a025c10701ce017c2b2800100be18cc190804b1df2335418b8158809700540d3805f0ac20054025830d13da273c19a89ea8097017c31981d90aa2012c6e8844313d1069e0d38b4715fa06fc2bb8335169106fe4f3830d09e629320d8c30b089d010e02e80550085069e02e83d514990676083805d00aa29320c7c55100bd046e2b2805e820f156c02f40e7a12e017a050c56100bf3bd4050805f1602039c5a5805d02360d84083411b81ce2d2c64b8b54820f00ac58f40e78aae2d5c02f81071601017e02f8b570382295402e811b01ce2a6208dca55023627bc187805f16ae01745aa818f0e56243a0c7c0010c7215d43118077132209e47c582090439046e000805f16ae15d402e811b0c72188c0c7890f00ee09e47c584ec831f000408d805f16ae2d5431c85750c46295410b8fb312ee06741688c788237295454c805d01cf046c48783d501cd046e0d88a5480bf017402f8b4b01b2046c1b4857906de2d542c1890f0b32295410b81a70a921634641818f1909069e00a80010b06069c7868a990616315c0dac5c30c55046e5aa858300ba017c5a580d9121e046c281878114a9046e52a805f169615e429481af0235069e5a1843504ca168a05bcdd1016d017e02e805f0369046e0068c7112ed039e006897680bf07bc5aa405d80ba3bd402f88a701ce057452a406f8862005202ec05f00ba06fc832806f023627b42a889e92182267208dc1bf00ba039c0378281023622946dc8b1d18c2030c23d82f70bb2117a08dc44300bd039e006805d037e3bd44bb9065125e01bc0e3805e80df3bd4006856112ee155c77a805d0ac22d2c3c988a700de0b243ce8b1f01a63e3404dc35f034d01be2b0805f1dea047c4f7405f80be00340e9405d80de026c4218ef5037e158402e409b80be01bc408809b08861fb204dc06f1dea06fc84b805c811b0d7c00a406f9dea0234037809a811b017c54c88a70302440c52a406f811a046c0df805f0022023477a806f1696039c0e780cb1496243a037c0e7039e032c6e1805f011a3bd42ab8b5701ce2a640c081cf0196046c7aa8b0102d2019c037890f0af62d54122829f042a171c6f641cf801a02340e7411b811a003408d81cfa02225da08dc11b01ce00340f4808d07463bd424f8ce9163d039e0469011114d02360df805f011a22042a888a11a0a158417088a5199221d2046c08d177e06fc31983a3001a046c2a88601193a0c12046c0e70196003408d80fb039e12846e582e10ab60a7c140808c839f039c0df8633193a31cc4ec40e7801a073c073892e839f425c0df40e780be00344a080e710cd06fe0e78561037d073e02f81cf1dea2a620e7d0071dea295400681cf1b0a219a0e7cef502ba229a0dfc1cf037e294c02f8a971b0a22920dfc05f001a06fc0e9ca131102250414181ed1b72030c5df8114837f073c0e9887d06163bd40df88a683a7061c0e980ad864e026c21a80ac83a7061c8818ef514a9073e00681e300be0bac548815d113d071e4ba8551199225c20e1c55113d106fe45185830c5617ec2a888a08137159400a405fa0ea3bd4050809b001a25dc4538a550506002c02f40a181422d5c52a81bf0383155c5a541bf921e06c6006879512ed0286487800d12ee02845a58b550a9207d46468a54814306cc6388a548137003483a8ef512ee27bc0d88b4b1fe2026c00a80470141026e04d8ef520ea06c45a581bf16aa160c38080e5160106fe83a8ef503622d2c0dac00d12ee418448740a19dea41d400680a112ed06c677a90750a9207d404d89ef14aa)) (q (ReplayFast.packedGroup 6 0xc2c890862a841704240c280d9081e41040a68287008e023c6f3816481bb155c207800501ba06240c240dd8aae0374190863d0415080e101800504a600141018549048d09562a4800e84a7012c847817084a3051418780fc849f12b40f1424b86ba0052123d05b001d042e14182810215090e0a68165016233840c240d598c2035211ec143099508ee21780148193155c00740518c7215dc02880c8847300147f3800e8043008417d40cb8a9e05c2002c00d000a032c2c48ea10252057474540cb82fa00142c48e8b0616032a11ac54902e1017e77a805e84673bd48d640e99dea03a2007cef5001d033677a80cc825f3bd409741339dea04ca0abcef502ad062677a8188815f3bd405740f59dea03d2024cef50091007677a801c80c73bd403142299dea0f6a10fcef50805087677a8470821b3bd4086421b9dea10f2104cef5077d080e77a90f484033bd484f41ff9dea378a012cef50049053e77a814e83eb3bd415441e99dea2f420f3cef50d29079677a871e83b73bd450f41cb9dea2a820e4cef515f1070e77a88f883773bd44b141b99dea2a0a0cbcef5162d064677a88bc831f3bd443141859dea252a0b2cef51279053677a8932828b3bd44f141399dea241209bcef5124d04d677a8916825b3bd447241279dea28f2091cef511b1046e77a8a6c82173bd44d440fd9dea2922077cef50e9d035677a88ce819f3bd444440b79dea21fa058cef5118d011e77a886c807b3bd443c40179dea2cf2002cef5007a010c53580051176005c59d80b10dc2282200bc0b7008e005a058cef5016e29ac01e8043000a22ec0a280170f523d0c2688e87025235e416a8de103761da4399400582fa3bd401e8043016e00645b48dfb019e2dfc5358897141207b407880c3162a10cc36c80b10cee03bc00240cf9dea29ac01e8043016e18e42ab8279001e033c45d801900a215540d38b6916762c541b0800d025213e444b800503722822067c17d1dea00f40218a6b019e02da00bcef5007a03545b480170c72005402180b700a215540d386ef1675035677a80b7002e001c0948a6b007a010c00c88bb019f05140b28fae802f3bd4535800702520a0c06788bb026e3bd4535803d002d033e77a8b7f002a00f405b801916d237ec21a84ef1b1a00ac59d403d9dea035401e800d019e04a201ecef514d602dc3d480fd021600f4003410b816e03c409440fd9dea02dc0cb8b7f01aa00645b48b3b14d62c54219800d025203f403383f9204e003c2ae808681fb3c940b940d59dea02dc535800b0ca6282205bcef5001a04a449280b7001e06cc09a40b79dea155c5bf80d503fe02da06acef50aae2dfc06a8307016d03566f7855701a903be16d80ee81ab3bd45b48b7f0a9207d417380fc819f0d3c0f68a6a81973bd41398a6a81133bd450485831415017677a89270b062492025c04b081d013e0a68042809b0134044403d80a215f403b805d007a063c02740bb8996010a055c4c7008502666278042811702ec00a408786b6005202fc10d030a43d4069839f069d0146028861904223022028c0d500a201a413a867880a30cb40c84019821200ac6c5881304ea307413582f30c760cfc006805f00323bd41be83c700a209840ed811b03ca01c4043844d2139021e00683c706fa0bcc028826109b62f340f4841d04ae159a00ccf7f09a209d460e83071e9e362c1798813010e158c13a8019183a3dfc1358dbd0aa6316c016c127015608ea00cc2111b15003e00781cb14c204e44ff8cf3001e072c3a48aa8802f0264021400f94c2080400b80050116072c554800f0402005c0028b5f005a033c021400f802e00145af8a6103962aa410d80cb005a003c82c869f002a006425384ef05b210d45d98b768197080400b80cb0009022e3c888b2802f022c4ff8209002e010c4598a610402042c7928be8821708045308e871661022e0f38a6104020a0c04581c3116607240e182c50259022e0e58aa905b6042c3d1808b024600a418983368117416400a8b5f03962aa4045905d210a2dda0f3c1cb15520b6c089810b16be29840f380431bb60b4c189912502462cc404582390dc640b445941e794c2080414187a3038622cc0e4861703cd042e37b89ff002e010c10181f50ac629840858b76840729844ff830f040508260e58aa9005a0062101c4610dca3eda0e5c20106421f9c530827302ba22ca065c8b30196080a067c6d7019d07266dc8b30838700b4006898714c21f9c139402d801a00b20b5c5750c720322016c02d02d600b448d8321027227fc006898705022dd43948a60805b070c006802c8387185c3d18077034e15f40e1800700ba00f4198804f809e31420e1cbdd0186082202ec007007a072a016c987161e070c2308a61005a2d7c0cb8b7704ea0bc4199903d060e3ebc02e814300ce072426641c3800a261c0158b3101a2080a0cbc639038505ae5308b5f1236261c3d18283001e05ac5ba8c57060e0b6465b833311d21a420b5c9ff130e0a0c48d872916e9033e0158b30805b2984067805f0c762ddc0ed857704f2070c211802d032d04e65548da71552003448d898716ea05ac53040cf96ea04e46d389fe801f003c4ff85fd061e13947e289350031003e06788570436087400740cf991e261c16f81ed018605cc01a8113019d087606180f303da261a10dcb31001a) (ReplayFast.packedGroup 6 0x4c40ac8212808b31d446583590c02187c2a889310ac211645c9800d20ea15942ad800b03aa3fac6108147008a006c1c7848d1e220b5c3dd804d1d823b2c00a8ece808b1544300856104be31d446583590c3200342b280c30ab603fc13f803f05ae01342cf403f85ae0a7c4c2401f80c2019400f402181ae07b4039400b8042156c005401f8106018a005c02111960dd41b8801f0c12002c01a82d903d200fc134814f1cba32bc104813b0a42069201fc1a30352088a00fc98f003e2efa014ce391c6e12dc6f8401f803e00847f4800b0042011400680f70aae030c01488cb1ac60dac03e80cb007d01f630d861900fa0672014c00b008a023c014800d043e01a40c281e3081e062c073907080d307b409182eb03b60cac08d4045977e11640109183176a10947f4804501ca041c23c8069068a05fc26b40458052008408985cb08b2182405c827f018600341ab829f03c900a62ae8021801a2efc11c88cb005200843a68239008a186464e4045977e08e4465802900421164005804501be08ac09490750c12028409e856505c215442c6804d1d5e07641b3846b0d7a111c0ef811711da0c6c1268fa483b3114c0608eab002a3a8a09ec55f0c6204f40ec4029810200a2094cfe50a0a141c5df82390186002c2a8812914962472014ccdb23060ef4014422ba12e08e210fc1bb03da049a0f9c005192e003a0f4c2d9176507060a784531b2506d63ca800e82f305e40b84199832205540ae811a831313e40474179800a1aac847416fa10a023a0b6c1e31a3e00ba0b3c14d061a06120b0c00d0309056e00785490aba05c40379008821b04dc0f4859c81c305c43558f6481ab3b5c76d84b71c1102be0068010811309cc752407f85b2042a01ac0351efd011e85d863b008e13b4183800d0022014400481ed053e03340da4047a176003403f8010806b42ec0068047006a0042029c0890b6e18a2023d0bb008e0b6402980af0aae003c0048a4b01a902be85d80530aae003c057800d037602c400281890dba059201ac03509a2002431d9067060e0ce2057c04709a200d400690bb00123074183817f0b5605ac317804b03da0332029d0bb008e0b64029800d029a01fe004810a80a7003485d84d102c2012c71640478ea200d600690bb001218ec12f827b04ea09c4086820d1efe014c058840f006a01fc02380af0462059c0a180e10e8a0bf40b240e180fe07940bf815b087e09e201ac00d03ca03840bc803480a742ec13a8053001207b42a4800f1496048a0b0c00918c1043631d858b02190476046800e821b09c400690bb021a04743638bcc823b003485d810d0069042e085829e821b0024065c1e503da03ba029c053217609ec2c686ab019615e430d863b0aba0702065c8e102dd01b66be819880a742ec13a827b04be00340b88053001e00c47fe813680bf2eac00740539ffa103a01cc0390455002685d84c500120034220881300a60014101805f0aae003c82d800d0902032a029c0530012034c05b84c5001a1104409810d000a017c67181710f2a0952029c4c5001200342208813005e3f04029825f01fa04740b0806c823b002400684c50882204c0868f9b000901b6086805f0461014e00684c500121cd422040099efe030c0b6863b02f2014c00484db00d9014e3a682d90ea200d626d8690801318ec02980c302da00640b983d9222642ec0478009006a04720a8c40f00de06ea004d0bb0c76014c047800d0032131410f800907c2003c10181b301a231c407e4107884207ca004c0c302da18ec004827b067630740a88107213905460bc85aa8013030c0b6801902e637d488583fd00120a040a88f8300d10a066fa80c302e600646e7803507fa44640834279837602bc0378d9284ef0b640a642739d5212dc6fe426f9f120f9204bc71d012d09b626880aa84d30dc488042038096080a125c0110162092c2078c3106160592125c01104d2155c007826d015e06ec224824b07f210b46fa426d802202c4134826d081e098c63e84fa84db373c134c26902c909ae09080aa84d3011c6c281e2802b0eac00a426787520052132c3ad002909861d7801484bb0ecc00a425b876a005212bc4a10029094e21a8014848f0e9c00a423d876e0052105c499002907ce25a83e6839b12d41f441a1896a3d7a021c4c90085066e2668042831b137c021418989aa010a090c4610085039630b804280f7156c0c44021808a01ea00dc01b0041038600c8be6810b0d240f9408185ea0212031cc9109c500e628b81cc80230384207816501ca15dc002848102e20044021808101c2103c028818503c60634881401181c2103c0288185061600440f1834300710046070840f00a2018c0078011005e153464c801481cb03842078051030a018c00780e500860594002830b0c563dd42e1862f096e446a072c00501c2103c028818500c6003c0b2830b1eea18ac1e781a081c3018c007859901ca0014025819b02e217ec5d5812101c200920d0c62f0b86134411e83008337066c0d041218afa04820cdc5990096018c00780051eea0f3c3808c97201606ec1ac842d033504262a9817081cb00140318043001e160c7ba83d301ca06ea031c557081e1524031800502e206ec084874103c61d744cc41099f52010a06ecbf11f79018e06c8047000a155c02580dd02120614105816500c6))) (q (q (ReplayFast.packedGroup 6 0x3400880290056078c0178003011e05b439f847501ca15cc0b58025001d00b6187802c8057000c03f801a805300d4001401b80222ecc0014017807a063c39580b6802311fc08d80170056046c00d801101e211fa008c011001e046c006840f040231c2008c01b01b215240b880110009008e679814309a2010a00dc197002e001400d800f197e008c00682008047003401180170036003c0fa8003081e13e4023808f0aa60bc407a4023832e001400b801b001e32fc0d781f5000605c435580e1211e003413a8307042a103c8ad89b10311006e00280030036018c6b3401b846a004609b8ce3042e046a001c0290022000c23f81ff03da046a001c01100060034032400380520044011800300360034025401b808a0044185862f09a200341254003800a006c2c180d3054601241858db91f22031c14281f70b8e00cc2b6834109e2000c33286810432170c5c681490c51012631585c31b71006e00280b700920c2c6ab814b1ffe18bc0a183cf0035008e07e800d022a00447e0815d005d0046006800500d2004401181bb00aa049a011c023001e067c029402380a6160c034805f0022008c0dd812703860a0c2bd90c5042a3e142cf40238b06008c2ce40698022014c08a81b9000a160c034859d206a10b403781cb09f6151c268898280d33e64007405f80be00440dc805302c2076c63881b302b5017e002903f00a50046006805f00d203c40084069800a017c029806900d601b4283825480db017c02985830f0101ae0028c8d02e101a6002802900ba014c02f812d001a02c40a5821d02423ffc1e7826d0c5d017e014805300be048c0668ffb03b5017e06c800f00a607bc0024053805211fc014815500aa046a022c00d02c900a6014855703e500a60068045030a076c014804500d204b408a805300be06e2034c045001a061403081da80cb061408a80cf1d0e076a022c00d008a03f401781b1027201862ab81b480bf0d84064405386b20364222811c808b155c04d800e807f051444b81bc805b0a2462b800480573a1c0c8402983ce07b2011c55d00dd007e2a9820a803b15242ae814f0025006e26880ba802740240b8400ba0be003a003c13704a604d2000c8cb00020d640f98bbf1196149c2ab8fe9002609fc00080070036030c005914d09a20a7c006814d0dbe0612009c01b002600748ac8da4803b007400f80011196006c06180130016116435d800d00ea05442688c6100a5007e003801b0002002c00f808f05f2017a00fc0010016006c003801f02e217ec01580ed00520004061800b02150076000801b000e002c015801308a6053c00f8171018600342fd86ab0b1a007477380291c763184274806c803f002c22c890104de142a003c001005a023c17880011196004c003802b0036030c022801f229a008c51b8bb1007d008e00d8001005a04fc047401f8002006c016808f027e000400d8013005a023c2e58045029e232c1b5835901b603ac00f8f210046463c0fe80610359008e000845909a206342128901000a0fcc10d401f80260004022814f08a6232c1b5845900ea007c01180130b96116465780b9090a04ac0fe8a110d7206b2022c0a7213900b601a80010026001c015814f0186002c00e80e71ede04ca015c0011e72023c015800b000a0114016855701e6030c0348242805b00040098557008a00ac005806b2166053c2298f39011e006c02f82110a921aac2c6802c80bf377475381251c45011601a80011e72155c0058549016900fe134814f038204cc6fe815f1c45006e000804511960dd41bd805f055600fc79c8557003615ec08180638a92018610a8178803700042ab88cb06ea0dec022805f055600fc79c813100160ae4059871306d6008c1ac8013003606b450b825f049209f4358814f0b46065c09b89230321006e000837506f600fc79c8a01022204c402f800b057202cc389836b0046004c0f081dd02e2025400286ab0b1a14241e5801b03a612242458099039a10ac21682690d6216740cc403f801602cc889803f01ed017e00589a7001a00fc1c640458aae1164465837506f6002c15c80b306d6008c2f085db0e2601143338f3900c200042c7805f0d6207442a480e080c315ec0f5405f8002004c4658375029e09a400582b906f60dac0598713008a199c79c91850a921aac2c68179021a36841168e48808b176c2f08459012205ec0ba8111012e00fe0158be6805306140b390770495006e00280b102ca12043c040138aa6157422c8479000205c41ac805f00032efc2ad86010016159400085111196030422c84790016180400085110aca004c24886670122154433940138026002c30080010a22159422a4001926215842a8803f01b603ac22c8b930aca003430090750016000400d88cb0afa44bc388838d022204c42358387036e31541228241058e08bc610810103360114243802900c207e40318e0b1c0637cc70684eb01f1018e25b85b880c3102c6b2402980c208f404f802880c3102c0fc40458aca437c0228e9d047a3502000c56501d600342ad8601001631d430c80011195011600a82611a8900fe2b280c3001a156c3008c750ac224c42a8861911960d6402280ff04fe00fc16b804d0b3a094c0378b02808b011422c800d0ab6180463a8619020a187c2a889310ac20bdc06d8b930aca006c388912f08d6) (ReplayFast.packedGroup 6 0xc78483d1003604640048f1109190026000801708c6021415781408007019430c8005002a002c014901500be000400b8db3003e105c20d826b1ce202f40d08003001e083c0044003800601b406a401f802a002c002845080373c4424a40118022047c0008005002e001c4fe8a0300462782008c029000a00e400a800b1b760004002803300b6082c0088e92802b005c0038005002a00040098029003e006c01081bd006e008c0294037861a008c4f840218026094c0028015003e008400880388043004c1298005002a007c0008017061a27f404589e08037006c03d8253061a280a00fc029002600542168007000a007c00d802110de2d8c22189f2803f007c010c01500ad007e00f8013002e001c002802100fa19cc2c6804d1d9e06ac75d4021803e00a42168017000a008421384251c521cc45ae4021802601f200fc01f002a10b402b886e803f00040098029003e001400a8033023e27d200fc253004606f200dc04304a6017200ac017000e004c033861f085a0004112802100f2006c1ac863f06fa007c00a803b0082198c01b403b800e004c216801700ce187c112802100f2006c000863f06fa007c00a835908222fec01bc0a300fd007e01d806906a1006e01080790002004c002806700ea10b4006808100d20f1c20a825900d601cc00f85c9003500860098007044a00040068021224e45840404021818601d40008013000e089400b800500ce187c216800d22aa0b240898071006e06fc662834d0cba10340104081810206ac11e8d3e81033a6c12e8d4680ff3a5c0ca8d40802b00541328d4680fb3a3c00a8e9280d70a4c11d82531125000e001820b00d500260048e8c80db01ac046806c8023004450e400381f2000a03dc011099d01e620f800280ef00443f8407586f2000a038c081000501be008818280db00443dd406b802201e2034cf070005019e64e800280cb0e1c00140638c26000a030c6330005017e300800280bb004454e405b8022045202cc0111501015e008831680ab0044553405380222a6a028c011102d013e0088944809700444a440498022250a023c011102901160088aa280870044555403f802226d201ec011136500e600889b8806b0044471403380222a7a017c01b113500b617b800280570044494892a804702345d5400b80061594001855100063a9c0118caf005600045fd802d1a8a096c74c867301221094300826b011200bc232810f017e002a017c003070e187c0a9910908220ee2016c00300560004011856100ae156c0178663006600b474c4033884e1652017c003012619cc2ad8e990b1a00b6755804d011a058a015ce9d1d4e09846a2820f1ce6029471140239d4e008c74e8261048e35140ca8e98804700ac006800100460f1c6a240238006001c753802304b63a643398537084a34142b08eab1d52388c274831e805700447118ea7001a008c0138029000203ec1108dc904161eda014cd05000500960d380388047000c00980011a0a3a9c00fc25701ce06f200dc00d0006006c0de8d0505c20044001801b037a04542a885611262047c06287eb13be27840c09009013a05a200ec2e10005006e0028011022a061c00d8011022a440c523401b8022000c08a818701590066009808c802f156c00140138aca000a008d0750005003e00780111a9e096c75f4011848e099c6a9400f9d7235341308eb28017073c0e3912e80130c8c12390ca800f154400140058ac2000e000800d000600442cc8203015e000e001800b0012048c014801101fa001413a807b001e001c83481af042a08fc1028067024e006c813400b8016001e00480fd000e36dc05b400b801200a41758011053604bc2ae801280130a0c005829f000e000c00482328017001c14d800b088207b2005c4e5002e002c128803f028a3ebc09080228017004400580190271005e0058011000e3a1c0c78017003307b463880c303662f1c007801384a6004a00bc00700163a1c00b800480170044005857d0032003c00e855302e20fb4002401d801e00442cc8253011603a42ce4019802215242ae817104a64022005c01109ca166400e800f0022002c0e4808b01520422005c011001e10cc2ce80110b321aac07485530115001e0088003000e006400582eb01de03f400f80d90af60714258801b00e200947ac84ef02421344055804f0aba0372012c49d0416023c0bb8236803f001c00580fd000600641758011001e0094093801b201205c400f84ef09a200ac26983cf04d500ae1b08640804b001c00580fd000609d43af81af004a41bc047402584ea15f403b82f11f0e0cca005c00701e212e400580070006006413a802505e2016c81e82b0804b00442cc808f190206f40748c370391002e00380110b32000c00c800b00b20df40a784530b460294719400b8006004403d8004800f000c01a800b002600140158025002216640058157000d004e2a48013002100ae012801101fa0bac105825309ea00142c180a50b4100962ae800a80370bac21981268017002c0018035001e06cc09180110b3204e400181351902023c0458177045201748c6401180060044028801b004a04e403080fc804b006c0128011000603440b7401b8036000c0068277001a0594001801100a200b405840258022003400d800300a200ac0588165004a0b6c016814c804b)) (q (ReplayFast.packedGroup 5 0x12000c00113bd00160038001003a016c001801100ce003c01f9057008d000e00080170016004400e8013000a000c00a828d001200644fe89e10a0a023437883e313ae069c46640198012000c00a828d000a007400b80110032006c02a8fad034e00d200cc001002200640048015000a004c00b801f165e2c34068808708e9007e0008009000a141400d805b0de2016200dc01f1d61006600480050031002601080090026006a010c0010012000c00a828d0026007400b800b001e0044251883903662eac01287c88013000c0048011003e005c010800b21823ac44d040218002005c005805b20ae00f200ac0050026005412b80190026005412b801b802e002c007802300ee374200cc00b001e00843fa401580020014005852b00b600544f081631d610056000805b0006005c005800919922772008c007002a000400880130612003c12b8026802300640058005000e006c01580571cf6004400a88c304c6262a00ac00b005600a2008c00b0056004402b8e53002a39140c980031aa6001c0028227189619a433681d7003e16347674029803e3d9200cc01903c60184002804b000e013c80490991af9006600080170092016c00c800100b6003c013849d002e11bc0244021823e014200fc00b003e161c2c28005140d007e00f858702f9007e08f8021003e1614009808d005a095c014402d88ea0344014c00f000a0142010c00100b5007e00b811f0b0a001402a40038422000a00ec0630005006e1068002802b081c001401183f6000a007c02d0005002e00e8002801314148048bab085a0d64298838903e1000e009800300ea005c0038001001e002c004805a80170044007800300ea000400b800d000a00540058453000e006c0f181bd16b24184046851f12263e340d784ab049d006e0088001000e001400a801b02c6167200dc00f000601d40028017000e019c00a800b08a6187c388820b1c4a061c0c5808b10a222c48aa82c9003500460078001000601d4003800516c6010c0088b348037044c07183c1037d003e00a9009001e000c03a8001000a005c00a800b08a6003400d801116ba023464b8b66803700bc4b68b2f0062141448184051671004600b8007000a000c03a8015001600341058e25031600446d98e9b0036023408988548023089400084531e12101c00d811300de449c0b9400f800601d40008005002a002c2298017000e003402d900900660154025820b011a00c47128e9b006a3c2400d8113054e01ba001c015002e001c0088003000200a402d9009001301740458044800700540058005000600a46dd4003802a002c00b8007000a000402f8029202a) (ReplayFast.packedGroup 1 0x26003400b80070012000c002800b023e0002004c00b001e0044001800910a2415c4fc4009801e0044001808d001213e43f94009823e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29283 : (runProg 6 (evenMask 217) (s29283,get4 s29283 0) p29283).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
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
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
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
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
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
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h8 h28 h30 h46 h54 h58 h61 h63 h64 h80 h84 h93 h94 h107 h108 h110 h116 h117 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u23 := (R u8 (R u7 Z305 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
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
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s29283 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4818 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1008 84),(R Z5499 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1957,(R Z6234 u80 80),Z1957,Z1957⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7364,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z298,Z4983,Z298,Z298⟩,⟨(R u57 Z1239 57),Z5605,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2226 107),Z6476,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3524,(R Z7708 u108 108),Z3524,Z3524⟩⟩,⟨⟨Z492,Z5272,Z492,Z492⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5730,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),(R Z6754 u28 28),(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,Z4228⟩,⟨⟨Z770,Z5401,Z770,Z770⟩,⟨Z1761,Z5954,Z1761,Z1761⟩,⟨Z2826,(R Z6922 u28 28),Z2826,Z2826⟩,Z4560⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4843,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5521 u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2018 71),(R Z6300 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3204 126),(R (R Z7447 u28 28) u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u8 (R u7 Z340 7) 8),Z5031,(R u8 (R u7 Z340 7) 8),(R u8 (R u7 Z340 7) 8)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5636,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2257,(R Z6536 u28 28),Z2257,Z2257⟩,⟨Z3854,(R Z7751 u28 28),Z3854,Z3854⟩⟩,⟨⟨Z550,Z5305,Z550,Z550⟩,⟨Z1606,Z5768,Z1606,Z1606⟩,⟨(R u116 Z2589 116),(R Z6787 u80 80),(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R Z4316 u93 93)⟩,⟨⟨(R u65 Z847 65),(R Z5425 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1814,Z5998,Z1814,Z1814⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7030,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,Z4686⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4877,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1124 u94 94),(R Z5545 u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2064,(R (R Z6336 u80 80) u108 108),Z2064,Z2064⟩,⟨Z3319,Z7531,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z431 65),Z5201,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1381,Z5665,Z1381,Z1381⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6588 u108 108),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z4020,Z7781,Z4020,Z4020⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z5344,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R u1 Z1666 1),Z5820,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2665,(R Z6841 u28 28),Z2665,Z2665⟩,(R Z4374 u93 93)⟩,⟨⟨(R u84 Z901 84),Z5447,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1851,(R Z6042 u80 80),Z1851,Z1851⟩,⟨(R u57 Z2940 57),(R Z7097 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4749⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4932,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u8 Z1196 8),(R Z5575 u93 93),(R u8 Z1196 8),(R u8 Z1196 8)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6416,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3430,(R Z7651 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z476,(R Z5243 u117 117),Z476,Z476⟩,⟨(R u84 Z1429 84),(R Z5694 u117 117),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u107 Z2440 107),(R Z6674 u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z4084,Z7826,Z4084,Z4084⟩⟩,⟨⟨Z657,Z5370,Z657,Z657⟩,⟨Z1729,(R Z5843 u117 117),Z1729,Z1729⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6864,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z4460⟩,⟨⟨(R u84 Z947 84),Z5470,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1908,(R Z6112 u80 80),Z1908,Z1908⟩,⟨(R u121 Z2960 121),(R Z7254 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4795 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4823 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5504 u117 117),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1966,Z6248,Z1966,Z1966⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7373 u108 108),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4989,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1248 57),Z5612,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2234 107),(R Z6496 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3644,(R Z7723 u108 108),Z3644,Z3644⟩⟩,⟨⟨(R (R Z517 u3 3) u43 43),Z5287,(R (R Z517 u3 3) u43 43),(R (R Z517 u3 3) u43 43)⟩,⟨Z1554,Z5738,Z1554,Z1554⟩,⟨(R u57 Z2518 57),(R Z6760 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4248⟩,⟨⟨(R u8 Z775 8),(R Z5408 u117 117),(R u8 Z775 8),(R u8 Z775 8)⟩,⟨Z1765,Z5968,Z1765,Z1765⟩,⟨(R (R Z2848 u23 23) u39 39),(R (R Z6936 u28 28) u80 80),(R (R Z2848 u23 23) u39 39),(R (R Z2848 u23 23) u39 39)⟩,Z4584⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4847,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1077,(R Z5527 u93 93),Z1077,Z1077⟩,⟨(R u71 Z2023 71),(R (R Z6310 u28 28) u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z7456 u80 80),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u8 (R u7 Z344 7) 8),Z5036,(R u8 (R u7 Z344 7) 8),(R u8 (R u7 Z344 7) 8)⟩,⟨Z1328,Z5641,Z1328,Z1328⟩,⟨Z2261,(R Z6546 u28 28),Z2261,Z2261⟩,⟨Z3976,(R Z7760 u28 28),Z3976,Z3976⟩⟩,⟨⟨Z557,(R Z5313 u93 93),Z557,Z557⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5772,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2611,Z6794,Z2611,Z2611⟩,Z4324⟩,⟨⟨(R u65 Z854 65),(R Z5429 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1822,Z6006,Z1822,Z1822⟩,⟨(R u116 Z2910 116),(R Z7049 u108 108),(R u116 Z2910 116),(R u116 Z2910 116)⟩,(R Z4716 u117 117)⟩⟩,⟨⟨⟨Z87,Z4884,Z87,Z87⟩,⟨(R u71 Z1158 71),(R Z5549 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2073,Z6356,Z2073,Z2073⟩,⟨Z3325,Z7560,Z3325,Z3325⟩⟩,⟨⟨Z450,Z5210,Z450,Z450⟩,⟨Z1390,Z5669,Z1390,Z1390⟩,⟨(R Z2344 u110 110),(R Z6614 u108 108),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z4030,Z7788,Z4030,Z4030⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),Z5349,(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨(R u65 Z1694 65),Z5825,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6845 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,(R Z4402 u93 93)⟩,⟨⟨(R u84 Z905 84),Z5451,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u116 Z1860 116),Z6060,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z2947 57),(R Z7132 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4774⟩⟩,⟨⟨⟨(R u8 Z259 8),Z4947,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨(R (R Z1204 u20 20) u23 23),(R (R Z5581 u93 93) u117 117),(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,⟨(R u121 Z2128 121),Z6428,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3488,Z7659,Z3488,Z3488⟩⟩,⟨⟨Z480,Z5248,Z480,Z480⟩,⟨Z1433,Z5699,Z1433,Z1433⟩,⟨Z2461,(R Z6690 u108 108),Z2461,Z2461⟩,Z4112⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5377,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1744,(R Z5848 u117 117),Z1744,Z1744⟩,⟨Z2731,Z6877,Z2731,Z2731⟩,Z4490⟩,⟨⟨Z969,Z5483,Z969,Z969⟩,⟨(R Z1922 u117 117),Z6168,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2964 121),(R Z7295 u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5511 u93 93),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R Z1974 u110 110),Z6260,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R Z7430 u80 80) u108 108),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z331 71),Z5005,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1270 121),Z5625,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R u107 Z2238 107) u108 108),Z6508,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3663,(R Z7736 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u107 Z526 107),Z5292,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1584,(R Z5743 u117 117),Z1584,Z1584⟩,⟨(R u121 Z2547 121),Z6772,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4264⟩,⟨⟨Z811,(R Z5413 u117 117),Z811,Z811⟩,⟨(R (R (R Z1790 u3 3) u39 39) u43 43),Z5978,(R (R (R Z1790 u3 3) u39 39) u43 43),(R (R (R Z1790 u3 3) u39 39) u43 43)⟩,⟨(R Z2874 u117 117),(R Z6992 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩,Z4640⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4856,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5532 u93 93),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2042,(R Z6320 u80 80),Z2042,Z2042⟩,⟨(R u126 Z3301 126),(R Z7461 u80 80),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u1 Z398 1),Z5042,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1339 u94 94),(R Z5648 u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2266 u43 43),(R (R Z6554 u28 28) u108 108),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3990,(R Z7767 u28 28),Z3990,Z3990⟩⟩,⟨⟨Z574,(R Z5323 u117 117),Z574,Z574⟩,⟨Z1650,Z5777,Z1650,Z1650⟩,⟨(R (R Z2634 u52 52) u179 179),(R Z6814 u108 108),(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩,Z4344⟩,⟨⟨Z873,Z5436,Z873,Z873⟩,⟨Z1829,(R Z6014 u108 108),Z1829,Z1829⟩,⟨(R u116 Z2916 116),(R Z7058 u28 28),(R u116 Z2916 116),(R u116 Z2916 116)⟩,(R Z4737 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4889,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5562 u93 93) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2081 u72 72),Z6370,(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨Z3355,Z7597,Z3355,Z3355⟩⟩,⟨⟨Z456,(R Z5223 u93 93),Z456,Z456⟩,⟨Z1421,Z5684,Z1421,Z1421⟩,⟨Z2401,Z6636,Z2401,Z2401⟩,⟨Z4044,Z7795,Z4044,Z4044⟩⟩,⟨⟨(R Z646 u93 93),Z5356,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1701 65),Z5830,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6851,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z4422⟩,⟨⟨Z910,Z5458,Z910,Z910⟩,⟨Z1876,Z6074,Z1876,Z1876⟩,⟨(R u121 Z2952 121),(R Z7190 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4782⟩⟩,⟨⟨⟨Z290,Z4953,Z290,Z290⟩,⟨(R u84 Z1213 84),Z5588,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6440,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3501,(R Z7691 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z484,Z5255,Z484,Z484⟩,⟨(R u84 Z1437 84),Z5705,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6723,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z4192⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5392,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1752,Z5855,Z1752,Z1752⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6889,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R Z4500 u117 117)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z5488,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1928,Z6188,Z1928,Z1928⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7302 u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4807⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4836,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1044 u5 5) u23 23),(R Z5516 u93 93),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R u71 Z2010 71),Z6276,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3195 126),(R Z7439 u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u8 (R u7 Z336 7) 8),Z5014,(R u8 (R u7 Z336 7) 8),(R u8 (R u7 Z336 7) 8)⟩,⟨(R Z1282 u93 93),Z5630,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2253,(R Z6520 u108 108),Z2253,Z2253⟩,⟨Z3756,(R Z7743 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z540,Z5300,Z540,Z540⟩,⟨(R (R Z1602 u93 93) u127 127),Z5763,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R Z6783 u28 28) u80 80),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,Z4294⟩,⟨⟨(R u1 Z828 1),(R Z5420 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u107 Z1799 107),Z5988,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2878,Z7001,Z2878,Z2878⟩,Z4666⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4862,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,(R (R Z5538 u93 93) u117 117),Z1108,Z1108⟩,⟨Z2057,(R Z6328 u80 80),Z2057,Z2057⟩,⟨(R u126 Z3305 126),(R Z7480 u80 80),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u65 Z422 65),Z5049,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1364 u28 28) u155 155),Z5658,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2313,Z6572,Z2313,Z2313⟩,⟨Z4002,(R Z7772 u108 108),Z4002,Z4002⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z5332 u93 93),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5783 u117 117),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u116 Z2647 116),Z6834,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z4360⟩,⟨⟨(R u84 Z892 84),Z5440,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1844 u52 52) u164 164),Z6032,(R (R Z1844 u52 52) u164 164),(R (R Z1844 u52 52) u164 164)⟩,⟨(R u116 Z2923 116),(R (R Z7072 u28 28) u80 80),(R u116 Z2923 116),(R u116 Z2923 116)⟩,Z4745⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4896,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u71 Z1174 71),(R Z5567 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6404,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3424,(R Z7608 u108 108),Z3424,Z3424⟩⟩,⟨⟨Z469,(R Z5233 u93 93),Z469,Z469⟩,⟨(R u84 Z1425 84),(R Z5689 u117 117),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2431,Z6656,Z2431,Z2431⟩,⟨Z4064,(R Z7808 u108 108),Z4064,Z4064⟩⟩,⟨⟨(R Z651 u93 93),Z5360,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1712,Z5838,Z1712,Z1712⟩,⟨(R u116 Z2706 116),Z6857,(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z4444⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),Z5465,(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨(R (R Z1894 u5 5) u39 39),Z6082,(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R u121 Z2956 121),(R Z7234 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4789⟩⟩,⟨⟨⟨(R Z294 u72 72),Z4964,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1223,(R Z5594 u117 117),Z1223,Z1223⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z6456 u28 28),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3517,Z7697,Z3517,Z3517⟩⟩,⟨⟨Z488,Z5266,Z488,Z488⟩,⟨Z1443,Z5715,Z1443,Z1443⟩,⟨(R (R Z2501 u108 108) u110 110),Z6734,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z4212⟩,⟨⟨(R u71 Z746 71),Z5397,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1757,(R Z5863 u117 117),Z1757,Z1757⟩,⟨(R u126 Z2815 126),Z6901,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4508⟩,⟨⟨(R u84 Z1004 84),Z5494,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6200,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3022 57),(R Z7353 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4813 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z4820 u93 93),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5500,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1960,(R Z6236 u80 80),Z1960,Z1960⟩,⟨(R u121 Z3048 121),(R Z7366 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4984,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1242 57),Z5606,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2230 107),Z6484,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3545,Z7713,Z3545,Z3545⟩⟩,⟨⟨Z493,Z5274,Z493,Z493⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5732,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2507,Z6756,Z2507,Z2507⟩,Z4234⟩,⟨⟨Z771,(R Z5404 u117 117),Z771,Z771⟩,⟨Z1762,Z5956,Z1762,Z1762⟩,⟨(R u63 Z2827 63),Z6923,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4562⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4844,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5524 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2019 71),(R Z6304 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (R Z7448 u28 28) u80 80),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u8 (R u7 Z341 7) 8),(R Z5032 u117 117),(R u8 (R u7 Z341 7) 8),(R u8 (R u7 Z341 7) 8)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5638,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2258,(R Z6538 u28 28),Z2258,Z2258⟩,⟨Z3866,(R Z7753 u28 28),Z3866,Z3866⟩⟩,⟨⟨Z551,(R Z5307 u117 117),Z551,Z551⟩,⟨Z1614,Z5769,Z1614,Z1614⟩,⟨Z2596,(R Z6788 u80 80),Z2596,Z2596⟩,Z4318⟩,⟨⟨(R u65 Z849 65),(R Z5426 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,Z6000,Z1818,Z1818⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R Z7038 u80 80),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩,Z4688⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4880,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1126 u94 94),(R Z5546 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2067,(R Z6338 u80 80),Z2067,Z2067⟩,⟨Z3320,Z7534,Z3320,Z3320⟩⟩,⟨⟨Z440,Z5203,Z440,Z440⟩,⟨Z1384,Z5666,Z1384,Z1384⟩,⟨Z2334,Z6602,Z2334,Z2334⟩,⟨Z4022,(R Z7783 u108 108),Z4022,Z4022⟩⟩,⟨⟨Z599,Z5346,Z599,Z599⟩,⟨(R u1 Z1672 1),Z5821,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2693 116),(R Z6842 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩,(R Z4390 u93 93)⟩,⟨⟨(R u84 Z902 84),Z5448,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u116 Z1854 116),(R Z6044 u80 80),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u57 Z2941 57),(R Z7114 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4769⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4935,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1197,(R (R Z5577 u93 93) u117 117),Z1197,Z1197⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6418,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3445,Z7652,Z3445,Z3445⟩⟩,⟨⟨Z477,Z5244,Z477,Z477⟩,⟨Z1430,Z5695,Z1430,Z1430⟩,⟨(R Z2451 u127 127),Z6678,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z4092,(R Z7833 u108 108),Z4092,Z4092⟩⟩,⟨⟨Z663,Z5371,Z663,Z663⟩,⟨Z1739,Z5844,Z1739,Z1739⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z6865 u108 108),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,Z4462⟩,⟨⟨(R u84 Z948 84),Z5471,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1919,(R Z6130 u28 28),Z1919,Z1919⟩,⟨(R u121 Z2961 121),(R Z7268 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4796⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4824 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1013 84),Z5506,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1969,Z6252,Z1969,Z1969⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R Z7388 u108 108),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z328 71),Z4992,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1253 57),(R Z5613 u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u107 Z2235 107),Z6500,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3647,(R Z7727 u108 108),Z3647,Z3647⟩⟩,⟨⟨(R (R (R Z518 u3 3) u15 15) u43 43),(R Z5288 u117 117),(R (R (R Z518 u3 3) u15 15) u43 43),(R (R (R Z518 u3 3) u15 15) u43 43)⟩,⟨(R u63 Z1557 63),(R Z5739 u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u121 Z2535 121),Z6763,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4256⟩,⟨⟨Z777,Z5409,Z777,Z777⟩,⟨(R (R (R Z1787 u3 3) u39 39) u43 43),(R Z5970 u80 80),(R (R (R Z1787 u3 3) u39 39) u43 43),(R (R (R Z1787 u3 3) u39 39) u43 43)⟩,⟨Z2858,(R Z6937 u80 80),Z2858,Z2858⟩,Z4624⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4849,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1079,(R (R Z5528 u93 93) u117 117),Z1079,Z1079⟩,⟨Z2024,(R (R Z6312 u28 28) u80 80),Z2024,Z2024⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R Z7457 u80 80) u108 108),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z387,Z5037,Z387,Z387⟩,⟨(R Z1336 u94 94),Z5644,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2262,(R Z6548 u28 28),Z2262,Z2262⟩,⟨Z3982,(R Z7762 u28 28),Z3982,Z3982⟩⟩,⟨⟨Z559,Z5314,Z559,Z559⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5774,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2613,(R Z6808 u28 28),Z2613,Z2613⟩,Z4328⟩,⟨⟨(R u65 Z856 65),Z5431,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1823,Z6008,Z1823,Z1823⟩,⟨(R u116 Z2911 116),Z7054,(R u116 Z2911 116),(R u116 Z2911 116)⟩,Z4722⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4885 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5559 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2078 u72 72),Z6360,(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨Z3326,(R Z7578 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z452,(R Z5218 u117 117),Z452,Z452⟩,⟨Z1391,Z5670,Z1391,Z1391⟩,⟨(R Z2345 u110 110),(R Z6616 u108 108),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z4036 u117 117),Z7790,(R Z4036 u117 117),(R Z4036 u117 117)⟩⟩,⟨⟨Z629,Z5350,Z629,Z629⟩,⟨(R u65 Z1695 65),Z5826,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2697 116),(R Z6847 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩,(R (R Z4408 u93 93) u117 117)⟩,⟨⟨Z907,Z5452,Z907,Z907⟩,⟨(R u116 Z1863 116),(R Z6062 u28 28),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z7133 u28 28) u108 108),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,Z4776⟩⟩,⟨⟨⟨(R u8 Z261 8),(R Z4948 u117 117),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u84 Z1209 84),(R (R Z5582 u93 93) u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2136,Z6432,Z2136,Z2136⟩,⟨Z3489,(R Z7663 u108 108),Z3489,Z3489⟩⟩,⟨⟨Z481,Z5251,Z481,Z481⟩,⟨(R u84 Z1434 84),Z5700,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2463,Z6713,Z2463,Z2463⟩,Z4114⟩,⟨⟨Z683,(R Z5378 u117 117),Z683,Z683⟩,⟨Z1746,Z5850,Z1746,Z1746⟩,⟨Z2735,(R Z6880 u108 108),Z2735,Z2735⟩,Z4492⟩,⟨⟨(R u84 Z997 84),(R Z5484 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1923 u117 117),Z6172,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7296 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4832,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1017 84),(R Z5513 u93 93),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1975 u110 110),Z6264,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u116 Z3115 116),(R (R Z7434 u28 28) u80 80),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u71 Z332 71),Z5009,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1271 121),Z5627,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R u107 Z2239 107) u108 108),Z6512,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3668,(R (R Z7737 u28 28) u108 108),Z3668,Z3668⟩⟩,⟨⟨(R u107 Z529 107),Z5293,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1585,Z5745,Z1585,Z1585⟩,⟨(R u121 Z2548 121),Z6774,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4266⟩,⟨⟨(R u1 Z814 1),Z5415,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1791 u3 3) u39 39) u43 43),Z5980,(R (R (R Z1791 u3 3) u39 39) u43 43),(R (R (R Z1791 u3 3) u39 39) u43 43)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6996 u28 28),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,Z4644⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4857,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5535 u93 93),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2044,(R Z6322 u80 80),Z2044,Z2044⟩,⟨(R u126 Z3302 126),(R Z7463 u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z415 65),Z5045,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1340 u94 94),Z5650,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2267 u43 43),(R (R Z6556 u28 28) u108 108),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3992,Z7769,Z3992,Z3992⟩⟩,⟨⟨Z575,Z5325,Z575,Z575⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5779 u117 117),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u116 Z2642 116),Z6831,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z4350⟩,⟨⟨Z882,Z5437,Z882,Z882⟩,⟨Z1831,(R Z6016 u108 108),Z1831,Z1831⟩,⟨(R u116 Z2917 116),Z7059,(R u116 Z2917 116),(R u116 Z2917 116)⟩,Z4739⟩⟩,⟨⟨⟨Z141,(R Z4890 u117 117),Z141,Z141⟩,⟨(R u71 Z1169 71),(R Z5563 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2082 u72 72),Z6374,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z3412,(R Z7601 u108 108),Z3412,Z3412⟩⟩,⟨⟨Z459,(R Z5227 u93 93),Z459,Z459⟩,⟨(R u84 Z1422 84),Z5685,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u63 Z2404 63),(R Z6638 u108 108),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z4056,Z7798,Z4056,Z4056⟩⟩,⟨⟨Z647,Z5357,Z647,Z647⟩,⟨(R u65 Z1703 65),(R Z5832 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z6852 u108 108),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,Z4430⟩,⟨⟨Z915,Z5459,Z915,Z915⟩,⟨Z1879,Z6076,Z1879,Z1879⟩,⟨(R u121 Z2953 121),(R (R Z7192 u28 28) u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4784⟩⟩,⟨⟨⟨Z291,Z4956,Z291,Z291⟩,⟨(R u84 Z1215 84),Z5591,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6448,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3503,(R Z7692 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z485,Z5256,Z485,Z485⟩,⟨(R u84 Z1438 84),Z5709,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z6724,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z4194⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z5393 u117 117),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1753,(R Z5857 u117 117),Z1753,Z1753⟩,⟨(R u126 Z2809 126),(R Z6891 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4502⟩,⟨⟨(R u84 Z1001 84),Z5489,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6192,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z3018,(R (R Z7303 u80 80) u108 108),Z3018,Z3018⟩,Z4808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4838,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1046 u5 5) u23 23),(R (R Z5517 u93 93) u117 117),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R u71 Z2012 71),Z6284,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3197 126),(R (R Z7444 u28 28) u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u8 (R u7 Z337 7) 8),Z5018,(R u8 (R u7 Z337 7) 8),(R u8 (R u7 Z337 7) 8)⟩,⟨Z1288,Z5632,Z1288,Z1288⟩,⟨Z2254,Z6524,Z2254,Z2254⟩,⟨Z3820,(R (R Z7744 u28 28) u108 108),Z3820,Z3820⟩⟩,⟨⟨Z546,Z5301,Z546,Z546⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5764 u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z6784 u80 80),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,Z4302⟩,⟨⟨(R u1 Z830 1),(R Z5421 u93 93),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u107 Z1802 107),(R Z5990 u28 28),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2888,Z7004,Z2888,Z2888⟩,Z4674⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4863,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1114,(R Z5539 u93 93),Z1114,Z1114⟩,⟨Z2058,(R Z6330 u80 80),Z2058,Z2058⟩,⟨(R u126 Z3306 126),(R Z7482 u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z5052 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1370,(R Z5659 u117 117),Z1370,Z1370⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6576,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z4006,Z7775,Z4006,Z4006⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z5333 u93 93),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5784 u117 117),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u116 Z2649 116),(R Z6835 u108 108),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z4362⟩,⟨⟨Z895,Z5441,Z895,Z895⟩,⟨Z1845,Z6036,Z1845,Z1845⟩,⟨Z2924,(R Z7073 u80 80),Z2924,Z2924⟩,Z4746⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4899 u117 117),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u71 Z1175 71),(R Z5569 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2115 121),Z6408,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3425,(R Z7623 u108 108),Z3425,Z3425⟩⟩,⟨⟨Z470,Z5235,Z470,Z470⟩,⟨Z1426,Z5690,Z1426,Z1426⟩,⟨(R u107 Z2432 107),(R Z6660 u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨(R Z4068 u93 93),(R Z7812 u108 108),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩,⟨⟨Z652,Z5361,Z652,Z652⟩,⟨Z1723,(R Z5839 u117 117),Z1723,Z1723⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6858,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z4450⟩,⟨⟨(R (R Z943 u3 3) u23 23),Z5466,(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z1898,Z6084,Z1898,Z1898⟩,⟨(R u121 Z2957 121),(R Z7248 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4791⟩⟩,⟨⟨⟨(R Z295 u72 72),(R Z4966 u93 93),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u84 Z1226 84),Z5595,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2185 u108 108) u110 110),Z6460,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3519,(R Z7701 u108 108),Z3519,Z3519⟩⟩,⟨⟨Z489,Z5269,Z489,Z489⟩,⟨Z1459,Z5725,Z1459,Z1459⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),(R Z6738 u28 28),(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,Z4214⟩,⟨⟨(R u71 Z748 71),Z5398,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1758,(R Z5864 u117 117),Z1758,Z1758⟩,⟨(R u126 Z2816 126),(R Z6913 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4540 u117 117)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R Z5495 u117 117),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1951,Z6212,Z1951,Z1951⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7356 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4814 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4821 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1010 84),Z5501,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1962,Z6240,Z1962,Z1962⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7367,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4985,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1244 57),Z5610,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u107 Z2232 107),Z6492,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3613,(R Z7714 u108 108),Z3613,Z3613⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),Z5275,(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5733,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2509 57),Z6757,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4240 u117 117)⟩,⟨⟨(R u8 Z772 8),Z5405,(R u8 Z772 8),(R u8 Z772 8)⟩,⟨Z1763,Z5962,Z1763,Z1763⟩,⟨(R u63 Z2830 63),(R Z6928 u108 108),(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R Z4576 u117 117)⟩⟩,⟨⟨⟨Z35,(R Z4845 u117 117),Z35,Z35⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5525 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2021 71),(R Z6306 u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u63 Z3229 63),(R (R (R Z7449 u28 28) u80 80) u108 108),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u8 (R u7 Z342 7) 8),Z5033,(R u8 (R u7 Z342 7) 8),(R u8 (R u7 Z342 7) 8)⟩,⟨Z1317,(R Z5639 u117 117),Z1317,Z1317⟩,⟨Z2259,(R Z6542 u28 28),Z2259,Z2259⟩,⟨Z3868,(R Z7754 u28 28),Z3868,Z3868⟩⟩,⟨⟨Z553,(R Z5308 u117 117),Z553,Z553⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5770 u117 117),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2598 116),(R (R Z6789 u80 80) u108 108),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z4320⟩,⟨⟨(R u65 Z851 65),(R (R Z5427 u93 93) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1819,Z6002,Z1819,Z1819⟩,⟨(R u116 Z2905 116),Z7041,(R u116 Z2905 116),(R u116 Z2905 116)⟩,Z4702⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4881,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1127 u94 94),(R (R Z5547 u93 93) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2068,(R Z6340 u80 80),Z2068,Z2068⟩,⟨Z3322,(R Z7535 u108 108),Z3322,Z3322⟩⟩,⟨⟨Z443,(R Z5204 u117 117),Z443,Z443⟩,⟨Z1388,Z5667,Z1388,Z1388⟩,⟨Z2336,Z6608,Z2336,Z2336⟩,⟨Z4024,Z7786,Z4024,Z4024⟩⟩,⟨⟨Z609,Z5347,Z609,Z609⟩,⟨(R u65 Z1689 65),Z5823,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2694 116),(R Z6843 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R Z4392 u93 93)⟩,⟨⟨(R u84 Z903 84),Z5449,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u116 Z1856 116),Z6052,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u57 Z2945 57),(R Z7128 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4770 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4937,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u8 Z1198 8),(R Z5578 u93 93),(R u8 Z1198 8),(R u8 Z1198 8)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6422,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3446,Z7655,Z3446,Z3446⟩⟩,⟨⟨Z478,Z5245,Z478,Z478⟩,⟨(R u84 Z1431 84),Z5696,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2454,Z6680,Z2454,Z2454⟩,⟨Z4096,Z7836,Z4096,Z4096⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5374,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1740,Z5845,Z1740,Z1740⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z6870 u108 108),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,Z4464⟩,⟨⟨(R u84 Z950 84),Z5481,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1920 u117 117),Z6136,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2962 121),(R Z7283 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4826,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5509 u93 93),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R Z1971 u110 110),(R Z6254 u28 28),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z7392 u108 108),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z329 71),Z4995,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1254 57),Z5614,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R u107 Z2236 107) u108 108),Z6502,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3649,(R Z7733 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R (R (R Z519 u3 3) u15 15) u43 43),Z5289,(R (R (R Z519 u3 3) u15 15) u43 43),(R (R (R Z519 u3 3) u15 15) u43 43)⟩,⟨(R u63 Z1560 63),Z5740,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u121 Z2541 121),(R Z6764 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4260 u93 93)⟩,⟨⟨(R u8 Z778 8),Z5410,(R u8 Z778 8),(R u8 Z778 8)⟩,⟨(R (R Z1788 u3 3) u39 39),(R Z5972 u80 80),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R Z6942 u80 80) u108 108),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R Z4634 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4852,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1082,(R Z5529 u93 93),Z1082,Z1082⟩,⟨Z2030,(R Z6316 u80 80),Z2030,Z2030⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R Z7458 u80 80),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u1 Z389 1),Z5039,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1337 u94 94),Z5645,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2263 u43 43),(R Z6550 u28 28),(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨Z3984,(R (R Z7763 u28 28) u108 108),Z3984,Z3984⟩⟩,⟨⟨Z561,Z5317,Z561,Z561⟩,⟨Z1637,(R Z5775 u117 117),Z1637,Z1637⟩,⟨Z2631,Z6810,Z2631,Z2631⟩,Z4332⟩,⟨⟨Z859,Z5433,Z859,Z859⟩,⟨Z1825,Z6010,Z1825,Z1825⟩,⟨Z2912,Z7056,Z2912,Z2912⟩,Z4724⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4886,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5560 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2079 u72 72),(R Z6362 u28 28),(R Z2079 u72 72),(R Z2079 u72 72)⟩,⟨Z3351,(R Z7592 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z453,Z5219,Z453,Z453⟩,⟨Z1392,Z5681,Z1392,Z1392⟩,⟨(R Z2346 u110 110),Z6632,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z4038,(R Z7791 u108 108),Z4038,Z4038⟩⟩,⟨⟨Z632,Z5352,Z632,Z632⟩,⟨(R u65 Z1698 65),(R Z5828 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2698 116),Z6848,(R u116 Z2698 116),(R u116 Z2698 116)⟩,(R Z4412 u93 93)⟩,⟨⟨Z908,Z5454,Z908,Z908⟩,⟨(R Z1866 u108 108),Z6068,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u121 Z2949 121),Z7137,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4777⟩⟩,⟨⟨⟨(R u8 Z262 8),Z4950,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1210,(R Z5584 u93 93),Z1210,Z1210⟩,⟨Z2151,(R Z6434 u108 108),Z2151,Z2151⟩,⟨Z3498,(R Z7678 u108 108),Z3498,Z3498⟩⟩,⟨⟨Z482,Z5252,Z482,Z482⟩,⟨(R u84 Z1435 84),(R Z5702 u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2472,(R Z6716 u80 80),Z2472,Z2472⟩,Z4116⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z5379,(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1749,(R Z5853 u117 117),Z1749,Z1749⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6885,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4494⟩,⟨⟨(R u84 Z998 84),Z5485,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1924,(R Z6176 u80 80),Z1924,Z1924⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7297 u28 28) u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4833,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,(R Z5514 u93 93),Z1023,Z1023⟩,⟨(R Z1976 u110 110),Z6268,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z3120 u108 108),(R Z7437 u80 80),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),Z5010,(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R u121 Z1276 121),(R Z5628 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R u107 Z2240 107) u108 108),Z6514,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3726,(R Z7740 u28 28),Z3726,Z3726⟩⟩,⟨⟨(R u107 Z535 107),Z5295,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1600 u93 93),(R Z5748 u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2556 u117 117),(R Z6779 u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4274⟩,⟨⟨(R u1 Z817 1),(R Z5418 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u107 Z1793 107),Z5984,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R Z2876 u127 127),(R (R Z6997 u28 28) u108 108),(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4660 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4860,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1103,(R Z5536 u93 93),Z1103,Z1103⟩,⟨Z2047,(R Z6324 u80 80),Z2047,Z2047⟩,⟨(R u126 Z3303 126),(R (R Z7470 u80 80) u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z5047 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1341,Z5656,Z1341,Z1341⟩,⟨Z2295,(R Z6560 u28 28),Z2295,Z2295⟩,⟨(R Z3996 u93 93),Z7770,(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩,⟨⟨Z580,(R Z5327 u93 93),Z580,Z580⟩,⟨(R Z1654 u94 94),Z5780,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u116 Z2645 116),Z6832,(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R Z4356 u117 117)⟩,⟨⟨(R Z885 u20 20),Z5438,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1833,Z6020,Z1833,Z1833⟩,⟨Z2920,(R Z7064 u108 108),Z2920,Z2920⟩,Z4741⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),Z4891,(R (R Z165 u3 3) u20 20),(R (R Z165 u3 3) u20 20)⟩,⟨(R u71 Z1171 71),(R Z5564 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,Z6376,Z2083,Z2083⟩,⟨Z3413,Z7604,Z3413,Z3413⟩⟩,⟨⟨Z461,(R Z5228 u93 93),Z461,Z461⟩,⟨Z1423,Z5687,Z1423,Z1423⟩,⟨(R u107 Z2428 107),Z6652,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z4058,(R Z7799 u108 108),Z4058,Z4058⟩⟩,⟨⟨(R Z649 u93 93),Z5358,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u65 Z1704 65),(R Z5833 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2703 116),Z6855,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z4432⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z5460 u117 117),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z1888,Z6078,Z1888,Z1888⟩,⟨(R u121 Z2954 121),(R (R Z7198 u80 80) u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4786⟩⟩,⟨⟨⟨Z292,Z4958,Z292,Z292⟩,⟨(R u84 Z1219 84),Z5592,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6452,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3505,(R (R Z7693 u28 28) u108 108),Z3505,Z3505⟩⟩,⟨⟨Z486,Z5258,Z486,Z486⟩,⟨Z1439,Z5710,Z1439,Z1439⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z6731,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z4196⟩,⟨⟨(R u71 Z742 71),Z5394,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1755,(R Z5858 u117 117),Z1755,Z1755⟩,⟨(R u126 Z2812 126),Z6892,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4504⟩,⟨⟨(R u84 Z1002 84),Z5491,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6194 u28 28),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7334,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,Z4810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4839,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1049 u5 5) u23 23),(R Z5518 u93 93),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨(R u71 Z2013 71),Z6292,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3200 126),(R (R Z7445 u28 28) u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u8 (R u7 Z338 7) 8),Z5019,(R u8 (R u7 Z338 7) 8),(R u8 (R u7 Z338 7) 8)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5633,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2255,Z6532,Z2255,Z2255⟩,⟨Z3821,(R Z7749 u28 28),Z3821,Z3821⟩⟩,⟨⟨Z547,(R Z5303 u117 117),Z547,Z547⟩,⟨(R Z1604 u127 127),Z5765,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6785 u80 80),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4306⟩,⟨⟨(R u65 Z843 65),(R Z5423 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u107 Z1805 107),(R Z5992 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R Z7005 u108 108),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩,Z4682⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4865,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1121,(R Z5540 u93 93),Z1121,Z1121⟩,⟨Z2059,(R Z6332 u80 80),Z2059,Z2059⟩,⟨(R Z3315 u127 127),(R (R Z7485 u80 80) u108 108),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u65 Z427 65),Z5054,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1372,Z5661,Z1372,Z1372⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6580,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z4010,Z7777,Z4010,Z4010⟩⟩,⟨⟨(R Z596 u108 108),(R Z5338 u93 93),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1659,Z5786,Z1659,Z1659⟩,⟨Z2655,(R Z6839 u28 28),Z2655,Z2655⟩,Z4364⟩,⟨⟨Z897,Z5443,Z897,Z897⟩,⟨(R u116 Z1847 116),Z6038,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2928,(R (R Z7078 u80 80) u108 108),Z2928,Z2928⟩,(R Z4747 u117 117)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4901,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1177,(R Z5570 u93 93),Z1177,Z1177⟩,⟨(R u121 Z2117 121),(R Z6410 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3427,(R Z7647 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z472,Z5237,Z472,Z472⟩,⟨Z1427,Z5691,Z1427,Z1427⟩,⟨(R u107 Z2434 107),Z6664,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z4072,(R Z7814 u108 108),Z4072,Z4072⟩⟩,⟨⟨Z653,Z5366,Z653,Z653⟩,⟨Z1724,Z5840,Z1724,Z1724⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z6859 u108 108),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,(R Z4456 u117 117)⟩,⟨⟨(R u84 Z944 84),Z5467,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1899,Z6100,Z1899,Z1899⟩,⟨(R u121 Z2958 121),(R Z7252 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4792⟩⟩,⟨⟨⟨(R Z296 u72 72),(R Z4971 u93 93),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1232 u72 72),Z5596,(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨(R Z2187 u110 110),Z6468,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3521,Z7704,Z3521,Z3521⟩⟩,⟨⟨Z490,Z5270,Z490,Z490⟩,⟨Z1461,Z5726,Z1461,Z1461⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),(R Z6744 u108 108),(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,Z4216⟩,⟨⟨(R u71 Z749 71),(R Z5399 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1759,Z5866,Z1759,Z1759⟩,⟨(R u126 Z2818 126),(R Z6917 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4546⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),Z5496,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1954,Z6216,Z1954,Z1954⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7357 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4815 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4822 u93 93) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5503 u117 117),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1963,Z6244,Z1963,Z1963⟩,⟨(R u121 Z3059 121),Z7369,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4988,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1245 57),Z5611,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 Z2233 107),(R Z6494 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3642,Z7715,Z3642,Z3642⟩⟩,⟨⟨(R (R (R Z515 u3 3) u15 15) u43 43),Z5285,(R (R (R Z515 u3 3) u15 15) u43 43),(R (R (R Z515 u3 3) u15 15) u43 43)⟩,⟨Z1553,Z5736,Z1553,Z1553⟩,⟨(R u57 Z2512 57),Z6759,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4246⟩,⟨⟨Z774,Z5406,Z774,Z774⟩,⟨Z1764,Z5964,Z1764,Z1764⟩,⟨(R u63 Z2836 63),(R Z6934 u80 80),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4582⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4846,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1076,(R Z5526 u93 93),Z1076,Z1076⟩,⟨(R u71 Z2022 71),(R Z6308 u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 Z3231 63),(R (R Z7450 u28 28) u80 80),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u8 (R u7 Z343 7) 8),Z5034,(R u8 (R u7 Z343 7) 8),(R u8 (R u7 Z343 7) 8)⟩,⟨Z1322,Z5640,Z1322,Z1322⟩,⟨Z2260,(R Z6544 u28 28),Z2260,Z2260⟩,⟨Z3974,(R (R Z7759 u28 28) u108 108),Z3974,Z3974⟩⟩,⟨⟨Z555,Z5310,Z555,Z555⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5771,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2602 116),(R Z6792 u80 80),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z4322⟩,⟨⟨(R u65 Z853 65),(R Z5428 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1820,Z6004,Z1820,Z1820⟩,⟨(R u116 Z2909 116),(R Z7043 u28 28),(R u116 Z2909 116),(R u116 Z2909 116)⟩,(R Z4714 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4883,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1128 u94 94),(R Z5548 u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2070,(R Z6348 u80 80),Z2070,Z2070⟩,⟨Z3323,Z7538,Z3323,Z3323⟩⟩,⟨⟨Z446,Z5206,Z446,Z446⟩,⟨Z1389,(R Z5668 u117 117),Z1389,Z1389⟩,⟨(R Z2342 u110 110),Z6610,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z4026,(R Z7787 u108 108),Z4026,Z4026⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R Z5348 u117 117),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R u65 Z1692 65),(R Z5824 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2695 116),(R (R Z6844 u28 28) u108 108),(R u116 Z2695 116),(R u116 Z2695 116)⟩,(R Z4396 u93 93)⟩,⟨⟨(R u84 Z904 84),(R Z5450 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1857,Z6056,Z1857,Z1857⟩,⟨(R u57 Z2946 57),(R Z7130 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4772⟩⟩,⟨⟨⟨Z247,Z4944,Z247,Z247⟩,⟨(R u8 Z1202 8),(R Z5579 u93 93),(R u8 Z1202 8),(R u8 Z1202 8)⟩,⟨(R u121 Z2126 121),Z6424,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3472,(R Z7656 u108 108),Z3472,Z3472⟩⟩,⟨⟨Z479,Z5247,Z479,Z479⟩,⟨Z1432,(R Z5698 u117 117),Z1432,Z1432⟩,⟨Z2459,Z6688,Z2459,Z2459⟩,⟨(R Z4108 u117 117),(R Z7845 u108 108),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5375,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1743,(R Z5847 u117 117),Z1743,Z1743⟩,⟨(R u116 Z2713 116),(R Z6874 u108 108),(R u116 Z2713 116),(R u116 Z2713 116)⟩,Z4474⟩,⟨⟨(R u84 Z952 84),Z5482,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1921 u117 117),Z6148,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2963 121),(R Z7293 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4799 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4828,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5510 u93 93),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R Z1972 u110 110),(R Z6256 u28 28),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z7413 u28 28) u80 80),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z330 71),Z5000,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1265 121),Z5615,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R u107 Z2237 107) u108 108),Z6504,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3651,(R Z7734 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u107 Z523 107),Z5290,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u63 Z1566 63),Z5741,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u121 Z2542 121),(R Z6769 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4262⟩,⟨⟨(R Z781 u15 15),(R Z5412 u117 117),(R Z781 u15 15),(R Z781 u15 15)⟩,⟨(R (R Z1789 u3 3) u43 43),Z5974,(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6972 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R Z4636 u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4853,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1088,(R Z5530 u93 93),Z1088,Z1088⟩,⟨Z2041,(R Z6318 u80 80),Z2041,Z2041⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z7460 u80 80),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u1 Z392 1),Z5040,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1338,(R Z5647 u117 117),Z1338,Z1338⟩,⟨(R Z2264 u43 43),(R Z6552 u28 28),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3986,(R (R Z7765 u28 28) u108 108),Z3986,Z3986⟩⟩,⟨⟨Z564,Z5319,Z564,Z564⟩,⟨Z1641,Z5776,Z1641,Z1641⟩,⟨Z2632,Z6813,Z2632,Z2632⟩,Z4340⟩,⟨⟨Z864,Z5435,Z864,Z864⟩,⟨Z1827,Z6012,Z1827,Z1827⟩,⟨Z2914,Z7057,Z2914,Z2914⟩,Z4736⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4887,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5561 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2080 u72 72),Z6368,(R Z2080 u72 72),(R Z2080 u72 72)⟩,⟨Z3352,(R (R Z7593 u28 28) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z454,Z5220,Z454,Z454⟩,⟨Z1393,Z5682,Z1393,Z1393⟩,⟨Z2347,Z6634,Z2347,Z2347⟩,⟨Z4042,(R Z7793 u108 108),Z4042,Z4042⟩⟩,⟨⟨Z638,Z5353,Z638,Z638⟩,⟨(R u65 Z1700 65),Z5829,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6849,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,(R Z4416 u93 93)⟩,⟨⟨Z909,Z5456,Z909,Z909⟩,⟨Z1871,Z6070,Z1871,Z1871⟩,⟨(R u121 Z2950 121),(R Z7178 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4779⟩⟩,⟨⟨⟨Z267,(R Z4952 u93 93),Z267,Z267⟩,⟨Z1212,Z5587,Z1212,Z1212⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6436 u108 108),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3500,(R Z7690 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z483,Z5253,Z483,Z483⟩,⟨Z1436,(R Z5703 u117 117),Z1436,Z1436⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z6721 u28 28),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z4190⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z5380,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1750,Z5854,Z1750,Z1750⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6886 u80 80),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R Z4498 u117 117)⟩,⟨⟨(R u84 Z999 84),Z5486,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1925,Z6184,Z1925,Z1925⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7298 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4835,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1032,(R Z5515 u93 93),Z1032,Z1032⟩,⟨(R u71 Z2007 71),Z6272,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7438 u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u8 (R u7 Z335 7) 8),Z5013,(R u8 (R u7 Z335 7) 8),(R u8 (R u7 Z335 7) 8)⟩,⟨(R u121 Z1277 121),Z5629,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2241 107),Z6516,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3729,(R Z7741 u28 28),Z3729,Z3729⟩⟩,⟨⟨(R u107 Z538 107),Z5296,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5750,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2560,(R Z6780 u80 80),Z2560,Z2560⟩,Z4284⟩,⟨⟨(R u1 Z823 1),(R Z5419 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u107 Z1796 107),Z5986,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7000 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4664⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4861,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1105,(R Z5537 u93 93),Z1105,Z1105⟩,⟨(R u8 Z2048 8),(R Z6326 u80 80),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u126 Z3304 126),(R Z7474 u80 80),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u65 Z421 65),Z5048,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,Z5657,Z1358,Z1358⟩,⟨Z2310,(R Z6568 u28 28),Z2310,Z2310⟩,⟨Z3998,Z7771,Z3998,Z3998⟩⟩,⟨⟨(R Z593 u80 80),(R Z5328 u93 93),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R (R Z1655 u80 80) u94 94),Z5781,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u116 Z2646 116),Z6833,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z4358⟩,⟨⟨(R u84 Z891 84),(R Z5439 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1836,Z6028,Z1836,Z1836⟩,⟨(R u116 Z2921 116),(R Z7070 u80 80),(R u116 Z2921 116),(R u116 Z2921 116)⟩,Z4744⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4892,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u71 Z1172 71),(R Z5566 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2089 57),Z6380,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3422,Z7607,Z3422,Z3422⟩⟩,⟨⟨Z462,(R (R Z5231 u93 93) u117 117),Z462,Z462⟩,⟨Z1424,Z5688,Z1424,Z1424⟩,⟨Z2429,Z6654,Z2429,Z2429⟩,⟨Z4060,(R Z7804 u108 108),Z4060,Z4060⟩⟩,⟨⟨(R Z650 u93 93),(R Z5359 u117 117),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1706,Z5835,Z1706,Z1706⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6856,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z4440⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),Z5461,(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R (R Z1893 u5 5) u39 39),Z6080,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R u121 Z2955 121),(R Z7201 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4787⟩⟩,⟨⟨⟨Z293,Z4961,Z293,Z293⟩,⟨(R u84 Z1221 84),Z5593,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2171,(R Z6454 u28 28),Z2171,Z2171⟩,⟨Z3506,(R Z7696 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z487,Z5262,Z487,Z487⟩,⟨(R u84 Z1440 84),(R Z5713 u117 117),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2488,(R Z6733 u80 80),Z2488,Z2488⟩,Z4208⟩,⟨⟨(R u71 Z745 71),Z5395,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1756,Z5860,Z1756,Z1756⟩,⟨(R u126 Z2813 126),(R Z6897 u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4506⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),Z5492,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6196 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3020 57),(R Z7339 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4842,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1072 u117 117),(R Z5519 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2016 71),(R Z6296 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3201 126),(R (R Z7446 u28 28) u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u8 (R u7 Z339 7) 8),Z5029,(R u8 (R u7 Z339 7) 8),(R u8 (R u7 Z339 7) 8)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5635,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2256,(R Z6534 u28 28),Z2256,Z2256⟩,⟨Z3823,(R (R Z7750 u28 28) u108 108),Z3823,Z3823⟩⟩,⟨⟨Z548,Z5304,Z548,Z548⟩,⟨(R (R Z1605 u93 93) u127 127),Z5766,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z6786 u80 80),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,Z4308⟩,⟨⟨(R u65 Z845 65),(R Z5424 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u107 Z1808 107),Z5996,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z7008,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩,Z4684⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4866,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1123 u94 94),(R Z5544 u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2061,(R (R Z6334 u80 80) u108 108),Z2061,Z2061⟩,⟨Z3318,(R Z7526 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z430 65),Z5196,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1373,Z5664,Z1373,Z1373⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6584,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z4018,(R Z7778 u108 108),Z4018,Z4018⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z5340,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R u1 Z1663 1),Z5818,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2659,(R Z6840 u28 28),Z2659,Z2659⟩,(R Z4372 u93 93)⟩,⟨⟨Z899,Z5444,Z899,Z899⟩,⟨(R u116 Z1850 116),Z6040,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u57 Z2939 57),Z7084,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4748⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4923 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1182,(R Z5574 u93 93),Z1182,Z1182⟩,⟨(R u121 Z2119 121),(R Z6412 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3428,(R (R Z7648 u28 28) u108 108),Z3428,Z3428⟩⟩,⟨⟨Z473,Z5239,Z473,Z473⟩,⟨(R u84 Z1428 84),Z5693,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u107 Z2438 107),Z6672,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z4082,(R Z7823 u108 108),Z4082,Z4082⟩⟩,⟨⟨Z654,(R Z5369 u117 117),Z654,Z654⟩,⟨Z1726,Z5841,Z1726,Z1726⟩,⟨(R u116 Z2709 116),Z6862,(R u116 Z2709 116),(R u116 Z2709 116)⟩,Z4458⟩,⟨⟨(R u84 Z945 84),Z5468,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1902,Z6108,Z1902,Z1902⟩,⟨(R u121 Z2959 121),(R (R Z7253 u28 28) u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4794⟩⟩,⟨⟨⟨(R Z297 u72 72),(R Z4977 u93 93),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1235,Z5598,Z1235,Z1235⟩,⟨(R (R Z2188 u108 108) u110 110),Z6472,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3522,Z7707,Z3522,Z3522⟩⟩,⟨⟨Z491,Z5271,Z491,Z491⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5729,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z6749 u80 80),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z4224⟩,⟨⟨(R u71 Z751 71),Z5400,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1760,(R Z5869 u117 117),Z1760,Z1760⟩,⟨Z2825,Z6920,Z2825,Z2825⟩,Z4548⟩,⟨⟨(R u84 Z1007 84),Z5497,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1956,Z6232,Z1956,Z1956⟩,⟨(R u57 Z3033 57),(R (R Z7358 u28 28) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4816 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29283 ok29283)
