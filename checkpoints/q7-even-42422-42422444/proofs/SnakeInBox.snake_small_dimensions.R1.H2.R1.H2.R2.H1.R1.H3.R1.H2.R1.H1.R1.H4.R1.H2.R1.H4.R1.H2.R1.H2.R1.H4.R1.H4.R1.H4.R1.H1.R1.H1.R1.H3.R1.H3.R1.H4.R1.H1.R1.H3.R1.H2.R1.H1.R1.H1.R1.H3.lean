import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s19204 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8265042163909842763828) (lf 155653) (lf 155653)) (node (lf 105565935550638) (lf 8456585292) (lf 105565935550638) (lf 105565935550638)) (node (lf 1859763) (lf 891820483057057840) (lf 1859763) (lf 1859763)) (lf 125353654517850)) (node (node (lf 1695879) (lf 1026920777310224438) (lf 1695879) (lf 1695879)) (node (lf 58829979639883) (lf 138001863180296) (lf 58829979639883) (lf 58829979639883)) (lf 3178773) (lf 8053800984)) (node (node (lf 10537312397) (lf 123153356161082) (lf 10537312397) (lf 10537312397)) (node (lf 12618104422856248672278) (lf 1130525563669954602) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3359063) (lf 85767947386908)) (node (node (lf 16040452267) (lf 109957203198024) (lf 16040452267) (lf 16040452267)) (node (lf 61029808365607) (lf 1071964470836232200) (lf 61029808365607) (lf 61029808365607)) (lf 810733704162213916) (lf 8486367059599694495788))) (node (node (node (lf 1597587) (lf 98963160776756) (lf 1597587) (lf 1597587)) (node (lf 5570601027) (lf 1026943867054456922) (lf 5570601027) (lf 5570601027)) (lf 135805122822326) (lf 9329164394)) (node (node (lf 10134659219) (lf 1035927978309894198) (lf 10134659219) (lf 10134659219)) (node (lf 1695823) (lf 1130496974890811412) (lf 1695823) (lf 1695823)) (lf 3211559) (lf 774704903854850076)) (node (node (lf 1335331) (lf 8456699962) (lf 1335331) (lf 1335331)) (node (lf 6107586635) (lf 1130525565817438282) (lf 6107586635) (lf 6107586635)) (lf 3359083) (lf 85769960767516)) (node (node (lf 12282405043) (lf 1008916274136957000) (lf 12282405043) (lf 12282405043)) (node (lf 1892553) (lf 765688905688498188) (lf 1892553) (lf 1892553)) (lf 1026915282100977708) (lf 94565114150956))) (node (node (node (lf 13221666949) (lf 100062672142390) (lf 13221666949) (lf 13221666949)) (node (lf 55530505183301) (lf 8456585306) (lf 55530505183301) (lf 55530505183301)) (lf 17248952545) (lf 100063611633688)) (node (node (lf 30238247673875) (lf 109956263641146) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040845519) (lf 1130534358420930582) (lf 16040845519) (lf 16040845519)) (lf 3424565) (lf 819740901202378780)) (node (node (lf 10773348923200854310916) (lf 1080969471202000960) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 69825364418591) (lf 1071938082556772360) (lf 69825364418591) (lf 69825364418591)) (lf 3424633) (lf 6715425585324827770924)) (node (node (lf 65424633159703) (lf 1035937873914544200) (lf 65424633159703) (lf 65424633159703)) (node (lf 69826572574827) (lf 82466593603606) (lf 69826572574827) (lf 69826572574827)) (lf 900819990092513334) (lf 1035922480349102124))) (node (node (node (lf 9887797121270329483268) (lf 900819989085880374) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7896134315035445444742) (lf 1080990362460094566) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 3547567) (lf 109957203165208)) (node (node (lf 1269787) (lf 8053686330) (lf 1269787) (lf 1269787)) (node (lf 1728595) (lf 138002265882660) (lf 1728595) (lf 1728595)) (lf 3473729) (lf 8412580074508629049372)) (node (node (lf 95669055742090) (lf 1008911876761583680) (lf 95669055742090) (lf 95669055742090)) (node (lf 6913024067) (lf 108856349081608) (lf 6913024067) (lf 6913024067)) (lf 94567328481304) (lf 900814488306401324)) (node (node (lf 1414162721943142426) (lf 8053801036) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 202317723713584) (lf 7305793443383040573466) (lf 202317723713584) (lf 202317723713584)) (lf 109960223096904) (lf 963869282075623476)))) (node (node (node (node (lf 548883) (lf 963869282075770932) (lf 548883) (lf 548883)) (node (lf 1581121) (lf 117655797973078) (lf 1581121) (lf 1581121)) (node (lf 8121147495) (lf 7453376426261984362564) (lf 8121147495) (lf 8121147495)) (lf 9060728922)) (node (node (lf 3288473613) (lf 8412724203990356328502) (lf 3288473613) (lf 3288473613)) (node (lf 12175328519692063694914) (lf 138004682096648) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 3277079) (lf 125351439925272)) (node (node (lf 2080595991) (lf 1080989262411497530) (lf 2080595991) (lf 2080595991)) (node (lf 14967038151) (lf 138002265882672) (lf 14967038151) (lf 14967038151)) (lf 3277151) (lf 85769021128732)) (node (node (lf 62125695672337) (lf 109958276939848) (lf 62125695672337) (lf 62125695672337)) (node (lf 65427854647335) (lf 1071978764487606280) (lf 65427854647335) (lf 65427854647335)) (lf 85771235721244) (lf 864785694911365164))) (node (node (node (lf 872488965) (lf 8855446060660679245876) (lf 872488965) (lf 872488965)) (node (lf 6644359235) (lf 123153356161114) (lf 6644359235) (lf 6644359235)) (lf 3080313) (lf 1008892084880637976)) (node (node (lf 1220629) (lf 1080963974181027894) (lf 1220629) (lf 1220629)) (node (lf 909391) (lf 1130514567077117972) (lf 909391) (lf 909391)) (lf 3326247) (lf 774704905868115996)) (node (node (lf 3422871587) (lf 8412616123096857378880) (lf 3422871587) (lf 3422871587)) (node (lf 745549) (lf 76968229961736) (lf 745549) (lf 745549)) (lf 3244399) (lf 8855446047466539712540)) (node (node (lf 12282388627) (lf 1080973869248626760) (lf 12282388627) (lf 12282388627)) (node (lf 131956832239816) (lf 7305586274501646270484) (lf 131956832239816) (lf 131956832239816)) (lf 94567329103916) (lf 963864886713696300))) (node (node (node (lf 1188963496839159812) (lf 864791189114060854) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 15369543875) (lf 1080987063388291168) (lf 15369543875) (lf 15369543875)) (lf 3162371) (lf 125351036928024)) (node (node (lf 10256632915856673923090) (lf 1026930672914726970) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 6510207049) (lf 137999044444186) (lf 6510207049) (lf 6510207049)) (lf 3424567) (lf 900805692213379100)) (node (node (lf 161631833481250) (lf 8486466149786613104704) (lf 161631833481250) (lf 161631833481250)) (node (lf 15034212558) (lf 882787994900283400) (lf 15034212558) (lf 15034212558)) (lf 3539321) (lf 810742498040643628)) (node (node (lf 12819292311) (lf 1008923970718318668) (lf 12819292311) (lf 12819292311)) (node (lf 61030076833871) (lf 765694403246637078) (lf 61030076833871) (lf 61030076833871)) (lf 1008906381418037302) (lf 1080958477025542188))) (node (node (node (lf 774698310208405636) (lf 1008906378532192310) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 40136939708425) (lf 131949851967594) (lf 40136939708425) (lf 40136939708425)) (lf 3227913) (lf 1080973869248479256)) (node (node (lf 10404368998033204142098) (lf 117654858416186) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1761491) (lf 16844718118) (lf 1761491) (lf 1761491)) (lf 3227973) (lf 864776898818342940)) (node (node (lf 26941055131685) (lf 1026926275271098432) (lf 26941055131685) (lf 26941055131685)) (node (lf 15504007363) (lf 891806189405683720) (lf 15504007363) (lf 15504007363)) (lf 9328607256) (lf 1008900880973905964)) (node (node (lf 12685058205) (lf 123152416637004) (lf 12685058205) (lf 12685058205)) (node (lf 974899) (lf 1071961172301299748) (lf 974899) (lf 974899)) (lf 117656804573260) (lf 98963160514612)))) (node (node (node (node (lf 1138821) (lf 1035926877187440692) (lf 1138821) (lf 1138821)) (node (lf 12953575613) (lf 8855464093750886432854) (lf 12953575613) (lf 12953575613)) (lf 8523800663) (lf 123154362990688)) (node (node (lf 401425) (lf 1008906380142968886) (lf 401425) (lf 401425)) (node (lf 113263322349706) (lf 1130496974353940492) (lf 113263322349706) (lf 113263322349706)) (lf 3277083) (lf 1080990361923141656)) (node (node (lf 6375596055) (lf 1080990361923141690) (lf 6375596055) (lf 6375596055)) (node (lf 9076798001593970114710) (lf 1130512370872401982) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3375461) (lf 8265105201110486532124)) (node (node (lf 1369155862660481040) (lf 963880277460566088) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 16040911075) (lf 6272568601973985820684) (lf 16040911075) (lf 16040911075)) (lf 85771236130844) (lf 8265042159511796252716))) (node (node (node (lf 1409392645) (lf 8855473082258443518004) (lf 1409392645) (lf 1409392645)) (node (lf 15235326147) (lf 125352379449434) (lf 15235326147) (lf 15235326147)) (lf 2105581) (lf 900814488306286616)) (node (node (lf 29138736029701) (lf 105558217064506) (lf 29138736029701) (lf 29138736029701)) (node (lf 6375989319) (lf 137998775910422) (lf 6375989319) (lf 6375989319)) (lf 3260715) (lf 8855247889082935050268)) (node (node (lf 124256760709283) (lf 900825486644019264) (lf 124256760709283) (lf 124256760709283)) (node (lf 630813) (lf 891789696731021320) (lf 630813) (lf 630813)) (lf 3375473) (lf 1026906485001322524)) (node (node (lf 169328347856932) (lf 8486511190180933402696) (lf 169328347856932) (lf 169328347856932)) (node (lf 1630363545429098538) (lf 765693303735009300) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 98965375369268) (lf 94566053789740))) (node (node (node (lf 1155211) (lf 8486367065097252634678) (lf 1155211) (lf 1155211)) (node (lf 1630279) (lf 1035953266674679908) (lf 1630279) (lf 1630279)) (lf 3227907) (lf 8456192024)) (node (node (lf 117657878806662) (lf 109959619084346) (lf 117657878806662) (lf 117657878806662)) (node (lf 5167980561) (lf 1130514567479771162) (lf 5167980561) (lf 5167980561)) (lf 3391803) (lf 1026906483658801180)) (node (node (lf 1400875) (lf 963875881829974080) (lf 1400875) (lf 1400875)) (node (lf 794719) (lf 891797393312530440) (lf 794719) (lf 794719)) (lf 3359103) (lf 819749695282135084)) (node (node (lf 1581239) (lf 1080981565829988428) (lf 1581239) (lf 1581239)) (node (lf 13503584177088541540430) (lf 7305793441184017317910) (lf 13503584177088541540430) (lf 13503584177088541540430)) (lf 100064618807350) (lf 7896026217641687826484))) (node (node (node (lf 148439304486928) (lf 1080963973643862070) (lf 148439304486928) (lf 148439304486928)) (node (lf 13490512069) (lf 137998641561608) (lf 13490512069) (lf 13490512069)) (lf 3244301) (lf 123151745384472)) (node (node (lf 10403070090) (lf 126450683035706) (lf 10403070090) (lf 10403070090)) (node (lf 14094467220) (lf 138002265882662) (lf 14094467220) (lf 14094467220)) (lf 3293511) (lf 8265042150715703230492)) (node (node (lf 130303739125901) (lf 1035933474525855808) (lf 130303739125901) (lf 130303739125901)) (node (lf 195719848542276) (lf 122052099309576) (lf 195719848542276) (lf 195719848542276)) (lf 9060433944) (lf 94566053527596)) (node (node (lf 35738356244511) (lf 125351439925324) (lf 35738356244511) (lf 35738356244511)) (node (lf 1666396739890462770) (lf 1071961172301299750) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 126452897726540) (lf 864790090541957172)))) (node (node (node (node (lf 1335431) (lf 8265105214304626065460) (lf 1335431) (lf 1335431)) (node (lf 2105537) (lf 1035945570495938646) (lf 2105537) (lf 2105537)) (lf 7986667575) (lf 1080990363466727526)) (node (node (lf 1812111379) (lf 8855464076158700388406) (lf 1812111379) (lf 1812111379)) (node (lf 5167996997) (lf 1130534357749841932) (lf 5167996997) (lf 5167996997)) (lf 3195173) (lf 6715389547731715719196)) (node (node (lf 12886179984) (lf 8053932090) (lf 12886179984) (lf 12886179984)) (node (lf 15034138824) (lf 1130534361507938372) (lf 15034138824) (lf 15034138824)) (lf 3359079) (lf 1008892084881145884)) (node (node (lf 3691421747) (lf 963880278534307912) (lf 3691421747) (lf 3691421747)) (node (lf 1108016365720846534) (lf 6272586616372495335436) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 94567060160556) (lf 900814491930394668))) (node (node (node (lf 4630683653) (lf 100060658876470) (lf 4630683653) (lf 4630683653)) (node (lf 15235375299) (lf 126451891093594) (lf 15235375299) (lf 15235375299)) (lf 69826438225983) (lf 98959939239960)) (node (node (lf 10537312389) (lf 1026926274868150330) (lf 10537312389) (lf 10537312389)) (node (lf 14966972619) (lf 1130507970141470742) (lf 14966972619) (lf 14966972619)) (lf 3244337) (lf 819740900128636956)) (node (node (lf 55528357404677) (lf 1008911876090331200) (lf 55528357404677) (lf 55528357404677)) (node (lf 69825498701915) (lf 855765297221763080) (lf 69825498701915) (lf 69825498701915)) (lf 3391859) (lf 85769960898588)) (node (node (lf 103366241173652) (lf 1026930674257133640) (lf 103366241173652) (lf 103366241173652)) (node (lf 15906676909) (lf 8191246162823429537812) (lf 15906676909) (lf 15906676909)) (lf 98965375500340) (lf 8855464070661142249516))) (node (node (node (lf 1155085) (lf 864791192469504054) (lf 1155085) (lf 1155085)) (node (lf 12027736546106405347394) (lf 1080989263351119972) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 3350935) (lf 1080969471201902616)) (node (node (lf 153933305790484) (lf 125351037075514) (lf 153933305790484) (lf 153933305790484)) (node (lf 7583899665) (lf 138000118136868) (lf 7583899665) (lf 7583899665)) (lf 3350935) (lf 7379562406379015110684)) (node (node (lf 1342130966025822242) (lf 1080969471202115648) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 6913040483) (lf 3221520392) (lf 6913040483) (lf 6913040483)) (lf 3473791) (lf 819749697295401004)) (node (node (lf 34638576050203) (lf 125351037190220) (lf 34638576050203) (lf 34638576050203)) (node (lf 1080995317645164718) (lf 84665616859162) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 9060679738) (lf 8855256909476329340980))) (node (node (node (lf 1695889) (lf 8486466144289054965814) (lf 1695889) (lf 1695889)) (node (lf 1663051) (lf 16844636168) (lf 1663051) (lf 1663051)) (lf 3244303) (lf 131948912148504)) (node (node (lf 10537361557) (lf 8456454202) (lf 10537361557) (lf 10537361557)) (node (lf 65427317907527) (lf 1130507971483648042) (lf 65427317907527) (lf 65427317907527)) (lf 3195211) (lf 8855337961075482624028)) (node (node (lf 1062952877763674252) (lf 105561572851776) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15906676933) (lf 1071961172301299720) (lf 15906676933) (lf 15906676933)) (lf 9060565016) (lf 7896071249239915102252)) (node (node (lf 69823350956063) (lf 126451891093580) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056419) (lf 7453340383171314171946) (lf 2056419) (lf 2056419)) (lf 1008923973335646294) (lf 8855301945472603127860))))) (node (node (node (node (node (lf 286725) (lf 8412616116499787612212) (lf 286725) (lf 286725)) (node (lf 12886466742) (lf 131949851967564) (lf 12886466742) (lf 12886466742)) (node (lf 1728691) (lf 999907975236206640) (lf 1728691) (lf 1728691)) (lf 126452897726554)) (node (node (lf 1695919) (lf 1080963973643976758) (lf 1695919) (lf 1695919)) (node (lf 58829979607107) (lf 138001997414408) (lf 58829979607107) (lf 58829979607107)) (lf 3162391) (lf 1026943867054456856)) (node (node (lf 12684861589) (lf 123153758814266) (lf 12684861589) (lf 12684861589)) (node (lf 12618104419007622332438) (lf 1130534359763107882) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3490135) (lf 1008892084881031196)) (node (node (lf 16040583343) (lf 1008916274136842312) (lf 16040583343) (lf 16040583343)) (node (lf 56631493189671) (lf 909835981346619400) (lf 56631493189671) (lf 56631493189671)) (lf 819740903416971292) (lf 864785693569187884))) (node (node (node (lf 1597603) (lf 1080962874132348980) (lf 1597603) (lf 1597603)) (node (lf 6644342851) (lf 1035951066443415642) (lf 6644342851) (lf 6644342851)) (lf 25233924214) (lf 9060728952)) (node (node (lf 10403094675) (lf 1080963973644107830) (lf 10403094675) (lf 10403094675)) (node (lf 647243) (lf 137998641790996) (lf 647243) (lf 647243)) (lf 3227943) (lf 8264916049926136627228)) (node (node (lf 2617548835) (lf 900825483691229248) (lf 2617548835) (lf 2617548835)) (node (lf 6107521051) (lf 1130534361910591562) (lf 6107521051) (lf 6107521051)) (lf 3391851) (lf 8412724189696705167388)) (node (node (lf 12148170915) (lf 1026930672914874440) (lf 12148170915) (lf 12148170915)) (node (lf 1974501) (lf 7010528436916257636364) (lf 1974501) (lf 1974501)) (lf 1035922481355735084) (lf 94566456328236))) (node (node (node (lf 1237127) (lf 1080963973643714614) (lf 1237127) (lf 1237127)) (node (lf 55530236715013) (lf 131949449314394) (lf 55530236715013) (lf 55530236715013)) (lf 17248952513) (lf 109955995090968)) (node (node (lf 30238650343447) (lf 963880277192015930) (lf 30238650343447) (lf 30238650343447)) (node (lf 1071978770998051014) (lf 137999044345882) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3473717) (lf 8855256896282189807644)) (node (node (lf 10773348927598900822020) (lf 105561169952832) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 105784551419033653416149022) (lf 82465788182536) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3449251) (lf 7896017206044386557996)) (node (node (lf 11437512784544503578662) (lf 109959619362888) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69826572574823) (lf 891795194289356822) (lf 69826572574823) (lf 69826572574823)) (lf 100064886882358) (lf 1035922480751755308))) (node (node (node (lf 95118293082253) (lf 900819989488533558) (lf 95118293082253) (lf 95118293082253)) (node (lf 8486430125394151096454) (lf 1080990362862747750) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 3383707) (lf 1008916274136809496)) (node (node (lf 50031738724379) (lf 8456339514) (lf 50031738724379) (lf 50031738724379)) (node (lf 6107619411) (lf 138003608223780) (lf 6107619411) (lf 6107619411)) (lf 3522881) (lf 8486367050803601473564)) (node (node (lf 94569476931722) (lf 1008911877701107776) (lf 94569476931722) (lf 94569476931722)) (node (lf 7181459523) (lf 122052099227656) (lf 7181459523) (lf 7181459523)) (lf 98965106622488) (lf 94563100737580)) (node (node (lf 12953559213) (lf 8456454220) (lf 12953559213) (lf 12953559213)) (node (lf 16175194349) (lf 93461307244580) (lf 16175194349) (lf 16175194349)) (lf 109960223211592) (lf 98962086772788)))) (node (node (node (node (lf 548899) (lf 98962086920244) (lf 548899) (lf 548899)) (node (lf 175926223028272) (lf 117656200626262) (lf 175926223028272) (lf 175926223028272)) (node (lf 8121147479) (lf 8191246189211708604484) (lf 8121147479) (lf 8121147479)) (lf 1026943869403299936)) (node (node (lf 139277) (lf 8486511180285328752694) (lf 139277) (lf 139277)) (node (lf 13826089154) (lf 1130488178260787212) (lf 13826089154) (lf 13826089154)) (lf 3293463) (lf 1080989262411497496)) (node (node (lf 4228112411) (lf 125352379449402) (lf 4228112411) (lf 4228112411)) (node (lf 16577716439) (lf 138003608223792) (lf 16577716439) (lf 16577716439)) (lf 3318163) (lf 1080949679992700956)) (node (node (lf 62126769446929) (lf 1080973869248512072) (lf 62126769446929) (lf 62126769446929)) (node (lf 13208400242012121219142) (lf 6272559594774731063308) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 85771235835932) (lf 900814488574951468))) (node (node (node (lf 1409359877) (lf 1008905281033994292) (lf 1409359877) (lf 1409359877)) (node (lf 13356277955) (lf 123153758814298) (lf 13356277955) (lf 13356277955)) (lf 2105595) (lf 1026906483658555416)) (node (node (lf 29138736029715) (lf 1080963974583681078) (lf 29138736029715) (lf 29138736029715)) (node (lf 5302214727) (lf 1130525562193559572) (lf 5302214727) (lf 5302214727)) (lf 3162411) (lf 810733699934355484)) (node (node (lf 6644097059) (lf 8486403099391829803072) (lf 6644097059) (lf 6644097059)) (node (lf 745501) (lf 765688905285599240) (lf 745501) (lf 745501)) (lf 3285391) (lf 1008892086491807772)) (node (node (lf 819754100241744018) (lf 109959216578632) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 61030076604459) (lf 765693303332306964) (lf 61030076604459) (lf 61030076604459)) (lf 819754097288069172) (lf 1008900880974168108))) (node (node (node (lf 9740205143287027277828) (lf 864791190053584950) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 13490495621) (lf 123153758896224) (lf 13490495621) (lf 13490495621)) (lf 3187075) (lf 7114014744)) (node (node (lf 10256777031044749778962) (lf 109958276907066) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 7583948873) (lf 1130507970409906202) (lf 7583948873) (lf 7583948873)) (lf 3506487) (lf 85767007715356)) (node (node (lf 161635054706722) (lf 963875880487796800) (lf 161635054706722) (lf 161635054706722)) (node (lf 123160269340878) (lf 891795194289242120) (lf 123160269340878) (lf 123160269340878)) (lf 3187075) (lf 810742499382820908)) (node (node (lf 1107989974220161174) (lf 1026938369496236108) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 69826438324303) (lf 7305676347593705472022) (lf 69826438324303) (lf 69826438324303)) (lf 1035927978913873974) (lf 94566456688684))) (node (node (node (lf 774704907479523466) (lf 1026920777310109750) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 4899528713) (lf 8456700010) (lf 4899528713) (lf 4899528713)) (lf 3293449) (lf 109959216431128)) (node (node (lf 10404369013426501148690) (lf 1080981565829988410) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1728709) (lf 138001460477990) (lf 1728709) (lf 1728709)) (lf 3293509) (lf 900805692481929244)) (node (node (lf 26941055131661) (lf 8855464081656258527296) (lf 26941055131661) (lf 26941055131661)) (node (lf 15504007331) (lf 999892582073188360) (lf 15504007331) (lf 15504007331)) (lf 105562176487448) (lf 1035922479140782124)) (node (node (lf 12684992669) (lf 1080987063388209228) (lf 12684992669) (lf 12684992669)) (node (lf 811091) (lf 891820483057057828) (lf 811091) (lf 811091)) (lf 9328869452) (lf 7379562419573154644020)))) (node (node (node (node (lf 1204357) (lf 98963160662068) (lf 1204357) (lf 1204357)) (node (lf 1581247) (lf 1026938370838528086) (lf 1581247) (lf 1581247)) (lf 8523800631) (lf 123154631426144)) (node (node (lf 1187981) (lf 1008906380545622070) (lf 1187981) (lf 1187981)) (node (lf 5167996997) (lf 137998104920076) (lf 5167996997) (lf 5167996997)) (lf 3293467) (lf 131948912394264)) (node (node (lf 6375858207) (lf 126451891093562) (lf 6375858207) (lf 6375858207)) (node (lf 1843415) (lf 1130514569895690302) (lf 1843415) (lf 1843415)) (lf 3391845) (lf 8412679153700431380508)) (node (node (lf 11216124835161333661712) (lf 8265105225299742343240) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 15504007367) (lf 675616913140924428) (lf 15504007367) (lf 15504007367)) (lf 810742499986800684) (lf 8486403088396713525292))) (node (node (node (lf 2483134469) (lf 1035926878798266420) (lf 2483134469) (lf 2483134469)) (node (lf 13624729795) (lf 125352782102618) (lf 13624729795) (lf 13624729795)) (lf 2105533) (lf 94565113888792)) (node (node (lf 10182728842672787832836) (lf 963875879145439290) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7449731143) (lf 137998775926806) (lf 7449731143) (lf 7449731143)) (lf 3309867) (lf 7379517370382741323804)) (node (node (lf 55528894275619) (lf 900825487046672448) (lf 55528894275619) (lf 55528894275619)) (node (lf 1567305452923486236) (lf 675621309442588680) (lf 1567305452923486236) (lf 1567305452923486236)) (lf 3457393) (lf 1026906485403975708)) (node (node (lf 169328347856916) (lf 1008916274808094792) (lf 169328347856916) (lf 169328347856916)) (node (lf 1630361895557480490) (lf 855765297221992468) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1008905281637974068) (lf 94566456442924))) (node (node (node (lf 1269899) (lf 864791191127326774) (lf 1269899) (lf 1269899)) (node (lf 56630687899719) (lf 1080989262411546724) (lf 56630687899719) (lf 56630687899719)) (lf 3252619) (lf 105558217064472)) (node (node (lf 963870385950048390) (lf 117653516156986) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 7584096333) (lf 1130525562596212762) (lf 7584096333) (lf 7584096333)) (lf 3440955) (lf 1035913683047759900)) (node (node (lf 32438613270563) (lf 1008911876090445888) (lf 32438613270563) (lf 32438613270563)) (node (lf 1843423) (lf 999883785980035080) (lf 1843423) (lf 1843423)) (lf 3383707) (lf 7896026213243641315372)) (node (node (lf 1581237) (lf 117655797940300) (lf 1581237) (lf 1581237)) (node (lf 131957436235982) (lf 7453376400973216923670) (lf 131957436235982) (lf 131957436235982)) (lf 123154362794042) (lf 8264961099116549947444))) (node (node (node (lf 1187979) (lf 100063611813942) (lf 1187979) (lf 1187979)) (node (lf 13490512069) (lf 137998775795720) (lf 13490512069) (lf 13490512069)) (lf 3293453) (lf 125351037075480)) (node (node (lf 1286173) (lf 7114276922) (lf 1286173) (lf 1286173)) (node (lf 1761367) (lf 138003608223782) (lf 1761367) (lf 1761367)) (lf 3342663) (lf 8412616103305648078876)) (node (node (lf 103365704237196) (lf 1035933475465379904) (lf 103365704237196) (lf 103365704237196)) (node (lf 195719848542244) (lf 882809985133166600) (lf 195719848542244) (lf 195719848542244)) (lf 9328869400) (lf 94566456180780)) (node (node (lf 69823350956091) (lf 125352782102604) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056439) (lf 891820483057057830) (lf 2056439) (lf 2056439)) (lf 131950455947340) (lf 8265006135112823734324)))) (node (node (node (node (lf 1597575) (lf 8486466143189543338036) (lf 1597575) (lf 1597575)) (node (lf 1597507) (lf 1080981565830152278) (lf 1597507) (lf 1597507)) (lf 16577781975) (lf 126452897874022)) (node (node (lf 1812127763) (lf 1026920779055136822) (lf 1812127763) (lf 1812127763)) (node (lf 630853) (lf 1130485979774369812) (lf 630853) (lf 630853)) (lf 3227941) (lf 7379472334386467536924)) (node (node (lf 15033663632) (lf 8456585274) (lf 15033663632) (lf 15033663632)) (node (lf 6376087635) (lf 1130514570432561222) (lf 6376087635) (lf 6376087635)) (lf 3408231) (lf 1026906483659063324)) (node (node (lf 3959857203) (lf 8855401035659521736776) (lf 3959857203) (lf 3959857203)) (node (lf 1892581) (lf 693631311650439180) (lf 1892581) (lf 1892581)) (lf 963864887317676076) (lf 94564040409132))) (node (node (node (lf 4630814725) (lf 100061598400566) (lf 4630814725) (lf 4630814725)) (node (lf 1613893) (lf 126452293746778) (lf 1613893) (lf 1613893)) (lf 1720444884563640414) (lf 98961147199512)) (node (node (lf 12147990677) (lf 105560230330426) (lf 12147990677) (lf 12147990677)) (node (lf 16040714443) (lf 1130512368188047382) (lf 16040714443) (lf 16040714443)) (lf 3309873) (lf 8264961085922410414108)) (node (node (lf 55528894275589) (lf 1026926274868248640) (lf 55528894275589) (lf 55528894275589)) (node (lf 69825498701911) (lf 882786895388639240) (lf 69825498701911) (lf 69825498701911)) (lf 3252619) (lf 85770363551772)) (node (node (lf 1499191) (lf 1026930674659786824) (lf 1499191) (lf 1499191)) (node (lf 131957302001836) (lf 6272586621870053474326) (lf 131957302001836) (lf 131957302001836)) (lf 98965107179572) (lf 1026915281094344748))) (node (node (node (lf 42334217805837) (lf 900819986133090358) (lf 42334217805837) (lf 42334217805837)) (node (lf 12027736550504854519879) (lf 125352782266468) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 3449251) (lf 105561169854488)) (node (node (lf 1261021641035644936) (lf 126450682921018) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12396644405983100600336) (lf 16844718116) (lf 12396644405983100600336) (lf 12396644405983100600336)) (lf 3375425) (lf 864776895462899740)) (node (node (lf 1342130966965354539) (lf 105561572720704) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 7181475939) (lf 107756703219720) (lf 7181475939) (lf 7181475939)) (lf 3539327) (lf 819749698234925100)) (node (node (lf 1414164371814629418) (lf 126450683035724) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 131407076245678) (lf 765696601867206682) (lf 131407076245678) (lf 131407076245678)) (lf 9329115194) (lf 819754096684089396))) (node (node (node (lf 1433739) (lf 963870383869182006) (lf 1433739) (lf 1433739)) (node (lf 50033081294923) (lf 138000118136840) (lf 50033081294923) (lf 50033081294923)) (lf 3260687) (lf 8053686296)) (node (node (lf 10537361549) (lf 1026943867054456890) (lf 10537361549) (lf 10537361549)) (node (lf 52232641372183) (lf 1130511270018580522) (lf 52232641372183) (lf 52232641372183)) (lf 3244363) (lf 900805695434719260)) (node (node (lf 1062952877763674252) (lf 1080969471739166784) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 129757741859012) (lf 891820483057057800) (lf 129757741859012) (lf 129757741859012)) (lf 131950455947288) (lf 864785692495446060)) (node (node (lf 34638576148511) (lf 126452293746764) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056403) (lf 7305793452179133595690) (lf 2056403) (lf 2056403)) (lf 1080981567373705302) (lf 864790092957876276))))) (node (node (node (node (node (lf 548869) (lf 8486403092794760036404) (lf 548869) (lf 548869)) (node (lf 12886466734) (lf 8456699980) (lf 12886466734) (lf 12886466734)) (node (lf 1126035161941164210) (lf 7305793463174249873470) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 9060565082)) (node (node (lf 927837190414745734) (lf 100063611928630) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 12175256455500821782594) (lf 138002265882632) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 3211543) (lf 1080987063388209176)) (node (node (lf 12684861581) (lf 1035953265466703930) (lf 12684861581) (lf 12684861581)) (node (lf 12618104422856248573974) (lf 138001460478000) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3178845) (lf 1026906483658948636)) (node (node (lf 35737416605713) (lf 1026930672914759752) (lf 35737416605713) (lf 35737416605713)) (node (lf 65428391780391) (lf 999907975236206600) (lf 65428391780391) (lf 65428391780391)) (lf 85771235573788) (lf 8855301941074556616748))) (node (node (node (lf 7158066364012550996100) (lf 98964100300852) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 5033746499) (lf 123152416637018) (lf 5033746499) (lf 5033746499)) (lf 25233924214) (lf 900805692213133336)) (node (node (lf 10403111059) (lf 100063612059702) (lf 10403111059) (lf 10403111059)) (node (lf 647239) (lf 1130507970007253012) (lf 647239) (lf 647239)) (lf 3260711) (lf 8486276978811053899804)) (node (node (lf 2885984291) (lf 7896107289032050409536) (lf 2885984291) (lf 2885984291)) (node (lf 52232909840411) (lf 1130534363252768862) (lf 52232909840411) (lf 52232909840411)) (lf 3441003) (lf 8486511165991677591580)) (node (node (lf 12148170899) (lf 1035937872303833160) (lf 12148170899) (lf 12148170899)) (node (lf 1876169) (lf 855760899175481356) (lf 1876169) (lf 1876169)) (lf 94567328989228) (lf 8265105209906579554348))) (node (node (node (lf 1630343) (lf 100063611666486) (lf 1630343) (lf 1630343)) (node (lf 11953832472922519257092) (lf 131949851967578) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 17248821441) (lf 5100748824)) (node (node (lf 47830836387863) (lf 109957203165242) (lf 47830836387863) (lf 47830836387863)) (node (lf 5302231113) (lf 137999044362266) (lf 5302231113) (lf 5302231113)) (lf 3522869) (lf 819740902141902876)) (node (node (lf 10773348927599370608644) (lf 105561572606016) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 105785658228184424664121374) (lf 82466593488904) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3473785) (lf 810742496966901804)) (node (node (lf 11437512784544503578646) (lf 109959619477576) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69826572574799) (lf 891795194289373206) (lf 69826572574799) (lf 69826572574799)) (lf 100064886997046) (lf 94566053920812))) (node (node (node (lf 95118293049477) (lf 963870381587398710) (lf 95118293049477) (lf 95118293049477)) (node (lf 1646665) (lf 126452293894246) (lf 1646665) (lf 1646665)) (lf 3178761) (lf 1035937872303685656)) (node (node (lf 50031738740763) (lf 117653784674362) (lf 50031738740763) (lf 50031738740763)) (node (lf 5839151171) (lf 138004682096676) (lf 5839151171) (lf 5839151171)) (lf 3547567) (lf 864776897476165660)) (node (node (lf 95668988559498) (lf 1008911878103760960) (lf 95668988559498) (lf 95668988559498)) (node (lf 15369789635) (lf 93461709930504) (lf 15369789635) (lf 15369789635)) (lf 100064618266648) (lf 963864884029112364)) (node (node (lf 12953559197) (lf 1026943867054456908) (lf 12953559197) (lf 12953559197)) (node (lf 17248952559) (lf 855777391849848868) (lf 17248952559) (lf 17248952559)) (lf 1008916276754251848) (lf 1008905279020417076)))) (node (node (node (node (lf 1161964990027153412) (lf 1008905279020564532) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 21475369022) (lf 8412724221582542372950) (lf 21475369022) (lf 21475369022)) (node (lf 8121147447) (lf 8781541999571487998020) (lf 8121147447) (lf 8121147447)) (lf 1035951068658057312)) (node (node (lf 3288473609) (lf 1008906379203444790) (lf 3288473609) (lf 3288473609)) (node (lf 13826089098) (lf 137998104821772) (lf 13826089098) (lf 13826089098)) (lf 3490073) (lf 125352782102552)) (node (node (lf 6375596059) (lf 125352782102586) (lf 6375596059) (lf 6375596059)) (node (lf 14430036119) (lf 138004682096688) (lf 14430036119) (lf 14430036119)) (lf 3342687) (lf 85769960652828)) (node (node (lf 1369129474381414416) (lf 109959216463944) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 13208400242012121219110) (lf 7010429357724455305228) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 85771235967004) (lf 7896107278036934131756))) (node (node (node (lf 2483101701) (lf 8486529193584326639668) (lf 2483101701) (lf 2483101701)) (node (lf 13624713411) (lf 125351439925338) (lf 13624713411) (lf 13624713411)) (lf 2056429) (lf 85769020735512)) (node (node (lf 29139004465171) (lf 100064014827574) (lf 29139004465171) (lf 29139004465171)) (node (lf 6375989323) (lf 1130534358286712852) (lf 6375989323) (lf 6375989323)) (lf 3195179) (lf 810733700873879580)) (node (node (lf 12013887651) (lf 900825485704495168) (lf 12013887651) (lf 12013887651)) (node (lf 794701) (lf 76969035268104) (lf 794701) (lf 794701)) (lf 3309935) (lf 1008892086894460956)) (node (node (lf 1482805) (lf 109959619231816) (lf 1482805) (lf 1482805)) (node (lf 58830516477995) (lf 891794094777729044) (lf 58830516477995) (lf 58830516477995)) (lf 819754097556504628) (lf 94565114265644))) (node (node (node (lf 1188989885118226436) (lf 8265006136212335362102) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 15369543813) (lf 1080987064327864416) (lf 15369543813) (lf 15369543813)) (lf 3195139) (lf 131948912001048)) (node (node (lf 10256777044239291965458) (lf 1080973869248479290) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 6510190665) (lf 1130511268944838682) (lf 6510190665) (lf 6510190665)) (lf 3522871) (lf 85767947239452)) (node (node (lf 161635054829607) (lf 8855401031261475225664) (lf 161635054829607) (lf 161635054829607)) (node (lf 14967029966) (lf 999881586956746760) (lf 14967029966) (lf 14967029966)) (lf 3219847) (lf 819749694074175532)) (node (node (lf 12953510069) (lf 1035945568885194828) (lf 12953510069) (lf 12953510069)) (node (lf 69826438291535) (lf 891795194289455126) (lf 69826438291535) (lf 69826438291535)) (lf 100064887128118) (lf 7379517383576880857140))) (node (node (node (lf 774704907278172292) (lf 1035927976699068470) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4899512329) (lf 131949852033136) (lf 4899512329) (lf 4899512329)) (lf 3178765) (lf 109959619084312)) (node (node (lf 10470252682) (lf 123151745499194) (lf 10470252682) (lf 10470252682)) (node (lf 1728661) (lf 138001863180326) (lf 1728661) (lf 1728661)) (lf 3162439) (lf 7896107269240841109532)) (node (node (lf 24741897609229) (lf 1026926276210622528) (lf 24741897609229) (lf 24741897609229)) (node (lf 1035953273856082082) (lf 107756703318024) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 9060319256) (lf 94565114003500)) (node (node (lf 1564735) (lf 123153356161100) (lf 1564735) (lf 1564735)) (node (lf 811059) (lf 93461709930534) (lf 811059) (lf 811059)) (lf 123154362794060) (lf 864790089602433076)))) (node (node (node (node (lf 1335429) (lf 1080962874132234292) (lf 1335429) (lf 1335429)) (node (lf 17248559295) (lf 1035945569153761366) (lf 17248559295) (lf 17248559295)) (lf 7986798679) (lf 123154363039840)) (node (node (lf 1204243) (lf 8486529194683838267446) (lf 1204243) (lf 1204243)) (node (lf 630859) (lf 1130507969470382092) (lf 630859) (lf 630859)) (lf 3326235) (lf 8053932056)) (node (node (lf 15101075613) (lf 126452293746746) (lf 15101075613) (lf 15101075613)) (node (lf 1761481) (lf 1130525565012131902) (lf 1761481) (lf 1761481)) (lf 3424613) (lf 963856089278496796)) (node (node (lf 1369155863667154960) (lf 8412679177889687191624) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 16040911047) (lf 7305586270103599759372) (lf 16040911047) (lf 16040911047)) (lf 810742500255236140) (lf 900814490588217388))) (node (node (node (lf 4630618117) (lf 98964503085108) (lf 4630618117) (lf 4630618117)) (node (lf 14161600707) (lf 126450951569498) (lf 14161600707) (lf 14161600707)) (lf 1941693) (lf 94566053412888)) (node (node (lf 10537312403) (lf 105559156588602) (lf 10537312403) (lf 10537312403)) (node (lf 7449862223) (lf 1130496975025029142) (lf 7449862223) (lf 7449862223)) (lf 3178801) (lf 819740899189112860)) (node (node (lf 29140078338053) (lf 963875879145537600) (lf 29140078338053) (lf 29140078338053)) (node (lf 1826911) (lf 81366410756104) (lf 1826911) (lf 1826911)) (lf 3482023) (lf 1035913683316555804)) (node (node (lf 12148170901) (lf 1008916275747618888) (lf 12148170901) (lf 12148170901)) (node (lf 16175177957) (lf 7305766418486741418004) (lf 16175177957) (lf 16175177957)) (lf 1035926879402246196) (lf 8855446056262632734764))) (node (node (node (lf 1400971) (lf 8855301946572114755638) (lf 1400971) (lf 1400971)) (node (lf 56630687883331) (lf 125352782151780) (lf 56630687883331) (lf 56630687883331)) (lf 3293443) (lf 1035933474257109016)) (node (node (lf 117659959222406) (lf 6040420410) (lf 117659959222406) (lf 117659959222406)) (node (lf 7584096329) (lf 1130534358689366042) (lf 7584096329) (lf 7584096329)) (lf 3473723) (lf 1080949679992553500)) (node (node (lf 58827831877675) (lf 1026926274868363328) (lf 58827831877675) (lf 58827831877675)) (node (lf 2105569) (lf 2550431752) (lf 2105569) (lf 2105569)) (lf 3408255) (lf 8264961094718503436332)) (node (node (lf 12886393012) (lf 117656200593484) (lf 12886393012) (lf 12886393012)) (node (lf 131957436235950) (lf 8191246163922941165590) (lf 131957436235950) (lf 131957436235950)) (lf 9060565050) (lf 8486322028001467220020))) (node (node (node (lf 1187975) (lf 100064014467126) (lf 1187975) (lf 1187975)) (node (lf 1646791) (lf 137999044263944) (lf 1646791) (lf 1646791)) (lf 3162383) (lf 126450682920984)) (node (node (lf 15944730714125) (lf 131948912263226) (lf 15944730714125) (lf 15944730714125)) (node (lf 52232641470487) (lf 138004682096678) (lf 52232641470487) (lf 52232641470487)) (lf 3490121) (lf 8486403079600620503068)) (node (node (lf 129754989961386) (lf 1080969471202246720) (lf 129754989961386) (lf 129754989961386)) (node (lf 1603336999258325028) (lf 891817184522125320) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 123154362794008) (lf 7379562415175108132908)) (node (node (lf 35738356211743) (lf 126450951569484) (lf 35738356211743) (lf 35738356211743)) (node (lf 2023635) (lf 999907975236206630) (lf 2023635) (lf 2023635)) (lf 9060728908) (lf 8486367063997741006900)))) (node (node (node (node (lf 1204363) (lf 1008905279020679220) (lf 1204363) (lf 1204363)) (node (lf 4765294659) (lf 117656200757334) (lf 4765294659) (lf 4765294659)) (lf 16577781943) (lf 9329115242)) (node (node (lf 3422773267) (lf 1035927976967716918) (lf 3422773267) (lf 3422773267)) (node (lf 5167947789) (lf 1130488178797658132) (lf 5167947789) (lf 5167947789)) (lf 3309861) (lf 774704902915325980)) (node (node (lf 15033958556) (lf 131949449314362) (lf 15033958556) (lf 15033958556)) (node (lf 6376087627) (lf 1130525565549002822) (lf 6376087627) (lf 6376087627)) (lf 3424615) (lf 85769021243420)) (node (node (lf 3557187603) (lf 963880279473832008) (lf 3557187603) (lf 3557187603)) (node (lf 16175128777) (lf 7305604284502109274124) (lf 16175128777) (lf 16175128777)) (lf 94567328858156) (lf 1008900880974053420))) (node (node (node (lf 10000375941) (lf 1008906378532044854) (lf 10000375941) (lf 10000375941)) (node (lf 55530236715075) (lf 131948912394330) (lf 55530236715075) (lf 55530236715075)) (lf 1720444884563640382) (lf 98962086723608)) (node (node (lf 12147925125) (lf 105561169854522) (lf 12147925125) (lf 12147925125)) (node (lf 14966972615) (lf 1130514567211335702) (lf 14966972615) (lf 14966972615)) (lf 3375413) (lf 8412535038512355262492)) (node (node (lf 10773132750418740527108) (lf 1035933474257207360) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 69825364451415) (lf 891794094777597960) (lf 69825364451415) (lf 69825364451415)) (lf 3375481) (lf 1080949680932519964)) (node (node (lf 30239992635415) (lf 1035937872572366920) (lf 30239992635415) (lf 30239992635415)) (node (lf 1957999) (lf 7305604289999667413014) (lf 1957999) (lf 1957999)) (lf 98965107228724) (lf 1026915281496997932))) (node (node (node (lf 9887652997286160605188) (lf 8265042165009354391606) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 12027736550504854511682) (lf 1080990361923174502) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 3482023) (lf 105561572507672)) (node (node (lf 153933305790472) (lf 7114162234) (lf 153933305790472) (lf 153933305790472)) (node (lf 12396716463577138528272) (lf 138001460477988) (lf 12396716463577138528272) (lf 12396716463577138528272)) (lf 3408193) (lf 7896071240443822080028)) (node (node (lf 1342130966965346338) (lf 8412724209487914467392) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 6778806339) (lf 108856349065224) (lf 6778806339) (lf 6778806339)) (lf 85770966892568) (lf 819749698637578284)) (node (node (lf 1414164371814629402) (lf 7114276940) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1974385) (lf 765696602269892634) (lf 1974385) (lf 1974385)) (lf 963875882433953856) (lf 900818886352912436))) (node (node (node (lf 1695883) (lf 963870384271835190) (lf 1695883) (lf 1695883)) (node (lf 50032947060803) (lf 16844718088) (lf 50032947060803) (lf 50032947060803)) (lf 3293455) (lf 8456339480)) (node (node (lf 12684861595) (lf 123152416636986) (lf 12684861595) (lf 12684861595)) (node (lf 65427317907479) (lf 1130512369530224682) (lf 65427317907479) (lf 65427317907479)) (lf 3342667) (lf 900805695837372444)) (node (node (lf 129754989961356) (lf 105561572966464) (lf 129754989961356) (lf 129754989961356)) (node (lf 1892455) (lf 909834881834975240) (lf 1892455) (lf 1892455)) (lf 9060679704) (lf 8265006130714777223212)) (node (node (lf 69823216705591) (lf 131948912394316) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056371) (lf 891817184522125360) (lf 2056371) (lf 2056371)) (lf 117656804851798) (lf 900818886621462580))))) (node (node (node (node (node (lf 286739) (lf 900818889976905780) (lf 286739) (lf 286739)) (node (lf 12819284142) (lf 1080981565830021206) (lf 12819284142) (lf 12819284142)) (node (lf 8523817079) (lf 8191246185913173721150) (lf 8523817079) (lf 8523817079)) (lf 9329115226)) (node (node (lf 1140957193) (lf 100064014581814) (lf 1140957193) (lf 1140957193)) (node (lf 12175328513094859710530) (lf 138003608223752) (lf 12175328513094859710530) (lf 12175328513094859710530)) (lf 3227927) (lf 1035953265466703896)) (node (node (lf 846763051944411276) (lf 125351439925306) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14967038163) (lf 138001997414448) (lf 14967038163) (lf 14967038163)) (lf 3162463) (lf 1035913683047907356)) (node (node (lf 62126769446957) (lf 1035937872303718472) (lf 62126769446957) (lf 62126769446957)) (node (lf 61029808136231) (lf 999910174259494920) (lf 61029808136231) (lf 61029808136231)) (lf 85770967285788) (lf 864785694508711980))) (node (node (node (lf 1089541) (lf 8486511179185817124916) (lf 1089541) (lf 1089541)) (node (lf 5570617411) (lf 1080987063388209242) (lf 5570617411) (lf 5570617411)) (lf 25233924214) (lf 85767007469592)) (node (node (lf 12013756563) (lf 100064014712886) (lf 12013756563) (lf 12013756563)) (node (lf 778319) (lf 1130512368053829652) (lf 778319) (lf 778319)) (lf 3309863) (lf 8855211860285916020764)) (node (node (lf 2886000675) (lf 900825484630753344) (lf 2886000675) (lf 2886000675)) (node (lf 794715) (lf 675616911396012040) (lf 794715) (lf 794715)) (lf 3457387) (lf 1008892085552283676)) (node (node (lf 12282388643) (lf 109958277054536) (lf 12282388643) (lf 12282388643)) (node (lf 1974473) (lf 7305793435686459179020) (lf 1974473) (lf 1974473)) (lf 94567060668460) (lf 8412679162496524402732))) (node (node (node (lf 40133852274697) (lf 7379562420672666271798) (lf 40133852274697) (lf 40133852274697)) (node (lf 13490495683) (lf 8456699994) (lf 13490495683) (lf 13490495683)) (lf 141303352131776) (lf 117653516009496)) (node (node (lf 47832447000599) (lf 1008916274136809530) (lf 47832447000599) (lf 47832447000599)) (node (lf 7583948877) (lf 1130496975293464602) (lf 7583948877) (lf 7583948877)) (lf 3359031) (lf 819740902544556060)) (node (node (lf 56628540137507) (lf 8412679173491640680512) (lf 56628540137507) (lf 56628540137507)) (node (lf 15034212566) (lf 855766396733407240) (lf 15034212566) (lf 15034212566)) (lf 3506553) (lf 8486313016404165951532)) (node (node (lf 11437512780695877238806) (lf 117653784674380) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69826438324327) (lf 999881586956877846) (lf 69826438324327) (lf 69826438324327)) (lf 1008906381149601846) (lf 94566456573996))) (node (node (node (lf 702640716170477700) (lf 100061598548022) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4899528773) (lf 131949449314410) (lf 4899528773) (lf 4899528773)) (lf 3211529) (lf 109958276907032)) (node (node (lf 10404224882845128286226) (lf 1026938369496236090) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 5839151123) (lf 138000118136870) (lf 5839151123) (lf 5839151123)) (lf 3178821) (lf 8855301932278463594524)) (node (node (lf 1417261) (lf 8486529200181396406336) (lf 1417261) (lf 1417261)) (node (lf 15369789603) (lf 882798990016725000) (lf 15369789603) (lf 15369789603)) (lf 100064886702104) (lf 94564040261676)) (node (node (lf 12685058221) (lf 1035951066443415628) (lf 12685058221) (lf 12685058221)) (node (lf 140753663541484) (lf 891817184522125348) (lf 140753663541484) (lf 140753663541484)) (lf 109960223457352) (lf 1035926877187293236)))) (node (node (node (node (lf 1106053) (lf 1026919677798481972) (lf 1106053) (lf 1106053)) (node (lf 21475369008) (lf 8486529212276024311894) (lf 21475369008) (lf 21475369008)) (lf 8523800679) (lf 1080987064931844192)) (node (node (lf 139273) (lf 8855446061760190873654) (lf 139273) (lf 139273)) (node (lf 13624688778) (lf 137998104838156) (lf 13624688778) (lf 13624688778)) (lf 3195163) (lf 126450951569432)) (node (node (lf 4228112407) (lf 126450951569466) (lf 4228112407) (lf 4228112407)) (node (lf 122609976533143) (lf 1130511271360757822) (lf 122609976533143) (lf 122609976533143)) (lf 3514795) (lf 85770363306012)) (node (node (lf 1369155863667154988) (lf 109959619117128) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 13208400238163494748198) (lf 675616912335618060) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 85771236081692) (lf 900814489514475564))) (node (node (node (lf 4630585349) (lf 1026919679543509044) (lf 4630585349) (lf 4630585349)) (node (lf 14161584323) (lf 1080989262411497562) (lf 14161584323) (lf 14161584323)) (lf 2056381) (lf 810742494416699416)) (node (node (lf 29139004497941) (lf 900825483422728250) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449731147) (lf 1130488178931875862) (lf 7449731147) (lf 7449731147)) (lf 3244331) (lf 8264952078723155656732)) (node (node (lf 15235113123) (lf 8855337980866691924032) (lf 15235113123) (lf 15235113123)) (node (lf 794653) (lf 882782497342062600) (lf 794653) (lf 794653)) (lf 3342703) (lf 8486529180390187106332)) (node (node (lf 29140480991253) (lf 8412724213885960978504) (lf 29140480991253) (lf 29140480991253)) (node (lf 1630363545429098570) (lf 891794094777745428) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 98965375107124) (lf 1080958476085837868))) (node (node (node (lf 1188989885655154697) (lf 8412580088802280210486) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 1026930679425286276) (lf 8855473108646722584676) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 3219847) (lf 8053538840)) (node (node (lf 100065692762246) (lf 109959216431162) (lf 100065692762246) (lf 100065692762246)) (node (lf 7583932489) (lf 1130512368456482842) (lf 7583932489) (lf 7583932489)) (lf 3359035) (lf 1008892084880883740)) (node (node (lf 1324114369164140578) (lf 963875881427320896) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 1843297) (lf 882790193923571720) (lf 1843297) (lf 1843297)) (lf 3416479) (lf 7084369473998944649260)) (node (node (lf 1499317) (lf 117654858416204) (lf 1499317) (lf 1499317)) (node (lf 13503521126143666995278) (lf 7305766419586253045782) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 1080963975187660854) (lf 819754093328646196))) (node (node (node (lf 253969) (lf 100062672289846) (lf 253969) (lf 253969)) (node (lf 1477220814650114056) (lf 137998104625160) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 3195149) (lf 6040420376)) (node (node (lf 85772310036618) (lf 125351037190202) (lf 85772310036618) (lf 85772310036618)) (node (lf 1613973) (lf 138001997414438) (lf 1613973) (lf 1613973)) (lf 3227975) (lf 900805693421453340)) (node (node (lf 26941055082509) (lf 1026926276613275712) (lf 26941055082509) (lf 26941055082509)) (node (lf 1876069) (lf 108856349163528) (lf 1876069) (lf 1876069)) (lf 117656804573208) (lf 1080958476085575724)) (node (node (lf 35738356244535) (lf 123153758814284) (lf 35738356244535) (lf 35738356244535)) (node (lf 679987) (lf 891817184522125350) (lf 679987) (lf 679987)) (lf 125353654517836) (lf 7896071253637961613364)))) (node (node (node (node (lf 1204359) (lf 98964502839348) (lf 1204359) (lf 1204359)) (node (lf 1581245) (lf 8855473100950141190230) (lf 1581245) (lf 1581245)) (lf 7986798647) (lf 125353386246244)) (node (node (lf 1543675923) (lf 1026920777712959542) (lf 1543675923) (lf 1543675923)) (node (lf 5167996941) (lf 1130525561656688652) (lf 5167996941) (lf 5167996941)) (lf 3178789) (lf 131949449314328)) (node (node (lf 15101075601) (lf 131948912394298) (lf 15101075601) (lf 15101075601)) (node (lf 1843401) (lf 1130534361105285182) (lf 1843401) (lf 1843401)) (lf 3457381) (lf 963856090620674076)) (node (node (lf 1466419) (lf 8486466154184659615816) (lf 1466419) (lf 1466419)) (node (lf 16577781959) (lf 693631310845132812) (lf 16577781959) (lf 16577781959)) (lf 819749699509993516) (lf 900814491527741484))) (node (node (node (lf 2483200005) (lf 900819985864540214) (lf 2483200005) (lf 2483200005)) (node (lf 15235342531) (lf 1080990361923141722) (lf 15235342531) (lf 15235342531)) (lf 140754267504828) (lf 94566456066072)) (node (node (lf 12147925139) (lf 1008911876090232890) (lf 12147925139) (lf 12147925139)) (node (lf 13893198023) (lf 137998776008726) (lf 13893198023) (lf 13893198023)) (lf 3211569) (lf 7896026204447548293148)) (node (node (lf 55528894341157) (lf 105559156686912) (lf 55528894341157) (lf 55528894341157)) (node (lf 53332690034775) (lf 81367081844744) (lf 53332690034775) (lf 53332690034775)) (lf 3359091) (lf 1080949679992946716)) (node (node (lf 12685058197) (lf 1008916276150272072) (lf 12685058197) (lf 12685058197)) (node (lf 16175177901) (lf 7305793440084505690132) (lf 16175177901) (lf 16175177901)) (lf 98965107064884) (lf 1008900882987483180))) (node (node (node (lf 1663115) (lf 864791192066850870) (lf 1663115) (lf 1663115)) (node (lf 12027664488512367419458) (lf 1080989262948466788) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 3318163) (lf 105560230330392)) (node (node (lf 13745439023113) (lf 123151745384506) (lf 13745439023113) (lf 13745439023113)) (node (lf 6510157841) (lf 16844636196) (lf 6510157841) (lf 6510157841)) (lf 3522875) (lf 85769960505372)) (node (node (lf 1342104577746755618) (lf 105560230543424) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 1859683) (lf 93461307228168) (lf 1859683) (lf 1859683)) (lf 3441023) (lf 8412535047308448284716)) (node (node (lf 34638576115755) (lf 123151745499212) (lf 34638576115755) (lf 34638576115755)) (node (lf 131957436039342) (lf 765696601867190298) (lf 131957436039342) (lf 131957436039342)) (lf 9329000506) (lf 819754095341912116))) (node (node (node (lf 1433745) (lf 8412679167994082541622) (lf 1433745) (lf 1433745)) (node (lf 1646789) (lf 16844619784) (lf 1646789) (lf 1646789)) (lf 3211535) (lf 7114162200)) (node (node (lf 1946378261) (lf 8053801018) (lf 1946378261) (lf 1946378261)) (node (lf 47834326425623) (lf 138000118186026) (lf 47834326425623) (lf 47834326425623)) (lf 3162443) (lf 900805694495195164)) (node (node (lf 129753983303820) (lf 105561170198592) (lf 129753983303820) (lf 129753983303820)) (node (lf 195719848296484) (lf 999903577189629960) (lf 195719848296484) (lf 195719848296484)) (lf 126452897726488) (lf 864785691555921964)) (node (node (lf 69823350956087) (lf 1080990361923141708) (lf 69823350956087) (lf 69823350956087)) (node (lf 2023603) (lf 855777391849898026) (lf 2023603) (lf 2023603)) (lf 117656804606038) (lf 864790091615698996)))) (node (node (node (node (lf 1335443) (lf 1026919677798596660) (lf 1335443) (lf 1335443)) (node (lf 5033730115) (lf 1080981566367072342) (lf 5033730115) (lf 5033730115)) (lf 16577650871) (lf 9060728938)) (node (node (lf 5570256915) (lf 1035927977907241014) (lf 5570256915) (lf 5570256915)) (node (lf 630797) (lf 137998641709076) (lf 630797) (lf 630797)) (lf 3162407) (lf 7895981168451274506268)) (node (node (lf 15033958544) (lf 131949851967546) (lf 15033958544) (lf 15033958544)) (node (lf 6376087579) (lf 1130534361642156102) (lf 6376087579) (lf 6376087579)) (lf 3457383) (lf 1080949679992815644)) (node (node (lf 3959873587) (lf 963880279876485192) (lf 3959873587) (lf 3959873587)) (node (lf 1974503) (lf 765688905285812236) (lf 1974503) (lf 1974503)) (lf 1008900883859898412) (lf 1035922479140929580))) (node (node (node (lf 13221601413) (lf 1026920777309962294) (lf 13221601413) (lf 13221601413)) (node (lf 55530505150531) (lf 8053932122) (lf 55530505150531) (lf 55530505150531)) (lf 1720444884563509310) (lf 900819985864507416)) (node (node (lf 810733704834072708) (lf 105561572507706) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16040714439) (lf 1130525562327777302) (lf 16040714439) (lf 16040714439)) (lf 3391797) (lf 8486322014807327686684)) (node (node (lf 10773348927599370608674) (lf 105560230428736) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 69825364418639) (lf 999880487445102600) (lf 69825364418639) (lf 69825364418639)) (lf 3408249) (lf 85770363666460)) (node (node (lf 34638307581975) (lf 8855473093253559795784) (lf 34638307581975) (lf 34638307581975)) (node (lf 62129856929895) (lf 765694402843934742) (lf 62129856929895) (lf 62129856929895)) (lf 100064886734902) (lf 1035922479409578028))) (node (node (node (lf 9887797112474236461060) (lf 8412616117599299239990) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 127008023044291) (lf 126451891126374) (lf 127008023044291) (lf 127008023044291)) (lf 3514795) (lf 109956263641112)) (node (node (lf 153933305774088) (lf 131948912148538) (lf 153933305774088) (lf 153933305774088)) (node (lf 12396716473472877395984) (lf 138001997414436) (lf 12396716473472877395984) (lf 12396716473472877395984)) (lf 3440961) (lf 8265006121918684200988)) (node (node (lf 783720904639398026) (lf 8486511185782886891584) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7181492323) (lf 107756703236104) (lf 7181492323) (lf 7181492323)) (lf 94567060045848) (lf 864785690750566444)) (node (node (lf 1414164371814563866) (lf 131948912263244) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 7584210993) (lf 7010528444612839030810) (lf 7584210993) (lf 7584210993)) (lf 105562445267008) (lf 98961147248692))) (node (node (node (lf 1433735) (lf 1008906378532306998) (lf 1433735) (lf 1433735)) (node (lf 58829979623499) (lf 138001460477960) (lf 58829979623499) (lf 58829979623499)) (lf 3326223) (lf 123151745499160)) (node (node (lf 86322065875085) (lf 1080987063388209210) (lf 86322065875085) (lf 86322065875085)) (node (lf 12618104422856248672326) (lf 1130514568553513002) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3178833) (lf 963856087936237596)) (node (node (lf 12819226795) (lf 963880277192048712) (lf 12819226795) (lf 12819226795)) (node (lf 61029808365639) (lf 999906875724562440) (lf 61029808365639) (lf 61029808365639)) (lf 774704907143184412) (lf 8412580083304722071596)) (node (node (lf 69823216705567) (lf 8053932108) (lf 69823216705567) (lf 69823216705567)) (node (lf 1859795) (lf 1071961172301299760) (lf 1859795) (lf 1859795)) (lf 117656804900950) (lf 900818887560986676))))))
set_option maxRecDepth 524288 in
private def p19204 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6ec1018209032a0f0c1df8a4080f70e1c57e823315fe0abc216842b00160a241df83c707ce2912035cc6500de0a1c48a8233199e334c6638ae716022b1c57f82b50122333c580810d00d601c463184790412114c10184a303760532035cccf16020c940868cd102ce11dc23c844f08a6123c27c84a3029a052c0dd8007001614cc10380e9050a01ec079805b00d62a4266bc127196233560ac84a10a9a12b2669c06f050e24541ef8cd2993f327c2514cd3999e319466982af07560f3c2948453094633546588af299ab335c1cf8cd51469335e51e8cd599620c945624cd3999e08cc6328ad115e22c8465882b5021a128c229847919a302440384ccf857a32ca666c3c1147532fe02b828c922b0a1c048891518ca0a1c65f806e999311d42a5846c922b331c53d891515f9325e01f8068922b09ac66444f3922a0f04487447f855e0acc58d445989e601c422c847e88af127c253844b08ae11942788c969993331c1f983f9073231940378cc9050d332e23c8070999310b421583e71989331e0bf81c98392081a662c091158e2bf453d82b307be28dc48880e5198701c423a84790896114c23284ef192f325c0264cc18a7613ba65fc3f307f20e64216842b07ce297615483df14ba28dc4888155032212d42258475093e01c465880e5158932ee0a58cb582420592658c12702950a1e143808f14f9324e0b3806898cf040408c4287850e0144574806f19122bdc60b807f010632c46498c669963049c6588c65159232ec0a5837d070e2c1c1198cb5161201c41d58477089e13e46598b0b064a290414483c3043628f465ec3a704c532ee6328ac91962128c229847900e204346348b0a9973007c0b24c67996201c423c84530946319c65bc14918d6048457b817f02c9319e0dd8c66992731fc6494cb598ca2b240868b0b19670c3c1a6428798ce0a1c0374cb1855e0acc638cb0904662c1a143cae918e231bc57b812703760524251845308f22a4c04582a900e232c46328ac9021a2c2c15484a1089e13e463482b9057a2c2458383ab052e08941434cb1956e07440888205161601dc657c353023d32b61198b1c9957025404d8c57158d32a6567823315a1329e02480010191326e04882a91935064e0c98070994b01740c6846f1947153425b4c9d993a01c2650c487193f14ec23c4c9d88f630a661480c8993701c41ef819388fa064c25dc45709753266084810d157d325e0028258992b01440344747878e1d1a649cac902122ada648cac702122ad2241c54b0905323e024807118bf317c2324c8d8a561242037c06f191710bc2168175191305fc60b4c8780e2318c23c820908a6080c25181bb0291321663582090376080a641c05100cd116e22d849e990304240644c7f81f6306a63ec18d185a052263dc54b093d31e62a6848e98e310bc216817c98bb152c2764c598a9a11da60dc05301d9305e109820480df31bc581806f161a05a457247b3891214ac25247a581920124231c48308b7152c232406f98ba080c0e4845b0f6631740378c6f160607b45608c5908221ec421e8c171825116e62e8203039231bc58187a504061f1c3b9806f08b6118c5608c59039e0b8c3e5874b0816304c0cd8c1b0a7a154c29b4c6f80aa31ba3d2cc5d18e201bc56087a5164a3174102808302fe0d3458182f318b331e404a809b18b13176037820918ba2c32613c057184d1e96560806f18b60cf43d2832515aa014c0788c6f012a2c0c63c820900a603b40378b0d18c6022407d8a9898f3080c0dd80cd15ea31de24581270292115c25347a586720cf419a83fb07e62c8c02b823306221e9418f8ad501da03c40108291010604541024c758aaa148e2a7852298e7129c038845708f931c60e4820298df05fc0b0406f80de2b540848ac118db0724633c213040501be037805301da03e407980fb155a2a64018805d08de113c25b806f18ce0814104818d161931960298c6498d7049c0a44c6780f6020c6338b2518d30d4c1a44c67822204345608ad518cb02940784c63831a318603884b518bf152c23a4c5d8122063425a844b08ea01c415182a50f2d316e15882ad0f2f2c7c1198b228a6701dc103445b874a116a22ec45d0a65116e62d87cb0f8a07b43cb8a8907361f041af840f087a155c22d851d04d60e2a62dc1ed1832316c1d187c898b707b460c83a50f320b3c3d14c5995aa315e02980f09833101c60c446383da1ef43dd8407087a1544231853d18821ef2266c1830409118623084cc98ab30fc629cc470aa131462048422989f101c21f4c37986e133a626c19b1897109c0d98c498a7e12fe2a784be988f118c29e8426988b105412982fe988702a40d94c41880e109a26dc46309b530fe209843e987b118c26d820c9877136c263c553098d30e60cc81b2891b031c0e2445f88be123261bc5530a7930d622d84c9038914062a985008983150c2604c33883230c606383008a63062c10744e7848a0034273854b08910ade2a885530a6108ce02b82b704660a42617c0a1017d30b624f854b096930ae0f18436985314ac2444c2785720a42283c54b0a0d3096276854b09fd308e5428325150d30860f58436983f10941b98c1d8a7e144e2a7851298370d6c1f84c19884a10f460bc53d182b154c2a84c138816109a608c40d084d0fa621383e90361303e0cf81ef03b5) (ReplayFast.packedGroup 6 0x31fc2294c49989206c2663c16915b9075e56481d70bae059c6638077158605a40b78ac71516058c00a806899a706541ee83d2998f075c2eb816702c22b1c0b48ac28faf0f741ea44bd88220cec21f41df899a01aa0ebcadf03ae2c143eb81d71596059c6488af903be133c2a984bd02d2334c452c19b03611f5e0eb88a503761f5c0b38c9115f22b740b68c7f152932460298c90914b06ec0eb8acb0faf32ac10341d782ce075c3eb81bb03fa188430f88a5158e058c00f8ac5037e033c55748a58c42059c63288a51923058c00f8c56914b2ad40df8ae68faf077c26785530a7a1f5c0f988a48faf075c0f68ce118ca1f5a56dc12102c5229645281d112f231044bb48a5914e310445241df83be07b40eb81e1033e066c3eb8c6519c207cc66387f7039e214a3ebc167158e01540b18161002a01dc5618ac902de01a454541d783ae2b0c0b48ac883af075c0fe81ef0fae25e2525c15118fe114c549816d15b51f5e520805301da04541938a4a898b131427285491821075e63281d703da33840f987d69913101c62647d78fae073c0e988528faf31946708ce30fae22942038c8902d205b46484ce387fa0fcc0e54ce187fa0fcc0e588a683bf07740ef819f0336334e6698adf14fd334e6698acb00a6319455c80f118fe028c54a8aa5010e035c66e804908ca152c24f8c6b15d503fe02980fe99bb014c014802b152a2a9407fc0a301fe03ba669ccab040a331e0e881d30fad32ae0c1806a992331fc5494c8b833e07f40ee45518aa615446274c478336077462384ce990f2b1c1d58ad09847308c53a4c85872a0f6a143c2b1055a0a1a614c0a318ad2b7e0358183182d2b661ed839f07ad064e1ea83db07ba0a840c944a5985211ec2528071079a053a319c07118b212b2229c4530c662a42546c05502fe05840b281670242321a527c071137f327c63547c58a76128a3a4cab5154229ec294c0d7019111a6046808914dd114e0b7816b15b1113e542823315050e061d58af0850f2bc41198aee831f01c465080cc80d701bc143806b031e0e045788ab30122015c1198aef0566084c10181bb182e020c148802118ae2b14084809b00e211e42298487019a112e17982fb069a2bca1c2c07108ea112c1ef84b503290e060c7806b00de0a1c1c08233157a2b845428123005a0e1404682a907be064425a84b90896114c23a849f08d2052402480c300e10e160b3816918de2bfa1c0c06b00de0a1c216842b07f20fcc1cc838507022b7c53b809105660e1c1f383df04d626fc22b83a5029605345278a610256070460f438180de0a1c0c78123089e2a1403d847f163602341c0444f80ae305c041828c870b2ac45398abb0246023415983870703052c1358456831f084c1c2818f0f8a049c03783ab055e0a1c10181bb18d61284251844f08a612b4294815902d206140c4897712f225d41e7840707460e0460f8968870b01bc3e283ab0e92063c1578287070a0424642816902d62b0c63f8a8c990b049c0ac84ab095a112c22784b5094232140c64385824e321c038816908ea11e42258453096a128c6588c6b070a06ec0de82030412074c0ca83c3106a29ac644c1b1189b312421247c580de0a1c03582af031e1d246458c4d0f8a31bc6558c17042601dc0418203037604640798c8918fe2a440b78ad899133244563807108ee11e42278453091e121c07480cd064a0bcc1a68b00989b31bc0468a7a8f8b31bc62687c519213136643812315b11f166378c5701462a8460d80f3042631fc1018a91037600c402e846d08de112c227849f096e05340c883bf07861f1a3a4c18f00de01ac143874919122ad23a4c42f085a05441d5812714e62ac40ba808d02d2335c0ac87c7078612b465181908c6705a45464533805601220c7c06f050e01ac6448ae707562acc217842d0426080c0e78a7902ea2b5c0b487c70f8a1db43198749080e035c626406b998e01aa03dcaf1070e2c6a035c06b18ca01bc143842d085601ec2998915031e2bc41198aef0566024466983bf078e0f9c66e4cdf8a9a11ba66eca45123e05540728c6198c20642669c287012201bc1ef828719ba064425a844b19a533760b48ad6831f01bc632806b0a6624540c7807a99b705a4570418f80de049c1438cdb031e01bc1e483bf078e0a1c216842b07ce291448f809101ca321a66dc06f050e10b421583e701220aa41ef8cdb078e055448f4cdb824e28f448b8cdd01ca112c03884b508f2065422982090946080c0dd8c6a922b2b14568838704662b3a299c07b18ca01ac143806f085a10ac1d58533158a0e1c5678ccf15a60f7c1f38a3d14d20cf41868a1a831f056425584ad0896113c25a84a118d606ec101820907be063a299c06f00f601ac14381ed122a0eac2998af3199e2bbc1bf83ab064610bc2168cdb02d205d43d64cd3895605640928ad6922b01bc03d83ab00d60a1c0f68381122a334c0b4832319b5337623a84ab00e203940ae4cdb94820f0c51e83a3147e28b41b98c4f19b330542884cd3824e0eac217842d02b212ac256844b089e12d42508c6b0376080c104818f078605d43e3491580d601bc03d83ab0a6710b4215832514820f0c1f38a3c80f73194035806f050e2b9c563838715fa08cc667809115fe2c04157810d064a01c423a847708f2112c2278453096a13e4251807b0292)) (q (ReplayFast.packedGroup 6 0x10b41f3815d162e2bb415c82bd054203841fc83f3073229741d5834700e2039456b891b0786245a52ecb0900f629721a3c4790a7613bc23a854b09fe09ac1128cf704ae0e1c1798ae9068e0f7c6544aed893e0b04215842d07ce09ac0ae8b1705720af4150808300fa03841fc83f3073209ec0b081670502039456b891f870e247c5744ad789e62442140cad716120f7c630427b95ee2b9c1c38cc482bb023c24f828d093e0574150834d054a09ec1848b1a84f72bb40ae81d904f60a0446e415d893e05741918d011635339e673834d06122c7a636c10b18d9339e15e82c1163d336e002804c99530d3c16f415d82ba0944576810b06462bc4547c07b19510576576810b00e211dc2a684ad03b205745788b09024e336c0ab415d95da042c03884790a7613bc23b854d095a123c23a854b09fe076424f828304d62a3c12b827f05e605741a6812705822bd2547c26b04ae2a3c16d4aed893e2bb4146c05705720a32576c49f19322bb4680847e95db33e4085849f19fa2bb463783231636333c15e8ce7157931be6808aee95db0154085807108f214ec25184ef04a22b5c578807b02960534090800b037606fc0b2825d157a01fc17980d495af01c423c853b09de08946818ad701060d341798c6e95af015423b854d089a11d42a5846502ca048456b802d001a013404c826915d9340e112805500e211e429d84ef070e0974179834d010605940908c5a9a030af467fc309069933f6085807108f214ec2778aff15ce33f457e8ccf057a339c55a4cfd870e33da67cc49f19322c8c1518af5021601c423a854b08ca2b9458f8ccf057a2b04673c34d013606fc179818e95cb09ac026802d15c93266160834d19320c24661c2a505462c6a64cc2c1021601c423c853b09de128c64c8cc315fa32ec0c08a1c99870b041a682f30216333c6428ae718da2ad2642c181190932ee5778afd00aa060465d4c9985820d341798ae1044a31be135825698db026c0df818e893f339c18f8cf904662c7424f808f18de2c546618c6d1931330e5928af30566049c1c38c5a98df023c08581d9164a31bc1198b1d05662c2c661891f885610b41ef83e7123e0f1c48b449f99ce0c7c5928cf904662c741598b0115e60e1c047849f162a042c637823319862c72637c23304d62c7224fc05502fe31bc5798165040e08140b38121037608240a4849f0a9612d40c68b0a99f7015c67d8cf499db33b41484cfb84360a3a58bc06f162d339e6738cf9863e0c8c5904cf78546089467ac26b04b133ce635849f08ae33be2a5837d096a33bc1ea4c9782ce325a571cce315c52a4e0468087152533c627f82dc99df0f740ca4ced80360212675c0550302059401182bb052133a61be8c5a95c3023c5704ce780ae0aec1464ae184d62b84671c071005a338a672cb2505f62b02664cab9157a0a0c6644ce388ea152c670c4650099335606b80ca990f02c46438ad499930eac144428383b2002400580eb0506057265ac2fb031d11fe23f8b1f05562c8a656c47500e132a60938c5a994f0ab41588ca8993f0e545834c9b995a2c8262fc3ab11e509d613a826298b731cc0a54c2d829a30b40ca4c598a9e14e629c83f08c3f187c4adc1ef03ee23e2425c84b12b607f445a4c3d88f601c2576caed05de2a7a54ec30916212a3e179834f068d292e0168048943b0df41ed48a7805200ac54780ff153d1e9641a850b094e052400380030f4920d6235848b194d1fa615a8c5a8c43327c0a6461f910e07cc41d45d7960a06fc55b45d5801a01c462c844c8b4b055c28584b28a832b540ec8b0289d314ec27444d1999201c2267c47700e112e657b81d9160912c60f9820a89571554229c54f09a109f629584b083f705e426f404b80e2317c02541d7987a133a0bcc5430a81056e5658c65157103b60cd81b28163075c56f80b102f2056c58280f101da31fc00f80a301e62a54552808900620174237846d0a9a152c25b84ab03f605940c0819107be2c5a0fdcaf902b2049c575415b98ca10bc2168ce302b631fc0be40b195be2b2c13e80b10412292c229891a8163075c56f8acb04fa056c217842d02ea2b7c565827d01622b240eb818115aa16942ea88a703f6326a13ec0b100ee2b7c56581d703762b140e881cf04fa05440c08ad51592047c2d284b912f217560ff8c9a8b4b2b54564842b085a0f9c1ef8916897307cc41a8a6b0336078426785530a7a304c1898a1c84fb2b1c0938cd518d502c60588ac482b733843b640b183ae05e4058820903a2056a0bcc42f085a015402881790b49056e56481d702b632d424f854b096a02440c6415b84fa2b7c56581d7085e10b40fe81bf0f8e187c0ad427d95be2b2c0eb842f085a1db42ea8841037e056e55780cf003e05940ba40b1958a2b7c56581d7085e10b425c891b11e61db42eb88bb03ee210465a84a70946073c285853b0fd2192c22a84af02b62b1c0b28023024205f4049811902022a7414788dd016202ac568827d001912e656f8ac515922b2c0eb8091149606ec25c81f303e2188465a84a7093e142c2a5847d096a06441ee807105420f5c1548ad48973177c0c684b90a76128c65acc6b029232d45634ce18f8e07f43ac4a4b949607bc0fe89789497229c0f9885289b7082c26d84ce88a707dc42041d783ae114c0b38c9114962bda229c1671922) (ReplayFast.packedGroup 6 0xa220aec07b085610b403783e7000a039404e82bd162a0394002806f085610b41f3807b013a08cc041807d02ba2c5c58983df147a31841d5816702c22be20aec0e5000a01bc215842d07ce027415e808300fa08140b281610242059c12d8af502ba2bca12dc07108f214ec25180e518c6256c0a4420580e211dc2a684f9095a123c23a854b08ca10ac216806f07ce001407280e118be05743cb8b030a820a0c14088f5059e0a120aec3df0872291204ec3f907e62c7c1cc839c80f710ac216806f07ce00140728b05160e2c3410282331612027467f8b0b087201ec085807108fa142c296847b0a56142423b854d09f211d42a5846501ca10e41a283d105aa0b4c54e409d80aa2ba408580e501060af40b28b0b024210e462d807b94820efc522406f800a01bc03d828b0306081c0dd82c1057e2bbc58e810d151a01c44df8afc80f72c1c15f828a80df0014037807b013a042c0848b15162203ae6598ab8813b0014037807b013a2c445758c8515f2049c67483d307ba331c630409d800a0ef4072807108ee1534247815d03b223cc47c80eb000e027c04e825b11e20d7c207838b18b2146a12dc39519d22bba0aec00500de01c423c853b094601ec0ae8afd068e01141ca826504da098c1158afa82bb060464283db06fa32ea03dc0e500fa020c16082bf162a2bbc588807108ea11e42a5853b096a128c03d837d07aa0f74630819502ce187c0b081bb18d62bf203dcaef196232ea037c3bd01ca2c14583810b04660afc6428b0915ee12e4574812711e623e46748071075a23c423b840f0a9a0e2c247851b01d6153c04f809d0a71001607283f907e610ac2168251000a0f9c03d806f07320e7413d8ae9070e333451a407b885610b400283e700f6094407283f907e60e640ae807102162c5c1ce8b0482bb09441f983f9073210ac21683e704d611d423c854b0a76119427784a304b60bcc1a6815d073a339402182f8873b0f7c13d42f985e62bd4672804d000605240dd80d482bb09441f983f907322c145748b0d1616013e21c83871475001603d826b01ca0ef400281ed03060f5c1ed839d135a30644d5400580f600140858b15069a0d24179834f09d9001603d826b02ba01c423a847708f2152c2a6853b08ca123c27784a305020764575891f18d60134027837d037600141ed825700fe0bcc06380d51571057617c807b04d601c41a38ceb030228740ae434780e211e429d84a308ee153424784750a9612d423280e515ce2be448f804d06fa000400183d301d605241ee81ef03290be65828af719d6060464c82f916150a2658983ab14790a060728c2c840b12e458688f311f20f0447a41c996160bec55b407b84d6094407283f907e610ac21681c907ce0e6403d810b162e09ec1ef8205160909ee5228a3d078e28da102cae915ba0e1c22b407b839201ac0e4820502a201c412883f307f20e64215842d07ce09ac140827b15e62bac57a82b903b20d1c03d8ad685030544072827b15d6326c57a427b80e211dc2a6848f08ea152c23280e501c2247c026838700022c5c2a080ea840b020c03e80e104d60724102816102ca059c011825100e211d42a58465051e0b0c1408ae4840b09441f983f9073210ac21683e704f62c0a0e4c08304d60b040e4810d162a2bcc5858205040e08240dd828919e62c02144c08300fa05940b0812102ce31f20e4c2c10106127c10381bb03922bcc03889bf0a4107265708083093e081c0dd820504120aec135807108f214ec27784a303920a246358af0851301c423c853b09de11dc2a684f908ea152c27f826b01ca089467b828904ae0df417983d503260f740aa82df069e23920e4c0831612089412b82fb03922ada570c521093d1f5e1be87d68a43020c03e826b040a0824290816102ce01c423c853b0946318c56ec083040e06ec03e8cb715d1148657b8ae700e2247c6778474893f0b041358ae30576020c1358b0f05f2338c56e42f9877a09ac0728ae100e2089423a847702ba127c2a5854d06fa0be427f84f907aa0a241ee835f05be0ec419d85210aa614f42118a46961f0aec03c808300fa09ac038847502ba152c1be84ff07aa0f7416f82dd184a2c4c58282970526318454a8c97161d326e0ec843911f12bb60388aed08ed317e58e8b01164a08cc0ec8c5f1641239647c88ed06762392616c0eb0002013258ac10b021a2c52612c0e5093e076419d88f882bb11e429d84ef19ee33d40ae8b128c4318840384aed8a9a13e212dc26b04b52a7666d828494bb0a9c1518c9a81a30c34068491f80e211d42a58465009a000c62d44f1852e018212dc25104ae096c10d8225195201ec591449f88f214ec277825702bb042c1128ae081cb023c072806b02b9039652e80e502ba0a2e0c18205040e0f5c1ed820903760f741be8395193e30b4577415d81ca127c52e834d02ba2a72072c26b054a127c52e8349069e0d34179815d09da2c5c27880e500e20d1c14544f187e609441fc8399123e3092276c26b054a2bb40c1818115f22bac09384ed04ae086c1128ca9162513b627684f10a96142c27f84a705be052c1ee837d07a52bb615283d707b60f741be8aec9953015c1484c25856613cc576c25b184a0b7a145c2b304a211e429d84ef04ae096c10d828b00f529760ae849f057a0b0452e806b1621297624f82c10856))) (q (q (ReplayFast.packedGroup 6 0x3c4051809518ca021c1e8401f80022b541878ac915a22b3c56282af003e043c12d8ccf155d007e0468055000202c4038847508f2152c29d84b50946007c55781bf0c4205241df8121004d007e046805500d2007c0b1816707be0642034c04501a1012e002804b00d201ec0c94069800a012c02980f10146025400f8c6501ca01a463480050096014c63280e501e2007c04a80a300d2094423f807108f214ec243815d000a012c632805301e202541fe83f303960394128847f00fa032c648816704a20fcc1fc8399075a318c630838709e607bc31040cb8bae2adc0e4818e80fb012c0298c6501ca03c400f8095014601a4128847f00fa0be4547838080d3020c0b2839c809709441f983f9073211fc000842b085a2b545648ac5070e012c1f38ad707be07fc531404b870e0004564808d18b6048c56140058096064c0258069000a014c63280e501e2028c04a8257069a0bcc13a8ab3153e2bc406b80cb091214ac23d82a300e109d60258069000a014c63280e501e2005c051802104ea0f4c65e820484eb012c12b834d05e601a4002805318ca039407880a30516060404a837d050232c409384a719d2142c24582a3157a06fc0664257809601a4002805318ca039407880a304ae229c5598a9f15e6035c1438c8e84af012c034800500a6319407280f1002e028c145818100420a04102827504ae049c1be8ce919620ab42538abf1556142c0df80d710690a2e1ed839515de064c102cabb040a2a9a140caa1040a2ad2002c00115a22b3c5628cff00022b3c6428ac7024e02c4564808d04b62b4c6538ce9000a0f4c1ee8c6102aa0c7447c4069809601a4632819301ca014c07880a315b2060403e827b95e2095e55e8aa9040b06fc06b87a483270004634825a81cb31fc549407d844a0aac02980f101460254632807108ea11dc23c854b0a9a14ec232844d090e128c03e80e502bb2acc54f844b19a9039602980f1014602546328127001a00ac54d81bf18d501f602980f101463194550828b156901a6025800115a200045648c6900022b1456c8181158e049c155808d0162096c0388c5b08ea11e41be854b0a760f4c25a84ff09460f740c88195029205540fb826b05ba09fc47c404b800201f415082c1057e023c12d806918ca03c4051804b15762a9c01580d7191d012e03e806901e2028c63280010582096c04782a100e211d42a5846500962af41458aa88097089415080010582096c047808300fa01a4078801f02ca319404a80a3050201c423c853b09de0ff41f981cb07f60afc1888c1b016209ac025827b040a095c1be861f01ca0a5c0e4819302aa31fc08a88e5152d01a600082c104b6023c15f82a100f2020c03e8ac915a22b3c102815d04d601c4149829706fa11d45668a8b07aa152c01f806907ba13fc0b382df03260d3c104811e87a32b045818af5021e06fc63b82c2810f014c07880a3012a319400080b1055e0eac5738aa1156a035c0df80c9091214ac23d8071010e31fc54843818002096c02980f1014602546328b2505861fa4244852b08f60e0403843ad80a603c404a8c650002096c5608ce515ea06fc0c78381810e0e02187c001190d0be61f983f904a20e64580830f05f10e76150800101620a0403884790a76121c16183ab15e22af41a38aa885872b04556834715e90a061508ae7156a06fc0388ca10e91012e135808f0542057455e8aa90056035c025407b810601f4078801f02ca028c04a8c65000202c41fe83f303960b0c15c807b021e2b0455e83ab156901ee04782a1000202c4140830f00e211e429d848700f60e1c5608aad068f06fc294428184a20fcc1fc8399011e0a84041807d02ba2c8c5788281157a0d1c55442c384a201f40788021051e0b0a1c0cc7f15310d1e09381bf01ae1294450430f96060e1c57342f996062b9c55a8439037e228215ec2b900022b54562838704a2023c150825b058601c423c853b09de33ea145c02b0513035c024427b80020b0412d82bb054201f413d8ad116422bc463280f1157a02540df8cb485073174232428180022b4457f8cb901e109ee00080b104fe081212dc10f02262afc6328ad2840b09ac0ae807106fa11d41ea854b07ba33c20aec45919ed0006047800081ab0c3406a40eb81e60462072c61f109502761508ceb190a330a03dc38115e901be02a807108ea152c25a862118b606ec090861f02c6059c0c6402782c6059c630400580e211e429d84a308ea152c25a8c6b19d207dc669400181ca0ff41f9800105420a9415482a314ba1e5c14580270466333c5898af1000a3262013c2a5054629741468b1a800b072c55e81d9037e20ea000c06f00d6057403d842b085a01bc1f3800501ca0274000810b021203ac58a400180de01ec215842d07ce00140728001162e2bac13d83df073a01541be8c6118b6059c56d400180de01c423a854b096a01ec215842d07ce039400083df148a23d40f981948003081402a806f00e211d42a5846501ca0014215842d07ce01ec04e804502ba2bd4000804d04ca09b458c822b04c20bcc1868c6d1581000603884770a9a123c07280270002000c01480e904b62a64079816700d90816037807108ee153427c84ad091e0394002842b085a0f9c03d809d04660574102834d18de339c67e830f05e631b4664427b962e2c4457c83df0466) (ReplayFast.packedGroup 6 0x304429f84bf091a06ca008c48f08fe004408a801d0b920c9c2e2401d83a6084c00e805100aa016c07a81d902de2e440df8b9e83b32f240df8bec81eb014402a8bf702de2e8a02dc1d30426007402a8498803b01440aa805b03b2127c00e405b82aa126c00ec5cd094a16e2008c1d308fe084c191805b0022126c2454011803a004405f805101c607642568b8d02d62eca02dc213003a004405f805100aa03d42d68567015e2e2c02d85c281eb007400880bf00a2015402984a701c603d42568b8b02de2eaa256c573015e16c2253cbbb17be06fc5ed432380a2015402985830b02067c19184a703c22e645ee84d302de130445244a782aa1632191c05700aa16442c581fd0b1a05541918bf8894b131445244a383fa306207ac05100aa2e8407a8bb0893f05b40b48ba4893b14fc25f88a489370144029816d02d22e6a24ccbe5177e06fc5f1448d8152041a20cc4190919123e2ed848f0932163c07186068933045430983270c0d12461ad815504fe0eca247c4890b52014402a8053091618740aa8b9902de2f72245c05100aa014c5cb8bd702d62f62244c05100aa05ca1c8c3910809121e1ad837288ff0074067447d986a155a097c12f03891186213812f88c21522096c12d025e10120b2c12302c911ee0898cca88f3048c09e4477881e10f223ac21317f90fa610684dd09be12fc0bc83e888e7154429e446f86b6307a234cc1d0849118e189811e88b70f8422e854488b30f44608445586b20d7c44b40a7814e315a228c19308cd10761b4841d0809113e03c807707ad01ee0c6807b02ad06561ef8194889b07f462a444b86b20dca224c3c108790af61b882bd0a4910be29f8c40885714fc21343f9888610da1f8c36706ca00921e8c1fb04190eb605d81b8873b05e4292428386b60eca042c05101260212138c22b04e2048212cc259050601321c2c385168e044c5a64385821e04445bb4381821e06fc0644237846e08d420243478246292c22d81488667003c64140e783b2042c073430f8336076a03ec023049d00a6046816b005201f20bbc355086d028605080ce82e705dc21a817285f3024c64a4231851e0832117c231045e10120b1c04908c6058a0c8c089006605bc6524067807a019a037c06f03210b7e2068c4685bb000461142c38a861472160c54309910af62a18514839314ec0e442ad8a76126a155c54b195905962a581648523152c27b428f89ca138a145c4e509ad0a262878502850f143c27a42818a6a149a13ec5350a3d09ee29a851684af154c12b42758aa61462134c4d90a5d098e285849c84c314ac28441938a9a064a12dc54d0931095e29b83f0840b1414199400d88aa00320e4c4510019064e226800c82cb1124006416381363202036c05100d9058602b828e82bf01540b2415d80aa057a0adc05502c505360228262819f010c06740d38086034a077c05301dd0486022826081e3000422740eb80022a1a072c001150503560008a8081a3000453c40cb800229da058c00114e5028e0008a7080cf0404033409d8372075204ac08d0a65021e0f1817480fb056425684b30a9a142c25b8473031a017410480ea80f7328c256406780a2024c033406f80a2324a034c3530235017e13e84908063136427e4005800a0004542800114fe306c07c80f318fe31940008a7d14e611a45378a71021e00c4034805d08de153423b805e80d300040b3816b192229ea002c005009f000453a4005800a012e0008a7e800b0004542810b009e0014215842d07ce01a403782af00c2012c1ef807b012632ba03dc00114de0a5c46f81f3140501a6085820900de0abc030804b81220e12002c001150a0014027800100de01840258a87055e042c1928439000201a40498119023e03cc080834f14e20d1404c80718a1a03a426c849480d301a4234807700e2047c23d834f0a5614241a2404b809e01bc0008a7b1846326c5434005809e012c0e88005008a0352037c001151101a602a842f085a05f40b0404f885a10bc0278055030205840b2817d01260064085809d010a0b04030818100aa05840b3800114f2308c048806f0fae3182030c00114f9013e000804f1509017e1518cd0809f042c0008a7914f629f404882a303b2049c03884770a9a12b40ab816914ed00160008a7914e62a246118a87037e0012025c3f307f20e640008a7915122a0c611804f150d009e2688060803f048c0a440058872221a000c0011956305c000c001000a2b2c02980f10042007c1478b12803f0004002815b1596014c07880a3154a035c60d80f301ca337429984670a9a11bc63f8a95052e017a002c0050002007c12d82b90325007e002823300ae09e4000801f18e22b3c577808d18ca03c40518204803f001400f8057004e03c4010807b0521009e00f827900022b545648ac5122a0acc04682bd195208b45668269123d007e1198001057632a4010822d18ae2b345648acf005e09a4046804d08ca152c23a82a500e1001602580050002007c6328027021e096c6808aba804f0014025801f00a603c405180e518ca09ec002804b003e009c1518c9100a603c4051809501ca3194038847508f2152c29d8465090e0b0c034807d114e2acc1448a9e80fb01c423c853b094611d42a584b502ce00040588191077e316c0a68123037e2ac2034cab715460d1c574402780a6)) (q (ReplayFast.packedGroup 6 0x22c14e8b6f004e059c0b5803382ba2da2014c265008603e41338b3b169204440148067165e022c0e0803316b505de0218267169103e619a8081008a010c00d801707f60fcc0588ca918ae0c4417d82dd0bed03ae189859a817f0004051804516c2099c5af400184da0002014c0bf02ed00061358001014600241328075008a010c5db8bd117e6044404782a701f202fc1aa843705ae0bac0148c0118e605240a581bf06fa30141d482130772118c07542eb808a0bac5f942d78012028c1358045054e023c0218bd102222fcc16b80c718e60524175c12317d500a60228bf300fe01d40078019076e0f8c26b8c0102ba32546068c0917f62e9c09383ab00510b5e051826b008a00245db80f900020d5405f843700fe006416b83b707c6135c2bc815d181a30241d58bfa85af15ec167856c81f30a9c047826506320bcc0228bf300862f4403a811f0236084c07c84f281bf151421440a387ca09ac13282d7001e006c127837905de028c1f2800900862ccc17d80df0bd20b3c2fd42d7801e099400d824f05de0bac1f28009066a020403f804500860c4420d83a307b209ac59b8b4105ae0f7c30c42d7966a0e1c5a040df85ae0c4c2b780df0bf90fe630783130bf50f9600482ef008a2cf40218ba902220a9c0478baf04ca006c0078ccb055a1f14127836f175a00b40918143029206b40dd81bf03aa084c5da43cf81f6320a1c8c155181d0e261e1838a86ef020403f801b1952305c00241d983b20dda1a6c4731881040e2648436817f005c00781b7020602fa077c0ef16a10c2e12d84b6860f0edc21b425d84022dd2095c07f0032059c0ae812b165205a45954229881a089e6268c38825705ac0b78b5681d717ec2ee81870b3500260958009044e03ac13382ef16fd070615281c116ce0aac236822907ca0f8c26b8b8116fa0f3c5b64229810201d400d800f077232546548b5b165e2df40b684f0838301fc00c815d07720edc1f240eb838203aa113c12b008a03ac5c281c181020c4c1a6412b84da0024075835304d601141778c0a81d703ac2ba812b04d6184406fc0df085104ae11481c101d604ac113860a825715d4023861100ea0114021825d0c1e10a429f851304da0b2c5f98bd106e20d640958c5b023e043c1098c0484bb18441cf860d08120d64211853f0a2611fc2f64229838203ac0228b7b044e182c12085ec844f0e8c30782cf0bd90706177800981d6099400d800f098200242f6824f059e0e8c3074009801201141a98bb8801309ac0758b3f03820bcc183830b06262cd42ba8611054a089c11480090712108c06fc54708be037a004c0090c1908a60488b36844f010c5998075021e132c59c4009966a010c59980a307f200245a081970721070659f826506a60c62094c12b0252095a004cccb198209740048229044e063c0e0833287f30e1c6658cc104ba00241148227031e07040de83338846095c29e40eb869e03aa143c2870a8d0b5e12c84ad07f10b2603a833281d703ac134c265063103ae276826d04d20b2416682d705aa099417984b501d601d402280430036003c08d84ad023e03e410c82130986093c5e88bf309e730146368be0898710dc1da85f2896b130c276826d04d209940758075008a010c256811f043213cc06b8bd105d612d2279c26900ea047c10c84ad04ca03ac02284c117720c1c25ac4b506f210da277c407087513b6022826916c2010c5a582c905ae099403a831905e6046c08f821316ea043c0df8c6d16a203e459e8097031d132e109811e87cb0ea41be8b5b0246316a134c2d504d20b342f9426984d60b2426583e504d113a6576828489cb07cc6274269810201fc021801b00320d245b18b4d17122dc41c384e516a604246548b8704d2057c5b544e5802e315a265c26704d60204265834916fd135e040801b1951132e26580eb81020d2407544cb84ca132c133826b059a01fc00c843709ae07ac0f4815d073e0e8c1f384e509d210a429f851309de13b45b2816d020a2cb2277c5a309a21682276c16f02d2041459544e98b4e16ec09b861689cb2d645aa83bd09ca14fc2aa84290c360e2421d862289cb00640f5807f02ba2d5c0f484bf09ca164c452859889cb05ac0828b2889c712fc0d844d98bd2094c2f844d7865e161a268c35906e1007600e84288997006c00784c986f2093a12cc075023d002e005800304b113161368bd089870b342b644c1808a1304135826d176d13060228b3d04ce2cea25cc5e5064e178a25ac01b001e093c17844b3877210da256c075023e079408d44a983ee30fc253c20b094b0a3c2ad42898512132a22bc4570295127e61d820c857f0a8c1498285048a13a427d414d857e053224dc22d19510336084809b01990f3e1c382698756049c62d814b19ae12a40c48269079d12661e88428891f14fc2898370891b0ba420f8404888b1114615448b86b60dc223fc24106e10af61ad82bd075d05ee0d280b7037101b61df835f075d016e0fb820c80ab00fc036405180a201541dc817a803b14fc25f80ec8023123c008801d0912165c2ce805b022a0c9c2cf405b83a616542b0819f00b615fa191c331065617aa0ecc27b0985007600e848e81eb066405781b280a7014402981068023123c008801d8b7e074c2b485af033200742c2805b815e13140d9401d8b5e0664028805303ca) (q (ReplayFast.packedGroup 6 0x2762165c2cb06520c9c4f642cb94520cb44f042c9901a0ca440e42bf857e0c9c162c32d13c50afe4f7832914550ac615889390652254a158c327065a24da156c9e506522882154c23b05e1058e11d823881df03bc0b142a3833a06ca14fc41b08090a7611d80a905e10a5e14b870d065a1caa14bc331065e27b2137c26f065a0cbc3824287850e24e419886de850f0cb419786da84df2794198872284d309a44f783310e5909a6196832f0e1d097612e880d06621aba12ec32d065e1aaa12dc3c702c631d423b4033876e00ca11cc469091508c6193871c828305040b04223878e103c21d421783320cca0e0c2530382109a100c2750a7907062a2827d071506fe1ac8409183d06f60cc841704ad06561af83c701c9064609b812b825630420c7c3a7100d05760ae87fa82f31d1c3a54177826e05c60cc81b082c70d7c1e383ae82bb0f1c3fa414985760f9a0a0c2390281050e118855a828308b41bd412b83323122094c0e30de5046e2118c410816103443e411183de1162085c1f708b1041620981f70879040e1af8409066503f664480ec80d31024034806c816703ac059855681f3312421440ef880e01a2075c40f078610ea073c3c718310396129838a81930f0401a40c58782306205fc2810ab210f2059c179188102b61e1847681470f04251409d895610f204bc4130899025620783888117087c15f407f805a11e2015c2a3005501be0fb8c3e80a3079c0284069873a109a02ec21308c5002e005845680931054205841114c9011e1b58024806b101c01a403388860f9a015c21f05260a12014c3950299006e0498c66803307ac2208306801f0f4c04183d48013046c2228118800f10241ac848f0849000602180010162001c132801b001e0064014802b001100a625680198002001c132801b001e00242648043000202c403a8355086e006422281eb02310066000801900862d145a18029164e05bc2d3855f01d6102c211854708be0372004c26b02ed0006003826b0002001c019800906260d4c1338b7f05f617dc133808100ea006c00785e919522df414b8325017e0f3c5a7400984ca0c640548008806b314c21d4033800e00cc189834f04ca006c007824f07460e6c26c82cf07f2094c30c403384ca006c0078377095a00ae081821904b1009e3198156803309ac0034017863e03a2003c265004e000400b802b008a010c00380d7008e2f345e18035179e00cc5ca82c9003203ec04c8bbc8067010c02280d7178a00ac03a816f006603cc057806908f22f5415682a708f500ce0b78123032201241048471055a1f1423c8149035a06ec0ea40198086011403a800f059203ec00c8bbd0926323408584bb187a0b2c037401980860114072808100fe006407980fb177a042c0738bcb093605745e9816702e20a8c6318209006500d60218045178a03945e1812300ea006c0078213006a04640dd80f30292128466f8049172a1324019404982de0172003c017000201140158043011e012423284830116001c5e68097070211d45fe8259006a0d4c0dd8c0302220322045c0450056010c5e28097008601145e2808f00921194241808b17de043c15582c50ad9022e0218045178a084c01a825903760d4c064811117e9001e047857d00560114021809508ca119c235848318f6096c25d80070376103421185450a9209f414780350116048c0a5809d179e025c0b28361071608340ca409d98f6048c0a58045008606fc04e838b06c20d640b28141028602640b780ad177a2e5407d855c813b065415481f50555022e022804317862f9c04b8380806b01fc1098200800f01140218565068e05240e881cf1786001c2b5856307020fa2013c001015209940138017008a000401a80d70056039403a8355011610dc10b8119006607a407e808f03aa15b40dd8163053e2e72045c017000200d406b808b022a15741958570811710d400b8001006a035c2be8097005602a403a811901e610a429e850101660bc4189848105c2100c2b7848308160bfc08880c90376027201cc187041d00d60228043098900ce03a825902320d540828436805301d40078c94802f0004014804500862d2c04b801704b201140218b4b04262dd40878b6116de06fc048818f008a0a8c26b8b82802f01140218b4b012e005c08a8353170a2dbc0228043169604441538b6100fe02440c781bb037e097200bc04516c2010c5a58075002e01a408c8b8504262dbc5ba8091054e31b40774029808a00a40218b4b16c2039413280810036003c01a80c7018a0d541a98b85054e00e421b803307720edc1278ca916f62e0c14983a90be60df416c862080670a9c045804516c201fc00c8ccb0f8a31ac019408b80ea0114007808b192a2cc201cc04516c201fc03a8019042e046408281eb166205740458a4f16d100d6022802900862d2c1a98b8502220bf417a82a70afa00d4022800100862d2c04b8b610072108c29e8b6f025202446658c9d039206f4111825681130ffc178403588460a1c137402985e609a2013c31900130ba4178400180120cd40218001014613040138075023e084c1c2811b020203cc10480290562022401a80bf84ce2cba044c26716d900d6044812b18c500a60228b6f166206445ae40278002028c004807f008a010c00c80bf00522dec5a58b3d0222019c1538b31006a) (ReplayFast.packedGroup 6 0x85600982148567067c0ee407b824a05a403d42158042093a108c24f004600840d5822e83ff1ae419486b4839b1bf437883390ddd05961db808681bb10241e3843a80e301c41a140998786128a00bc72b01321c9400b80dd0e521c9c3818c410a7e148c036c29500d903761db83b50d461c8c39383c701ba10ba04cc39f01310376291846702aa1b3a04cc7290e56101c1cd8723188214fc29187270e06023e1e0823905260aea00bc0170d9d02061678702802f0374391872b002e30641d180810e51005e06e872307461ca400b808187860e6c39240178dbe0374391808f0a7e12fc0fe86bb039a1abc45283a30e52066c39580fd03fe14f460a84ef002e02041c0401788a60e04153818902d2133c0f08c790132005a06ec6df0e56101c06e86a305f6074c35740dd8dbe0374394808f0a8a078c39383c100e9043e089808081bb023c29f8513074e0e7c378872506b211fc38140d7815a3364225408f98821caa040c091054e318a03ac2810809010e209847d187d00be10a8211086d002e0b2802f008a010c1ba8451182614f460a80750b7a0cec25e803503da0ef400585ab039610041cc85b5044616da005c075005e0dd422885bd0ac60cec609853d0a02002c1f78c3280eb0dd42288165056601d40178c130a7a3054040834b0632108419d80eb011e0e9c2e7407580ea0004284408f982614f42808c150a7e12fc205804500860cec25e803503da0ef41e681cb032e03741c384b917aa0bfc08782e7011e327406b81b285670664005851681bb01140218bf5178e0dfc17b825680170dd401784510676304c29e8c15000202041a5804500860c6400583a10aee03ac1d3857a8017304c29e833b006a151c22f84c70816031c0e38b4d17aa0f7c15980dd0015145e210802e8a1314242e5445188a200ba1bac5fd0afa145c01783750c45145e03a85d086eb16ec0cc80c706ea104423e84bc87071294270416584b200bc2108165005e0e0c28b832700020e842f14517806a0c9c30183c70c0914261d085c0897301145c28387171111860cc8508866f066c0ee4165805e059419b4451865a17a2210c32d0be90f7e1c38034866f0cdc19d83390bed0e0e0b281d10002179c1d0842086eb07f42ec416580020c5425c402f8002179401783150bf100be017851b0c1900be01785c70c22102c00085e5074a182c0e781650b6509560cd825682cb1844212853f0a260d641b8823b0a7a174c06dc4bf03360d5412b402f805e031c2ba402f8a2e00bc0cf85d2805f146c30683df04aa11841c18517028e15d4308840b0846151c22f853f0a2600042f28c5905c20b9c06d80010bca03740b28451005e0dd41d2860a82cb00b40b28ce081b7036c054851881bb023c06e451b80020e842f243df8c22102c211853d0a02151413e80010bca01140218303074e0fac5e6860f07be0e2a28bc5c700eb01d428b451984ee0bc2230c611081601d423085b303a6047a230c61100ea11842e3851783a2047a228c451009911860cc8461038d1016233815102e90bb620282ed037102261dc808906f5145604880268a1f04b40af450d83ce10da285c19b0a1302bc6254505866221ba281c339187d138e12684e289ef01dc08f44c389ee25f2024c049098513f60b4820a89f713ec476832911ad13ee193832d11a913e60b4830e87b71ddc196877c819f07dc0f9874c814b0294067417f82fe057a0c1c18307b513b627687ca89ef24840f788ac89c307cc1064149829232fa097c407025e3102265c4cb09c113d60f9883689e707bc48d44f18456068a276ca6b02aa24820d1c1a3034a0092271c1e90492138a266c4cd0009138e05d84d889c322f40fe885689b305ec0dc81a3004905760ae87f6866f185430483370bfd135e171833d1889132e0fb81f3108911ce2038472899301e408f449d893a3102262c1f30159130e2048a18898307dc60c41d983b206c225dc8530cae031c4a544b793120ca44d344b586b611fa257ca03095b0ca452244ab880e103445542fb826e0bea253c33d0711126e194881489270ca4410448f8d020ca433d42bb86b60eba02bc2bb00ad11e619e84788907103411c40f9826e037e07c83ed01bd12060fb820a88f30b8c61844758476001a072c3bf01c911ce208841310f511c6252843c88d30c9c23443d9851a0f6213dc41b080a011e1b4804681bf037c1b9416382c60bc206fc27b01bd085e206821684c330f4130834288db061c253405780ae33b2234c32d0f3502fe05f846786b60ec2232c32d13090eee1dd843687d3102c1f4446388ba13821bcc3c1070103be1bc80ee88af0be4226c03f020d10d60c383e082af04940e484af02ad0be617c810687f3066420681c287d30d7c1df81c087cb101c206840911410d9e1b3837a85730ae424d43e386be0efc1d842c985920cb4193880a80e701cc08f43d98466033c18843d5820e024c08f43d3865a0c9c43343ab8652289a1c4c3c109dd0d5617083ef06a90e1619e84ee8703116c6204379988214f460a831d04450dde0b483e086c30cf421d435598860bc21a3c7ab06670ca43ce432590fe0ca44344307826e101c17d42fd845a058217dcc41183e14fc1f684e285eb0bd4196832713b90bd6512832913d10b6611882d885d70cb44c44231865e08c216cc9e906621c9a16bc32d064e))))) (q (q (q (ReplayFast.packedGroup 6 0x14fc4d9835b06e6058c093880082c70b8405d816282ef045402f412982a2059202fc57500bd049e25f845302ee0d2c3c88151076e07ac0ba405f90c620dc25e88468087017c43089c51356233c0cf81fd064e26d4189899d0cd6031c19e804281ef233c4e289ab1262218433580f7133a0c4c4da833900dd03de0fe82350512146a02fc12704b20ffc09482df033e14240fe85350a7e114c159857f03fa14d429f8453056612fc0cf805f065603dc0d987fe8a13103437e8807189602bc33642df87fe218c3e686b301fa02bc31f41299376217c40181fd02520b7a1ffc8370fba10340cc852b1895049e079825907fe15bc28485730aee152c02fc1fd033e103429a834d0a7e14f42298c15098e0d2c64581c50386043404d812700bd142608a846487ff03cc12c845107fe14d429f853d08a63054263856d0a1210340cf82b303b607140e181090136049c2be805f08b224ba02fc34d05661034224831f0ffe0c1c02f42598af615e42af825903fa160637e8331131d09662c0840d08460d3429f845305660c7c12c86ee8b031bf43368535065e14f44db84c70a360c4c4cf457f8df2038c4d4457d88b224ca2bdc4210af3074c2b84577822a10ba2b8c5710aeb157c228840d084614fc22982b3022224cc1a6831f124d15c62b88573822a151a2b8c4510a11157e2af856d0adf0454292456d91a220dc22888c5188214f460a834d0a060cf4463831311850fe666b83f8880b061c20241298252268a29ac42518821034431450990c621840fd884688a3114442384510a1222ba228c53503de1144431456b866225fa2b2c2590ac914661ac85188ad31894198865e8acf1474607878d02aa266213dc2e904f5159637783290dd50c06171831f0601158e2b18331065e260a2b1c6f1065a1baa2b0c1e70a6d157e364855d866223022a9c6fb065626aa2a8c331124501e603c81188a9f315c083454d931a0ca44d5454b93520ca44c5421784760d5410b446388c626122a3c85d065a216a292c525118d127e0f7849f0a35150e020824e848b09144d84521931a0cb44da44e390020cb43fe43ff919226e4494811110bd029605283d482430ffc201812088cb11944d74001800214821d6c00107590fc600083f0808f0004023427b800209ea0d1c0010345136600084e2857b000426c408580020212012c001004909fe13f82bc88c70ca44d1425986620cac4c04245865a261a10ec03908c610d2072c35f01c9002e10e8244800309640e9800b000114de29b81b88a7302ec29c454181c2132a29dc3bf08690966000831704b114e6074853788060bc2000c0010bc20ca42f1450d8772308227ec1ef09fa303a005c315062e002a226c3b70a190106020844c8a4b0cb446044f1877e0a4a23cc6d901c6249a22dc40b08f10ec6212853f0a46116c0b483b0802f0cb41988016875f1494385832f13d50a4e14983ae873b31441ce83e282d713c40b5452f880603a20a1c1430159149e1948720824304841cc401d803a0c4c293452d83de075c265452983de083200ec52f0a5a0074294453588a22342297c31303d6079c12e452d8626079c0f5825d0a5a14bc0f58327065a1c02299c32d0e0d14be197852d862607ac296867f065618a2296c1eb062602bc38c83290e0514ae36480af0c8514a60f58313070d07ee0fd820c8a4f07ac14b4525865a0cc439444cb83de0aca261c4c309950cde0f98336831b0d6c0c64479881a101c43e446b83ce11aa1e7c40b038108d620884788093101c024422b845608d2049c093079d08b601f822d049d148605c80b5008d07ee0fd8c408a3f0edc610451d83de146a06cc0c701b1146e0cf841888b7116c21244938926204a23fc35908fd08de11b8c12810f0ee404345198812001c11d8c510a7e036c29e44f189e229841e38a6689e30f041e18a5e82d7299453683bf14d5016602c816b17210dce0cf8c58836304dc28984bf03620dca25ecc41046f152414784e083b307cc25e416f83360762022c04509e1016602c816b177e05bc5e44121846e048203bc0770231145e1e084668a1307bc0fe893288bf05541f143f187e205621d6c1e709b1036621480d908be151a1bdc40708160c4c505415987720dea074c1e90759017e1a58c8b02b2017c074412f83fa067c063812e89eb05541a5446b817a06e2155c2a702260aaa139c26308d500a61158028829f053c3d980cc805309cc01444ef865627620a6c2e90299136e1db837e8997226c4b781ef1219130e261884f03fa22e2261c1f703e620fa067c0cf0e9e1d7c0fe8788819f033c3ae81ef0ee512e626584c282db21340fe88b682d705ac0b68169172505ae5c7816b178108d611a82f088fb1f4c3aa8137111111c60f981f7107911460fb84f4885f26dc196898e8843216c19886b2853f0ba414f4405851e12c21f7c18706850f7e6088c37181d0f362f783290c010bfe0f480bb00a501be17f806e8023074400843b5881608e21c3c38711da0cbc366438786560c9c367437f83ce05d21bac1f308e213820d8c3ed0361005e00b872c829b0c4418a814c83c3066c0aa81e086170d6c212853f0a7a063611c807d8476036a00ac01500f902360468125005a05a40c6830b02790d2e0fe819f03b50d0e60781ef09b50cee1f7830285ff129402d42fb86521a8217bc09b01d1) (ReplayFast.packedGroup 6 0x92631587130dc21474368405180a2090e18c80bd876e1104101844d07cd01460ea8323017a092412682ef00a102f60f3817b048602f429b432384560ea2180c899112a225c07288768573259c4b580e5128d0aa623f893e825311fc33b410d825214e2038c10d00e1014602883ac84f31034230424380a20fc2072c41501c908f628980f906b6122c3a9874d0476102c06d42318c5e0e4431c422b80f6075201bc03703320d8a10bc23d06ba0dc20d1c32914810626214853f097e144c1ad82170915057e195880a82530bfc26c407b83a601ea05bc41b080202dc0d1407b8736073c094807a82630bd424582ac82530c4c13c84290a7214fc11d851305620bd42458230814f160c384407b80f6073c1cd839f03ce0e8407b80a701d20ae403d81e70736073c1cf83a102f6029c07b80e908d6011c094807702bd04a609881510b0208dc22d84250a7a131c29f85230a26163412c82410312145c094415f80f6079c1cd81cf073e0e8405381b902be019c0b941298b262512053c31901ee0fdc20081b5055208ec1808129077a0e6411580a70a8504a6214853f0a2604a4121848b0986306452c42438486228a094c2cf0312122c4f9812910d5062622d8a0111ba0624437430184760c4c22d84250a7e144c2c642b989060f3419182410b110aa620181b505e101ee1cd807a846f14242ae82a9066208dc42442a98d6e1b0435a8241076908de1988865046e20e214fc6e90662251213cc2690abe042c143407b873e01ea118c535038f130c22c407b839e074c03d414b8daa1cdc36186a709ea1cf203dc07b0956109429f8513029615ec0e380bb0a5e0bc411d848b0462228a0e3c4ab084a14fc22982bd038e215442184bd1155090e255823194d2062448b41c78afe15f20a5c07b0956109429f84530626071c193814a838f1ed4524888f149a13d447f414b947a256444188f509f21eba03dc1cf00f502de12f839880f702dc1d0837d01ee052c0e9845b08461524147807b038e116c2118549051e062445d84810ed90626211853d0a0214fc22981111916252c25d830112ad052e0e9845b08461524147859b02961d7401c88588297108c2a4828f0a7a131c29f84f3031208e4237835b048600e432e88bf029625420c4c9790a920a3c29e84c7090213ca03dcc410a7e148c20380c507820de426180cf08ce0624237818702aa01ea05bc313016d071e42085a70eb104a6620853d182a101c2618129018a127205bc1d3016e0bfc14385ab0b4102de0e9844704060ba420d80b703d202ec17880a5038e001411982b90621071e0f483ba816f10a429f852308a6144c10182e90462071c05b829f000a0b64143838704f20d6c2d585a9076502de1ab836906d60dc405b82a8838f14cc0e3859b0222151a215c541085516ae08883868297067c1b982e7029516a60aa8699065e1d52118c1b504620bc22d3c853030e12c2279c7890ee618dc28e87a88903061c105848109e5168e0f980c48677031c19d84188253130c09440a38abe09a41c380a305b1163612c848b0b061c7419487088b070cac19889dc89070f34191858d0906160a2d0c583065e1722118c23b085214fc289855f04de0a1c2458231022223f22cfc68312ba147447d44a191160cb443642ad85ae0ab21b1c0ab0295071e368832f11f5052e26380c7038e048c0a584a103260d8c172825689df0b9462c4433886210cc0ba42bd8d861cdc35386e707221b5212cc259066213ba125c3270e05091e05d85610496091c15e459d89261fbc3f0874307221f422c5c4090b15166e281889a8b330cb441c45978f460cb43db459592060cb447145938cfa275428e88e28b23124c09b812b114a21022afc55f0d6a0cb435d458f82aa20fa260c3c70981162e205840d10f1161e194832d144516161a582be8b03160438583290e3d1606198832b13bd15fe198810b140515f64a083310dcd15ee52988990f72242427c896a8aef21c419886c28aeb205419886b08ae7109c61b834a889b113426d8ceb000915be35583290d5915b6198832b10cd157e197833110d1157643a83310d8d154e43583291101151e3bf896909ea22e229ac84f113612f441f45338d7a0cbc444442b885623ea295c889065a21aa284c6bd066221aa281c96f14aa1ef448684f982aa0f7a24ec111120d11e63f9832d0fd91196413832d10211086195833113b50ffe1ff842088a331042a4828f0a7e114c0f9849d09f212c2217c329147510ae19688d888431c9419889e687ff0cbc29942eb85d20c4216fc817065a20aa05bc0bd016d04be097895c85130cf427240b7816e009212cc71b06521c120e6c6e103230cac4aa4177865227ca0b1c0b5004904be196893a825325a4224896e824f0bac4d940f78086154c0218521022a017e07b8043808604a402f8c410a7e114c0b1817703fa0acc0718661025e2644189832f024d05de2ae81638d92025c0e68625025e0c4c376405f8252017c02186fd081a19b421584bf01ea074c40341298086108202fc04300be1602093c0e31341017e2108451188214fc229805f0566042c23c405f821622ba021c05f008605dc2178c410a7a30542a3852503fa1194093850302c607f4620853f08a61ffc0c8830f02521e3a0b1c1fd188214f460a85030a7e101c4d3835b02c60dca093cc41080e)) (q (ReplayFast.packedGroup 6 0x4a602880370456162c211853f0a461f3c1d384f10fb1036602880370456162c428885308aa108c29f8513109e122c2918851109213c41d3885480a300dc1d280d90456162c211853f0a2601440958129026a051c29c4135825604a40288135025d051e11d848b025d04d60c48478825304ac02880d9006e08ac2c584230a7a131c29f84bf12d225c44a581290f0604d429c85908253177c09481d48257014406c80370456162c211853f08a6144c095814702b2057415e827706be14f4263853f08a60644118851d02c71f9419387e282bb02ec0f485390476122c215845682b305c424581f5047614e20a3c12b00a2036401b822b0b1601cc0948277028e108c0ac835f03220b220acc4230a7a0ae40c48464828f108c29f8513028e08ec24589cb065a28320a3c42305520d7c0c88819065a202209ac23b000e27c4196859e8257014417a412983d6091a06cc03701b20c5c14340d9806e08ac06c858b084614f42638317025204ac314832d0c4d036618b80d90e220cb437f412b86620cbc33841298a3a0e1a06cc331065e2722028c317006f01442b8803701b20752044c3b902b202241b383650172058a06cc0510456162c211854504fa14fc29185130a5e02ec08682f10476036422a812909160c04121875710d60a542c783b2825314fc2898129112d036644a848b113900de028822b0b16108c29f8523046e03642bc80370fd624b43ba892b031224a41d1892f08be22ba01bc22b00a208dc06c85790b16108c01b812b0086051c1d1854508ba04d20a3c53d098e14fc22984f90ace18c209ac7610a762332095c58b084614f4263853f08a6199c2b388ca806f00dc4de40d9846e0144115858b084614f406c824b04920934170815d07460d7c211854504fa094c1c7814703820f24072853d0a02131c11486590f0a06f4063833b025604d417382e5060a072423d82d112810576125835f0b1607040ae835f0b16108c29e81bd05c606244aa42e18a7e148c229877903ea251c45983a308be2532124c4230a7e144c29780bb021a0bc411d848b12ce251c1af81c1078e25ba06cc0d903a907d60c4859c81b307d406c835f046e0144115858b084614fc22985130a5e02ec08682f10476122c0b883cf078e140a0b8c7a70722239a06cc1f5046e0144115858b0846092415e83a3084614f4170817101b21a44167867485c3285c16789cc857b108c29e84c70a7e114c15482b9031208c428e87e685731a1c06c882c849314f4263853f0a2614bc05d810d05e208ec245824883eb08dc028822b0b16108c29e84c70a7e114c0ea852f017607a4178823b03ea043422b800701c2132c4834237846e15c402842af821a075201bc8050cca00dc4cb424d855e1fd211bc22b0b16108c0288237049609340ea42af8caa03644a4424d8a8a09f429f85130176090c2b0810d0476122c15c424b8b16108c29e8501098e195c25d894b049625c211bc0510456162c211853d0a02131c2a2827d0a7e144c11b824d03a90aa640d8189141d05c641882cf102100de29f84bf0a7a05c401b8c38849b14bc05d824305e2043411d848b04920934072825312121a2c0f7833a849b284416789ca84931a1c507851d120908de11b824303a908de028822b0b16108c0ea853d098e08ac29780bb05e2043411d81f5000e27c41678a5283eb28540fa868e84531fbc3fa80e50ff1064629f84bf0a7a0d540de40d9825600dc11440518456036402881910b16108c2a2827d0a0a0cc442d886510da03941d185768323014411586b70d7e1b04359835f079e0f1c363405183220364028822b0b16108c11b82490aa208ac2c583a30846151413e83310afa24f407289348493151422e833107460934124878b0a76262a124c3310a8a09f4088824d11be0394469423783220144115858b084614fc22982370db21a6c1c886c883230aa40c8824912590aa60c886f6849b152414789f700721e7a11bc1910456162c11b86e30dba0d7c154423780a203640c8822b0b16108c11b83a3084609342a242378a7e114c35283910da50646115858b084614f428084c7046e06444a586570976092e129833b060a0c0c1f581c1087225e20c8c22b0b16108c29e8191049308ac2c584230a920a3c198852911b908de50a868f12e207d628e890e8323140426386e50c5a1cd438a8253067607dc39d40d981b20c620b4c24b0e01036606c8237008504a623f886e81b301441158129008605a412481910b16108c29f8513096a194c211853f0a26122c11d84b506b622c41b982e105e202a406c893482d3010c0b48111021624320b4c58b084614fc2a4828f04920cc42918513090e085c1958499041e07d40b480ce8493162c12486d90dc21b8c36e835b055307041e386e88493162c211853f0552010c211853f0a26092431584b50c4d0926211853d0a02131c29f8513055e11fc12442af86be0d3c37f8253018e0f3c19d830506060f1c1e481f506360d1428382048553144c37a872f096a1c1a0b4c18502d20a0c23382af09d10936126845d04fa0efc07284350d3d0936211853f08a60af2094c22b0b16108c29f8513025224b44b882a912d104a62c584230a7e144c094858b084614f4280811101ee243c48388e9000e094c06380d904760c0c05482e105e104a6347866702521a22028c05103a9) (ReplayFast.packedGroup 6 0x2c26d815103a60114026890307be224a026c1d30006002c26d8151002a07ec022c965116e21342038572802b011400a404b83ae303a022c1d309320ac2005c1d3001600d601a823d08e205b201ac1ef065a090a005c00b05950056196832713c1002e00583a70005002e0e9801507ca002c02f80350932109c29f851303a60114196847f12bd01160e98147127900d61f284270a920a3c106812e802b0e7c001400b83a6000c1cf829707ca002c212853f0a920a1c087855f02d2055c229828f09fa06fa005c4c30a6a11640e6400383a6002c006800312f622a45368413123a0e6c0b583748007002c1d2800b021a074c0068207035a002c1b781d30406003425c8055001e05ac5f4803502ce000c24b8c7b0772005402580ad0aaa114c291837f17e205441f1801f181e246200ac00d002a24c201ac00d097200d4029804d015a156c147820b030e011202ac39b0015014e006897710ae00e41e0841301390136006889f020a1f040fb846c8097003408284a500b6227a022c7c10786012a016c0cf0931005616789428017074c022800d02d612e40058a6714c222a4536891d06be096c20784770aaa0dcc1908a428017074c00684b9040601140b5800f002a09940d6800b02ce2fa4026802d12f9013602281d3001a05ac10184b9001e00540058be902ce09940d68053005b2ffc5f88b79031600b403f804c80a7074c0d6897712e625b420780bf17fe02345bc400b801a002a025c04b043a1d6a025c1f70285002e13281ad00161a5c4bd88a9123a0c5424f8a1e801712e4005892114ca296c3e5897d115a0d640c384170686082c0a984dd0a26114c1b9844b09a20acc11081390536027c273400b8972014c025805500b2103c1e180ad06b2035c2aa85570ab2144c161845d09a20e341c5843500760a6c091800b027a098c2754059913e1f040cf8187096212a426e845303ba0c7c51c405592261dc41e180ad056e10d2025c22b1216012c3dd405392e625b442b8787117a0f0c05680d7033e15542ac845308ba0ddc0ed404b880a156a022c3a1002900e6006897710ae1e1c27a88bc806b00343e5892114da25f445684ed07dd00a636b833111c100561d48039006a00540f4804b03720fdc014831303a60694200805f00a608ec2a78065008a0e641de8353001a12e41018231037a015452d8a6b148e09fc502405588e610f40e48555059e144c24589fe809702ec00a4035807200540f480bb0372069401a40398a72005601481d3016e031c00a844f02310056025831300be085400a80d3023e079c02a815b007201640ab411f83720fdc200839900f209c2025c2030972012c189805f05e2047c1ca81f4823f0fd403c8120818f074c00640b783a606d40db82ef0406017c00684b9009607d41c9839705d90296362833110e500e624781290b02031c1678170805300a41d4403583d200d40a2402983a608dc0e9817b005200e405d853905fe03a41fb8401014a0114032854e814b0e64227811e8073074c114402983a608a401480bb0a7203a40cb82cb08521524147853f08a6115c07081dd0b2a0d341a888ff0ed200e445b402981760c6405284b9017603a41fb853905fe05ec01480b7006b00fc2a74029877a00a41758335006a08f40f7c595065a25140f78874848f00343e5800d14d624844be83911159090e12181fd03ee22c2121c83903e6212211bc1e9045105160d28236827f003425c4003827e000c0a2423d920625940f78892846f315c17c423196ee09ac603422b9216295c4b68a5b098a2942082c00d02d629944b98105113d08a60068296840f2814198873e840b1c3419589e0814302840418349062108062878172808f106c023839882c30f64010816083eb080413681f484032dcc1358c0483ff19a432f82d30cc507d61338b74838f071c34282cf0ce10726518833d1425071e16682d50cf107064e08997067a269203fc27300fd06f650f8a43067a29b20c8c4110329020e0418206831308042124171938e0cac37f41698b0e276c19389e682bf1084383415d821605660b4832f0656275a0abc15706620bea0abc69d06561e6a087c1570662043a0abc8d506561b2a09ac40707820ec2095c20505220a12088c1570505043e19486cc82170cc4194832d0e3103662b7833102bd02162b586ec80a30ca431d400d801a0144042812b06262232042c08500a2157c006831300a2075429c823b021a10a429f851301b103161e98324810b0c4c006407b86f20314087838880a3003402883130222042c2ca405180a200341898961065a24fa028c051001a0c4c08e4051855e003418981d500f60144042826909820ffa042c051182214fc28985390476122c0e34051881a00340288313025d0146211853f0a260034245823b0a72014203bc06b000901461898286806f01dc042400d801a0e9401b400d80a2003401b83170269051e23a8538826b2234095c32d10dd00360068051006e0c5c2af41298ada07fa006c00d00a200dc115858b084614fc28983170a7208ec06cc48b0a55003601b831701b2014401b822b0b16108c2a2845d0a7e14f4295800d047a1f543a083a70a761f62006c16700a208ac250822b0b16108c29f8513091608ec243803b06b6014429184bf025204cc28c8355020606742cc8869047e0a6400685a50505))) (q (q (ReplayFast.packedGroup 6 0xd6c4cf8407188214fc11c8523073e266c01a897e80d3109462084091381016e005800c80b303e416f400f801e01aa02bc35101d5010605c804105e1014e3cc8137100d012e03280128087087c02d400b8006002a019c4430a3d005e04582ba8017012415f80330086059c005832d064e219c00b88d48087002c19687cf0fbe010c04b4017988214f4263853f08a6101c0fe830b00ad002e0248017188214f42638c150a7e114c01981670412002c029804b10d201ec02c88d68097005c02480330016014c0258c410a7a131c29f845302ce223447e805983fa015e28c83f9061d014e1d589ea8017012400b8c410a7a30540198167041220a403d88290fa6310429e84c70a7e114c20387e503fa067c005404b988214fc2918407011d010e19c832d101500ce02482c901f201ba00bc0090886005c1db851f0292012c00240178092010c00b840d05be00cc07c830b0ee5005e00b87da80870e9c1b780490086015c029839f0946310429f8453080e0164183830b0a321efa02cc49309ea05e2029cc410a7e12fc03880531149015e620853f0a26058c183876d096a1d8a029c36f00e211f419683070ea1012e0358083073e060a024c115001100ce07c87c6802f03e43ae400b8696026466b81c2801300cc00180090016005c02488170e1e238c0cd804b08160c4c4ea404b989602bc33e4049802e00246208549051e14fc29e840700960cac02484e111a9012e38486ab031a1b2a024c7ed116203f40578652808b12f43ef4039833a044200bc0390662043c00b80450472102c203826906261c5a022c4bd0e7500e60048331053e1b942038239002f090408583170ac900260048209002e0562019c01504b100260e8801504b2002400a803306260c5c001804a806700e425584230a7e144c25f80450916012418b8032809319e443880f50e150116349873701ea228a01cc0030ae900ce120804280130e7c00a804902ca00cc1de83e503c6108c01c81ed001100e629f8453097e144c2a28151076e000c60c8039008a01d4187891a801306041db811700ae0022024c01500a60e9c02c80030091016613783e5084614fc289806900b1014e00a8317000609641f284230a7e144c029806d03620162036c817106611fc403406987ca108c29f800300d101663e180590f3101a60d8825c80b311fc3d1404580060114419405382ae096418380d8809309bc0ab830704b90116001881708fe063a01cc68d0e6620bc07a889a806b0f0414940158736014c00a84fb006a0ac40f982be802b0c5c1d18053008a0c4c02484250a7e151429e852304fa30542808059002a00e405180868073270c1678a00802b014c02484250a8a09f429e8c150a02016402484250a7a305400a81eb0772014c0348389078205d40a8839d03820b3c01c8081139901a6212853d0a0201fa02cc049013a12b40468059065226a451b8195140d016650d8a3d051225d2022c0150746014c1a780f300060c4c02484250a7e1514291827d08ba027c0228049084a14f4280854504fa14fc291807f01920f04153806900b20b3c0e0406980da0d7c034838b044a016e18e812a808b016c02280a380da10ba03fc4b7059e01fa04fc4af013a0ca44d48a07146e065451e409d93a2280c4fe898b032a27da046c8eb1222233426b88f4802b0e9400a408793aa27ec072898e8103236c14489da80ff27d44ee84d7139d01663cf88db1022114449e4009800a045c0044013802602e42a7404d8432084c002850c806b0bd415f80e702d10056001804d074609741d7856304d20e1c20380150a1600d2026c313074601342c0405383a2014c02c80c480e31f3c19687d280a70164029800d010e054420684250a7e114c2c284fa80a70164029800d03ca000c20682c903321094113853f05ea13ec05484bf08a601bc0f080e108ae0e6c1aa810302d101be234834680bf205c167880680b7068c500405980a604540064055877205f2029c059001a014c1d18055075d016600680530736021c1d1805502a20b641ce83fe80ab0e6c1dc84450282003c03b40538746014c1d780a300a7000c0298055102a21c438582790cf1015602984ab084614fc22983310295014e1cd80528097046c29e8c1500aa029c0b8804b0e1e129c380404b8656012a02ac2cf0ac9014e18b8313009b159416780a702be0fa40b8404b90ce202c13c866e808b1e8c4a289fb0a76280201cc937070a24d201ac2d5010100a610283310a4d00560e381fe801709a414384bd070d000e0e780030746074c09f800b03a6000c05e803903a600544908a5b0f96091c5358a0509aa0a042488a46802b00e400a88730652221200ac00b002a03cc0228035069e00a40cf8413041a14b4037837509be0c7c15a82c10a3607140608070805300e4470832911ed005601c80a5008a00d401c800b069e00a402587390d520054398404b841a14b426f80e30582146c1898a08808b00d401c864f0c6a190434a81d709e900e60018035073e00e422c88a107a2314201cc1fb006b002c00181d3017a074c0638857117a25f432d800b0072134c160851b0626253a00ac19f082613d40aa84d309aa0a2c1a180bf05820a042ad8185079610640e28283187e030c18e82608017074c01a80030016136c0a881d3002a011448088910096258a022c0150006) (ReplayFast.packedGroup 6 0xc40f4027805e00742038021085214fc29180270006208c047880a804f015c010c02102ce00bc01184290a7e148c25f85130a7a0074203802712b228f451780df06b6122c09d823b13be0d5425e823f053200e412b4027807623cc011802f003a00ec45a8379031623bc010802f003a101c214853d182a11241c48113054e059c29f852301be04cc0138516807700bc00e8407004610a429f8523097a25544ab808f126d00860178023004200f401b803b0ef61eb400e83c100aa1d9a01dc02f004603e44aa803b145900f6010802f0046000c3f884930e8a00ee0c383790039008601080031045008601781ad002a0082012c001062e0b22011c0370046009401d8115144100ee01b82d70047009408a8003059213ec01b802f085214fc289853d003a101c17a8023026100de00a802e806b04540124031848200a2017c01d00620214000802f04ea00dc01a806e806f00940078a09032228fa01ac08513c200d4000402f800227840178a310a2211fc0378035873e0b3c5214031806200a4165403193c200bc5188241000620943d8813702de23da017c02f0746290a017c9e1059600ae18b82cf000100a618b8000804b0024014402386b601f200bc02311e900062a6800300020234231805b085214fc289802b00f2201c249848b007610a429f85130a7a30542918313006a005c012854a80571534046846300b610a429e8c150a7e148c289800101be04ec01780090056003c01a80250092152c00b892d097a232a00bc48b078201b400b402b8a9a0234231802f080e03e4214853f0a2614f43ca848b06b608ec06d802a805f002423184290a7e144c4e1848b04760d6c00180df00a612fc29e800f06aa00d4205825511a10006000808b08c500062a6805b0006049c27180010a960e7c12285190a4900062a684290a7e144c245823b06b6000c271853d002600bc00080350816036c292402f8f220b4c3c5401f87860d640dd842900f602cc04381bf1832151400f827d0f8a0254152809108f500ae3b08003119e118c46883070fb900961cf80690a7a30540018025100e124c4028223062600d419e87fe804b00942208137001200ac3c985190ec100ae1db851f029200140e881de804b037c0018807188214fc28984bf00f2121c45288ca80470e8c477402190461ebc07c8a2e803b00844d683170039008600e8a47004200545194021948e0dec213853f0a26278c23f8a3b073e0b3c522401d858a28aa00dc53f0851004e001805900060c1c16440118132003e00e801300220c4c1ea831503a6003c20d8013003a0044083806305d20bc4020800100ba0e6c11680050421003e009801d0022041c031831505d20bc417e800f00ba086402680050a3e0ea2008c2ef003a0c5400982e90082008405d80b5001e00cc080801100360004174841b04f606ac09681728043004c00082e906260bbc1f9802101420584002402181aa013c0798251061a0c2411980f101620b7404b8495006200aa00dc0890751004e00980b518ad004e009802118ad004e18a82e905e2012c12780fb0079003e03a8001862a0004007801d05d2004c21682f102fa008c216817d045a084c002401383a2000417482f10026006c20e800f049e00fc189841f09ee080200dc01d0026000400782e907520edc0ba817d00360bc40e88023845a0014266806a8037107c174848d025a0db411782f08003008c00d8013085a0c4c246848900020572011c00f00360edc1d4401b8036107c00981cb004a1234011801d0626003c1748437005e111c01b812d086500de1cf836c8047004c012801b003a107c0118437039605fc21940258036007417781bb05e6032c06a80b10076009410d817d01fe013c066809b090a064c09180d0804b009401b8c2715be001201bc41f05d20c440a6823300ed009605881bb05e60df461480d1009e048c0a7401b803a006c0be400f801e0c4c00e84b303a20e8c223400f8736009400283a3001d00961dc81408027009400e8037007e004c04c4037804a0c4c17482f101720572012c31303a213dc0e88037076e019c18a84c907720f5c1d481a70352009412f8046806f07441fe803718420472033c31303a201ca01bc3130862007410c811d02fa019c01b83d481330c4c0ae4079890e124a01bc03701f601e203ac00303a901460288649013214f460a854508ba14fc2918513013a193403a86470ca2193c325835b07820e24243851707c20cfc1a08135024a1452028c3a500a2027432682cf0c8902761d186490c96026429f8513074e014425a864481331944620864e80eb0c4c27d40518cce014404c854b074615a433584630cda310407c85450c6207ac1db839f00ea0f1c33240998cd60234231866d18820d6c20383c10a7e08e429182930cbd012e0f5804a812f042417b408d802a1532045c0150a41021e1e18380806f03ec01b4085862e0b2a028c00300a218f2041c7a1078e1e7a040c239092501fe24d882280f710240c4838c80ab07cc60c403d803a015200dc03d0202006c0e98c2e80e302ec2b0406f94720ca44fc406d88220f041b040578006124a01ac06d132a0e8c042899b133e267401a8997188214f460a806f124a015c08a899280df267c03788c280db267c461806d00df12f44ce406d86de24940e880f6806b26744cc8015132a)) (q (ReplayFast.packedGroup 5 0x2a407687ed0b46205a005c7df11ba06cc14e848a8003003c002842900020d3c29f85230a2603cc009848b0782032415d82a70085000629e8c150a7e148c0008011000a002c00f893e801f28040748817085214fc289848b04760d6c47184290a7e14f4000801101b6102c4ea400580320004004800f00460e7c0028945126a24f4620853d182a24fc00b833d01b9001600280328047006400389408033008c00c88e2804700640118a03073e14644fd40238032000c40b4019988214f460a853f0a2600040088019003e0d6c245823b001201c427d840701b60b2200fc9cf13d2076446e401998821524147801909c2237200ccc410a7a305429f8453097e144c000848b04760024038801f00320e7c00b83fb05e203bc05488db01da204200fc8df003601fa009c8dd127e12f4500400b8782032415d831d002d0006000800783a2002a000c0010026001c07c802680370cdc01184e4800300041ed80010eee001c000802b0f090006003801b004e10a42a4828f000e00043e48531000e10a429f8549051e00043b98029003612fc076801f0a26009406f813b02661f242ea82c70f4500a60f8820c804b085c014401f815618da000c4290a920a3c1078007003600b4214853f097e14f460a80df097a04cc3b7801f0ed6101c09d8513031600bc627843b03f20f1426783a10002085c02885d5004a0a8a017c4290a920a3c106800700360d3c214853f097e037c25e876f0316101c099813b0a2607e415582a709fe133c028802503660fb40ce837103260a6c10b82da804b04cc09d81af0156064c189835d09de1d9200dc0390b2d001e1cf8007004a005a003c01b002606c40034025804a0ca401787a30ec6020c02a402f800e03e43af839f0a321e02003c003073e00c401787ed000e1fd2018c8171066001e0188006805f011418b8407000209040404027800601fc013831700bd009e03f83170002009c25e82cf0fd9009e16787de804b0c9c1994023863e005a002c42d03ca05f4032816700c208241098093000a013c65f828d01222c541508c62801b0054006401d8652005a006c01d0019008619e8016803b002c00b8177003a002c6208021002e14f428083130652272c11a86728043002c2a9401d80160ab200bc01d00420f740128017004a00bc0118015097a2552012c003004e00bc214853f0a2600dc01d880b096a009201dc027005e10a429f8513091608ec1ad853d080e036a01bc027005e10a429f851311aa12d4000831709f5009e01b8a2d005e00841cf84290a7e144c01389dd146a11fc0144027804e00bc01cc4bd09f5009e0118956804300bc00a8021004e) (q (ReplayFast.packedGroup 2 0x8421f4001806a0002005c3130001001619480048003000416540098002274a003c001128500160008a0480072384000c015002e0014214853d182a14fc229800100060ca449d88d9101e006c4f9400583a20032000c01d000e002402d8005085214fc28984bf0002100c0cb81a10016004c245823b05e2) (ReplayFast.packedGroup 1 0x1000a005a000c001000600740034003802e000c0058329001207cc0064003803a000a006c4110706))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19204 : (runProg 6 (evenMask 217) (s19204,get4 s19204 0) p19204).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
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
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  intro h3 h5 h23 h28 h30 h40 h46 h64 h79 h80 h84 h92 h93 h102 h106 h108 h109 h116 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u108 (R u92 (R u80 Z591 80) 92) 108)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u92 (R u84 Z1005 84) 92) 116)
  have u82 := (R u116 (R u92 (R u84 Z1011 84) 92) 116)
  have u88 := (R u116 (R u92 (R u84 Z1014 84) 92) 116)
  have u68 := (R u116 (R u92 (R u84 Z1016 84) 92) 116)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u124 := (R u116 (R u108 (R u92 Z3117 92) 108) 116)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s19204 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5356,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1600 u79 79) u93 93),(R (R (R Z5749 u102 102) u117 117) u127 127),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R u121 Z2962 121),(R Z7705 u88 88),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4628 u109 109)⟩,⟨⟨(R u71 Z329 71),(R Z5482 u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1885,(R Z6000 u68 68),Z1885,Z1885⟩,Z3412,(R (R (R Z4881 u76 76) u109 109) u124 124)⟩,⟨⟨(R u80 Z689 80),(R (R Z5570 u93 93) u124 124),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z2212 u44 44),Z6484,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3716,(R (R Z5004 u102 102) u109 109)⟩,⟨⟨(R u71 Z1171 71),(R (R Z5655 u102 102) u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2626,(R Z6862 u68 68),Z2626,Z2626⟩,Z4060,Z5242⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5393 u109 109) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z1668 1),(R Z5817 u109 109),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R (R Z3069 u124 124) u127 127),(R (R Z4720 u117 117) u127 127)⟩,⟨⟨(R u65 Z415 65),(R Z5502 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1977,Z6124,Z1977,Z1977⟩,Z3500,(R Z4929 u109 109)⟩,⟨⟨Z811,(R (R (R Z5586 u93 93) u124 124) u127 127),Z811,Z811⟩,⟨(R u46 Z2300 46),Z6664,(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3801,(R (R Z5034 u109 109) u124 124)⟩,⟨⟨(R u121 Z1265 121),(R Z5680 u109 109),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z6971 u88 88),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,Z4230,(R (R Z5264 u102 102) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5427 u93 93) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1724,(R (R (R Z5834 u109 109) u117 117) u127 127),Z1724,Z1724⟩,(R u126 Z3304 126),(R (R Z4811 u76 76) u124 124)⟩,⟨⟨Z496,(R (R Z5521 u93 93) u102 102),Z496,Z496⟩,⟨(R u71 Z2023 71),Z6232,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3566,(R Z4962 u117 117)⟩,⟨⟨(R Z887 u20 20),(R Z5605 u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2420,(R Z6747 u68 68),Z2420,Z2420⟩,Z3860,Z5193⟩,⟨⟨Z1361,(R Z5701 u127 127),Z1361,Z1361⟩,⟨Z2827,(R (R Z7204 u82 82) u88 88),Z2827,Z2827⟩,Z4322,(R Z5305 u124 124)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z5452 u124 124),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1813,(R Z5866 u124 124),Z1813,Z1813⟩,Z3339,(R (R Z4841 u76 76) u109 109)⟩,⟨⟨Z599,(R (R (R Z5540 u93 93) u102 102) u124 124),Z599,Z599⟩,⟨Z2083,(R Z6380 u82 82),Z2083,Z2083⟩,Z3617,Z4985⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z5634 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u57 Z2521 57),(R (R Z6811 u68 68) u83 83),(R u57 Z2521 57),(R u57 Z2521 57)⟩,(R Z3984 u76 76),(R Z5223 u93 93)⟩,⟨⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5730 u102 102) u109 109) u124 124),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7370,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4470 u102 102),(R Z5331 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5364 u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1606,(R (R Z5794 u109 109) u124 124),Z1606,Z1606⟩,⟨(R u57 Z3020 57),Z7797,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4646 u109 109) u127 127)⟩,⟨⟨(R u7 Z337 7),Z5488,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1897 u5 5),(R Z6028 u68 68),(R Z1897 u5 5),(R Z1897 u5 5)⟩,Z3427,(R (R Z4890 u76 76) u117 117)⟩,⟨⟨(R u7 Z716 7),(R Z5574 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u108 Z2220 108),(R Z6512 u88 88),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3754,(R (R Z5008 u102 102) u117 117)⟩,⟨⟨Z1198,(R (R Z5659 u102 102) u117 117),Z1198,Z1198⟩,⟨Z2633,(R Z6882 u68 68),Z2633,Z2633⟩,(R Z4080 u102 102),(R Z5246 u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5400,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z1675 1),(R (R Z5821 u109 109) u124 124),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z4744 u76 76)⟩,⟨⟨Z440,(R Z5506 u124 124),Z440,Z440⟩,⟨(R u40 (R u7 Z1987 7) 40),Z6148,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,Z3506,(R Z4935 u124 124)⟩,⟨⟨(R u1 Z825 1),Z5592,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R Z6717 u68 68) u82 82),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3821,Z5039⟩,⟨⟨(R u121 Z1277 121),(R Z5684 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R u116 Z2713 116) u124 124),Z7046,(R (R u116 Z2713 116) u124 124),(R (R u116 Z2713 116) u124 124)⟩,(R Z4248 u124 124),(R Z5284 u127 127)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),(R Z5432 u102 102),(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨(R u106 Z1746 106),(R Z5847 u117 117),(R u106 Z1746 106),(R u106 Z1746 106)⟩,Z3317,(R (R Z4820 u76 76) u93 93)⟩,⟨⟨(R Z514 u3 3),(R Z5526 u93 93),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R u40 Z2035 40),(R Z6252 u88 88),(R u40 Z2035 40),(R u40 Z2035 40)⟩,Z3575,(R Z4967 u93 93)⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),Z5620,(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R Z6756 u68 68),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,Z3864,(R Z5204 u117 117)⟩,⟨⟨(R u92 Z1373 92),(R Z5718 u102 102),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2837,(R Z7227 u88 88),Z2837,Z2837⟩,Z4344,(R Z5311 u127 127)⟩⟩,⟨⟨⟨(R Z296 u102 102),(R Z5457 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1822,(R (R Z5870 u117 117) u127 127),Z1822,Z1822⟩,Z3353,(R Z4846 u76 76)⟩,⟨⟨(R Z621 u5 5),(R (R Z5555 u93 93) u117 117),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z6408 u83 83) u88 88),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3635,(R Z4990 u127 127)⟩,⟨⟨Z1077,(R Z5639 u117 117),Z1077,Z1077⟩,⟨(R u121 Z2547 121),(R Z6822 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R (R Z3996 u76 76) u93 93),(R Z5228 u93 93)⟩,⟨⟨(R u126 Z1545 126),(R (R Z5734 u102 102) u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2941 57),(R Z7538 u82 82),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4518 u102 102),(R (R Z5336 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5368 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u80 Z1635 80),Z5804,(R u80 Z1635 80),(R u80 Z1635 80)⟩,(R u57 Z3030 57),(R Z4666 u124 124)⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z5492 u124 124),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6056,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,Z3446,(R Z4895 u76 76)⟩,⟨⟨(R u7 Z723 7),(R Z5578 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2241,Z6576,Z2241,Z2241⟩,Z3775,Z5022⟩,⟨⟨(R (R Z1205 u20 20) u23 23),(R Z5672 u109 109),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨(R u116 Z2640 116),Z6905,(R u116 Z2640 116),(R u116 Z2640 116)⟩,(R Z4120 u127 127),Z5251⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5409,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z1695 65),(R (R Z5826 u109 109) u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 Z3201 126),(R Z4772 u76 76)⟩,⟨⟨Z454,(R (R Z5510 u93 93) u102 102),Z454,Z454⟩,⟨(R u7 Z1995 7),(R Z6180 u82 82),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3522,Z4949⟩,⟨⟨(R (R Z859 u82 82) u83 83),(R Z5596 u124 124),(R (R Z859 u82 82) u83 83),(R (R Z859 u82 82) u83 83)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z6724 u68 68),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3826,(R Z5045 u124 124)⟩,⟨⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5688,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7107 u88 88),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4284 u109 109),(R (R Z5290 u109 109) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5438,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1765,(R Z5855 u124 124),Z1765,Z1765⟩,Z3321,(R (R (R Z4825 u76 76) u93 93) u127 127)⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R Z5531 u93 93) u127 127),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u40 Z2043 40),Z6272,(R u40 Z2043 40),(R u40 Z2043 40)⟩,Z3591,(R Z4973 u93 93)⟩,⟨⟨Z1023,(R Z5624 u127 127),Z1023,Z1023⟩,⟨(R u46 (R u40 Z2456 40) 46),(R Z6772 u68 68),(R u46 (R u40 Z2456 40) 46),(R u46 (R u40 Z2456 40) 46)⟩,Z3880,(R Z5211 u102 102)⟩,⟨⟨(R u92 (R u84 Z1425 84) 92),(R Z5722 u102 102),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R Z2850 u23 23),Z7265,(R Z2850 u23 23),(R Z2850 u23 23)⟩,(R Z4362 u124 124),Z5318⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23),(R Z5461 u102 102),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23)⟩,⟨(R u108 Z1846 108),(R Z5960 u68 68),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z3375,(R (R Z4852 u76 76) u102 102)⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R (R Z5561 u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z6428 u83 83),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3649,Z4995⟩,⟨⟨Z1112,(R Z5643 u117 117),Z1112,Z1112⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z6836 u68 68) u88 88),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,(R (R Z4018 u76 76) u109 109),(R (R Z5233 u93 93) u124 124)⟩,⟨⟨Z1556,(R (R Z5739 u102 102) u117 117),Z1556,Z1556⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7604 u83 83),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4534 u102 102),(R Z5344 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5383,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u92 (R u80 Z1651 80) 92),(R Z5810 u127 127),(R u92 (R u80 Z1651 80) 92),(R u92 (R u80 Z1651 80) 92)⟩,(R u57 Z3034 57),Z4698⟩,⟨⟨(R u1 Z392 1),Z5496,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u46 Z1929 46),Z6100,(R u46 Z1929 46),(R u46 Z1929 46)⟩,Z3489,Z4922⟩,⟨⟨(R u80 (R (R Z805 u76 76) u79 79) 80),(R (R (R Z5582 u93 93) u117 117) u124 124),(R u80 (R (R Z805 u76 76) u79 79) 80),(R u80 (R (R Z805 u76 76) u79 79) 80)⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u124 124),Z6628,(R (R u108 (R Z2293 u76 76) 108) u124 124),(R (R u108 (R Z2293 u76 76) 108) u124 124)⟩,Z3784,(R Z5029 u109 109)⟩,⟨⟨(R u57 Z1239 57),(R Z5676 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2665 u83 83),Z6920,(R Z2665 u83 83),(R Z2665 u83 83)⟩,(R Z4198 u93 93),(R Z5257 u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5420 u93 93) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z1704 65),(R (R Z5830 u109 109) u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z3231,(R (R Z4785 u76 76) u93 93)⟩,⟨⟨(R u106 Z484 106),(R Z5515 u93 93),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u71 Z2018 71),Z6200,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3547,(R Z4958 u109 109)⟩,⟨⟨Z883,(R Z5601 u102 102),Z883,Z883⟩,⟨Z2404,(R Z6739 u68 68),Z2404,Z2404⟩,Z3835,(R (R Z5052 u117 117) u124 124)⟩,⟨⟨(R (R Z1339 u82 82) u122 122),(R Z5696 u124 124),(R (R Z1339 u82 82) u122 122),(R (R Z1339 u82 82) u122 122)⟩,⟨(R u126 Z2816 126),Z7155,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4300 u117 117),Z5300⟩⟩,⟨⟨⟨Z247,(R Z5442 u127 127),Z247,Z247⟩,⟨(R Z1788 u3 3),(R Z5861 u127 127),(R Z1788 u3 3),(R Z1788 u3 3)⟩,Z3328,(R Z4835 u76 76)⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R (R Z5536 u93 93) u102 102),(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R u40 Z2049 40),(R Z6356 u82 82),(R u40 Z2049 40),(R u40 Z2049 40)⟩,Z3613,Z4979⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R Z5629 u109 109),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R u57 Z2509 57),(R (R (R Z6795 u68 68) u82 82) u88 88),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3884,(R Z5218 u117 117)⟩,⟨⟨Z1461,(R (R Z5726 u102 102) u109 109),Z1461,Z1461⟩,⟨(R Z2876 u127 127),(R (R Z7309 u82 82) u88 88),(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R (R Z4414 u93 93) u124 124),Z5324⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5476,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1871,(R (R Z5980 u68 68) u83 83),Z1871,Z1871⟩,Z3385,(R (R Z4856 u76 76) u102 102)⟩,⟨⟨(R u80 Z679 80),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z2206,Z6460,Z2206,Z2206⟩,Z3663,Z4999⟩,⟨⟨(R Z1126 u88 88),(R (R Z5649 u117 117) u127 127),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u116 Z2598 116),(R Z6855 u68 68),(R u116 Z2598 116),(R u116 Z2598 116)⟩,(R (R Z4034 u76 76) u117 117),Z5238⟩,⟨⟨Z1563,(R (R Z5745 u102 102) u124 124),Z1563,Z1563⟩,⟨(R u121 Z2958 121),Z7654,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4594,Z5349⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5357,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R Z5751 u102 102) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u121 Z2963 121),(R Z7715 u88 88),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4630 u109 109)⟩,⟨⟨(R u71 Z332 71),(R Z5485 u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1888,(R Z6004 u68 68),Z1888,Z1888⟩,Z3422,(R Z4883 u76 76)⟩,⟨⟨(R u80 Z690 80),(R (R Z5571 u93 93) u127 127),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R Z2213 u44 44),Z6492,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3722,(R Z5005 u102 102)⟩,⟨⟨(R u71 Z1175 71),(R Z5656 u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2629,(R Z6863 u68 68),Z2629,Z2629⟩,Z4064,(R Z5243 u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5394 u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z1669 1),(R Z5818 u109 109),(R u1 Z1669 1),(R u1 Z1669 1)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z4730 u124 124) u127 127)⟩,⟨⟨(R u65 Z418 65),(R Z5503 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z6128 u88 88),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,Z3501,Z4930⟩,⟨⟨(R u1 Z814 1),(R Z5587 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u46 Z2304 46),Z6672,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3803,Z5036⟩,⟨⟨(R u121 Z1270 121),(R Z5681 u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6973,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z4234,(R (R Z5267 u102 102) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5428 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1728,(R (R Z5835 u109 109) u124 124),Z1728,Z1728⟩,(R u126 Z3305 126),(R (R Z4814 u76 76) u93 93)⟩,⟨⟨Z499,(R Z5523 u93 93),Z499,Z499⟩,⟨(R Z2024 u104 104),(R Z6240 u82 82),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3568,Z4963⟩,⟨⟨(R Z888 u20 20),(R (R Z5606 u102 102) u124 124),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2423,(R (R Z6750 u68 68) u82 82),Z2423,Z2423⟩,Z3861,Z5199⟩,⟨⟨(R Z1363 u28 28),(R (R Z5704 u117 117) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2830,(R Z7208 u82 82),Z2830,Z2830⟩,(R Z4328 u102 102),(R Z5306 u127 127)⟩⟩,⟨⟨⟨Z287,(R Z5453 u127 127),Z287,Z287⟩,⟨Z1814,(R Z5867 u127 127),Z1814,Z1814⟩,Z3341,(R Z4842 u76 76)⟩,⟨⟨Z609,(R (R (R Z5541 u93 93) u102 102) u127 127),Z609,Z609⟩,⟨(R u57 Z2095 57),(R Z6392 u82 82),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3619,Z4986⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z5636 u124 124),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u57 Z2524 57),(R (R Z6815 u68 68) u83 83),(R u57 Z2524 57),(R u57 Z2524 57)⟩,(R Z3986 u76 76),(R (R Z5224 u93 93) u102 102)⟩,⟨⟨(R u126 Z1541 126),(R (R (R Z5731 u102 102) u109 109) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u116 Z2905 116),(R (R Z7489 u82 82) u83 83),(R u116 Z2905 116),(R u116 Z2905 116)⟩,(R Z4482 u109 109),(R (R Z5332 u93 93) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5365 u102 102) u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5795 u109 109) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z3021 57),Z7800,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4650⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z5489,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R (R (R Z1918 u102 102) u109 109) u117 117),Z6040,(R (R (R Z1918 u102 102) u109 109) u117 117),(R (R (R Z1918 u102 102) u109 109) u117 117)⟩,Z3428,(R Z4891 u76 76)⟩,⟨⟨(R u7 Z719 7),(R (R Z5575 u93 93) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u108 Z2221 108),(R Z6524 u88 88),(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3756,(R Z5009 u102 102)⟩,⟨⟨Z1202,(R Z5660 u102 102),Z1202,Z1202⟩,⟨(R Z2634 u52 52),Z6889,(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z4092 u109 109),(R Z5247 u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5402 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z1689 65),(R (R Z5822 u109 109) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u126 Z3195 126),(R Z4745 u76 76)⟩,⟨⟨Z443,(R Z5507 u127 127),Z443,Z443⟩,⟨(R u7 Z1990 7),Z6160,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3517,(R Z4941 u102 102)⟩,⟨⟨(R u1 Z827 1),Z5593,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6719 u68 68),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3823,(R Z5040 u124 124)⟩,⟨⟨(R Z1282 u93 93),(R (R Z5685 u109 109) u124 124),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2735,(R Z7083 u82 82),Z2735,Z2735⟩,Z4254,(R Z5285 u109 109)⟩⟩,⟨⟨⟨(R Z163 u3 3),(R Z5435 u109 109),(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u106 Z1753 106),(R (R Z5849 u117 117) u127 127),(R u106 Z1753 106),(R u106 Z1753 106)⟩,Z3318,(R (R (R Z4822 u76 76) u93 93) u117 117)⟩,⟨⟨(R Z515 u3 3),(R (R Z5528 u93 93) u117 117),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R u40 Z2036 40),Z6260,(R u40 Z2036 40),(R u40 Z2036 40)⟩,Z3578,(R (R Z4968 u93 93) u102 102)⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z5621 u117 117),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z6757 u68 68),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3866,(R Z5207 u127 127)⟩,⟨⟨(R Z1393 u83 83),(R Z5719 u102 102),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨Z2839,Z7231,Z2839,Z2839⟩,Z4350,(R (R Z5312 u124 124) u127 127)⟩⟩,⟨⟨⟨(R Z297 u102 102),(R Z5458 u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u40 Z1825 40),(R (R (R Z5871 u117 117) u124 124) u127 127),(R u40 Z1825 40),(R u40 Z1825 40)⟩,Z3357,(R (R Z4847 u76 76) u124 124)⟩,⟨⟨(R Z625 u5 5),(R Z5556 u93 93),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z6416 u83 83),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,Z3639,(R Z4991 u102 102)⟩,⟨⟨Z1079,Z5640,Z1079,Z1079⟩,⟨(R u121 Z2548 121),(R Z6826 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z3998 u76 76),(R Z5230 u93 93)⟩,⟨⟨(R u126 Z1546 126),(R Z5735 u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2945 57),(R Z7539 u82 82),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4524 u102 102) u109 109),Z5340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5369 u102 102) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u92 (R u80 Z1638 80) 92),(R Z5805 u124 124),(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,(R u57 Z3031 57),(R Z4668 u124 124)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z5493 u127 127),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u40 Z1925 40),(R Z6060 u88 88),(R u40 Z1925 40),(R u40 Z1925 40)⟩,Z3447,(R (R Z4898 u76 76) u117 117)⟩,⟨⟨(R u7 Z725 7),(R (R Z5579 u93 93) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6580,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,Z3776,Z5023⟩,⟨⟨(R Z1206 u23 23),Z5673,(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨(R u116 Z2642 116),(R Z6906 u88 88),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z4190,Z5253⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5411 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z1698 65),(R (R Z5827 u109 109) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 Z3203 126),(R (R Z4780 u76 76) u117 117)⟩,⟨⟨(R Z462 u42 42),(R Z5512 u93 93),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u7 Z1996 7),(R Z6184 u83 83),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3524,Z4954⟩,⟨⟨Z873,(R Z5597 u127 127),Z873,Z873⟩,⟨(R u46 (R Z2370 u42 42) 46),(R Z6731 u68 68),(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,Z3829,(R Z5046 u127 127)⟩,⟨⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5689 u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7119 u88 88),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4286,(R (R Z5291 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5439 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1773,(R Z5857 u117 117),Z1773,Z1773⟩,Z3322,(R (R Z4827 u76 76) u102 102)⟩,⟨⟨(R Z543 u76 76),(R (R Z5533 u93 93) u102 102),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u40 Z2044 40),Z6284,(R u40 Z2044 40),(R u40 Z2044 40)⟩,Z3593,(R Z4974 u93 93)⟩,⟨⟨Z1028,(R Z5625 u109 109),Z1028,Z1028⟩,⟨(R u108 (R u80 Z2487 80) 108),(R Z6776 u68 68),(R u108 (R u80 Z2487 80) 108),(R u108 (R u80 Z2487 80) 108)⟩,Z3881,Z5213⟩,⟨⟨(R u92 (R u84 Z1431 84) 92),(R (R Z5723 u102 102) u124 124),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R (R Z2872 u117 117) u127 127),Z7272,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R Z4394 u93 93),Z5320⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R Z5462 u102 102) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u116 Z1847 116),(R Z5964 u68 68),(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z3378,(R (R Z4853 u76 76) u102 102)⟩,⟨⟨Z652,(R (R (R Z5562 u93 93) u109 109) u117 117),Z652,Z652⟩,⟨Z2189,(R Z6440 u83 83),Z2189,Z2189⟩,Z3651,Z4996⟩,⟨⟨(R (R Z1123 u82 82) u88 88),(R Z5645 u124 124),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6848 u68 68),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,(R (R Z4020 u76 76) u109 109),(R (R Z5234 u93 93) u127 127)⟩,⟨⟨Z1557,(R (R Z5742 u102 102) u127 127),Z1557,Z1557⟩,⟨(R u121 Z2954 121),(R Z7605 u83 83),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4542 u102 102),Z5345⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5385,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1659,(R Z5811 u117 117),Z1659,Z1659⟩,(R u121 Z3058 121),(R Z4702 u124 124)⟩,⟨⟨(R u1 Z398 1),(R Z5498 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u46 (R u40 Z1935 40) 46),Z6104,(R u46 (R u40 Z1935 40) 46),(R u46 (R u40 Z1935 40) 46)⟩,Z3491,Z4925⟩,⟨⟨(R u80 (R (R Z806 u76 76) u79 79) 80),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u80 (R (R Z806 u76 76) u79 79) 80),(R u80 (R (R Z806 u76 76) u79 79) 80)⟩,⟨(R u46 Z2296 46),Z6632,(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3786,(R Z5030 u109 109)⟩,⟨⟨(R u57 Z1242 57),Z5677,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6921 u88 88),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z4218,(R (R Z5260 u102 102) u109 109)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5423 u93 93) u109 109),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1712,(R (R Z5831 u109 109) u127 127),Z1712,Z1712⟩,(R (R Z3232 u61 61) u64 64),(R (R Z4788 u76 76) u102 102)⟩,⟨⟨(R u106 Z485 106),(R (R Z5517 u93 93) u117 117),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u71 Z2019 71),Z6208,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3550,Z4959⟩,⟨⟨Z884,(R Z5602 u102 102),Z884,Z884⟩,⟨Z2407,(R Z6740 u68 68),Z2407,Z2407⟩,Z3854,(R (R Z5053 u117 117) u127 127)⟩,⟨⟨Z1341,(R Z5697 u127 127),Z1341,Z1341⟩,⟨(R (R Z2821 u102 102) u117 117),Z7176,(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,(R Z4306 u124 124),(R Z5301 u124 124)⟩⟩,⟨⟨⟨Z267,(R Z5443 u102 102),Z267,Z267⟩,⟨(R Z1790 u3 3),(R (R Z5862 u124 124) u127 127),(R Z1790 u3 3),(R Z1790 u3 3)⟩,Z3333,(R (R Z4836 u76 76) u124 124)⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z5537 u93 93) u102 102),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u40 Z2052 40),(R (R Z6360 u82 82) u88 88),(R u40 Z2052 40),(R u40 Z2052 40)⟩,Z3614,(R Z4980 u102 102)⟩,⟨⟨(R (R Z1047 u5 5) u23 23),(R (R Z5631 u109 109) u127 127),(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨(R u57 Z2512 57),(R (R Z6798 u68 68) u82 82),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3886,(R Z5220 u124 124)⟩,⟨⟨(R (R Z1469 u30 30) u61 61),(R (R Z5727 u102 102) u109 109),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7320 u83 83),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R (R Z4416 u93 93) u124 124),(R Z5326 u127 127)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R Z5479 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1873,(R Z5984 u68 68),Z1873,Z1873⟩,Z3386,(R (R (R Z4857 u76 76) u102 102) u124 124)⟩,⟨⟨(R u80 Z680 80),(R Z5566 u93 93),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z2207,Z6464,Z2207,Z2207⟩,Z3665,(R Z5000 u124 124)⟩,⟨⟨(R Z1127 u82 82),(R Z5650 u124 124),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R (R Z2611 u82 82) u122 122),(R Z6856 u68 68),(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,(R Z4038 u76 76),(R Z5239 u109 109)⟩,⟨⟨Z1565,(R (R Z5746 u102 102) u127 127),Z1565,Z1565⟩,⟨(R u121 Z2959 121),Z7660,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4610,(R Z5351 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5358,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z5752 u102 102) u124 124) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R (R u121 Z2964 121) u122 122),Z7769,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R (R Z4634 u109 109) u117 117)⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z5486 u109 109) u124 124),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R Z1893 u5 5),(R Z6008 u68 68),(R Z1893 u5 5),(R Z1893 u5 5)⟩,Z3424,(R Z4886 u76 76)⟩,⟨⟨(R u80 Z692 80),(R Z5572 u93 93),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R Z2214 u44 44),(R Z6500 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3742,(R Z5006 u102 102)⟩,⟨⟨Z1196,(R Z5657 u102 102),Z1196,Z1196⟩,⟨Z2631,(R Z6866 u68 68),Z2631,Z2631⟩,(R Z4068 u93 93),Z5244⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5395 u109 109) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z1672 1),(R (R Z5819 u109 109) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4739 u76 76)⟩,⟨⟨(R u65 Z424 65),(R (R Z5504 u117 117) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z6136,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,Z3503,Z4932⟩,⟨⟨(R u1 Z817 1),Z5589,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2310,Z6708,Z2310,Z2310⟩,Z3805,Z5037⟩,⟨⟨(R u121 Z1271 121),(R Z5682 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z6983 u88 88),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,(R Z4240 u117 117),Z5278⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5429 u93 93) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1734 u42 42),(R (R Z5836 u109 109) u127 127),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u126 Z3306 126),(R (R (R Z4815 u76 76) u93 93) u102 102)⟩,⟨⟨Z500,(R (R Z5524 u93 93) u109 109),Z500,Z500⟩,⟨(R u40 Z2031 40),(R Z6244 u83 83),(R u40 Z2031 40),(R u40 Z2031 40)⟩,Z3570,(R Z4964 u124 124)⟩,⟨⟨(R Z890 u20 20),(R (R Z5607 u102 102) u127 127),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z2425,(R (R Z6753 u68 68) u88 88),Z2425,Z2425⟩,Z3862,(R Z5200 u109 109)⟩,⟨⟨(R Z1364 u28 28),(R (R Z5707 u124 124) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2833,(R Z7220 u83 83),Z2833,Z2833⟩,(R Z4340 u109 109),(R (R Z5308 u117 117) u124 124)⟩⟩,⟨⟨⟨Z290,(R Z5455 u102 102),Z290,Z290⟩,⟨Z1818,(R (R Z5868 u124 124) u127 127),Z1818,Z1818⟩,Z3351,(R Z4844 u76 76)⟩,⟨⟨Z615,(R (R Z5551 u93 93) u109 109),Z615,Z615⟩,⟨(R u57 Z2097 57),(R Z6400 u82 82),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3620,(R Z4987 u117 117)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R Z5637 u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 Z2541 121),(R (R Z6818 u68 68) u88 88),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z3990 u76 76),(R Z5226 u93 93)⟩,⟨⟨(R u126 Z1542 126),(R Z5732 u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u116 Z2909 116),(R Z7503 u82 82),(R u116 Z2909 116),(R u116 Z2909 116)⟩,Z4486,(R Z5333 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z5366 u102 102),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5796,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z3022 57),Z7802,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4654⟩,⟨⟨(R u7 Z340 7),(R Z5490 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R Z6048 u82 82),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,Z3437,(R (R Z4893 u76 76) u127 127)⟩,⟨⟨(R u7 Z720 7),(R (R Z5576 u93 93) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u108 Z2224 108),(R Z6532 u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3757,(R (R Z5010 u102 102) u124 124)⟩,⟨⟨(R (R Z1203 u20 20) u23 23),(R (R Z5661 u102 102) u124 124),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R Z2635 u52 52),Z6892,(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R Z4108 u117 117),Z5249⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5403,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z1692 65),(R (R Z5824 u109 109) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 Z3197 126),(R (R Z4747 u76 76) u117 117)⟩,⟨⟨Z446,(R (R Z5508 u124 124) u127 127),Z446,Z446⟩,⟨(R u7 Z1992 7),Z6168,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3519,(R Z4944 u109 109)⟩,⟨⟨(R u65 Z854 65),(R Z5594 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R Z6720 u68 68) u88 88),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3824,(R Z5041 u127 127)⟩,⟨⟨Z1288,(R (R Z5686 u109 109) u127 127),Z1288,Z1288⟩,⟨Z2738,(R Z7088 u82 82),Z2738,Z2738⟩,Z4256,(R (R Z5288 u109 109) u117 117)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z5436,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨(R u106 Z1758 106),(R Z5851 u127 127),(R u106 Z1758 106),(R u106 Z1758 106)⟩,Z3319,(R (R Z4823 u76 76) u93 93)⟩,⟨⟨(R Z519 u3 3),(R Z5529 u93 93),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u40 Z2041 40),Z6264,(R u40 Z2041 40),(R u40 Z2041 40)⟩,Z3579,(R (R Z4971 u93 93) u109 109)⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),Z5622,(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),(R Z6761 u68 68),(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,Z3868,(R Z5208 u93 93)⟩,⟨⟨(R u92 Z1421 92),(R Z5720 u102 102),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨Z2842,(R Z7241 u88 88),Z2842,Z2842⟩,(R Z4356 u117 117),Z5315⟩⟩,⟨⟨⟨(R Z298 u102 102),(R Z5459 u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u40 Z1831 40),(R (R Z5872 u124 124) u127 127),(R u40 Z1831 40),(R u40 Z1831 40)⟩,Z3372,(R (R Z4848 u76 76) u127 127)⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),(R (R Z5559 u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z6420 u83 83),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,Z3642,Z4993⟩,⟨⟨Z1082,(R Z5641 u124 124),Z1082,Z1082⟩,⟨(R Z2556 u117 117),(R (R Z6831 u68 68) u88 88),(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R (R Z4006 u76 76) u102 102),(R (R Z5231 u93 93) u117 117)⟩,⟨⟨Z1553,(R (R Z5736 u102 102) u124 124),Z1553,Z1553⟩,⟨(R u57 Z2946 57),(R (R Z7567 u83 83) u88 88),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4526 u102 102),(R Z5341 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5370 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u80 Z1642 80),(R Z5807 u117 117),(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R u57 Z3032 57),(R Z4670 u127 127)⟩,⟨⟨Z387,Z5494,Z387,Z387⟩,⟨(R u46 (R u40 Z1926 40) 46),Z6068,(R u46 (R u40 Z1926 40) 46),(R u46 (R u40 Z1926 40) 46)⟩,Z3449,(R (R (R Z4899 u76 76) u117 117) u124 124)⟩,⟨⟨(R u80 Z800 80),(R (R Z5580 u93 93) u127 127),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6592,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,Z3778,(R Z5025 u117 117)⟩,⟨⟨(R (R Z1207 u20 20) u23 23),Z5674,(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨(R u116 Z2645 116),Z6910,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z4192,(R Z5254 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5414 u117 117) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z1700 65),(R (R Z5828 u109 109) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 Z3208 126),(R (R Z4782 u76 76) u124 124)⟩,⟨⟨(R u106 Z473 106),(R (R Z5513 u93 93) u109 109),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u7 Z1997 7),Z6188,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3545,(R Z4955 u102 102)⟩,⟨⟨Z881,(R Z5599 u102 102),Z881,Z881⟩,⟨Z2401,(R (R Z6735 u68 68) u83 83),Z2401,Z2401⟩,Z3830,(R Z5047 u117 117)⟩,⟨⟨(R u92 Z1317 92),(R Z5691 u124 124),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u126 Z2809 126),Z7138,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4294,Z5295⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5440,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1779,(R (R Z5859 u117 117) u127 127),Z1779,Z1779⟩,Z3325,(R Z4833 u76 76)⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R (R Z5534 u93 93) u102 102) u109 109),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u40 Z2047 40),Z6292,(R u40 Z2047 40),(R u40 Z2047 40)⟩,Z3594,(R Z4976 u93 93)⟩,⟨⟨Z1032,(R Z5626 u109 109),Z1032,Z1032⟩,⟨(R u108 (R u80 Z2499 80) 108),(R (R (R Z6793 u68 68) u82 82) u83 83),(R u108 (R u80 Z2499 80) 108),(R u108 (R u80 Z2499 80) 108)⟩,Z3882,Z5215⟩,⟨⟨(R (R u92 (R Z1443 u76 76) 92) u124 124),(R (R Z5724 u102 102) u127 127),(R (R u92 (R Z1443 u76 76) 92) u124 124),(R (R u92 (R Z1443 u76 76) 92) u124 124)⟩,⟨(R (R Z2873 u117 117) u127 127),Z7275,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R (R Z4406 u93 93) u117 117),Z5322⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R Z5463 u102 102) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z5968 u68 68),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,Z3382,(R (R Z4854 u76 76) u102 102)⟩,⟨⟨Z657,(R (R Z5563 u93 93) u109 109),Z657,Z657⟩,⟨Z2202,(R Z6448 u83 83),Z2202,Z2202⟩,Z3658,Z4997⟩,⟨⟨(R (R Z1124 u82 82) u88 88),(R Z5647 u117 117),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6849 u68 68),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,(R Z4022 u76 76),Z5235⟩,⟨⟨Z1559,(R (R Z5743 u102 102) u117 117),Z1559,Z1559⟩,⟨(R u121 Z2956 121),(R Z7615 u83 83),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4550 u102 102) u127 127),Z5347⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5390 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z1663 1),(R (R Z5813 u117 117) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z3059 121),(R (R Z4716 u117 117) u124 124)⟩,⟨⟨(R u1 Z404 1),(R Z5499 u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u40 Z1937 40),Z6108,(R u40 Z1937 40),(R u40 Z1937 40)⟩,Z3495,(R Z4926 u102 102)⟩,⟨⟨(R u80 (R (R Z807 u76 76) u79 79) 80),(R (R Z5584 u93 93) u124 124),(R u80 (R (R Z807 u76 76) u79 79) 80),(R u80 (R (R Z807 u76 76) u79 79) 80)⟩,⟨(R u46 Z2297 46),Z6644,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3787,(R (R Z5032 u109 109) u117 117)⟩,⟨⟨(R u57 Z1245 57),(R Z5678 u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u116 Z2698 116),Z6925,(R u116 Z2698 116),(R u116 Z2698 116)⟩,(R Z4224 u109 109),(R Z5261 u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5424 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1715,(R (R Z5832 u109 109) u117 117),Z1715,Z1715⟩,(R (R Z3233 u61 61) u64 64),(R (R Z4791 u76 76) u109 109)⟩,⟨⟨(R u106 Z486 106),(R (R Z5519 u93 93) u124 124),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u71 Z2021 71),Z6212,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3563,Z4960⟩,⟨⟨(R Z885 u20 20),(R Z5603 u102 102),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2413,(R Z6741 u68 68),Z2413,Z2413⟩,Z3858,(R Z5055 u127 127)⟩,⟨⟨Z1355,(R Z5698 u117 117),Z1355,Z1355⟩,⟨Z2825,Z7181,Z2825,Z2825⟩,(R Z4310 u127 127),(R Z5302 u127 127)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5447,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R Z1791 u3 3),(R Z5863 u117 117),(R Z1791 u3 3),(R Z1791 u3 3)⟩,Z3335,(R (R Z4837 u76 76) u127 127)⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z5538 u93 93) u102 102) u117 117),(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨(R u40 Z2053 40),(R Z6368 u82 82),(R u40 Z2053 40),(R u40 Z2053 40)⟩,Z3615,Z4982⟩,⟨⟨(R (R Z1049 u5 5) u23 23),Z5632,(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨(R u57 Z2515 57),(R (R Z6799 u68 68) u82 82),(R u57 Z2515 57),(R u57 Z2515 57)⟩,(R Z3974 u76 76),(R Z5221 u127 127)⟩,⟨⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5728 u102 102) u109 109) u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2878,(R Z7332 u88 88),Z2878,Z2878⟩,Z4434,(R Z5328 u93 93)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z5480 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1876,(R (R Z5988 u68 68) u88 88),Z1876,Z1876⟩,Z3388,(R (R (R Z4858 u76 76) u102 102) u127 127)⟩,⟨⟨(R u80 Z681 80),(R (R Z5568 u93 93) u117 117),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z2208,Z6468,Z2208,Z2208⟩,Z3670,(R Z5001 u127 127)⟩,⟨⟨(R (R Z1128 u82 82) u88 88),(R (R Z5652 u124 124) u127 127),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2613,(R Z6857 u68 68),Z2613,Z2613⟩,(R (R Z4042 u76 76) u124 124),Z5240⟩,⟨⟨Z1566,(R (R Z5747 u102 102) u117 117),Z1566,Z1566⟩,⟨(R u121 Z2960 121),(R Z7698 u88 88),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4614 u124 124),(R Z5352 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5362 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5793 u109 109),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u57 Z3019 57),Z7779,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4644 u109 109) u124 124)⟩,⟨⟨(R u7 Z335 7),(R (R Z5487 u109 109) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1894 u5 5),(R Z6020 u68 68),(R Z1894 u5 5),(R Z1894 u5 5)⟩,Z3425,(R Z4889 u76 76)⟩,⟨⟨(R Z703 u110 110),(R (R Z5573 u93 93) u117 117),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u108 Z2216 108),(R Z6508 u88 88),(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3750,(R Z5007 u102 102)⟩,⟨⟨Z1197,(R Z5658 u102 102),Z1197,Z1197⟩,⟨Z2632,(R Z6871 u68 68),Z2632,Z2632⟩,(R Z4078 u102 102),(R Z5245 u124 124)⟩⟩,⟨⟨⟨Z35,Z5398,Z35,Z35⟩,⟨(R u1 Z1674 1),(R Z5820 u109 109),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z4740 u76 76) u102 102)⟩,⟨⟨(R u65 Z430 65),(R (R Z5505 u117 117) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z6144,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,Z3505,Z4934⟩,⟨⟨(R u1 Z823 1),(R Z5590 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6714 u68 68),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3806,(R Z5038 u117 117)⟩,⟨⟨(R u121 Z1276 121),(R (R Z5683 u109 109) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u116 (R u84 Z2711 84) 116),Z7009,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,(R Z4246 u124 124),Z5279⟩⟩,⟨⟨⟨Z159,Z5431,Z159,Z159⟩,⟨(R u106 Z1740 106),(R (R (R Z5837 u109 109) u124 124) u127 127),(R u106 Z1740 106),(R u106 Z1740 106)⟩,(R (R Z3315 u124 124) u127 127),(R (R Z4817 u76 76) u93 93)⟩,⟨⟨Z503,(R Z5525 u93 93),Z503,Z503⟩,⟨(R u40 Z2033 40),Z6248,(R u40 Z2033 40),(R u40 Z2033 40)⟩,Z3572,(R Z4965 u127 127)⟩,⟨⟨Z932,Z5619,Z932,Z932⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z6755 u68 68),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3863,Z5203⟩,⟨⟨(R Z1365 u28 28),(R (R Z5717 u102 102) u109 109),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2836,(R Z7224 u83 83),Z2836,Z2836⟩,Z4342,(R (R Z5309 u117 117) u127 127)⟩⟩,⟨⟨⟨(R Z295 u102 102),(R (R Z5456 u102 102) u109 109),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u40 Z1819 40),(R (R Z5869 u117 117) u124 124),(R u40 Z1819 40),(R u40 Z1819 40)⟩,Z3352,(R (R Z4845 u76 76) u117 117)⟩,⟨⟨(R Z620 u5 5),(R Z5553 u93 93),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R u57 Z2099 57),(R Z6404 u83 83),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3632,Z4988⟩,⟨⟨Z1076,Z5638,Z1076,Z1076⟩,⟨(R u121 Z2542 121),(R Z6821 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z3992 u76 76),(R (R Z5227 u93 93) u109 109)⟩,⟨⟨(R u126 Z1544 126),(R Z5733 u102 102),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2928 u88 88) u104 104),(R Z7532 u82 82),(R (R Z2928 u88 88) u104 104),(R (R Z2928 u88 88) u104 104)⟩,(R Z4506 u124 124),(R Z5335 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5367 u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5802,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,(R u57 Z3029 57),Z4662⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z5491,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R Z6052 u83 83),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,Z3443,(R (R Z4894 u76 76) u117 117)⟩,⟨⟨(R u7 Z722 7),(R (R Z5577 u93 93) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z2233,Z6572,Z2233,Z2233⟩,Z3763,(R (R Z5011 u102 102) u127 127)⟩,⟨⟨(R (R Z1204 u20 20) u23 23),(R (R Z5662 u102 102) u127 127),(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,⟨(R Z2637 u52 52),(R Z6903 u82 82),(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R Z4116 u124 124),(R Z5250 u109 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5407 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z1694 65),(R Z5825 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 Z3199 126),(R Z4768 u76 76)⟩,⟨⟨Z452,(R Z5509 u93 93),Z452,Z452⟩,⟨(R u7 Z1993 7),Z6172,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3521,Z4945⟩,⟨⟨(R u65 Z856 65),Z5595,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6723 u68 68),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3825,Z5042⟩,⟨⟨Z1296,Z5687,Z1296,Z1296⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7100 u83 83),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4260 u93 93),(R Z5289 u109 109)⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u20 20),Z5437,(R (R Z166 u3 3) u20 20),(R (R Z166 u3 3) u20 20)⟩,⟨(R Z1761 u102 102),Z5854,(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z3320,(R (R (R Z4824 u76 76) u93 93) u124 124)⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R Z5530 u93 93) u124 124),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u40 Z2042 40),Z6268,(R u40 Z2042 40),(R u40 Z2042 40)⟩,Z3589,(R Z4972 u93 93)⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R Z5623 u124 124),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z2454,(R Z6771 u68 68),Z2454,Z2454⟩,Z3875,Z5209⟩,⟨⟨(R u92 (R u84 Z1422 84) 92),(R (R Z5721 u102 102) u117 117),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R Z2848 u23 23),Z7258,(R Z2848 u23 23),(R Z2848 u23 23)⟩,Z4358,(R Z5316 u102 102)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5460 u102 102) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5956 u68 68),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,Z3373,(R (R (R Z4851 u76 76) u102 102) u109 109)⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z5560 u93 93) u109 109),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z6424 u83 83),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3645,(R Z4994 u109 109)⟩,⟨⟨Z1088,(R Z5642 u127 127),Z1088,Z1088⟩,⟨Z2560,(R (R Z6832 u68 68) u88 88),Z2560,Z2560⟩,(R Z4014 u76 76),(R Z5232 u93 93)⟩,⟨⟨Z1554,(R (R Z5737 u102 102) u127 127),Z1554,Z1554⟩,⟨(R u57 Z2947 57),(R Z7598 u83 83),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4532 u102 102),Z5343⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5372 u102 102) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u92 (R u80 Z1644 80) 92),Z5808,(R u92 (R u80 Z1644 80) 92),(R u92 (R u80 Z1644 80) 92)⟩,(R u57 Z3033 57),(R Z4686 u124 124)⟩,⟨⟨(R u1 Z389 1),(R Z5495 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u40 Z1928 40),Z6092,(R u40 Z1928 40),(R u40 Z1928 40)⟩,Z3488,(R (R Z4901 u76 76) u124 124)⟩,⟨⟨(R u80 Z804 80),(R (R Z5581 u93 93) u117 117),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6600,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,Z3780,(R Z5028 u127 127)⟩,⟨⟨Z1235,Z5675,Z1235,Z1235⟩,⟨(R u116 Z2647 116),(R Z6918 u82 82),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z4196,(R Z5256 u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5419 u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z1701 65),(R Z5829 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R (R Z4783 u76 76) u127 127)⟩,⟨⟨(R u106 Z476 106),(R Z5514 u93 93),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u71 Z2016 71),(R Z6192 u88 88),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3546,Z4957⟩,⟨⟨Z882,(R (R Z5600 u102 102) u109 109),Z882,Z882⟩,⟨Z2402,(R (R Z6737 u68 68) u88 88),Z2402,Z2402⟩,Z3833,(R Z5051 u117 117)⟩,⟨⟨(R u92 Z1326 92),(R Z5692 u127 127),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u126 Z2813 126),Z7145,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4298 u117 117),(R Z5297 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5441 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1787 u3 3),(R Z5860 u124 124),(R Z1787 u3 3),(R Z1787 u3 3)⟩,Z3326,(R (R Z4834 u76 76) u117 117)⟩,⟨⟨Z548,(R (R Z5535 u93 93) u102 102),Z548,Z548⟩,⟨(R u40 Z2048 40),(R (R Z6352 u82 82) u83 83),(R u40 Z2048 40),(R u40 Z2048 40)⟩,Z3596,(R (R Z4977 u93 93) u124 124)⟩,⟨⟨(R (R Z1044 u5 5) u23 23),(R (R Z5628 u109 109) u117 117),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨Z2507,(R (R Z6794 u68 68) u82 82),Z2507,Z2507⟩,Z3883,Z5216⟩,⟨⟨Z1458,(R (R Z5725 u102 102) u109 109),Z1458,Z1458⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7308 u82 82),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R (R Z4408 u93 93) u117 117),(R Z5323 u117 117)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5475,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R Z5976 u68 68) u82 82),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,Z3384,(R (R (R Z4855 u76 76) u102 102) u117 117)⟩,⟨⟨(R u46 Z659 46),(R (R (R Z5564 u93 93) u109 109) u124 124),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z2204,(R Z6452 u88 88),Z2204,Z2204⟩,Z3661,(R Z4998 u117 117)⟩,⟨⟨(R (R Z1125 u82 82) u88 88),(R (R Z5648 u117 117) u124 124),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6853 u68 68),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,(R Z4030 u76 76),(R Z5236 u102 102)⟩,⟨⟨Z1560,(R Z5744 u102 102),Z1560,Z1560⟩,⟨(R u121 Z2957 121),(R Z7634 u88 88),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4590 u109 109),(R Z5348 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5391 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z1666 1),(R Z5814 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z3060 121),(R (R Z4718 u117 117) u127 127)⟩,⟨⟨(R u1 Z405 1),(R Z5501 u124 124),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u46 (R u40 Z1939 40) 46),(R Z6120 u83 83),(R u46 (R u40 Z1939 40) 46),(R u46 (R u40 Z1939 40) 46)⟩,Z3498,Z4928⟩,⟨⟨(R u80 (R (R Z809 u76 76) u79 79) 80),(R (R Z5585 u93 93) u127 127),(R u80 (R (R Z809 u76 76) u79 79) 80),(R u80 (R (R Z809 u76 76) u79 79) 80)⟩,⟨(R u46 Z2299 46),Z6652,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3789,(R Z5033 u109 109)⟩,⟨⟨(R u57 Z1248 57),(R Z5679 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6959 u83 83),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z4228,(R Z5263 u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5425 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1718,(R (R (R Z5833 u109 109) u117 117) u124 124),Z1718,Z1718⟩,(R (R Z3234 u61 61) u64 64),(R Z4801 u76 76)⟩,⟨⟨(R Z487 u76 76),(R (R Z5520 u93 93) u127 127),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u71 Z2022 71),Z6224,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3564,Z4961⟩,⟨⟨(R Z886 u20 20),(R (R Z5604 u102 102) u117 117),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z2418,(R Z6745 u68 68),Z2418,Z2418⟩,Z3859,(R (R Z5056 u124 124) u127 127)⟩,⟨⟨Z1358,Z5699,Z1358,Z1358⟩,⟨Z2826,(R Z7203 u82 82),Z2826,Z2826⟩,(R Z4316 u93 93),(R Z5303 u117 117)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5448,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1805,(R (R Z5864 u117 117) u124 124),Z1805,Z1805⟩,Z3337,(R (R Z4838 u76 76) u102 102)⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R (R Z5539 u93 93) u102 102),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R u40 Z2055 40),(R Z6376 u82 82),(R u40 Z2055 40),(R u40 Z2055 40)⟩,Z3616,Z4984⟩,⟨⟨(R Z1072 u117 117),Z5633,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2518 57),(R (R Z6810 u68 68) u83 83),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z3982 u76 76),(R Z5222 u93 93)⟩,⟨⟨(R (R Z1471 u30 30) u61 61),(R (R Z5729 u102 102) u109 109),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u40 Z2888 40),Z7334,(R u40 Z2888 40),(R u40 Z2888 40)⟩,(R Z4456 u117 117),(R (R Z5329 u93 93) u102 102)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z5481 u109 109),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1879,(R Z5996 u68 68),Z1879,Z1879⟩,Z3390,(R (R Z4876 u76 76) u109 109)⟩,⟨⟨Z683,(R Z5569 u93 93),Z683,Z683⟩,⟨(R Z2210 u44 44),Z6472,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3689,(R Z5003 u102 102)⟩,⟨⟨(R u71 Z1169 71),(R Z5654 u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2625,(R Z6860 u68 68),Z2625,Z2625⟩,Z4056,Z5241⟩,⟨⟨Z1569,(R (R (R Z5748 u102 102) u117 117) u124 124),Z1569,Z1569⟩,⟨(R u121 Z2961 121),(R Z7704 u88 88),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4618 u127 127),(R Z5355 u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19204 ok19204)
