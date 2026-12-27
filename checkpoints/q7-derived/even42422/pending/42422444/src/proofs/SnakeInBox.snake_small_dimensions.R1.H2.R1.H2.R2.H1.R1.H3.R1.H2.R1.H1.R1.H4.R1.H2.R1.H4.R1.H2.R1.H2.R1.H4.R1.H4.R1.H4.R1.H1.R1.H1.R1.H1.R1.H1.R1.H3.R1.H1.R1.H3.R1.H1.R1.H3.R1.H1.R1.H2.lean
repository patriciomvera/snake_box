import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s26568 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125351036895256) (lf 57349) (lf 57349)) (node (lf 103915460059301) (lf 9372062976718496792620) (lf 103915460059301) (lf 103915460059301)) (node (lf 5973401685) (lf 134699570495500) (lf 5973401685) (lf 5973401685)) (node (lf 3227927) (lf 7969669061156398088212) (lf 3227927) (lf 3227927))) (node (node (lf 81000834017446539126980612) (lf 126454307012636) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9224218816401005428890) (lf 9150449853951027707962) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 59930430971973) (lf 1130507971080994852) (lf 59930430971973) (lf 59930430971973)) (node (lf 3178821) (lf 972859988790296598) (lf 3178821) (lf 3178821))) (node (node (lf 48930482233365) (lf 622646) (lf 48930482233365) (lf 48930482233365)) (node (lf 117111478853827) (lf 9372062987713613070400) (lf 117111478853827) (lf 117111478853827)) (node (lf 15906513073) (lf 134703328591940) (lf 15906513073) (lf 15906513073)) (node (lf 3408249) (lf 104465953275966) (lf 3408249) (lf 3408249))) (node (node (lf 2886000675) (lf 126459138850916) (lf 2886000675) (lf 2886000675)) (node (lf 58829979607107) (lf 125351037190230) (lf 58829979607107) (lf 58829979607107)) (node (lf 1007707) (lf 101164197412872) (lf 1007707) (lf 1007707)) (lf 1144019866924613643))) (node (node (node (lf 1597587) (lf 109956263641112) (lf 1597587) (lf 1597587)) (node (lf 7449485359) (lf 1144019866924613686) (lf 7449485359) (lf 7449485359)) (node (lf 8120901705) (lf 1130496975025029142) (lf 8120901705) (lf 8120901705)) (node (lf 3211553) (lf 6494019607249497178132) (lf 3211553) (lf 3211553))) (node (node (lf 3288473609) (lf 1144000075715231772) (lf 3288473609) (lf 3288473609)) (node (lf 69823216705591) (lf 1116994970223034426) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731273252903) (lf 1130512369261789222) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211601) (lf 882806692772347936) (lf 3211601) (lf 3211601))) (node (node (lf 102265051635858) (lf 12483117114) (lf 102265051635858) (lf 102265051635858)) (node (lf 98531217821732469624815622) (lf 1144024264971305032) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13651140118577370775602) (lf 138003609223256) (lf 13651140118577370775602) (lf 13651140118577370775602)) (node (lf 3383707) (lf 114361557975114) (lf 3383707) (lf 3383707))) (node (node (lf 55528357404707) (lf 1116987273641377836) (lf 55528357404707) (lf 55528357404707)) (node (lf 5302214727) (lf 1117019159478976602) (lf 5302214727) (lf 5302214727)) (node (lf 1810621) (lf 972852293282758664) (lf 1810621) (lf 1810621)) (lf 7114244107))) (node (node (node (lf 13221568645) (lf 116554273030168) (lf 13221568645) (lf 13221568645)) (node (lf 450611) (lf 136347495530550) (lf 450611) (lf 450611)) (node (lf 1810525) (lf 134702523695130) (lf 1810525) (lf 1810525)) (node (lf 3522861) (lf 7969687076654419230742) (lf 3522861) (lf 3522861))) (node (node (lf 7748434236364146507923) (lf 8412616103305648078876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115691389105) (lf 900825485704495168) (lf 106115691389105) (lf 106115691389105)) (node (lf 57731273498697) (lf 138003608846378) (lf 57731273498697) (lf 57731273498697)) (node (lf 3440987) (lf 882806693040783396) (lf 3440987) (lf 3440987))) (node (node (lf 121506840682637) (lf 13422510152) (lf 121506840682637) (lf 121506840682637)) (node (lf 48933166964745) (lf 116555346772044) (lf 48933166964745) (lf 48933166964745)) (node (lf 9224480056518695862450) (lf 5682263782215928414216) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 85767678558219) (lf 936856481612562500) (lf 85767678558219) (lf 85767678558219))) (node (node (lf 88859811120685952352403462) (lf 900814488574951468) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14295916691) (lf 138001058430984) (lf 14295916691) (lf 14295916691)) (node (lf 3227907) (lf 999880490532110348) (lf 3227907) (lf 3227907)) (lf 1035913683047514136))) (node (node (node (lf 9740205143286557491204) (lf 125351439925272) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11437512780695877238806) (lf 136347495645238) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5973352481) (lf 138001058627616) (lf 5973352481) (lf 5973352481)) (node (lf 3359035) (lf 7969786155846221561878) (lf 3359035) (lf 3359035))) (node (node (lf 116558232961156) (lf 11543167020) (lf 116558232961156) (lf 116558232961156)) (node (lf 14161584323) (lf 9371900858127027437632) (lf 14161584323) (lf 14161584323)) (node (lf 7315742765) (lf 134704134553680) (lf 7315742765) (lf 7315742765)) (node (lf 3228009) (lf 936849888703545382) (lf 3228009) (lf 3228009))) (node (node (lf 1826967) (lf 125358553464916) (lf 1826967) (lf 1826967)) (node (lf 119311039013063) (lf 136347495776332) (lf 119311039013063) (lf 119311039013063)) (node (lf 16712130791) (lf 7674566185375712411656) (lf 16712130791) (lf 16712130791)) (lf 105557411676171)) (node (node (lf 102266125508770) (lf 954857686116761644) (lf 102266125508770) (lf 102266125508770)) (node (lf 121510599237829) (lf 1130491476795719692) (lf 121510599237829) (lf 121510599237829)) (node (lf 3178765) (lf 7305631306099873546252) (lf 3178765) (lf 3178765)) (lf 837764092583575576)))) (node (node (node (node (lf 548869) (lf 864793387331960856) (lf 548869) (lf 548869)) (node (lf 97318390243469) (lf 102260621656118) (lf 97318390243469) (lf 97318390243469)) (node (lf 5973401673) (lf 1130491477332590612) (lf 5973401673) (lf 5973401673)) (node (lf 3408153) (lf 7305604288900155785236) (lf 3408153) (lf 3408153))) (node (node (lf 11543879812) (lf 774704903586414620) (lf 11543879812) (lf 11543879812)) (node (lf 12685107357) (lf 900822186095870010) (lf 12685107357) (lf 12685107357)) (node (lf 13134568226422340206628) (lf 1103500666968145956) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3342661) (lf 828750302701420570) (lf 3342661) (lf 3342661))) (node (node (lf 10330573011789929414664) (lf 15301640246) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 117111478853765) (lf 1026930672914759752) (lf 117111478853765) (lf 117111478853765)) (node (lf 15973613744) (lf 138003609075782) (lf 15973613744) (lf 15973613744)) (node (lf 3506553) (lf 104465953521726) (lf 3506553) (lf 3506553))) (node (node (lf 11208532131) (lf 15435907174) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921925) (lf 125351439925334) (lf 44535388921925) (lf 44535388921925)) (node (lf 1007725) (lf 7969876220142187741192) (lf 1007725) (lf 1007725)) (lf 6040420363))) (node (node (node (lf 872488965) (lf 1026930672914726936) (lf 872488965) (lf 872488965)) (node (lf 4228243495) (lf 109957203165238) (lf 4228243495) (lf 4228243495)) (node (lf 136903762026697) (lf 1130507970141470742) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162407) (lf 891813891221798932) (lf 3162407) (lf 3162407))) (node (node (lf 5436219409) (lf 837755299711893532) (lf 5436219409) (lf 5436219409)) (node (lf 12953575611) (lf 1144016568389943354) (lf 12953575611) (lf 12953575611)) (node (lf 108203214782563847118798886) (lf 1103500667102363686) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391829) (lf 122058140024864) (lf 3391829) (lf 3391829))) (node (node (lf 15944730714125) (lf 12885524544) (lf 15944730714125) (lf 15944730714125)) (node (lf 126457260597442) (lf 1144024264971337800) (lf 126457260597442) (lf 126457260597442)) (node (lf 2007251) (lf 134706147213416) (lf 2007251) (lf 2007251)) (node (lf 3539327) (lf 114361558171728) (lf 3539327) (lf 3539327))) (node (node (lf 10773348923200854310916) (lf 837764093791649836) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5436465229) (lf 1117018059967381604) (lf 5436465229) (lf 5436465229)) (node (lf 1720444884832141422) (lf 5903624713299868942348) (lf 1720444884832141422) (lf 1720444884832141422)) (lf 136347495645195))) (node (node (node (lf 11074183301) (lf 1144030862041055256) (lf 11074183301) (lf 11074183301)) (node (lf 3959873587) (lf 1035944469373550646) (lf 3959873587) (lf 3959873587)) (node (lf 6241869853) (lf 137999044657178) (lf 6241869853) (lf 6241869853)) (node (lf 3260721) (lf 720658410730946582) (lf 3260721) (lf 3260721))) (node (node (lf 5704425491) (lf 85769021128732) (lf 5704425491) (lf 5704425491)) (node (lf 106115288670369) (lf 105558888251456) (lf 106115288670369) (lf 106115288670369)) (node (lf 1621361843598311496) (lf 1130512369932877872) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3318163) (lf 101166076461092) (lf 3318163) (lf 3318163))) (node (node (lf 8117414157133615939732) (lf 136352864600136) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 44535120437257) (lf 125351037157452) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023543) (lf 7674512142180183867400) (lf 2023543) (lf 2023543)) (node (lf 442379) (lf 936857581124190278) (lf 442379) (lf 442379))) (node (node (lf 1884327) (lf 8486403088396713525292) (lf 1884327) (lf 1884327)) (node (lf 51133264076869) (lf 1130512367248523272) (lf 51133264076869) (lf 51133264076869)) (node (lf 3318163) (lf 6272568601973985820684) (lf 3318163) (lf 3318163)) (lf 12482723864))) (node (node (node (lf 13422895236) (lf 139646433312792) (lf 13422895236) (lf 13422895236)) (node (lf 2031801) (lf 1144039658134208566) (lf 2031801) (lf 2031801)) (node (lf 193519952724000) (lf 134700912427040) (lf 193519952724000) (lf 193519952724000)) (node (lf 3506491) (lf 972878684648833046) (lf 3506491) (lf 3506491))) (node (node (lf 47832447000599) (lf 11543347244) (lf 47832447000599) (lf 47832447000599)) (node (lf 1613893) (lf 1116998268757917760) (lf 1613893) (lf 1613893)) (node (lf 1941733) (lf 16846143672) (lf 1941733) (lf 1941733)) (node (lf 3391851) (lf 1071957877524906022) (lf 3391851) (lf 3391851))) (node (node (lf 35736342732825) (lf 139652204838996) (lf 35736342732825) (lf 35736342732825)) (node (lf 114912455598217) (lf 1026937269984608340) (lf 114912455598217) (lf 114912455598217)) (node (lf 1693419988264484952) (lf 6493992579054663139336) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 6040240139)) (node (node (lf 26941055131661) (lf 94565114232876) (lf 26941055131661) (lf 26941055131661)) (node (lf 9003002018649834406084) (lf 1130494775330652172) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3326221) (lf 765688907433328652) (lf 3326221) (lf 3326221)) (lf 94563771711512)))) (node (node (node (node (lf 286739) (lf 1116994970222805016) (lf 286739) (lf 286739)) (node (lf 8707709976289488486564) (lf 1144016568389681206) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48934106505241) (lf 1103496267847827476) (lf 48934106505241) (lf 48934106505241)) (node (lf 3244315) (lf 7674566191972782178324) (lf 3244315) (lf 3244315))) (node (node (lf 385041) (lf 864776894657511452) (lf 385041) (lf 385041)) (node (lf 864795044787617948) (lf 9371846811632964010042) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1099008066820260004) (lf 1103475378334548006) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3293511) (lf 765696604014723098) (lf 3293511) (lf 3293511))) (node (node (lf 10404224881745549475850) (lf 17046683702) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 954873085387358340) (lf 954873077937373256) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 974931) (lf 138002668585034) (lf 974931) (lf 974931)) (node (lf 3375485) (lf 936856486981271620) (lf 3375485) (lf 3375485))) (node (node (lf 11476983971) (lf 17046683754) (lf 11476983971) (lf 11476983971)) (node (lf 100344827939109294114947140) (lf 1117019159478976598) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2056429) (lf 7969885227341442498568) (lf 2056429) (lf 2056429)) (lf 116554004594699))) (node (node (node (lf 1409392645) (lf 5771984920) (lf 1409392645) (lf 1409392645)) (node (lf 35737416605713) (lf 1117002666804314166) (lf 35737416605713) (lf 35737416605713)) (node (lf 16644776136) (lf 1130522263792844822) (lf 16644776136) (lf 16644776136)) (node (lf 3326247) (lf 101165002719252) (lf 3326247) (lf 3326247))) (node (node (lf 10134659219) (lf 864776896402423836) (lf 10134659219) (lf 10134659219)) (node (lf 139650863194298) (lf 1116994970223198266) (lf 139650863194298) (lf 139650863194298)) (node (lf 131407143297191) (lf 1103512761730449446) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539285) (lf 999907979665391648) (lf 3539285) (lf 3539285))) (node (node (lf 10478164982626875768844) (lf 125357211287616) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 44535120453701) (lf 9371972920119112007752) (lf 44535120453701) (lf 44535120453701)) (node (lf 2023635) (lf 5903588682303826657288) (lf 2023635) (lf 2023635)) (node (lf 5100470283) (lf 14899675240) (lf 5100470283) (lf 5100470283))) (node (node (lf 125355869642914) (lf 9150422824656682041388) (lf 125355869642914) (lf 125355869642914)) (node (lf 1712328) (lf 1130485978969063432) (lf 1712328) (lf 1712328)) (node (lf 1148555360443678942) (lf 6493920523659648335884) (lf 1148555360443678942) (lf 1148555360443678942)) (lf 139646433312779))) (node (node (node (lf 73735) (lf 7114244120) (lf 73735) (lf 73735)) (node (lf 20669939748) (lf 6040502326) (lf 20669939748) (lf 20669939748)) (node (lf 6241820749) (lf 1103472079396962336) (lf 6241820749) (lf 6241820749)) (node (lf 3424565) (lf 7969732112650693017622) (lf 3424565) (lf 3424565))) (node (node (lf 5704458261) (lf 85767947468828) (lf 5704458261) (lf 5704458261)) (node (lf 869298094524989600) (lf 1116998268757835840) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 61030076801099) (lf 1130534360165761072) (lf 61030076801099) (lf 61030076801099)) (node (lf 3490145) (lf 936838889426518052) (lf 3490145) (lf 3490145))) (node (node (lf 1319067) (lf 737356) (lf 1319067) (lf 1319067)) (node (lf 57730333810761) (lf 125351037190220) (lf 57730333810761) (lf 57730333810761)) (node (lf 8121147447) (lf 828744803935240200) (lf 8121147447) (lf 8121147447)) (node (lf 737291) (lf 972891875701358672) (lf 737291) (lf 737291))) (node (node (lf 58827831894059) (lf 94563771973676) (lf 58827831894059) (lf 58827831894059)) (node (lf 12544200349672429731908) (lf 138003608567816) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3547567) (lf 7674521151578461880332) (lf 3547567) (lf 3547567)) (lf 14227767320))) (node (node (node (lf 106507) (lf 102265050841116) (lf 106507) (lf 106507)) (node (lf 34638576115739) (lf 136347495776310) (lf 34638576115739) (lf 34638576115739)) (node (lf 7181475939) (lf 137999447556128) (lf 7181475939) (lf 7181475939)) (node (lf 3277119) (lf 882787995303313430) (lf 3277119) (lf 3277119))) (node (node (lf 1237138) (lf 125355869110316) (lf 1237138) (lf 1237138)) (node (lf 55530505183301) (lf 105560230543424) (lf 55530505183301) (lf 55530505183301)) (node (lf 69826438324327) (lf 1130512370872401982) (lf 69826438324327) (lf 69826438324327)) (node (lf 3342703) (lf 855785095679164458) (lf 3342703) (lf 3342703))) (node (node (lf 2214797329) (lf 868438) (lf 2214797329) (lf 2214797329)) (node (lf 936859236700815496) (lf 1026937269984641108) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 136905775325369) (lf 7969741112153366380552) (lf 136905775325369) (lf 136905775325369)) (lf 954865381221548043)) (node (node (lf 59926672416781) (lf 94565114265644) (lf 59926672416781) (lf 59926672416781)) (node (lf 9003002018649834291348) (lf 101164466003980) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260687) (lf 936849886958714892) (lf 3260687) (lf 3260687)) (lf 94565113888792)))) (node (node (node (node (lf 1204357) (lf 1026926274868150296) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488437388) (lf 105559156588598) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5973385241) (lf 1130488178931875862) (lf 5973385241) (lf 5973385241)) (node (lf 3440925) (lf 6493992585651732906004) (lf 3440925) (lf 3440925))) (node (node (lf 2214731789) (lf 85767947206684) (lf 2214731789) (lf 2214731789)) (node (lf 69823350956091) (lf 1116994970222952506) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892455) (lf 101166210834470) (lf 1892455) (lf 1892455)) (node (lf 3342667) (lf 738678306798600224) (lf 3342667) (lf 3342667))) (node (node (lf 10537361555) (lf 116560715481146) (lf 10537361555) (lf 10537361555)) (node (lf 1630279) (lf 109957203279944) (lf 1630279) (lf 1630279)) (node (lf 1007667) (lf 134706147213386) (lf 1007667) (lf 1007667)) (node (lf 3473789) (lf 972886383511928902) (lf 3473789) (lf 3473789))) (node (node (lf 15235113123) (lf 954857684640120876) (lf 15235113123) (lf 15235113123)) (node (lf 100344827939109294114897932) (lf 125351439925338) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2007261) (lf 7969930263337716285448) (lf 2007261) (lf 2007261)) (lf 1117009263874179079))) (node (node (node (lf 4630683653) (lf 7114162200) (lf 4630683653) (lf 4630683653)) (node (lf 1369129474381430800) (lf 6040420406) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 12765696388745191374922) (lf 1130493676758532122) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3309867) (lf 891794097059708948) (lf 3309867) (lf 3309867))) (node (node (lf 10403111059) (lf 9150449837458353291292) (lf 10403111059) (lf 10403111059)) (node (lf 175926223028256) (lf 7822320312737077985344) (lf 175926223028256) (lf 175926223028256)) (node (lf 1108012517094375590) (lf 1130507971483648042) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3490135) (lf 828753601907441700) (lf 3490135) (lf 3490135))) (node (node (lf 121506572230797) (lf 139650862661696) (lf 121506572230797) (lf 121506572230797)) (node (lf 48933703852103) (lf 9372062992111659581512) (lf 48933703852103) (lf 48933703852103)) (node (lf 2056371) (lf 7231754255613330292744) (lf 2056371) (lf 2056371)) (node (lf 136347495104523) (lf 7969885260326791331908) (lf 136347495104523) (lf 136347495104523))) (node (node (lf 1368103) (lf 864785692495446060) (lf 1368103) (lf 1368103)) (node (lf 6107619411) (lf 1130494775062216712) (lf 6107619411) (lf 6107619411)) (node (lf 3162371) (lf 7305577262904345001996) (lf 3162371) (lf 3162371)) (lf 954848888546885656))) (node (node (node (lf 1122313) (lf 7114276888) (lf 1122313) (lf 1122313)) (node (lf 34638307680279) (lf 139646433148982) (lf 34638307680279) (lf 34638307680279)) (node (lf 14832795804) (lf 1130496975696117792) (lf 14832795804) (lf 14832795804)) (node (lf 3359031) (lf 7969741119849947774998) (lf 3359031) (lf 3359031))) (node (node (lf 117108525670547) (lf 1035913683316555804) (lf 117108525670547) (lf 117108525670547)) (node (lf 5033746499) (lf 8412670166292385923136) (lf 5033746499) (lf 5033746499)) (node (lf 109412288167125515646877738) (lf 134703463465030) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3457381) (lf 855785095410728998) (lf 3457381) (lf 3457381))) (node (node (lf 1269911) (lf 16643981388) (lf 1269911) (lf 1269911)) (node (lf 99135754527527676485877828) (lf 125351439925324) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7986798679) (lf 675614717875765256) (lf 7986798679) (lf 7986798679)) (lf 954857684640038919)) (node (node (lf 90068884532267569981440010) (lf 1116987273641558060) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12544200349672429617172) (lf 1130484879725854732) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3227913) (lf 7305604284502109274124) (lf 3227913) (lf 3227913)) (lf 15435874328))) (node (node (node (lf 1155085) (lf 116558702215196) (lf 1155085) (lf 1155085)) (node (lf 11585104749883086422042) (lf 864793388137316410) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15369789635) (lf 1130494776941264932) (lf 15369789635) (lf 15369789635)) (node (lf 3440961) (lf 7969885235038023893014) (lf 3440961) (lf 3440961))) (node (node (lf 18143619768329) (lf 139649520484396) (lf 18143619768329) (lf 18143619768329)) (node (lf 55530505150469) (lf 9371972915721065496640) (lf 55530505150469) (lf 55530505150469)) (node (lf 17114718439) (lf 138001460822078) (lf 17114718439) (lf 17114718439)) (node (lf 3424627) (lf 936849889374634032) (lf 3424627) (lf 3424627))) (node (node (lf 12886220956) (lf 15435874394) (lf 12886220956) (lf 12886220956)) (node (lf 50033081294923) (lf 9150611997831264501844) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905573990584) (lf 882806691161735176) (lf 136905573990584) (lf 136905573990584)) (lf 102261695397899)) (node (node (lf 11068532857727317475340) (lf 9150611975841031946284) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 103367511405016791359471638) (lf 134699570249740) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3227925) (lf 122055186530316) (lf 3227925) (lf 3227925)) (lf 5100716056))))) (node (node (node (node (node (lf 90117) (lf 126450682740760) (lf 90117) (lf 90117)) (node (lf 95119232770189) (lf 864793387331960886) (lf 95119232770189) (lf 95119232770189)) (node (lf 48934106603593) (lf 1103512759985618956) (lf 48934106603593) (lf 48934106603593)) (node (lf 3277079) (lf 675621314945531924) (lf 3277079) (lf 3277079))) (node (node (lf 95118293049477) (lf 10469851164) (lf 95118293049477) (lf 95118293049477)) (node (lf 9224227823600260169882) (lf 900822185156345914) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 59930430971941) (lf 1103489671851704356) (lf 59930430971941) (lf 59930430971941)) (node (lf 3195205) (lf 999917874599100438) (lf 3195205) (lf 3195205))) (node (node (lf 48929945329673) (lf 14227767350) (lf 48929945329673) (lf 48929945329673)) (node (lf 125907571876035) (lf 954873077803089992) (lf 125907571876035) (lf 125907571876035)) (node (lf 15973843152) (lf 1103512763743715396) (lf 15973843152) (lf 15973843152)) (node (lf 3424633) (lf 936853188446388286) (lf 3424633) (lf 3424633))) (node (node (lf 6644097059) (lf 15301689444) (lf 6644097059) (lf 6644097059)) (node (lf 99739700883462732043010058) (lf 7114276950) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1007675) (lf 7305793433487435923464) (lf 1007675) (lf 1007675)) (lf 954873077803057159))) (node (node (node (lf 1597603) (lf 954873077803057176) (lf 1597603) (lf 1597603)) (node (lf 3154468903) (lf 109956263641142) (lf 3154468903) (lf 3154468903)) (node (lf 5973286937) (lf 1130500273559961622) (lf 5973286937) (lf 5973286937)) (node (lf 3244321) (lf 7969759133148945661972) (lf 3244321) (lf 3244321))) (node (node (lf 5435957257) (lf 7084387479601361141788) (lf 5435957257) (lf 5435957257)) (node (lf 69823216672815) (lf 1026922976333479994) (lf 69823216672815) (lf 69823216672815)) (node (lf 56631493189671) (lf 134701315080230) (lf 56631493189671) (lf 56631493189671)) (node (lf 3244369) (lf 891813892027105312) (lf 3244369) (lf 3244369))) (node (node (lf 1286173) (lf 136351925076026) (lf 1286173) (lf 1286173)) (node (lf 127007083520195) (lf 1026930672914874440) (lf 127007083520195) (lf 127007083520195)) (node (lf 2023669) (lf 118755511042136) (lf 2023669) (lf 2023669)) (node (lf 3408255) (lf 118759604551754) (lf 3408255) (lf 3408255))) (node (node (lf 6778298403) (lf 1144008871808253996) (lf 6778298403) (lf 6778298403)) (node (lf 7449731147) (lf 136347495776346) (lf 7449731147) (lf 7449731147)) (node (lf 1126034063100707004) (lf 122054918340616) (lf 1126034063100707004) (lf 1126034063100707004)) (lf 136347495612427))) (node (node (node (lf 10000375941) (lf 1035944469373550616) (lf 10000375941) (lf 10000375941)) (node (lf 483379) (lf 139646433067062) (lf 483379) (lf 483379)) (node (lf 761947) (lf 1130507970409906202) (lf 761947) (lf 761947)) (node (lf 3178801) (lf 828750302432985110) (lf 3178801) (lf 3178801))) (node (node (lf 1220629) (lf 9150485866255372320796) (lf 1220629) (lf 1220629)) (node (lf 106115691389089) (lf 9150485886046581620800) (lf 106115691389089) (lf 106115691389089)) (node (lf 66527500755017) (lf 138000118644778) (lf 66527500755017) (lf 66527500755017)) (node (lf 3473755) (lf 936849888569327652) (lf 3473755) (lf 3473755))) (node (node (lf 121506572181645) (lf 125357748158536) (lf 121506572181645) (lf 121506572181645)) (node (lf 57729259986953) (lf 1117009263874179148) (lf 57729259986953) (lf 57729259986953)) (node (lf 2040053) (lf 5903624711100845686792) (lf 2040053) (lf 2040053)) (node (lf 85767946993675) (lf 972885278631592004) (lf 85767946993675) (lf 85767946993675))) (node (node (lf 1368226) (lf 7822320301741961707564) (lf 1368226) (lf 1368226)) (node (lf 116562394103954) (lf 1130507969201946632) (lf 116562394103954) (lf 116562394103954)) (node (lf 3252619) (lf 666609717644263436) (lf 3252619) (lf 3252619)) (lf 1116978477548142616))) (node (node (node (lf 9740205143287027277830) (lf 1144039658134208536) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1573049) (lf 139646433181750) (lf 1573049) (lf 1573049)) (node (lf 193520221225040) (lf 1130507970812559392) (lf 193520221225040) (lf 193520221225040)) (node (lf 3391803) (lf 855785094336987158) (lf 3391803) (lf 3391803))) (node (node (lf 954848892909928580) (lf 102266124582956) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15235326147) (lf 105559156768832) (lf 15235326147) (lf 15235326147)) (node (lf 7315693645) (lf 138002669437008) (lf 7315693645) (lf 7315693645)) (node (lf 3309929) (lf 972878685722574886) (lf 3309929) (lf 3309929))) (node (node (lf 1827007) (lf 126458065109076) (lf 1827007) (lf 1827007)) (node (lf 114912455614601) (lf 139646433312844) (lf 114912455614601) (lf 114912455614601)) (node (lf 17114783975) (lf 7969714090555602108424) (lf 17114783975) (lf 17114783975)) (lf 5100716039)) (node (node (lf 12483649698) (lf 9150539918246993887276) (lf 12483649698) (lf 12483649698)) (node (lf 121510599237781) (lf 1103472078054785036) (lf 121510599237781) (lf 121510599237781)) (node (lf 3195149) (lf 7969714092754625363980) (lf 3195149) (lf 3195149)) (lf 900814488306286616)))) (node (node (node (node (lf 155655) (lf 900822184887795736) (lf 155655) (lf 155655)) (node (lf 130304007577741) (lf 1035930175722176566) (lf 130304007577741) (lf 130304007577741)) (node (lf 8120901719) (lf 134702523645972) (lf 8120901719) (lf 8120901719)) (node (lf 3490073) (lf 6125039689778361270292) (lf 3490073) (lf 3490073))) (node (node (lf 11544002701) (lf 9150359765465805717532) (lf 11544002701) (lf 11544002701)) (node (lf 12953559213) (lf 8412616119798322495546) (lf 12953559213) (lf 12953559213)) (node (lf 13134568224772871192612) (lf 138003608797220) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3162439) (lf 7305631313796454940698) (lf 3162439) (lf 3162439))) (node (node (lf 10330573015638421454856) (lf 15435874358) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 125907571875973) (lf 1035937872303718472) (lf 125907571875973) (lf 125907571875973)) (node (lf 15839396016) (lf 138001997692998) (lf 15839396016) (lf 15839396016)) (node (lf 3539321) (lf 1071961177267748926) (lf 3539321) (lf 3539321))) (node (node (lf 11476967587) (lf 136354877866086) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921869) (lf 1117018059967332438) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007709) (lf 999906878543134728) (lf 1007709) (lf 1007709)) (lf 125351037075467))) (node (node (node (lf 1409359877) (lf 1117002666804314136) (lf 1409359877) (lf 1409359877)) (node (lf 7449468967) (lf 1026930672914726966) (lf 7449468967) (lf 7449468967)) (node (lf 136354006204616) (lf 1130512368188047382) (lf 136354006204616) (lf 136354006204616)) (node (lf 3227943) (lf 936849887495585812) (lf 3227943) (lf 3227943))) (node (node (lf 1543675923) (lf 9150422815860589019164) (lf 1543675923) (lf 1543675923)) (node (lf 140200686117051) (lf 1026922976736215098) (lf 140200686117051) (lf 140200686117051)) (node (lf 131407143526567) (lf 138003608813606) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424597) (lf 101165808025632) (lf 3424597) (lf 3424597))) (node (node (lf 18143888187405) (lf 116561118134336) (lf 18143888187405) (lf 18143888187405)) (node (lf 15436677319) (lf 8486529204579442917448) (lf 15436677319) (lf 15436677319)) (node (lf 2007219) (lf 138004682096744) (lf 2007219) (lf 2007219)) (node (lf 196615) (lf 122060287705176) (lf 196615) (lf 196615))) (node (node (lf 125905692565667) (lf 837764094731173932) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436448841) (lf 1144039658134257764) (lf 5436448841) (lf 5436448841)) (node (lf 14093884496544902529086) (lf 6051198665889813790732) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 139646433181707))) (node (node (node (lf 13221666949) (lf 6040502296) (lf 13221666949) (lf 13221666949)) (node (lf 12550824099) (lf 116555346772022) (lf 12550824099) (lf 12550824099)) (node (lf 761941) (lf 1130517866014703642) (lf 761941) (lf 761941)) (node (lf 3309873) (lf 6272631657866327261206) (lf 3309873) (lf 3309873))) (node (node (lf 1946361877) (lf 1116978477548535836) (lf 1946361877) (lf 1946361877)) (node (lf 869299194305118384) (lf 105559156686912) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1621361843598295112) (lf 138000521052208) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3375457) (lf 855774096133701668) (lf 3375457) (lf 3375457))) (node (node (lf 8117414157133615939724) (lf 139651399532616) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 57730333745221) (lf 7114244172) (lf 57730333745221) (lf 57730333745221)) (node (lf 8523817079) (lf 7969660047360073564168) (lf 8523817079) (lf 8523817079)) (node (lf 12885426187) (lf 972886378143219782) (lf 12885426187) (lf 12885426187))) (node (node (lf 15436406946) (lf 900814490588217388) (lf 15436406946) (lf 15436406946)) (node (lf 51133264076821) (lf 137997836697608) (lf 51133264076821) (lf 51133264076821)) (node (lf 3350935) (lf 6493929530858903093260) (lf 3350935) (lf 3350935)) (lf 12885426200))) (node (node (node (lf 13422895236) (lf 1144050653250650136) (lf 13422895236) (lf 13422895236)) (node (lf 16644571321) (lf 126450951569462) (lf 16644571321) (lf 16644571321)) (node (lf 1585317652275527712) (lf 137999447310368) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3522875) (lf 122058139942934) (lf 3522875) (lf 3522875))) (node (node (lf 10256632912558071889926) (lf 116559775957036) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 42336097181763) (lf 1144019866924793920) (lf 42336097181763) (lf 42336097181763)) (node (lf 1941677) (lf 16443179112) (lf 1941677) (lf 1941677)) (node (lf 3441003) (lf 999907980068044838) (lf 3441003) (lf 3441003))) (node (node (lf 2214830105) (lf 737366) (lf 2214830105) (lf 2214830105)) (node (lf 119310502109321) (lf 116555346788436) (lf 119310502109321) (lf 119310502109321)) (node (lf 206716307161192) (lf 7969732104954111623176) (lf 206716307161192) (lf 206716307161192)) (lf 139646432886795)) (node (node (lf 24741897609229) (lf 1116987273641639980) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002018649834406036) (lf 1130496974353940492) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3162383) (lf 855785093665898508) (lf 3162383) (lf 3162383)) (lf 94564040146968)))) (node (node (node (node (lf 548883) (lf 1144016568389681176) (lf 548883) (lf 548883)) (node (lf 8707655931444491223180) (lf 900825483422728246) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 66526426882073) (lf 972858891627593748) (lf 66526426882073) (lf 66526426882073)) (node (lf 3277083) (lf 7969714097152671875092) (lf 3277083) (lf 3277083))) (node (node (lf 647215) (lf 900805692213346332) (lf 647215) (lf 647215)) (node (lf 1564735) (lf 102260621803578) (lf 1564735) (lf 1564735)) (node (lf 1099004218327990436) (lf 1130496976098770982) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342663) (lf 792718201778995226) (lf 3342663) (lf 3342663))) (node (node (lf 10404368996933625331722) (lf 105565599039546) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1026930679425286276) (lf 954873078205808712) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 974899) (lf 16846143562) (lf 974899) (lf 974899)) (node (lf 3391869) (lf 972885284000301124) (lf 3391869) (lf 3391869))) (node (node (lf 12013854883) (lf 139654620758136) (lf 12013854883) (lf 12013854883)) (node (lf 100344237589254090412032012) (lf 136347495776342) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2056413) (lf 999907978054778888) (lf 2056413) (lf 2056413)) (lf 116554273030155))) (node (node (node (lf 2483134469) (lf 6040420376) (lf 2483134469) (lf 2483134469)) (node (lf 11215908654132681342992) (lf 1144024264971190326) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 136354006204616) (lf 138003608682518) (lf 136354006204616) (lf 136354006204616)) (node (lf 3195179) (lf 882786895791685652) (lf 3195179) (lf 3195179))) (node (node (lf 10403094675) (lf 8412580074508629049372) (lf 10403094675) (lf 10403094675)) (node (lf 1581121) (lf 1144016568390074426) (lf 1581121) (lf 1581121)) (node (lf 1108016365720846534) (lf 1130534359494672422) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3359063) (lf 891800694129475616) (lf 3359063) (lf 3359063))) (node (node (lf 88521223397517) (lf 126456722931776) (lf 88521223397517) (lf 88521223397517)) (node (lf 48933166964805) (lf 1035937872572366920) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023603) (lf 6051162634893771505672) (lf 2023603) (lf 2023603)) (node (lf 5771558923) (lf 130854232637544) (lf 5771558923) (lf 5771558923))) (node (node (lf 125355399856260) (lf 7379562415175108132908) (lf 125355399856260) (lf 125355399856260)) (node (lf 1728595) (lf 1130488177992351752) (lf 1728595) (lf 1728595)) (node (lf 1148555360443678910) (lf 828743704692031500) (lf 1148555360443678910) (lf 1148555360443678910)) (lf 10469212184))) (node (node (node (lf 188423) (lf 136347495612440) (lf 188423) (lf 188423)) (node (lf 20669939732) (lf 125351037157430) (lf 20669939732) (lf 20669939732)) (node (lf 6241820701) (lf 1130493677161185312) (lf 6241820701) (lf 6241820701)) (node (lf 3473717) (lf 999889287296352278) (lf 3473717) (lf 3473717))) (node (node (lf 5704491029) (lf 1116978477548617756) (lf 5704491029) (lf 5704491029)) (node (lf 1597507) (lf 1144019866924712000) (lf 1597507) (lf 1597507)) (node (lf 61030076604459) (lf 134702926594110) (lf 61030076604459) (lf 61030076604459)) (node (lf 3514795) (lf 828755801064947750) (lf 3514795) (lf 3514795))) (node (node (lf 1319063) (lf 15301640268) (lf 1319063) (lf 1319063)) (node (lf 48933703852041) (lf 7114276940) (lf 48933703852041) (lf 48933703852041)) (node (lf 8523800679) (lf 7305586267904576503816) (lf 8523800679) (lf 8523800679)) (node (lf 15301640203) (lf 122059750178896) (lf 15301640203) (lf 15301640203))) (node (node (lf 90067113590792198824411146) (lf 94564040409132) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12544200349672429731860) (lf 134699302060040) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3383707) (lf 7969669056758351577100) (lf 3383707) (lf 3383707)) (lf 704536))) (node (node (node (lf 221195) (lf 105563585773596) (lf 221195) (lf 221195)) (node (lf 34638576050203) (lf 139646433312822) (lf 34638576050203) (lf 34638576050203)) (node (lf 6778806307) (lf 1103512761327796256) (lf 6778806307) (lf 6778806307)) (node (lf 3350935) (lf 7674728322658879438870) (lf 3350935) (lf 3350935))) (node (node (lf 18143619768341) (lf 126455380754476) (lf 18143619768341) (lf 18143619768341)) (node (lf 42336097181701) (lf 1116998268757950528) (lf 42336097181701) (lf 42336097181701)) (node (lf 61030076833871) (lf 138001460576318) (lf 61030076833871) (lf 61030076833871)) (node (lf 3482023) (lf 972878685991010346) (lf 3482023) (lf 3482023))) (node (node (lf 4362346521) (lf 16643981398) (lf 4362346521) (lf 4362346521)) (node (lf 972888033719779464) (lf 116555346821204) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 136905708437720) (lf 6494019600652427411464) (lf 136905708437720) (lf 136905708437720)) (lf 102260353220619)) (node (node (lf 59926403915789) (lf 1116987273641672748) (lf 59926403915789) (lf 59926403915789)) (node (lf 48934106488855) (lf 1130507969470382092) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293455) (lf 972878683977744396) (lf 3293455) (lf 3293455)) (lf 1116987273641295896)))) (node (node (node (node (lf 1335429) (lf 1035933474257109016) (lf 1335429) (lf 1335429)) (node (lf 3288719403) (lf 1035933474257109046) (lf 3288719403) (lf 3288719403)) (node (lf 66526426865737) (lf 1130491477466808342) (lf 66526426865737) (lf 66526426865737)) (node (lf 3490077) (lf 7969732111551181389844) (lf 3490077) (lf 3490077))) (node (node (lf 3288473613) (lf 1035913683047727132) (lf 3288473613) (lf 3288473613)) (node (lf 69823350956087) (lf 954865381624414266) (lf 69823350956087) (lf 69823350956087)) (node (lf 57731273482279) (lf 138001058676774) (lf 57731273482279) (lf 57731273482279)) (node (lf 3375437) (lf 828753601639006240) (lf 3375437) (lf 3375437))) (node (node (lf 12550643867) (lf 12482986042) (lf 12550643867) (lf 12550643867)) (node (lf 56630687899719) (lf 1026930672914841672) (lf 56630687899719) (lf 56630687899719)) (node (lf 811091) (lf 138004682096714) (lf 811091) (lf 811091)) (node (lf 3506557) (lf 122059079745606) (lf 3506557) (lf 3506557))) (node (node (lf 8338730055520019054755) (lf 94563771793452) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436465227) (lf 1117018059967332442) (lf 5436465227) (lf 5436465227)) (node (lf 2007229) (lf 999913475612999688) (lf 2007229) (lf 2007229)) (lf 1117009263874179083))) (node (node (node (lf 9463472261) (lf 136347495530520) (lf 9463472261) (lf 9463472261)) (node (lf 12953460909) (lf 125351037075510) (lf 12953460909) (lf 12953460909)) (node (lf 12765696388745191374874) (lf 1130494776270176282) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3326251) (lf 936830091722833940) (lf 3326251) (lf 3326251))) (node (node (lf 12013723795) (lf 9371810766343270563868) (lf 12013723795) (lf 12013723795)) (node (lf 175926222913568) (lf 900825484362317888) (lf 175926222913568) (lf 175926222913568)) (node (lf 1108016365720617126) (lf 1130512369530224682) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3539287) (lf 747687705076613156) (lf 3539287) (lf 3539287))) (node (node (lf 88521223348365) (lf 13422395464) (lf 88521223348365) (lf 88521223348365)) (node (lf 57729796874311) (lf 116554004594764) (lf 57729796874311) (lf 57729796874311)) (node (lf 1859795) (lf 630578719588712456) (lf 1859795) (lf 1859795)) (node (lf 10469212167) (lf 891820485338775620) (lf 10469212167) (lf 10469212167))) (node (node (lf 10846928735012479320070) (lf 8486367059599694495788) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6107586627) (lf 1130496974085505032) (lf 6107586627) (lf 6107586627)) (node (lf 3187075) (lf 666609715630997516) (lf 3187075) (lf 3187075)) (lf 85767678558232))) (node (node (node (lf 9739988966106397196292) (lf 136347495645208) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 34638307581975) (lf 125351037190198) (lf 34638307581975) (lf 34638307581975)) (node (lf 2080991) (lf 1130500274231050272) (lf 2080991) (lf 2080991)) (node (lf 3408183) (lf 6494019608349008805910) (lf 3408183) (lf 3408183))) (node (node (lf 117108525670533) (lf 1116978477548781596) (lf 117108525670533) (lf 117108525670533)) (node (lf 5570617411) (lf 8486457142587358347328) (lf 5570617411) (lf 5570617411)) (node (lf 1941613) (lf 138001998348358) (lf 1941613) (lf 1941613)) (node (lf 3506533) (lf 882806693175001126) (lf 3506533) (lf 3506533))) (node (node (lf 1564827) (lf 17046683724) (lf 1564827) (lf 1564827)) (node (lf 114912455614661) (lf 1117018059967332428) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986798647) (lf 5903651732698609958920) (lf 7986798647) (lf 7986798647)) (lf 954857684640038923)) (node (node (lf 102815948431523) (lf 1144008871808434220) (lf 102815948431523) (lf 102815948431523)) (node (lf 119311307530437) (lf 1130485979237498892) (lf 119311307530437) (lf 119311307530437)) (node (lf 3260681) (lf 693631313395269644) (lf 3260681) (lf 3260681)) (lf 868376))) (node (node (node (lf 42334217805837) (lf 10469687324) (lf 42334217805837) (lf 42334217805837)) (node (lf 9224227824150620029098) (lf 864793389076840506) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15369789603) (lf 1103475378200330276) (lf 15369789603) (lf 15369789603)) (node (lf 3506497) (lf 999907978994302998) (lf 3506497) (lf 3506497))) (node (node (lf 48930482233367) (lf 12482723894) (lf 48930482233367) (lf 48930482233367)) (node (lf 97926090784102505085681668) (lf 9371981922920320254016) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17047609574) (lf 1130534361105285182) (lf 17047609574) (lf 17047609574)) (node (lf 3506547) (lf 972878686393663536) (lf 3506547) (lf 3506547))) (node (node (lf 1335331) (lf 868442) (lf 1335331) (lf 1335331)) (node (lf 50032947060803) (lf 1117009263874359380) (lf 50032947060803) (lf 50032947060803)) (node (lf 2056315) (lf 891813890416492552) (lf 2056315) (lf 2056315)) (lf 1116994970222805003)) (node (node (lf 11068532859376786243596) (lf 9371972904725949218860) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12618104419557713690646) (lf 1103496267310956556) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3277077) (lf 5903633724897170210836) (lf 3277077) (lf 3277077)) (lf 116553870131224))))) (node (node (node (node (node (lf 155653) (lf 7113981976) (lf 155653) (lf 155653)) (node (lf 130303739125901) (lf 900822184887795766) (lf 130303739125901) (lf 130303739125901)) (node (lf 66526426882133) (lf 1130534357749841932) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293463) (lf 6125012668180596998164) (lf 3293463) (lf 3293463))) (node (node (lf 94568470126724) (lf 136349911810076) (lf 94568470126724) (lf 94568470126724)) (node (lf 12953559227) (lf 7822320309438543102010) (lf 12953559227) (lf 12953559227)) (node (lf 57731139018789) (lf 1103490771363348516) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227973) (lf 972859989864153110) (lf 3227973) (lf 3227973))) (node (node (lf 48930482233353) (lf 704566) (lf 48930482233353) (lf 48930482233353)) (node (lf 125908377182403) (lf 109956934762568) (lf 125908377182403) (lf 125908377182403)) (node (lf 15973843120) (lf 138001997447238) (lf 15973843120) (lf 15973843120)) (node (lf 3449251) (lf 972881985465417790) (lf 3449251) (lf 3449251))) (node (node (lf 3422904355) (lf 136354743648356) (lf 3422904355) (lf 3422904355)) (node (lf 99740291179273090748661770) (lf 136347495645270) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2089211) (lf 882780298721918984) (lf 2089211) (lf 2089211)) (lf 109957203165195))) (node (node (node (lf 106663500726404) (lf 109956934729752) (lf 106663500726404) (lf 106663500726404)) (node (lf 4228243499) (lf 954873077803057206) (lf 4228243499) (lf 4228243499)) (node (lf 8120901657) (lf 134702523662358) (lf 8120901657) (lf 8120901657)) (node (lf 3277089) (lf 855785094202769428) (lf 3277089) (lf 3277089))) (node (node (lf 3288604689) (lf 7379535384781250838556) (lf 3288604689) (lf 3288604689)) (node (lf 11732417495893935570990) (lf 102261695660090) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 61029808136231) (lf 137999849963558) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342673) (lf 936849888300892192) (lf 3342673) (lf 3342673))) (node (node (lf 18143888236565) (lf 139650460008506) (lf 18143888236565) (lf 18143888236565)) (node (lf 13423403202) (lf 109958277054536) (lf 13423403202) (lf 13423403202)) (node (lf 2056437) (lf 16846143592) (lf 2056437) (lf 2056437)) (node (lf 3441023) (lf 12348883018) (lf 3441023) (lf 3441023))) (node (node (lf 6778363941) (lf 7084387488397454164012) (lf 6778363941) (lf 6778363941)) (node (lf 7449731143) (lf 139646433312858) (lf 7449731143) (lf 7449731143)) (node (lf 2089087) (lf 5534689831825006821388) (lf 2089087) (lf 2089087)) (lf 125351037190155))) (node (node (node (lf 11074117765) (lf 116555346771992) (lf 11074117765) (lf 11074117765)) (node (lf 417827) (lf 116554004594742) (lf 417827) (lf 417827)) (node (lf 6241869909) (lf 1130511268944838682) (lf 6241869909) (lf 6241869909)) (node (lf 3211569) (lf 7674566193072293806102) (lf 3211569) (lf 3211569))) (node (node (lf 1677893651) (lf 954848888547278876) (lf 1677893651) (lf 1677893651)) (node (lf 106115691323553) (lf 9371846814931498893376) (lf 106115691323553) (lf 106115691323553)) (node (lf 66527500738633) (lf 1130534359763107882) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490139) (lf 972878685588357156) (lf 3490139) (lf 3490139))) (node (node (lf 6936696433977169445004) (lf 126457259802696) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 48933703852101) (lf 1144030862041055308) (lf 48933703852101) (lf 48933703852101)) (node (lf 2007269) (lf 828743704423596040) (lf 2007269) (lf 2007269)) (node (lf 1116978477548142603) (lf 122058944872516) (lf 1116978477548142603) (lf 1116978477548142603))) (node (node (lf 15436406946) (lf 900814489514475564) (lf 15436406946) (lf 15436406946)) (node (lf 1744981) (lf 1103489669972656136) (lf 1744981) (lf 1744981)) (node (lf 3260675) (lf 8781316788803793485836) (lf 3260675) (lf 3260675)) (lf 11543085080))) (node (node (node (lf 1122436) (lf 1144040757645852696) (lf 1122436) (lf 1122436)) (node (lf 16644571321) (lf 1035953265466703926) (lf 16644571321) (lf 16644571321)) (node (lf 193520221224992) (lf 1103489671583268896) (lf 193520221224992) (lf 193520221224992)) (node (lf 3440955) (lf 882806692101259286) (lf 3440955) (lf 3440955))) (node (node (lf 116558702747780) (lf 105564659515436) (lf 116558702747780) (lf 116558702747780)) (node (lf 14161600707) (lf 1026926274868330560) (lf 14161600707) (lf 14161600707)) (node (lf 7315693613) (lf 134704671424600) (lf 7315693613) (lf 7315693613)) (node (lf 3342697) (lf 122058140074022) (lf 3342697) (lf 3342697))) (node (node (lf 999903581619568790) (lf 14227947604) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 119310502125705) (lf 1144050653250650188) (lf 119310502125705) (lf 119310502125705)) (node (lf 139654621749478) (lf 720650714149552136) (lf 139654621749478) (lf 139654621749478)) (lf 5100716043)) (node (node (lf 1417261) (lf 94564040491052) (lf 1417261) (lf 1417261)) (node (lf 119311307415701) (lf 1130493675819008012) (lf 119311307415701) (lf 119311307415701)) (node (lf 3244301) (lf 828752500785184780) (lf 3244301) (lf 3244301)) (lf 94563100622872)))) (node (node (node (node (lf 286731) (lf 1026922976333217816) (lf 286731) (lf 286731)) (node (lf 130303739076749) (lf 102261695397942) (lf 130303739076749) (lf 130303739076749)) (node (lf 5973401625) (lf 1130507970007253012) (lf 5973401625) (lf 5973401625)) (node (lf 3162395) (lf 828750302298767380) (lf 3162395) (lf 3162395))) (node (node (lf 94568470126724) (lf 9371720694350722990108) (lf 94568470126724) (lf 94568470126724)) (node (lf 12953559197) (lf 900822187169611834) (lf 12953559197) (lf 12953559197)) (node (lf 125909316706469) (lf 134701181108260) (lf 125909316706469) (lf 125909316706469)) (node (lf 3211591) (lf 720660607740936218) (lf 3211591) (lf 3211591))) (node (node (lf 1269787) (lf 868406) (lf 1269787) (lf 1269787)) (node (lf 125908377182341) (lf 109958276939848) (lf 125908377182341) (lf 125908377182341)) (node (lf 1007735) (lf 1103512763877933126) (lf 1007735) (lf 1007735)) (node (lf 3187075) (lf 891820490707484740) (lf 3187075) (lf 3187075))) (node (node (lf 12013838499) (lf 139653412798566) (lf 12013838499) (lf 12013838499)) (node (lf 42336231399437) (lf 1144039658134208598) (lf 42336231399437) (lf 42336231399437)) (node (lf 893021) (lf 882780300735184904) (lf 893021) (lf 893021)) (lf 7114162187))) (node (node (node (lf 2483101701) (lf 1144024264971190296) (lf 2483101701) (lf 2483101701)) (node (lf 7449600047) (lf 1035937872303685686) (lf 7449600047) (lf 7449600047)) (node (lf 14564360392) (lf 137998776221718) (lf 14564360392) (lf 14564360392)) (node (lf 3260711) (lf 972878684514615316) (lf 3260711) (lf 3260711))) (node (node (lf 1812111379) (lf 864776895462899740) (lf 1812111379) (lf 1812111379)) (node (lf 17114341567) (lf 1035930175990972474) (lf 17114341567) (lf 17114341567)) (node (lf 135805726941383) (lf 134701315325990) (lf 135805726941383) (lf 135805726941383)) (node (lf 3473749) (lf 7674728328156437577760) (lf 3473749) (lf 3473749))) (node (node (lf 10478164982626875818004) (lf 12885606464) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 15436669122) (lf 1026930673317609544) (lf 15436669122) (lf 15436669122)) (node (lf 2056439) (lf 5460866824533992112136) (lf 2056439) (lf 2056439)) (node (lf 196619) (lf 118759604682840) (lf 196619) (lf 196619))) (node (node (lf 125905692565637) (lf 8486340038001930223660) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436448785) (lf 1144050653250650218) (lf 5436448785) (lf 5436448785)) (node (lf 1720444884832141374) (lf 6124985642184786214924) (lf 1720444884832141374) (lf 1720444884832141374)) (lf 125351439925259))) (node (node (node (lf 13221798021) (lf 125351037157400) (lf 13221798021) (lf 13221798021)) (node (lf 12550824083) (lf 1117009263874179126) (lf 12550824083) (lf 12550824083)) (node (lf 761933) (lf 138003608715290) (lf 761933) (lf 761933)) (node (lf 3375413) (lf 6493992586751244533782) (lf 3375413) (lf 3375413))) (node (node (lf 46731190542357) (lf 1144000075715411996) (lf 46731190542357) (lf 46731190542357)) (node (lf 869299194305118368) (lf 1026926274868248640) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 61030211084363) (lf 138003608895536) (lf 61030211084363) (lf 61030211084363)) (node (lf 3408225) (lf 891802893152731172) (lf 3408225) (lf 3408225))) (node (node (lf 8117414155484147122316) (lf 14227767372) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 48933166948361) (lf 136347495612492) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121147495) (lf 666607518621007880) (lf 8121147495) (lf 8121147495)) (node (lf 622603) (lf 122059079090246) (lf 622603) (lf 622603))) (node (node (lf 1400875) (lf 9150485875051465343020) (lf 1400875) (lf 1400875)) (node (lf 48933972254741) (lf 1130517864806744072) (lf 48933972254741) (lf 48933972254741)) (node (lf 3449251) (lf 7231799293808627335180) (lf 3449251) (lf 3449251)) (lf 13422362648))) (node (node (node (lf 1638537) (lf 94568469331996) (lf 1638537) (lf 1638537)) (node (lf 16644571321) (lf 1117019159478976566) (lf 16644571321) (lf 16644571321)) (node (lf 1859683) (lf 1130517866417356832) (lf 1859683) (lf 1859683)) (node (lf 3162431) (lf 101165136936982) (lf 3162431) (lf 3162431))) (node (node (lf 10256777044238889312262) (lf 11543429164) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 55530505150531) (lf 1026926274868363328) (lf 55530505150531) (lf 55530505150531)) (node (lf 15906676909) (lf 134706147819630) (lf 15906676909) (lf 15906676909)) (node (lf 3457387) (lf 122056931606566) (lf 3457387) (lf 3457387))) (node (node (lf 2214830097) (lf 15301640278) (lf 2214830097) (lf 2214830097)) (node (lf 119311039013001) (lf 1117009263874195540) (lf 119311039013001) (lf 119311039013001)) (node (lf 206716307161176) (lf 738665112659066888) (lf 206716307161176) (lf 206716307161176)) (lf 864793387331960843)) (node (node (lf 26941055082509) (lf 1144008871808516140) (lf 26941055082509) (lf 26941055082509)) (node (lf 9002984002601856041108) (lf 1130500272888872972) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3211535) (lf 882806691430170636) (lf 3211535) (lf 3211535)) (lf 1026915279751708696)))) (node (node (node (node (lf 548899) (lf 954868679756480536) (lf 548899) (lf 548899)) (node (lf 8707709976289488486540) (lf 105558217064502) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5973385289) (lf 138003608666132) (lf 5973385289) (lf 5973385289)) (node (lf 3293467) (lf 720657311219318804) (lf 3293467) (lf 3293467))) (node (node (lf 9961593105863934033926) (lf 85767007682588) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 35738356244535) (lf 1026922976333365306) (lf 35738356244535) (lf 35738356244535)) (node (lf 9003074083391570215076) (lf 1130500274633703462) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457353) (lf 855768596562296858) (lf 3457353) (lf 3457353))) (node (node (lf 10404369013426366930954) (lf 109963645616186) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1026937276495052932) (lf 954873079279550536) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1007715) (lf 16442523722) (lf 1007715) (lf 1007715)) (node (lf 3416479) (lf 107764488405060) (lf 3416479) (lf 3416479))) (node (node (lf 15235080355) (lf 900814488306368556) (lf 15235080355) (lf 15235080355)) (node (lf 100344827939109294114947084) (lf 139646433312854) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056381) (lf 891787499989942280) (lf 2056381) (lf 2056381)) (lf 1026937269984591883))) (node (node (node (lf 4630618117) (lf 125351037075480) (lf 4630618117) (lf 4630618117)) (node (lf 1369121227842879504) (lf 116553870311478) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 51133398212635) (lf 1130534358420930582) (lf 51133398212635) (lf 51133398212635)) (node (lf 3244331) (lf 7674728321559367811092) (lf 3244331) (lf 3244331))) (node (node (lf 12013707411) (lf 8486367050803601473564) (lf 12013707411) (lf 12013707411)) (node (lf 35738356162593) (lf 9372062984415078187066) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108016365720846502) (lf 1130500274902138922) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3408215) (lf 936836690403262496) (lf 3408215) (lf 3408215))) (node (node (lf 86322065875085) (lf 12885770304) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729259987013) (lf 1117002666804592712) (lf 57729259987013) (lf 57729259987013)) (node (lf 2056419) (lf 6272523563778688778248) (lf 2056419) (lf 2056419)) (node (lf 6039994379) (lf 122058541973566) (lf 6039994379) (lf 6039994379))) (node (node (lf 1026915284114751620) (lf 864785691555921964) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5839167571) (lf 1130491476527284232) (lf 5839167571) (lf 5839167571)) (node (lf 1148555360443547838) (lf 7010429357724455305228) (lf 1148555360443547838) (lf 1148555360443547838)) (lf 85765531074584))) (node (node (node (lf 319495) (lf 139646433148952) (lf 319495) (lf 319495)) (node (lf 169328146415636) (lf 7114244150) (lf 169328146415636) (lf 169328146415636)) (node (lf 6241755165) (lf 1130494776672829472) (lf 6241755165) (lf 6241755165)) (node (lf 3506485) (lf 738672809240461334) (lf 3506485) (lf 3506485))) (node (node (lf 5704425477) (lf 1026906483659063324) (lf 5704425477) (lf 5704425477)) (node (lf 4765294659) (lf 954868679890862144) (lf 4765294659) (lf 4765294659)) (node (lf 109412288176133265261609034) (lf 138001461477438) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3391845) (lf 765703201084489766) (lf 3391845) (lf 3391845))) (node (node (lf 1564833) (lf 15435874380) (lf 1564833) (lf 1564833)) (node (lf 57729796874249) (lf 136347495645260) (lf 57729796874249) (lf 57729796874249)) (node (lf 8523800663) (lf 7674521149379438624776) (lf 8523800663) (lf 8523800663)) (node (lf 16643981323) (lf 130856782774376) (lf 16643981323) (lf 16643981323))) (node (node (lf 90068884478223274941366282) (lf 1026915279751970860) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12544182333624451366932) (lf 137997836943368) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3178761) (lf 6125012663782550487052) (lf 3178761) (lf 3178761)) (lf 737304))) (node (node (node (lf 352267) (lf 109961632350236) (lf 352267) (lf 352267)) (node (lf 11585104751532957909034) (lf 1144050653250650166) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7181492323) (lf 1130534359092019232) (lf 7181492323) (lf 7181492323)) (node (lf 3375425) (lf 7969876227838769135638) (lf 3375425) (lf 3375425))) (node (node (lf 13745439023113) (lf 11543593004) (lf 13745439023113) (lf 13745439023113)) (node (lf 55531042054213) (lf 1144019866924826688) (lf 55531042054213) (lf 55531042054213)) (node (lf 69826438324303) (lf 1130517868430622782) (lf 69826438324303) (lf 69826438324303)) (node (lf 3359091) (lf 855777392655319082) (lf 3359091) (lf 3359091))) (node (node (lf 10625612834976674545680) (lf 17046683734) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 972891882211819656) (lf 1117009263874228308) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 136905708437688) (lf 7969759126551875895304) (lf 136905708437688) (lf 136905708437688)) (lf 102260621656075)) (node (node (lf 11068532859376786292772) (lf 1144008871808548908) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12618104419557713788998) (lf 1103489670241091596) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3326223) (lf 101164465848332) (lf 3326223) (lf 3326223)) (lf 102258474139672)))) (node (node (node (node (lf 1597573) (lf 1116998268757737496) (lf 1597573) (lf 1597573)) (node (lf 3288719399) (lf 105560230330422) (lf 3288719399) (lf 3288719399)) (node (lf 48933972287513) (lf 1130493676490096662) (lf 48933972287513) (lf 48933972287513)) (node (lf 3522845) (lf 828753600833699860) (lf 3522845) (lf 3522845))) (node (node (lf 5435957261) (lf 85769020948508) (lf 5435957261) (lf 5435957261)) (node (lf 69823350956079) (lf 9150539925943575281722) (lf 69823350956079) (lf 69823350956079)) (node (lf 61029942616135) (lf 1130507971215212582) (lf 61029942616135) (lf 61029942616135)) (node (lf 3457357) (lf 7969741125347505913888) (lf 3457357) (lf 3457357))) (node (node (lf 102814874558611) (lf 125356808634426) (lf 102814874558611) (lf 102814874558611)) (node (lf 98530627489893313900199942) (lf 109958277021768) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811059) (lf 138003609157712) (lf 811059) (lf 811059)) (node (lf 3539325) (lf 108864000032838) (lf 3539325) (lf 3539325))) (node (node (lf 1351717) (lf 94564040228908) (lf 1351717) (lf 1351717)) (node (lf 5436465223) (lf 1144039658134208602) (lf 5436465223) (lf 5436465223)) (node (lf 1941725) (lf 936823496263729160) (lf 1941725) (lf 1941725)) (lf 1144030862041055243))) (node (node (node (lf 10000343173) (lf 139646433067032) (lf 10000343173) (lf 10000343173)) (node (lf 12886352044) (lf 126450682921014) (lf 12886352044) (lf 12886352044)) (node (lf 12765696388745191309338) (lf 1130496975293464602) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3375405) (lf 999917874464882708) (lf 3375405) (lf 3375405))) (node (node (lf 14161207443) (lf 900805692481929244) (lf 14161207443) (lf 14161207443)) (node (lf 106115691421873) (lf 900825484630753344) (lf 106115691421873) (lf 106115691421873)) (node (lf 9076870067985174806694) (lf 138000118399018) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359067) (lf 792723701350400036) (lf 3359067) (lf 3359067))) (node (node (lf 121506840682645) (lf 116561655005256) (lf 121506840682645) (lf 121506840682645)) (node (lf 44535120453641) (lf 116554273030220) (lf 44535120453641) (lf 44535120453641)) (node (lf 1859763) (lf 7674476113383164837896) (lf 1859763) (lf 1859763)) (node (lf 10469212171) (lf 7969930296323065118788) (lf 10469212171) (lf 10469212171))) (node (node (lf 10847144907794593103878) (lf 864785693569187884) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6107586579) (lf 1130500272620437512) (lf 6107586579) (lf 6107586579)) (node (lf 3195139) (lf 7674512144379207122956) (lf 3195139) (lf 3195139)) (lf 85767946993688))) (node (node (node (lf 79791760533807327459983364) (lf 139646433181720) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 65425170161687) (lf 126450683035702) (lf 65425170161687) (lf 65425170161687)) (node (lf 6241853473) (lf 134702523744288) (lf 6241853473) (lf 6241853473)) (node (lf 3424567) (lf 765694404991467542) (lf 3424567) (lf 3424567))) (node (node (lf 85771907383428) (lf 1144000075715657756) (lf 85771907383428) (lf 85771907383428)) (node (lf 6644392003) (lf 954868681233039424) (lf 6644392003) (lf 6644392003)) (node (lf 7315742821) (lf 16443179082) (lf 7315742821) (lf 7315742821)) (node (lf 3539301) (lf 891813892429758502) (lf 3539301) (lf 3539301))) (node (node (lf 1826971) (lf 14227783764) (lf 1826971) (lf 1826971)) (node (lf 119310502125765) (lf 1144039658134208588) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986667575) (lf 828750301493461000) (lf 7986667575) (lf 7986667575)) (lf 94565113888779)) (node (node (lf 11544125602) (lf 954857684774584364) (lf 11544125602) (lf 11544125602)) (node (lf 121510330785989) (lf 1130488178260787212) (lf 121510330785989) (lf 121510330785989)) (node (lf 3293449) (lf 6125039685380314759180) (lf 3293449) (lf 3293449)) (lf 16643981336))) (node (node (node (lf 80999653353768227677749252) (lf 10469720092) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9224227824150620029082) (lf 8486367067296275890234) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1035953273856082082) (lf 134702523777060) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3522881) (lf 891795196571336726) (lf 3522881) (lf 3522881))) (node (node (lf 48929945346057) (lf 12885426230) (lf 48929945346057) (lf 48929945346057)) (node (lf 97926681079912863791333380) (lf 1116998268758081600) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040960177) (lf 1103496271069052996) (lf 16040960177) (lf 16040960177)) (node (lf 3252619) (lf 882809992917844030) (lf 3252619) (lf 3252619))) (node (node (lf 2617548835) (lf 16643981402) (lf 2617548835) (lf 2617548835)) (node (lf 58829979623499) (lf 1144030862041235540) (lf 58829979623499) (lf 58829979623499)) (node (lf 1040507) (lf 936849886690279432) (lf 1040507) (lf 1040507)) (lf 1144016568389681163)) (node (node (lf 97318390292645) (lf 1116987273641803820) (lf 97318390292645) (lf 97318390292645)) (node (lf 12618104419007622332438) (lf 134705073717260) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3326229) (lf 828744804740546580) (lf 3326229) (lf 3326229)) (lf 5771804696))))) (node (node (node (node (node (lf 286725) (lf 139646432886808) (lf 286725) (lf 286725)) (node (lf 103915728511141) (lf 102259682132022) (lf 103915728511141) (lf 103915728511141)) (node (lf 48934106603545) (lf 1130488178797658132) (lf 48934106603545) (lf 48934106603545)) (node (lf 3326231) (lf 828747003763834900) (lf 3326231) (lf 3326231))) (node (node (lf 10470137988) (lf 139648446742556) (lf 10470137988) (lf 10470137988)) (node (lf 12685107373) (lf 900822185827434554) (lf 12685107373) (lf 12685107373)) (node (lf 13134568226422340206660) (lf 134701180862500) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3260741) (lf 6125039693076896153626) (lf 3260741) (lf 3260741))) (node (node (lf 10330573015638421454868) (lf 737334) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 125908377215173) (lf 109957203198024) (lf 125908377215173) (lf 125908377215173)) (node (lf 130857723101360) (lf 1130517868967493702) (lf 130857723101360) (lf 130857723101360)) (node (lf 3473785) (lf 122058542874686) (lf 3473785) (lf 3473785))) (node (node (lf 6644129827) (lf 139653278580836) (lf 6644129827) (lf 6644129827)) (node (lf 99740291233317385788735498) (lf 139646433181782) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056379) (lf 7674728314962298044424) (lf 2056379) (lf 2056379)) (lf 116553870311435))) (node (node (node (lf 1089541) (lf 109957203165208) (lf 1089541) (lf 1089541)) (node (lf 7449468971) (lf 109956934729782) (lf 7449468971) (lf 7449468971)) (node (lf 66526426767385) (lf 138001058545686) (lf 66526426767385) (lf 66526426767385)) (node (lf 3309861) (lf 882806691967041556) (lf 3309861) (lf 3309861))) (node (node (lf 5436088337) (lf 837755297698627612) (lf 5436088337) (lf 5436088337)) (node (lf 11732696719620923932718) (lf 1116994970223067194) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 108203214782563847118798918) (lf 1130517866820010022) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375445) (lf 972878685319921696) (lf 3375445) (lf 3375445))) (node (node (lf 18143888236557) (lf 109964048269376) (lf 18143888236557) (lf 18143888236557)) (node (lf 126457260597442) (lf 1117002666804461640) (lf 126457260597442) (lf 126457260597442)) (node (lf 2007267) (lf 138004683014254) (lf 2007267) (lf 2007267)) (node (lf 3506559) (lf 972891881070067792) (lf 3506559) (lf 3506559))) (node (node (lf 55528357404677) (lf 7379535393577343860780) (lf 55528357404677) (lf 55528357404677)) (node (lf 1712209) (lf 1144050653250650202) (lf 1712209) (lf 1712209)) (node (lf 69826975227967) (lf 5682263784414951669772) (lf 69826975227967) (lf 69826975227967)) (lf 7114276875))) (node (node (node (lf 13221601413) (lf 1117009263874179096) (lf 13221601413) (lf 13221601413)) (node (lf 417811) (lf 116554273030198) (lf 417811) (lf 417811)) (node (lf 6241869901) (lf 1130512368456482842) (lf 6241869901) (lf 6241869901)) (node (lf 3244337) (lf 7969714098252183502870) (lf 3244337) (lf 3244337))) (node (node (lf 1946329107) (lf 1026906483658948636) (lf 1946329107) (lf 1946329107)) (node (lf 106115557171377) (lf 954868679756578880) (lf 106115557171377) (lf 106115557171377)) (node (lf 1621353597059760200) (lf 1130507971886301232) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3539291) (lf 122058140057636) (lf 3539291) (lf 3539291))) (node (node (lf 8117288054694580748428) (lf 13422641224) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 57729796874309) (lf 6040502348) (lf 57729796874309) (lf 57729796874309)) (node (lf 2007253) (lf 7305577260705321746440) (lf 2007253) (lf 2007253)) (node (lf 11543085067) (lf 7969930297422576746566) (lf 11543085067) (lf 11543085067))) (node (node (lf 15436406946) (lf 8412616112101741101100) (lf 15436406946) (lf 15436406946)) (node (lf 46734814781461) (lf 1130511267736879112) (lf 46734814781461) (lf 46734814781461)) (node (lf 3293443) (lf 6051207673089068548108) (lf 3293443) (lf 3293443)) (lf 442392))) (node (node (node (lf 13422895236) (lf 136347495776280) (lf 13422895236) (lf 13422895236)) (node (lf 16644571321) (lf 125351439925302) (lf 16644571321) (lf 16644571321)) (node (lf 193520221159456) (lf 1130512368859136032) (lf 193520221159456) (lf 193520221159456)) (node (lf 3473723) (lf 936849887629803542) (lf 3473723) (lf 3473723))) (node (node (lf 1237015) (lf 109962706092076) (lf 1237015) (lf 1237015)) (node (lf 15235342531) (lf 105560230510656) (lf 15235342531) (lf 15235342531)) (node (lf 7315497005) (lf 16443490488) (lf 7315497005) (lf 7315497005)) (node (lf 3359083) (lf 101166210678822) (lf 3359083) (lf 3359083))) (node (node (lf 1318945) (lf 136353669906516) (lf 1318945) (lf 1318945)) (node (lf 119311039013061) (lf 116554273046612) (lf 119311039013061) (lf 119311039013061)) (node (lf 2039929) (lf 6272631650169745866760) (lf 2039929) (lf 2039929)) (lf 116553870131211)) (node (node (lf 26941055131685) (lf 1026915279752052780) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510330671253) (lf 1103473177566429196) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293453) (lf 828753600296828940) (lf 3293453) (lf 3293453)) (lf 954857684640038936)))) (node (node (node (node (lf 548875) (lf 102261695397912) (lf 548875) (lf 548875)) (node (lf 6936768500368374268044) (lf 1116994970222805046) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 66526426882121) (lf 1103489670777962516) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195163) (lf 7305631310497920057364) (lf 3195163) (lf 3195163))) (node (node (lf 139275) (lf 837755296490635292) (lf 139275) (lf 139275)) (node (lf 12684992669) (lf 9150485882748046737466) (lf 12684992669) (lf 12684992669)) (node (lf 1099008066820260036) (lf 1103512761596231716) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3227975) (lf 828753601236353050) (lf 3227975) (lf 3227975))) (node (node (lf 50031738724379) (lf 16643981366) (lf 50031738724379) (lf 50031738724379)) (node (lf 1026937276696404162) (lf 1117002666804346952) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 974947) (lf 1130534361642156102) (lf 974947) (lf 974947)) (node (lf 3219847) (lf 107764488159300) (lf 3219847) (lf 3219847))) (node (node (lf 15235063971) (lf 16643981418) (lf 15235063971) (lf 15235063971)) (node (lf 44535388872717) (lf 126450951569494) (lf 44535388872717) (lf 44535388872717)) (node (lf 208915397443676) (lf 7674737322161552801800) (lf 208915397443676) (lf 208915397443676)) (lf 139646433067019))) (node (node (node (lf 4630585349) (lf 116553870311448) (lf 4630585349) (lf 4630585349)) (node (lf 1450033) (lf 109958276907062) (lf 1450033) (lf 1450033)) (node (lf 16644776148) (lf 1130517865746268182) (lf 16644776148) (lf 16644776148)) (node (lf 3309863) (lf 122058139926548) (lf 3309863) (lf 3309863))) (node (node (lf 1812127763) (lf 7822284264148849655836) (lf 1812127763) (lf 1812127763)) (node (lf 17114325179) (lf 9371981919621785370682) (lf 17114325179) (lf 17114325179)) (node (lf 135805726941351) (lf 137999850209318) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490133) (lf 7674737335355692335136) (lf 3490133) (lf 3490133))) (node (node (lf 10478164982626875817996) (lf 12885639232) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1646665) (lf 9150611991234194735176) (lf 1646665) (lf 1646665)) (node (lf 2023651) (lf 5682227753418909384712) (lf 2023651) (lf 2023651)) (node (lf 3624075275) (lf 1071975470918910040) (lf 3624075275) (lf 3624075275))) (node (node (lf 94569074278532) (lf 837764095804915756) (lf 94569074278532) (lf 94569074278532)) (node (lf 12396576851988690042896) (lf 1130480481410842632) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 140204310388959) (lf 6272559594774731063308) (lf 140204310388959) (lf 140204310388959)) (lf 1144039658134208523))) (node (node (node (lf 7231862348606289805445) (lf 126450683002904) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 102266595197074) (lf 1144030862041055286) (lf 102266595197074) (lf 102266595197074)) (node (lf 761885) (lf 1130534358689366042) (lf 761885) (lf 761885)) (node (lf 3391797) (lf 828752501456273430) (lf 3391797) (lf 3391797))) (node (node (lf 1677893637) (lf 9150539909450900865052) (lf 1677893637) (lf 1677893637)) (node (lf 869299194305052832) (lf 105560230428736) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 61030211084331) (lf 138000521297968) (lf 61030211084331) (lf 61030211084331)) (node (lf 3440993) (lf 122056797143076) (lf 3440993) (lf 3440993))) (node (node (lf 8117414157133615890572) (lf 704588) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 57729259970569) (lf 139646433149004) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121147479) (lf 5903633718300100444168) (lf 8121147479) (lf 8121147479)) (node (lf 704523) (lf 1071978770393317446) (lf 704523) (lf 704523))) (node (node (lf 58827831877675) (lf 954857684640301100) (lf 58827831877675) (lf 58827831877675)) (node (lf 51132995510293) (lf 1130522262853320712) (lf 51132995510293) (lf 51132995510293)) (node (lf 3514795) (lf 675616914885754892) (lf 3514795) (lf 3514795)) (lf 622616))) (node (node (node (lf 13422895236) (lf 10469425180) (lf 13422895236) (lf 13422895236)) (node (lf 1531963) (lf 1144040757645852726) (lf 1531963) (lf 1531963)) (node (lf 6913040483) (lf 138003608764448) (lf 6913040483) (lf 6913040483)) (node (lf 3244351) (lf 7969849206241004863510) (lf 3244351) (lf 3244351))) (node (node (lf 10256777044238822162438) (lf 11543461932) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 46734412161093) (lf 1035933474257322048) (lf 46734412161093) (lf 46734412161093)) (node (lf 1957999) (lf 1130511271360757822) (lf 1957999) (lf 1957999)) (node (lf 3285391) (lf 1071978768245833766) (lf 3285391) (lf 3285391))) (node (node (lf 4362346525) (lf 15435874390) (lf 4362346525) (lf 4362346525)) (node (lf 972891882211819716) (lf 1144030862041071700) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 206716307046488) (lf 828753600028393480) (lf 206716307046488) (lf 206716307046488)) (lf 102259682131979)) (node (node (lf 59926672416805) (lf 1026915279752085548) (lf 59926672416805) (lf 59926672416805)) (node (lf 9003002017000365523092) (lf 134702523580428) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244303) (lf 101164465602572) (lf 3244303) (lf 3244303)) (lf 1035922479140667416)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105559156588568) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707709974640019669132) (lf 954868679756480566) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8120901717) (lf 1130534358286712852) (lf 8120901717) (lf 8120901717)) (node (lf 3391773) (lf 6272631656766815633428) (lf 3391773) (lf 3391773))) (node (node (lf 1140957193) (lf 954848888547098652) (lf 1140957193) (lf 1140957193)) (node (lf 35738356244527) (lf 102261695545402) (lf 35738356244527) (lf 35738356244527)) (node (lf 1099008066820014244) (lf 134702523793446) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3195211) (lf 7969732118148251156512) (lf 3195211) (lf 3195211))) (node (node (lf 10404369013426299748362) (lf 12482871354) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1026937276696404100) (lf 9150539933640156676168) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1007699) (lf 16845176906) (lf 1007699) (lf 1007699)) (node (lf 3441021) (lf 936857586492899398) (lf 3441021) (lf 3441021))) (node (node (lf 12013887651) (lf 94563100704812) (lf 12013887651) (lf 12013887651)) (node (lf 100344827939107644646129676) (lf 1144050653250650198) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2007277) (lf 936823494653067272) (lf 2007277) (lf 2007277)) (lf 116555346771979))) (node (node (node (lf 2483200005) (lf 126450682920984) (lf 2483200005) (lf 2483200005)) (node (lf 11215908654132681342992) (lf 5771984950) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 50033349713947) (lf 1130491477735243802) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260715) (lf 7969885233938512265236) (lf 3260715) (lf 3260715))) (node (node (lf 14161191059) (lf 864776897476165660) (lf 14161191059) (lf 14161191059)) (node (lf 175926223028272) (lf 900825483691229248) (lf 175926223028272) (lf 175926223028272)) (node (lf 1071983720075411622) (lf 138001058709546) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3424599) (lf 999917875270189088) (lf 3424599) (lf 3424599))) (node (node (lf 103914386186381) (lf 136352327729216) (lf 103914386186381) (lf 103914386186381)) (node (lf 40136939708425) (lf 1144024264971468872) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056403) (lf 6493884492663606050824) (lf 2056403) (lf 2056403)) (node (lf 125351036649483) (lf 7674737355146901635140) (lf 125351036649483) (lf 125351036649483))) (node (node (lf 125355869642884) (lf 864785692227010604) (lf 125355869642884) (lf 125355869642884)) (node (lf 6107603027) (lf 1130493675550572552) (lf 6107603027) (lf 6107603027)) (node (lf 1148555359906676926) (lf 7231790286609372577804) (lf 1148555359906676926) (lf 1148555359906676926)) (lf 900805692213133336))) (node (node (node (lf 581639) (lf 125351037190168) (lf 581639) (lf 581639)) (node (lf 20669825044) (lf 136347495612470) (lf 20669825044) (lf 20669825044)) (node (lf 14832803997) (lf 1103475377931894816) (lf 14832803997) (lf 14832803997)) (node (lf 3522869) (lf 828753600967917590) (lf 3522869) (lf 3522869))) (node (node (lf 83418980732527781374738436) (lf 1116978477548650524) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 5033730115) (lf 954868680159297600) (lf 5033730115) (lf 5033730115)) (node (lf 109412288176133265261609002) (lf 134703329247300) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3424613) (lf 828759099599880230) (lf 3424613) (lf 3424613))) (node (node (lf 1826977) (lf 868428) (lf 1826977) (lf 1826977)) (node (lf 57730333745161) (lf 139646433181772) (lf 57730333745161) (lf 57730333745161)) (node (lf 8523800631) (lf 7969669054559328321544) (lf 8523800631) (lf 8523800631)) (lf 837764092583575559)) (node (node (lf 90068884532267570048622602) (lf 94565114150956) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12544200348022960848916) (lf 1130534357481406472) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3211529) (lf 828747003226963980) (lf 3211529) (lf 3211529)) (lf 15301640216))) (node (node (node (lf 614411) (lf 10469605404) (lf 614411) (lf 614411)) (node (lf 11585104751532957909018) (lf 7379562422871689527354) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15504023779) (lf 1103473179177041956) (lf 15504023779) (lf 15504023779)) (node (lf 3408193) (lf 7674737329858134196246) (lf 3408193) (lf 3408193))) (node (node (lf 48929945346069) (lf 136350985551916) (lf 48929945346069) (lf 48929945346069)) (node (lf 55531042086981) (lf 1026926275271098432) (lf 55531042086981) (lf 55531042086981)) (node (lf 13503516619794991923246) (lf 138003609010238) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3391859) (lf 855785096081817648) (lf 3391859) (lf 3391859))) (node (node (lf 12953329821) (lf 15301640282) (lf 12953329821) (lf 12953329821)) (node (lf 972891882211803272) (lf 1144030862041104468) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1121531563521802424) (lf 855785093397463048) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1026922976333217803)) (node (node (lf 11068532859376786292748) (lf 1026915280154820652) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12618104419557713788950) (lf 1130512367516958732) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3195157) (lf 855760899980902412) (lf 3195157) (lf 3195157)) (lf 105557411676184)))) (node (node (node (node (lf 1335443) (lf 1144019866924613656) (lf 1335443) (lf 1335443)) (node (lf 4228259887) (lf 1116998268757737526) (lf 4228259887) (lf 4228259887)) (node (lf 66526426865689) (lf 1130494776001740822) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178785) (lf 7969741118750436147220) (lf 3178785) (lf 3178785))) (node (node (lf 2214731785) (lf 1116978477548355612) (lf 2214731785) (lf 2214731785)) (node (lf 34638576148527) (lf 1026922976333447226) (lf 34638576148527) (lf 34638576148527)) (node (lf 61029942616103) (lf 1103490771497566246) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490125) (lf 828759099197227040) (lf 3490125) (lf 3490125))) (node (node (lf 12550627475) (lf 126456320278586) (lf 12550627475) (lf 12550627475)) (node (lf 98531217785703672605851654) (lf 1117002666804428872) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 679987) (lf 138002668781648) (lf 679987) (lf 679987)) (node (lf 3359103) (lf 1071965575314260038) (lf 3359103) (lf 3359103))) (node (node (lf 3020202019) (lf 94565113970732) (lf 3020202019) (lf 3020202019)) (node (lf 7449747535) (lf 126450951569498) (lf 7449747535) (lf 7449747535)) (node (lf 1941693) (lf 999917873659576328) (lf 1941693) (lf 1941693)) (lf 6040502283))) (node (node (node (lf 11074084997) (lf 116554004594712) (lf 11074084997) (lf 11074084997)) (node (lf 1466419) (lf 7114162230) (lf 1466419) (lf 1466419)) (node (lf 104576584816600607743361050) (lf 1130500273828397082) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3457325) (lf 972858890352525332) (lf 3457325) (lf 3457325))) (node (node (lf 14161240211) (lf 900805693153017884) (lf 14161240211) (lf 14161240211)) (node (lf 106115691421857) (lf 8412616123096857378880) (lf 106115691421857) (lf 106115691421857)) (node (lf 66527500755045) (lf 1130517867088445482) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391835) (lf 855785095276511268) (lf 3391835) (lf 3391835))) (node (node (lf 103914654638221) (lf 13422477384) (lf 103914654638221) (lf 103914654638221)) (node (lf 57730333745223) (lf 1026937269984591948) (lf 57730333745223) (lf 57730333745223)) (node (lf 1728691) (lf 5534689829625983565832) (lf 1728691) (lf 1728691)) (node (lf 85765531074571) (lf 999913479639531588) (lf 85765531074571) (lf 85765531074571))) (node (node (lf 10847144912193109417990) (lf 9150449846254446313516) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14295916739) (lf 134702523547656) (lf 14295916739) (lf 14295916739)) (node (lf 3219847) (lf 7969660049559096819724) (lf 3219847) (lf 3219847)) (lf 1026906483658555416))) (node (node (node (lf 9740205138888510980100) (lf 1035953265466703896) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11437512784544503578646) (lf 7114276918) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241787937) (lf 101165808181280) (lf 6241787937) (lf 6241787937)) (node (lf 3522871) (lf 7969759134248457289750) (lf 3522871) (lf 3522871))) (node (node (lf 116558702747794) (lf 9372062967922403770396) (lf 116558702747794) (lf 116558702747794)) (node (lf 13356277955) (lf 9150539929242110165056) (lf 13356277955) (lf 13356277955)) (node (lf 7315742797) (lf 16845832266) (lf 7315742797) (lf 7315742797)) (node (lf 3457383) (lf 101166210433062) (lf 3457383) (lf 3457383))) (node (node (lf 1564823) (lf 14227816532) (lf 1564823) (lf 1564823)) (node (lf 110514274869385) (lf 1117019159478976588) (lf 110514274869385) (lf 110514274869385)) (node (lf 17114800375) (lf 7305631303900850290696) (lf 17114800375) (lf 17114800375)) (lf 102258474139659)) (node (node (lf 12483657899) (lf 954857685043019820) (lf 12483657899) (lf 12483657899)) (node (lf 117112149942421) (lf 1103469879031496716) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326217) (lf 828750301761896460) (lf 3326217) (lf 3326217)) (lf 17046683672))) (node (node (node (lf 81000833945388945089052676) (lf 125354795368476) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9224227824150619963546) (lf 864793390150582330) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876069) (lf 101166076616740) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 936831191234461718) (lf 3547567) (lf 3547567))) (node (node (lf 18143619751945) (lf 13422362678) (lf 18143619751945) (lf 18143619751945)) (node (lf 97926681115941660810297348) (lf 1144019866924957760) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040730801) (lf 1103500669115629636) (lf 16040730801) (lf 16040730801)) (node (lf 3375481) (lf 891817192172601406) (lf 3375481) (lf 3375481))) (node (node (lf 2885984291) (lf 17046683738) (lf 2885984291) (lf 2885984291)) (node (lf 58829979639883) (lf 9372062998708729348180) (lf 58829979639883) (lf 58829979639883)) (node (lf 1007723) (lf 972878683709308936) (lf 1007723) (lf 1007723)) (lf 1116998268757737479)) (node (node (lf 97318390292621) (lf 1144008871808679980) (lf 97318390292621) (lf 97318390292621)) (node (lf 1777753) (lf 138003608600588) (lf 1777753) (lf 1777753)) (node (lf 3162391) (lf 7674521155976508391444) (lf 3162391) (lf 3162391)) (lf 6040240152))))))
set_option maxRecDepth 524288 in
private def p26568 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x42f462741e18316078285ec27319891a1637e8684a177062c10a46938ce61a4a85cc58703fe077a7f8cff120f540e681c8094a16f062c0d750b58bda0252859ccb504e6331a858c5850b0e0ac20f0c58703fa0782857c56704d142b6028809700fa0174855c6010bc942a605780eaa14f110c1dc843aa14b01d40e950a385320ada850c1e3042d427e39186638e2a198a31bc6ef0c6d427635286730bd1426e16f8324a1331b242f35097841208f2042c209010942563818678a127161422d50918c72005c847c6c90b8d42362b5908b8b1e1c0438a87128243006401d814f024142268448c1b020a2ec2844c0fd01f62ed2843c0b101e1173e2e786aea10b152c2b546bf8e2a1afa841c4ef0a093ed62328fb50ad91c0e38287029eff152c7bf45ad8b0e24842c289910b5a0a8448650738d721b4c39345ad8b0e24842c289910af625c42aa85ad0e461c5433190728d531c54354507f8486094a7c7c1e3197119d615985870cea41fc7c750818b0e19d453f4aab897e2aaa33ac5850cea0a541508afe8ceb161453982991439198615b86750cc141fe14d8a0ca0fb15542d6507b8486094283cccf3074633ea83bc3670a1504d62c380b3026a048283ac249054209da839c24304ed1c7e390871f1fe917de2fb870f0bad41c661e84d3189141be01f8064980f014c5dd8cc3197603e41a1806297b341bc6038bd9024a2f72603c12b024e301a837cc09186e04a45f0506d814a2f82835c22f20ad41a60ea9067812a406c31950658dfa18aa831c6230c031bf42ec40ef80a6025430080eea0c31c84330505f893e1294685505d814a02845da505b84a241667f8856a8bc7178c80a8234a0af16442825055994a129468250538e1e178a828d00b04693dd6290858f1eea1bd2827c5d30b5902160228084a09b1c3c319406786c6019a81ed03d0c55412e0939049812a01fc81cc5eb0e1a17822e5c3a3074a34122e4c693012a172c2fa45bb8c5218bc2dd85c90baa1a4481c50478bde02522e1c0950bd617bc2dd85c30baa1a3c81cd03900bd411637e868ea08718bc3648690a083015402b8ca0a07f05ec0f1502d830206f2815c3a3199516fe316902b0b7d001602d800501d5408603e82330bc64056387864497cb00f403245bfa04240540aa81c302c605ec0c4902d199a014c6608d130b7e079c0f48be4a0574014815503ba0760252300c601207b1bf42f7503b8be23e6c075503980120c7a81bc07300ea30f281ac189206701140d745ff8e1a17fa818c03b011140be029802d013e03e402d9009812a40242ea502ba056070a2dfc22700ea0e8c26981d50c6616fc2f68095014a31ba816c16302be30ca815c5950b2240a4108801b011140a62c3819103c5409e2c3858505820ac2812c2b30561405e80b8628a0471c3c30750218b2a16442c38215203f086480ec18b03c51a2e386868aa0371c3c2f6462d82c6349a301c6030dde18b280cc0eb00b617fc80bc70d0ba940562c381dea0271724317501180760192374c7230e2a1ba20dbc62f012a17242f941b18362006c0db500f830206ea806c2332017025432190098e1a17aa60bc123024a049c60b8c05200f010c04250058312070a801c01d2003008c0d74fd980823e1a2e9c71f0ba61c46388858e9edb152c7b6465f89f216ca2e8c5d10cbd06567ec86608327064c0ca85408ae7150c21485729fff1abc2b685cf8b9e1c227fec5470b453fee227816b08c93fe62a684c30ad13fde087812c9feb152c7ee4fcd9f9a19827f9c2531fe31c04327c7150c9d3fbe380856c8b9b1c0c2e68679056d3fb62ac831b07e93f7e2c784671fbe1c4a7f5c18f004919d62e986749fd3155c2d64fe782e60ae27f2c6750cb31c8432c4fe388c63f863548fdf8e2a1b327eec57d0b59194632882b90b9a19e27edc71f1fb31c843264fd784a63e5e2c78f970ca13f561d385029fa703a412f46f98df21482355c7050d553f462c2855f0b65182e2e7860a9f9f1a9c35ec7210d793f3639086fe9f97150c2b94fc98b9a197412f4fc78d4e1ace39086b29f8b161c13e827f049607727e1c6191f831c14328447d803e008423e4fbf833207727dec55d081a03a41fb4fbb851a168a7dcc5691f6f118c7dac7030e0a1b3a7d9c545091e16741f44fb188063ebe1da83d09f5b06340c58f9e9f573e7c7d4c18b03b93e9e155827c9f4b3e946cc833b1b213e9619c8d9d067e363a000c007000208740de8fa3846a3e86314870d0c850a062c3828705013e7e2c382808cdb087c11b82a70c861c343364f9d8b0a0a2c2d1433986a20ce46ca4f9b8dde180a7ccc58f0dae3e5e3828716831f06340c785409f2b02dc1e14f9386d6019a2bcc5430af13e462a1855f0aed3e3e2c2858715653e361ad8f8b85be0c9a7c4c363064d3e1e1b480669f0b0d8c1924f838b1e0adc38987150ced3e062a88f7f884a15b27bec28f0b453dee223858106fa137c7bcc4391eef163c35e8f758e421c427b9c56b09121c0436ac7150da93dc62c7863f0de61c627b7c581088e0df421f4f6d8ad616ac7b5c6ff1ed31c8438f4f678a9e104c2b64f658a7614c40e184b89ec715442b643bf877e0f040124f618ada3d7e28982509ebb160c124829504e9072e0c881ca9eb7110c7acc581077210e21acc40907560d627abc40b0842289a1acc31b06b1) (q (ReplayFast.packedGroup 6 0xa9c814903700a2161427d84b1046e0794314821b03ce07a42ec84f302c6349432285d51a261c3486a86478bd602522ecc2a70c9605848028c8a89e708dc31481e903ca0a9c2c284fb096204d4814903700a217643228d0b09e60e8468b45d98c52086c153858509f6059c09a9029206e01442ea85d90e1a1bf42f58647012a40fc80c83a119e5192e07c8bdb206a3072322c05100c6016c1a1802701122fda314c2a70b0a13ec258902900b233040b181610bc232e4610901921ca301a11bc2a70b0a13ec2588135205240dc0288237198232ec65e8163074217848284237854e40a42c284fb096204d481b8051043619140b18629046e0ad46238c4907424032322c2a70b0a13ec2588135205240dc0288d091a260e84828423784360a9c2ca90290b0a13ec2588167026a40dc0288587059e18a415a8273201a08dc53d8a7f0c8e19141bf86fd0e1e345c68285d90c660d0c0e9800700bd18a6153858509f612c40288cf719f233c40b08343185208d407c864b00c61b242ee4623856a09cc4d245e1a192087c65c44f3a052330c10d80950bd61c343219019047233e415990b0854f0a9c65586230b0a178427d849909e6054c153813500a2161c3148c4d18de01cc04f8c0918da333415a90ff02f6060461e4c6d89fe34741cd8d12981302542f786fd0c56161c0db902d181130f60f18cc0984740dc61e8181036d306605080a318b613fc636462989e6057c1538cf68c4713cc0af82a70c4608a467b4623854e32aa2f0c4f302be17842f3c5e7045608b464e45e7996608a467d45e1854e349c2f084f302be0a9c09a8cab19ee31342f38cc104e6440c2f38cc1030204d4626807300a202542f6870f0c6643440ec45e7826a313403980510b0e078c011817b0316322c689802d074606dc04a8499094a17ac684870d0baa43e22f0c4f302a60a9c04f8c6e89e70a9c3118c32836f06dc0de42a78c46058460f81631852055c60d82a70cea433c2f38135183201cc114809f00a213cc31786c90be602541bf8c2c89e708a42c2858703760a5414d8924854f188c0b08c1f0bce04d460c807302c630a411481571836027c0288585054e06f424c84f309f6308c61a8c2d074602542f585ed0e1a1c3c2f08633201e308413984d303b113ce2f38135183201cc60d809f185201442ca822f059e420487f8c3509e6432a2f3c58702f606040f18c20854f0144311816102c630a409a8c19183e055c60d809f19d208a4314870d0c860a9c11c90c0854f058431181571836027c09a8c1900e6307c0b18c290452014431786c90be6025431586fd0cde18d42f3900f1842060413982a703b213d461a84ff185e0e6c616500f826a058460c807302ae306c04f858703be42e40f290db17b533a603982290b0e403c31786290c561b2438686fd0be6190c3378095054a09cc61081df03ca08cc6168c2307460e6c86346238c46438487a90fb220a096c88080e7212633a284cc3a318d533a614981350b0e05946748ccd0592192484c8a02a20b188c87090f521f6096c880822900a202847d090931a4e01cc1148587220a330413988faa20b161c0ef81e5201a440e1d18d129f43161427d84991f4206fa880c13521c5432e11580510142432a87fc21d0b0a13ec24c81bd1f433e8411c50fb8c4643de87e90f6a1eb188c87a90fb21fb055c0b18c62a1f7188c87a90f6a1f30c9c197805e8def1c5437b8520a1ef33dc0aa8c6ea1eb438412d90f2a13301cc11480510b0e09cc0878cc103c6077c85c817b03ca2ffc0dd8097005201f484c862ea1e716142c3891121e30a6447d50e3989a055c61b50e18c4631540ab8caaa19f16142c390cf052a0a6c55446498b0a161c50c8af5054229ea311d0e102c6438c655816321de188c31286ef0c92333404f821d0471188e04f80f902ea048c3118163026a31340938bff191643ae02280868c47161c87780f9013e04d487585d90dfa188c323817521e230fc10e823303ca079c0ef8c3ca1e3048c0b18125024e33345ff8c15043a08cc0f29006a1df058c876d02719d143ae028802d00b543a611d82cea1cf09cc15250e58c02191a871c5850b0e0acc15890e09f1f161c0bd81811f1d43860b380e7026a424c0b24c0d824a049c6068bf321bf010c04350db8052436a86ec0f9013e087400250db824e01f286cc4fb19a14326112821b198d04d6864813502a205740ad8cab19ee31bc8148cc100ea08948028c8b205e435e68990d58b0a0e841d18d091a4e434e25884faa1a3134c68950c580a200bc1a7805ca18708b4662503fa052164428284b1197633246338cf1044a028480cc2b5047104d60ae8159026a30ca807c587201e06ec81f8c20826b054402c81352032027c82e8c5aa03343140a8815d218608a400280f918dd001602880050d9218bc0dd8011000e406209ad0c502a205740288587218608a409a8c6f01f20014364862f201e06ec604d03f1981001602885dd0c0a001209ad0c3045243140a88051013e025c5f081352172302462c80f50156403c30180eaa07b40f40df50cf8b0a161c5318299141143363778670a18b431486450cb812a17ac3868643047143260ac815d1865431e61784ff1869431612d90c382b6057467b50c1998e096c61150bf8cea29fa80dc017012a406c2de46398be6074c3648638a17b) (ReplayFast.packedGroup 6 0x32de655825b1865322e0048bd085a7349c13984d305a531c6004806517a1319e67a80a718c501be020806e982f305c11282231939305e60b8cb88bf71bbc2fd4c61874216fc6784c53856a05d2623c4d31a4d309e6138c34987b332c65a84d319a1178686485e11969309e2698c20983b33142528c92983308946604c178452324a2e4c68b0ba9045602880770b92045260acc9d030a14d429684bd19e212945cf4649a19e1922606c2b50c913026091808697ef40f404a46978476077a346c68d0e1e1a5a5f0c051012a17ac38685d500be001c0db4ab3992642e45f4464b97e642e465c464584b618b62698a0c802714d42968585002503be03980ee8c47169c7ba400584b600121c2c21f04523252077c0af04b603ba1bdc49d15590b4e6558d270a6a14b42c38d09097a0a9e2528aac84bb13447ba42378aba3dd20c3c49d195d06163168cfa826b00a404041178b22140a08ac39b00a20b6419e831e81231644285408583d2188a009c4b909f5002609a80090142028c0098c3f189613fc32240138026055c68980850026055c15380090142028c0488d27205233040aa8cf704e6054c619858709a6342408a8d2101fa203a08ac0090146055c2fa8d1c812316fc0c28d06810b004c0ab80090142344c66682a72052002404b801302ae33040aa8cf704e6054c61980af022e024409a903705b2349c5ff84d3022a322c0428177212d045e00480a10026055c08b818589fe333208bc0130012055c0518d1c80270024050809f18b6004c8138c608027002404f8c6b054e40a462c801318ea134c2c38c63022e09cc552837b152d045e004809f012e2f8463582a7205231640098c7509a6028462d8091026a40dc631827318de058460d80af022a314c0c4820920650456028802d02fe42440ec40138012027c60c4009854e04d411b8009188e16fc3224009846e04d41539029206e01440c2800902a605540ab825d21ae02542f6870f0c1e18cc34b81870b7e330408a8013015e045c1398cf6822b30d408a8cfa830f30ac65d8cf1022b02bc1398116802730a46168381070d002684982a7205200245fb823704ba18b41138187204e32da004cbf7054e061c86b8185026a40a481b8051012a004c813815f0c5a0e1408a8c61026a0a9c814903700a202542f6870f0d2e17ac38685d5030a309c07c8009070e337a004c05105a60024192832f00b90e1611b8cda822b0a9c8148cb6802717b438786970c66183c81b8385022a044c0098cc104e633ec1c38cf28beb0d841d84385824633041c285f5181a318a2fac58704e64344552438598ea33ec60b827303ca045c00881d283af17d404a4185846e04d41539029206e0144325815302aa055c67b825d1982435c13980950bda1c3c30786330d2e30246938c33030a02bc08841859a261124139857b0b0a161c269843707022acc0eb81d9070a169c0c24c09854e08dc32581571349097612e8225044e33c42df8cfa84bb40a465c8cbb0b7e0972603c6fd0b81192e8498135054e40a481b80510b0a161c66090d71812059460a862d044e02542f5870d0c3e301c619864b18dd301e09a82a7205240dc86b8051198230240b28c150c5a089c04a85ed0e1e18cc091810f180d30560c382a7026a059481382370b7e336a604c2a721ae40a46608135206e01440af8cf704e6089404a8c090bda1c3c307863317ee044400881d921a2349a604c123054e40a4660815f19ee08941398135206e014404a85ed0e1e18cc5fb8d27180f31bc09281271a2630545ff84d3200e07940eb4bf7846e0a9c4d2c5bf1a11192e07c902502e908de11b82a7063214d429684b3039119161539029026a17662d69071189d0e1e26983868b8709c47ba425d844a430a11bc18709fe08dc1d0839d1a2108de0c3858509fe13ec24c82a7026a40a481b8051046e09746618d1f044a0cf404a85ef0dfa1a3c18f82d91a2d097602882a7205204d481b858509f6126411b834304ba1a3c37e85ef012a089422d8cc084bb01442c2831f05b2116c68942378b0a116c0c390ed19ed061e11b8187198e058c6664187854e08dc0c3902b19a216fc66483a11995061e1539029046e32d41128135187e09cc81b80510af616142c380950bda1c3c30786330d2e09746648ccb070216fc66884d315662a940ec81d7070a169c21a8437030b061c0c284e71ee916fe2c290d2870308941398013002a045c1c081d884bb04d41539029206e08dc65a822500a202542f786fd0d1e333c1a1825d063e0b64665425d8b0a126424e90d8846f04d41539029206e161412e84fb093212c42df821f046e055c2ec8d091a4a0d0c2e145d99a120e8468942378b7e087c2c2825d054e13ec2588499046e04d4814903718e2319c1a185c3074231aa2e1c0510b8516fe11b90fd18de08dc87e815519ed097611b82a70b7e176432282a7205216fc11b81350b2a161c4d2825d17ee30dc62c82cf04e6192c53f425d874609725fbc157054e16fc81485e10c8a04d481b8051012a17ac38686431982401464581e70465191611b8645134b31d40ab8d268c8b0a9c11b85bf2052176433a86450c97134c689815718d50976314909884b3097412c8f748c8b31640ab8cc08c53055c68945d9a1fa33da11bc591046e14122e5c5cb1a1e0e8468d44f399ee05846144237826a))) (q (q (ReplayFast.packedGroup 6 0xad487f41e18046002429a852d0b222ef40e9c50b1f0a12e2042c013010a32943148cbd030201546658c6b056a029487f40858b0a13ec00985350a5a1644042815702ca0dec64541658026330415381e0810b161427d80130b2a14d42968591059e05940b080850b7a09cc0e9837b80760b4e28580670971074e004858717722ef45da8bb1056a096c50140858b2a004c167858509f605940b0864909320e1403985930b22161c10a814b05a609cc1bd81d318aa02145f441d380aa40b40c080550c5e18ac36486fd0be618d40ec81d306fe07a4836809486f7161c64a8c5b218219bc5f642d3870a32d46498c591842015415a80a504b63e82153c27300260e1403985950b22161c10a8bff03d2026c4d58757135e0dfc6558095030218e20f0c1571999061e13982b514fe29ec1be8a78830b17c404a41658b2a004c1678c8b022f40442ca85910b0e08546608ccd18de02145ff40138b0e004c6218c49187601dc02a8229022e176462781e12172077c0f183a318722f740f2801b00660594664809921c505960048bb3071a0e2c6228f871895045e61d822900aa312403b85850b0e13fc27d8c4b09320e6c08b90b903c62f740bd8186822f312427f8c4b0736161427d8499187600245d98117013a40445ee4117845201546114013801214d4296858700e6004c08b8bc3193a01547c782a70bce061483c81651972192c0f18023096a33e47c4849f030e33d20b2c117054e41e40c285e7193a3e3c67980091786004c26982d302ca43f41bd8363197601540048bc300e62fcc04c80950bda1c3c319806903aa00fc0f58c8086f7045c64e8cf3054e061426982d302ca43f40ab90790bce3e3c02a8009178601cc63380950bda1c3c31981d503ca40c467a8cf30b2a164c5f9814b0716049c464416582ca33541648262854f045c67980091786004c29285350b22161c27f8cf519f20a9c0e681e103c6192c640849100360e2c034895306be121467742a7982e045c2c284fb093213fc67a8c9d19e600245e182a720222fca153c39b1f1e01540398187813a06da08bc187022e32941538c2d04b60dec68d85350a5a16142c382731422283427884b51415045e0c385e7002616542c985350a5a161c15384bd02ae18540f090b903c6052c01181170b9601cc0048bb917622f5c5da8bb7175e015412d83a30066049c04c889d20960df444c4117830e045a30ac4bd02ae0a9c0c380130c8a045c1b18cbb0c8a16542c9858702961854139869709a622a45f28bd88d2f161c6598c75180a30d412d866f824e223a30ac57b0b0a161c6628c9317d6308462c825b024e2264447889d0b4e228225ec52d054e061c00985350b0e12f40f18023022e322c2e5c4b51f1112f66608273196e12f2279ccc104e6161c6938c6f17fe134c09388a8897b161c6238a0c854f05840c38013191614d42968065003a12d4196418780e6161427d8499030e329402a8229054e30b4057825b06f609cc0c081c11a2618bc31581570d921bf463586050c2a19bc075811102d2439a1bdc587197a077c11d90f311f9061e27f80090b2a164c2c384bd06f642e40ef81e30476006c27981570296061c2e580651771172e12d8c1b17b6172c093829510e5061e3248187021e336a279c58509f6126427f807318662ffc65b8c6d195634740298229013a2fda1bdc4bd09fe01cc0048c1709e6055c1bd85bd04e61a5c60f8bb9194e315402980af00760e6c05380950bda1c3c3078c0902211a5e004818704b640445d845bd801240445dd437b8b2a164c2c3814b0b7a09cc0c385cb04b6329c62a837b17d1172e2c38c1b185e0dec5ed45bd997e31646498beb18420e2c093825b112913ce25e8cc104e632dc0c344bd8b0e058425e81e3003631c225ec161097a322c01d816118e112f60b084ff0b26054c2ca814b198209cc2c38bff18de34741bdc1270716229a0c3c5871985004e03990410026172c2f3818719e632740c28cf11f1e0b641698c29015e0dec2698cb90c9607846408033002e16f438785ed012a026487b437b8a5a3274009818519e212940048bc30a6a12f42ca85930b0e3054556810f19ee23640ab8be502910b4e07384f2830f14b40098535097a16142c38187194a346c82a8697054f058468941878026179c2968535097a172c82080730b2a164c2c38cdf05a6055c67482a7039a078485c81df03c6052c0f2817b030e0dec6508c1f18aa2acc63c82d9015e049c0198099002e301c03e437b84b630ac60d8bdb094a02640db418786f629740c38ca094bb417c1bdc58714162974087889a854f14b429a84bd0b0e30741538ca1192632bc13984d306f533a62968535097a16542c98587196630d4687825b1a5612845058a5d217a043c85c814b11350b4e009858705a51a5e616825b141629bc1398299197a1a5c50d42a784b60a9c1398c20983b161c60e862d84e618b2322c009177609cc3224cc3941a330c5044cdf8026161c0b082d399160b4c6608ccf03c5188e1dc8f7a84e309c43114cdb8b0a161c450888f05322242603cc070bc9333e00d8064999340e404042a78b0e096c6158c35184e0a9a322c0090b0e2ee45d8864517ad32ee01d8068983b331429a852d0af616142c38cbb097a30745058a5d14de29ac2d3c271086e10d42d384d1099a3dd2661c37d140d) (ReplayFast.packedGroup 6 0x96612d82590c0606ea38cc141010d1c5e1b280688e2b007c06e4713858e168a387c05d0e1b42ac03f47058086022237ec38f075d1bee00c80648a0314042d146f9808a1be2310d0230c4205d237cc20901111bd616a831c8de7189c1c846f18bf21792377c24304e91bb60a180868dcf150c2d146e58b3e142a371cfa303791b861e680d68dbf17ec2e146d985be0cb236bc60100bd1b4e2e2864c8da31284364c2d5063d084e01d8086841f084c2cf820e8d8b3e6424546b98c66148235bc58f0c8a0ae2357c13f0282168a171c2e305c21502352c5e10c6e118a019c09b006607b434a469f87221a7631685e08d33171c7e0907a8bc7178c03e4697a0860c7a34ac07120411a3e0388cc8836f01540db468980aa43fa341c57d209d04561d081148b77015c2dd41d9844a076233fc21f20310e1e03b83868cfb01c485646758afa3db209ac071026919ce2c190748ce301240d7466f8afa3fa219cc353067119ae2c38fa680bf014402f405b80a2016a030c05100c10176028805c80c7014403144d98afe136226bc57f09ad13562bf84d4887b160421e44398b0210e2088c073022106ee02a81ba810301c404041d580ea0752089c07302250c8602b8320863f015c18f407d80e201f218ec0570639070602a81c0837b01540de41bf80aa06fa076c05301d90e0e03b838280ff01c403f45a98afa16a213ac58304e910fe2c0843e8877160421d42798b0609e213bc58304ed16ae2be85aa8cbf1c1437c465d8e0a1ada32bc7050cb9192e38286d68bb31c542ec46178e2a185a2e0c6fd0b81192637e86e08bf31bf42fc46478e1a191a2dcc70d0b71191633f867c8c8319fc335463f8cfe195a31cc67f0c81187633f861c8c6f1b4c36846358da61b12319c6d30d7118be36986ae8c5b1b4c34f461b8da6186a315c6f30dd918a637986de8c4f1bcc34e46258de61a5230ac6f30db1171639085c48c271c84373460f8ce61bc2306c6730dc917ce33986a48be319cc34445ef8d921b8a2f6c6c90c4d17ae37786248bcf1c3c341458f8e3a163a2f0c71b0b1d1766389858e8b971c642c745c78e2e163a290c6fb0a41171637a8520802f171c00b45c38b8a005a2e0c5c1002d16e62dc80168b7f02bc075c05301d516f62c090a68b6f15f483e45b58ac215ca2d9c5850cbd12462a284908b6316142db45ad8b0a16ca13ec58704f9169e2c285b08b2b16142da43eb8a8e0faa247c545091d125e2a284968927151424944958a8a12521f8c54707e10fb62a383ec87d3151c1f443ef8a8e0fba2bac5430ae915de2a185768507161c141427f8b0e09fa13dc58704f515ee2b08fca8a4b01047c9400980122f3a279c009179913360048bca897b00245e4443580122f1a1c2c00917790e060048bb886ff00245db437b80122f52169c073015a049408842a78de618fa0a3c28b042105160a385a10289076603a827303b20442138d0150c65096602a825b215107660ec86370c2507868778012830f19cc34c41218e1a183208bc017211e18ba042c0210629004e0098151010902560048bc0810b004c0428065007a16542c9858702410216004815d17a1004e0428013001207845d94085802602140f082a68123008c18a4085802640a481b8085022e33cc82b8cc718c602940048bc3205217842c285bf18c233c402b82d9012a17bc37e868f012213ec24c8cf9063e0cd47ec8cee822f045c8498d12822f004c0428595059e061c8498595059e40a408b4187a05200242c38bbb177a061c5da40858b0a116c67b8013001202145e581e1999e070a042c013010a322c81485950b2640440a584f283a7419c0ec4085802640a427f8c1904b216fc0e981e1010909661d089a483c334740538c6e83a7015c684408589fe40a481b8d1d012a17bc37e868f0bda1c3c319860f205233046928381039212642588d0906760c7a009c01302ae02146264013810a31240098c43070a30fc2ca82cf186e310c61d85ad03a60dfc60641d380ee029402a80950bd61c343219018810b02148498cf681df00fc0344085810a055c0774165886e10d47ba40ef9a26004c07782d303a503be1698165010b0214009838500e616542c28587059e03bc6528ccb1a3631ac02a82b5014a344c0b08c2d2102096c5018a2104e613d41bd8cbc81df165400982cf010a161c0f0816101de077c12c8c5518ea306c12d90f304e109660f28649086a10dc1c280730af612f415a80a521020dfc2d384d1099a149460f825904e1169e659852580aa403225ec649086e161c64a8cd1218209c433a8f7b140e161414c8a4284e3192421a84370af616142c38271210103be2ca82cf070a161c25e80ef18aa316463a8c1b04b618b2077c649086a10dc039857b0b0a161c15a80a521020dfc6138053012a17c437786710a4a134c26884cd1926096c0778a03144215542e145259966331412d90e6897b161c61e90b3217d078600981e1199909c626884cd140609c4510437b83be079480641e1802602140f082d3a022322a0f0c595059e164c0a58c6f0af616142c382b51a4e2ffc09388b1114622ec2d388b683a716542c88587203e077a042c591002602142c381e303c2008c29a852d0b0a13ec0e982a782ae322a0f0c0130b2202142c381e302f6006c29a852d0b0a13ec0f082d300122ee45da905d00aa)) (q (ReplayFast.packedGroup 6 0x30bc02d506790da069443f505f803a0c92243c4e3090d0e4e2268392a0af09047ba4d27894a349a82ac445076e0f42827c5a91ed615b2616cc2d08d5412e35483d09e6f3cdc1a4834f1e911c7e14c871ea08704ac04c807ea08300c409480d68de300c404c86f0a03f0cec80f503f84b6437279bcf3706aa3cea81ec4e91a1140e6115868ea06f073c7ae50358c7e095a819c54f0ad93fce7f9856a9e970cfc1a58d829e733d2c79c83571e753d2e1a6834f1e950d0619b834306823d0a816c181036d40ae1a08343067a3d4238fc71f210940960f69050866736541998d8ca043067c0db4d97a0b232ba69ecd97071a34f2650c44519413d1e7a3835306aa3d2a7a3cf4706ae3d2280fc3351b0d406623884dd0911405e23b8490a02b281c2ea40058452001225dc64f04ad12de25d852f096d403e1a08f1c9d17399407c8ea09bc30cdc78846f182561bc26eccdd91d1604a46f04dd9825604946ec4d5b8a8a3062346c54b0b510e0e34683829a831c04698c64f04a134be6978d431a5a049c6a04d2f9a5e34c40948d5a9a5f04ac0928d2e8de301fc37880d6a01b3c346bd50078ca241fa7f4c6a90d9a112c23245c9802a001c2e44fe589d2123a7e9c2fd0bce175a7e4c28b04760b427e3c4430d053c3619e83491e193e762768f9c9f6713b42d146d38da609427aaccb504a108d687282349ad739446b580f91d2d3d3e2f382fa9e9b35fc07d8d509ddf03cc6a84d559aaa03e407f8dfc9aab383407a8e429a9335540798d489ddb112c7034eeb9e9a3bb4775849d1ddd3d367aa8f4d093e3d3a7aac4a1094a3d527d3c2b71f4719143944fa18c9e094a6ffc0f901fe37fa7c9c5a308ae0c427c7c2ab1f0f0a141674f6d81a23744638907e9deb13b424b4ed588ee12e272ec5590d723fb2703c3b51ba23f1c7de4dd181a2308a637c59b18dd16ee2dd81bc9b9b3f9415c4db3850e09f2695c17d1a4f08ac0de4d2588ae0fa2690c6d70d4518ee00e8023077e0fb2307c193038513de0ea863b0c1e13da68fc62b0d85184e309864c9007200c25f88009a3b157c7e54d1b8b0e0a142d14d1789f2158c2d34d1389ce0e421b9c32d06e5344601e806a983b0bd460e83d50a36147c2458cb504a5307635686b10c2a18fc60e4d0f88e2121a685c5110a2631e2072c44b01c91c162cf859d02961c140a44d0988ee123a683c4e700f634162e58627073133ee221843899f30c0c1858024810b00640424cf785360ae267ac047011933ce2e38cf19f820942301c60300bd33be2ad84751ee933a614985b38ac616ca640c4df1901337e2378f7499b7336c6e883891b99336e1c5838d1ce533462af8574999f15842ba4ccd881a332e616846499933ddc2de4cc18c7e3302663c521198b18bc1e84cc388a22ec2660c1a520f532fe1be8f5a997b383470381271b6532e60688cb784a618fc385856c996b18543294cb38482032c1294caf8482094a655c0c3029919d61508674994f11c42444ca5883232861db83d2993b15747e94c95876a101c1e94c93839e0df477a8e5d04b63b52640c471039e0df426c4c7987a631d61298c718c7e1ac2637c8b1042d31b631584d691770e8445d4bc39786135a635c5830bb1313e2c18c4e98cf15446334c639f921c9212fcc6304bd319e12f856d18c717443854c6184863f5a09ac02900ba42ac09a4c5b8cbe1c925e8cbd10b8d316660383d098ab25844a682f1127907ce32785d903e6095a627c4e1039e1c448308274832f065c0cc8540989b3d6c2058c4b8d7e1b342324c4783120712622c089051e021a621c2c9047930fe0218c3d83fe022261dcdf5006238c238fc71f0dfd30e6238848a986f0e2c1c48db6986b422c7b1457784c615da619c04901c104460578110985f42ac03e4c2d8c6e1782370c0390dc117de1a683cd0bee0172615c0ab015e369a2fbc5f701ad09c602680248467086c1198271214930a61d2849d063d082e10580888cf33f0433c4c2785423d8c7b58fdc98470ed420083d281cb0ed40724c2188ca307e31b872681cb10042db83d30d561c9206fc0e50032037a60ec2550a3a122a60dc4e90a15306627485a2982f150c14784eb0b450c5e2be85ca861f0c3c00e8316982b3f2c2978490981b0904604c63f04a1301e31785e0980b110c2324bff89ba2eca5fbc19d04a12fce120829b04bd2fb62e5862b09b12fae309863c97d3147c1294bdd80e601d45da469b8c261a6a5edc2e907d12f661838fb297af01cc03b8a5d076e2f563608bd18d560f4a5e7c54b0ad92f3623d847900492ebe2278bae97970a1c2d14a5d888a29725e4d09505712f1e2028bb0978718ac2e54bc18b1e14342b64bbd8b061c44121906104f12eee84585689773189c3614bb78476141a5dac24304f12ece03b807514f12ec6845856c975f01cc038816f025d2ace2de86c114ff1c0c2b64a7988e2136252ec3b7087d284602a8691208a404c823800d0379281e03b83a30c8d280e00c81ae934b0b7c1ae832491b3011c04348c9809206ca45dc2d90686172618f85c900bd22de095807c916315140d948a9805e02841a7805e8103027401a838f0101229e023808891470db403648a189fa168a44ec6b907f1223e2cf85028eaf115c2d14721a022051238ec2e705ca15020e9c075044a09cc0e9471b8bda005a301d0170379) (ReplayFast.packedGroup 6 0x30e467d810d0a36144426c8683039a4612880d10107dd473e0ce905aa39b063c0d751cb8afa16045d24cab8b8e172c7e082a704aa07e403c8caaa393108461a515f8b02457a8e3c5d9238b19dc15d51c382de46ac0984fe988023fa28e0c19d08ee124a8dfc1ed04ad46f61d58c6ea377193c35a51b98d8219747de4e538362394a8dbc65d0d8146d62a5855114e5432e865850d0a3232da7b9d0851a633dcc380851d1a6146ce2898f54a363138c2f051af889a110c5a9412d82d604b28d6c4eb1795469e2be854b09c6469a8d5c6190c3a3f042c791a98a32094a8d3c44d1761469620584211639468e272919aa30706948c151a1889a110c5a8519f853616da8cec443089a2d528cdc1a51819465e2ab9196a333069447b519785361a0a0eec1dd1f3d4656221844d16ad464e0618fd6a3230eac231518f88861134565518d898a249a8c5c1a511dd462613f81cd17d9461e0869185852609fa8c1c5c722ff3f04325825522fe122a865cbb10b8e144c8655181889e460265accb517ad46062268876a2ff0ba406183eea2fb113c22688ca88bb0a6c8bd845d05723e8c337517b85363d8c37f8f690cdd231e226844f118d22b6226844f11592336226844f119945e62268b5c968b2ddc2238b44967f137c26e8b3ea2ef3f0489e51758886291a5dbc4eb176d44662219118a2e73d6c5b6513587722db2374d1350dd245825c7c54d0a9e2e3a8b8c4e50bb145ae222916aa2df0ed45c2516d89d6140a472c1a511c945ae17b90dca2d33e64687516781a20f4a7eac5a91faa118a7afc63f1ebd459627085e0a2c704340e68f9ea2c313c42a985a8a2bf0edc62c4fef84821bdc7f7515d8d7a10e28adc4dd214943be06890eea2b30edc7bd469198ea0f622f7c5ef0d2144ee228857f2275455e1ff8d1ca2ab09042ad85c4996b32d412b515382e630b27a3c6370c6618bc2aa83b51e8d45462168fcaa29345242f0514f80f207ea8a6c1a5221f443c7b1514b834a09046a0856c879f15b438086d50c9e2f5c1e78256a29318bc6e8514798ea37428a2c55f0b4d450e7aa848a8a0f0e9c2778506a28308bc284513f834a44f61208250a2770bdc26f85e10b8e429c316864b072e07ac8205035a06a163a89cc5cb0c5644d289bc1a504ad275626e89d4a26b11d427884d4a267069403d81f8981b30342c74b5996b2139427189d696b327dc2738b58a263069482049d589c2137c4ea512f9ee207e2896c07b0bc218b41cb512b88962316227844d118944a60b786b6a24f32d412a512581a6105c877cd0b21dd448e1089121a1d6085288fc4df09ba2d6a7eac4ef1fa94476299866a87af195431f862f0b1e145c1eb4fe99fd21e825e8c3b517a1446e17b84e318b10dbe1b7804106e9446612083b91ee9445e0a8815504fd44561db83b51701444e2a28bcaa2233e64244510f84823502886c4c31301442e2058b829183043c46044bb897615b25e5c587179544262aa8682a20f307c23150bfa17e22ca53fc54b14fd2f6e1ff8bda97930a545e451058a9e341a881c021003a0382880c0c304a543fe1da865ea1fb034412950fb88162da253cc4dd14f143e62008b8aa1ef09b463e50f58a3e0942879c557053616aa872c57f08ea153437b90e4832b06543774c618b0631823a9cfcd0ddd1b6e31786da83331c445f686bd0ea5062e0cc818b092143be2b690a98e02193c35490a8a1db147c1e94c7987fe31e2873c19d05d212527e7cf5b1f9e1e82861c57d21854396380856aa1c7146c5f650e182de04c2603cc0707ad42b620c90ac897712ec3804f4787a20fd4198846286733d1c19c50dd876e29747e783d0a1b701340d950d988d21af436550d7803a06ca86ac5230b452ed65da819520f53ec632f86eb09b10bd617a8fb0a1a710542008b1ca1a318fc6574bc997923d8a867c1ad0929432e7e08252a193197c37550c78b8e3f0465750c38bb21c0484250c188022e4a5f6c57f17d942fe0b58818a17b31c412b50b986c212da859c55f0b2942c620a841708022c7a856c41508022092855c40b107d429e2bf84dd214d42a65f483d2a14f11c45f650a58afa152c5d8508ba11615ba83ac54f1761410e1328ce49a0f102c5d84c6f88aa341a613c557184d1a5604d86948b2f165c6374239815208e212cc22904b104560518114a083137483a4fa5874e3e9280fc0ad20813ce62258dd0994b0d0c80f434186823ce2624c445194922de01888b69873110c21e467f814a19fa1c3c3a3070d19f6014867c88cf110c2334c238062410a5ebc4dd18712ece14d866e8f43112c611475d888a2f5a335c2850cd51d1e039807718911bb602186ec8b7712942dd463d89d61d1c31e47538a3610fa31ec4db00e201d43ae84e90f5a06940fc863d0d7a1e823a3c4e909b601c403a87530e8e2ecc3a981a50e8d1d76275875c8f4f15f42c087aa8f4301dc3d08f5b0f4d426620083d0a127160c2e54beb834a07e20fbcf7103ed2ece0fc8beb176542462aa85a8a11f14c47e55081803e00640d9400581f2001283ec0a10b7541e60b384688b930b5419045bb8b9216ea071c04901c541d617b8c389f4b0cf479b4f479e8e3e92815cf9f03fa3eaa19ccf471b3a0ce46d04f47a0563d1a838c2f705ea24ea617c029185d06ee0be822903753fde2248ff6a0db06440ee4c2f812e)))) (q (q (ReplayFast.packedGroup 6 0xf4c06887e5906a1f9489f87f88fcf1f9c7e7c17308c93eae1dc91b90b793e6683783709edf1c74196443d8d7a10f27b0c57f1a273e648204c7580860382624c83d05d620b21ddc24107752d2e247804d035d2c461be8fce90472d2c588840d104530662bf91648b5715b47b585aa9567153c55940bd817a03c25fbc41922a52e868db8f5a971f03cc2324b038d9a1c8c5814b5f8d7a10ea5a5c409084620fa58bc42d0af12c4e1be8c38960715547ea4a3d96e6297c1208b8310b2034463a8f38908b2cec51a8763105d20e691b804702991d965258b6b108a1d8e1dc8fbc819330643b180c923c248e491d84df09c209043f283bb81a231d462440c98ec615fc064828902360eea21ec37d08791d8e60c8763247248ec3b284e713d23bb43f8476596963bb441c476392f6032460c8415051216042e385e107761aac31a810d0b7a1d6e5b5819910a11d662de8b4f246a2dba36fc04d20020c422dcc01f00460f0a20fc0d1228d0eee90f858709d247749178491088208fc0ce8cf285e7176439185a8833f15f42bf8bac8333034462440c98192306420a91e3033230645ba819f08022e120cfcba3240229848b7824118b233bc174903d174106660cc83b7033e43047bd8958833f06641db8c19082a48048f185e10c5e457c1e980c3131e48048f185e10c6a0edc17482f30b8e3f041dd8cef1ef6067c5af43bb876e47fa179c23f04821b7c8eb8a408333306420a920123c6178431a8b7b16860df48b940c98192306420a91e10332105c4bd857f186a2ec42a78a50833f11dc5fb41999832257a06ac41f21dd03260cc83bb082e0edc2c08c19082a0cbc14482f30bc2171c61a915f0c5e18d47e0870305d20f4c06180c901aa067c2dc810d243e1b7c11f8bf68b73105c1db8f6f0ada3d848e08b8e833f0ba420b828908fe265c0cf810d243e270c7b0419f8ec61d9420b8a5d05ae0bf434085b9033e3d82179c58105e51b7e1448faa8d5b153c5e343bd89d2405a1ddcc19082a0a2409192390d5a25941be8a3d084a16042e38fc116061d6c3ac8999048244f47eb80371ef6146c1dd83bd17da035c0bf86de96070df42c085c71f82178431a862d16060904128819d21c60ba4249921f021a10f2581c37d0b02178431a8f5b148928f62c085e10c6a3d6c61a8a448d5b30644a64415889648ca175c3b706fa105417783ab07a20e4431386ac8333066422582eb23c648042ec86cd247a478c60c8a3d21620edc8af82ef1ef62cd251ec3b723c62d845878a41082a09048af8cef05d240f45af49c3833a124a175c44b082e0bac4e191e124521c047b1841723f628a42f082ef0c5e489c2888bb093870bac20b858105e60edc2c0841722be30d41778f7b145d0bae20b82eb23c22d4c51c87998afe30d2175c4170b020bac179c4db2476154487342eb8b02105c2ec8c3522be1c0451182e91ff240f451e4199983248e491992250bc218b44e18a4d16ea2c5c5bd879913c61e6c5a1824107560df4689839505e60bac58184230b1e18fc7eb8251033e07ac0cc80ad0dbe407a581cb75246648942f08b4316f60df4316839500f22934120858f0c7e30b40b3913d240e07ac0618199021a05124e1d2392466489458189c3148e472458949c38b1e18fc2f086350c5a48fc2108a2513862c541208251033a438c921c2e9248313a424b50e386fa0e5c0f590e3087148fe2ec87010bc218b461a8a4b144a26641be83ab1ff2344c52482e920792c0e51a91c9160548f65938b55082a464291dd23b09ce137c4cf50e7876e09042b687010c9e1aa437b825120aa11b4873523b947e13844cb4fb79f6e15b291cd23909ce137c4f05239968213844e74faba43e3eac0ee84950036167491bc089029948d61db8f6ea4531aa42ec85810a2e15fc91483d0a46711342218b3ca4632ec42888c58a45f487c7d58490a45b113458151cb8afe472a8fccbc10c7e47e412851e1a3c2137c27089d2a457258c261893ca4532d4c1778b24a44f112c1e852258b0215fc5b952238aa215345245221884a212290fc53d08f6077290ec4211571486e1da8c58a1bb111486e50b1a162483c423840d16d948662a592178aa2153453751d18abe47448f9521588620fa2909d20b04f9484642d840d1709483e212840b08422092906c51f048247fa905c24b049a009288ed11d23e5481e12992070c7e3f04286870b0b8e46747b191f6a4130aac166520784a632dc7e0919d2402171a21fc5810e221af42de843f15920df4573520590a20df44185203889a110c41952018b0215fc5d151ff94c229047bd8a70a3fb16042bf8af0a3f716042bf8a5e97831c2c5e051f98a32144c5d851f7889a110c51c51d182ba47428fac2ab1f8947ce1558594a3e31c4435e8f6ea3df0df467d469d8d3a344a4edd1ef09be13844ed51ef93fe139c5b151ed8b021c4435e85c70cba3d6c1dc837d14863ef441e51eb8816108459051e99ece2e528f3c42322a5479622690a4a3c7478c26f84e113b1478e4fe84e716c1306622b82890a8a161c60c51e193e2139c5a951018766147c88051df847e09428eec4e90dcd476e086827ca3b314c41ed8fca9f4f3e9c2d551d7821a3dba5fbcbf70925475626190850dfe3da48b051d3864a12e28e8c1631f8933ee2218cfaa30b15446834cfb8afe1c4435e85cb0c56) (q (ReplayFast.packedGroup 6 0x47bc67d816513a244fc51b41f98afa150c2da84571a36136c2e38fc103f2279489f8a5083f315f42a185b508ae346c26d85cb054e18542ec87230d9a15542d489510362462c5eb8ecf071a0e24269846303f210343f545b58eb22d643ac857d0512171c7e086ab13da1d6c2be85d90e4616d414987110d7a16f40868fc493db297c89f89f08eb315f414484dd08e2171c4f691ef19f605944e88759146d27b62be84dd0b9618544f689e516ce44c45a349ed8afa25444af82f70802486a4dcc1a5048232aa310c43f0216150c06491cb0c42115c68d84db232a17642e386b5137227d42a184571a36136c8f689ec93eb2e54539876310d127b64f6875914b126e64fa8a630eb306948bb4621a3960acc091826f13fe3f5438885c70d7a1aac55e89ff0b8e1aac38886bd08e226e45278759076e06643108f7b169d2af65d28b9516fa16f479c86218b8e1aac2ec86cd08021e84665846305a6029c3104a4f96de293c55cc3b914d709042ae865e93ff112c5a249b9970e298c5bb87e58482157487f476598423f720eec15901e2007c12681dc8b6b16dc3378a54887f032421f91a11faa042c8e582890b6a1d943f289b9051217648f787231766299a4dccfd516921554341829b14751f965ae8bab0c462e323b2cb9d17021554341829b14b516d657b8af9159a47bc576443f8192042c2da84431faa472c144843f0eca1f948f785d90e462ecc52a84430e221af42ec8723051215542db8aeb1eb616f42d4829320da059408684ef08da11bc13e8a6b0a6612d23f2c44323961c4435e87e513fe32fc4f647e58886472c38886bd0b1e18fc3f281a5227a29ca3f2c37d1eb6069489e8a588ecb3f5421f844323963f542c7863f15fe1f920b2c4430e221af42ec87230aaa16dc2de876502c910fe8e5828915a610fc4dc91ef137926e6221828923de17642c7871115ce1c8c31f86bd034a16dc2de8293021a477c13e443f88862b3c56484710aaa0ee4341843f1eea1d96149810d047e09f22dac0c91faa042c8e585b50eca26e42268fd5232e2ae24dcc9d3034a285c51c4765a39646544fa81a50b1e18fc89e8a628b6b472c8c78af515962bc44dc81a50bb2172c391861522c241045778ad70eca16d455e4b69888610346258f5a95ff05cc665840d129d2ae63ff8ab914a12bae2de91870b6d2b4e5698aeb15ea188c57f4b3d88320344592c5c71fae1aac8764b078896034481a4abf85d2122a55cc17319992ade2aa855714a528f60d28caa943b112c8ba4a179766277e7ed913c93af13c44dd484588e2135a414c57f22d12016225844316e11fe62c0857f13e11f9e0d287e39eaa329a34fc5810afe2e6233cc5cb08e231b2305cfe70cf2094a2bbc64f0c1114562de8635183110f68db83f68777347c26a410b85124744064810b1306042c2bb80c9234215fc4a18fd50776254c1d591e710ae15fc1d591e70bc218d41be8f5b10990eee2bf8fd5159a178431a8aed06fa3d6c572410b877646bc06483bb088611347ea843d159611c4221844d23ee274c12081a504a2194c32a86150c162f5c244834b069e20cc0b98b4701d2042a21ec3bb088611342bb8b06877715dc0648fd5077610f434f87e70fc6145428c8b5305e227c40d291428fcf2bc434fc5810d3e1f8e2e38fc10fc60eac8f387f1227e20123f1c9d7227e28fa34fc9bd2336287221ec7e30b022c921ddc3bb0aee03247ea857f087a1a7c3f387f907560bc42e391e70c962f5c0d287ea8fcf15fc2e38fc10c961f9c3b2c2f117ae06944dc469f819215dc1dd843d0afe3f542e38fc1145244fc4e2443d8afe3f5421e87650ff20eac178837d0d3d1fe62bf85c71f821f94211817319951d9621e857f1faa1c442e386bd1f821d941be8f5b0afe455c6658173104910f67ea843d0afe3f542f085c70c5a3f043f383ab05e20df41c847e7936a44fc50a443d88e215fc1448ab9156e26cc5098457034a09042e3843d0a7e45fa1ddc57707751f8e517919b13951d964e0913f14450eee22580c91faa1d941dd87e716462e6442b8b51075615fc42243bb88963f542c087e30ff20eec17583ab17ee21821ddc829077628aa3fcc835077628ea3f1c44b159a2afc1758af68ecb112c7ea87650fce1f8c8698b2510b227c406881a518391f8e225857f0ff21f8c1d588450fd6069468948458896479a3f1ca290fc6209a3fcc8330fc628e23f3c81723fa28643f1c0d1218d1d962258fd50b020edc3b282f70fc6434c62c47e385ee112c175837d2276457c20c87e28ecb160422585e10b8e18bc7e081990fc910f61be85810e22429c8b1843c8aef0a248e887650fce21143fc857f0aee10a45b945778abe15da422c55f089a3f2c2148b3c8ff31f9c3b280c91faa347421489df16e2466c52347e78eca03241e2844b1a3a0ffc51e8fd50afe17844a8862f0fce215c8a48b808fcf0bdc7b083d9034a03443f5476581923f542c084430ff2347421487e70eca1acc38847e7908a0ffc22185811faa0df450b87110bb2171c35e86cd1f823d6c3f38b69227e291250bc4430b023f5456c8a1715aa11c411bc241077208da422c4431682273c422863318311fe622185811faa34741ff87f91ff2457c2f082f70c5e218479c8b889ff33f5468e91590ff13f564ea8b588ff30ffc1db84430b0217842e3862f1f82) (ReplayFast.packedGroup 6 0x65255ecabd15ed2dee14c8a0496ef139c0fd49139222249414a893891fb244c87888fc96df2b7c14c8a9c96d72eb40e78ab4937b26f447b4aeb86760d546bd49d795d6229a4dec4c311e51c7e38f8b44935b48645d8471f937a1c7c4d684f1135d26f64eb89bc95d72bac1048b6789d22d625afc4fb0a112d661d8850a92270a6c15089128b57152c2d54b458a96413a59dc44b15ff41ec26f8f9695f305cc57ac44d15e92bde54082a1143d2bd61d5846a95d7011c57542eb89be0baa575c28f09d21514248853508f23e4a573c36715a7098c2bc43eb88ae0efc01280d907d52b3e20b921c959b0a6413a4813852a204a411d0ad10452b2612782e2957f012c0704abd85360a6450740b7816a02dc2a049b98a9626e255bc0d11fd1065683d82990329277e4ef90f29567194483d4a7f86363c6a533c54f169d298e2028cc2907f106c213883e887f154421f4a5f876e11144ea436f86ea0dbc0324a55834a3dca529c57d0afe2df2527c3b7076a2b8a2e6c5cd1ec527ee131857493df069447549dd8c7e43d24eacb5f0e2116a62aa83cb0b5126e62aa855714ad267e14482af023609f211bc3b72269042e22b83ea81930324085823713051fe6205842510991d6e20b90fa846f03244ea82368a2b09044dc8c34879f030c1f542378192042c8d082370192042c2bf85d90e0244145298f81109908de4f7810b846e0934125853f021614543ad8457079e0ffc1f583e901b61fe48d2830124151fe6433802508460c0459a43cf8a2a0f3c3fc844314be45344f847f9846e14541e7823f01922d645e0863f04a206943fc899e879f145408589fd046e27d43ad84570a7e48045d18443079d27460d2912717ad26e61ff919307d526861dc88ec8fd3102c52845158eb6115c4d0847109ba15fc11b823f0a7e145422191831372102c21287e89343042c23884dd0afe27444d089eb0aba44644f949d182161d6c22b847109ba15fc11b823f0a7e06948bf8a4e8eb315fc22391f08c9746cc24443cba0e60fda11bc3cb046e27442058759088616044f484e52336295221dc51f08750f2e11b89d1084a102c3ac84430b021d6c22b87e909ba0ffc0d285c71f82192c12b8bd701860f2a4e8c9d10eb208dc06489dc933f30d44cf49e589ca0f3a4eec4430b0227744f48b5920e927463ac823709ba110c4dc84dd13a126e62c09075186a266a245c5b714fe1c9221fc1a509ca10fc1d981a50aa2090412886530c7e1854385848b17b615b23acc75b046e478428ac515089a162c4e989fb08ae06943ac89e508e226e41d9851f07de0ba451ecf5517ad27964fd8a5f2216452a4dcc43f14711d664fd80c313ee12ea28ac9fb0a2a1fe468389e48a2b2774205910b14a215fc8cd43cf834a171c3258fc104ae0944061851d157e0fba1e5c2e907e108de3ac810b0796043411b43cb888616044fa83cf0a2a06944f583b907950f3e4fa851b08e20f3c5c94515888616044fa85c722ee145211bc10b0eb2110c2c0875b08ae27d41448f9f039a26e42388a3d034a268411b89ea937327d44fe89b914e128f622185810eb6115c08589f50b8e3f0451e913d134128f6144920d14791d663ad810b13ea48044f98ba3170a0694530847108ae1d64527d19d0b8d28de2058ab293f7153c2a88a5093ef102c212884a8cbf09042ab865e93eb139426e89fc8eb727d43ad80c912c2112c4fd89f70afe279c7ea86ac93f727d4064875b12c21a7c4fd8a67082e112c7ea8c3493f71a7c22584e1082e30d483a8a5293eb1d6c4f7c0c9021626124f6c3b70fc9277627289d1834a47e24e7c1631a2d1fc62c08c348fcb15447f743cfa4020f2c2388cc917450f2e2e385e114d618d42de8a6087930f3c1e483cb19691d6e0648fd50eb6112c3f2841723f206943fc8c350d5a266a3f2c75b0896042c3f28a7113fa2e4c12081a508020ed41288b610caa0bdc66247e582161d6c225857f08e2171c7e0864b0fe206944f587e513411fc6085875b208244f4520475b82161d6c4e887f1089a28d459d82410aa2102c2b6870b139e069460449d189ca13744f047f18fe206944f089dd133215fc8c247f1a3f2102c5b58a450fd715fc606475b93c62dec272857f034a293489e863f0b1e11345a1451594e2268452b851514c114862ae82410a411b4e2148b28887b0ee421e843a8c432ee41c844f584a646ec1fb443f84821b4a151c37d1eb107e62168d1c83bb098c66841718d6a0fda0b2c24121f9042e08580c903ba472c0b28b991712299c22183b916b2176435a8fbd10c10596064843f03ba042c0fc8ab72396150c4ea862108ae346c8d08ab70bb2171c34181650c7a196c3918fc1170227bc52d885722c216a412082a3081a03a427a8ccb04a209840b890208c432754402862102cb0a2467d85d923de1c8c2d484d102ca2d22310cb8113de2dc4270914910ad07e68e58b8d173a2eac4fd8a690772110c27085d90d6a3ef443141dd819210fc310810b08b607e4221844d168e0a240ee81f9088611348fb920313a603a40d28e528eb3090453585b5876645fa0fcc57d0a8616d422b8d1b09b6171c7e081f913da1d644f4913f14a91d662be87110d7a176439186b505120ee42de8f5b15d604340b281cd0a3a28f43f88fbd133d07e62be85430b6a115c68d84db0b8e3f04144847103f2))) (q (q (ReplayFast.packedGroup 6 0x35b481f8eca94ab152c2728a549fa745140b18fd09f73153c7dc43cb8aaa0f2c7ee4e8988ae3fba13ac2a1049209d234bcfd31d121a5a827c45707dd40ee2cd859902913f4e09586969bab04ac0928dd495f73bfc2508ed894fb08a40df45bb95f629f41508a1a874b0e942dd4e0f805e0b5c1c68fd31c17025c02f46619eba0a543304e09855a1652243c2f1090d38167d18cf6824f049c6dc4dd79bae36b2093ce0f024e38226ebce05024e382a34bcddf024a375a0c0c181074a1a5a744c1291d113d3601f91cc9cd33d3408280f91cd105d607c81749c0703e4701502b85b20e8418f502180520172805c019204108e61248276836b01340128305036908ce110900b047105fe0bf81e70465408601083129593008c0108ac8916b13b424747c18f8205cc45a501f8322070a800c1530291284601e80e0836f03c400c8068802b127c69586310c1a131a007ca11063e003c00a81b69f43014c02a8260828f13ac0a34d318dca0b3a325c0d11f41143e698850f0c9534c6698856a9ff3028411a805e9fef0e6c1d741b5809a06d2245c40b0915316e62d8fdc9fdf0efc1f44fdb851643a27e2cd1d07fe332a7dac4eb1a3533262028cc9179d3e5e252849f1e39318e10e907c8aaf155c631866e9f272ea45b0c4e316c112be01580ad024a027c08984af00b93e061d082d906393df61ad909a8e1f0d341c6870e8bef00ac2fb4f738aaa318c2db4f619f460ae27aac42f18413bbe22685d89ca70a2413e4d91874a05f434b4d63874e2eda6aac0d3195d352e12182769a4f0ed41fa4d1f81a238020bac09f02ea418c02e4d13866e3d02687c4571f75341e1838fe499f7112c20b8fb487b3114c1ec4cef81ea03cc6b245c58b06090c2e24ccd89d608ec2824cc98e021aa47d74cc589d2330e1838d08822f05f408b81ba989b110c6264239844208e2422c4dd108931b62c28d5a983f137468748b7813222da0e8c4ed03a10d662be8358981315fc6774bb980a640ea34bc4a50d2e349a5c9c349005e01725becb7d03e316240f881f323892df62ec85c70cee3f048df82ba88c7118c60f8fdc939f273c2d94ab19fee3f0c83f4a83850a48224fece2d1afe03d473449d7808e012c0a24811868236245c98da08feb11e4182848e8ca3302424b44afa046175a188c4af0a8106ae14c87f4832b112c916418b889a4412035c19513ae0a3c0c5831113fa06ac03581ad08ae2df2219c2950ca10c46408806b04ca01bc04a84570a8a13a47be819483a311ec0d58490831701ac22b8ab0822b062c0f1406b832a13a454b9017035606b423b903d1022275c035826d08660c4416f84991772078c85883b11de63c8c6f98f271e3235fc19c838b022a2c340e88a8297732d641479005097214cc08d902a952f13a454b4b9d97722c025c1c15502892ac60ca84e922252aa623d8b4a952f0ec4547c4fb0a0527f62748217092a11ec0f1469d87a241541da8b4709be2e0a0fac1cf03e906560ca869d23d6264a34ec0c910221a749078194939b35546ae8eef1a8926f630984d69377090c636471f82ba0512379c1e7056d0656379819509d2405c0ce899313b646548fc46f3832a264c4ed91cb232a485c5d84699889a18962c1869886b316042c18aa8832b20442748359207a405c174819d019215f438f8937032a467431291e3139a27f44ec89b121260eac1be86f28e3f03242be8bcf0a961c04327871f20f626dc4da8bb0936f139c2708a96936b110c2268a928e3f2f3c380864f20f626bc4d484df23c90d66064881106b21a7647b89370d3a248a1acc359019213a45e787010c9e1c7c24b819d20f50d66064881105d20d6447b89b5126d1a768ce869c936b15f48ce86258c4a1a761218cc28c4b2ac454c8aa706fa1a721acc2e910222f3c38586450e02198c32780c906b2189438f8299056e41ec0f386ee8e3f248448f91d5122918964de871e86b32f3c3838625231e0d645ce90a486b326f41ac469d951e2a641d584e7089a1a724d9c1cd0ddd0d664da89b313760d644db4cc39246263c14c8c4e9957058c13e4c6d853209da624c44b08d51b7e274903d0dbe405a5f9c4e721492d2e27484909023275c40884e908ae05dc2a2828d1696168a408c28d09d2151463688110b4610cc0778bf296970a34655481182ee20420c6c53d031a2d2a408cc6d051a275c2748cc3102208ec0d5884983c60852408d0b118da280c6198c6d198611040ce89d7028a04340ac80ef076210cc6108811198a276c434884918922172408c81110ce1fcc0e78bb4998b13a428184ef1689280e00f8a02998730640644cb5809a123a655cba30295329e20b922a98db31b4274901709f531b627483b10a0530866108e131a9603e47004c4b84760862610cc1d1aae03fc7234c1d81e603d46b14c1984d23f22604c31108f212425fbc23b03c608420eac4d303a92fce85880089747056c0094b8d88ae48525bec3bf242906564f98aa7032a2e8a328c65104a1275e5be89d709d22e3402281af08f6123a5edc1190292054c0604b6b96d628025e0c55717e52ee655a829514e92e76273892885730a6415c4b7d93ae13a45be849697270cd46c84b8d93ae49025c4c23722de2dd2559c29915652e1e5128417146126f64de88e696fb08245ac425f8a96097c5e74af792920eac4ac4195839e) (ReplayFast.packedGroup 6 0x53c5f788b70bca411410484ff1fb22f148938ced19ae02041b18cd90a470b5461442098476150c1328c0b03ca072c5f7804f177e338445b85e90be602642a182650a8e1184821842b06ca0dac1978cd919ae0e7437e40ed87e603b20e5c04f047640445df413581562ee2027c543047609b402780b10a8e08ec63a907d1962024667285430a8e10ba027c23b0a462f14027823b03ca19f409185430a8e09b406f809120f9013e09a80a3178a013c016823b03ca148c0e5807d0dae17920e5c54304da151c09180df20fa04ac07a9128826b2f14027802d0a86151c11d81e5026a09b42918ce1012e382c2eb905300fa048c06f907d19d6040c6724135978a150c2a3823b03ca09b4291867d024604d406f907c826b2fbc33e8091825604a462e81511881013e048820903fa165c2a2854706b62f14048804f026a055c5fe4135847602c402782090d1e079404b81cb02691a3e2a1854704da30cc83e80f502a630920e5c0910476072c291c54304da2fba0e5c5430476072c1c6826d19ad072e2a1826d19b902062a38bd2809f08ec027809f012e314484b8bde809f2f1402780b10a8e08ec0f280910102148c6328bf5039619f4091812b01c6303a291c1fd0b2e15142a3835b809a0c52104c23b0101013e027809184760824040c54321ed013e11d804f012200bc058808117f62f8c1a481cb00ba177c2f98bf9042f0e247fb4081816208ec0f28bc50a8643dc01785470396017433e85d7024604ac82980e3010230420e5c54701fe30cc83e40918a8609b462e404f80a208ec048804f18a2319484b81fd005e315c27f8c73044e2f7c63284ff18e6079463483a3071a1a3a027c091178a13fc05885270a4608ec27581e5039612d4259835b06460d840278c8319fe425c0c488b1020a2fd4024867d0256303a027c051005e013c0ff820918f6323c6448227020a321c80a805c809f150c027818911620124136907d19ca33745f780ff005e04ac387404f80b2166c2a381e51912085c5f18105032219f4012812301be013a1adc3250046070a0e5c05106b6311c0e281cb02f631ec27f8c8f044e01d40f28c8709a60e8c834435b81222f1427f823b06b6425c0fe85970ff60c9c8938c9f12891fee27f8bc501220d6c0fe823b212e0144295859b03ca0a043fd8d011a52300468a8cad005e0e341d190388ff7150c59d8d0318063464707838d0ff612fc4ac4b3b8ff6014464f849f06c232a45f38c9119460414810822720291fee2a389631312255448f857f16750d6e2a28547191a323c63b8c83093e26044b182f712a902465e284ff0a8a149c2918547061e0d6c2598091038a436c6478c8518ee0e9611583a4812315142a3801b012114a61158be08163150c11d826d016106ee20b893c816334342a2908118fa00b429480b1184a007c2a381e50ff603e406f8c5d0246055409d8cd317de070c04b807d192e179412d906503751fee29480b1016631042a2908118fa007c3fd816319cd1fee6128cd30386325c0be82588a53007c2cc852b0b36150c294823b04da41f484e903b018230945ed815b19a6070c3fd825b192d40ee84e8543047609b483e80b902a6310462e903b024a1eca84ecd0d0476150c136913120f933ae11d854304da2f14675909d226303d407f9129984a054c62e509d8a8a1f5c3e6848506ce335a821c543208541f62a1826d181541d63e880d30f6532c665890749a1b006411d907c9963150c2a384010816259a64fcc9f093e12846864c9f9962127464f507d80ca2efa67ed09d075d2f4e83e893c978b44a45e98bc5065e15142a3830f19f944a619783b097a7150c11d826d17a60d3c6754bd384762f4c5dfc54304da2efa893c54304ca33aa2cbc023003a165a5e9c32f00d92f161978bc5068e0d240368bd2978b0cbc2a28547061e0cbc680835500da2f12140c281223b056c13d41ab83561fda5eac18d036121ce439911c88730edc5ea843890e705cc0b58872a23b1f2c0b787b296f70a6c5bd511991ca24c2889c4e32265442e27189c0a1ff0cf41988d8c8eb3137c3ac50fb88ee13e42b190fb096543f61ad848e94c7153c531506d81a641b27e6cf631f9a3d72865c0cb219538167028bb287770df426f83bb087143ee81e84e91efa140a879c56113f538660f581e91c313cde299853d0965132e01484cb1c1618342ef4e25889e44a26eec0f51c491a5601486949bb30d0c79b48c9919205126b4c44f0b0605bc8e34d378252377269ac64f2279049e6ec81269a6734d46b48d3303ce34da6b4c1e903d635a2878cdab090a36da6b9c2a10d050e0e16c83a1066a0e341c1831e9acf0a1413f4d359a6a359c0f68d72a1db008c010824ea1d313ac37344d589be15fc1dc837d14d61bac26a50e788ae0a3463650e38afe137c22a85d8a19f13b418690ce818f091c0638252a1a7113c2ec47fb8a8e1fec06987b4a183138c28750598aa2416489e451d8a3a0942765c4e51d95308e8298c229727028c5c9482989ba20a2856c4ef0d19210e2128842a12703444675075a0ea150c20b80d110a541f60698874a0eb151c4ae4233815208ca13cc243039e09e2839c15702a24472836c4531fad418e2bf847120ad40fe2c18f829fdf151c14787569d9706942874ebb89da1242655c15d19553a662ce859f0295395674c8ebb1caa)) (q (ReplayFast.packedGroup 6 0x6cc27590ba8e0711348c846f582021b82257c0ff095d1b4e06580d1115d10ee22184090d4909de7fa87230cc61afc21d82768da3361c1c58d848d93336c73846218c420bbc4a9467980f207a472581ed1cb518c638e832485df315431082ef128518868388c5480cf07f40334273852a0a84562417f84e605fa2fbc0ad0bed183602480450299181e27184df17551816302860d172e181c3068b4f09be221c8e5844107fe10a442a8b2102d60eac616460d910e0ffc3068b57077220f40b58a431f7a19743678c048c1b181c30288870c1a18841be86790c6221aa33cc429105a18c60b58b688c431b4c5d3460d8c0e137c44391cb08820ffc30686310c4115de06581070aee32ba318c16b0756110461646238e3a0ca2310c3ff10ba21941dc82a3236e3fb2306c607110e0f842ce860d0756342442e886305e20fca306c3ff075605ac4bf837d21b23d6a303c605110e0ffc5b18ba5175a10a459b8869172a0eac0b583b908d21b3c32e8fbd14e518164438605174a21a40b586070d9e1c0c8f4460787fe3012302c8870c0a181c53383ff0ada181c41e83ff0e1218dc7fd460786fa181c42e4605910e1834302885d0c462152306c6050c0f137c22083ff219518165ab8b4f107a05ac6264603882e2eea2f7c4eb0e0917b622d81630b6517a627184dd16a5179626e86788bbb13ac11d850a8b9313ac28540dd8042007406e44f7884a13da2dfc417108514a62cf82ca89ef103420c8b6c89a7399c71580f51af9131e26388470802214a07ec9fd01fa37f40818d5081fb03f407b8d44898f105c85544b1905e105c41d44ab84760b2a1f9c44709be0df431082a28447088c30143699cd2179213cc24309ba069413c81cf17d604a412a432189ce44b2188c4e700f61154897425f860e0fb429d8fe484b311c43f2422b85420924074841304bd089e0e7827483ab02240a241c1876a0bdc22883d0837f090432587011ecd06ae14485870a8e1d5a0c9c58114bd04160d585e905360a8440440ed851a0b3a01ec03d0e2d024e0ad8b828103134c27b405f805e0d24040402d82fa00b402f81a90bda1772034c1930389019e01f90b6801f0e7419886c8801b12ac1884007813e041402e4005844e0752001c0031b7a1c3c0df80031b7a01a403380051a5a00346d48007096236b402a80031b7a01a40498229208e41940078db904b60704008822b177203ec6df409380e6282a002c0031b7a0014034c0a70a51019e24c800f1b72000c6de80051a5a00346d48813001e0cac6dc405b86621bd2007c007000636f41ce84b11b5a01540078dbf001a36a40538dc102c605746da8da7185608a412d8073208e2ee482280f91a5a01b4197836b1b861b446db400f8a52000c2308dbc8007003c6d880031a5a00346d484b11b5a016c0498dbf00d2181c1908da500ce03b46dc8363100e22da076c0fb096236b407685ef1161019e6e180031a5a12c46d684a104b236e400e80668643000c696805b1b8612c46d6815f20de36d46d58065045205f400e82590379024e00188a31a59016e0018d2d0c621a4c02d806c80d31a4c02d8dc3000634b42588dad1fb201a4049801d04b1024e0018d2d0d26016c077860d1b8636dc878834b098d016e6e180031a5a12c46d6832f06da0d8c1b48dbf1b7236dc25085c907e6001e0038dc0801f370c0018d2d001a36a42588dad043a029402d832f06da0d8c1b48dbf1b7236dc25082d5001e024c3188dc10d26058419083f31b49096624c84a11f1236e202dcdc3000634b47ec806901de36dc878801d2482250c19a8f851b71001e0b08da48007370c2588dad000a027c6d4815302a205546d28da71b6a096c00185bf04b218147cd80072026176c02d849914f9000e00280a11b62000c45bc4ff1b8906fe2f78db4832f065c0f140059b8212c46d6816102c6055c6d280051b69024e04984b11b5a12840df8dc102c2058c6d288b184b636d2002c0051b51207e1b0832a80b7016c03080a3069e0d0c6de8db71f1a36e22dfc15302a236942df8da68963207c0e1801b00ca14a42588da484570d9482f80688007370c45b80031b5a22c440f8da4800708ac4588da502a636a404f8003065e0d0c1a78db9213636da458c0f90a5112c66e188b11b8a34b404f90051b5600b40e48499096236e445d8dba916322c4505cda702ba3702458c073116234b40e181891b5640bc45bc3a31b7522c6113901f1b5d207e0e1801f01e1204e1b284611b7d201e69580ef1b551fee10f86468f7301d411290468e1f0e6c6dd427185c609c22f7c1631b81017e051805e863f17bc18f46fd808201922f7c5ef098d13de11384f68c0701d481645299b5200360ab8dc08007127c2948003001a180a36bc07707362f82104c57f04111a5e3dc84170f851a3e34b8cbc8b7716ec557829514dd19f62dd829b0532282a2f4c1ab1026207a0d5c1ab100d17967538d5d01fa390a2cdcabd173916667b18a68850303f408181051bf507ae143828083d307a40f581e71b9507a66e381e91c99165e56f80d3117108262c085831549072e61b8e34816302c471d838d1b7902c61c783891b7502060518d21042d01f604e838b073633f403e404f8476150c132804f18ba055c673404f809e02c42a3823b177e284411d804f177e150c13281670b32166c0f28c0b0396) (ReplayFast.packedGroup 6 0x154426e84710ada1c0441783b30a2a110c594448b8376289453b848b179e1bfc7b48bdb127d122e1398a2514ee15445458a85134e0a4c24549a79fb6269a542ca8502ce33ea53bc195129528961398195190e28cc5158a25170e2f3c225870114ee0a4c8b889951fb6059c2a58cfb144929de0ca8b7a905b07340a34273832a09cc5fb882d14ee20ac6134a77832a09cc5fb8a771059122e2458a8694ef29dc4058cd710163d8c37f8659150e03a45e0482d832a2b14548882d1792104c5904bc9849215446338bc901e632da5fbc19504e62dee519848b144d155e074855691832304591427396f6284c5bd827314ed2dee5fb829516f628ca672c55f0dd70aac8f9815702ba3f6c5ca4195832a16d643a88ff0f9a15dc49f4195832a161453e80c9032a250c2c28a7d08ae239c0d28c87122a23fc4a0893f128e24ec121855d039e11c42728c8106fa1bac2da8fb099c3321c8d189c899bb151c6874c9194fa0322647cc8f19222c2266dc10f146d33662218a28887f11c421f4cd788262a1a669cc8d138e139c584457782d610342bb4cbd889e224a53cc1cf14f12a264528449151132c6227844d117932b60a98e6c9953053c023820a829b115c0a64ca385b23642642c15d19090b161628c0e993f327c651838b071237b2651cf0f071e37ba368c6d11a7a0e241c78d3a993f37c4790838d1e2132160ad8594829b32140a647e585d244043f24b19964e209c2098b1895932b2418944f58aba13d264bc29502e6373445849a7940a45344d34b2f88863ee2596c159200118c68768630832b065449e4b1d85562c160bb80ec8b9f3ce42e788068a23153c84641958a22455c2888b05032a321c58e83b5223624ea582cb1b16120ed45968f7b164514468588195165e325c58284e305ee144264bc195190e0ed464b8b0f191e441264bc1952162321c88d4b2f832a2cba648c4df1659316685e8dd0963b2c1458e89f916311d5e2008c588a23321c2e38c590d5614445d88756991f138c26e8b0c965f321c5978b09165a137c8828b1a963f05a406590068eaf2c3c3ab8b1e991b13948854945897e25124fcc37d088e0bdc1db8d1d07fe41548ae86a6811b023467a804307dd20ae41589f899130aac2d94c878afe251a642c151029d320e2c08f788da31b4469c43ad875a406a63ec3b5198d13d6074824109e9101e2038fae98f713b47f74c638742318a379c2950de63d7263bc28f042131d626f908c981313846044c7389c64232638c3e5157d197e4a489850982262a307c65f1b3a344c7a4453f8a9a154448545398a7a14cc29c853f0c1e12e232fcfa50cbe3652634c16102be42ca603c3d704a6146428f8c0698cb13bc4ef4c5d88ae0fc25ecc52f0a6210a45ec43df8a8e02dc1ef8b4e98af11ec0c4849084670e7c1194c559bea04ac7554c5186be3e2a626c07100ee376a625c28704f529662a78a5889ef0efc1f744c789ee131a620c3b915ad0bfe1e6803905fd1b2666d86c91b9e0e3c73f4c3787be3e52616c04503652ef62be8583156922a62718bbc814337746bb4001843a02840008ff8846b028411a88a88daf0d5436b4c2b9fe215a2614c2ab050a09ea612c885097e220260ecf331f2e3b9a608ce190005303e0ab85949057483c206882a97d713b45f581d119f127e6907885308462c7a25ac5330a7a12d24fac9f513f213845d44c0b89c623a2601c4c108de121a600c409077239725fec28f11092fee3278bf497f331c46504bf796f62a425fac6cd1f9d1bde23686f681f703ec69f4beb97d6123a5f7d18d12612fae5e681ad092d09de087844904ed05fe050817e908f211c0659092908f211c06987c297cf160c14a86b697c739b472784851cc92f8670a8cef1c912f7e56d84f115b9089611482251da50ae609282b884ab31c412a43f587720fd25edc2a10b6d19be150866e94b315442a58a5893fb26e42ae8a7487e70eac1f94403880627f255ec1731579181622b86048873111421c465f867643fa0fac4e103e9188e2be865e8a4f149c311405b873a016a5e9c0972041051e11d8146973b13ac5ce4bc586da34425dfc5350a5a12cc2c8850306c62eee2c28bb988b6322a5d6c4eb17ed1f8e26e87e28fcf13843f34ba789ca2faa4fbc9f724212e9607b8c1c973b0a2c6254b95850a47d2175c44505d52e0e262910c96db0b7c17283ee96af0a149094b4f80923faa59ec09b20490af615e85a28bc7026c2f14523866a148a59dd00d1e2d188e297853d0a6a188a55ec2b9212a3dfa557c705043129f62758fee94e70a544584a6f838a311c23d849094cf140c8028a5f9efa12da505c0e91415290e275823b0e0a312a1bbc5611daa401480b437586ee1b641ba4a0b854209247b949fd88963d1a45dc16f1c0922de5db8fdb074e41e2458c249193922be2aa829921463e8c7ee486b8892043c4ea48698a8a3eca432c4ff059d1426856850889570a2c25543d981a60f620fdc07b08aa3dc40fd485d8432083c14381e2907f139c8694679881e20fa0f4c67903d23722071ca0301c51c76876871c8aef03a42bb485585623c12421ce9b1cae03e46b7483d8aa24232417c58304921bda1d7c39d075d12262e5858f0c2a18fc28e848890273fc45e7480988962cf2403c40b20651d5e20081c08e2f0a642db470f9672102c59047058362))))) (q (q (q (ReplayFast.packedGroup 6 0x48aa4f6c40f1289250614781bb0ace14242078441140a329c64388ff128e250423a89ec940b321c5168b331616105c26f8c34939708ec58e4995837648ac1758c8710ea23fc4a3824120da137c49d48bf88a6034c3484893855a13ea175c1bb245606ec261898912aa0bac4bc450983762512262ca2d19c22caa207cc6d00d508ae0ce924283f706ec9158ca703f6321c47f844b138230d20fdc4c3121623cc4c4844b0afe138461a41bb845606ec262845703f6151c8d6422b881e159c0dd84c508ae07ec115847709da07444138ebb0fea06741f583ff0a12443c66c4509a21e1422262c40f196207ec262840f08ee3aec2b3819d112620ac8874893990e28bc5118a2709be4412284cc87145e288c57f8a04898b103c0fd84c50a12323c45f45098ea607ea262c195190e28ac5178893197a28cc26e87111ed21314509816f0a1113168568ccc83f7159c26289cf00d6103c4e083bd033a40f41748cb1132a07ea4e0cac11382137c4e54ac189c2139c5864995990e30320fdcc87145e26544498a2309c207ec637822f19d9250e49d887521c6251a45fc195190e22fc5f7829b1c4a21d2262c40f0ace08ac0648cb11a56321c4a191a311cd103e2628567081e09944e7806b10e610c40bc920f1d4d131620789cf09892a566ec8ca51b060d1c6c74a6395d635f41a18f16904b3c641a18d7e898b13144848bef117e10848bd440f881e1d4e1d885dc8d5b11542248a38881f108420783bd033a443c20789cf239640f42b382e900d6238443791bd1201103e356840f084e2092356c6ad019234a42a8856d0e02198c3a948c1889a2a523a9c4c511e2260c4608753039e22fc67486ee8d5b131469488f1130621fc2bf84e116f630d220dc0df0005096603d80d3000506ee0dd83bd033a096456086ad127909660dd8259077a067481e89cf09d2298c20d840514ce2b3c5138c651641298e0dd83bd033a40f41748567139e01ac531910f1221298e531854b1a122f3a560d10f12050f46560851707a1298e2298a62958348c47d788ed09c225c252fca5f0a3e340252fcd41179d09664528258901709a45fb46df94be140a356c40f12b9096636f81bb939e06ec45f86ad04b2202c65c8908901722fc4b08bcf0e1218dc2ee83a717ee13ac6758fdb02ce312212cc4c5127a22fc69684c511fe29642b686ff1ed22ecc2628c8710162b041da82589a5b1ab4452d0af17ed1ab635688a5128532e68bd8bee991b073c7e648a58d5a296445287d68d5b159c2628c8d04560324643893d127e21d422986ac914b13144528d2b12c2090465c47538ace08ac26288c11a56260c47882a1039e1d4c5e74d2b91fe34a626289089a4302cc74c43c39406400c0d783c3031d34660228049029d345623b8ed505be474a67cc44d11d1174e22685d32121101e82a87d512d62544228840694c7114443b4929926a24a44958a631259339e0118021003a400c2768cf8904f0064186882719cd213e213840f109d209e3fa8545091e14ec29a852f104d344e2bf85d921c613844744d0f81b2413a235c87308d533e667c8bcd091d204e4ed8bb086df0cb41b747e19a1e429491c881301a226dc3f04d0f8a9612ea686c32d06e13426380864f21ea3ffc1e84d03882e48e2680cbcf214a1c04825923899ff05bc3e04cfb881624fa676c3a7183533ae14982c1210616aa673c4970922335e1868bcc831b14f40c64cb79afe38b407f8ea698cf03bc0378496985b1f3426187d8984b05e44398ea6831b06342484bf79f9205542554a638afe298a23ec47d016d2f2614c91089783137c1be9138879f0ecc1e74bab86020faa5c3c4e31ddd2dee22a89528a1315f42ec8fdf238e1c8c1d3822f0a112af65bd87d7123a2af44984b8396362e0c48e903f12612e0e2b384bf184a247c6b4893296f712fc48f87d9157a24ca5a2c7f9097e10943ec45bf968a2dec2df8fb696f71d6c7db45bf897e16fa5a2cb1910092cde2b384bf184a05bc4994b318afa2a42594c4bf09c62552562cac5130d2a462e7896d118e44122e7c4bf1576062c4aa43d595220f544b687d70b9e25821eac4bf1576258c1ea87d89637231c58cc4bf089a2552562c4bf13192aee25f896e952316fc25f87f8928b2e0c4a28b8312852306460891494870a2c5214a8d8ace10c2545c42508161f4a544ca59074e2a145a289ff1f6d2a1e303848116b91b5e11486d6950b105c205895c94ef167c2824a258a9e25d24e2ce6701f235f24d3c211185a0852460c4c5123922fe4a584c5130d06ee0dd88a5898a106c4b0482d8a96110c7db4827969e0fba412c825098a2132405cae5098a2aea1eac3b501a2153c81987010d520f5424284ba8f6f139c0fd448b81b213da1e9c44b01a909de2be857f175509561da80d304aa0f4a139c241239d08ae3db848b04e623fc53b822b10162c6415082769017335c40547b7891621d2115cbcf0e02198c11587b7054208e4087882d11811ede5458a8922b62a32115c8a50f6e08ac45f470f8b3a1412245c273032a122c4d3870f1eae102c5438b1b234a137415084250a963f1c41349a7934e2f3c37f8f69144a19bc48a482d85422f3c380866310264534377819d105a2712512ca2b179e1bfc7b487010a96321c66c868d22e23edc2778d631329269e22b8195190e2a445988a33166e) (q (ReplayFast.packedGroup 6 0x9940dd832f045609e415881af04423c0475f836106ce0e8c77f8efd05b2121418f422b84560d84125c45b1e5508d60f189a684430ac413c91cb0ace09940dd81af0b560d9c4888efd0aa2173a0f5c0e30a5606ec11081ea800300046bb422189de273c54441eb950a13ac147856704ca11ac2f789cf03ca07ac13c82b1035e3bdc6bb8f0b06ce088411a8efc83d71c3c147860d0e0a06cc101824b03d51836147860d02a23462235c1e50422407c85c84b71efa0d8c542846a8cfb15442a68a648bdf0d8c80284b6820b0414782448389062ec22e7ca871761120e303848316b916ee14584eb2242051a2b6c2af023d14ae295856704d62a142178c248a6b07f40f5452b914a038a08fc2870042006408f92128a2b29642b686ff1ed223f47ee446b9e5e3bec7898d7f044208d221fc67d0b75104e295853884573cdc25b901f03d506be13c885481c708ac07181bb035e032435681fb1faa089a1e8c2ad02ee17bc076815d087d089e25f85cf0316254a0d7c1bb01c6089c11585470b0a0f4420984e91a0e0c1c3f5853d0a5e11ec92083ff1ede06bc29f8f9908820e9c2b687090c6e11aa209c3d101c63f542b3826b02f221cc62f8a9087a306ec07182270456104c5a283d0897f2aec4b644138a8e161468383070a7a14bc23d9241055a38242d68f6f0a6a055c7cc85a110c90f4607182270ace0f441348412887f13f42d84413a0e62a0a1e8c1fb16363f5461a841285d716042bf869f097e2e7a115c0e3087e08ac20a8a850a7e03241e8422b85d644ac0458a8501c614fc21f856704ca08ac2bf8bf1110623d403d895687a308241154127824e12846eb8dd51a6e3a1a175c43f0a2a032411385850a12082422080e30a7e2a14115c56d17620bac3809239221e1aa411583d08a2b10fc27485450a2a116468d4515a256038c29f8a8504122ec48959239224a109a175c90311c22434482857f09c22f1a0fdc5830afe2aac0fd424990262cdc0b7887e844f06ec17582270d5a09244ed89ff01920d64071851513591ab627484c388ae341c18388270a76343c5e64249950a089c17580c901c6486420a87e1214a15b40ce92390e02490487786a905d241543ea422781c62b1417580e301922af421f824907fe0bac06480e3051a053435680c30986200c113884e898712fc26184250fdd130e2618425089a20da261c57d2345092617580e310be3f5406484c30542092443091e512a5218625f8b1911e6313c4c4485fa4323f542be91f71761130e48e84bf123d10fe07183d485d7130c0dd885f0fd60ffc21f80e3119a0baa42fc43f01c62b12427c57d084a20d44308bc110ad200e212885e8d5b1094401443f8986038c0dd843f07fe1fac3564813926212fc49947eb9a0e0c1c12f847b0ce24902356c57d1faa2a4229ac4e9035f209c0d7443f81c6460490c843e88273f5420944c3950a130a262c4171491130e07184c322560bae443921905d62642261c0e3243244ac21fd0a5084e0bac4ab84e711e9109e43b84df1105101629a80951fb23f92071c9cf1516038a113c9b5235e41fc326906119f2089c8fb414d98ba229c0a640e381c603240dd8405198a3f541ac8457084e10fc8ca91f70aa215b4380866304ea46bc0e784c2887f47dc2a8856d0e02193c47188c1087e1312284c4e90a8a3eea262c1a5221e41ec5064405882a1012165c269059510160dd89cf080a40f4274830b077a038c06481af18ae1b7c2778359098a142428ac4172441142668187111ed21a32262c9cf080a0ef407180c9207a29640ce82e906b2297c40944c3984e238a202cfd501c603241ac8a85084d09e647e891284b315f42bf88dc81c706ec13c8cc5139e40f41de82e919ea0674071912b04b10f5e1eb8a3508aa225a1ebc45308a2225212cc259098623a41eb92390fd627821ebc3d7111a332444443d78482355406988bf080a0f5c26f89e88987268c4cc899b080a297a12cc259227a18fc7e084c50986220c2bf84e10b8d131691c89650afe163a261c0d300060f5c03d83c989c2255a12cc86f12060964480427984f20f24436845511d10f2626188c7098a1544220858b034a10fc1e488c4898b255c22a888289871ab443742799faa09e4470855111e223d483189a111dd09e613c856704ca022c26184c510fe260c120857f1fae032c3eb44c584f2159c132808b098606c48d181a518fd130e0d8886f121224040d2807b1bc9109e8528a25176109e613c84270b8e468c7e0887f19661f5a213c5830afe472c644892084f309e4486441390de432c3e342798afe163c32086390b8e3f042bf886f121224040d282790622094447d81cd047e0a141d9d11d1f3d07ee2c1857f155906ee0fd81bb0ace131422b850903f6131421381bb0ace0ecc03580c921ce23fc4a388e7124e30b449f8915082632321d9c1fb098a115c2138c870376334c4a384c3097e2c2451589c70766111c59143b3848230241d98514898b109c43a893b128e137c22a88ff190e33ec61a44c3939228b46438b2b098a110421f442783f606ec2b3842708ae130c284c28f13d9130e0fd8427098606ec2b3850900d60324873884f098606ec4a0c989121623cc48f8c8d1265109e26181bb1312242c44089550afe154426f8455185a109c5d842eb8ada344c38041fb85d607ec0dd89951282) (ReplayFast.packedGroup 6 0x15442b487010dfe196433180c907d2120c539891c88bb15442b486ff1ed20f542bf845d2116137c5a4919f16b9117622e91788893113c84541e183c2154426e857f082a2ec20dfc0010aa215a4380864f037e12fc2248818897f00042a885690e02193c0df81e1195e12ee36987ca83c3000425d844103c112ee00084dd096b15fc84541bf800215442b487010daa06fc49888e5203106fe14780010ace09ac25d881915ca06fc22b821b096912ee00085510afe1374846844103c224a20dfc1bf15c912d60748e6c87a7137c1e9883489071fb481b880c88d70cdc6c04449996622ca21dc4e109be265a202c44d10790fd60ac908702a607520dfc1bf15b10fa64f39037153d0f562c28a7c878326dc4d741fb83f622421ddc9450cbd0dbe2a789fc864715541fa432188162cba170c2e1186d0c7e0398c4c862b04f41f180de85d7160c43542b58afe2f0a08bc5810875015602a8116849b15f462d424988aa0c8211ac44b0c0508ae1458bac844f15fc2f24103820617da111c0a50ff5088622383ba8437421c5964201840205bc85f4201916605cc3df41fb82e61ed20f0c56f0e02193c36a857f08e21f9460f41db89ba307c07182e908820fc2025c04b062906ee0388b3c83230a844584181885e3cb208ccc4115a9038e845908d0a9e154421287fc81030ee4435404f8aa2241200ac41708162912006c45508922542000c00d01c613ac00a80010b0a3fba000c0010376003400a86ad009e472c11340158002003407184eb0376005404087f5060e05ec1968f98810300040c8800101c613ac006804f0a8e2f2c2208119097d00560718567101606ec000800d01c60794197856704ca02040e4818103222fac683830702f6006429790eb00ca00540d9c4ff035f16b40b185a6802b05e443980148323013c0fd8a908303038c0dd8081000200342a384eb0ada2f2c5f58441097e013c08cc2eb22090206000800d0a8e038c0c08081023208bc10381e10a02064483781bb001a0c1c07184eb0fea00041b983ff0a2a18120c8c04f0321046604081bb0ace09940c090eb0002311c00680e303ca0cbc08c8307035a05e44398065002b3a7c6ef8d5d1d363a8401a801482330d6458d804f102609e412486b6810306040dd800101c604641268beb01010466071828703760604000819d24320034275912309f6076c387811917d60c1c41383c109ee0fa406183ff0975064613c8b82830306ec006811902f70c1c9204119a39600040278a908103013c5988ac4807f0ad43364015843a3fe2000c0e30002177400684eb0376330c4e784990a8e159c132803f051e115c00a811904f20ac466a88a10101028e2c38c9081033c0c27581e50dca3bdc0c0823501523b640bd831e807f038c00085dd0145005607184eb0a06000607189cf001a159c08c8001051e115c00a826900262fdc158401589d63ff2000c1190376003407184eb19860004145823b046a006c0438a42800304640dd80e309d6273c24c81e5065e159c13282790562000427f8f0b007e3b6425b801506c63afc6bb8f01212e07f41d18deb1de2025c111403fa03e070c778817b1e020e8c04040159e161b7c76c8efd090a0052000c11901c6273c158800d09d606ec66182790ace09948c0849903ca0cbc77b819121d637ac04d80010b4229dc10084ef1de2088410d83ff007e06cc0bd81890dc63b6201fc30900920fc2000d0eb1dee13ac0f291230e0a407c01f80008323046407189cf0562003427581bb198609e42b382651dee460424c81e5065e06bc2d08a7709de08841ff822b188a21741078deb02f6064404d8ed9063f0874371422b80360c2442e90df07e106be77b81e52246086480f82130003000476c4119801a038c2c388a51922028e2b382650bda21cc0bc8ea880fb482c655404f9652254c26f8982801b06ec071807d17d60084027800d0ace10bc1b7407d87aa013e2b380e3001a177413281bb0932273c0278beb03a20ef400c807d038609341588065098e10bc6bf8f231dc63c9c78280a30dad01f62e480e2809f2a1407181af045e046427789cf001a177402782790b5624442e68938809f038c0d7800d0bba14ac147811b009e425c0fe8fad222e2322027c0e3001a17744e785670a5606bc02781bb0232296422d8415023613bc8e5826500fa0a4c2d584831d8d01f6147812303ca0cbc2b38e5304fe14e40ff83232416009c2178f231e4e01f46f941af81c600342e44181a03e070c0c48210823300348b680e2801b038c2b3880b037614ac07181af0ace09940068181150a06ec2b38265080a038c1478d5b09fe07440e38beb0a8a13ac27d81190ada078c10a86af028608ac7f290fd1fb20d9c78c8ee3196e12843ec422b8a7614f429780c103d705840af85948303038c0d781d103762fac010856704ca00340e3832f03d62a1411581fd065a10bc78c8f231e5e3b8c77982d903010936126853484570cbc9208f8d06ce3c647918f2f1dc6328c762400d880a07442a284eb065e126423b903d077a43f47ec83670a723d9411584ff001a2a1478c8f231afe3bec6318ee2845713ac53341af81c6159c40581af074e14fc2df41eb81c613ac28241af8ace09940dd80e30a560a3c4e781eb009e13fc5df850108822a141159005217212d429a81ae8457038c4e784990ace))) (q (q (ReplayFast.packedGroup 6 0x99e13380151faa460476588ed11ea15fc28843c18482090c47d4267802a231c10083c11faa2474133890887830aac46385b31faa19f434f908c8403229410042cb8d1a141c416422b874e20b2100c001002a08047ea822b14aa15f4474840511c10806100822b91f23b2c4c3420192a611341e041bf851a0b2a08cc1a511e500de29d8201209d00562b38015006e00b41468118835b14c46424037802a00b455481bf0476051c0d68036837f06fc8fd83bd143a000491d84c4837f0f1c01681bf155208aa1e3c015037e00b44e58037877a00da0dfc015005a06fc14685670231078610485cd211906fe1de84e9082a005406482090aa200042b584c51b2e1c0491c81811a061aa42e482e9078e07820d6cb1d03c5046622b817b081d00de27d8ccc802b00dc00083bd002a488c08c83d7146a292c2bf8c74823300dc89581ad002a00dc08c41ad877a00dc00a9223000215ac3808427129a438c4b24119800206b44b24015837e00dc08c801485b7034c16d41bf82320ef40009243037d0b6e68590a90ad106fe0df87010ad2144c2a688bf113506fe35483d910dd046608c80010aa209047f980d3084d046601b912b0aa2000420b85690e02193c6aa8799110500de0bd8001077a14fc2b587011286108401b8901120e0eac1908904806f460401b81190fe2254208cc037000200b40df86c90d2d00de1de853f000215ac37f865904823e84380864f037e00b40f2847f195e44f401b86d110ee25544a880c702322edc1d38321129d04663a6856b0e0e18a4277895708ea439425484a705b605f408c46d1805a06fc26f89470d9300041de853f0ad61c2431b856715ea059c60c458987c21c4a0dfc001077a14fc8c081bf211a0f262c0857f12f506fe00083bd0a7e15ac3808427079206fc47a43c98b1220fc1e44697990e32c484545c98b9248e482a89d309be27c21e0c54b0afa421484687010d2e45c46054181878226dc0c046b9881a3fea34bc8f109ce254a33ac44906e20652336cb8b17362ea465f8b5a8cbf2a2c3ee840d12e5183e5688afd06fa2bca2f2c55d0bc918364ae8965129a32fc4af44c5898a422a301d11f1f251316262908c809f153c02745f782be054c7ed45efa1f22de22f2c6b90ec5173e4bb887f123a336c4b6455b8ab6295c2ac8a6c8ab7156c2ae8b908b9b110c22689508b9348e427384e120aa2d4a2dfc7a1170916ae4f18b4300f6233a2d3cdff1a9115b607884c71ea914e66088e16898b15342a884c48a6b138c2c7451582e61452295d11f16c1145640e816b1171133e228911a83ef115403d81f6816302c436880f50d9107a60f480f51a6512c626787c286830d042588d4c85e715f417944f7907a29a2267c16f103912fe67f881a896b16042c18aa689073e2c19c40a18142398a12dce671e06096c770435380f62dda1a2ceb5067a3aca1a0cbe101fe380a199c34509060d5c1a583511b0d072e40883411e960cca058c0b1039638ca1a2c48306a60d341a28d9c86a736341a98f408907120c25a83470692368225acd99069e3d42258ccef1ab11256274847b092910962128f2c8917122c6b743f19056483c1f8449f8962127c2508f1e89633b7424e8ee889173b7419e8ee089073d0c79e83551b1111767838e6b04b63b92224ca950c1d0cce1a08332884b403c6c043e994c60fa21e7cb3b079e37846be43f18846102442943e99b023ca419e8f1c87a7240c074895c879f3c341988d78875b3c7c77484a11e650ae64dd82b920fd09d62c185c684d741ec50441e183c220ba133c583107907ee17683ac83c311b424a41db8cea133c13a41a989c2422a0c0c4df1351046638d81a881ab293c08c402d83020354016840b10a106060c080d5005a102c3fe41ad8aa215fc846418181aa159c13381ad0aa200b400081790ad61c0432781810d2e076c000816f1d55076e6aa8814830315fc0c08441107a137c3e741ad800200b406a81ad0afe159c25884df080906b60008457030315442b587010c9e1b542bf83ff195e030c1f8920f03b60c1c3fc40d5884a00b606a890d01aa1f6c01680d5000215442b487010c9e32cc441402d805a060400085510ad21c2c32287010cc6193c06a81ad227a23d43798920835b0324016c181000215442b487090c6e1c0432780d50ace44f40b2819d03c209ac01681ad162a2be45a041e1800215442b487010c9e059406a896507aa26444c191a712ad060649a80d583021f1c06a8181087615fc00091f7211503560c081e101aa00042b3826b02f23aac0b481fa83c303540c08001112215fc22484df142903560f081810ace06b450e83cf09be035451a43cf8ace06040f08001035a287425a41e1800206042b787010afe242426e91f70bb106060c080010ace09ac0bc88731d5506fe26f88e8830300040f0856704d606fc0c0420181b603645e641bf837e115c1de820101920f4c00085510ad21c0432786ff0afe250423a9155079e32ba1e9c1bf02f62a320c0c0010ace0602100c567037e06b4000856704d60602016c3bd03ca00b40e881c6835b0a3c22b840f02f62fac18381d1035a122a0f0c19d20b100b623f832f1e5a49047648ee70a4a0d9c6c0802d1e5106fe2b3826b000207840df817904023aaa0dfc001037e07842bf880521160f4c59f41bf837e0784000845d0002) (ReplayFast.packedGroup 6 0x1761a88ee2801f3b94030800f00ba018c01880870915044633f82230c85018e0888ee480bb1f9401e8e1d1dca018c6b7802b013e01742ea81210bfe3b7c0308edd0742015c03b87eb1cae02ac075864702ba058c7478ed9053e0b4a031c063001e01ba018c03d1c3a04ac018406380c6044600783b080c73b7c0308edd05b2003c76d80630d423b840538216810f32ec6f34063807a387401c8edf0fe6179c1c482fd08fe065422d400f801e0cbc76f80611dba0e8402b8077007a38743f2836706d63b846b780a70056017403185d50c2217fc0b18ed904461ee40ae81611d1e395c056812505a605d433080ea801f0cbc76f80611dba0e8403b803d1c3a3b6c007836d1ade3b9c0ae81611d1e395c0928110801f018476d832f1dba3b9c007807f82ba3a3a007cedf1dc2029c01e8e1d193201fc09280ad071200e416c805700ee1a8c35090450d0a17048118f81001e0bf4122847302260ee42ac848108be3dd203fcedf07120eba030c1671dbe1f944d28edb0bea3b840538061065e0d946b78b930bbe17cc10b40618656333c19282e5003a00f42fa89a50856413c043815d1bce1a3c018c0611dc63b8401e8e1d00623b7c1c5839b00fe0d461a88ee6871f0e741c7406180c20f1476e83651dca17b419543c59dc200f470e8031073a0f1476d838f871e0cc403f43c58a4a0186770803d1c3a00c43f28d6f078a01841c58ede878b3b843f68d6e86c30294629435f81de2d2a1a5c34b1dcd00be0178006852f0d7c84d40979fb23b6a030cbd3012e1c3201ec7eb1cae3b7c030803d1dc5018602980611dc9044601780530fca027c0ba90c50baa048432381631db20a5c0ae81111d1d01861e2840b06c23b741d087fb1db62f146b7802f1dce01dc19780610baa1a2c815849f02c63b640ab8e9b04461fe201ec3ff007a1802030cd6f0fca01823fdc3c5081600f41b38ee30c0315e426343c59dc21fec1e240639ade1f9430080628ff700f42178ee519a2116a205c40b007a208c771440b807a10b21e2c3c51dc500f601e840b1dc63b841e2c461013900f62058ee1007a10a41f28edb1dce0f141c48ede878b1f94000883a807b0f9476d840b1dc20f143f287fb1dba00f46b78edf069200bc5c9838905ae200a3fdc3e51db60f8c2058ee106621fea401cf4f0bad1fee3f28c9b104210c41c78de70086437c60b808888170ec43fd8edf100a3b8c76d87e510063e4440788111bce0e34205883a9023200c02190df07aa0222407d205109520162148ee71dbe1f94000883b10ce0df442d480388b63b923fdc3e51dce00043f285790fb91fe627f8ed68fe70ec477047e58fca027604e8e9a8fe342cc21747ef871601fa3f6c3551dcd02760ab8ee480ff027467e807e8fcb1f946b787eb1cae03cc5f28e1c8fd7058477247e580b2059c07f8e1d210e210a3f0c4611dc1132600084c88f970d5c773404f809e41ea25fc87901961f421ccc399097d1f262c1858f0c8218940ce8f830dde14e611781cd0a711a3622780cb196605ac346448389ce171a199c48306651f0e44f80d314991f068839090818314ec29e80c0836f03a40db45cd865e0caa0dbc32f065639f40a99087036e3acc71c80ff1b2914e62758c7684430ee411041e983d2173429c471580361c521a2c7c1068907564eb81d48f831f041a1833b1ac11f0675783551abd1efe8cc89848f6b10c4683842e8f33163c7af908c8c17090414d860a85430a842ab474d82e62ada394c4770ac240148e947098896034420c8bf50c9e1aa4384471b9ec21c5a027c19d009d1c3e065816b15611c2e0ce80148e13094c28f91668e0f13840e789bd20fd1a6e00090588573191431f864105710fc61f88d07098d0d161a28d648a9b015c03b83a1208d0e660b587c0808f013402390a0828f153460289f280f3138c17b9041033a17746668147173a0e9c27781cd00f2211434d83988b53100422583b5212216a439187270d5218dc5c78c948e0b0ac400946318c620c921d7c331075d1bee37d80f0850305540ab90b281f7308414080fb174a04046a740fb850203ec6a146f39c4635d407a8e5e8dcb13fc7e946e38f8a1f243e387cf0faa324c3ed46d79c22358407a8e448da7220c438887d10da21dc649886e877f14ec86783be8da33f8c65046c98b023f7a0b8c5810bb205c2293c5271f16123a01bccd7006d1a7e1be8ece8d2f1ca42db468d9f8604c2100c401040119f64f180d3111518a60d28b068b9f1e847f086b88b9b000c60881ed1c4117263e782f70fa116ee2be8cca8ad706943e240dd81ba2db22a6c7f302d6222a295c5830afe203a288c4e50a21144e2be86a48a230694888450f876a15646634507889a2d9227bcbab1d11131629690d48047008c86b44ab8362013a254c269095509ce2a88273082d129e00084a7082e067428784dd20b228fa253c001082e06748604427a18613da20bc04f0059103e120857d1fad10160688c5887b311fc29543d78b0a33721e3cbd90ae5099e2aa8d7284ab160460041f18b1a07c2113c23b0b750806229825483c3155423141bfa0222f940a2404f840200041138567009e08ec15681be809f0054000822701923f5402781e0844f0804133814723020f5c1e381cd199a13bc27c8227041214fc639895687af005410082670b9e0f1e15590731fb5)) (q (ReplayFast.packedGroup 6 0xa44293829f0a860c6c25e83b10a1611241f0871307d107ae0f584e90522149c14f8911131a0c6c3ef8c67085a15dc25e8cdd110d07ae216829109d20f5c17e82550cba1b3c14f83ff03d624043e3886f075605ac23441eb853e0a4427483d705fa0c6c2af81eb0a4e0bec2bb80e910ee0eac1d88e7685fb220448585770fb10bee3ed87cf1fa611d427784d50fa9095612a8901121a11d47e984ef0442241a12ac4e907ae09543d9876310f90956120829f0aee1f6c23a82550fa90bd61e3829e85cf2fe465742e599ce008a05dc0bb01e10b7e29f855a83f70ea40fd42db8b021792040c58101010b4e2be85d2806b00d41c741ef889e07b40f791c28573032c227812c853f24fc14f89150f9a0ae449e84151ed90ae649f87cd053e245412182b912960a8447f42b98572249c2da90e703290ae614f8915127e1f3464b88fe853f1f3447f893f0b6a3bb4051893c852313a414842978b8e301c7e082e91386095a148d03d077a0ddc16f872884e711d4287422583fa13ec28241f583a20a2c276875317d607d4009822310d107d60fa88931999088e00c823b05163f6c08f8719109107d62ee8bf709da40f41348f7d06ed073e2b08d15092504a627484c300d5026e0d2847109c2090c0e7907b176a28f4329864d00720a9c3159061174e07d426b84d90dde026c094838d045a0e8c82442178a8a3e720c5c19d082d05d62bd803d89d200f20a3c44d13c904d60d28624821f10a4095810f028e05d405184b507aa110c0b985d90e22171c35a86bd1f8204d40a38443025610a43b18f5b0c1e051c1dc8429014612d44e790e7131615643368cdf0486283a0bac10f028e10a405184b507fe110c6654135826a27aa0a3c429014604ac5c28175154e2bcc64b8a60821f10a4095810f170a235c2bb8a60821f10a4095810f028e059c60c8514821f10a4095810f0a2a45f40c588d713e62bcc06591ab21c248045be418b885204ac0878515028f45f41ff85811995043e214917d02560ffc0878b95240204342ec87110b8e1b3435e8fc1028e062c2de8134821f10a48be83ff096a176438885c70d6a1b3435e81471f8210a4095818b021e04d6214813514ad062e46b8cb314c1043e3b185bd113e043c507417587a20f5a0a6cba10ec504d60958429196644fc46986ad171504ae21487dd000204ac1ff81350f761ff42a888510ad21c048718830826b129c1ff854f0ad21c04327813502f63314183819d00760e9c190913d0ffd04d613988008257129c01680a30d5a200442688071ed604ac4068bdb10c504ae29590e707ae136c0c5883482430a340a6411388a20bd436d8c02820702641e140d78572163a060c2a9005902960798d52813b236c46b837d1195026665a8490812f137c31240878522356a03fc2a91f0d003e132800e80cf127c60e406391c2069448440618ad61f5a02ec45305b5003e002800f131501462aa83b5080215f46658bd10a2617841798683014e18cc1cf822d026a0fda027c7dd19a21f7a026c847083500f623b848f134a0dda01dd06f1fca3e641738d0c80630134189842906b500be29d848d07dd00ae29789fa804b4214380864f009d00461e08252801f3e5c1d6400b95f63c22003c15d01820092002c09d1dbe00141d0839b1dba3b840038f7d1db5001e772800f1dbe00141d08edd00163b8c01e8e1d002235bc01580070bae179c1e682d705f60de4257807e80233b940078edf000a0e8476e839b1dc20d8c84d8edb02c200f470e8ee3079a3b7c3f28e57015632ec01d8de680173b8c197909b06963b6a002c00f000a002c02e8ee08017003c77180050f9635bc04b800f1dc60d2c002c0051dd2018c76c800f1dc63b9476f8077007a38740058d6f0056027c00380110bb6087c11285eb1dae00bc0ae8de71d1e07fc0928103114e3b6a005c0051dd2018c76c800f1dc63b9476f803d1c3a00c40058051043e089476b806702ba3ae474780ad024a01847ec8ee71db6121416b86f505fe17c42fe400b801e3b8c76f803d1c3a014c00580571cae3b7404c8ee1052e3b6c1e68389010d026602b8edd1dc600f470e8f7d06c60c9476d863b079a1e0a018c0a7014a00c2028cee5000a3ba40318ed9001e3b8c01e8e1d00a2049403f40519dbe01dc323861f0fca0d8423080319dae13fc770402f807a38743f2812b00620d843fc401180a20042002c00f000a0cbc02e87f2800b018c76c822d001e3b8c76f8077007a38740028d6f00a200ac04f8011a012001a002c0051db6003c77184611fb23b82002c0631db208b40078ee31dbe01dc01e8e1d0fca0ba41e6802f1ade0014029800b00ae395c76e803b1bce0044043838904263b8462e83630f05021e76f82d7007a387401c87e505f61a1c2fd80d7024a0564747403b871a1bc2002cedf00ee003c77180631db208b40178d6f007a387400280111bce02641c68c23216900461978cba800b3b7c03b800f1dc6018c76c822d005e35bc00280a7013202947708de71dae3b9c00886810d16148c76e83630761004676f82d7007a387417f84850df23ae2002cedf00ee08b40178d6f05ae00f470e83cd00721f9482390b5140e17e4342904d0c3e0bec1c68de70076084c818812303ca0d843708ed7002230f40028ed2805f01441a6809f201200ba031c1631dc9018600787e11dc5) (ReplayFast.packedGroup 6 0x13c2068009003a115c1e383510a11007603c801d00862464042803300950216481804f20fe193468e8659032225a2025c01d013e15ec0e4804f0186038407f801d008624642c18903048215ec4b18079009e0f4c025895f0772021474281610df6367a04fc04f07a6391c0b08eb6808715ec02781c90086030c01980bb013e03861908e9c81770074481824100f2013c1e980bb05260aac2ab896881770a347428159017609f2019c579003a257c03c804f07a615ec02585430566059c16182c902a600cc91c8170813f007448182410af6258c03c804f07a6012c68e89690afa0382021c57b03920074481824112c601e402783d3009634744b4857d0086027c070c0850772257a04fce59210e387a042c4a109362272021ce85210e38fa00ec079009e0074021824101a2241c588890c809715642ae890a8087114420f401d8af6013c03c890112aa2534120855d01d20ed4068864b0636182432d86b5020e042413083f91a3a027c1d285a912b50026146804f00f2010c00480bd02be056484380bb043609f40858441122e3db44a640098012010c0708c31010a007453e804a81c3254c0d888e9034a3942025c04f01c2347c4a6401d808615ec4aa8085001230c4099804f00f2007407d894d01a2380418d8a1100960dcc14f40438012039c6188119008603ee53e80db0241010e08c808501ce00240bb804f00860bbc1878e748087039c2bd8fcb0a5e03ec0248a1100860d8207dc0fb20221bf46e98e75071a3a0208cc08501ce05dc027817f02322afc37e80fa8233002403c80e7186215ec0e48133009e29f40d881211ca2030c7e585330a5e046414f84f70192077c0cd4119863604644c0417f810a039c0bb817f211e34920bfc04f01c2019407d408581ce15ec004801f003200841f580851cea1884032837281cf03c42fb80e6826700240bb817f1fb62404099890882ff06c40318e5101e2039e00c83f4801305fc84081b1009e039c0bb906f001203ec53e8c3282ff05dc03c804f01d2242448081331fb603a407380631ad63a5c5f280f3052d04ce22684e300f20a4c2bd890b0ab23f2c2af8683122100ce0f28123186239bc730821f006639448378d5702661a546e94133841a1aba019c21f1862048c02780331ba6404409d81330d5e08146ab8e4102fe1bca14bc1b11c02386c074806280f3013c1ad895d129e01e44b6897108a203442bf84df1f9614bc14b4079929e013c1ad895d120a25c412082f701a227444768451069a01e21adc36b08ae2414120857b12de253c4b8857f06da0a7c1ad8c170a1223b44b684c10fcd0db622b8fcb078e14c4296896d182e11344f288ec86d72414027887b01960dac4b68fcb0abe253c4ba845509c6103a1b5c87b120a013c1e3875311da253c03d868c86c7090417b869086c3440c1b9804b157e3484248435b851a15e42c9801306a201b410d82c3099a4224407435180da002218dc0e9063610442e68e79210e38da1a6d0d10db9037606e83248697055460742db9f56053421b82da82e310342218b69087a10dc0b8432182ce387c07980ff1cb235c40ac872085ff163c36282fd8c7e147217dc0d1180d04966a5812520fd0bc62048512846711bc28841cf9f0618942c7822f033a19044d98210831711dc0e7414f81a212fa095c369009f1f3c226804f0fba0a8425387d6809f045c1ff87cf0af61f643e98d1d0542013c3eb411782561f3c15087d7022e1f7c3ed814f0fa227e43ea414f8fb6157c3e982a10fae15cc14f82f107e61f5208bc7d305421f5c3e784e30e5a1cac2be81170f6616ec169887302de13bc3528ccd04661f1403087b6822f1f4c2aa857d022e030c15087d70f9e138c396872b0b760c5c0b38683170e1a941538b03075216742cf84eb0222053c3e28061229d04ae3ee82a10fae1f3c271818b23f1045e17d87d305421f5c08b84a70fb9045e15087d70f9e138c17e87df1a3a04ac14f83ab022e1f5217ec2a10fae1f3c271857d218e1f1a17dc2a10fae1f3c27187d10b92301a150c7d305f60bf42b087d905421f6a17ec2fb00563f2a17dc65f0fba1f1c385910e854313a40158d1d1f961f7c2979161091e1c8c39382e90d5218dc1508d07053e1f3c204870285431f4420a81eb876a4262027c7db09c61f7c01ec4f105a500ae0f584150056159c01e8cd10aea013c4b4852f16960674202403d807a098a0f5c02b007a13a4214829f18ce0a4429381c903d605e443983b1068907ae0d581dd131a09e40f5402b82ea00f4274802b0852098c633829f0a4e09561d883e8805713a401e83ff082a2c0c354825505423ebc174802b091d0a86481829b125509561ff84e916061aa42aa8fdd08c61c9439383a70cba140c28584ef045e09547d784031a4e0ba414f83191f32125a12acfa7125507ae21481ab04c6149c158800a807b07ac01e83c704aa242c3ec8eed12c509561ff81eb078e10542ac825505420bec3e389111eda157c37588fa85f707ac1ff83c7082a156412a82a109320bec77687de85f7157c27481c918d21bac08a82ad1c12055c7ed8eed0dc50a861e38969120625347e9896509de11d426a895e84ab0f1c274857d16061afc30686a9076a37447d787c705d2090437b8fe483d707ac14884e9085a095448587d905fa090415081ab123d095621684e918ce)))) (q (q (q (ReplayFast.packedGroup 6 0x2c2a0e5c4e901de125a0e0c4e90a5e123a0d5ca8b035506f62c291cc836f3f9429782ad0b5906ae104819b9856060484541998362105a088c7990a1a146482d403f807e0442028c03f00a1065e01f81fa80ab00fc02a4195807e170a0c8c03f03ad061601f8184830700fc2e0417f807e41420b8cf1508d63c72083c28517aa09ea081c1070ddd03ee0ee81030b4a0354197855f08fe00240d8918b01f6052414082ad1c12058419581711a62228c0e48e551d7905c619786e51d9a3b44036833d1ad903ee2d280fb0b65059e14082ad1fb505360b5816f102d052626089788273056c0ae90b28207040c0ee4137832e16e40f14133865e10b40e541038b4a0354197875281f70ab44bf40d592fe03ec081819501aa25f208ad0731f1d03562af8573082a0354375813281ab157c2b9813701aa137457688570e122dc206ac55f0ae604dc2bf8fcb07fe04e42bf855f0ae63f2c1ff8ae315962b5c06a8aed139e0704238811515dd04e620a8fc50b8e05cc355884b10ae20cc0e08840822b1a9c8aa8a188207040c08a413795e22dcc3848858822b07744be410b89d20452081c29f0216040c2c2850921ce11040908133809e045e4af896b1c0e3db45044103855a022c0998c0f02060f1c4f988d716aa478c02789f700f6043c0b58de2820704cc8c08121139e040c23681371f960ffc08b887d12d615dc48341379316235c5c28aa716ea2e242ac80d30b8a1a9c2df410389d215142c28103169504ce297855f1696341c46b8a61170a06745ba82410401048627485451a36032422c86eb0a5e341a07dc0fb021200540ce869b145103ee016810909d2042c20b8fa9033a00045458bd5185215bc380864f01f5046615685a108b20b3c683852f181d042e274821703a20ab41118bea8213129c4bb40fba27a09aa073ccf109050386485898d12de03a42ab851f0795026e1538352811f3cc42508f1a80ff0a34154811b00fe05240a58c3f1acd021601f809a810741ec3098c8080ef09b406f817900f2021203aceeb131501ce161817880e32c3c5938221166900fe01f80730ea228dc3a7403f807e039c3a5403f807e2ebc30c8fc10e9200fc659872c807f1cf43aa80e7007e0324041803f00e601dc03880e10562023c07d877d0ebe0a6c74a8df7026e04e403b80751ab61ddc7ea876f0ef211c42268bec81f7020c04782b101c201cc03b807101f61dac14a82391d2a37dc3338137027218ac6ad87af17fe1ec207dc083011e0ac4039807705323a540ae8f34811f01cc3b687810ec219cc84f866e810700fc039807700ea020c0ef8e90810700fc04185850a8604dc09c863d0b45020e03b807100ea077c6f4403f807e01c403b8df9007e057418f403f807e03ec3a3807300ee01d4041808f1fde0814748408f882a01cc03a8109011e1e244548774811f01cc03b8581011e2972084c07300ea1e1c4548770811f1b1c320863517ba46c43b74083807e03ec3a3807300ee020c3bb87a517ba18f43348fef0c6a29743ca4083807e03ec0e8807300ee01d40f18e90807f03ec041826f0b4a1d1c0f28543011e01cc03b807509d61abc7488e8d03fe3a4c157803f1d29020e07d874700e601dc53e81090106042c3c5878918721b0c3158bff0f19042e08584df09c61eb2085c1190215020e3a38a7d09d6020c039807700ea3a4410181ff182a194483b8ef48233105403b807102321e4c17b83970c4e0c5a08cc07300ee01c461c86c30c4e18ac1cb8bff05ee1e5a085c0730f4a064c3ca41098f4e105403980770f561e3c3ce8a5d0d7a1c4426f87b0820f190434b40fb8272305c5d1874681cf039c39c80e70f5201cc03b80fb0f36041c0b5874518721b1c3208bdd01461dea083c0e70f5201dc5b487a281f7034420c875c81cf039c02780fb0c7a01dc0398c3900e61b1c30e864105722f7400480770212041c2148791029a1d9a083c107127d042619781070f221dcc0d58740820f002403b814d085a1d7c0d5873e81f701dc0398a5d0d821aac00483ff21ba0ba431a83b70b020664397873122d61cdc7f2873308da1482073c79f0e6a002403980e70f2610a43c280fb0eea2f7433286670cd23f04313861b20fe0ae4061874308ae01dc038878907560e4c31e82e919ba14dc1f740fb8e6a039c3c985870ed215dc3a1863d19b9039e2258dd10d6218fc0b2876881c3161c38240cf919605bc56840c5918628c456188bb16710276347809d1186232c1d58f208177169c36b409f84ca327c4ac4087939a013a042c8471c1901e628a84b08097161422c808680870714623849480673f5c1218922803b26e41b78b96802f03c42fb8a02801b01840b59066801301e4027840d003a005c1e38009001a013c03c8577120e240448484e302d61c3c2dd88fb19ca244200bc009009e01e414f8577120e24040b583ab077211a4367865d0af63fb44854009801201e4027886f002e030c43e83b909e9005e004886f048201e4027801d10fa00cc06780c501d2157439e873b0ec60b6c0a686bb05ba174464e82610452060c00b9013037a126423784a3093621fc0db82f48067013c43780e91c02058471e401d8012013c03c801d10de3bb443c401d882a01e42bc804f081a00240a780df0aee240c6e88f6d083e05ac35888fb047e384c30e82850586476c15c400980f2) (ReplayFast.packedGroup 6 0xac10381f50a0a0a440ee84fa806f13b4248802b040e142c45a81f515cd00ae01b802b08b213b40fa800f18da1c14373403789da07d401b84c513f500de45a83e103ea2b4a015c00f09da1244837802b02322ee463d402b83ea22d4174841504c633442bc8b1706b20ffc1b38c1b045e00ac13c80c10139001e0e881c303ea003c132802d000e00dc158859b1e0d00de0fa8265000a00dc01680071a2e262c047832b05ca0cb201bc1f504ca00b400381d1077a3aec4c581c708f20014196808e800f116c87d800f09da042c0228c6d006e07d40ab816102c600b40038049042a01a4297848d035e13fc0ee809e80d307442c281f50a8a22d436c80b104e2150405b83bf03561162024cc6d03ea1bb40ee826520de021a003c16103a213b475d8497214211e402388d90286001a022c00f09da0a3c08580451d76125c297845b009223640d9820e809313b40228ebb077a125c22d8479065a0a3c44784ef0dfa07d40168ebb08da01240ee817b04ca25cc1f4807080934604276849705d20ef4024404588b60a3c00781f503ba00b404b4037806e13b40e8853d001e12440fa816120de01a429e8263049e011402780b50f6a03f2034c1f503ba2fac13280b502ae021a01bc53d116a07d40b181570dfa0584131853d0a6615d400781f50f6a0fc41b48104801f003c044845a801f02240fa84ed001e124445a803700d201d468a8561213600b40ce84b709de243c49b89df132501d601b8089152d01a60e881c2806f13b40078491200a003c45a803700d215842bd89a5097101a60fa808904ca0fc43da824a806f003c45a830309da02642488089050e00dc5f5920b023a08947cf4037801e22d41818d070112074401b832d01b201d201bc8b50606341c2768099050e161c2a2921317d6482c06c80bf0aca1502007c08909da14f423b800f18960894297800f006e161c2a284770a7614f40628069024e36cc5f580b3017207d40bd80d904ca11743e18e2e818b022423b803703ea14bc23c812713f60312093c1f5005903160fa898b065209944b98a7f018900de29e800f1b6614bc044811d17d600dc8a8806a805700ac49640c19f060adc33b86a90d39003e29e84770a5e161c2a28f6f001d01d627d80c1038a01d2007c477011213ec29781f509da29bc06089fb001d0226044853d0a5e049c099c2af0b29049e1438caa811307d401682af116a13b424881f50b6602242ca86d90161022614384ed013222d4248815d242609fc18181fd16b101260fa81dd005a02240244097a2fa067403c8127141e290404b8a70824f090449b84331245017e02f8d76824310240f040e38002038a08cc3d500750366143858708b243a2025c04b03ba0362025c11915b62b745708bdf0aa6105402582f2823343cc06cc02d15bd012e26f8ac6808b3344008875304c5004601d89cf002200b4044804505d2012a061c02b120902261ff8d1d098d012e20a81dd0091004602282e909d200ec2c285450096157c6688fcb03f20ffc1b3830b055a1fc460d808902ba055c389812108b20514061809d080e1ac431f8010809703642748045139e0b7c174818d00761054263804900020054691819d1f5230a40cd4049931625cc4878967131e09042bf8272808b273c274849720060cb4093803b026613a424b848f14062f3402285450a7614bc0248fa9031a00ec08c81ad009606dc2ca815d050506de274848f0a5e00ec08c8545092e14ec0248a03179a01140d682af009506b604981ab8b2a303c38f411989d2063424b8fa91852123c2978a03179a01142a2853b0092049c08c803b1c120ab40ae815702c20514369814508fe34bc150856d0682053c2b384cb0005049e27486fd091e14bc2c28545092e123c29d8f4c823313a462b89cf0389036601d842e813b00ac4ae403b824e02740bd8d070a7606ac01d85850a8a1ab40bc8a0300923d3413680f1010d0276274809d16b102ee016809e813b049c27487f5013a330c183817b065a06cc7cc409d8176027427483b10a0613e427781ab230203642188d110665036649f8c871382441408c898a817713a409387f50b0a02ec06d80d9179a2d2c1ef848e817706dc27481ad017605120d6c6f9114e125a05dc1ab036e02ec04e8159035a021c0378b8c813b13a40d587f5064a06dc05d81270762022c0de8c85013906f600a800101de0fa478e8f291c6237d461d8f25073a31543f741b7824e0d2a05dc03b035609b2052c0bb06820d141aa833b014a351a0d5c03b03b904ae1a183351b15049e2b1803b005a14bc68384e90fea124419380b0823324fc59a847500e102c62b1855f131609946238067000a16bc047403b80760c1c058852f06be13a4058852f0922158c1eb803b230214cc7d48c29033a0c1c2af854902320ec44a487b50665046600081aa817b07a4470886d0aee23b2058c2ad00760c1c27480bd01620c1418685850a8a16545ac816100de06f45a5847b000e0f9c1f28713025502f61628b5881630c1c29d91d907ba0b84636835f01620afc60740b1817a09a40434049809206f201dc2ad09d206dc1eb803b09fe0ec408c8497091e00bc021c47b0ce100ee81e8043007605ea021d03d008613a41eb81c10b2a022c0b08c0f190a16142a2832b039649045019003091e112429d8b4f009e02c41a088bd024e)) (q (ReplayFast.packedGroup 6 0x1bfc36a8f69084e000406a80cc82c729f40b18591051a08ec10c901102c61644146823b042240a41598385012a0dfc1c0817d02ca4174344906a82cb0b0c0094163a0de2eea0abc57d19060974179414f829e2df48e1414f8b1a07c487086190c363f0433d825703de0aea0a6c14f20e904a60168ae882330464094413789d63fbc29685728123024409b4149812211f2096c0911591049e048871c82430244318411d81222282089c0911f69042e0488712820f024468d40fd8122140207dc09105c503be048818e816f02442a040b384862ad2042c0850e0d01764f78960806f0a7c06e8170805700dc2b3829f0056027403580070002027433c8415016601745298965035223aa059c001013a0964845888309c221b2015c037016e13a40598477077a40f40168001140606d40c4835f1a2a1b7c256809106f60a7c5ac83b10056162419c40b3806e13a43fa829f002a0c9c05980ef091a0ec422440b3806e13a405b803b0ace00540168fa90fea0c9c000819d243201ac14f848f06be0dec5ac80b3020e0d648c08421033502ce04882c1057a02cc1f08f2c816f049c01b40b3806e0a7c1ff80b7016503a685181e7159900de01b802c81cb2f3c2cc4037853e108420b819d006e129c072910f14d1039620b819d094e2f3c380864f227a28ec1d5882d0049035611d84eb0596009205bc0ef002902ce2128825067e0d5c6bd4025816624bc05b802501f6042a05bc0e901fa0394012800912fe035414f83ab089a0484149842d016e004c66e84db05e103f607e802481d325ac07280d5053e0eac012800907fe25fc22685550f821c0c27786cd0d9e1b5432b865d120e039406a829f009e009400483ff04823ef4074851b04c20fec24381b9063212dc0a44109879e0a7a072c0e5004a002406a842c81cb02dc051802514722a4c4198b47141625fc07d801716a1035608e80250226002421483ff02120cbc06a857d025a29443ff8a470b523ce406880b509de1aa4072899d0d9a0a4c45b412d804a044c004842902120cbc06a896b004a00241ff895f1dda0ed42be84cf1065044e19780d50b4a116c0598025016e2b8c50c8817081a282c0748eed14f6012c14484570852086c7414109816600945768b81001210a442b8b711dda296a059c113021202cc027811302e604b40d28ab3016e028c48d4113809e04b4012811304820a6c2ab80fc8227044c0124109809e04b42be895f0bd22022059c11d025a15f40278109004a02cc05b8457009e05cc477828f025a1c6c7028a090b0e43a2084ca5117020a6c7f381090ced02ce096804f0166291c3a68a50825b00944bf80fb02260474096804f004a25fc07d80b71702325c0518aa2825b00944bf80fb009e03545b880d1083a2e0488a84f482570a640e740b3882a04ac059857d0bb220cc26f88588257182c068895e823b005c012c025005a25f206cc19d0a7100964be84a712fa00dc4bf8001004a25f401b897f000203640fa854b0afa02dc0648aa5135604a42708235153503664be84ab0122079408e8aa312fa00dc4bf8fb5088203645cc411d92fa00dc4bf897d00022e64842870116a2468426f8c6a822f138c2be86c505fa14d2082c091235902de08e8117002e02dc2d280fb01aa2354463885714b6108c5fd8cb2816f04744bf80b711321ef4120829b0aae234205bc97f016e1ffc52880cb081a041205bc0b7029a25fc702811d816e24ba08bc97d016e00b2084cb87168d02de08b8109016d045e08b80b7816e25f208bc03712fe105c0ce81f50d3646044ce8a390fd22fca085c01712ed02de4b580b712fe03ec085801710ad042e4bf80fb0216044e00b8a5a821725fc07d8577002e235205bc0b7009e032c43e40b7816e0a7c08587ff00120ffc65786550c6e1c0c419410b80120ffc43e81058aaa15f4227816b0aee1ae43b286cd0526185c327812d0262094c83f810d03e608fc5048db3133902de0048429016d03f600b8b80816f21f405b804e81b3000486184df13a62a4c0078b50816f25ac05b895e819b181c5ae901916c5030667b8d350ced024606080910a86151c26340c5981a243a061c75b0bdd03062a18268817f1a4c0c840b985321ada05bc0cd0b9d02d6272862881671c8c5d940b18196013a052c2fb009d027e054817e80e301c404ec0370059026e2378475175101c6038855f013101c6038855f130901c604d855f12ce25cc1208071082a25642af8563131611bc2a485a505ee044c63e858101a9026e2af890e8133001c00840718abe131a034c58113a9012605e804e806f00dc0fa8011006f00dc0bb82ad1fb612aa01bc4ab051613ac11d8115082e4074891402b80da0fa200bc02b0022116c0158071002e05d41e38415001200dc008822f00920674034804f018602740b28e070ca6253c43d809b11d901a601580c900e2005c1e3841500120ffc02780c3013a045c06882e6802f0a7c027801709d2319c0ba832b04a9005e04c8071001200ac274803718ce027c0ba832b0a8a310c38983e307c2125c00b8341025601a204fc095204e004a04cc071012f10b40044075809e029414f4071806e00ac11e40699b2639ec07c8eb0809313a424b8367151d00de01b804580122b4a01bc02b09d2142c282801116ce0d9c81e84fa805700ac29781f513f500ae01b84ed0922) (ReplayFast.packedGroup 6 0x1140b380410776065c0fa80d4832f0eec035857d074e0ba40cac11101c631bc0e840418afa011411182e9060e00042378195041204442268040832b059c022880b01a9059e022857d074e0ba40b383bb022201ac0e88c6f000e038a0b3c0450b4a0e9c174830700020444226811702ce0364110416789c61134159857d00f23f7a022c04502ce05be0b7802d12de00444c6804f141615dc48f80a3110105be00b801112da261c0278a0b0aee2474051887e82cf005c0ae804586ce01120aec90b005a24220a4c1191e5104e6197831c82670cbc264412786620a7a08ec33b053d046e19b829e82330cf414f411586920a7a087c355053d042e1a1829e820b0d1c14f40ed866a0a7a062c34f053d011e00d804680ff05dc03f40bb802e046204dc2f9032d026622186c880a3112c028409780222d7a048c4450da1023e00880d880d70044035408985322c7c027407d838e05bc0db407192de23b4119896c80933e6c0ca401180220122020c2210d8900ee00b8006802300440488089020a17744e7803b012e01040ee83e1005619d4087832a8083024400884eb0a060abc2778089050e17744e780408077004404884eb0a060abc2778089050e17744e7803b008301c4076813304c608fc0ae857504fe00540e6809a807700440488287139e07242ee80a303ba088c1328213000a02ec0208c5100de0c0403e808e802300442af80710076026204bc9cf01890046064810b0022077404b410b972a05748f940ed995604ca062c37506660a7a048c9cf055e0244143800f018a267c051811b139608fc299827f0b5a073427781dd002a026e01285810446000404d82df0422432442240c581220a1c15780c5076203b427f81b30b6214cc65540ed820a0a1c27582af0882003c4e78505224613bc0e6810b216603b2085c4ef139e16bc2b980ed8446005404d802b0569031604884590209024606280910abe15d408a8262818b004404cc0c9012f07cc00a857f041208840624091855e13fc2d881af0a660574335823c809302642af857504c60ab404c855f001201242ba8091139e15cc195829f0b0a3f44036809703660b1c22483e10239025e2af8573076234c2048c2c3181d012604c809701320a04004855f0b0a3344048813902ce0ab47e8804909fa13fc0858459037e02642af89cf0b0a03b40ea8371024e3432076c55f002e273c2c2814918e2440c6864049802e06c40048c69050203b469880df0116228c02440998222026400084e3046a08840fd880b02d6033406a8be7052a1f2403c42358002138c11a8fc102d6113413a4235a0f605aa0fdc585082a29f40f94129834a077a067c37d00490076157801d0526202c007802b02c603640d588ad221204a200ec2af002a003c00084710afe00ac14380cf05260ecc1088415047e07ec0c7801d20ad07ee01281fb003a093210ac04b1c4a010a067c015001e000423884dd039a202c11a81f3002a15fc1498bed004a08541be80cf0d6d08d600a800f0002137415780d9082a202c117c0cd01aa465c0de422b89d62aba10bc0cd037a05ac13380e483df024c58241c185e20a7a0b1c2b3002a001c00084dd01b211c400a857f03e617643918163033204a40bfcbb303dd058e0128015020715fc2f086350b8e0ee465f8a6b03c103660b18015000e000426e857f0146036408181ab0382079c496844d04cd040e0b180d9051e13ac081819903d21134095410382c6036410181030336085c3e44103820605fc38b8b870e45040e226919681b3080c0d481d70312076c0f08a17115e0364081414f82de053a000c001130902ce00080b2818b0004062409b8002026a03bc00100ed08a600085aa803b000400e4079800201e2067c001019d00ce0008032821f0004087404d80020132113c0010cf9089600087c2844700044c5422180021efa10cc00115ed085e0008506842b0004307421180022e22107c00107b108360008bbc841300044fa42078002211a102c00117f9080e000859a840300042cb41ff80022dba0fec00116d507ee0008236833f00040cf41f98002478a0f9c00122f907c6000877e83df000452b41e980022a820f3c0011501078e0008b4283c3000452041df800227620edc0011699075e0008ad083a3000444241cb8002232a0e3c001111507060008a1e837b00044c941b98002278a0dbc001137d06b60008a008357000458041a980022d920cdc001156906660008b96831f000453a418d80022dfa0c4c0011531060600089b082ff0004507417d80022a720bac001117105c600088aa82d7000449141658002237a088c00112b1041e00089ea81cb00044b940e3800223da06ac001126d0336000890e81870004469409d8002259a021c001119d00b6260829e805700043014015931e000601680c303ea030c000802b002a033404e8307004a3f9423c8043005e41bc12f8a8b1a1a08ac3024043860e010c7f240cd81860004662802a8003030c01681f50186035404e91b5002a2a2c0ce8415000230ac08880cd03010356066857f082a000406a908521861c04331818103b610ea06ac09d13b6105407140cd819200b406184e908b2041a061c199018603340168417203a089a066c02d0ace0aa425440c3882e02740cc8567094e00b40b180c3005a058c20a819d094e09dc00080e50e02))) (q (q (ReplayFast.packedGroup 6 0xfe017800103ae00440d5802f02ea06dc271857d125a0b4c277803f074e06948a087b6807f00bc0ba81f3036e00bc271892d0afa3f7c0f8816d05a61554341822d00f617843168395074606148668191030e31bc17685350c72444c1c383b90102014412082a4807700fc01d808f006500ee0008011007e07d4106805b00ae066c01981e9034a139422b8319031200ec0a382d3091214c429d84ef093a06ca02bc077002206a4000805b034a41ec329862b054e090c01f81f500ae00540fe8471147a1f8c0428a7901062e9c24e838280ef016c00081a509ca00bc035869903ad01ae83d864d1ed20a642db80e480b700bc01f81f50022083400081b70302041c0d682430e2e1c8c3278b8703f501462728157002900fe01f802f0022003c10681f3000201440ba81d703ce138c12180b11fad014601f801109d600bc007820d03e600040288165039608140b884e3025501460288011011206f2028c03f002200bc007816a809b163c32085c71f82049435b403f807a0824017800102ce00fc0db829d005e07cc2be858f0c8a171c7e081c703be06dc02b80c70086068c0268051057605a4027405183be07cc02b80511a0a03041d081ba80a3015c1ce809e809b15f401781f300fa026c7ef40438afa07cc01787110d7a041c17f80251eb20e2403e8098807f059c2be803d041207cc000803f0186072c2e585c70e220a9c7e086bd034a009412880431eb20a8c1238245071a083c0ec8ba68087069408b403f8222059c2be803d041200bc0f9805700f600fc2e5858f0e22189c32286bd009a0e541ce8043004a3d640f6805b053a0aec11880be809b07cc0b3857d041200fc2ec86cd0712010c2338024808700bc03c403f82ce15f401e820903e6015c000804318de09241ce80a705b200fc0fb87b9208a19240df839d023a04e4099849d05a5010e0b3857d007a08240f9800100f6015c017858f18de0924322861d073a0b640978131015a010c0d381a10306013415d80d4809b087c054854c8087172c30a8c6f06221edc3628bd7015211cc0e9403d841200bc008803d035605941e48e24807b082407281f3221100be008802e807711340c4402f901600bc11081b1002a044422d869f004900be01780331016331403581f3007500be405802e8077038c0de80e50222086427381c0805f00ec00883c9044600cc05d803d008649047f2819d0a7600bc1f6860503f2013c06780cc808700cc1748307032900f601980bb0e2a19c4920817b05d2065201dc0111016082400a8223037a044401e80e48067027401980d1009d00ce008803b03ea083420a80328077037c01d4033820600ca01dc03b1016022c01d880b082a040c103804d085e131c6098b25045100ee0598051008600ec08184150b061c448308c6b0cee090c008862500ee063407481b880ef105408186250b061784317871120c231ac33b8243002207ac0cc80e9020d0146059841500760044081807703ea08340be819b0bb20bec39180508087040c01d8415014a0044007820d0166040c0c6817d03fe010c10a40b3802206ac2be804b0076040c49683b5082a1d5a01dc0d500760272021c011031a0a6408184150f9100ee008804303ea040c05984eb051e105406982f700760002069c20d035204ac0c440b38086040c00881f5041a202422585d90e460ba40698cf30c4a02cc028c05103d1034e0ce92410441010e00881f30086027406b80d3033e053c0e840d383e6004408181d50afa176439180d281af089c03e8fe9020d034e40481f301b2030c0b28051a33e0142021c1f30022040c007820d01a606340be80d70085034e008800f041a07cc08185c70d56034c10987a103d1034e08181f318c20044007820d09d607cc08181d501a60a6410281ce820707e401d802a81b3034c0a7401d803a042c08e8d7c803b05246c0400f804a0074086800f0002005426e819f01b207cc081820108e213742c785c7031e18fc5f487590325040e0078001002a11c426e810302c624b200ec015003a003c00080d903e60a1c13f81cd03c508060f982250402465c0ea418fa18e063a0eac1d50319085e77e811b1dfd06fe4148014832b08640ca40cf802a06fc06786e8842705c4069817c84233dec00a420f8b02163c4ee806883f704a412841f581b203220f6cf5b1259040e221810283c711c426e857f0b8e429c1be81e183c22ae40ed40d9802203620c9c62303c10366012844301b207b4007800105120054107880b003a064c1be81d7232e07820c9c47123110366086800f000207d410780d90326078a0fac1ed002a003c00084e3088615f47bb8b1283db009400a81a901b245640c641dd9c6207747138f8b1c52042c0378d4483bb03b41958e2883ab034c0b241bf8196072a0d9c4b3044506be6f88ef903da3b0a07dce6701e63a92022c4bd023a13ca020c045002e011402085610ae603ec0cbc01108b503ee7be8fd9191601140cb80410ac20c4c20980fa832f0c241d840cd83e640d2060c1f30b9603343138391025101161748045018103360f982fe8183000400883a7037a04442be84e3089a030440580e318de074405182168183044422684e3002208ba022c041074e0ba4662806b02ce15f4022880b032901161de819d198a01ac06a807901820332020c0450082059e00881bc8083) (ReplayFast.packedGroup 6 0x24146e88902800f00641ff804f02e611943658f691766006a001c01100490006001802d0022001c009857d0002002c7ea8015002e105431085d91d821c8c031803d233e003a00bc011014600bc023832b006100560038011005a006418780a307ca013c01780470141002e0038095024600640f28a7d00860c3c3108d7900160c540a18e8b185e37b2005ce651af2389c07a804e8003000c0038019004600041d883270211000e5f2802d20de000c0278011003201b40aa804502a207242998e53008e002c00a4003809e001c00c88a3002e4044292812300da0d9400180371d423a8c01a8dde800738a400180351c4d00de079817317c600e2016c019007e00ec036802b003200fc01d802d07ca0f8c01b402d805a021a01fc0df005a053401f8e0c8063085c6bb400980120e62000c0310001011e0048278808b15d40004043982e0002020c009087d00fe0048872807b002488c403b8852000201cc009126100ce004804a805f0024158402d801205e2014c0091435009e00487f6804b0024510401d801224b200bc017009d006e0088012802f006c00b8d7c8037006c752801d1e4e0404012401d8036007407d802597ca38aa00ec001001201b4214901100363a945f281591c5605140b984ba803700248088be502a601b483780650dfa38ac7338ec30036009c78880f701563c9c1b281791e2e070c04982d5000a3c0c12d8054802f00240008ce300b200747528179024600946f88029002e333c0e48005005a0024000823d182e054c09e84d2805b37c477c821d0bc607940d881ae804b00240bc8141027604fc59684d2803b016407f89c5210e38aa00cc5790001004e004893912ea00640098887019224940278c9712210066000801912d2004c4438a7d026e116c0368c8a8027000400b89870026013a00cc007130e256c17b845109c60292009c00912b6115449c81690196138c4ba840d002619548d485e0802718dc6028024801b098c004c00100120ffc006804f002e00644a9894d01a2004c05a88e9003a177200cc001005a013c00c80d100120ffc012837d087100b6000801908a2013c068801700120ffc48683631305007601283a70121006600684150002003400b801112d215f4481824100320004006801112d200241ff85dd199a0e9c27787c112b9006600c80e711d50066006805c802700042c585190a2e31e4004400f80e225b4016896e801b0034019801d001d00360178001007600240068571006610a401c815901e2057c00f80190042280c00981c316ae062c0964039800200ec019800908520034037857107c20f941ed801d007a01cc16480dd0026104c01c80b71f7e013c04680bc807b00040198009085201bc1f289a500e9003e46c800e80770004004842900663e2c006806f07ca00bc01d82c9002e402c0788074807700bc04b4039940603bc0da400d801a00cc00e88d8801b0034007c001001200cc1f0828b002e13ac11d822b0226011a006c02b000200cc0078fd90082005c0008009085206c401983e5003a07746c08ec900c2003407a8cad1d55003e0008033001210a40378ccf1f16003a019c001001210a40368032806f00e401b40338002002421483b1032e00040048429007500be000800908520ec200ec001001210a41468457003a086c017857100da05dc03f83b1007a0484019803f00863d0201fc03f018a03b46c740338066043c082811d1b0500ce0198d8d024e3652021cf490236367201fcd871ce63ab407c804e807b0dec21a810509e500ee01d803d021e04146c5403d9b36031479f403b9b463d1408a8f528073000400b816f02b900ce08a81191e7500be0008457003a15d429883ef01b60a342628177059a0b440ad820b029500760008457051a00743738009085201b41bd8041134a011200ec001003a164422b828d00120f9487488a703dd0076000802f00120f9422b828d059232a2007c01d001e35ea017c001001210a46678f8b08ae0a342c883e500da2fdc017800f01fa20e40ad8528801f00740078f1c805f36046bd8041003900ae6678000802b25bc20680e080171264005835d103e0d947808efd00be3c0a007c10f1e2d001e00b8001801e001c000400f805e003c0eb802f001e06dc49684e7002206ac00a8024801f00940fc800e802b110c2c087110d7a3da42e38443212200547ac400f801e00ac0fa81f2805700442c087111ed200ac0bf819880570ee42c087110d7a3da42e38011190600548488211035100562c08015197e13440f0400f801e0004019802b0022066405d83b905d60592015c0110335003e01785a50886003c02881e8801f1604000803305322f2402680bb01850006000803f02ce0094007803903ea00ac223812900d60622015c167007600e40fa802b007e2f240b5403b801e00e40fa802b004a00040ed810703d2111c09a403982ce003c000802b0072077c11080428073009400081f30056059c072803f077201a42be87110d66155401d83fd015e0c8c35e8f59007a0a6c029858f0c7e069489b82ff04a203dc01c82d7048a0124075403d807a003e0178011001e00ac0128443009e00fc0b9803f02ce15f405c816a807f00bc49680110356075c226803f001e000427180518aaa080c341403f800200bc0eb8011035615f40db803f03ea079c2268cc10a69)) (q (ReplayFast.packedGroup 2 0x4078815302be058401580111e0e3aa40208009023e0322001c00101e2007c01581c500420cb400884fb00cd00060158019000200ec20a8007003a00cc0018eed009d000e00c83ff0052009c2ac8dd10d4e07247b486b3000a349c25290910005001e0008019007610541ff804f02e6119436686a9000e) (ReplayFast.packedGroup 0 0xd0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26568 : (runProg 6 (evenMask 217) (s26568,get4 s26568 0) p26568).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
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
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h47 h48 h64 h76 h79 h84 h90 h91 h102 h107 h109 h112 h116 h117 h120 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u101 := (R (R (R (R (R Z1921 u69 69) u102 102) u103 103) u109 109) u117 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s26568 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4807 u76 76) u91 91),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1107,Z5312,Z1107,Z1107⟩,⟨(R u48 Z2243 48),(R Z6094 u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3425,Z7049,Z3425,Z3425⟩⟩,⟨⟨Z270,(R (R Z4916 u20 20) u84 84),Z270,Z270⟩,⟨Z1498,Z5519,Z1498,Z1498⟩,⟨Z2572,Z6368,Z2572,Z2572⟩,⟨Z3632,(R Z7279 u101 101),Z3632,Z3632⟩⟩,⟨⟨Z559,(R (R (R (R Z5091 u20 20) u84 84) u91 91) u102 102),Z559,Z559⟩,⟨Z1740,Z5652,Z1740,Z1740⟩,⟨(R u120 Z2920 120),(R Z6622 u116 116),(R u120 Z2920 120),(R u120 Z2920 120)⟩,⟨Z3859,(R (R Z7735 u28 28) u101 101),Z3859,Z3859⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5178 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1888,(R (R Z5790 u107 107) u109 109),Z1888,Z1888⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6846 u28 28) u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,Z4467⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4838 u76 76) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1139 7),(R Z5442 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u48 Z2259 48),Z6188,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3470,Z7107,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z340 7),(R Z4965 u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1566,(R Z5557 u107 107),Z1566,Z1566⟩,⟨Z2623,Z6424,Z2623,Z2623⟩,⟨Z3690,(R Z7445 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R (R (R Z5111 u20 20) u84 84) u117 117),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨Z1789,(R Z5679 u107 107),Z1789,Z1789⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6692 u47 47),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,⟨Z3881,(R (R Z7754 u28 28) u101 101),Z3881,Z3881⟩⟩,⟨⟨Z871,(R Z5220 u91 91),Z871,Z871⟩,⟨(R u7 Z1990 7),(R Z5830 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3209 126),(R Z6879 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R (R Z4607 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4860 u76 76) u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5462 u91 91) u102 102),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2348,(R Z6254 u28 28),Z2348,Z2348⟩,⟨Z3534,Z7184,Z3534,Z3534⟩⟩,⟨⟨Z436,Z4996,Z436,Z436⟩,⟨Z1637,(R Z5594 u117 117),Z1637,Z1637⟩,⟨Z2669,(R Z6484 u47 47),Z2669,Z2669⟩,⟨Z3737,(R Z7523 u28 28),Z3737,Z3737⟩⟩,⟨⟨Z693,(R (R (R Z5130 u20 20) u84 84) u109 109),Z693,Z693⟩,⟨Z1827,(R (R Z5713 u102 102) u117 117),Z1827,Z1827⟩,⟨(R u121 Z2964 121),Z6732,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4087 u107 107),(R Z7810 u116 116),(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩,⟨⟨Z943,(R Z5247 u102 102),Z943,Z943⟩,⟨(R u121 Z2119 121),(R Z5992 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3321,(R Z6898 u47 47),Z3321,Z3321⟩,(R Z4746 u76 76)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4890 u76 76) u117 117),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1365 u28 28),(R (R Z5486 u91 91) u109 109),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u48 Z2472 48),(R Z6312 u28 28),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3589,Z7244,Z3589,Z3589⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z5058 u20 20) u84 84) u91 91),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u65 Z1694 65),Z5616,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2781 62),(R Z6550 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3795,(R Z7592 u28 28),Z3795,Z3795⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R (R Z5151 u20 20) u84 84),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1849,(R (R Z5748 u102 102) u117 117),Z1849,Z1849⟩,⟨(R u121 Z3046 121),Z6788,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4319 u91 91)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R Z5273 u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2173,Z6044,Z2173,Z2173⟩,⟨Z3372,Z6939,Z3372,Z3372⟩,(R Z4770 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4813 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1114,(R (R Z5423 u91 91) u109 109),Z1114,Z1114⟩,⟨(R u48 Z2247 48),Z6112,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3433,Z7061,Z3433,Z3433⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R Z4928 u107 107),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u126 Z1536 126),(R Z5524 u109 109),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2582 u58 58),Z6386,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3641,(R Z7297 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R Z570 u28 28),(R (R (R Z5096 u20 20) u84 84) u91 91),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1753,(R Z5657 u102 102),Z1753,Z1753⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),(R Z6644 u47 47),(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩,⟨Z3863,(R (R Z7739 u28 28) u116 116),Z3863,Z3863⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1925,(R (R Z5803 u107 107) u117 117),Z1925,Z1925⟩,⟨(R u62 Z3181 62),Z6859,(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R (R Z4523 u102 102) u109 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4843 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1146 7),(R (R Z5446 u91 91) u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2282,Z6200,Z2282,Z2282⟩,⟨Z3498,(R Z7130 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z344 7),(R Z4975 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u79 Z1582 79),(R Z5565 u109 109),(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨Z2635,Z6434,Z2635,Z2635⟩,⟨Z3708,(R (R Z7450 u28 28) u47 47),Z3708,Z3708⟩⟩,⟨⟨Z657,(R (R (R Z5116 u20 20) u84 84) u102 102),Z657,Z657⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z5686 u109 109),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u121 Z2952 121),(R Z6710 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3886,(R (R Z7761 u28 28) u116 116),Z3886,Z3886⟩⟩,⟨⟨(R Z887 u20 20),(R Z5224 u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u48 Z2032 48),(R Z5858 u117 117),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z3232 u47 47) u64 64),Z6886,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩,(R Z4643 u109 109)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4867 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u57 Z1248 57),(R Z5468 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2358 62),(R Z6272 u101 101),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3548,(R Z7200 u116 116),Z3548,Z3548⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z5008 u102 102) u117 117),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1649,(R (R Z5599 u102 102) u107 107),Z1649,Z1649⟩,⟨(R (R Z2691 u20 20) u56 56),Z6508,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,⟨Z3756,(R (R Z7529 u28 28) u116 116),Z3756,Z3756⟩⟩,⟨⟨Z701,(R (R Z5136 u20 20) u84 84),Z701,Z701⟩,⟨Z1831,(R (R Z5719 u102 102) u107 107),Z1831,Z1831⟩,⟨Z3018,Z6743,Z3018,Z3018⟩,⟨(R (R (R Z4131 u20 20) u84 84) u91 91),(R Z7825 u116 116),(R (R (R Z4131 u20 20) u84 84) u91 91),(R (R (R Z4131 u20 20) u84 84) u91 91)⟩⟩,⟨⟨(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),Z5253,(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91)⟩,⟨Z2147,Z6004,Z2147,Z2147⟩,⟨Z3326,Z6905,Z3326,Z3326⟩,(R (R (R Z4754 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R Z4900 u76 76) u117 117),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z5498 u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R (R u48 (R Z2479 u47 47) 48) u64 64),(R Z6326 u101 101),(R (R u48 (R Z2479 u47 47) 48) u64 64),(R (R u48 (R Z2479 u47 47) 48) u64 64)⟩,⟨Z3595,(R Z7253 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z503,(R (R (R Z5062 u20 20) u84 84) u102 102),Z503,Z503⟩,⟨Z1712,(R Z5623 u107 107),Z1712,Z1712⟩,⟨(R u126 (R u120 Z2809 120) 126),(R (R Z6560 u28 28) u47 47),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3803,(R Z7596 u28 28),Z3803,Z3803⟩⟩,⟨⟨Z770,(R (R Z5156 u20 20) u84 84),Z770,Z770⟩,⟨Z1857,(R Z5755 u107 107),Z1857,Z1857⟩,⟨(R (R Z3092 u58 58) u64 64),Z6795,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,(R (R Z4339 u91 91) u109 109)⟩,⟨⟨Z1079,(R (R Z5281 u107 107) u117 117),Z1079,Z1079⟩,⟨Z2183,Z6052,Z2183,Z2183⟩,⟨Z3380,(R Z6976 u101 101),Z3380,Z3380⟩,(R (R Z4775 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4824 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1124,(R Z5430 u91 91),Z1124,Z1124⟩,⟨Z2251,Z6150,Z2251,Z2251⟩,⟨Z3445,Z7077,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z305 7),(R Z4953 u91 91),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1547 u90 90),Z5531,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2608 u116 116),Z6402,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3649,(R Z7337 u101 101),Z3649,Z3649⟩⟩,⟨⟨(R Z620 u15 15),(R (R (R Z5101 u20 20) u84 84) u91 91),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R Z1760 u102 102),(R Z5663 u107 107),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u57 Z2940 57),(R Z6656 u101 101),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3873,(R Z7743 u28 28),Z3873,Z3873⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5189 u20 20) u84 84) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1945,(R Z5809 u107 107),Z1945,Z1945⟩,⟨(R u126 Z3197 126),Z6865,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4555 u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4850 u76 76) u102 102) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1196,(R Z5452 u91 91),Z1196,Z1196⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z6220,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3506,(R (R Z7135 u28 28) u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z415 65),(R Z4983 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1601 u87 87) u91 91),(R Z5582 u117 117),(R (R Z1601 u87 87) u91 91),(R (R Z1601 u87 87) u91 91)⟩,⟨Z2658,Z6446,Z2658,Z2658⟩,⟨Z3715,(R Z7471 u47 47),Z3715,Z3715⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z5121 u20 20) u84 84),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1819,Z5697,Z1819,Z1819⟩,⟨(R u121 Z2956 121),Z6716,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z4007 u76 76) u102 102),(R (R (R Z7766 u28 28) u47 47) u116 116),(R (R Z4007 u76 76) u102 102),(R (R Z4007 u76 76) u102 102)⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5233,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R (R (R Z2078 u72 72) u102 102) u103 103) u112 112),Z5964,(R (R (R (R Z2078 u72 72) u102 102) u103 103) u112 112),(R (R (R (R Z2078 u72 72) u102 102) u103 103) u112 112)⟩,⟨(R Z3258 u128 128),Z6890,(R Z3258 u128 128),(R Z3258 u128 128)⟩,(R Z4719 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R Z5473 u91 91) u107 107) u109 109),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2365 62),Z6294,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3566,Z7211,Z3566,Z3566⟩⟩,⟨⟨(R u26 Z456 26),(R (R Z5021 u107 107) u109 109),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R Z1658 u128 128),(R Z5606 u102 102),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2731,Z6532,Z2731,Z2731⟩,⟨Z3762,(R Z7559 u116 116),Z3762,Z3762⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R (R (R (R Z5140 u20 20) u84 84) u102 102) u109 109),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1835,(R (R Z5726 u102 102) u109 109),Z1835,Z1835⟩,⟨(R u57 Z3022 57),(R Z6754 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R (R Z4159 u20 20) u84 84) u109 109),(R Z7844 u116 116),(R (R (R Z4159 u20 20) u84 84) u109 109),(R (R (R Z4159 u20 20) u84 84) u109 109)⟩⟩,⟨⟨Z1038,(R (R Z5259 u102 102) u107 107),Z1038,Z1038⟩,⟨(R Z2157 u58 58),(R Z6020 u47 47),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3339,Z6912,Z3339,Z3339⟩,(R (R (R Z4758 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4907 u20 20) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1459,(R (R Z5504 u91 91) u117 117),Z1459,Z1459⟩,⟨(R u57 Z2512 57),(R Z6344 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3610,(R Z7266 u101 101),Z3610,Z3610⟩⟩,⟨⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R (R Z5067 u20 20) u84 84),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107)⟩,⟨Z1724,(R (R Z5628 u109 109) u117 117),Z1724,Z1724⟩,⟨Z2836,Z6576,Z2836,Z2836⟩,⟨Z3825,(R Z7643 u28 28),Z3825,Z3825⟩⟩,⟨⟨(R u48 Z776 48),(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),(R u48 Z776 48),(R u48 Z776 48)⟩,⟨(R Z1867 u116 116),(R Z5762 u109 109),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z3107,Z6814,Z3107,Z3107⟩,Z4383⟩,⟨⟨Z1092,(R (R Z5288 u109 109) u117 117),Z1092,Z1092⟩,⟨Z2188,(R Z6063 u28 28),Z2188,Z2188⟩,⟨Z3386,(R Z6996 u28 28),Z3386,Z3386⟩,(R (R Z4780 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4832 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1128,(R (R Z5435 u91 91) u109 109),Z1128,Z1128⟩,⟨(R u48 Z2255 48),Z6172,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3454,Z7084,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4958 u91 91) u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1557,(R Z5540 u102 102),Z1557,Z1557⟩,⟨Z2613,(R Z6411 u28 28),Z2613,Z2613⟩,⟨Z3670,(R Z7409 u116 116),Z3670,Z3670⟩⟩,⟨⟨(R u79 Z626 79),(R (R Z5105 u20 20) u84 84),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨Z1765,(R (R Z5672 u107 107) u109 109),Z1765,Z1765⟩,⟨(R u57 Z2944 57),(R Z6670 u101 101),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3877,(R Z7750 u28 28),Z3877,Z3877⟩⟩,⟨⟨(R u65 Z856 65),(R Z5212 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1950,(R (R Z5824 u109 109) u117 117),Z1950,Z1950⟩,⟨(R u126 Z3205 126),Z6874,(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4581⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4855 u76 76) u102 102) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R (R Z5456 u91 91) u102 102) u109 109),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R Z2316 u47 47),Z6240,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3524,(R Z7156 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z424 65),Z4989,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5588,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2663 u116 116),Z6460,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3722,(R Z7491 u28 28),Z3722,Z3722⟩⟩,⟨⟨Z687,(R (R Z5126 u20 20) u84 84),Z687,Z687⟩,⟨Z1823,Z5707,Z1823,Z1823⟩,⟨(R u121 Z2960 121),Z6723,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4043 u76 76),Z7799,(R Z4043 u76 76),(R Z4043 u76 76)⟩⟩,⟨⟨Z917,(R Z5239 u109 109),Z917,Z917⟩,⟨(R u57 Z2095 57),Z5980,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3317,Z6894,Z3317,Z3317⟩,(R Z4741 u76 76)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4879 u76 76) u109 109) u117 117),Z141,Z141⟩,⟨Z1353,(R (R Z5480 u91 91) u107 107),Z1353,Z1353⟩,⟨(R (R (R Z2396 u102 102) u109 109) u112 112),Z6304,(R (R (R Z2396 u102 102) u109 109) u112 112),(R (R (R Z2396 u102 102) u109 109) u112 112)⟩,⟨Z3572,Z7223,Z3572,Z3572⟩⟩,⟨⟨Z473,(R Z5047 u117 117),Z473,Z473⟩,⟨(R u1 Z1672 1),Z5611,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2744,(R Z6542 u28 28),Z2744,Z2744⟩,⟨Z3780,(R Z7588 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R (R (R Z5146 u20 20) u84 84) u102 102),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1839,(R (R Z5739 u102 102) u117 117),Z1839,Z1839⟩,⟨(R u57 Z3032 57),(R Z6762 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4213⟩,⟨⟨Z1049,(R Z5266 u102 102),Z1049,Z1049⟩,⟨(R Z2162 u58 58),Z6032,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3353,Z6925,Z3353,Z3353⟩,(R (R (R Z4763 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨Z247,(R (R Z4911 u20 20) u84 84),Z247,Z247⟩,⟨(R Z1472 u30 30),(R Z5510 u102 102),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2541 121),Z6352,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3616,Z7274,Z3616,Z3616⟩⟩,⟨⟨Z551,(R (R Z5072 u20 20) u84 84),Z551,Z551⟩,⟨Z1731,Z5642,Z1731,Z1731⟩,⟨(R u120 Z2856 120),(R Z6596 u116 116),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3837,(R Z7692 u28 28),Z3837,Z3837⟩⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u112 112),(R (R (R Z5167 u20 20) u84 84) u109 109),(R (R (R Z810 u72 72) u76 76) u112 112),(R (R (R Z810 u72 72) u76 76) u112 112)⟩,⟨Z1873,Z5777,Z1873,Z1873⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6840 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,(R Z4407 u117 117)⟩,⟨⟨(R Z1101 u30 30),Z5301,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2213,(R Z6078 u101 101),Z2213,Z2213⟩,⟨Z3415,(R (R Z7024 u47 47) u101 101),Z3415,Z3415⟩,(R (R (R Z4802 u76 76) u91 91) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4808 u76 76) u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1108,(R Z5418 u91 91),Z1108,Z1108⟩,⟨Z2244,Z6098,Z2244,Z2244⟩,⟨Z3427,(R Z7051 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z290,(R (R (R Z4917 u20 20) u84 84) u117 117),Z290,Z290⟩,⟨Z1499,(R Z5521 u102 102),Z1499,Z1499⟩,⟨Z2573,Z6370,Z2573,Z2573⟩,⟨Z3633,(R Z7287 u47 47),Z3633,Z3633⟩⟩,⟨⟨Z561,(R (R (R Z5092 u20 20) u84 84) u91 91),Z561,Z561⟩,⟨Z1741,(R Z5653 u102 102),Z1741,Z1741⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),Z6626,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩,⟨Z3860,(R Z7736 u28 28),Z3860,Z3860⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1893,(R (R (R Z5792 u107 107) u109 109) u117 117),Z1893,Z1893⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6856,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,Z4473⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4839 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1141 7),(R (R Z5443 u91 91) u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u48 Z2260 48),Z6192,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3471,Z7114,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z341 7),Z4966,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1571,(R Z5560 u109 109),Z1571,Z1571⟩,⟨Z2629,(R Z6426 u101 101),Z2629,Z2629⟩,⟨Z3691,(R Z7446 u28 28),Z3691,Z3691⟩⟩,⟨⟨Z652,(R (R Z5113 u20 20) u84 84),Z652,Z652⟩,⟨Z1794,(R Z5681 u109 109),Z1794,Z1794⟩,⟨(R u121 Z2949 121),(R Z6695 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3882,(R (R Z7755 u28 28) u101 101),Z3882,Z3882⟩⟩,⟨⟨(R u26 Z873 26),(R Z5221 u91 91),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u7 Z1993 7),(R (R Z5833 u109 109) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u126 Z3210 126) u128 128),(R (R Z6881 u47 47) u116 116),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩,(R Z4615 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4863 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5463 u91 91) u102 102),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u62 (R u48 Z2351 48) 62),Z6260,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3545,(R Z7192 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z440,Z5000,Z440,Z440⟩,⟨Z1638,Z5596,Z1638,Z1638⟩,⟨Z2674,(R Z6488 u116 116),Z2674,Z2674⟩,⟨Z3738,(R Z7526 u28 28),Z3738,Z3738⟩⟩,⟨⟨Z696,(R (R Z5132 u20 20) u84 84),Z696,Z696⟩,⟨Z1828,(R Z5715 u102 102),Z1828,Z1828⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6733,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4091 u109 109),(R Z7813 u116 116),(R Z4091 u109 109),(R Z4091 u109 109)⟩⟩,⟨⟨(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),Z5248,(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91)⟩,⟨(R (R Z2131 u107 107) u109 109),Z5996,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3322,(R Z6899 u116 116),Z3322,Z3322⟩,(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4893 u76 76),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z5487 u91 91) u109 109),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R (R u48 (R Z2475 u47 47) 48) u64 64),Z6316,(R (R u48 (R Z2475 u47 47) 48) u64 64),(R (R u48 (R Z2475 u47 47) 48) u64 64)⟩,⟨Z3591,(R Z7248 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z5059 u20 20) u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u65 Z1695 65),(R (R Z5617 u107 107) u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2789 62),(R Z6552 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3799,(R Z7593 u28 28),Z3799,Z3799⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R (R Z5152 u20 20) u84 84),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1851,(R (R Z5749 u102 102) u117 117),Z1851,Z1851⟩,⟨(R u121 Z3055 121),Z6789,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4325 u91 91) u102 102)⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z5275,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨Z2175,Z6046,Z2175,Z2175⟩,⟨Z3373,Z6942,Z3373,Z3373⟩,(R Z4772 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4814 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1118,(R Z5426 u91 91),Z1118,Z1118⟩,⟨(R u48 Z2248 48),(R Z6130 u28 28),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3437,Z7069,Z3437,Z3437⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z4935,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u126 Z1541 126),Z5526,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2585 u58 58),(R Z6392 u47 47),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3642,Z7300,Z3642,Z3642⟩⟩,⟨⟨(R Z571 u28 28),(R (R (R Z5097 u20 20) u84 84) u91 91),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1754,(R Z5658 u102 102),Z1754,Z1754⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),(R Z6648 u116 116),(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩,⟨Z3864,(R Z7740 u28 28),Z3864,Z3864⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5185 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1928,(R Z5805 u107 107),Z1928,Z1928⟩,⟨(R u62 Z3182 62),(R Z6860 u47 47),(R u62 Z3182 62),(R u62 Z3182 62)⟩,(R Z4531 u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4847 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1148 7),(R Z5448 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2289 u107 107) u112 112),Z6208,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3501,(R Z7132 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z389 1),Z4977,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1583,(R Z5573 u117 117),Z1583,Z1583⟩,⟨Z2652,(R Z6440 u47 47),Z2652,Z2652⟩,⟨Z3710,(R (R Z7451 u28 28) u116 116),Z3710,Z3710⟩⟩,⟨⟨Z663,(R (R Z5117 u20 20) u84 84),Z663,Z663⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),Z5693,(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,⟨(R u121 Z2953 121),(R Z6712 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R (R Z3977 u20 20) u76 76) u84 84),(R (R Z7763 u28 28) u47 47),(R (R (R Z3977 u20 20) u76 76) u84 84),(R (R (R Z3977 u20 20) u76 76) u84 84)⟩⟩,⟨⟨Z897,(R Z5227 u109 109),Z897,Z897⟩,⟨(R u48 Z2041 48),(R Z5859 u117 117),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z3233 u64 64),Z6887,(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R Z4647 u109 109)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4868 u76 76) u107 107) u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 Z1279 121),(R (R Z5469 u91 91) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 (R u48 Z2360 48) 62),Z6276,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3550,Z7203,Z3550,Z3550⟩⟩,⟨⟨(R u26 Z452 26),(R Z5010 u102 102),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R Z1654 u128 128),(R (R Z5600 u102 102) u109 109),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z6512 u101 101),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,⟨Z3758,(R Z7537 u116 116),Z3758,Z3758⟩⟩,⟨⟨Z702,(R (R Z5137 u20 20) u84 84),Z702,Z702⟩,⟨Z1832,(R (R (R Z5721 u102 102) u107 107) u117 117),Z1832,Z1832⟩,⟨(R u57 Z3019 57),Z6744,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R (R Z4139 u20 20) u84 84),(R Z7828 u116 116),(R (R Z4139 u20 20) u84 84),(R (R Z4139 u20 20) u84 84)⟩⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u91 91),(R Z5254 u117 117),(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,⟨Z2149,(R Z6008 u101 101),Z2149,Z2149⟩,⟨Z3328,Z6906,Z3328,Z3328⟩,(R (R (R Z4755 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z4903 u76 76),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z5499 u91 91) u117 117),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R (R u48 Z2480 48) u64 64),(R Z6328 u101 101),(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,⟨Z3596,(R (R Z7254 u28 28) u47 47),Z3596,Z3596⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z5063 u20 20) u84 84),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1713,(R Z5624 u107 107),Z1713,Z1713⟩,⟨(R u126 (R u120 Z2813 120) 126),(R (R Z6562 u28 28) u116 116),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3805,(R Z7615 u47 47),Z3805,Z3805⟩⟩,⟨⟨(R u48 Z771 48),(R (R (R (R Z5157 u20 20) u84 84) u107 107) u109 109),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1859,(R (R Z5757 u107 107) u117 117),Z1859,Z1859⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6802,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R Z4367 u91 91)⟩,⟨⟨Z1082,(R Z5283 u107 107),Z1082,Z1082⟩,⟨Z2185,Z6056,Z2185,Z2185⟩,⟨Z3382,(R Z6992 u28 28),Z3382,Z3382⟩,(R (R Z4776 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4825 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1125,(R Z5431 u91 91),Z1125,Z1125⟩,⟨Z2252,Z6155,Z2252,Z2252⟩,⟨Z3446,Z7078,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z316 7),(R Z4954 u91 91),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1553,(R (R Z5534 u102 102) u109 109),Z1553,Z1553⟩,⟨(R Z2610 u116 116),Z6404,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3651,(R Z7347 u101 101),Z3651,Z3651⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z5102 u20 20) u84 84),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R Z1761 u102 102),(R Z5664 u109 109),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u57 Z2941 57),(R (R Z6664 u47 47) u101 101),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3874,(R Z7744 u28 28),Z3874,Z3874⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5192 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1946,(R (R Z5812 u107 107) u117 117),Z1946,Z1946⟩,⟨(R u126 Z3198 126),(R Z6866 u47 47),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4559 u109 109)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4851 u76 76) u102 102) u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1203 u20 20),(R Z5453 u91 91),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z6224 u47 47),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3519,(R Z7146 u101 101),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z418 65),Z4985,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1606,(R Z5583 u117 117),Z1606,Z1606⟩,⟨(R Z2660 u116 116),Z6448,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3716,(R Z7472 u116 116),Z3716,Z3716⟩⟩,⟨⟨Z680,(R (R Z5122 u20 20) u84 84),Z680,Z680⟩,⟨Z1820,(R Z5698 u117 117),Z1820,Z1820⟩,⟨(R u121 Z2957 121),Z6717,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z4015 u76 76) u107 107),(R (R Z7768 u28 28) u116 116),(R (R Z4015 u76 76) u107 107),(R (R Z4015 u76 76) u107 107)⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5235,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2083,Z5968,Z2083,Z2083⟩,⟨(R Z3259 u128 128),(R Z6891 u28 28),(R Z3259 u128 128),(R Z3259 u128 128)⟩,(R (R (R Z4733 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4874 u76 76) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5475 u91 91) u107 107),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2367 62),Z6296,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3568,(R Z7212 u47 47),Z3568,Z3568⟩⟩,⟨⟨(R u26 Z459 26),(R Z5027 u107 107),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1659,(R Z5607 u102 102),Z1659,Z1659⟩,⟨Z2735,(R Z6534 u28 28),Z2735,Z2735⟩,⟨Z3763,(R Z7568 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R (R (R Z5142 u20 20) u84 84) u102 102),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1836,(R (R (R Z5728 u102 102) u109 109) u117 117),Z1836,Z1836⟩,⟨(R u57 Z3029 57),Z6757,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R (R Z4167 u20 20) u84 84),(R (R Z7846 u47 47) u116 116),(R (R Z4167 u20 20) u84 84),(R (R Z4167 u20 20) u84 84)⟩⟩,⟨⟨Z1044,(R (R Z5260 u102 102) u109 109),Z1044,Z1044⟩,⟨(R Z2159 u58 58),(R Z6022 u116 116),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3341,Z6913,Z3341,Z3341⟩,(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4908 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1461,(R (R Z5505 u91 91) u117 117),Z1461,Z1461⟩,⟨(R u57 Z2516 57),Z6346,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3613,Z7267,Z3613,Z3613⟩⟩,⟨⟨Z547,(R (R Z5068 u20 20) u84 84),Z547,Z547⟩,⟨Z1725,(R Z5630 u109 109),Z1725,Z1725⟩,⟨Z2837,(R Z6580 u101 101),Z2837,Z2837⟩,⟨Z3830,(R Z7648 u28 28),Z3830,Z3830⟩⟩,⟨⟨(R u48 Z777 48),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨(R Z1868 u116 116),(R (R Z5764 u109 109) u117 117),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6818,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R Z4387 u107 107)⟩,⟨⟨Z1095,(R Z5290 u109 109),Z1095,Z1095⟩,⟨Z2198,Z6068,Z2198,Z2198⟩,⟨Z3388,(R Z6997 u28 28),Z3388,Z3388⟩,(R Z4782 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4833 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1132 7),(R Z5438 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2256,Z6176,Z2256,Z2256⟩,⟨Z3456,Z7091,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z337 7),(R Z4961 u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1560,(R Z5543 u109 109),Z1560,Z1560⟩,⟨Z2617,(R Z6412 u28 28),Z2617,Z2617⟩,⟨Z3671,(R Z7413 u28 28),Z3671,Z3671⟩⟩,⟨⟨(R u79 Z628 79),(R (R (R Z5107 u20 20) u84 84) u109 109),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨Z1773,(R Z5674 u107 107),Z1773,Z1773⟩,⟨(R u57 Z2945 57),(R Z6672 u101 101),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3878,(R (R Z7751 u28 28) u47 47),Z3878,Z3878⟩⟩,⟨⟨Z859,(R (R Z5213 u91 91) u107 107),Z859,Z859⟩,⟨(R u7 Z1981 7),(R Z5826 u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3206 126),(R Z6875 u47 47),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4583⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4857 u76 76) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u120 Z1223 120),(R (R Z5458 u91 91) u102 102),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2318 u47 47),Z6244,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3525,(R Z7158 u101 101),Z3525,Z3525⟩⟩,⟨⟨(R u65 Z427 65),Z4990,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5589 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2664 u116 116),Z6468,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3724,(R Z7499 u116 116),Z3724,Z3724⟩⟩,⟨⟨Z689,(R (R (R Z5127 u20 20) u84 84) u102 102),Z689,Z689⟩,⟨Z1824,(R (R Z5708 u102 102) u107 107),Z1824,Z1824⟩,⟨(R u121 Z2961 121),(R Z6725 u101 101),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4049 u20 20) u84 84),(R Z7801 u116 116),(R (R Z4049 u20 20) u84 84),(R (R Z4049 u20 20) u84 84)⟩⟩,⟨⟨(R Z938 u20 20),Z5242,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u57 Z2100 57),Z5984,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3318,(R Z6895 u101 101),Z3318,Z3318⟩,(R (R Z4742 u76 76) u107 107)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4881 u76 76) u109 109),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1358,(R (R Z5482 u91 91) u109 109),Z1358,Z1358⟩,⟨(R (R (R (R Z2448 u103 103) u107 107) u109 109) u112 112),Z6308,(R (R (R (R Z2448 u103 103) u107 107) u109 109) u112 112),(R (R (R (R Z2448 u103 103) u107 107) u109 109) u112 112)⟩,⟨Z3574,Z7227,Z3574,Z3574⟩⟩,⟨⟨Z484,(R Z5052 u117 117),Z484,Z484⟩,⟨(R u1 Z1674 1),Z5612,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2772,(R Z6544 u28 28),Z2772,Z2772⟩,⟨Z3782,(R Z7589 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R (R (R Z5147 u20 20) u84 84) u102 102),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1845,(R Z5741 u102 102),Z1845,Z1845⟩,⟨(R u57 Z3033 57),Z6764,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4215⟩,⟨⟨Z1054,(R Z5267 u102 102),Z1054,Z1054⟩,⟨Z2164,Z6036,Z2164,Z2164⟩,⟨Z3355,(R Z6926 u101 101),Z3355,Z3355⟩,(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117)⟩⟩,⟨⟨⟨Z267,(R (R (R Z4912 u20 20) u84 84) u107 107),Z267,Z267⟩,⟨Z1495,(R Z5513 u109 109),Z1495,Z1495⟩,⟨(R u121 Z2542 121),Z6354,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3618,(R Z7275 u47 47),Z3618,Z3618⟩⟩,⟨⟨Z553,(R (R (R Z5088 u20 20) u84 84) u91 91),Z553,Z553⟩,⟨Z1734,Z5646,Z1734,Z1734⟩,⟨(R (R (R Z2877 u87 87) u103 103) u117 117),Z6600,(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R (R Z2877 u87 87) u103 103) u117 117)⟩,⟨Z3840,(R Z7693 u28 28),Z3840,Z3840⟩⟩,⟨⟨Z811,(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),Z811,Z811⟩,⟨Z1876,(R Z5784 u117 117),Z1876,Z1876⟩,⟨Z3124,(R Z6841 u28 28),Z3124,Z3124⟩,Z4415⟩,⟨⟨(R Z1102 u30 30),Z5302,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2214 u47 47),Z6082,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3417,Z7038,Z3417,Z3417⟩,(R (R Z4803 u76 76) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4809 u76 76) u91 91) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1112,(R Z5419 u91 91),Z1112,Z1112⟩,⟨Z2245,Z6100,Z2245,Z2245⟩,⟨Z3428,Z7055,Z3428,Z3428⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4919 u20 20) u84 84),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u126 Z1530 126),Z5522,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2576,Z6374,Z2576,Z2576⟩,⟨Z3635,(R Z7288 u116 116),Z3635,Z3635⟩⟩,⟨⟨Z564,(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),Z564,Z564⟩,⟨Z1746,(R (R Z5654 u102 102) u107 107),Z1746,Z1746⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z6632 u101 101),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨Z3861,(R Z7737 u28 28),Z3861,Z3861⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5181 u20 20) u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1894,(R (R Z5794 u107 107) u109 109),Z1894,Z1894⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6857 u101 101),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R Z4483 u109 109)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4840 u76 76) u107 107),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1143 7),(R Z5444 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u48 Z2261 48),(R Z6194 u28 28),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3472,(R Z7128 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z342 7),Z4967,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1574 u15 15),(R (R Z5562 u109 109) u117 117),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2632,(R Z6428 u101 101),Z2632,Z2632⟩,⟨Z3696,(R Z7448 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z653,(R (R Z5114 u20 20) u84 84),Z653,Z653⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R Z5683 u109 109) u117 117),(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨(R u121 Z2950 121),(R (R Z6704 u47 47) u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3883,(R (R (R Z7757 u28 28) u101 101) u116 116),Z3883,Z3883⟩⟩,⟨⟨(R u26 Z882 26),Z5222,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u7 Z1996 7),(R (R Z5834 u109 109) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3211,Z6884,Z3211,Z3211⟩,(R Z4627 u109 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4864 u76 76) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z5464 u91 91) u107 107),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u62 Z2354 62),Z6264,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3546,Z7197,Z3546,Z3546⟩⟩,⟨⟨(R u26 Z443 26),(R Z5002 u102 102),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨Z1640,Z5597,Z1640,Z1640⟩,⟨Z2680,Z6492,Z2680,Z2680⟩,⟨Z3739,(R Z7527 u28 28),Z3739,Z3739⟩⟩,⟨⟨Z699,(R (R Z5133 u20 20) u84 84),Z699,Z699⟩,⟨Z1829,(R Z5716 u102 102),Z1829,Z1829⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6738 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z4115,(R (R Z7815 u47 47) u116 116),Z4115,Z4115⟩⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5250 u109 109),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z2136,Z5998,Z2136,Z2136⟩,⟨Z3323,Z6900,Z3323,Z3323⟩,(R (R (R Z4751 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R Z4897 u76 76),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5494 u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R (R u48 (R Z2477 u47 47) 48) u64 64),Z6318,(R (R u48 (R Z2477 u47 47) 48) u64 64),(R (R u48 (R Z2477 u47 47) 48) u64 64)⟩,⟨Z3593,(R Z7249 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5060 u20 20) u84 84),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u65 Z1700 65),(R Z5619 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2790 62),(R Z6554 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3800,(R (R Z7594 u28 28) u47 47),Z3800,Z3800⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1853,(R Z5752 u102 102),Z1853,Z1853⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z6791 u116 116),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩,(R (R Z4327 u91 91) u102 102)⟩,⟨⟨Z1076,(R (R Z5277 u107 107) u109 109),Z1076,Z1076⟩,⟨Z2177,Z6048,Z2177,Z2177⟩,⟨Z3375,(R Z6949 u28 28),Z3375,Z3375⟩,(R (R Z4773 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4820 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1121,(R (R Z5427 u91 91) u117 117),Z1121,Z1121⟩,⟨(R u48 Z2249 48),Z6136,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3441,(R Z7072 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z4936,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u126 Z1542 126),(R Z5528 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2596,(R Z6394 u116 116),Z2596,Z2596⟩,⟨Z3644,(R Z7301 u101 101),Z3644,Z3644⟩⟩,⟨⟨Z599,(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117),Z599,Z599⟩,⟨Z1758,(R (R Z5659 u102 102) u117 117),Z1758,Z1758⟩,⟨(R u57 Z2938 57),Z6650,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3866,(R Z7741 u28 28),Z3866,Z3866⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5186 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1931,(R Z5806 u107 107),Z1931,Z1931⟩,⟨(R u62 Z3191 62),(R Z6861 u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R (R Z4539 u102 102) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4848 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1149 7),(R Z5449 u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),(R Z6212 u101 101),(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3503,(R Z7133 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z392 1),(R Z4980 u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u79 Z1589 79),(R Z5577 u117 117),(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨Z2656,(R Z6442 u116 116),Z2656,Z2656⟩,⟨Z3712,Z7463,Z3712,Z3712⟩⟩,⟨⟨(R Z675 u30 30),(R (R (R Z5118 u20 20) u84 84) u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R Z5694 u117 117),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨(R u121 Z2954 121),Z6713,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R (R Z3979 u20 20) u76 76) u84 84),(R (R Z7764 u28 28) u116 116),(R (R (R Z3979 u20 20) u76 76) u84 84),(R (R (R Z3979 u20 20) u76 76) u84 84)⟩⟩,⟨⟨Z909,Z5230,Z909,Z909⟩,⟨(R u48 Z2045 48),(R Z5871 u117 117),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3234 u47 47) u64 64),Z6888,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩,(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4870 u76 76) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 Z1280 121),(R Z5471 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 (R u48 Z2362 48) 62),(R Z6284 u47 47),(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,⟨Z3563,Z7204,Z3563,Z3563⟩⟩,⟨⟨Z453,(R Z5011 u102 102),Z453,Z453⟩,⟨(R Z1655 u128 128),(R Z5602 u102 102),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2722,(R Z6524 u47 47),Z2722,Z2722⟩,⟨Z3759,(R Z7550 u116 116),Z3759,Z3759⟩⟩,⟨⟨Z703,(R (R (R Z5138 u20 20) u84 84) u102 102),Z703,Z703⟩,⟨Z1833,(R (R Z5723 u102 102) u107 107),Z1833,Z1833⟩,⟨(R u57 Z3020 57),(R Z6746 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R (R Z4147 u20 20) u84 84) u102 102),(R (R Z7830 u47 47) u116 116),(R (R (R Z4147 u20 20) u84 84) u102 102),(R (R (R Z4147 u20 20) u84 84) u102 102)⟩⟩,⟨⟨Z1023,Z5256,Z1023,Z1023⟩,⟨Z2151,Z6012,Z2151,Z2151⟩,⟨Z3333,Z6909,Z3333,Z3333⟩,(R (R (R Z4756 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R Z4904 u20 20) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5501 u91 91),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2507,Z6332,Z2507,Z2507⟩,⟨Z3606,(R (R Z7255 u28 28) u116 116),Z3606,Z3606⟩⟩,⟨⟨(R Z518 u15 15),(R (R (R Z5064 u20 20) u84 84) u107 107),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1718,(R Z5626 u109 109),Z1718,Z1718⟩,⟨(R u126 Z2816 126),(R Z6566 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3806,(R (R Z7630 u47 47) u116 116),Z3806,Z3806⟩⟩,⟨⟨(R u48 Z773 48),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1862,(R Z5759 u107 107),Z1862,Z1862⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6804 u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4371⟩,⟨⟨Z1088,(R Z5284 u107 107),Z1088,Z1088⟩,⟨Z2186,Z6060,Z2186,Z2186⟩,⟨Z3384,(R Z6993 u28 28),Z3384,Z3384⟩,(R Z4778 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4828 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1126,(R (R Z5432 u91 91) u102 102),Z1126,Z1126⟩,⟨(R u48 Z2253 48),(R Z6160 u47 47),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3447,(R Z7080 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R (R Z4955 u91 91) u102 102),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1554,(R Z5536 u102 102),Z1554,Z1554⟩,⟨Z2611,Z6408,Z2611,Z2611⟩,⟨Z3656,(R Z7364 u101 101),Z3656,Z3656⟩⟩,⟨⟨(R Z623 u15 15),(R (R Z5103 u20 20) u84 84),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R Z1763 u102 102),(R Z5668 u117 117),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u57 Z2942 57),(R (R Z6666 u101 101) u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3875,(R (R Z7746 u28 28) u116 116),Z3875,Z3875⟩⟩,⟨⟨(R u65 Z853 65),(R Z5210 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1948,(R (R Z5813 u107 107) u117 117),Z1948,Z1948⟩,⟨(R u126 Z3199 126),(R Z6867 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4567⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4853 u76 76) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5454 u91 91) u102 102),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2304,Z6232,Z2304,Z2304⟩,⟨Z3521,Z7147,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z421 65),Z4986,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1614,Z5586,Z1614,Z1614⟩,⟨(R Z2661 u116 116),Z6452,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3718,(R Z7481 u116 116),Z3718,Z3718⟩⟩,⟨⟨Z683,(R (R (R Z5123 u20 20) u84 84) u117 117),Z683,Z683⟩,⟨Z1821,(R Z5703 u117 117),Z1821,Z1821⟩,⟨(R u121 Z2958 121),Z6719,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R Z4019 u76 76) u109 109),(R (R Z7784 u47 47) u101 101),(R (R Z4019 u76 76) u109 109),(R (R Z4019 u76 76) u109 109)⟩⟩,⟨⟨(R Z915 u90 90),(R Z5236 u102 102),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u57 Z2086 57),Z5972,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3260 u128 128),Z6892,(R Z3260 u128 128),(R Z3260 u128 128)⟩,(R (R Z4736 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4875 u76 76) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R Z5477 u91 91) u107 107) u117 117),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u62 Z2368 62),Z6300,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3569,(R Z7213 u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u26 Z460 26),(R Z5030 u109 109),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u1 Z1663 1),(R Z5608 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2740,(R Z6536 u28 28),Z2740,Z2740⟩,⟨Z3776,(R Z7572 u101 101),Z3776,Z3776⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R (R (R Z5143 u20 20) u84 84) u102 102),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1837,(R (R Z5730 u102 102) u109 109),Z1837,Z1837⟩,⟨(R u57 Z3030 57),Z6759,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R (R Z4183 u20 20) u84 84),(R (R Z7852 u47 47) u116 116),(R (R Z4183 u20 20) u84 84),(R (R Z4183 u20 20) u84 84)⟩⟩,⟨⟨Z1046,(R Z5262 u102 102),Z1046,Z1046⟩,⟨(R Z2160 u58 58),(R Z6024 u116 116),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3351,Z6919,Z3351,Z3351⟩,(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4909 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1469 u30 30),(R Z5508 u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 Z2518 57),Z6348,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3614,Z7268,Z3614,Z3614⟩⟩,⟨⟨Z548,(R (R (R Z5069 u20 20) u84 84) u117 117),Z548,Z548⟩,⟨Z1726,(R Z5631 u109 109),Z1726,Z1726⟩,⟨Z2839,Z6584,Z2839,Z2839⟩,⟨Z3833,(R Z7654 u101 101),Z3833,Z3833⟩⟩,⟨⟨(R Z779 u15 15),(R (R (R Z5164 u20 20) u84 84) u107 107),(R Z779 u15 15),(R Z779 u15 15)⟩,⟨(R Z1869 u116 116),(R Z5766 u109 109),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6825,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R Z4391 u109 109)⟩,⟨⟨(R Z1098 u30 30),(R Z5291 u109 109),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2210 u47 47),Z6070,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3390,(R (R Z6999 u28 28) u116 116),Z3390,Z3390⟩,(R (R Z4799 u76 76) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4836 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1135 7),(R (R Z5439 u91 91) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2257,Z6180,Z2257,Z2257⟩,⟨Z3458,(R Z7097 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4962 u91 91) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1562,Z5549,Z1562,Z1562⟩,⟨Z2619,Z6416,Z2619,Z2619⟩,⟨Z3675,Z7419,Z3675,Z3675⟩⟩,⟨⟨Z631,(R (R Z5109 u20 20) u84 84),Z631,Z631⟩,⟨Z1787,(R (R Z5676 u107 107) u117 117),Z1787,Z1787⟩,⟨(R u57 Z2946 57),(R Z6680 u47 47),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3879,(R (R Z7752 u28 28) u116 116),Z3879,Z3879⟩⟩,⟨⟨Z864,(R (R Z5214 u91 91) u109 109),Z864,Z864⟩,⟨(R u7 Z1984 7),(R Z5827 u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3207 126),(R Z6876 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4587⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4858 u76 76) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R Z5459 u91 91) u102 102),(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨(R Z2319 u47 47),Z6248,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3527,(R Z7167 u47 47),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z428 65),(R Z4991 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1634,(R Z5590 u109 109),Z1634,Z1634⟩,⟨Z2665,(R Z6472 u101 101),Z2665,Z2665⟩,⟨Z3733,(R Z7520 u116 116),Z3733,Z3733⟩⟩,⟨⟨Z691,(R (R Z5128 u20 20) u84 84),Z691,Z691⟩,⟨Z1825,(R (R Z5709 u102 102) u109 109),Z1825,Z1825⟩,⟨(R u121 Z2962 121),Z6726,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4051 u20 20) u84 84),Z7808,(R (R Z4051 u20 20) u84 84),(R (R Z4051 u20 20) u84 84)⟩⟩,⟨⟨(R Z940 u20 20),(R Z5243 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u57 Z2102 57),Z5988,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3319,Z6896,Z3319,Z3319⟩,(R (R Z4743 u76 76) u109 109)⟩⟩,⟨⟨⟨Z163,(R (R Z4882 u76 76) u109 109),Z163,Z163⟩,⟨Z1360,(R (R Z5483 u91 91) u109 109),Z1360,Z1360⟩,⟨(R u48 Z2467 48),(R Z6310 u28 28),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3575,(R Z7232 u101 101),Z3575,Z3575⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5053 u117 117),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u1 Z1678 1),(R Z5613 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u62 Z2777 62),(R (R Z6546 u28 28) u101 101),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3783,(R Z7590 u28 28),Z3783,Z3783⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R (R (R Z5148 u20 20) u84 84) u107 107),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1846,(R Z5742 u102 102),Z1846,Z1846⟩,⟨(R u57 Z3034 57),(R Z6783 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4239 u117 117)⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5268 u107 107),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z2167,Z6040,Z2167,Z2167⟩,⟨Z3357,Z6933,Z3357,Z3357⟩,(R (R (R Z4766 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨Z268,(R (R (R Z4913 u20 20) u84 84) u109 109),Z268,Z268⟩,⟨Z1496,Z5516,Z1496,Z1496⟩,⟨(R Z2556 u117 117),(R Z6362 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3619,(R Z7276 u116 116),Z3619,Z3619⟩⟩,⟨⟨Z555,(R (R (R Z5089 u20 20) u84 84) u91 91),Z555,Z555⟩,⟨Z1735,(R Z5648 u117 117),Z1735,Z1735⟩,⟨(R u120 Z2908 120),Z6610,(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨Z3854,(R Z7733 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5170 u20 20) u84 84) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1879,(R Z5785 u117 117),Z1879,Z1879⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6843 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,Z4419⟩,⟨⟨Z1103,(R Z5308 u117 117),Z1103,Z1103⟩,⟨(R Z2215 u47 47),(R Z6090 u47 47),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3420,(R Z7043 u28 28),Z3420,Z3420⟩,(R (R (R Z4804 u76 76) u91 91) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4812 u76 76) u91 91),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1113,(R (R Z5420 u91 91) u102 102),Z1113,Z1113⟩,⟨Z2246,Z6108,Z2246,Z2246⟩,⟨Z3430,(R Z7058 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z4920 u20 20) u84 84),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u126 Z1535 126),(R Z5523 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2581 u58 58),(R Z6378 u101 101),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3637,Z7294,Z3637,Z3637⟩⟩,⟨⟨(R Z569 u28 28),(R (R (R (R Z5094 u20 20) u84 84) u91 91) u109 109),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1752,(R (R Z5655 u102 102) u109 109),Z1752,Z1752⟩,⟨(R (R u120 Z2928 120) u128 128),Z6636,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,⟨Z3862,(R (R Z7738 u28 28) u47 47),Z3862,Z3862⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5182 u20 20) u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1897,(R (R Z5795 u107 107) u109 109),Z1897,Z1897⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6858,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4515 u102 102)⟩⟩,⟨⟨⟨Z35,(R (R Z4841 u76 76) u109 109),Z35,Z35⟩,⟨(R u7 Z1145 7),(R (R Z5445 u91 91) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2262,(R Z6196 u28 28),Z2262,Z2262⟩,⟨Z3495,(R Z7129 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u7 Z343 7),(R Z4968 u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1577 u15 15),(R Z5564 u109 109),(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨Z2634,Z6432,Z2634,Z2634⟩,⟨Z3707,(R Z7449 u28 28),Z3707,Z3707⟩⟩,⟨⟨Z654,(R (R Z5115 u20 20) u84 84),Z654,Z654⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5685 u109 109),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u121 Z2951 121),(R Z6708 u47 47),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3885,(R Z7759 u28 28),Z3885,Z3885⟩⟩,⟨⟨Z883,Z5223,Z883,Z883⟩,⟨Z2030,(R Z5837 u109 109),Z2030,Z2030⟩,⟨Z3229,Z6885,Z3229,Z3229⟩,(R (R Z4635 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4866 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5465 u91 91) u109 109),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u62 Z2356 62),Z6268,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3547,Z7198,Z3547,Z3547⟩⟩,⟨⟨(R u26 Z446 26),(R Z5006 u102 102),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1643,(R Z5598 u102 102),Z1643,Z1643⟩,⟨(R (R Z2689 u20 20) u56 56),Z6500,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3741,(R (R Z7528 u28 28) u47 47),Z3741,Z3741⟩⟩,⟨⟨Z700,(R (R (R Z5134 u20 20) u84 84) u117 117),Z700,Z700⟩,⟨Z1830,(R (R (R Z5717 u102 102) u107 107) u109 109),Z1830,Z1830⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6741,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R (R Z4123 u20 20) u84 84),Z7823,(R (R Z4123 u20 20) u84 84),(R (R Z4123 u20 20) u84 84)⟩⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z5252,(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z2145,Z6000,Z2145,Z2145⟩,⟨Z3325,Z6903,Z3325,Z3325⟩,(R (R (R (R Z4753 u20 20) u76 76) u84 84) u91 91)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R (R Z4899 u76 76) u117 117),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z5495 u91 91) u117 117),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R (R u48 (R Z2478 u47 47) 48) u64 64),Z6324,(R (R u48 (R Z2478 u47 47) 48) u64 64),(R (R u48 (R Z2478 u47 47) 48) u64 64)⟩,⟨Z3594,(R Z7252 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z493,(R (R Z5061 u20 20) u84 84),Z493,Z493⟩,⟨(R u65 Z1701 65),(R (R Z5621 u107 107) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2792 62),(R (R Z6558 u28 28) u47 47),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3801,(R (R Z7595 u28 28) u116 116),Z3801,Z3801⟩⟩,⟨⟨Z758,(R (R Z5155 u20 20) u84 84),Z758,Z758⟩,⟨Z1855,(R (R Z5753 u107 107) u109 109),Z1855,Z1855⟩,⟨Z3071,Z6794,Z3071,Z3071⟩,(R Z4331 u91 91)⟩,⟨⟨Z1077,(R Z5279 u107 107),Z1077,Z1077⟩,⟨Z2180,Z6050,Z2180,Z2180⟩,⟨Z3378,(R Z6961 u28 28),Z3378,Z3378⟩,(R Z4774 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4822 u76 76) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1123,(R Z5429 u91 91),Z1123,Z1123⟩,⟨Z2250,Z6138,Z2250,Z2250⟩,⟨Z3443,Z7075,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z302 7),(R Z4952 u91 91),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u126 Z1546 126),Z5530,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2607 u116 116),Z6398,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3645,(R Z7322 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z609,(R (R (R Z5100 u20 20) u84 84) u91 91),Z609,Z609⟩,⟨(R Z1759 u102 102),(R Z5661 u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u57 Z2939 57),Z6652,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3868,(R (R Z7742 u28 28) u101 101),Z3868,Z3868⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1937,(R (R Z5807 u107 107) u117 117),Z1937,Z1937⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6864,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,(R Z4551 u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4849 u76 76) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1182,(R (R Z5450 u91 91) u117 117),Z1182,Z1182⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z6216,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3505,(R (R Z7134 u28 28) u47 47),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z398 1),Z4981,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u79 Z1595 79),Z5580,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2657,(R Z6444 u116 116),Z2657,Z2657⟩,⟨Z3713,Z7469,Z3713,Z3713⟩⟩,⟨⟨(R Z676 u30 30),(R (R (R Z5119 u20 20) u84 84) u109 109),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1818,Z5696,Z1818,Z1818⟩,⟨(R u121 Z2955 121),Z6715,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z3991 u76 76) u91 91),(R Z7765 u28 28),(R (R Z3991 u76 76) u91 91),(R (R Z3991 u76 76) u91 91)⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5231 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z2053 u56 56),Z5956,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3254,Z6889,Z3254,Z3254⟩,Z4691⟩⟩,⟨⟨⟨Z87,(R (R Z4871 u76 76) u107 107),Z87,Z87⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5472 u91 91),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6292,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3564,(R Z7205 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u26 Z454 26),Z5019,(R u26 Z454 26),(R u26 Z454 26)⟩,⟨(R Z1656 u128 128),(R (R Z5604 u102 102) u117 117),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2723,(R Z6528 u116 116),Z2723,Z2723⟩,⟨Z3760,(R (R Z7554 u47 47) u101 101),Z3760,Z3760⟩⟩,⟨⟨Z704,(R (R (R (R Z5139 u20 20) u84 84) u102 102) u107 107),Z704,Z704⟩,⟨Z1834,(R (R Z5724 u102 102) u107 107),Z1834,Z1834⟩,⟨(R u57 Z3021 57),Z6749,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R (R (R Z4155 u20 20) u84 84) u107 107),(R Z7831 u47 47),(R (R (R Z4155 u20 20) u84 84) u107 107),(R (R (R Z4155 u20 20) u84 84) u107 107)⟩⟩,⟨⟨Z1032,(R Z5258 u102 102),Z1032,Z1032⟩,⟨Z2154,Z6016,Z2154,Z2154⟩,⟨Z3337,(R Z6911 u101 101),Z3337,Z3337⟩,(R (R (R (R Z4757 u20 20) u76 76) u84 84) u102 102)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z4906 u20 20) u84 84) u91 91),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1447,(R Z5502 u91 91),Z1447,Z1447⟩,⟨(R u57 Z2509 57),(R Z6340 u47 47),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3609,Z7261,Z3609,Z3609⟩⟩,⟨⟨(R Z519 u15 15),(R (R (R Z5065 u20 20) u84 84) u109 109),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1723,(R Z5627 u109 109),Z1723,Z1723⟩,⟨Z2825,Z6572,Z2825,Z2825⟩,⟨Z3823,(R Z7631 u47 47),Z3823,Z3823⟩⟩,⟨⟨(R u48 Z774 48),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R Z1865 u116 116),(R Z5760 u107 107),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6808 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,(R Z4379 u102 102)⟩,⟨⟨Z1089,(R Z5286 u109 109),Z1089,Z1089⟩,⟨Z2187,(R Z6062 u28 28),Z2187,Z2187⟩,⟨Z3385,(R (R Z6995 u28 28) u101 101),Z3385,Z3385⟩,(R Z4779 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4830 u76 76) u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1127,(R Z5433 u91 91),Z1127,Z1127⟩,⟨(R u48 Z2254 48),Z6168,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3452,Z7083,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z335 7),(R Z4956 u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1555,(R (R Z5538 u102 102) u117 117),Z1555,Z1555⟩,⟨(R Z2612 u116 116),(R Z6410 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3663,Z7407,Z3663,Z3663⟩⟩,⟨⟨(R Z625 u15 15),(R (R (R Z5104 u20 20) u84 84) u102 102),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R Z1764 u102 102),Z5670,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u57 Z2943 57),(R (R Z6668 u101 101) u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3876,(R Z7749 u28 28),Z3876,Z3876⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5211 u91 91) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1949,(R Z5816 u107 107),Z1949,Z1949⟩,⟨(R u126 Z3204 126),(R Z6869 u101 101),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4575 u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4854 u76 76) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1206 u56 56),(R (R (R Z5455 u91 91) u102 102) u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2313,Z6236,Z2313,Z2313⟩,⟨Z3522,Z7154,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z422 65),(R Z4987 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5587 u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2662 u116 116),(R Z6456 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3719,(R Z7483 u47 47),Z3719,Z3719⟩⟩,⟨⟨Z686,(R (R Z5125 u20 20) u84 84),Z686,Z686⟩,⟨Z1822,(R Z5704 u117 117),Z1822,Z1822⟩,⟨(R u121 Z2959 121),Z6720,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4027 u76 76),Z7798,(R Z4027 u76 76),(R Z4027 u76 76)⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5238 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u57 Z2089 57),Z5976,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3261 u128 128),Z6893,(R Z3261 u128 128),(R Z3261 u128 128)⟩,(R Z4739 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4877 u76 76) u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5479 u91 91) u107 107),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2393 126),Z6302,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3570,(R Z7217 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z462,(R Z5034 u109 109),Z462,Z462⟩,⟨(R u1 Z1666 1),(R Z5609 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2741,(R Z6538 u28 28),Z2741,Z2741⟩,⟨Z3778,(R Z7578 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R (R (R (R Z5144 u20 20) u84 84) u102 102) u117 117),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1838,(R (R Z5731 u102 102) u109 109),Z1838,Z1838⟩,⟨(R u57 Z3031 57),Z6760,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4197⟩,⟨⟨Z1047,(R (R Z5264 u102 102) u117 117),Z1047,Z1047⟩,⟨(R Z2161 u58 58),Z6028,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3352,(R Z6922 u28 28),Z3352,Z3352⟩,(R (R (R Z4762 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4910 u20 20) u84 84) u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1470 u30 30),Z5509,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2535 121),Z6350,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3615,Z7273,Z3615,Z3615⟩⟩,⟨⟨Z550,(R (R Z5071 u20 20) u84 84),Z550,Z550⟩,⟨Z1729,(R Z5639 u117 117),Z1729,Z1729⟩,⟨(R Z2848 u56 56),(R Z6592 u47 47),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3835,(R Z7688 u28 28),Z3835,Z3835⟩⟩,⟨⟨(R u79 Z787 79),(R (R (R Z5166 u20 20) u84 84) u109 109),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1870 u116 116),(R Z5767 u109 109),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R Z3120 u128 128),(R Z6839 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩,Z4399⟩,⟨⟨(R Z1100 u30 30),(R Z5299 u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2212 u47 47),Z6076,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3413,(R Z7003 u101 101),Z3413,Z3413⟩,(R (R Z4800 u76 76) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4837 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1137 7),(R Z5441 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2258,Z6184,Z2258,Z2258⟩,⟨Z3469,Z7103,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z339 7),(R Z4964 u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1564,(R Z5553 u107 107),Z1564,Z1564⟩,⟨Z2620,Z6422,Z2620,Z2620⟩,⟨Z3677,(R Z7434 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z5110 u20 20) u84 84),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1788,(R Z5678 u107 107),Z1788,Z1788⟩,⟨(R u57 Z2947 57),(R Z6684 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3880,(R Z7753 u28 28),Z3880,Z3880⟩⟩,⟨⟨(R u26 Z869 26),(R (R Z5218 u91 91) u117 117),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R u7 Z1987 7),(R (R Z5828 u109 109) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3208 126),(R Z6878 u47 47),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R (R Z4591 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4859 u76 76) u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1235,(R (R (R Z5460 u91 91) u102 102) u117 117),Z1235,Z1235⟩,⟨Z2320,Z6252,Z2320,Z2320⟩,⟨Z3531,(R Z7168 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z431 65),(R Z4993 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1635,Z5592,Z1635,Z1635⟩,⟨Z2668,Z6476,Z2668,Z2668⟩,⟨Z3735,(R Z7522 u28 28),Z3735,Z3735⟩⟩,⟨⟨Z692,(R (R (R Z5129 u20 20) u84 84) u107 107),Z692,Z692⟩,⟨Z1826,(R Z5711 u102 102),Z1826,Z1826⟩,⟨(R u121 Z2963 121),Z6731,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4063 u91 91),(R Z7809 u47 47),(R Z4063 u91 91),(R Z4063 u91 91)⟩⟩,⟨⟨(R Z942 u20 20),Z5245,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u121 Z2117 121),(R Z5990 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3320,Z6897,Z3320,Z3320⟩,(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4889 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1364 u28 28),(R (R (R Z5484 u91 91) u109 109) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u48 Z2469 48),(R Z6311 u28 28),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3579,Z7234,Z3579,Z3579⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z5056,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u65 Z1689 65),Z5615,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2780 62),(R (R Z6548 u28 28) u101 101),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3789,(R (R Z7591 u28 28) u101 101),Z3789,Z3789⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R (R (R Z5149 u20 20) u84 84) u109 109),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1848,(R Z5745 u102 102),Z1848,Z1848⟩,⟨(R u121 Z3045 121),Z6786,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4315 u91 91)⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R Z5269 u109 109),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨Z2171,Z6042,Z2171,Z2171⟩,⟨Z3359,(R Z6936 u28 28),Z3359,Z3359⟩,(R (R (R Z4767 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨Z269,(R (R Z4915 u20 20) u84 84),Z269,Z269⟩,⟨Z1497,(R Z5517 u117 117),Z1497,Z1497⟩,⟨Z2560,(R Z6363 u28 28),Z2560,Z2560⟩,⟨Z3620,(R Z7278 u101 101),Z3620,Z3620⟩⟩,⟨⟨Z557,(R (R (R Z5090 u20 20) u84 84) u91 91),Z557,Z557⟩,⟨Z1736,(R Z5649 u117 117),Z1736,Z1736⟩,⟨(R u120 Z2914 120),Z6614,(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨Z3858,(R Z7734 u28 28),Z3858,Z3858⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5171 u20 20) u84 84) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1885,Z5788,Z1885,Z1885⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6844 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4461⟩,⟨⟨Z1105,(R Z5309 u117 117),Z1105,Z1105⟩,⟨Z2242,(R Z6092 u47 47),Z2242,Z2242⟩,⟨Z3422,Z7048,Z3422,Z3422⟩,(R (R (R Z4805 u76 76) u91 91) u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26568 ok26568)
