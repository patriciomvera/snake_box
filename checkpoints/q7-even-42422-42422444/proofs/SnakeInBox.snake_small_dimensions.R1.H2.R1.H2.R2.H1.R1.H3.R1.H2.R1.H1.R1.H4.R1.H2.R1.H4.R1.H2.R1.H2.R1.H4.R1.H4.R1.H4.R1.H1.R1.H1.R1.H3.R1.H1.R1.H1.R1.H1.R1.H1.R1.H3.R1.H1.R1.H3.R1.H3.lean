import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s17153 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1144042956669141046) (lf 90117) (lf 90117)) (node (lf 102816283967642) (lf 81370839957524) (lf 102816283967642) (lf 102816283967642)) (lf 55531981545509) (lf 14630469686)) (node (node (lf 1712305) (lf 9150539933640156676168) (lf 1712305) (lf 1712305)) (node (lf 7822338331541218279556) (lf 7674737335355692335136) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 2023635) (lf 15301640278)) (node (node (lf 6375596059) (lf 8634085149367948017748) (lf 6375596059) (lf 6375596059)) (lf 112713566560397) (lf 3277079) (lf 900814488306368556)) (node (node (lf 3288719403) (lf 891813890416492552) (lf 3288719403) (lf 3288719403)) (lf 52232909840411) (lf 954868679756480523) (lf 1116991671688151092))) (node (node (node (lf 1597603) (lf 9371954898024021098554) (lf 1597603) (lf 1597603)) (node (lf 1581121) (lf 936849887495585812) (lf 1581121) (lf 1581121)) (lf 16577781959) (lf 126456320278586)) (node (node (lf 46732801187861) (lf 8634103157169387765832) (lf 46732801187861) (lf 46732801187861)) (node (lf 15436669122) (lf 108858631045156) (lf 15436669122) (lf 15436669122)) (lf 7986667575) (lf 131956428636256)) (node (node (lf 15235113123) (lf 1117015860944044118) (lf 15235113123) (lf 15235113123)) (lf 12396716473473078771784) (lf 3309863) (lf 8855355984270085161004)) (node (node (lf 16174686381) (lf 891787499989942280) (lf 16174686381) (lf 16174686381)) (lf 1745101) (lf 94568469331996) (lf 900825483422728246))) (node (node (node (lf 581639) (lf 1053947873035206720) (lf 581639) (lf 581639)) (node (lf 13356277955) (lf 118760006991894) (lf 13356277955) (lf 13356277955)) (lf 7181451338) (lf 139650862661696)) (node (node (lf 1269787) (lf 9371900864724097204300) (lf 1269787) (lf 1269787)) (node (lf 119311039013061) (lf 7674728344649111994430) (lf 119311039013061) (lf 119311039013061)) (lf 8523792446) (lf 139654620758136)) (node (node (lf 101166882275464) (lf 9371999951612480929882) (lf 101166882275464) (lf 101166882275464)) (lf 6107619411) (lf 3260743) (lf 9371954890327439704108)) (node (node (lf 837768498751226002) (lf 7010429357724455305228) (lf 837768498751226002) (lf 837768498751226002)) (lf 17047486687) (lf 139648446742556) (lf 981896874993221686))) (node (node (node (lf 13758734477) (lf 9150666030031676768320) (lf 13758734477) (lf 13758734477)) (node (lf 42336097181701) (lf 936836688792289312) (lf 42336097181701) (lf 42336097181701)) (lf 17047568614) (lf 125358016593996)) (node (node (lf 15944730714125) (lf 9371999943915899535436) (lf 15944730714125) (lf 15944730714125)) (node (lf 128656552321218) (lf 7674755369545411149892) (lf 128656552321218) (lf 128656552321218)) (lf 3211529) (lf 918820091662532636)) (node (node (lf 102266125508770) (lf 5682227753418909384712) (lf 102266125508770) (lf 102266125508770)) (lf 119311307415701) (lf 12885426187) (lf 7822320306140008218676)) (node (node (lf 136902151184565) (lf 720652913172807692) (lf 136902151184565) (lf 136902151184565)) (lf 6913040483) (lf 116560312827956) (lf 126450683002934)))) (node (node (node (node (lf 155659) (lf 9150449853951027707962) (lf 155659) (lf 155659)) (node (lf 35738356211759) (lf 7231844334202947633172) (lf 35738356211759) (lf 35738356211759)) (lf 55531914428452) (lf 15704342582)) (node (node (lf 1812127763) (lf 1080973869248593992) (lf 1812127763) (lf 1812127763)) (node (lf 8412670172896167501956) (lf 909815092638990368) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1728691) (lf 16643981398)) (node (node (lf 1297071879269629980) (lf 9150639019429028773972) (lf 1297071879269629980) (lf 1297071879269629980)) (lf 5436465223) (lf 3244315) (lf 981879282806997036)) (node (node (lf 4228243499) (lf 7674701293364533772296) (lf 4228243499) (lf 4228243499)) (lf 51683154018330) (lf 1117002666804314123) (lf 8486484157588052852788))) (node (node (node (lf 4630585349) (lf 9371846814931498893376) (lf 4630585349) (lf 4630585349)) (node (lf 4362469408) (lf 7453367392674450538516) (lf 4362469408) (lf 4362469408)) (lf 1108012517094375590) (lf 139650460008506)) (node (node (lf 117110136283283) (lf 8634112164368642523208) (lf 117110136283283) (lf 117110136283283)) (node (lf 40136939708425) (lf 972874287944171562) (lf 40136939708425) (lf 40136939708425)) (lf 2039929) (lf 128658162139236)) (node (node (lf 55528894341157) (lf 1053968763756265558) (lf 55528894341157) (lf 55528894341157)) (lf 15101206733) (lf 3178801) (lf 9150539918246993887276)) (node (node (lf 16174817457) (lf 8191291192222633558024) (lf 16174817457) (lf 16174817457)) (lf 1826911) (lf 105563585773596) (lf 918844280247222326))) (node (node (node (lf 1188989884648439812) (lf 8486484164185122619456) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 13624729795) (lf 936857579513495574) (lf 13624729795) (lf 13624729795)) (lf 15772442827) (lf 119860189937736)) (node (node (lf 85231410240267290920763402) (lf 1144026463994560588) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 936859236700815496) (lf 972886383914434622) (lf 936859236700815496) (lf 936859236700815496)) (lf 17114783935) (lf 8412490002516081475612)) (node (node (lf 12349472904) (lf 9150621011627589025888) (lf 12349472904) (lf 12349472904)) (lf 14295916691) (lf 3342667) (lf 900818886352879668)) (node (node (lf 3557064724) (lf 7674512144379207122956) (lf 3557064724) (lf 3557064724)) (lf 6510329936) (lf 109962706092076) (lf 1117004865827602486))) (node (node (node (lf 647199) (lf 8043699260418551283784) (lf 647199) (lf 647199)) (node (lf 55530505150469) (lf 747685506053357600) (lf 55530505150469) (lf 55530505150469)) (lf 7584153648) (lf 139651667968076)) (node (node (lf 15944663597068) (lf 1008922871206690900) (lf 15944663597068) (lf 15944663597068)) (node (lf 1679437) (lf 936856481612562500) (lf 1679437) (lf 1679437)) (lf 3326217) (lf 9150566931048665137180)) (node (node (lf 1417261) (lf 828743704423596040) (lf 1417261) (lf 1417261)) (lf 531476438915366982) (lf 15033171979) (lf 9150485879449511854132)) (node (node (lf 1531963) (lf 7305676342096147333132) (lf 1531963) (lf 1531963)) (lf 6913024035) (lf 125356405981236) (lf 139646433148982)))) (node (node (node (node (lf 548883) (lf 8043681238323460374586) (lf 548883) (lf 548883)) (node (lf 96111964126363120197550110) (lf 765693303332306964) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 15369781444) (lf 105565599039546)) (node (node (lf 12013756563) (lf 8486484168583169130568) (lf 12013756563) (lf 12013756563)) (node (lf 98530627489893313900199942) (lf 999887085186564128) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8121147495) (lf 126458467762266)) (node (node (lf 123158188531868) (lf 1026940568519524438) (lf 123158188531868) (lf 123158188531868)) (lf 6375989319) (lf 3277089) (lf 9371783753541599313964)) (node (node (lf 1369129474381430828) (lf 7305793433487435923464) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 122610245001371) (lf 1117009263874179083) (lf 9371954894725486215220))) (node (node (node (lf 10000343173) (lf 8633995066380284166208) (lf 10000343173) (lf 10000343173)) (node (lf 106115624272032) (lf 891794097059708948) (lf 106115624272032) (lf 106115624272032)) (lf 66528037642343) (lf 12885606464)) (node (node (lf 810733704834072708) (lf 9150666034429723279432) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 57729796874309) (lf 118759067811888) (lf 57729796874309) (lf 57729796874309)) (lf 991336) (lf 131956831289446)) (node (node (lf 10847144907794593103878) (lf 8634085152666482901082) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 16174948553) (lf 3162431) (lf 1144008871808516140)) (node (node (lf 3557187619) (lf 666609712141336588) (lf 3557187619) (lf 3557187619)) (lf 53332690034719) (lf 10469687324) (lf 1008916274136809526))) (node (node (node (lf 106507) (lf 9150593972437638709312) (lf 106507) (lf 106507)) (node (lf 15235375299) (lf 7305631313796454940698) (lf 15235375299) (lf 15235375299)) (lf 16175161575) (lf 128656283091016)) (node (node (lf 120409073868947) (lf 9150566957436944203852) (lf 120409073868947) (lf 120409073868947)) (node (lf 58829174317131) (lf 8191291221909447508030) (lf 58829174317131) (lf 58829174317131)) (lf 3187075) (lf 900805692213346332)) (node (node (lf 58827831861283) (lf 8855473108646722584676) (lf 58827831861283) (lf 58827831861283)) (lf 5704925204) (lf 3244383) (lf 981883680853508148)) (node (node (lf 12148162708) (lf 747674506507763724) (lf 12148162708) (lf 12148162708)) (lf 6510215200) (lf 123156845821996) (lf 1008922871206674486))) (node (node (node (lf 1319053) (lf 9150503904843137646664) (lf 1319053) (lf 1319053)) (node (lf 125907571876035) (lf 792721502327144480) (lf 125907571876035) (lf 125907571876035)) (lf 974947) (lf 125358553464916)) (node (node (lf 10537361557) (lf 1144030862041071700) (lf 10537361557) (lf 10537361557)) (node (lf 44535388872717) (lf 936857581124190278) (lf 44535388872717) (lf 44535388872717)) (lf 3244303) (lf 9150620974244193681436)) (node (node (lf 26941055082509) (lf 5903651732698609958920) (lf 26941055082509) (lf 26941055082509)) (lf 136904298930377) (lf 981870486713761803) (lf 9150503893848021368884)) (node (node (lf 34088820228122) (lf 7305703363693911605260) (lf 34088820228122) (lf 34088820228122)) (lf 15772459235) (lf 136351522422836) (lf 1053962166686400566)))) (node (node (node (node (lf 1335429) (lf 8855337977568157040698) (lf 1335429) (lf 1335429)) (node (lf 12886466746) (lf 7453250299084138692628) (lf 12886466746) (lf 12886466746)) (lf 531481937547378758) (lf 12482953274)) (node (node (lf 29139004465171) (lf 8412724213885960978504) (lf 29139004465171) (lf 29139004465171)) (node (lf 127007083520195) (lf 891809487940616228) (lf 127007083520195) (lf 127007083520195)) (lf 8523800663) (lf 139652607492186)) (node (node (lf 11476983971) (lf 1117012562409111638) (lf 11476983971) (lf 11476983971)) (lf 62128917192781) (lf 3162407) (lf 9150485875051465343020)) (node (node (lf 1450157) (lf 8191237149027105013768) (lf 1450157) (lf 1450157)) (lf 1794205) (lf 1117015860944044043) (lf 900822184887795766))) (node (node (node (lf 13221666949) (lf 8634031095177303195712) (lf 13221666949) (lf 13221666949)) (node (lf 4765294659) (lf 118757188763668) (lf 4765294659) (lf 4765294659)) (lf 62129454227529) (lf 126456722931776)) (node (node (lf 954862087519248516) (lf 8265096220299510841420) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 114912455614661) (lf 936857586492899398) (lf 114912455614661) (lf 114912455614661)) (lf 136905708208312) (lf 136355146301546)) (node (node (lf 12416589991) (lf 9150621008329054142554) (lf 12416589991) (lf 12416589991)) (lf 5839167571) (lf 3195205) (lf 9150566939844758159404)) (node (node (lf 12148170915) (lf 6124985642184786214924) (lf 12148170915) (lf 12148170915)) (lf 105785658223678075989245982) (lf 126454307012636) (lf 1117002666804314166))) (node (node (node (lf 1155085) (lf 9371972915721065496640) (lf 1155085) (lf 1155085)) (node (lf 46734412128323) (lf 882790196339834906) (lf 46734412128323) (lf 46734412128323)) (lf 139654084772070) (lf 116561923440716)) (node (node (lf 119859250946194) (lf 9150611993433217990732) (lf 119859250946194) (lf 119859250946194)) (node (lf 99740291233317385788735498) (lf 999903577860980798) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3260675) (lf 8043681221830785957916)) (node (node (lf 102815948431523) (lf 9372063007504822370404) (lf 102815948431523) (lf 102815948431523)) (lf 119311307530389) (lf 3252619) (lf 7379562419573154644020)) (node (node (lf 34638307581975) (lf 7231844329804901122060) (lf 34638307581975) (lf 34638307581975)) (lf 15101272273) (lf 12080037940) (lf 1144030862041055286))) (node (node (node (lf 1450121) (lf 8412670170690432434248) (lf 1450121) (lf 1450121)) (node (lf 125907571875973) (lf 7674728328156437577760) (lf 125907571875973) (lf 125907571875973)) (lf 811059) (lf 136353669906516)) (node (node (lf 4228128799) (lf 8634058127770183745620) (lf 4228128799) (lf 4228128799)) (node (lf 43985633050636) (lf 999917878491463760) (lf 43985633050636) (lf 43985633050636)) (lf 3178773) (lf 8264952087519248678956)) (node (node (lf 96768634470540) (lf 7231844327605877866504) (lf 96768634470540) (lf 96768634470540)) (lf 136354006204616) (lf 109955995058187) (lf 9150539922645040398388)) (node (node (lf 105015911211163) (lf 891789699013197836) (lf 105015911211163) (lf 105015911211163)) (lf 15504007363) (lf 13422362678) (lf 1117015860944044086))))) (node (node (node (node (node (lf 155653) (lf 1144050653250650166) (lf 155653) (lf 155653)) (node (lf 1564735) (lf 7231817312605183361044) (lf 1564735) (lf 1564735)) (lf 57731139018789) (lf 15033172022)) (node (node (lf 936845490254872712) (lf 981894675970048072) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 8412634141899923931268) (lf 972886381901168672) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2023603) (lf 15435874390)) (node (node (lf 4228112407) (lf 9150593983432754987092) (lf 4228112407) (lf 4228112407)) (lf 14027432133) (lf 3293463) (lf 918828887084285996)) (node (node (lf 3288719399) (lf 936849886690279432) (lf 3288719399) (lf 3288719399)) (lf 50033349713947) (lf 1026930672914726919) (lf 1144013269855027252))) (node (node (node (lf 106663500726404) (lf 9372062984415078187066) (lf 106663500726404) (lf 106663500726404)) (node (lf 35738356162593) (lf 999900282278887444) (lf 35738356162593) (lf 35738356162593)) (lf 16577781927) (lf 128655343566906)) (node (node (lf 46732801122309) (lf 8855464086054305038408) (lf 46732801122309) (lf 46732801122309)) (node (lf 1646665) (lf 14496366628) (lf 1646665) (lf 1646665)) (lf 17114800375) (lf 136354475212896)) (node (node (lf 1017911383730471075) (lf 1080989262411497558) (lf 1017911383730471075) (lf 1017911383730471075)) (lf 132505178579145) (lf 3162411) (lf 9150503889449974857772)) (node (node (lf 1581233) (lf 7674755336560062316552) (lf 1581233) (lf 1581233)) (lf 1745053) (lf 98966515908636) (lf 981890277923356726))) (node (node (node (lf 1122313) (lf 1144019866924793920) (lf 1122313) (lf 1122313)) (node (lf 13624713411) (lf 891820483057057814) (lf 13624713411) (lf 13624713411)) (lf 7181451306) (lf 112163608428616)) (node (node (lf 50031738724379) (lf 981896874993303628) (lf 50031738724379) (lf 50031738724379)) (node (lf 114912455598217) (lf 972885284402790462) (lf 114912455598217) (lf 114912455598217)) (lf 69826907979838) (lf 7527046286976412385308)) (node (node (lf 12349472934) (lf 9150666044325327929434) (lf 12349472934) (lf 12349472934)) (lf 6107586627) (lf 3293511) (lf 9150611975841031946284)) (node (node (lf 1482805) (lf 7231790286609372577804) (lf 1482805) (lf 1482805)) (lf 17047478490) (lf 98967589650476) (lf 1008918473160097846))) (node (node (node (lf 112711552835717) (lf 9372062987713613070400) (lf 112711552835717) (lf 112711552835717)) (node (lf 55531042054213) (lf 87967909838880) (lf 55531042054213) (lf 55531042054213)) (lf 1974385) (lf 128656551526476)) (node (node (lf 18143888187405) (lf 9150666036628746534988) (lf 18143888187405) (lf 18143888187405)) (node (lf 128657491853515) (lf 909834883848290372) (lf 128657491853515) (lf 128657491853515)) (lf 3227913) (lf 8412670146501176623132)) (node (node (lf 128654404575394) (lf 5903588682303826657288) (lf 128654404575394) (lf 128654404575394)) (lf 14295802005) (lf 14227767307) (lf 8043681235024925491252)) (node (node (lf 16711622837) (lf 891789696731217932) (lf 16711622837) (lf 16711622837)) (lf 7181475939) (lf 12080300084) (lf 128649974693942)))) (node (node (node (node (lf 286731) (lf 7527172404258653405242) (lf 286731) (lf 286731)) (node (lf 35738356211743) (lf 7305631310497920057364) (lf 35738356211743) (lf 35738356211743)) (lf 15369781444) (lf 16107044918)) (node (node (lf 10403094675) (lf 1117002666804428872) (lf 10403094675) (lf 10403094675)) (node (lf 1630279) (lf 8191291205416773091360) (lf 1630279) (lf 1630279)) (lf 135255098540210) (lf 17046683734)) (node (node (lf 1297089473536073758) (lf 9150666041026793046100) (lf 1297089473536073758) (lf 1297089473536073758)) (lf 6376005711) (lf 3277083) (lf 1008900880973873196)) (node (node (lf 4228243495) (lf 972881982243979272) (lf 4228243495) (lf 4228243495)) (lf 50033282596890) (lf 1008922871206674439) (lf 9150566944242804670516))) (node (node (node (lf 1409392645) (lf 7822338327135587500096) (lf 1409392645) (lf 1409392645)) (node (lf 106115691389105) (lf 7674728321559367811092) (lf 106115691389105) (lf 106115691389105)) (lf 62129454243941) (lf 109964048269376)) (node (node (lf 99516339626117) (lf 8855473093253559795784) (lf 99516339626117) (lf 99516339626117)) (node (lf 57729796874311) (lf 792726999885283370) (lf 57729796874311) (lf 57729796874311)) (lf 8121139304) (lf 131956697071716)) (node (node (lf 10773132750418740527108) (lf 1144042956669141078) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 16174948557) (lf 3211569) (lf 981879282807259180)) (node (node (lf 1466419) (lf 936823496263729160) (lf 1466419) (lf 1466419)) (lf 53332690034775) (lf 109961632350236) (lf 954873077803057206))) (node (node (node (lf 145140366778374) (lf 8634058116775067467840) (lf 145140366778374) (lf 145140366778374)) (node (lf 14161600707) (lf 108858631045142) (lf 14161600707) (lf 14161600707)) (lf 15772442795) (lf 123158724870216)) (node (node (lf 85232590957989897410068490) (lf 8265123241897275113548) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 972888033719779464) (lf 8191246185913173721150) (lf 972888033719779464) (lf 972888033719779464)) (lf 17114587327) (lf 7379508363183486566428)) (node (node (lf 1400875) (lf 9150639026026098540640) (lf 1400875) (lf 1400875)) (lf 14698569875) (lf 3178833) (lf 918833285130797108)) (node (node (lf 101716973740181) (lf 972858892767887372) (lf 101716973740181) (lf 101716973740181)) (lf 6510329888) (lf 112161729380396) (lf 1144026463994478646))) (node (node (node (lf 647215) (lf 8412634141893413404744) (lf 647215) (lf 647215)) (node (lf 97926681079912863791333380) (lf 7305676353091263610912) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 62129386946608) (lf 14227783764)) (node (node (lf 17594132365324) (lf 1026937269984608340) (lf 17594132365324) (lf 17594132365324)) (node (lf 44535388921925) (lf 118760409989188) (lf 44535388921925) (lf 44535388921925)) (lf 3195149) (lf 8486529180390187106332)) (node (node (lf 26941055131685) (lf 7231790284410349322248) (lf 26941055131685) (lf 26941055131685)) (lf 123709622493385) (lf 16643981319) (lf 918833285802065972)) (node (node (lf 34638576050203) (lf 7453250294686092181516) (lf 34638576050203) (lf 34638576050203)) (lf 7181459523) (lf 126455917625396) (lf 1008926169741606966)))) (node (node (node (node (lf 548899) (lf 8412616119798322495546) (lf 548899) (lf 548899)) (node (lf 96114251527134608856825886) (lf 792714901499183124) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 1876164) (lf 109963645616186)) (node (node (lf 14161240211) (lf 8855419050058031251528) (lf 14161240211) (lf 14161240211)) (node (lf 98531217785703672605851654) (lf 891806189405683748) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8121147479) (lf 128657491050586)) (node (node (lf 2617548835) (lf 1035947767908483158) (lf 2617548835) (lf 2617548835)) (lf 1712209) (lf 3195173) (lf 8633941012189639344172)) (node (node (lf 1369155862660497452) (lf 7453367386077380771848) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 1843419) (lf 1117012562409111559) (lf 9150611980239078457396))) (node (node (node (lf 13221568645) (lf 9150503900445091135552) (lf 13221568645) (lf 13221568645)) (node (lf 106115624206496) (lf 7674755343157132083220) (lf 106115624206496) (lf 106115624206496)) (lf 62129454243913) (lf 119859653066816)) (node (node (lf 954848892909928580) (lf 9372026963314640552008) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 44535120437257) (lf 891817192172601406) (lf 44535120437257) (lf 44535120437257)) (lf 136905775325369) (lf 136354877866086)) (node (node (lf 10847144912193109417990) (lf 9150593986731289870426) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 16175079633) (lf 3309887) (lf 8265123224305089069100)) (node (node (lf 3557187603) (lf 5682263784414951669772) (lf 3557187603) (lf 3557187603)) (lf 69825498701911) (lf 119857237147676) (lf 1026930672914726966))) (node (node (node (lf 221195) (lf 9371954901322555981888) (lf 221195) (lf 221195)) (node (lf 8338874188302428700867) (lf 7674566195271317061658) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 17114734827) (lf 131954818023496)) (node (node (lf 102265051635858) (lf 9371927886321861476428) (lf 102265051635858) (lf 102265051635858)) (node (lf 58829979623499) (lf 936853183077679166) (lf 58829979623499) (lf 58829979623499)) (lf 3195139) (lf 7379535384781250838556)) (node (node (lf 90067113590792198824411146) (lf 9150621013826612281444) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 46734747664404) (lf 3318163) (lf 1008905279020384308)) (node (node (lf 12349513876) (lf 7231817308207136849932) (lf 12349513876) (lf 12349513876)) (lf 15101321433) (lf 128654404042796) (lf 1035944469373550646))) (node (node (node (lf 1450125) (lf 954873077937373256) (lf 1450125) (lf 1450125)) (node (lf 125908377182403) (lf 118759605141536) (lf 125908377182403) (lf 125908377182403)) (lf 974931) (lf 126458065109076)) (node (node (lf 10537312397) (lf 8265123246295321624660) (lf 10537312397) (lf 10537312397)) (node (lf 43985633099844) (lf 118760544206918) (lf 43985633099844) (lf 43985633099844)) (lf 3260687) (lf 9150638988642703196188)) (node (node (lf 24741830492172) (lf 7231817306008113594376) (lf 24741830492172) (lf 24741830492172)) (lf 1117015867454554312) (lf 1008892084880637963) (lf 954862082821095476)) (node (node (lf 32438948806682) (lf 972874285930905612) (lf 32438948806682) (lf 32438948806682)) (lf 15369789635) (lf 139650057355316) (lf 1080983764853276726)))) (node (node (node (node (lf 1597573) (lf 9150485882748046737466) (lf 1597573) (lf 1597573)) (node (lf 139650863194298) (lf 7453277320681902964756) (lf 139650863194298) (lf 139650863194298)) (lf 15504007367) (lf 119859250413626)) (node (node (lf 46731190509587) (lf 8486511190180933402696) (lf 46731190509587) (lf 46731190509587)) (node (lf 13423403202) (lf 118759067353124) (lf 13423403202) (lf 13423403202)) (lf 8523800631) (lf 125359358771296)) (node (node (lf 12013854883) (lf 1144034160575987798) (lf 12013854883) (lf 12013854883)) (lf 62128917192777) (lf 3211559) (lf 7822338316140471222316)) (node (node (lf 16174686381) (lf 882780300735184904) (lf 16174686381) (lf 16174686381)) (lf 1843413) (lf 1117018059967332359) (lf 981886979388424246))) (node (node (node (lf 73735) (lf 9150539929242110165056) (lf 73735) (lf 73735)) (node (lf 5033730115) (lf 999880488116797460) (lf 5033730115) (lf 5033730115)) (lf 66527500738633) (lf 128655746220096)) (node (node (lf 10256632915856606773254) (lf 8486457149184428113996) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 119310502125765) (lf 999907981276201030) (lf 119310502125765) (lf 119310502125765)) (lf 16711876792) (lf 139653681234026)) (node (node (lf 11879637129) (lf 9371981937213971415130) (lf 11879637129) (lf 11879637129)) (lf 6107603027) (lf 3162439) (lf 9371927868729675431980)) (node (node (lf 12148170899) (lf 6272559594774731063308) (lf 12148170899) (lf 12148170899)) (lf 15034212570) (lf 128653330300956) (lf 1144024264971190326))) (node (node (node (lf 42334217805837) (lf 9150620994035402981440) (lf 42334217805837) (lf 42334217805837)) (node (lf 55530505150531) (lf 936833391868379162) (lf 55530505150531) (lf 55530505150531)) (lf 16108044518) (lf 13690912844)) (node (node (lf 1286173) (lf 9150621000632472748108) (lf 1286173) (lf 1286173)) (node (lf 129206375243971) (lf 7674737355146901635140) (lf 129206375243971) (lf 129206375243971)) (lf 3293443) (lf 8412616103305648078876)) (node (node (lf 129204227498147) (lf 9150639029324633423974) (lf 129204227498147) (lf 129204227498147)) (lf 14295916693) (lf 3187075) (lf 8265006135112823734324)) (node (node (lf 65425170161687) (lf 7305631306099873546252) (lf 65425170161687) (lf 65425170161687)) (lf 15101272225) (lf 105565196386356) (lf 119852807929910))) (node (node (node (lf 1712265) (lf 8486457146985404858440) (lf 1712265) (lf 1712265)) (node (lf 125908377247941) (lf 8191237162221244547104) (lf 125908377247941) (lf 125908377247941)) (lf 679987) (lf 139652204838996)) (node (node (lf 6375612447) (lf 8855419056655101018196) (lf 6375612447) (lf 6375612447)) (node (lf 114912724082885) (lf 118761215295568) (lf 114912724082885) (lf 114912724082885)) (lf 3277077) (lf 9150395803058917769260)) (node (node (lf 96768634470540) (lf 7305631303900850290696) (lf 96768634470540) (lf 96768634470540)) (lf 136354476007624) (lf 112155286749191) (lf 9371900851529957670964)) (node (node (lf 104466155454634) (lf 118756651892748) (lf 104466155454634) (lf 104466155454634)) (lf 15504007331) (lf 13690830902) (lf 1144037459110920246))))) (node (node (node (node (node (lf 286725) (lf 7379562422871689527354) (lf 286725) (lf 286725)) (node (lf 35738356244535) (lf 7305604288900155785236) (lf 35738356244535) (lf 35738356244535)) (lf 57181383442500) (lf 15301640246)) (node (node (lf 1204243) (lf 1008916274136924232) (lf 1204243) (lf 1204243)) (node (lf 8412670170696942895236) (lf 891800694129475616) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1859795) (lf 15704342614)) (node (node (lf 6375596055) (lf 9150611997831264501844) (lf 6375596055) (lf 6375596055)) (lf 936861435992506508) (lf 3326231) (lf 954857684640120876)) (node (node (lf 4228259887) (lf 101164197412872) (lf 4228259887) (lf 4228259887)) (lf 51683154083914) (lf 1026930672914726923) (lf 8265123228703135580212))) (node (node (node (lf 872488965) (lf 7822320312737077985344) (lf 872488965) (lf 872488965)) (node (lf 4362584112) (lf 101165002719252) (lf 4362584112) (lf 4362584112)) (lf 15503777959) (lf 131953878499386)) (node (node (lf 10182981046450943836164) (lf 9150611991234194735176) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 44535120453701) (lf 118759605190694) (lf 44535120453701) (lf 44535120453701)) (lf 16712130791) (lf 139653010145376)) (node (node (lf 29140078338083) (lf 1117018059967332438) (lf 29140078338083) (lf 29140078338083)) (lf 14027432137) (lf 3195179) (lf 8043735273822407524396)) (node (node (lf 16174817457) (lf 909801898499457032) (lf 16174817457) (lf 16174817457)) (lf 1679517) (lf 10469425180) (lf 1008911876090232886))) (node (node (node (lf 145136138895364) (lf 8265123235300205346880) (lf 145136138895364) (lf 145136138895364)) (node (lf 14161584323) (lf 936856480001851414) (lf 14161584323) (lf 14161584323)) (lf 7181254698) (lf 116561655005256)) (node (node (lf 50031738740763) (lf 1008918473160179788) (lf 50031738740763) (lf 50031738740763)) (node (lf 119310502109321) (lf 8191237178713918963774) (lf 119310502109321) (lf 119310502109321)) (lf 8523595838) (lf 7822194192156302082076)) (node (node (lf 11812520072) (lf 9372063002007264231514) (lf 11812520072) (lf 11812520072)) (lf 6107586579) (lf 3342663) (lf 9371999926323713490988)) (node (node (lf 3557179428) (lf 7305577262904345001996) (lf 3557179428) (lf 3557179428)) (lf 1843297) (lf 11543167020) (lf 1035940071326974006))) (node (node (node (lf 918828892453707908) (lf 7822338331533634011208) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 55531042086981) (lf 7305658338692754096160) (lf 55531042086981) (lf 55531042086981)) (lf 62129454063665) (lf 131955086458956)) (node (node (lf 17594132414484) (lf 9372062994310682837068) (lf 17594132414484) (lf 17594132414484)) (node (lf 1053962173263995074) (lf 972891881875308612) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 3260681) (lf 9150539909450900865052)) (node (node (lf 128655344107691) (lf 5682263782215928414216) (lf 128655344107691) (lf 128655344107691)) (lf 972894631594852500) (lf 704523) (lf 8265042163909842763828)) (node (node (lf 16711688377) (lf 118756651335692) (lf 16711688377) (lf 16711688377)) (lf 6778806339) (lf 119858847760436) (lf 131948912230454)))) (node (node (node (node (lf 548875) (lf 7822320309438543102010) (lf 548875) (lf 548875)) (node (lf 69823350956087) (lf 7674566191972782178324) (lf 69823350956087) (lf 69823350956087)) (lf 1876194) (lf 16643981366)) (node (node (lf 12013707411) (lf 8265123239698251857992) (lf 12013707411) (lf 12013707411)) (node (lf 56629748359235) (lf 936836690403262496) (lf 56629748359235) (lf 56629748359235)) (lf 2023543) (lf 123159932829786)) (node (node (lf 12953329821) (lf 9372062998708729348180) (lf 12953329821) (lf 12953329821)) (lf 5302214727) (lf 3326235) (lf 1144008871808253996)) (node (node (lf 1450033) (lf 8191210127429340741640) (lf 1450033) (lf 1450033)) (lf 14967070923) (lf 1008922871206674443) (lf 9371927873127721943092))) (node (node (node (lf 2483134469) (lf 918839882871832640) (lf 2483134469) (lf 2483134469)) (node (lf 106115691389089) (lf 8191237155624174780436) (lf 106115691389089) (lf 106115691389089)) (lf 66527500755045) (lf 112163071557696)) (node (node (lf 117110136348821) (lf 9150620998433449492552) (lf 117110136348821) (lf 117110136348821)) (node (lf 44535120453641) (lf 7674755355251759988778) (lf 44535120453641) (lf 44535120453641)) (lf 8121139304) (lf 136354743648356)) (node (node (lf 10773348923200854310916) (lf 1144046255204073558) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 132506252353737) (lf 3244337) (lf 1008900880974135340)) (node (node (lf 3691421747) (lf 118756383457288) (lf 3691421747) (lf 3691421747)) (lf 53332690034767) (lf 112160655638556) (lf 109956934729782))) (node (node (node (lf 13490004101) (lf 9150566950839874437184) (lf 13490004101) (lf 13490004101)) (node (lf 15235342531) (lf 114356189265942) (lf 15235342531) (lf 15235342531)) (lf 15772246187) (lf 125357748158536)) (node (node (lf 102814874558611) (lf 8486484170782192386124) (lf 102814874558611) (lf 102814874558611)) (node (lf 972891882211819656) (lf 972888582937722942) (lf 972891882211819656) (lf 972891882211819656)) (lf 140204243140798) (lf 8412526031313100505116)) (node (node (lf 58827831877675) (lf 9150666047623862812768) (lf 58827831877675) (lf 58827831877675)) (lf 981901281160872082) (lf 3244369) (lf 954862082686631988)) (node (node (lf 12349513906) (lf 8191020978444014092300) (lf 12349513906) (lf 12349513906)) (lf 53332622835744) (lf 116559775957036) (lf 116554004594742))) (node (node (node (lf 9961593105864873558022) (lf 8486421118188385828936) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 97926681115941660810297348) (lf 7305703374689027883040) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16174948529) (lf 119860995244116)) (node (node (lf 10805813403) (lf 1053958868151484500) (lf 10805813403) (lf 10805813403)) (node (lf 44535388921869) (lf 999906876395864132) (lf 44535388921869) (lf 44535388921869)) (lf 3162383) (lf 8855464061865049227292)) (node (node (lf 26941055131661) (lf 7674512142180183867400) (lf 26941055131661) (lf 26941055131661)) (lf 136904298930389) (lf 17046683655) (lf 8043699249423435006004)) (node (node (lf 34088820293674) (lf 972870987395973132) (lf 34088820293674) (lf 34088820293674)) (lf 7181459491) (lf 128654940913716) (lf 1026940568519524406)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8486403096093294919738) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96114251527134608588390430) (lf 909808493555646484) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 1892455) (lf 112162668904506)) (node (node (lf 945853788618653843) (lf 9150566955237920948296) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 98531217821735768226848774) (lf 118758664650788) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 8121147447) (lf 131956025983066)) (node (node (lf 2885984291) (lf 1053962166686400598) (lf 2885984291) (lf 2885984291)) (lf 53331750395977) (lf 3227941) (lf 9371810775139363586092)) (node (node (lf 1369155863667154990) (lf 7674728314962298044424) (lf 1369155863667154990) (lf 1369155863667154990)) (lf 1794261) (lf 1117012562409111563) (lf 9150639001836842729524))) (node (node (node (lf 10000375941) (lf 9371864829330008408128) (lf 10000375941) (lf 10000375941)) (node (lf 106115221553312) (lf 972888580119150612) (lf 106115221553312) (lf 106115221553312)) (lf 66527500755017) (lf 123158187999296)) (node (node (lf 954862087519248530) (lf 9372062992111659581512) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 57729259970569) (lf 118760007991358) (lf 57729259970569) (lf 57729259970569)) (lf 16712122584) (lf 139653412798566)) (node (node (lf 15503515811) (lf 9150612001129799385178) (lf 15503515811) (lf 15503515811)) (lf 1080987069898653896) (lf 3350935) (lf 8486484153190006341676)) (node (node (lf 3959873587) (lf 5903624713299868942348) (lf 3959873587) (lf 3959873587)) (lf 69825364451415) (lf 123155772080156) (lf 1035937872303685686))) (node (node (node (lf 352267) (lf 8634103152771341254720) (lf 352267) (lf 352267)) (node (lf 1613893) (lf 720660609754202138) (lf 1613893) (lf 1613893)) (lf 17114734823) (lf 136352864600136)) (node (node (lf 119857237680274) (lf 9150593979034708475980) (lf 119857237680274) (lf 119857237680274)) (node (lf 58829979639883) (lf 999917877283504190) (lf 58829979639883) (lf 58829979639883)) (lf 3227907) (lf 7379562406379015110684)) (node (node (lf 90068884478223274941366282) (lf 9150639028225121796196) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 5704810516) (lf 3342687) (lf 1053941275965177908)) (node (node (lf 34638307680295) (lf 7305604284502109274124) (lf 34638307680295) (lf 34638307680295)) (lf 123710025179345) (lf 136350985551916) (lf 1053958868151468086))) (node (node (node (lf 1712269) (lf 8043735289215570313288) (lf 1712269) (lf 1712269)) (node (lf 125907840344261) (lf 972881983854592032) (lf 125907840344261) (lf 125907840344261)) (lf 974899) (lf 128657088397396)) (node (node (lf 2214846491) (lf 8412697198885266473044) (lf 2214846491) (lf 2214846491)) (node (lf 43985633099788) (lf 999907975907491910) (lf 43985633099788) (lf 43985633099788)) (lf 3293455) (lf 9150666010240467468316)) (node (node (lf 26391299260428) (lf 7674539163777948139528) (lf 26391299260428) (lf 26391299260428)) (lf 123159866671304) (lf 900818886352863239) (lf 8043735278220454035508)) (node (node (lf 105015911276715) (lf 792710507210866700) (lf 105015911276715) (lf 105015911276715)) (lf 15369789603) (lf 12482723894) (lf 1117012562409111606)))) (node (node (node (node (lf 1335443) (lf 9371846811632964010042) (lf 1335443) (lf 1335443)) (node (lf 17047224511) (lf 882806691967041556) (lf 17047224511) (lf 17047224511)) (lf 15504007335) (lf 123157785346106)) (node (node (lf 46732801122323) (lf 9150593976835685220424) (lf 46732801122323) (lf 46732801122323)) (node (lf 126457260597442) (lf 96764002959396) (lf 126457260597442) (lf 126457260597442)) (lf 7986798679) (lf 126458870415456)) (node (node (lf 15235080355) (lf 1026943867054456918) (lf 15235080355) (lf 15235080355)) (lf 12396644407632502292552) (lf 3227943) (lf 918828887755554860)) (node (node (lf 12953460909) (lf 7674737322161552801800) (lf 12953460909) (lf 12953460909)) (lf 1843405) (lf 1117018059967332363) (lf 1008908577555300406))) (node (node (node (lf 188423) (lf 981890277923536960) (lf 188423) (lf 188423)) (node (lf 6644342851) (lf 87967909806102) (lf 6644342851) (lf 6644342851)) (lf 66528037642313) (lf 131954281152576)) (node (node (lf 10256777031044682629126) (lf 8634031101774372962380) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 119311039013063) (lf 108864000032838) (lf 119311039013063) (lf 119311039013063)) (lf 2089087) (lf 136355548954736)) (node (node (lf 12416508041) (lf 8855491117547673960538) (lf 12416508041) (lf 12416508041)) (lf 5704933443) (lf 3211591) (lf 8855446056262632734764)) (node (node (lf 12550824099) (lf 6493920523659648335884) (lf 12550824099) (lf 12550824099)) (lf 139653010940122) (lf 131951865233436) (lf 954875276826345526))) (node (node (node (lf 9887652997285959254020) (lf 9150639008433912496192) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 46734412161093) (lf 118757591416858) (lf 46734412161093) (lf 46734412161093)) (lf 17047617770) (lf 119860458373196)) (node (node (lf 18143888236565) (lf 9371981929517390020684) (lf 18143888236565) (lf 18143888236565)) (node (lf 129207314768067) (lf 972886384317087812) (lf 129207314768067) (lf 129207314768067)) (lf 3318163) (lf 8486403079600620503068)) (node (node (lf 129205167038635) (lf 9150666050922397696102) (lf 129205167038635) (lf 129205167038635)) (lf 14564368581) (lf 3219847) (lf 8633941016587685855284)) (node (node (lf 531458844581576742) (lf 7674566187574735667212) (lf 531458844581576742) (lf 531458844581576742)) (lf 1013431976446263456) (lf 109963242962996) (lf 123151745466422))) (node (node (node (lf 1450145) (lf 8634031099575349706824) (lf 1450145) (lf 1450145)) (node (lf 125908377182341) (lf 882793494874718240) (lf 125908377182341) (lf 125908377182341)) (lf 64877763379250) (lf 14630469718)) (node (node (lf 2080595991) (lf 9150566961834990714964) (lf 2080595991) (lf 2080595991)) (node (lf 14027432139) (lf 999913473465630800) (lf 14027432139) (lf 14027432139)) (lf 3162391) (lf 837764092583657516)) (node (node (lf 11611226252) (lf 7674566185375712411656) (lf 11611226252) (lf 11611226252)) (lf 1117015867454554312) (lf 112155286749195) (lf 981883680853770292)) (node (node (lf 104466155454618) (lf 999876090070286348) (lf 104466155454618) (lf 104466155454618)) (lf 15772442819) (lf 14227767350) (lf 1117018059967332406))))) (node (node (node (node (node (lf 548869) (lf 8265006138411358617658) (lf 548869) (lf 548869)) (node (lf 69823350956091) (lf 7674539170375017906196) (lf 69823350956091) (lf 69823350956091)) (lf 57181383442468) (lf 15435874358)) (node (node (lf 1812111379) (lf 1026930672914841672) (lf 1812111379) (lf 1812111379)) (node (lf 8412670172895966150788) (lf 7674755349754201849888) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1859763) (lf 16107044950)) (node (node (lf 53330676293661) (lf 9371981933915436531796) (lf 53330676293661) (lf 53330676293661)) (lf 5436465227) (lf 3195163) (lf 94563771793452)) (node (node (lf 3154468903) (lf 7231979435594699227144) (lf 3154468903) (lf 3154468903)) (lf 51683154083866) (lf 1117002666804314119) (lf 8412697181293080428596))) (node (node (node (lf 2483101701) (lf 8043681241621995257920) (lf 2483101701) (lf 2483101701)) (node (lf 4362584096) (lf 7305793440084505690132) (lf 4362584096) (lf 4362584096)) (lf 135805189808295) (lf 136351925076026)) (node (node (lf 99516339626131) (lf 9371972920119112007752) (lf 99516339626131) (lf 99516339626131)) (node (lf 57729259987013) (lf 7305703380186586021930) (lf 57729259987013) (lf 57729259987013)) (lf 17114783975) (lf 126459138850916)) (node (node (lf 29140078338053) (lf 1144039658134208598) (lf 29140078338053) (lf 29140078338053)) (lf 132506252353741) (lf 3244331) (lf 8265096202707324796972)) (node (node (lf 1974449) (lf 972891877848776712) (lf 1974449) (lf 1974449)) (lf 1008926177527169180) (lf 102265050841116) (lf 1116998268757737526))) (node (node (node (lf 1188989884648439812) (lf 8412697187890150195264) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 15235326147) (lf 107759119400982) (lf 15235326147) (lf 15235326147)) (lf 58830449360938) (lf 13422477384)) (node (node (lf 50031738707987) (lf 1080976068271849548) (lf 50031738707987) (lf 50031738707987)) (node (lf 972891882211819716) (lf 882809987549134910) (lf 972891882211819716) (lf 972891882211819716)) (lf 17114783967) (lf 774704903586414620)) (node (node (lf 12349390984) (lf 9150612004428334268512) (lf 12349390984) (lf 12349390984)) (lf 14295916739) (lf 3195211) (lf 9150666019036560490540)) (node (node (lf 3557179412) (lf 7453151215494289850380) (lf 3557179412) (lf 3557179412)) (lf 53332689952801) (lf 105564659515436) (lf 1053954470104891446))) (node (node (node (lf 385055) (lf 918844280918343752) (lf 385055) (lf 385055)) (node (lf 46734412128261) (lf 7674593220167616217120) (lf 46734412128261) (lf 46734412128261)) (lf 7584153680) (lf 136353133035596)) (node (node (lf 17594132414476) (lf 981901273039814740) (lf 17594132414476) (lf 17594132414476)) (node (lf 128657491845314) (lf 8191291225207982391364) (lf 128657491845314) (lf 128657491845314)) (lf 3293449) (lf 1116978477548617756)) (node (node (lf 128655344099490) (lf 5903624711100845686792) (lf 128655344099490) (lf 128655344099490)) (lf 52232641372183) (lf 14630469643) (lf 8412616116499787612212)) (node (node (lf 136352328261812) (lf 76972793561100) (lf 136352328261812) (lf 136352328261812)) (lf 7181492323) (lf 123157382692916) (lf 136347495612470)))) (node (node (node (node (lf 286739) (lf 900822185827434554) (lf 286739) (lf 286739)) (node (lf 69823216705591) (lf 972865490374623252) (lf 69823216705591) (lf 69823216705591)) (lf 15369781444) (lf 17046683702)) (node (node (lf 14161191059) (lf 8412697192288196706376) (lf 14161191059) (lf 14161191059)) (node (lf 56630687899719) (lf 118757994070048) (lf 56630687899719) (lf 56630687899719)) (lf 8523817079) (lf 125358956118106)) (node (node (lf 15101075617) (lf 1008926169741606998) (lf 15101075617) (lf 15101075617)) (lf 6375989323) (lf 3244321) (lf 7084387488397454164012)) (node (node (lf 62126769446957) (lf 855758702970912776) (lf 62126769446957) (lf 62126769446957)) (lf 14698504347) (lf 1117009263874179079) (lf 9150593965840568942644))) (node (node (node (lf 4630814725) (lf 8412634137495366893632) (lf 4630814725) (lf 4630814725)) (node (lf 106115624272048) (lf 882786897804951572) (lf 106115624272048) (lf 106115624272048)) (lf 57731273498697) (lf 116561118134336)) (node (node (lf 117110136283269) (lf 9150639012831959007304) (lf 117110136283269) (lf 117110136283269)) (node (lf 57729259986953) (lf 891809490222497840) (lf 57729259986953) (lf 57729259986953)) (lf 991350) (lf 139653278580836)) (node (node (lf 10846928735012479320070) (lf 1144050653250650198) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 15101206729) (lf 3309873) (lf 1116987273641639980)) (node (node (lf 3959857203) (lf 999873891047030792) (lf 3959857203) (lf 3959857203)) (lf 69825498701915) (lf 116558702215196) (lf 981894675969933366))) (node (node (node (lf 1646729) (lf 9371927879724791709760) (lf 1646729) (lf 1646729)) (node (lf 14161633475) (lf 7231844337501482516506) (lf 14161633475) (lf 14161633475)) (lf 129207784521898) (lf 126457259802696)) (node (node (lf 120409073885339) (lf 8634058123372137234508) (lf 120409073885339) (lf 120409073885339)) (node (lf 972891882211803272) (lf 972891881472655422) (lf 972891882211803272) (lf 972891882211803272)) (lf 3162371) (lf 8855247889082935050268)) (node (node (lf 58827831894059) (lf 9372063005305799114848) (lf 58827831894059) (lf 58827831894059)) (lf 5704925252) (lf 3342673) (lf 98961818304564)) (node (node (lf 101167217918100) (lf 666609717644263436) (lf 101167217918100) (lf 101167217918100)) (lf 53332622835744) (lf 119858310889516) (lf 981901273039798326))) (node (node (node (lf 1155209) (lf 8633995070778330677320) (lf 1155209) (lf 1155209)) (node (lf 117111478853827) (lf 7674638256163890004000) (lf 117111478853827) (lf 117111478853827)) (lf 16174940336) (lf 123159530176596)) (node (node (lf 86322065875085) (lf 1117009263874195540) (lf 86322065875085) (lf 86322065875085)) (node (lf 42336231399437) (lf 972891882009526342) (lf 42336231399437) (lf 42336231399437)) (lf 3211535) (lf 8855473069064303984668)) (node (node (lf 24741897609229) (lf 666607518621007880) (lf 24741897609229) (lf 24741897609229)) (lf 136903762026697) (lf 85767678558219) (lf 8265060178308352278580)) (node (node (lf 34088820293658) (lf 765688909446594572) (lf 34088820293658) (lf 34088820293658)) (lf 15504023779) (lf 131953475846196) (lf 1035947767908483126)))) (node (node (node (node (lf 1204357) (lf 8633977048683239768122) (lf 1204357) (lf 1204357)) (node (lf 140200686117051) (lf 6494019607249497178132) (lf 140200686117051) (lf 140200686117051)) (lf 57731273252903) (lf 116560715481146)) (node (node (lf 1220629) (lf 9371927884122838220872) (lf 1220629) (lf 1220629)) (node (lf 98531217821735768159698950) (lf 93465468026916) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8523800679) (lf 136354072559706)) (node (node (lf 2886000675) (lf 1080983764853276758) (lf 2886000675) (lf 2886000675)) (lf 62127843418185) (lf 3309861) (lf 7527172396562072010796)) (node (node (lf 12953460909) (lf 972885280778911752) (lf 12953460909) (lf 12953460909)) (lf 1794253) (lf 1117015860944044039) (lf 9371999930721760002100))) (node (node (node (lf 13221601413) (lf 8043735284817523802176) (lf 13221601413) (lf 13221601413)) (node (lf 1597507) (lf 936830093333495828) (lf 1597507) (lf 1597507)) (lf 66528037642341) (lf 125357211287616)) (node (node (lf 954862087049461892) (lf 8043735291414593568844) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 57729796874249) (lf 999903583229689918) (lf 57729796874249) (lf 57729796874249)) (lf 16712122552) (lf 131957099724906)) (node (node (lf 15436406946) (lf 8634112174264247173210) (lf 15436406946) (lf 15436406946)) (lf 1728595) (lf 3178821) (lf 8634058105779951190060)) (node (node (lf 12550840499) (lf 666609713080860684) (lf 12550840499) (lf 12550840499)) (lf 105785658228184424395685918) (lf 125354795368476) (lf 1053952271081603126))) (node (node (node (lf 614411) (lf 9150611986836148224064) (lf 614411) (lf 614411)) (node (lf 42336097181763) (lf 7674728324857902694426) (lf 42336097181763) (lf 42336097181763)) (lf 17114685671) (lf 139651399532616)) (node (node (lf 119859250954395) (lf 9371954907919625748556) (lf 119859250954395) (lf 119859250954395)) (node (lf 58829979607107) (lf 118760007335998) (lf 58829979607107) (lf 58829979607107)) (lf 3252619) (lf 7822320292945868685340)) (node (node (lf 90068884532267569981440010) (lf 9150666049822886068324) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 14564368595) (lf 3285391) (lf 7379535397975390371892)) (node (node (lf 34638307680279) (lf 7674539165976971395084) (lf 34638307680279) (lf 34638307680279)) (lf 123710025179297) (lf 139649520484396) (lf 1117009263874179126))) (node (node (node (lf 1319049) (lf 8265096218100487585864) (lf 1319049) (lf 1319049)) (node (lf 125908377215173) (lf 7305793446681575456800) (lf 125908377215173) (lf 125908377215173)) (lf 811091) (lf 131955623329876)) (node (node (lf 2214846487) (lf 8486484175180238897236) (lf 2214846487) (lf 2214846487)) (node (lf 42336164282380) (lf 936859780147445834) (lf 42336164282380) (lf 42336164282380)) (lf 3326223) (lf 7527082324569524437036)) (node (node (lf 11812577450) (lf 693629116385280008) (lf 11812577450) (lf 11812577450)) (lf 136354476007636) (lf 109955995058183) (lf 8265096207105371308084)) (node (node (lf 105015911276699) (lf 972881982512414732) (lf 105015911276699) (lf 105015911276699)) (lf 15772475619) (lf 12885426230) (lf 1144034160575987766)))) (node (node (node (node (lf 1597587) (lf 8043735281518988918842) (lf 1597587) (lf 1597587)) (node (lf 17047216314) (lf 891813891221798932) (lf 17047216314) (lf 17047216314)) (lf 127008828350631) (lf 125356808634426)) (node (node (lf 46731190509573) (lf 8486529204579442917448) (lf 46731190509573) (lf 46731190509573)) (node (lf 15436677319) (lf 118760006991908) (lf 15436677319) (lf 15436677319)) (lf 7986798647) (lf 128657893703776)) (node (node (lf 12013887651) (lf 1080987063388209238) (lf 12013887651) (lf 12013887651)) (lf 12396716465226540220488) (lf 3260711) (lf 8265060173910305767468)) (node (node (lf 132504104607917) (lf 972886380290555912) (lf 132504104607917) (lf 132504104607917)) (lf 1843357) (lf 1117019159478976519) (lf 1116994970222805046))) (node (node (node (lf 319495) (lf 1008911876090413120) (lf 319495) (lf 319495)) (node (lf 5033746499) (lf 14497021974) (lf 5033746499) (lf 5033746499)) (lf 1925227) (lf 136352327729216)) (node (node (lf 84023517546408279781031942) (lf 9150539935839179931724) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 119310502125705) (lf 114361558171728) (lf 119310502125705) (lf 119310502125705)) (lf 8523792478) (lf 139654083887216)) (node (node (lf 12416589961) (lf 9150639022727563657306) (lf 12416589961) (lf 12416589961)) (lf 5704933395) (lf 3227975) (lf 9150593961442522431532)) (node (node (lf 12550824083) (lf 828743704692031500) (lf 12550824083) (lf 12550824083)) (lf 139653010940122) (lf 136349911810076) (lf 112155958018102))) (node (node (node (lf 9887797121270128132100) (lf 9371999937318829768768) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 55530505183301) (lf 891800691847495712) (lf 55530505183301) (lf 55530505183301)) (lf 17047617766) (lf 123158993305676)) (node (node (lf 18143888236557) (lf 9150639015030982262860) (lf 18143888236557) (lf 18143888236557)) (node (lf 119860459299010) (lf 891820485338775620) (lf 119860459299010) (lf 119860459299010)) (lf 3178761) (lf 9150485866255372320796)) (node (node (lf 129205167022243) (lf 5460866824533992112136) (lf 129205167022243) (lf 129205167022243)) (lf 14564368533) (lf 10469212171) (lf 7527172400960118521908)) (node (node (lf 12953526453) (lf 8191075021639542636556) (lf 12953526453) (lf 12953526453)) (lf 1859683) (lf 112162266251316) (lf 125351037157430))) (node (node (node (lf 1712289) (lf 8855392028460266979400) (lf 1712289) (lf 1712289)) (node (lf 8412670172896167502018) (lf 7453376406470775062560) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 2023651) (lf 15033172054)) (node (node (lf 4228112411) (lf 9371927890719907987540) (lf 4228112411) (lf 4228112411)) (lf 13758980293) (lf 3227927) (lf 864785690750533676)) (node (node (lf 11812577420) (lf 720650714149552136) (lf 11812577420) (lf 11812577420)) (lf 1794139) (lf 5771804683) (lf 1008905279020646452)) (node (node (lf 104466155389082) (lf 882786895388655636) (lf 104466155389082) (lf 104466155389082)) (lf 1876069) (lf 704566) (lf 1117021358502264886))))))
set_option maxRecDepth 524288 in
private def p17153 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11f260dc31708cd306624f8c1787c211f207ac4a3096d009607a8024982b129425b4c1386320f22608c2650809303e1698b00981b06942374bc3812e2f0a605c1ad038d101e1f1840698130b4c2204c0787c60534169844697530c345d44c05875e0e1a601c205044d275e07180dd13ad300619d835097ff05340f6411f823e04842454bfd891604841004bfb811213fa5fcc057061e153a5fbc1f901a52fd621d843711552fce2188435085a228a5f8c33b070d2fbe1f1840897db0bb417589c297d7063c112453d8a7a0a42038c07f00e227225f4c309055a14f414a4be782d6054a5f2c425026d2f7e0168bde97c7024406c44ff807a13fa5f0c4cb08b905560c0811502d605525efc2ed02e2017c5eec52f03252f6e0fc821897b3110c101814b03f52f5e23884be97ab10cc1478af085130f8420340b983ca12ea05ac0b9002e02d213fc27f00360a225e9c4b517a311fc2064bcf88ee0d3a5e6c15d04012f2e13b840a87130ebc1c44bc980a6015c5ad4bc7891e12ba5e2c1a504692f0e1a88bc188e612ba5dfc0ad03a103a605080e8977b0fc42064bbb82ba07ea0f9c1af03e52ee60ef8b18976f12342574bb5832e08ba5d9c05300a2039e08380e697630f8c2234b5b86760e2a2a1c03f0a862d6c5a284d70016151a15dc24105760a6a5d4c23f055e2ea25d7c029056a011a5d6c185044613d42958210975700a41548ba9852614f629e8046974f11b422d4ba588be0fdc22e4045844603e40224ba3804e011a5d0c37f07752e7e1508b9d88361084245424d849a092c2454b9b8a32151a5ccc3f108152e5e1f0840881ff07ac07f80c8972b02cc05c808d03992e4e22f845d07ee113a5c8c2470509009601280df00892e3e265845e971b06bc0f64b8b84820a6a5c4c02105052e1e0da81ee89f713ec26c4b8584820a825c1c4cb07852e06271804696ff0cb42374b73864611ba2a5c54b06392d66265821c96af080c1134b5183d2088410c4247848e09142454b4996ee2d245a84b4b835a07125a3c31705e52d0619d825d069d1c5601f8b408e1f03dc5a34521861614822aec18b16e5156e1878b5689a303dc268455981ee2d2a2abc3090e2915560c38b58808f00ec02340c980a60322097c03f025d017e028805e82ab01540aa40cb80a6032a149c04105250176028805c85230104148429780820a5a14ac041052904ce01f8132817b00f405e40bb807a02ea2a9c31905e5055e02a815685b3015c16c44d58ab213522a7c55b0e1d133e2ad84ce8a6b14d42aa45398a6a153a28bc5530a2d14462ab851089a7157426945138aba14e226dc55d0a25005626d801489b3136400a44d589aa0052269c4d30029133e2678014808b00ec0224b7d83d603fc0c4821096a3022401e8b5096f7129459b4527894a12d2292c2490535042624f847c808b04240224131807e149c098852496f30614111819096ef00ec022454987ae0442299c3d7078114ae2a985328a3b14d42a4451580a205c4016805c826315642ae85150a3a14ac09681310856064a5bac49b08f90e0e1c1847c8a8f00fc09844fb8aae13ea29ec53b09bd13b6283853c80db15742a34049807601b4276855b09be01240028b4089ff01b427f80bc96e703fc0298b7286430f14190400f83b2003a5b9c08903b202fa5b8c4a108f91c5601d82ad052513de27b806c89a300ec05e41db855e00ec26841d783b6075c23e470f89da01b237fc70f0e2a083c37f4b41968204c25a6c03b16992d56271852c809700ec0254b4d804e01125a5c183001d14861e38320801f00ec5a685530a4204bc007800516952d3601d84e70a062d522a2c01500da2d34269450f8a6a1512277c4ef00d90426287810896df0d041d5838682a701540a94b6d8bda2dae33a80a10b7513d627a806c96d306bc0e34b6789322d961d984c296c706d410781ee96c306bc0f74b5f835e0712291c55b0a452d762ac851c8a1f143c271c55909c502fe01e806d09fe02fa275c55d09d514a6294819296b3015401f811716b2055428d8b538aba149229fc03f16b113c60b8819289af13c403644d180da13b427884d109ae137c29f8b5300912d6e2ac853e96b3045c0984b57847e0d9c14b4b55808a000c05d452f89d6157429544f389e601b227fc4ff0ab213c2279c4f30a0202ea26ec4dd0a5d2d4e003829289fb156c27e4b47807a009c59fc04500da2cfc26f450b8aae142a28ccb470a312d4607e80ba969f156c28c45078aba141a29dc55b0a752d362ae84ee969702ec0228b4989fa2d1e2ad84de968b13742904b4387c611025a0c52100da137427a452980da14a459fc55b09d92cf624b84c0823b123c256411b823604742454b3b89462ce60f284b6966f0dbc25a4b35892210d42554b33831a0892598c33906a12cbe24e828f06d12cb624d84c296570d041c34b29820e089a593c0930122122a592c1fd03fe06f40b14b238242058a590c36d09692c7e19c834e963b005c00f82809637269c155899e8a63156c29845018aae140258cc1b703992c5e25a84a505412c56047834c96270ae4588c24105392c3e1698384961b04640b0444585a61112585c2d307152c262128b02869312542574347868e0d240114b07895e11d40e2446b831e11aa582c1b5040a07b2581c119026d2c061d5834107092bfe18b831b11a9) (ReplayFast.packedGroup 6 0x7140b7844287db0fb45a088b5188622ba1f6c8e50f92126c1d784be86a70d241a98bc70fed0d4e1a48c4f06a609743dd8c430f6d0d4e3e587a9023a0ebc15883c880570e8c48680db03d234f43fc88d5113a253c2cc85971a6224cc4a58d37035a097424d8b0f08fa0b4c17b835302020fb41f5802b013a1366064850b09b134f61a487c30f622d043f5490d9a76243447f8bc711f9243669e8909117e345c4864d3d9a7a0d243ea8d170fb134f65e388c09a77240c1a487d09a7334cc2074d3791aa34c44998b0b129534d619d8b0a992322e4479890105a631b2621c2d31921301619d8c0492931fe44a48d311886252a699c48707ea33da698c9330676240a1a9c3531205345600e834d1a2934760de81fa824333dc09082008eab128c1dd8d1c8e9f1d543a88c0f0e9d34b669684ae9a5f0f9c2214d2d892a124c3a7478187561e023c6cd2d0f1a0eac3c14d2d87660ebc3be4cb385a632ca5a3cb47126534ae53a8acf078e2b520dec1bd037e008a118c217046134a65b7838b105a0b4c4204d2796de0e2c34282d30cb534962ff8b6f0c01348e3fa87e70f921ffc1d58b0e9a43085c5924d1f892612543ee4d1d842e133268dc7eb16161f0a68cc24305c1345e1698c229a2b06f41fa848a968f253446a889d05a62d1a689cb0105a619a2688c319062a224a5ecc3e717b22cf2687c3b318cd0e1e239820308860e1c66ec14b19b9342e0d581c4888b0b4c2228d0b0882052c101847703fe34360608b0a99df0a6c2144c23875e0e2461180c108ee11cc22384c3029633ba659c3411965342e2208471098134261d983c89a0f090c1724cdb892e336a682cb4b0ffd340e1d784c292230ebc4884cdf99be1ce2680c7f5109a08344a24cff875e150267ecccf0ff133ee1fd848a99f30ed41d7892099ef058c1004cf587ea1032679c20d044933c610e81fa91df2c044774cef840607fa676c34111dd1dce580877292531244249892899d70e7c06a820099d30cec673c339123123763e58c4311b9339623e81ad0f85338e132826310dd3386060814b0401337e0948b4b0fe9337606081fe880f04a42034cdb876612fa599c20316652d9624d820d16c933660d28b72990704a46414cd7820e179a5cbc129172d33562518cd386e212d2668c491095d2dd60d68b74999f04a45a54ccd89062ce2128c26517620bdc0b78c5e849f093c1284ccb8252317a664c18d02ed331e0e3847b06a533160cd8176990b32142084cc380de05fa660c05902fd32fe19c8cbd84ca0d3a65dc24905c131a663484cc997306b41a0847c996f1f3c10688fe996b041c34d4cb3876a0e12650c107194132c624c83b5098516ee08385ba92230ecc4884caf833605fa656c49b041a1302255c495095532ae19c891683e7030c0f94b6981422da2636cc6d088d0486090840c993706ac64d4ca9886230aa653c20d0ffd329613a8c24994709546124ca187560f2a64fc4370961327613a8412993703040fe40eb820e03aa64cc3e10856101264bc33b06a504261f081ad0211325608383cc99270ebc1d988e698b702842e049d593aa316a648c33b1845323e05085a8991b0a3c20c4c8b84c62c7a193c32708dd32260508c0a990f02840e345b5814216d2642c3df088d320e05081c8990302841aa4c7f820e0c6c1e84c7d820e039263dc33918a1283e0508107141d31e625184cc98ef041c4304c75833611ba639c19902fd31c61a8847b038d31be19c8c1c9897041c1e8442d885a30aa58dc313163530ee0438c4a80bf00b402f4995855e2652528cc3b14a130d60808c3497eb10b45fa455b8082156a144c42b05112c8e0db81fa8897112c5914c6d88ee0e2a635c25507be103a634c48303f5319e24c84be98cb129459c4c63890e10a2630c1b703f92de60b58b7898bf09945f74c5d887210cc21e895296370ab456d49d593aa2c6a62dc9d513592fee3b3887901421b6a4eacbfb13a92fce2158439086e22b2364c8a517e6227a362c6c30d9209943624c5987f6008a62bc201043d315608c8162805f00bc158840304d50efe1c883be98a705740bb408980a6022407e854498a306b423e4c4f86760d3a626c39101a9145e28b812c817b04141b380bc95b72b6c15982b515e1312e01580e101492656155899495bf07642ac405f82e2017a56dcadf15b531260a68b04988f083459e4c45892612ba61dc2a9055e2baa5fdc2af055a2bea29fc1870a7d267e4cf8997054e26b256fc2b715bd294656e82b515e5275657782b715e52656153899492e30fbc20649678316003a23ac47514a203844ed447581c603744ea436988f611d41b44965822630ea4b1c0fd17f525864b0896712be037c4b2496192c2258c070897092c3038c06e8960988706b460e4c4187c2101261fc19f04692eae11c8baa987b125c25f4541841a2cb2148c4e50a820ab41488007008d30ee0c18714970312142448122863b0c742a6cb810a990d9600d8021068e0d9261cc4cb08c130de12182de986b0e04065425184a2122a619c44904a20b823f2c493092a1f92338c5e90b6e02843384c3181860e1a617c05b01d530b625184b4985712442554c2985420b2a613c3e3080930961f7840a98470ebc1c2427987ce1102138c27104f2008a610c20d044d00de01b806497372e6c0234c1f87520f3260ec49f07ce)) (q (ReplayFast.packedGroup 6 0xbcc1d1839911e90bce1698b010d01096617b82590bda174c667860884b30bdc12c802b05e6111419f825f09f62fbc09483990b9d13ee1cc85e4888b00ac12c82f707120bcc1d1839910e90bce222833f062a097c17944d987522d5c63c4445888a0b4c580864685e70b4c179438985ee09641c444458e2e1ea4667875e871300ac1cc83890d1e19845a0864c87131114349865d07121792222c33b197a0cfa1a2c2d3176233842c44259868a096417b802b185a0dbc1cc87750e4a23d466787ce868b096417b802b07321a4c1a2865d0d1e0e2662f81290b9d0d163c3877d197e1db212cc2f700560d14616836f0cea19641698259160217344758ccf0f990d1619f8345189e09943544345867e0cec6278b0f04ca0eac340433f8cc2177c2e58ccf0bf50bde0f180f4840333dc100801d00420d3408f42c584ca313a015c399005504860db82c48057048401583a30bc209b42f24121836e048407881d0858b2f0c0e8426187561a1a0f0c1b703c20732076c0c104063182043c0ab03a100ae1cc81c3005613ec59d80870746070c01584fb05ee0b141a280c101da098447c40ed818203b45b78c05125503b64a080ed127a245418c8d08858b021c1d181c3005613ec17b833f071234cc59c81e50172120c67b8201081e0464162814687130e94060844509b20b4c1c4855089b323fc47383b3167230f425288f6888b030469a84450b0e246a222cd0f0d310cfe19f81c3005613ec22280ed81da07945e2444581820e8c0e1802b09f60e9404382f70af6136422285370f9d136663284d88af734d4688857b1a1234d42bd85879672120c2528bd9122515ee2bd8896810f0e8c0e1802b09f60bdc59d83a5010e238445e87c7119e126c0d6833b08fa0f7c206453799260b42043c3a5068a03044b885870a6e234c66680868a6f0cec29b88dc8b0f230429b88b689f70e6401584fb074a0bdc2c3858b0c66197434a85cf0632063c1e482250b270ea41018c788b170e942c586630d0a1adc2c7c3ab1825161e2c384fb07460bdc19f80c10b16115469281ad0cda19f463786908b1b0dd4616458b867e03041d28b6f0cb616261698b0b08ee11022c3c69305ee0cfc0608b6f0d0913ee1cc84fa8afb2d2c3f4453798460ebc60282d3187a22ea27dc971074a13ec17b83a3067e030429b8551127623fc3fb891b07ce127c63d455196de232469a88f08a6f14dc2a8857d035a32b44248c6f107915f63f78cdb0fb515ee12e8b1f123515e624184b68aa323dc41b8cb7167914de6118c05075e0b4c41585410f7913ee17b83a3067e030427d894116de24aa27dc4fb180a212c3f88b65122913ee47c883919fe1f5226cc8c111fe241c26ac2d304f10fb610e81fc8763063c234435384aa0d3a17bc3a507460e6419f80c106a60ec41f681ad038a104c12a82f7189e1a3217bc72711e63244169816f05ed0fb63e88d1b06761faa1d8c8b904da232a1a9c90104da24c21a2cccd02410d0e0108d14867f34cc20642d1893612fa015c39900560b441f6878a85a30e8c01582d10ef20e943b8878f06761e543c08b0e85a30e94015823b05a20d243a7426d88260954627425985a61dca11dcc450efd00ae1d2802b074608ec49f88fd0fea339c0d6834f183a09546128938847709b419d8c4f06a20274051833f0476096439182d316021cba12cc33b04aa0d0c06d81e9068a307427d8b0b04b22c3c02983b101921424612859f09a90d1619d8d22868706b469c8d0d0f9108ee12a83a3047634da19fc26d0676313c12a87ff035a103c1ef83ef08fa127c4ad426d8746240c48488bf05a623ba015c02b02030d2425784930fb5021e5ec88cc80570e940158101010d09ae267853704d5040619d82a30692313c12a8351013a028c080823b06762c2c2578c251251040612a83ff0e06040411dc0c11a7104062bd857d16b608ec1358537099e049458340878746021c080826d05a62c041a487cc84db0d243ea426196de23b2080c3a306a5021e1d182a301b60ffc0f4858d0b161c9c48088b905a61f440d68495038e07140938125010e11dc1a18345088e133c0b7853704da0bda043cb0f08fa2c2c08083eb010e1362015c3a500560e8c13087710ed21de45a0878a84c300ac1d28261067e0fb61a48750867f0b445a083490e910b461a4874a84c300ac1d1825786921d32015c3a501b60e8c015825704c212f41f68579112a1fd449f85930b2a1ce4468825d062a0d3c1aa8b1f07a20f24179833d067e028c07d82d1077213542a8457981b615e419d81e906a2313c04e80a304ba09643dc85890b0e1c644578b0f16160ec4064850909ab13540928b4a8af30cec46f87c9035a313c60e825509f7309446d43ed87da13ec1a487af04ba15de5e0834e89f70fb419d81e9189e0d24133825d04b215e42bb87b70e020d445858b0f013a0ec40648509160e049426a43ed87da0d243e043ed8692313c3d48255166a30943e242619a7a235444e894b1292097422a8b4684af0e8c69d83ed0fae23f444089090b1e1ca42c888bf035a0c5416982f305ea098412b81c7038a04940b78c6d010e13ec61d43ed86a60fb41a487ce8a17095420943ed86921f543d582d3062a2cd41798ca30fa50d4e1a487bc80570e8c486802b06a60fb444a87f5127e1ce4468825d062a06b41a782f908ee) (ReplayFast.packedGroup 6 0x2ad2385c20516c11c1e0618b6e8a7b0aa4574422f831a08ba098c183026113ce01e84f28a3f03e45d64291856600a402340118a3e13945bb80050a8d000e14882ad0a02134400880030a791c160cd81488e0300e458e80b28dfb01f411746fb94a2267a37cc481090602521f9c3f304e6102a140c28108251ade28384e08d53108c2454685840e17d22cdcbbd12e21182140c59b050119d65de802a8cc711440b3457b8af6218a2cec16b0449166e1f9840c8b33166455489f302de2a6a2ccc59902d605c44f6459993ca05b454a458b841a081c37e4589833e05fa2c3ccf912320ecc499457d86ce258a2bdc823040a200a1e5c207044d033e0678ce711f90b4616883ca8aa3081c3cc44c585560adc4c0447b881a121c1f983f503a2029e0538022837706e40dd80228797202410787a687170814314438387961a341da867e867f1a6416ac3ab0d150b4610682070f3d023e10381ec811b0234047848a8417123c1054259862a09745724257873e00aa128c42f12b908ee19d8caa82430994090420b8932126c3f341e1894a334a093c2630872309a090c26310e1033e19d8cec8057033c015812507460482076c3f918b1033e1d180cf01da00ac0938959128e24144aa8399098a24d2093c0ed03c21cfc0938cfd0f1d049e5dc80ed024e033c4a78851195a1fe2093cbb901da175407680cf024e0e6410588030ffe1fd41f18c2307061f9a105c6b90732094463080c10476095c106820a84af301442642518732080c105423b928a16641d288e484171b0424d84c3075e1a5a093c0ed0cf1033e0678121005604961a48c450fbd033e09080ed0056251c48281251a420304067893516de2492092c02b01da08ec3c9874312aa0e6449a833b04a2215c2ce859b0ffa06b45a58c1d038e049c0928953013a11544ab8beb0412082c59280c105aa2d6a128c85704061ff45f581ad12ae307422a8952847700ac07681b7124a074404b8b308243048412882d104ae08ec622872d199e1f7211dc12104a20b4411d825781da252c490878f0ff20ce41f185d284a307841288b0702520d24622870684a3048469681e183c204841cc80ed04a2337c12b8c4f07c61004682425799be0cec12b8b4b0ba604a43974257874a348a128c6fb0f161e542cc83a50ee1078609080ed03c2095c583812906921c120f0c7290ef204a45a587d682430e6409080ed03c20e94128894b12661cfc2cc88d484a3347c25741e1873204840db890111d223cc1a083a5067e22e2090c39901da0e940f0812104031a5c162866683c30e640768679040203041a481e0840306dc5db820083c31f3c5b787cc81db0784076802b0d3507860f080ed0d3d07861cc80ed04b21d541d281e10afa0e2c23d872d118a0b4c12883a311d111ee1f1849906820ed45878ce50edd0e2e1f18785121e1fac24c81ad07460e2c23e41e183c209621c5c33911e50cfe169838a84b303b423d825907320f8c2bd857d0aa21ccc396833f0e151546076839908f60e941f182590af615f42c381290aa22d2c3e18cb30fb9161e3c28753067e1dfa2bec57d0e810e2e1c58ce1176115f63fd8ccf0f2115ee4298845107e1d6c3d28499197115463c28ccf0fd511ee0db857a868b23141da88d6867f0ed42a0425987320f8c076825901820e1c0fb83a507460d1417b833f0aa204a45a581c508f6346a2a8c7850b121dba29bc36f18590e1e1dd8c78867f0cfc37c42d185a21dda1a2c8f3068a22e212cc3a309460e641f180ed040206ac0db825905a20714094833f8e661c2c396833b0ba50b463938ccf0fa109663c287530efe1ddc19d8b7081db00ac076839904b21abc29b8911097d03b607685510afa0e641d182d1070e1a141d7833f04062dbc0608b24870f1fc4667873685a30f8c16883a5070e345c61183830e3a333c3df4387870e1cac4738ccb11850e1e24c83b30b0d0b461c382d10e56245c0948c650512244a168c3b305a115f62a8825907320e942c586bb1a2615f4398458b8b161cea2e9c1ad16e1167e09482888aa303b412c859f0aa20e643c683a50bda174c61e8c650f11174e1f18d1718460e0c3b5459f84b215442f9459785a62ec22c3c1e5034a08bc10184c28aa30784076433f96ce2cb43f142d185a21542076c02b04b20e641d280ed067e1a3c357859f0cc10cfe42a8859105e345c42340ed80560e9412c839901da165c2c3833f0b3e174c3a28c0f0e61174e2e9879702522d2c40045d385a62c043c1857d825215f21c1c49916ce2dbc2e983828b0f161c33186751a2e1c4a33acd170eba21040948b6716de080c0608d0b03f9198e1d78831105a0f8c24c8341098634a423e85d38406326a2c5c12916961fda076c3a504b2162c07685968b330b4c12840ed8b3203b42cfc3af1a2e150430440ed875e196c24c83411a4e03b426145998cd21aec607868a8b2f162c12c83990d320f2c2a086008b17162c1d2862d058a0e8c317458b873218ca2c3c8351086213c607885e8af7078c0e644c5875e2f5c2bd4387875e0f8c2628387097d15ee1d784c5180a110c1018cdc8aa3319c3ed45378932126c3ef44d987c611f2222c06f02890f2e1d783b30cf90b5e5fe8cf685ab0b5416b8544871313641e5434d87c6110a12cc3a504b10bce010834c84b300ac12c86a904b20e2417b802b067e))) (q (q (ReplayFast.packedGroup 6 0xa0e09d807b009e26f44e484650556194a11cc041003a001c09b89cf08ae10541a589c500d6007c00b85050a02143c27284e305560a4c14a8239139a270c1e183c113960e5c4b8828289c7272403d895f055e012a1a5c0070413007c104419d986a271a020c007003a06740b389bb030226f41a58041136d0d2e0d3845a833b001c00f8017003a06f40ce82bf826e068620e86a8833b007c00b81bd03d2001c042801d0696024c4d882e71366271c09b8415084a27140fe84ed17062732003c085003e005c00e89b90316060c0c389c1137a26ec3f189c900fa01e44da895f033a07a40de81f91366001c0b181a1136e2f8422e845b004e273426483c7057e0d2c17389c7169a1adc61a42bf882a01ac2458b9d138a273c1568ba9063a271c1748c32800f26e40c589c1000e156c4e640079372061c4dd844d138e10fc0c589c1033a07e44d981e9030626f403c895f00d6021400f8381186a142428684e30a3a0b64003823f138a0a6c1518046833b26e40c189bd031627040c389bb003a05840ce8218846f10542128557138900be15f802f082a0a7a017c1830226151c28d85130a4a0aec14d89c7138608dc01789ce8e1f273c14d82490482270c03d89c9060a0bc415886428a530afc4e5411f823e059a270c96713810af615e89ca8643272c15d89c4852b0d9c14a42fb827226f20c8c9bd0233257c4e08223030a26dc013819102d205ac4dd811916122c0c0b189c5082a11345d489c6827304e44df4209884a0a82001c209082a2c0c4dd89b7030226f400189b084132ea40c9c027136d062618c810b041208920aac13d137d010602a8425138a01044e7815512be01ec03b8079139226d44de830908ca06040b587dd0a51055608a8425138a273c20a8027055e011c5d484df09c2139c4e385230312136c26e89bd030205ac0aa812d032610fc3cb84650486272417d82e0831302044e48189061210944e2418980fa26d404089c9004e105402a8321138a0ab45f4804709ca14443878067031227044d88367139a132c5ac83c104420f14085470f8e1e26c2190c0811392009c4e782b7008e105426f8b4f0642135e21289b8864304540c38546800702044e487ff00f2257c04089c900fa26d43fc89b9000627144008136800701f44da807912be03dc01d808113920ab400183671746273427484e30a72135c4e08b8f0996118c19083c09003008415047ff860e0c244e3872f13891fe602a80f7030e1c3c4b3830b137e27044e687f784562d620a9c18102d606445a881528fcf14ec5848b03138a105414a82af139d156e265855b0785135e02a818909ad04ce0348309060e0c2c4e289c7139a1cbc03e813313791f8e0c1808113791f7e26583d507811f7607b89b0882f105c4e747d5937a04fc4df47d1882e151a3e7c2ad00ee257a388c44d071e0b8a386c9c305f634622aac16b0aa9146618482ff80f62722005c00100162e6a099c415084a26e44e7818300fe272403b895f056e0bfc4e381330a490bfe02b8307009104ce4e7807712be10944dc84150e1a27044d882ff03b2270c0998519175d1c3603b84cb0a660bfc167400f801e26c237fc3091392132c619832b1749162e37f858b0e1a0814388438b8d0a0e2c32046858d0a183a2bdc2d10af51e963d2820f100d1e763ce867a8b8717342d080a10b8515365f68a2a85e30bc451982ef13910bc617882eb138d0c7e2a682eb063d1a1634285f68f3b316c2f94207840e08343ce4551841a15423e5c39506e91f1e15682a513350e361588aee85ff0bfc1c68c368f8b06940a447c38fca12ba3e0c2b7056a28aa3dfc16f02da284a3dec1e318291ede1578ada8f5b0f64237474b820e08a223ac4750e951e9e0a28971026d1e7e2418c628f2f26dc20189c28f2b083c261455b87260f02276c55b09da30d20e0c021003e07023c9c3410ba51e462538cfa8f1f0574629878d80e605f204cc1b30132071a3c3c6a30632199a3c2c5d90bfa02842d2478388f207123c0c19b16e51dfe0c185468efb194c21b864c8ef317c409486ac8eef10ac3564775866211ba1c1c5e30b620284335433f87060cfc35247738936083c2604231842e08c237ec1e5176908c637e82308ee305dc5998b228edf081458282250ed7052c664475b92e21a6c22a86a10ed61d6c351476d87c631423b5c76b03c6179c30189710d36115c34f83e30cfe174c1a083390d1a0e54337476b8ed625c434d84550d421d6e21b875a8ed703d4351476980322e223aec339069e0954207475b8956180a3aac43319190a0e143836b050506460c88b4c87cb0e4c1cf80d483f705740ff81fb090e0244626844e802705c400980070a3613ac26d805f025a0f9412d84048ea72cf43604133831604ca2a1c4170a851d4612f84048e9f1d3c07080dd13b11d3e4e980e3149d1d2e3a589c48e9b280c06f8a088e97282c06f8a048e8b047c0b0474394021d0651d836714611cfe1bf80d483232d540c8473b85722e2a39bc49509261eb2399c05b0ba91bbe36e84390ddd1cc62f385e3076617ca397c2490541150e2a18293001a1cb600987148e570ecc394c631020e16c2393c6410d4a041c2e0414180de050218fc307063d1c8e0f185798af20732117c4c1040608ba38ec19718a51c6603f82328e2f2c0c0a1402f85d600ba389caa503b2) (ReplayFast.packedGroup 6 0x144429c89cf056e1fdc5ed89cd13660f1c2908b4903120c72004c00100fa26f40c289c1030226ec0c189b900d626c400b895f000e271400684df0fce0d9c4e580491399001e00081811376060c58489b880030004003813300e1001e0008017001e020c00489c7136a002c4e28011000e1492004c9b1002e0c3c0044011936e005c4af800f137a2d3426f84e70a46137400889bb16f201144e040118002002c58489c4801f000403489b1002e257c04089c90616003c4e689b9137e1fdc270400f8016271400b895f084a003a005c9b1002e0c2418889c900e2002600589cc800b06dc0e84001936200ec017803b0022137c29189b101fa26cc0008029001226f400b895f000a011c4dd8045136d011e5fb810d17b5011608a815280770004014801712be00ec0c98b3e8053001402a805700a626ec4e389b303f20e3c06c4011936203dc4da800d80e2005c4af82910096270c3e78320801326c403e89b501ee02044e4801712be00ec2a78b3f09be00a402589c3055a0c82000c9b1002e257c4e0810300220bec00b895f032626c44e08103002e257c01d8b3f136e063400b8145138200044da807100aa26ec581801712be00345a684df0a7608da000c01712be014c4d98057138e002400089b1020600141118045169a036c26f84e501a6313429884fd0a2207a44e684d102160ecc109402f81ee26d200bc7d505fe02ec4d88183139e01dc4da80f7002e271418482ab0a85005e4e5802f136d003e4e582bb0526270c3978029138e273c09c89bd08ca0c7a003c9cf0572270c4af803b13721f8c00b89c7175e137c00389c1001e01fc4da400f81f2003a003c07f065e26d402180071399010e07d8bf8802f26e412489cf0572270c4af8baf09be2d3c1928cbb089a26ec29f8415054100464b389b8801702044da895f137a002c4dc80110232273a008c4cb07820f544e5400b80d201ac56f89c116b2088400383c50666042c5c78511082a0042003c4cb0781001600f8005138a002c4d980910126001c188830d061227344e389c907220b9c16f84490916131c19483be800f26c44e58047139a001c07b8103136a01244e04007802e01b44dc8005138a105c03689b9000e010a036c00b1366024c048801d057d01262658532808f011c00bc00b1366007c00e805500ae26ec00b89c6808f26c40828005138a0d9c003808509fd005e226816701a20b9a005c005138a26c401e800700a603f400589b90092005c20a8047139a0d9c18884f70a1e08e2023c0471382012400b800b01821be400289c500da0c344e386ff085101b602389c1099626c407e8053007a001c04284ef0a0e087c0f480cb06fe0f0a023c049137a002c4dc89b103b2011a024c00b137226c407e8053000a271400380850102272418489bf0afa13cc4e681d90fee270200bc9b101fa001c029803d017a13dc29a84ef16a6002c4dc8049137e07644e080c1003e005c2ad89cd017e26ec036800b1372045c00289c513620d9c07e8007003e12f41dc83b706fe0e044e382e705be10fc0ab81e9043208b44da83c705fa272205fc005138a26c4024800b137207644e0855b139a0d9c07e800700a600f405e84f70a6a13bc2838085003e02fc25e83b906fe0e044e3844d05cd02fe230821f089a07a40ce40bd9362002c4dc804903b227040608005138a007c00b8311061a27344e384cb18721134036c21f037a315a024c9bd001626e400289c513620124184851900e2257c2ac89b4809326f402389c1136203f40298005138a001c04280bf06ce27344e58b8f0fbe11ba023c00b137226c407e8053000a271401e8007003a02f427784f50aba011c024806d0a560d9c4dd81e9139a272c0b3843f089a271c11f82d906fe0f0c1dd84bd07ae085411189b4817b00144e289b10612272403d807112be2b7c4da400b8016007409b400b8192272400589b101fa014c00289c5007a001c04289cf09c601ec26f84fd0a9e0c4405e84cb1399032609c89bd001610544d880fd00a600144e2803d000e0c2427a84f709ba143c4e782ab08ca0a540ca89cd04422d62005c00b139d012600289c51362014c07e8085000e02fc4e58367139a00f427a852b09de141c28f8211019226d411080db0a91011e00289c51362014c07e8085000e02fc4e58367139a00f427a852b09de141c07f81eb16fa036c28f82210a9226d2005c005138a002c18489c900e2020403d81911369002e20a89b101fa014c00289c5000e26fc09e81db12bd001602384d7025e257c0238415000a26c400f81d9001627044df80f701fa26d44d9822d17b626ec29f8b4f09be0a0a021c715022626da005c12f12be010c0238415000e007c14d82a300160122097c0bb008e010c4d88077136a03dc20a89bf027e26f44db896500a626cc210841b164d02ee0aa89b88087010c4af804f0e1d010e0218005136202ec4e4830b0266273410489b903b227044df87f7010502ee00f82bd0535011e00f82a0800b007c14d8005041226e2002c52912be02ec28084e50a062d141518007008e001409740bb9362007c05d80fd136602440498b9e817726c404280ba85270adc4e7428380960a8c14d42398e5a0a5a020c41f084e122a003c9b1008200740038137139e114422b834b138a021411c8283017b02f44e683c113960f5c1ea81390105)) (q (ReplayFast.packedGroup 6 0x10e45888710242010c44e40c5988a0e4c44a80c710e102664458c9f1111000e00183930b1a000c1cb806d11023114439406d80da03141a78473095e0262062c12104ca3114433409f831e1d2a04dc14d088502664388cbf111501b64528c45110d010e18c8ae4800701b42518b390006010c43a880d104a0e941114043808601b40a7810d013e031422a8099104e045c36c4099867602643ac86d5035e030c0f785931861026619d80d30136030c08c80c30f621d24083809881371b2c36e809b0da1034e3b38bfb18161eca062c6d30eae02846058798813f0bdc036409b835e3062036c00300da21d4406839d10ee0e9436b870710e501b6036889506921eba036c003008603140a7810d03da054436d87b3092a06d42c2858306760ba46008c4f08fa027c04d823d01a601b2062c0c51035054619d8453085a11543da88a9036a125426c414f874a000a086c39d000503161a487988087031459d80c50006010c43a880d104a0bdc3b0810d074a1b5a086c0c30e161eaa021c0c50006010c30982f70c9a04343b181af190e0542086c3a50676313c2018b5f031204343a44043818a000c30981f9074a010c3b18b690db1010e32981f9074a0cec021810d0b55010e174814f01860cec61883a916b631e4101846708d22d840f881810eb215d4021822683f30e740fc882702a2045e44681170f5d07e619d822a821b030c6188593170d03160868003018a1df444a81f91035043e21b8652818b000c08780c5112a07e61d2839d03db1b7c44e80c317e20eac4454151874a1b620a7c3a50da1043e40d84ad0926203a086c87f10f2220421b84ad092621ca062c0c50fca12b2062cc9f0c99000e00180c510d2202c432845310de0cec22a886d0f5206d460e40c58006031443a887908a6043443e40c58006031416281ec818f043445740c5911e114c45084d500db115444f40038c861924036810d00da000c43e8ce3189d01b6001810f10f2228444782d30676228c2c2858316162c3c06180c5018e0ea413c86db113e01b41cf844102a2053c44c83eb0aa60eb41338544821f205c4098811021b0b4c5a140038006115c087822d0006128c0fc810d16722092086c1f9021a043c060821283f3115c108410f88ae043c405400388ae000a0f6ccbf1105000e0018209000607b400181f9041e085211bcc1108e212b210ac265188222aa107c265058a085200ec01d05e5043e409810f1019043622b820f021a202c116c86510d20cec435886d07c208ac3af81af08fa1274433422b83c6074c04b8350821b083c108887f10f221ec406822b021a2092115c42b10ea08ac014887684570e7c111c6d70186084e08c87aa842319341328211189e224a108c64d04ca0854162864c821f09941088818821b07940d18235021e04341d3420f88ae000c104800303da000c13f81f904ca296410782151125083e1118265041e030c64c8212844722c461588aa842b326444842138dba0e7c19a889b06322ba2108cc991029083e1328b1f101d08264388c2b10d907e645288a31952227a0f6c881185621ea0f5caed15c6076e1c08a588243220409088a483b3041c325406d80da080c0f684790885029e05580a6837b0f9c3aa419d87460dda0cac2050b3a2c120c9c713147d06461cf8376831709dc209417982f22902070c0e1135614f457840fb8e8a113a070cb1b01f6268206fc47f1795037606e80e101be283206ec00101ba27720c4c6cb0d9e10e43664187854e0e320c2caeb15e60a9457d4043878e010a02ac055151103fe24980fe82fb099417c417995aa0d9c564417582ba05ea021c3070086152a0b3c5bd014217ba0adc7bf0001048e0ad812282bf0d041d58b2e82af125c681415580b205e202fc05f0a5e13c20a9c275173104e62a8881c8267030c5b1412f833611bc03a817e825719b405085e4823f19e42df80a10be104661028b86822f041c60140f781ee1a7a085c6a10c7a041c2de4105929a31dc37a41038906122408f40ff892a123c3f440fd8b0e251207dc2ab0f8d02260cf8176807b00f404440f9872633aa02ecbdd00b903de2dd863a80cf0cec62780670709036e13d841281b30c6c23340d387c20fa413540d183521dd2065c3b30f2903261678b85059902fe21783e10ea102f60cb817681330284072403f873a09fa009c113007e05c401680510a36004c27584db09a6145404c812a8177016c0ba40b782be048a058c03906c22c7405b409387c23042048c439086e22d2042c24d0535020e00c801d016501c62dc8673014217aa036c4a7099901ae10c84cc80d30814107882880cf0bac1e4405593c20bbc53e404b950e0bbc4ee404981160352023c727022229ca022c587129d000e0018c5d008a10ec21a8950808b31744ab83ff18ba094201dc02102c100be0ae817c80530c642334027833e11ba00bc1990289004600f801b0161001e00389f513ce05ac4f7400f875e247a006c42b08cd002e2c384be80131a141c5820d041e1842003c007155605bc54e400782e205b454b40038d922fd45f988b08003002c4dc8139001626e400b895f0012000403589bd0106060400389bb138a273c5818003082a271c5d5844d0e19002e4df8001030e26ec0c589c10fc627240c189bd1362005c4af8009136a01ac033822b136e009c5a684e509d2) (q (ReplayFast.packedGroup 6 0x5da119c23304a2241207dc3fd0a4a092c07d425184ba098c46c423384be098c45f414784161302023c283008e0944119804d018e0c340a38137065e1094164431d834e11ba188c4990936125c3f0430f8ea61aca186c283039a0944243840f03462c6410d8111061a002454f8ac314ea2b5c20181f4861b120c173c4b706ed0b7612982dd06410a0e1cd830e846f08dc14140479632011c0d1821b00122ad2168c29b0df50afe561898b056a2b5a023c579008e0de211bc43d08761aaa023c39b008d06d6111830c808f068c11181cd090606dc0da84b9008d06d61ba81b5039a120c1a3870503a60b4411b839509720e8419a82be85a306d40e981cd036e0d1c0d1821b06c20b9c1688395077a0cfc0048ad1158a0acc4c642d1868e0a860408148836b2c640da81a3044612ec023c21b156a0b4402341b586ea2c640da41cf8d4631f431f41b58346073c25d82a10446189c30681b50639073e1af8311039d0c7611180090baa189c5ff86b88623120c25b837a846f121c11b841083b3076431542e78c8e18ac2fc864b16ca195a150c1a3063a07340e981b7068e0c445ca8251006a05fc1ba82a10012086c04082e713150c460e681b7072a120c0d1832509720c421a3c06f065301e40bf432586be074a034c06915690afe1bd81f907420afa188c21b06f60024188432181aa0fb218fc2110c710c760d181d3039a2c642448483090e086c1878b9504a200c45cc80fb096e02641be852500122b0c4c582a915910c461de833f15a90c3e0d18b19072a086c00483bd067e2ada186c6b90d2e189c3568667180e1752185cce906a10c1e34486790d5a32fc33342ff91fa302445f42fd8416130a17dc689166219e216dc2db089d03f65b386ae808b161c02280fd075624ba179c3ab11910bc652382a514950bbe58889d485cf2b3c1598ac285b30e044d24043866a09fc021429785e215345144025935a2a3c4fd802514b902461d183748087077c04883350085077e14b81df05620acc4d641df934e0ad457d41a383be068a162c6530c860c6432541a3858a068c11ac07704690b160d18148857f0ef415c833f15f10ae615c86a1062e197a107c20f187d0a0e14186bc857b1a2434b83b50d810aee606807f17890ae618a831b0cc9096657f88e3121609644a642a18c2617e43b98656852f2bac57282b7132d00e601c808c852300e414240b3803e006c0594233972a074a070c23301c108c611882908027044c009877e852b2754149c3a106690a464c28abf055a2af2141c4390d59094612881d284eb2f3c202427384ba2c7a049c42b012506ee13981ba84d7323c317416782ce19da043c08708f5099e66b85a2828305dc0bf8b03028107d62db8cb50c6d02462548090820707d40814131822604c20dec49d0379094601c8b9480c301846394247848e08be01c8286822f098c12f865881db129c0768116845708bc2344223896204961a482230862181c1158349024a0fbc20782550aee31143e6415982b20d1a115c22b0316049611184370249088e11187c2835f1abc302820d0c6d05660ac81ae849b0b341678299050d088e111823d895e124411e4249839a074c05581ba847f0e5419f40c78372031a11cc46f00fe08d2099c075026508ae11c822b19a2193a10accc503362c0c10a423d892612543f0423984560d2421a8606846f09cc0dc802284671edc4ca899105622672118c4c513060abc55c422d816a0002115c9710272000c21e843b04463114491422388aa04e210accc30289023604680b28427069c3ba42118b72041c34e420f80fe009a099c03700de0b3a08ec19b18a5045e1a3848a821b0e541de4023815e02a40114017809e005a065c08b0165026608b8099113a000c45a881b0f72126c065888a8133045c00188b510361ee41cf86df02660432048c77d023a000c3dd84ab0006229c04888b280d3026403487a0827303fc2574069813201a44024099827208142a887ba800704642518b3900060e5404c41c1820e30ba04cc20f0382046425180990006114c590802b0c560844325420f8132070408c84a300060e6c1d182f7033630b4237835700ea0e1c0bd81f509160f7c107862b042308242d5420f911a22143d887930ec9070610781190c9a184c17b81c10bb9083e04c8003023207bc1d1819b08de0c4c2d5862b1896192a04cc003041e07e410880990c96079411886130c8e1c1c1ca86488423000c0f781f8841f083c61681f8841f18ac00181f906da02643258209820e0e220fcc64d03f2194c21b8654813302642d541f98caa1cdc25641f1877613320f7c4a3164107b61d583cc83832d7c09485c8835f04d45c04189884a05120a7c14700f2050a04cc3a3000501b60e080848007000c03680990243079411840998c8a000c0368099042e0694119810f80fe11ba063c08303a1026632a864d0132031c1d28121016a0df40878a3901a7034c2d5412180062ee403640c781320df4063864d021e08dc321406d8c8a18ac090858d029e01b41cb8121074a045c44e86df194222520a7c117111504861ce8121029e1934321826501a60d520a8ca27145a0d9c4ff414f873e16aa090c2f70233195408bcc450c8d04361c9889481a702842ee40c584ca190a04cc64d01320e743268c45018a22c40908c9908ae22b2063c33504fe) (ReplayFast.packedGroup 6 0x13c1258b03002d013e001833506f62bfc57d40438f1e2ef41cd8043009d00c600581e300d2023407781cb014e026406380b3045e114c67b808b019600c40b180f906ee30a412480028133068c07780970446078c04c40ef800a029e11181e3011a01a40d1800b014e0e4c04940a788a606d2046c069082602341b182130e010236206848703a101a60f1822300d20234183404f809e2182046c069011a020c0f18223014e068c5de86bd0baa183431f86670d661a2433c86b90b7e063c1f38339183a016c09b822503ae07544e8408d83c6088c034830703c6088c0d18bbd000a0232034c1a303c6088c034809701330e6c31f85d50cce16fc0e086a280d30e6c04c81a303c6088c05380690d7a078c11180ab8eee1aca034c11100d2238c3a386f5020a016c4f040a780e601bc0328145003204da04cc41303760742049c63f0d4616fc0268b28811b189c2ea860d0c7e312435c40698c7e17543c3846a809f215c42d8833012620ea026c627040a1832024c2b90589011e0ad8a10808b115411e40438c4e01063b7860c8017068c02381e30016010201cc13b040e1e9201ac85d0de631f44a5400b8016068c07d4023809233da005c047036e008c0f18223001600d40cd839f073200140bf80ef03fa011410182fd0d8100d6005803904ad002e01181a3036e002c0cd800502fe00d403481590342111201dc34d01ed002e005802312e200e40db804703c6068c01d8cf10296010c1d0839b044601341ca8223008a1b0410582230d82130c0fc80990b2e3402026c9470ffa256442b8b651249010e00281b7018e33dc06581a70099002e01181b70016066c0bf800500de00d40a28423034210740ac808c8017068c0db8cf10072058c063839b034606dc01c803b19e2058c010844b008e031c677848d0446078c36083950446002a01cc4510047011c0f182230d82010c111804703c6008c01c82230d65010e0d180470446078c31f402392e2008a01ccc470c19008e0d180470086068c02381e3044600e402381b70346008c0f18cf10296088c07f404d809a051201dcc5519e1008e0d1804703c60104002804703c6008c05681910046013c023803b027e03ca01dc03b0046013c02381cb0246029c14c80ab027202b412682cb048a068411b404f809e011c0f18023015a0642027c1390046011c0e5803b009e04d403d80ab015a051c1438243004205845c94147858e0a640568b9d07322c5209ac0ab015a093411b813517ca0b2c0a38286809f008c02381cb007606140538299009e04f41658147848a0682027c03b004602ac09c80ad028e013c11b4147809e093209cc3a5004700ec02781a3008e078c0118041827200e62bd81468047011c0e5803b0082061401c826f004506161fb81d28073010412a8047012e0fdc0f18039091a12bc1aa8678816f0cdc0c3404180820e4c02381cb03460942020c04703960fdc01d81e3034601040408145026a2f94165837701520d6416e802280830fdc16482cf05320ddc1ac8023008202da01dc1a3007603ee023804383c6088c0ce403b80860e7c0d1804703c6010c0c9813f027a00ec22e40998f9220cc10688e4807701bc0bf803b000a0744241879f07ee03ec677403b806201dc0e5807b0482026401d836107ba0e541e1409981320e6c1bc80b305360612120c3ed0736032a0c9c043073e064a091c3f7026a048a0fccca710b9064e021839b0325074e09a80b68327064c0e9830304fd074e0d181d30436011c0f1824103f1064e02381e303f2064c01f804283a7001402381e303f202cc0e9824986f20b42120c00906f20afa11bc0810289064e1bc81de81ff1ae41a686ac81e31ab4131867880d3032c1f64043808e078c0d18043027e03fc1d180f10132086c037837d046e01a45518ab113f605fc0b8858a81ff068c02381e3008603c40888099043601ec1bd83c101fe15ec69586a281ff086c11b80ff04922b5a078c1b7000a00c41f680f1011603541ca80ca8087011c0f1837b0346011c0f18193008e078c1bd8043008e078c1d082530ed20964120829503f10966011800484a70cd40ef81f88087011c0f181a300860df40c9c1930131010e02381e306fa010c1d280050166074c16881f884a301241f6423384b208cc57240c58c8a03143264249895e15ea01dcb91007609fa0e9c0b3052106ee13e81ba80770a1423f803a80d30df456b4047808e0e7c034419d861e1834360820d0c7d053e09b814e828f051c36041938436002411b8ad680d32c64034418786a219e20a1c3e1083101a6023824900d200845f2814e807700ec16d406980d20e9402340698af201a209dc82110a608143fd406980d207340dc828303363314331871681e703cc0bf406984a2068c023819d0436061c03482530586095403783a303a6050c04b813b0446064c12f4253808e061c0e68489090e094c12442518346011c0ce82a100d30e8c2cd806904fe0942141c19d0506013c150414383460b340a18b0d0b310b3610d858b159a2b3c4fb82ed0b950a8615082cc8507068c023819d07460cd4034818504fe2ef422e425f86aa1f5a0cec19d008d061e0e680470492090c0c3825f009e0b2a12fc0470492061c12181a300d209460c2807b0df501a610d8068830f120c02383a305cd06160c2818715ca0aac56e424b8f1a))))) (q (q (q (ReplayFast.packedGroup 6 0xf9c04d861304ae04e41c440ab88c602ac21f897108b502a62fc80a901db046421f8b3903ca319425182bb08b102ae08c80030c9a195c0aa80ab03ca3194076864f0ca6125c215822a8157000c05541558c9a001400685c902522d2c2fc404f8ce20a8c02740b3816605520c7c0a10a16331a0c2c35d04fd056e51b82b3145d000600380010ce210e40b3415982b21bbc3754159885e10cc3764155950a29f4154897e829b0e8c374413b8276088c1b7814d0d720dac34486a31a1e114c360414d86de088c1b586890d460e840a3c395087e1a5c0058b008277088c1b7836b0d461af434483950d2e0eac60983a10ccd049e306800518160032079c0050019011e35c81850016031c4f5400d805200346968b3b0be100a6006802902b6011c2f8818f0961011e022800d0bb600a46168371074a011a022c045073a00a2022c5dd001a00a40ad83a5032100a600681470bd234b42f88b3b0bb601142f7802901e610e40938b7b0bb9011600681470bd234b42f8813b0089051e0aa800d028e17bc22a85eb029a30ac2f84155829a04942f8414d801a051c2f78187008b114c0224147801a118c69685f10946051c01a8b2112e2177419a80490bc60a7c5ea85ea828f177c69685f1028e003407a81e5029a176a0a3c00d185a128c1b68cd30bc2177413985e282871294590400d832617cc0d085df028617a469685f102aa00320a1c143028e064c2f781a10bbe306c2ee4147833a051c5e88cd2828706742f981930bde05642ee840d08fe334c0a141a18be60e740a14193832617ca0cecd2d0be1064e0c38142808b051c2f685e7008a177c0c985e5181e178a0c9c399008e2cec2ed41438bce343c2f1400d8bde179c18c83ff001a17ac0c98c650286176a0c9c5e3093212f439884c282ab17a42ef85e3073632fc2f0413b96760552014cd2d0be22cec014839d02a900a669685f1094612d40c985e7005204ea0c9cd2d0be2176c0c885dd06de05320c8c5e70b4631fc2ed415582aa17ac2ed81ef024f049c22a85ee82ab06442ee8cd502a9064605f85de82ab10b42f84047808e179a073c15501cd0566219843902b1063e21e8431086e17742f58ca50bd1034e0698071051e0e0a005c00b0d71061e0d3833308dd061633387330b7d05d6039814482c3047c116415d856225aa0adc5ef008b056c02285f082b7057419384a31672056a0aec0450be20e740d2815b8bce176c1d28046828708342ec41278442178422b81430bda049c2ee41438bb62dec0f081430bc505662f489710bd505362f1814d188a17c20a6c5e30286051e2f185e71a1e17ca0a1c5e70712178413384fb0bce313c1d58b0107920bac09dc3a50bbd04e60ec85aa826b118c22f40eb894a0de204cc10704520264075408b8116331a091c2250ed62e3208dc217033e009c230807502e9041617781de81a7034c32240ff834e2dfa07dc1a716e502562428487012903e607c80fb05e2293207dc2a70556291207cca4b14920ac4521400d8bd200342f740f799ea04da079c5e90bd610ac2f7404784ce0e22000c001008d03be1bf83bc81db079410740e58936077206fc02b02c9037600281e681970a7437d40b381660a9c15a897a80db01b414d40c78baa053431340c583ee2f8a05bc7290cfd02ce53b82af12f102be2178006815b093c16f40ab8cae17e4054ccad0c5502364b0808d055a11d2053c7790ba9024e3c386bc8087010c23a82a5011b037452980dd13ae281a008c01106c9022e12a8b98810f05bc553408387a20f243958726800300040ad8171142d01a6217808680c706ac5dd8b3318a5013e08b80c4806b037c59b403182ba07ec634402f80e601d42374023825616ca00ec0e10592000a00bc01d0235002e34b82d30ccd001600582f7000a0e6401840058016008c22a800b000a00c4011839507260ddc0278035005e25c40db81cd0446020c0348063002d020e0118223005e002c0028031094e0e540db8097016e122a01ac02312e20e5401a4069872e01a2027c1a30446001401883950726020c04b802f036e013c67b80c1039e029a027c02308ae002a018c005012e088c018804e80c704f420f82ca806b00bc0db8023094e01841234031804600bc0db800b000a02bc05480ed06b61e42002c005005f008c3de802f074a088c333802f074619e4011839919d20d3c65e8255184a1ab2017c1a30446024c1ce802300160e4c111802f07361ab422b86b907c6080417f402f92e2008e391802f042a00c4046839707420e940db80350046001201ac00b08a600be04681b7044600bc5df80050732025c027402f8446068c31f802f015a00c41ce81a3011a001404b81b704461dc40a580ab044e080c0fe80c1006a039469786f0805f00bc1d28030805f02340db8031011602b40178bcd000a018c06540ad80620e740d182230baa16fc31f86bd013e1a8a055c2111a5e03da046c031074a0232053c6e516621b9a04cc18d198102360d1803104460e74049408b874200c2027c30b0cf100c6018804f0399021e14781428097012c53c406984fe000c1b983350465013e0dc814e8047020c01140438e9e1d34000403183c600c402180ad04460c1c01880430396021a021c1e3044600c40e884870746103418340318062085422d8031042a002c0f1822303462ef435e80430156) (ReplayFast.packedGroup 6 0x32fc1d2865c80b7001400684a3000a016c08b8601040a2fac09185ce80b70d0c02d80970046104c13880cd012a103202dc66d18162cc43ed40318a6e026a013c16d02e22a4a00dc8f503d2088c47e81e518ca23dc2cf87250dfa03d410f400b809a1a8c04580270d72032c002800b023e0bea005c01b004e0e941cc800a8037006c0a580270d722ec469780988037006c02080bd0c7d006e02680270d72001400685d50036016c063816f0061016e01386b9000a19e402d80a7088e11dc1f386b306a6309202dc005001a05540138005001a0134018c02b023e072200dc01b074a006c018802707320b8a018c027009a006c06f86670d7200ac063803106260bd2018c04d008218fc5568c0d0125006e2ea8027000a047c05a816100b600c4032807300360b8450a816b143500c6002811f00c60c040188413014d016e00281610baa016c031830102e6009c35c8005190a029a031c005016a047c0268a15014e32741be8a3480b7001405a811f004e019400c801b02c60b8450c404d87360e7c2df8005001a19e4644860c806300140e4800c804f009c5de86ac804f010431f8005001a0ffc02686c1004e183402d80e5042e00c40538b4a80b7183401385bf0d120014006805b191219e202dc39b072a1a8c3838696804f013436080270d7a0e8c33c83a50cce099422b8c990d6501660028ccf00190136306804d0ee602aa026c00507fe010431f804d0e3a029a013c005001a009c2ea8bbd00b5009e020863f08a2067c02c8005001a009c5af80e502361c6202ccbbd008218fc002800d0d5a029c0cf8c530b12022405580590296018c33c83a3072a16fc0f9869680c7010431f80630cce009c189817c80c70e84002800d008218fc66c808f0cf2018c64083a50b7d018e12a8b9901e101360028b4b001901060af869700821ae402686ad07c6001400686890682174c306404d809a1af4002800d0442061c35180630cce0e942df811101b619e405a8c9d06fa283a04cc1470d590136045804d0d5a010435c815f00162d0a045c127000a022a026c005014a01341d285bf011602641ce86a281170e94045404d80821ae40af800b009902962ea80630cce25c464e86b3011e10cc1d8406380821ae40af869705a6013613c814680830104072804d00c62ef435980050d7a1ab4144878f014d018e22b86c1195a1832026c4510099016e07486ac809b1acc02080e5023a114c0268bbd00a21754002800d0cce057c110856b0d5a029c05f8b97038a072432a825b04ca09a40d981b1099e19e427c813b073602941d18133057a0ef4351805b020e04444ef4041800a00345de8b5f0082029a026c06301560e94026815f0d2e16fc061800516c20032045c3a1023d018e1d28063074219e2031c5bf000a003404586ad190617540318c868117001400680a10115057e1ca867907261a8c1108005001a0ddc1cc85bf022202d4507414792e21aca074c12916961832065c1470d11015e065808e80a721c444a88af181e2272028c053095e0142029c051092612542bf40518322015c028805301d215c42b98b010add03a60c0856100a62ecc2b44053873600140c8815f0abd0146079818100a601440ce8197072a03a42c04197833a2ecc0cb419d8322157a0cbc3930ad1064e1c982e2830306040c983931792159a0c9c181032602e41b6856283270604029805707260e6c2ca8b5b0b2106461cf8181830215a4029856716de15920c0c00503020e642af4181872a057e006856300a60144074415596be02aa0a1c5a10b8e041c2e841418f06102208cc31b011d03b60c0811517cd02ae076861d022e02ac31440ed81ca03b41b880b901ca03b40f08621022e18a43088c470be903b61ce808f0c2a03b40c38c1b0c49045e08c8625022e061c30e41198232023c0a086170c32322c58f861f04aa309431081bd1732188a0a0c1170736187208cc1170c3a33540724117822e169c07281190412184208ccb3b01c9045e08c862308a6186408b808f0c4a03b406c4117822e046431180e5028214dc30b4141997e187c1f8875c82330e6430d861907560d04587811681db039408c80ed0c3e00d404781430c4210cc31281870c3a18640af8140828703b44b8861e81db046407280ed0c4a10e4215808f0c4204ec63285f5185a1844656862881db0464072861902aa023c2178621028631942fa861d094203b422a86290012130a0aac0e50232186409d8c2d097618a40f28009196205061ca861a8233185c30c81190c3e0ce409cc3530825046630b8005001a17d40d68c870b4e186419c8cbd022f0e9430a40ed8766115431440e58c4e311430c40ab9a1e1862054c08f0152070c1ce839f07360e4c08b85c30b9a325c2e740a987360ffc04780a904fe066c23783d90a4e0a7c37d806f195d02a60cd8326811f17e404783490ca9023e0548653011e06940f282388153046404dc08f03ca319404d85c9032e050204dc08f18ca193c0d1800d013619442cf8bbd0c99023e31585f90152195c0478c470c9d023e3158005001a17e405486570156193466785c919e6063404d865118a610543158005001a17e40548657041a33cc0d6809b0c262d2c047855501c902ae04d8bbd0ca102a604d8651177a000a04dc119087e03b431580a90cae02ac329818708aa04bc325864f0b92)) (q (ReplayFast.packedGroup 6 0x8741e0809b0c7a083435f409b82f21a1a04bc0950c16025c03d809983ca1f1204bc39b0c06006418983a30c1e17fc2fb85a50766325204ac4630736025400d8047066a09ec3534095858230b409a409386f203ac25b408f851a023a046c2ab011d022e154808e81130ab404740878566023a03fc2b7011d01e6157808e80e70ac4047405b854e023a02bc2b5011d013e147808e808f10e4047404386fe0b8a01dc37f05c9009e021802713d205ac4f84027804e021a00cc019008d00ae059808e8033006418e4021820a023a00cc07900e6115401f8b0308a600ac09b8019004200ec22a813708da01d40278b03007e0cac198807f00f6023c02d876900ae02ca03cc07308aa11b4581817680ef31e4020407380f611b40a2405783ea0c7c0578142808f010402b803f008e0e1a038cc2d0081011e023821880af084c02084a3096a00fc3e540519852015a027c45501ed010e54989e302da2a6201fc001008100de18a808e806710bc047401d84ba023a001c3950005005e0ca8b5e800330b41e980010826000461684a316720094266820301260dc4047836d002e00141ce839f07b625c458e80b1006e0f9414f801d00660a0200ec08d0b7a16845f585a88003128c59c8c2d01260dc40008455053e0e74044846e800330b41b8836d007e0e7c616809306e2023c000806f01c20a7c2128174800330b41b68005016a03d40498371011e005c1c98003003a0a7c292829b08ae0c14010801f02c60354027805100e604fc000401d802e0014616836d016a03d425184cd01260dc4047801d01f204fc03b813d073a01e4028800108962f6c214804301160254038800c812b0a5c3a086e080a3001405a85c3052e014203cc09301ea128c266801d00ee0e746168371027e0db400280b5011e005c1c980ad00f2031400080430b861b1c362815081270f64616409192e60e044c9404f8ce2013c0b38b6d08722d0c0ed8aec802f066400b408b82b2023a044c089027e03d2044c37106da09fc03ec0e1011d005e00b817e80f311340c94017985a0dc404783d9073a01bc1cd801704fe03840c4829e802f0e4c2518971002e0512039c0730f8205744b6407382b625ba036c00500d901c6338816700e2167c2e140698b6e31042dc404d8732000a018c3930005006e219808e80170e7c04840038062002c02686990006006c347839f004a1a3434a897101b210cc348404d80160e7c3468d0f0cf900c61118696805304a40a04023862e023a005c005001600a4319822300460134018868f0b6618046568699185a0db40c7866c8063002c31986010446008c026801b00610196131808e806332b434c402380460104012803100361a3a018c6010d3200c419f854080471a540118031801618ca011c0310d1a16cc0118107195a0f2c3cd40318d1a16cc0328031001618cc0838b290406083434c80030d2a31e418d8c1e80cb16cc00587a30fd61fcc08380650fe2027c59482290e12080c0c68069029634bc3f78971069a1fb2034c1ff0182039a032c00b0f461fcc083809f0e1208a40c68c528063002c2d982230fea21344998943020e3084011cc7f0005002e080800b0cfa02e4018836d0cda00c4011808f04e60e7432e40318cfa00c434684bd077a008c1d9808f18ca0794348828f053e2aea011c0b906de0dc41518003097a0ef40028023016a079433e868d0766288a031c66f0b6a003202dc42517ca008414e4015822a005202cc0050bda2dac00285ed1816182200ac5170029014e5db84a30015005e00b813680a31c0c37b871b19121b0a023c04503ca0102022c0f50083088c0054025834e25c42098bbd17a611bc160812f030e11841ba802508de01ec20683f50f4d00960c583950742061c022845307e60a6c01282230082020403c8230804b009406e804597a212d41ae84128083014c3234025804a30340d284c90e3100961ca8045042e104c13d84531a0e061c13b8041074609f4032822102ca035c0d4846f00f62ce41bd8025024a011a022c18703e1010603e810e8077085c68e401580a2005200dc4bd0036000c22a803b085e1a4201dc4bd00361154229803b000a01043c48937080e1cd2020c4bd000601043ed849d00d1010601d80590b9d00ee25e801b18ea12f401d8041097a006c22984a308aa2e9c3d684b4807712f400182a30036115414f83a30946011425a807f06da066c229807b00ea0d740bd80b3029600ea022c4bd0061010634c800305461632018cb3b0d31006e34a80310cda006c0018031000a0104022868d02560e7c2d940458006098c663401b8036000c11082a3000a011200dc01b000600c447d826304760d3a00dc0f30c6600c41ff869900b6006c090881e80b7000c645867c8063000c34a80310d1a010621c80d8806307bc34c400380621a5434c822300b6000c031893500820e844688775000a1e2c0c6819b0e7204a405d814c8083010447e8919163e099466c88d080c7128c59c84a3166e018c33e868f0cba32fc33640638946334c319868d0712041c1d285b280b7016c324845300c611fc251840b1796033c12a834f11f9018e0208005001a1a4c59b84550cfa1a443368339093a0f9c628860080b7034459d88948063088c34c80310d2d0106020884c806300c432484a3167218cc002805b0d1e19b433e8b310046) (ReplayFast.packedGroup 6 0x4c1d1801101c2039407880e90012009400c84510742000c0c2846f01de010c04d802f00fa02140df873e802701ec03a801101d2004c00c84510012000c1d1801b0536007c040873f01b205fc592401b802203a407080f107420394009801908a200d40c2800900060e8c029802b016e036400d80c1020d006e6578b248027004407080f101d20a4a008c39b002201ec04d8011016601bc14f83a30036008400880b300de0a7c0298013004629845378a8113ba00dc02b4023802202cc037829f00a600240f4808d13b6297c536802d02e2119401b8a650262060c076805f17be29ac174871114fd004e00880b300de0a7c0298a8d150a29c453189e1006e29a42378013009e008c22f4021802202cc037829f00a6008401b8041151a2a145388a6313c229545348a3d061200b40c181130026023c01e404180de014c0208a6114de2a044ee805794ce060c08980bd0fa10106037805300e602344ed8a771506297c536802d02e20d84232803708ea01740c18a6480430044059806f053e0e8c00dc0b70082013c00d8aa113f22abc0b880208037006c01980f5004a03da010c17f02090046059829f002200841ae807c804300840598292804302cc14f8003003203bc029805700da022404a8021152101b6001801901de0e8c01280b3016e010407b806b009e00cc57a40578746006401280b30006014c02b802b008200cc07b40538746021a028c48106ae0392004c009007e014c0288002806b0e8401a405781de00ac05b806b15ea2bb404589ae80732a2c548807314f50026059805700f601fc00880a501b6002401c806d010500e601c83c5047d020e04c8ad880ff00e41e2810c80af004401c83c501b60e8c1d0835d0012015c04d846f0092020a01cc07f073600e203fc39b0cfe0e6c3528003093201ac261405581de2a4402a807e816b001c082407f80fe0d1201bc13d006d02960718036813704fc01b40878736035a03ec2c900f901fe1d782f280af01fc02b8073010e263a02bc98900ae2b4a03fcac1130e01fc56340939a1e17fa03bc03f00ed0246073813b0cdd01de5d0807680f302440494037806e026c67a814e806f01e401b80a5016317fc6878602814b32b4022c0df1a1e033201bc0450149008e01b811900460e8446240378032247c01b83a1118d029634580b1016a013c3578033014902c6002800d016204ec02280b50cf61abc307868b0672042205ac04501361ad2049c71f02321c8203cc0930162039c14f80b1018a00141cf80790216039c069803f01b22aca03cc005016203141cf80b501ce01e2085c005016203141cf80b501ce00fc03c879d0f0a083407c800c812702c406280e70125041e595806b87560ed4352405180a201aa04bc051012d0106028831e804b009402040a981520102082c051028502de02880b6820301440d7408380a2020a01cc051007103e6028826a81ef01440fa40f580a2042a004c051001103c6590804081d7078402040e996f60102073c3710081039625a804081c712cc02040e1894a010206fc0510c610376028862e81b7014410d40d980a2087206bc05102210356028862c81a3014431b40cf80a216a2066c0510c69032e028863a8193014432040c780a217da062c36d0081003e007892c8187249c1d7891c817f149c02040bd805a05c428d8b5d09b614b4096804709e102ee00086e2817300042d740b380820dbc00840018cd6000405980510c5e19bc5b285fc8167014402080010cf618bc104866e8003010400080b30fb200143bd81ad0f3a071a059c5fd00a232b431740a7862212fa052c041182a0a7c55e409b982a0102048c03700461cf2034c2610d41014602081e518ca01440d2804101ea117a028c04103ca08d40a4402f805e0144034809100ae02944ba409195c20e0452b406980fe01cc048405180a201fc039899880a326a402b8ae6805f026c0f58087014d008601082d50d4900861da80208023010400884b5094a02ca010c3af0cfd004602084bb002211bc017813f004100be020801108de12ec09f80ba8023010425a84a5074600bc01280b9073604440018c2d01de001405e801104aa0d8c04a806900a21d0c54780e30e4e0ed44fe40518c621a2c2ff80b7184100460208005096a12941d1801100f6014205ec0410e76004458b40bb808212d425280c880d72e8403540b3808230b422f40b18976010201ac041006a009419a4021808212d42528020815f04a41b481c4815b01940238274814f296c57e838115ed02964d183811351027e5458a870702294a00ec01d069d01e6512809f143a2c4450f8079011a25a403d8a20813f016c14f8a1e813726bc16c8976811302245408a8d00f225f2044c09b011202344bf409b92f601fc5424099931a01e4565409783ea011c085409580820254252835d09690256020839b04aa025c04a80990582026c04f8cad000a02e4052832306260e8c00680b9076618b42d482f9079a038c60540a5995a18d204fc09500320e6c35283a3012a026c04c82c1017200641cd83130e4e07b4001409b812a02641608019012e0e6c341868b0cfe02e4318820d02ae000a04cc095004a006404b839b062601ec04c809b0d021abc31b8b650d35026e019868300321ad434e83b307460c7c1e7409587360a4c1cd8097012a2c4c16080b9185a))) (q (q (ReplayFast.packedGroup 5 0x2c400d4023801a00a42e2401d81f6002200dc0190c1d005e07f8008802b0094004c0050012006c00a801700061a2c33d8339001a183c0d68bbd0d76321c2e083a50cd2007460e80eb0d69007619c801c802f00540118005002e000c1cf8cad0f09005e00a8005001a0e7c6388010802b000c00480050036008c013801702d215b433d800d07fe183c2098971177a06b412a86b50d76331c6978c1d0146027419e80151695005e006860f0006175c33d8017191202ac33a85c0804f008c00d8cad12e217fc30183b3014d008e00d800901922ef40658045073a037c0188cb301a9006e00d83a500360e7c00480230d5e000c33d866904ca2c7c3454023804232b405840218006037406880d504ca2c7c06f401b8022002400d80cf003f169465685c080370014009c00d014231c2004c003000a0034004801118e202842d88339002616b400d81390ce1006e65f80108027000c0038009002200140068c71014216c419c8785094206b400986710eda016422b8c170b71004e00181ad002202840a98ca516d630742dc400f8006004406f80f9166100260268003000a0034004800f018e0e9407c8c0a801f000c002800d001200fc007860318160e94031400f800e002400785ff074a32842d2400f801e0e94008c0030171003e002800d181602841d28061000600342d08ccf193a19c2004c03f0012000c33b80690d42019c33240098012003c0018005007e0034337833b0eb61a74301849f035a11f46358c4e801f000c004800f04da19aa007c00300120d042c781390cb10026002800d0006002401f800f002219ac2c7865880230cec6278cbd0cb617ec2508b4b08023142007c0030cde0cec65e865e801300fc34d86810b1e1982003c00300e200fc1ba40038742006c009801101c2039407480f100a60144001835d184a00ac004807d00de0ca4007848b07f20fec1fb803b02c600b400385cb00f2012a003c01101d201f40378053004e001c02d808d14f1003e00880370f3d002600183a3002203840288009004201bc194801f0e7e003c03b84570046040c16b40238746000c010801f0e7e004407080e501d2006c037832900461494015835d184a004c0788053005a012404f402d8746004407080f101d2025c05a400f8022038407280e900420e8c00d806f0652000c011852505160d74612801301e2014c0078039016e03dc07980af0209003e00880e101ca0d746128003074603c4074805300d602dc00780c3008e015200fc01101d2007c14d402b81360082011c01101c203c45d04021802203a400980e101ca0d7403e852500060e8c078829b003e2e8439f802e8037) (ReplayFast.packedGroup 3 0x7e0088607003e32b4007401f80221ad2001c0030cf50076001866a8037000c3e940138006241a000c0030026003400d800100ca320200dc0090032007c00740138b6e000c00980ba801f006c007800c80370e9401040118006006c004801900220374656867a80230074008803300ca09d2008c003003a0f8400d80090032003401180250cf600445ba834100990096004802306720f845ba83390032333c1a785d704ca1e04334402380321a2c65680de803b006c0048019002a1abc65680d08037006c00a86048037006c00185fc8037006c0328265003a17ea00dc009001a008c0b48c7500360cb4054401b8012)) (q (ReplayFast.packedGroup 2 0x4400c80130d36007e340810101f9004e00480190026006c35a868b0c1e114419c84a10eda1aea00dccad0125004e00080090032039c3528cad0c05003e00a800b800a003a003c005002100060028015000e0384000800b01c9001e00f80070022004c0078cad0035007e008801f0d4e006400880ad0d61) (q (ReplayFast.packedGroup 1 0x6c00c80070022000c002800d002602fc35a401b802a006400f4011802a006c0054003801200640018d0f0039003e0008015001e039c0048005001a) (ReplayFast.packedGroup 0 0x8003000a02fc0078090800b001c00080170d3a000e00480150016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17153 : (runProg 6 (evenMask 217) (s17153,get4 s17153 0) p17153).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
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
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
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
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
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
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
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
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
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
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h44 h46 h54 h58 h61 h64 h72 h76 h82 h84 h91 h107 h110 h116 h119 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u67 := (R u72 (R u71 Z319 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u75 := (R (R (R (R (R Z544 u67 67) u76 76) u79 79) u91 91) u107 107)
  have u20 := (R u84 Z970 84)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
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
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s17153 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5505 u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z7051 u75 75) u116 116),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2570,(R (R (R Z4805 u12 12) u76 76) u91 91)⟩,⟨⟨(R u72 (R u71 Z370 71) 72),Z5670,(R u72 (R u71 Z370 71) 72),(R u72 (R u71 Z370 71) 72)⟩,⟨Z1760,Z7469,Z1760,Z1760⟩,(R u121 Z2956 121),(R (R (R Z4870 u12 12) u76 76) u107 107)⟩,⟨⟨(R u7 Z720 7),Z5770,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1957,Z3427,(R Z5210 u91 91)⟩,⟨⟨(R u7 Z1132 7),(R Z6841 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2310,Z4431,(R Z5388 u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5571,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1606,(R Z7132 u28 28),Z1606,Z1606⟩,(R u119 Z2656 119),(R (R Z4821 u12 12) u76 76)⟩,⟨⟨Z459,Z5694,Z459,Z459⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R Z7550 u82 82) u116 116),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,(R u57 Z3034 57),(R (R Z4886 u12 12) u76 76)⟩,⟨⟨(R u65 Z856 65),(R Z5800 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z2055 u8 8),Z3505,Z5265⟩,⟨⟨(R u72 Z1224 72),(R Z6867 u116 116),(R u72 Z1224 72),(R u72 Z1224 72)⟩,(R u126 (R u110 Z2391 110) 126),(R (R Z4734 u12 12) u76 76),(R Z5431 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5621 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z1689 65),(R (R Z7261 u44 44) u75 75),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R (R Z2740 u54 54) u55 55) u61 61) u181 181),(R (R Z4837 u12 12) u76 76)⟩,⟨⟨Z599,Z5716,Z599,Z599⟩,⟨Z1855,Z7771,Z1855,Z1855⟩,(R (R (R (R Z3233 u55 55) u61 61) u64 64) u191 191),(R (R Z4903 u12 12) u76 76)⟩,⟨⟨(R u84 (R Z1017 u82 82) 84),Z5834,(R u84 (R Z1017 u82 82) 84),(R u84 (R Z1017 u82 82) 84)⟩,(R u57 Z2095 57),Z3647,Z5297⟩,⟨⟨(R Z1282 u91 91),Z6892,(R Z1282 u91 91),(R Z1282 u91 91)⟩,(R (R (R Z2452 u79 79) u103 103) u107 107),(R (R Z4750 u12 12) u76 76),(R Z5456 u91 91)⟩⟩,⟨⟨⟨(R u72 Z289 72),Z5650,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1725,(R Z7406 u82 82),Z1725,Z1725⟩,(R u119 (R (R Z2877 u87 87) u103 103) 119),(R (R Z4853 u12 12) u76 76)⟩,⟨⟨Z657,Z5749,Z657,Z657⟩,⟨(R (R Z1920 u69 69) u103 103),Z7803,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,Z3352,(R Z5003 u107 107)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),Z6715,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,Z2177,(R (R Z3999 u12 12) u76 76),Z5353⟩,⟨⟨Z1433,(R Z6944 u116 116),Z1433,Z1433⟩,(R u57 Z2509 57),(R (R Z4789 u12 12) u76 76),(R (R Z5476 u91 91) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5519,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1558,Z7074,Z1558,Z1558⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z4809 u12 12) u76 76) u91 91)⟩,⟨⟨(R u1 Z398 1),(R Z5677 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1764,(R Z7477 u116 116),Z1764,Z1764⟩,(R u121 Z2963 121),(R (R (R Z4874 u12 12) u76 76) u107 107)⟩,⟨⟨(R (R Z779 u8 8) u12 12),Z5784,(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,(R u7 Z1984 7),Z3445,(R Z5214 u91 91)⟩,⟨⟨(R u7 Z1143 7),Z6851,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z4507,Z5392⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5597,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z7146,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R Z2663 u116 116),(R (R Z4825 u12 12) u76 76)⟩,⟨⟨Z476,Z5698,Z476,Z476⟩,⟨Z1822,(R Z7639 u44 44),Z1822,Z1822⟩,Z3071,(R (R Z4890 u12 12) u76 76)⟩,⟨⟨Z882,(R Z5807 u107 107),Z882,Z882⟩,(R u72 Z2071 72),Z3545,Z5275⟩,⟨⟨(R u72 Z1228 72),Z6875,(R u72 Z1228 72),(R u72 Z1228 72)⟩,Z2401,(R (R Z4738 u12 12) u76 76),(R Z5443 u91 91)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z5627,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u65 Z1698 65),(R Z7273 u75 75),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u119 Z2757 119),(R (R Z4841 u12 12) u76 76)⟩,⟨⟨Z620,(R Z5724 u107 107),Z620,Z620⟩,⟨(R Z1867 u116 116),(R Z7778 u44 44),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u119 Z3255 119),Z4931⟩,⟨⟨(R (R u84 (R Z1022 u82 82) 84) u116 116),Z5845,(R (R u84 (R Z1022 u82 82) 84) u116 116),(R (R u84 (R Z1022 u82 82) 84) u116 116)⟩,(R u121 Z2119 121),Z3670,(R Z5315 u91 91)⟩,⟨⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6896,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R (R Z4772 u12 12) u76 76),(R Z5462 u91 91)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5655,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1731,(R Z7421 u116 116),Z1731,Z1731⟩,(R (R (R (R Z2900 u54 54) u55 55) u64 64) u184 184),(R (R Z4858 u12 12) u76 76)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5754 u107 107),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1924,(R Z7810 u116 116),Z1924,Z1924⟩,Z3359,Z5034⟩,⟨⟨Z1076,(R Z6738 u28 28),Z1076,Z1076⟩,(R (R Z2210 u44 44) u171 171),(R (R Z4023 u12 12) u76 76),Z5361⟩,⟨⟨Z1447,Z6975,Z1447,Z1447⟩,(R u57 Z2522 57),(R (R Z4793 u12 12) u76 76),(R (R Z5480 u91 91) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5524,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1574,(R Z7083 u82 82),Z1574,Z1574⟩,(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R Z4813 u12 12) u76 76)⟩,⟨⟨(R u65 Z430 65),Z5682,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1787,(R Z7486 u116 116),Z1787,Z1787⟩,(R u57 Z3020 57),(R (R Z4878 u12 12) u76 76)⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R Z5790 u107 107),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,(R u7 Z1995 7),Z3472,Z5234⟩,⟨⟨(R (R Z1203 u8 8) u20 20),Z6856,(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,Z2336,Z4583,Z5402⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5604,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z7156 u116 116),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,Z2671,(R (R (R Z4829 u12 12) u76 76) u107 107)⟩,⟨⟨(R Z487 u76 76),Z5705,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1830,(R (R Z7728 u44 44) u116 116),Z1830,Z1830⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R Z4895 u12 12) u76 76)⟩,⟨⟨(R Z940 u20 20),Z5819,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u72 Z2075 72),Z3606,(R Z5284 u107 107)⟩,⟨⟨(R u57 Z1244 57),(R Z6884 u75 75),(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2405,(R (R (R Z4742 u12 12) u76 76) u107 107),(R Z5447 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5636,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z1704 65),Z7300,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u119 Z2852 119),(R (R Z4845 u12 12) u76 76)⟩,⟨⟨Z644,Z5730,Z644,Z644⟩,⟨Z1874,Z7788,Z1874,Z1874⟩,Z3318,(R Z4954 u91 91)⟩,⟨⟨Z1041,Z5854,Z1041,Z1041⟩,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),Z3753,(R Z5319 u91 91)⟩,⟨⟨(R (R (R Z1339 u82 82) u94 94) u122 122),(R Z6904 u75 75),(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R (R Z4777 u12 12) u76 76),(R Z5466 u91 91)⟩⟩,⟨⟨⟨(R u72 (R u71 Z362 71) 72),Z5661,(R u72 (R u71 Z362 71) 72),(R u72 (R u71 Z362 71) 72)⟩,⟨Z1741,(R Z7442 u116 116),Z1741,Z1741⟩,(R u57 Z2939 57),(R (R Z4862 u12 12) u76 76)⟩,⟨⟨(R u110 Z685 110),(R Z5760 u107 107),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1937,(R Z7825 u116 116),Z1937,Z1937⟩,Z3385,Z5049⟩,⟨⟨Z1088,Z6764,Z1088,Z1088⟩,Z2285,Z4091,Z5371⟩,⟨⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6985,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,(R u121 Z2538 121),(R (R Z4797 u12 12) u76 76),(R Z5484 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5529,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u91 91),Z7112,(R (R (R Z1600 u79 79) u87 87) u91 91),(R (R (R Z1600 u79 79) u87 87) u91 91)⟩,(R (R Z2634 u55 55) u179 179),(R (R (R Z4817 u12 12) u76 76) u107 107)⟩,⟨⟨Z446,Z5687,Z446,Z446⟩,⟨Z1794,(R Z7515 u82 82),Z1794,Z1794⟩,(R u57 Z3030 57),(R (R Z4882 u12 12) u76 76)⟩,⟨⟨(R u65 Z849 65),(R Z5794 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2044,Z3498,Z5256⟩,⟨⟨(R u84 (R u72 Z1220 72) 84),Z6860,(R u84 (R u72 Z1220 72) 84),(R u84 (R u72 Z1220 72) 84)⟩,(R u126 (R u110 Z2384 110) 126),Z4667,(R Z5419 u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5613,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u1 Z1663 1),(R (R Z7168 u44 44) u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2678,(R (R Z4833 u12 12) u76 76)⟩,⟨⟨(R Z492 u76 76),Z5710,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1845,(R Z7749 u28 28),Z1845,Z1845⟩,(R (R Z3120 u122 122) u128 128),(R (R Z4899 u12 12) u76 76)⟩,⟨⟨(R u84 Z1001 84),Z5830,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u57 Z2086 57),Z3633,Z5290⟩,⟨⟨(R u121 Z1270 121),Z6888,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2427,(R (R Z4746 u12 12) u76 76),(R Z5452 u91 91)⟩⟩,⟨⟨⟨Z247,Z5642,Z247,Z247⟩,⟨Z1717,(R Z7375 u116 116),Z1717,Z1717⟩,(R u119 (R Z2872 u103 103) 119),(R (R Z4849 u12 12) u76 76)⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5741,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1897,(R Z7794 u116 116),Z1897,Z1897⟩,Z3323,Z4994⟩,⟨⟨Z1054,Z5862,Z1054,Z1054⟩,Z2166,Z3854,Z5340⟩,⟨⟨Z1358,Z6938,Z1358,Z1358⟩,(R u110 Z2491 110),(R (R (R Z4784 u12 12) u76 76) u91 91),(R Z5472 u91 91)⟩⟩,⟨⟨⟨(R u72 (R u71 Z366 71) 72),Z5666,(R u72 (R u71 Z366 71) 72),(R u72 (R u71 Z366 71) 72)⟩,⟨Z1754,Z7463,Z1754,Z1754⟩,(R u57 Z2946 57),(R (R Z4866 u12 12) u76 76)⟩,⟨⟨(R u7 Z713 7),Z5764,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z7843 u44 44),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,Z3412,Z5201⟩,⟨⟨(R (R Z1125 u82 82) u118 118),Z6785,(R (R Z1125 u82 82) u118 118),(R (R Z1125 u82 82) u118 118)⟩,(R (R Z2292 u76 76) u107 107),(R Z4323 u91 91),Z5380⟩,⟨⟨Z1487,(R Z7020 u116 116),Z1487,Z1487⟩,(R u121 Z2547 121),(R (R (R Z4801 u12 12) u76 76) u91 91),(R Z5492 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5508 u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1553,Z7060,Z1553,Z1553⟩,Z2576,(R (R (R Z4806 u12 12) u76 76) u91 91)⟩,⟨⟨(R u72 Z386 72),(R Z5672 u107 107),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1761,(R Z7470 u44 44),Z1761,Z1761⟩,(R u121 Z2957 121),(R (R (R Z4871 u12 12) u76 76) u107 107)⟩,⟨⟨(R u7 Z722 7),Z5772,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u110 Z1961 110),Z3428,(R Z5211 u91 91)⟩,⟨⟨(R u7 Z1135 7),(R Z6843 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2313,Z4489,(R Z5389 u107 107)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5586,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1614,(R Z7134 u28 28),Z1614,Z1614⟩,(R u119 Z2657 119),(R (R Z4822 u12 12) u76 76)⟩,⟨⟨Z460,Z5695,Z460,Z460⟩,⟨Z1818,(R (R (R Z7562 u44 44) u82 82) u116 116),Z1818,Z1818⟩,(R u121 Z3045 121),(R (R Z4887 u12 12) u76 76)⟩,⟨⟨(R Z859 u82 82),(R Z5804 u107 107),(R Z859 u82 82),(R Z859 u82 82)⟩,Z2068,Z3517,Z5266⟩,⟨⟨(R u84 (R u72 Z1225 72) 84),Z6869,(R u84 (R u72 Z1225 72) 84),(R u84 (R u72 Z1225 72) 84)⟩,(R u126 (R u110 Z2393 110) 126),(R (R Z4735 u12 12) u76 76),(R Z5435 u91 91)⟩⟩,⟨⟨⟨Z141,(R Z5624 u107 107),Z141,Z141⟩,⟨(R u65 Z1692 65),(R Z7265 u75 75),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R (R Z2741 u54 54) u55 55) u61 61) u181 181),(R (R Z4838 u12 12) u76 76)⟩,⟨⟨Z609,(R Z5717 u107 107),Z609,Z609⟩,⟨Z1857,(R Z7772 u44 44),Z1857,Z1857⟩,(R (R (R Z3234 u61 61) u64 64) u191 191),Z4926⟩,⟨⟨(R (R u84 (R Z1018 u82 82) 84) u116 116),Z5835,(R (R u84 (R Z1018 u82 82) 84) u116 116),(R (R u84 (R Z1018 u82 82) 84) u116 116)⟩,(R u57 Z2100 57),Z3649,Z5301⟩,⟨⟨Z1288,Z6893,Z1288,Z1288⟩,(R (R (R Z2453 u79 79) u103 103) u107 107),(R (R Z4768 u12 12) u76 76),(R Z5457 u91 91)⟩⟩,⟨⟨⟨Z292,Z5652,Z292,Z292⟩,⟨Z1726,(R (R Z7409 u82 82) u116 116),Z1726,Z1726⟩,Z2878,(R (R Z4855 u12 12) u76 76)⟩,⟨⟨Z663,Z5750,Z663,Z663⟩,⟨(R (R Z1921 u69 69) u103 103),(R Z7806 u116 116),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,Z3353,Z5015⟩,⟨⟨(R (R Z1072 u69 69) u87 87),Z6716,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,(R u110 Z2180 110),(R (R Z4011 u12 12) u76 76),Z5355⟩,⟨⟨(R u84 Z1435 84),(R Z6952 u82 82),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u57 Z2512 57),(R (R (R Z4790 u12 12) u76 76) u107 107),(R (R Z5477 u91 91) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5521,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1559,Z7075,Z1559,Z1559⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z4810 u12 12) u76 76) u91 91)⟩,⟨⟨(R u65 Z418 65),(R Z5678 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1765,Z7480,Z1765,Z1765⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R Z4875 u12 12) u76 76) u107 107)⟩,⟨⟨(R (R Z783 u8 8) u12 12),Z5786,(R (R Z783 u8 8) u12 12),(R (R Z783 u8 8) u12 12)⟩,(R u7 Z1986 7),Z3446,(R Z5215 u91 91)⟩,⟨⟨(R u7 Z1146 7),(R Z6852 u44 44),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z4561,Z5395⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5598,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1637,Z7147,Z1637,Z1637⟩,Z2667,(R (R Z4826 u12 12) u76 76)⟩,⟨⟨Z483,Z5699,Z483,Z483⟩,⟨Z1824,(R Z7641 u116 116),Z1824,Z1824⟩,(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),(R (R Z4891 u12 12) u76 76)⟩,⟨⟨(R Z885 u20 20),(R Z5813 u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,(R u72 Z2072 72),Z3546,(R Z5277 u107 107)⟩,⟨⟨Z1235,(R Z6876 u116 116),Z1235,Z1235⟩,Z2402,(R (R Z4739 u12 12) u76 76),(R Z5444 u91 91)⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z5628,(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R u65 Z1700 65),(R (R Z7276 u75 75) u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u119 Z2758 119),(R (R Z4842 u12 12) u76 76)⟩,⟨⟨Z625,Z5725,Z625,Z625⟩,⟨(R Z1868 u116 116),Z7779,(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u119 Z3257 119),Z4940⟩,⟨⟨Z1023,Z5848,Z1023,Z1023⟩,(R u121 Z2128 121),Z3689,(R Z5316 u91 91)⟩,⟨⟨Z1317,(R Z6897 u44 44),Z1317,Z1317⟩,(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R (R Z4773 u12 12) u76 76),(R Z5463 u91 91)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5657,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1735,Z7427,Z1735,Z1735⟩,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z4859 u12 12) u76 76) u107 107)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5755 u107 107),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1925,(R (R Z7813 u44 44) u116 116),Z1925,Z1925⟩,Z3373,Z5042⟩,⟨⟨Z1077,Z6740,Z1077,Z1077⟩,Z2279,(R (R Z4041 u12 12) u76 76),(R Z5364 u107 107)⟩,⟨⟨Z1461,Z6976,Z1461,Z1461⟩,(R u57 Z2524 57),(R (R Z4794 u12 12) u76 76),(R Z5481 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5526,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1577,(R Z7084 u82 82),Z1577,Z1577⟩,(R (R (R (R Z2612 u82 82) u116 116) u118 118) u122 122),(R (R Z4814 u12 12) u76 76)⟩,⟨⟨(R u65 Z431 65),Z5684,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1788,(R Z7505 u82 82),Z1788,Z1788⟩,(R u57 Z3021 57),(R (R Z4879 u12 12) u76 76)⟩,⟨⟨(R u1 Z814 1),(R Z5791 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2030,Z3489,Z5243⟩,⟨⟨(R (R Z1205 u8 8) u20 20),Z6857,(R (R Z1205 u8 8) u20 20),(R (R Z1205 u8 8) u20 20)⟩,(R u126 (R u110 Z2377 110) 126),Z4641,Z5406⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5606,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1656 u94 94) u128 128),Z7158,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z2672,(R (R Z4830 u12 12) u76 76)⟩,⟨⟨(R Z488 u76 76),Z5706,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1831,(R Z7734 u28 28),Z1831,Z1831⟩,Z3107,(R (R Z4896 u12 12) u76 76)⟩,⟨⟨(R Z942 u20 20),Z5821,(R Z942 u20 20),(R Z942 u20 20)⟩,(R u72 Z2076 72),Z3611,Z5285⟩,⟨⟨(R u57 Z1245 57),Z6885,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2407,(R (R Z4743 u12 12) u76 76),(R Z5448 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5637,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1706,Z7302,Z1706,Z1706⟩,(R u119 Z2853 119),(R (R Z4846 u12 12) u76 76)⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5731,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1879,(R Z7789 u116 116),Z1879,Z1879⟩,Z3319,Z4967⟩,⟨⟨Z1044,Z5855,Z1044,Z1044⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3756,(R Z5320 u91 91)⟩,⟨⟨(R (R (R Z1340 u82 82) u94 94) u122 122),Z6924,(R (R (R Z1340 u82 82) u94 94) u122 122),(R (R (R Z1340 u82 82) u94 94) u122 122)⟩,(R u110 Z2481 110),(R (R Z4780 u12 12) u76 76),(R Z5468 u91 91)⟩⟩,⟨⟨⟨(R u72 (R u71 Z363 71) 72),(R Z5663 u107 107),(R u72 (R u71 Z363 71) 72),(R u72 (R u71 Z363 71) 72)⟩,⟨Z1746,(R (R Z7449 u28 28) u44 44),Z1746,Z1746⟩,(R u57 Z2940 57),(R (R Z4863 u12 12) u76 76)⟩,⟨⟨(R u110 Z696 110),Z5761,(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R Z7828 u44 44) u116 116),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,Z3386,Z5052⟩,⟨⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6771,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R Z2289 u107 107),Z4095,(R Z5373 u107 107)⟩,⟨⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6988 u44 44),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R u121 Z2541 121),(R (R Z4798 u12 12) u76 76),(R Z5485 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5530,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1602 u79 79) u91 91),Z7122,(R (R Z1602 u79 79) u91 91),(R (R Z1602 u79 79) u91 91)⟩,(R u119 Z2651 119),(R (R Z4818 u12 12) u76 76)⟩,⟨⟨Z447,Z5688,Z447,Z447⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R Z7518 u44 44) u82 82),(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,(R u57 Z3031 57),(R (R Z4883 u12 12) u76 76)⟩,⟨⟨(R u65 Z851 65),(R Z5795 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2047,Z3500,Z5258⟩,⟨⟨(R u84 Z1221 84),(R Z6861 u116 116),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u126 (R u110 Z2386 110) 126),Z4685,(R Z5423 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5615,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z1666 1),(R Z7170 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2680,(R (R Z4834 u12 12) u76 76)⟩,⟨⟨(R Z514 u12 12),Z5712,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1846,(R Z7751 u28 28),Z1846,Z1846⟩,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R Z4900 u12 12) u76 76)⟩,⟨⟨(R u84 Z1002 84),Z5831,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u57 Z2089 57),Z3642,Z5291⟩,⟨⟨(R u121 Z1271 121),Z6889,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R (R Z2449 u79 79) u103 103) u107 107),(R (R Z4747 u12 12) u76 76),(R Z5453 u91 91)⟩⟩,⟨⟨⟨Z267,Z5645,Z267,Z267⟩,⟨Z1718,(R Z7390 u116 116),Z1718,Z1718⟩,(R u119 (R (R Z2874 u87 87) u103 103) 119),(R (R (R Z4850 u12 12) u76 76) u107 107)⟩,⟨⟨Z652,Z5745,Z652,Z652⟩,⟨Z1903,Z7798,Z1903,Z1903⟩,Z3325,Z4996⟩,⟨⟨Z1056,Z5864,Z1056,Z1056⟩,(R u110 Z2169 110),Z3866,Z5345⟩,⟨⟨Z1360,Z6939,Z1360,Z1360⟩,(R u110 Z2493 110),(R (R Z4786 u12 12) u76 76),(R (R Z5473 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u72 (R u71 Z367 71) 72),Z5667,(R u72 (R u71 Z367 71) 72),(R u72 (R u71 Z367 71) 72)⟩,⟨Z1755,Z7465,Z1755,Z1755⟩,(R u57 Z2947 57),(R (R Z4867 u12 12) u76 76)⟩,⟨⟨(R u7 Z714 7),Z5765,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1951,(R (R Z7844 u44 44) u116 116),Z1951,Z1951⟩,Z3417,Z5206⟩,⟨⟨(R (R Z1126 u94 94) u118 118),Z6786,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R (R Z2293 u76 76) u107 107),(R Z4325 u91 91),Z5381⟩,⟨⟨(R (R Z1495 u94 94) u125 125),(R (R Z7032 u44 44) u116 116),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u121 Z2548 121),(R (R (R Z4802 u12 12) u76 76) u91 91),(R Z5493 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5509,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1554,Z7061,Z1554,Z1554⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z4807 u12 12) u76 76) u91 91)⟩,⟨⟨Z387,(R Z5673 u107 107),Z387,Z387⟩,⟨Z1762,(R Z7472 u116 116),Z1762,Z1762⟩,(R u121 Z2961 121),(R (R (R Z4872 u12 12) u76 76) u107 107)⟩,⟨⟨(R u7 Z723 7),Z5777,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1973 u118 118),Z3430,(R Z5212 u91 91)⟩,⟨⟨(R u7 Z1137 7),(R (R Z6846 u28 28) u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z4491,Z5390⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5588,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z7135 u28 28) u116 116),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R u119 Z2658 119),(R (R Z4823 u12 12) u76 76)⟩,⟨⟨(R Z462 u12 12),Z5696,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1819,(R (R Z7593 u28 28) u44 44),Z1819,Z1819⟩,(R u121 Z3046 121),(R (R Z4888 u12 12) u76 76)⟩,⟨⟨Z869,(R Z5805 u107 107),Z869,Z869⟩,(R u72 Z2069 72),Z3519,Z5269⟩,⟨⟨(R u84 Z1226 84),(R Z6872 u116 116),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u126 (R u110 Z2394 110) 126),(R (R (R Z4736 u12 12) u76 76) u91 91),(R Z5436 u91 91)⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z5625,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R u65 Z1694 65),(R Z7267 u75 75),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R (R Z2743 u54 54) u55 55) u61 61) u181 181),(R (R Z4839 u12 12) u76 76)⟩,⟨⟨Z615,(R Z5718 u107 107),Z615,Z615⟩,⟨Z1859,Z7773,Z1859,Z1859⟩,(R (R (R (R Z3235 u55 55) u61 61) u64 64) u191 191),Z4927⟩,⟨⟨(R (R u84 (R Z1019 u82 82) 84) u116 116),Z5837,(R (R u84 (R Z1019 u82 82) 84) u116 116),(R (R u84 (R Z1019 u82 82) 84) u116 116)⟩,(R u57 Z2102 57),Z3651,Z5309⟩,⟨⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6894,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,Z2454,(R (R (R Z4769 u12 12) u76 76) u91 91),(R Z5459 u91 91)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5653,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1729,Z7416,Z1729,Z1729⟩,Z2897,(R (R Z4856 u12 12) u76 76)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5752,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R Z1922 u69 69),(R Z7808 u44 44),(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z3355,Z5019⟩,⟨⟨(R (R Z1073 u69 69) u87 87),Z6732,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,(R Z2186 u122 122),(R (R (R Z4015 u12 12) u76 76) u107 107),Z5356⟩,⟨⟨(R u84 Z1438 84),(R (R Z6955 u44 44) u82 82),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u57 Z2515 57),(R (R Z4791 u12 12) u76 76),(R (R Z5478 u91 91) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5522,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1560,Z7077,Z1560,Z1560⟩,(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122),(R (R (R Z4811 u12 12) u76 76) u91 91)⟩,⟨⟨(R u65 Z421 65),Z5680,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1768,(R Z7481 u116 116),Z1768,Z1768⟩,Z3018,(R (R Z4876 u12 12) u76 76)⟩,⟨⟨(R u72 Z798 72),Z5788,(R u72 Z798 72),(R u72 Z798 72)⟩,(R u7 Z1990 7),Z3449,(R Z5221 u91 91)⟩,⟨⟨Z1182,Z6853,Z1182,Z1182⟩,(R u110 Z2323 110),Z4563,Z5396⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5599 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1638,Z7149,Z1638,Z1638⟩,Z2668,(R (R Z4827 u12 12) u76 76)⟩,⟨⟨Z485,Z5700,Z485,Z485⟩,⟨Z1825,Z7673,Z1825,Z1825⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R Z4892 u12 12) u76 76)⟩,⟨⟨(R Z887 u20 20),(R Z5815 u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,Z2073,Z3547,(R Z5278 u107 107)⟩,⟨⟨(R u57 Z1239 57),(R (R Z6879 u44 44) u116 116),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2403,(R (R Z4740 u12 12) u76 76),(R (R Z5445 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5630,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u65 Z1701 65),(R (R Z7285 u75 75) u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u119 Z2761 119),(R (R Z4843 u12 12) u76 76)⟩,⟨⟨Z631,Z5727,Z631,Z631⟩,⟨(R Z1869 u116 116),(R Z7783 u44 44),(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R (R Z3260 u125 125) u128 128),Z4946⟩,⟨⟨Z1032,Z5850,Z1032,Z1032⟩,(R Z2131 u107 107),Z3691,(R Z5317 u91 91)⟩,⟨⟨(R (R (R Z1336 u82 82) u94 94) u122 122),Z6898,(R (R (R Z1336 u82 82) u94 94) u122 122),(R (R (R Z1336 u82 82) u94 94) u122 122)⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R Z4774 u12 12) u76 76),(R (R Z5464 u91 91) u107 107)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u8 8),Z5658,(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨Z1736,Z7437,Z1736,Z1736⟩,(R u119 Z2914 119),(R (R Z4860 u12 12) u76 76)⟩,⟨⟨(R u110 Z682 110),(R Z5757 u107 107),(R u110 Z682 110),(R u110 Z682 110)⟩,⟨Z1928,(R Z7815 u116 116),Z1928,Z1928⟩,Z3382,Z5044⟩,⟨⟨Z1079,Z6743,Z1079,Z1079⟩,Z2280,(R (R Z4045 u12 12) u76 76),Z5365⟩,⟨⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z6978 u44 44),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R u57 Z2525 57),(R (R Z4795 u12 12) u76 76),(R Z5482 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5527,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1578,(R Z7089 u82 82),Z1578,Z1578⟩,Z2613,(R (R Z4815 u12 12) u76 76)⟩,⟨⟨(R Z436 u75 75),Z5685,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1790,(R (R Z7508 u44 44) u82 82),Z1790,Z1790⟩,(R u57 Z3022 57),(R (R Z4880 u12 12) u76 76)⟩,⟨⟨(R u1 Z817 1),(R Z5792 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2041,Z3491,Z5246⟩,⟨⟨(R (R Z1207 u8 8) u20 20),Z6858,(R (R Z1207 u8 8) u20 20),(R (R Z1207 u8 8) u20 20)⟩,(R u126 (R u110 Z2380 110) 126),Z4643,Z5413⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5607,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z7159 u44 44),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,Z2674,(R (R Z4831 u12 12) u76 76)⟩,⟨⟨(R Z489 u76 76),Z5707,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1834,(R (R Z7737 u28 28) u44 44),Z1834,Z1834⟩,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R Z4897 u12 12) u76 76)⟩,⟨⟨(R u84 Z947 84),Z5826,(R u84 Z947 84),(R u84 Z947 84)⟩,(R Z2077 u103 103),Z3613,Z5287⟩,⟨⟨(R u57 Z1248 57),Z6886,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2413,(R (R Z4744 u12 12) u76 76),(R Z5449 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5639,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1712,(R Z7305 u116 116),Z1712,Z1712⟩,(R u119 Z2856 119),(R (R Z4847 u12 12) u76 76)⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5736,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1885,(R Z7791 u44 44),Z1885,Z1885⟩,Z3321,Z4979⟩,⟨⟨Z1046,Z5858,Z1046,Z1046⟩,(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),Z3757,(R Z5323 u91 91)⟩,⟨⟨Z1352,Z6925,Z1352,Z1352⟩,Z2485,(R (R Z4782 u12 12) u76 76),(R Z5469 u91 91)⟩⟩,⟨⟨⟨(R u72 (R u71 Z364 71) 72),Z5664,(R u72 (R u71 Z364 71) 72),(R u72 (R u71 Z364 71) 72)⟩,⟨Z1750,(R Z7457 u44 44),Z1750,Z1750⟩,(R u57 Z2941 57),(R (R Z4864 u12 12) u76 76)⟩,⟨⟨(R u7 Z707 7),Z5762,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z7830 u116 116),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,Z3388,Z5054⟩,⟨⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6774,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,(R (R Z2290 u76 76) u107 107),Z4265,Z5374⟩,⟨⟨Z1484,(R Z6990 u116 116),Z1484,Z1484⟩,(R u121 Z2542 121),(R (R (R Z4799 u12 12) u76 76) u91 91),(R Z5486 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5531,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u91 91),(R Z7129 u28 28),(R (R (R Z1604 u79 79) u87 87) u91 91),(R (R (R Z1604 u79 79) u87 87) u91 91)⟩,(R u119 Z2652 119),(R (R Z4819 u12 12) u76 76)⟩,⟨⟨Z450,Z5691,Z450,Z450⟩,⟨(R (R Z1814 u67 67) u103 103),(R (R Z7520 u82 82) u116 116),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,(R u57 Z3032 57),(R (R Z4884 u12 12) u76 76)⟩,⟨⟨(R u65 Z853 65),(R Z5796 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z2052 u8 8),Z3501,(R Z5259 u107 107)⟩,⟨⟨(R u72 Z1222 72),Z6864,(R u72 Z1222 72),(R u72 Z1222 72)⟩,(R u126 (R u110 Z2388 110) 126),Z4687,(R Z5424 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5617 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z1669 1),(R (R Z7200 u75 75) u116 116),(R u1 Z1669 1),(R u1 Z1669 1)⟩,Z2683,(R (R Z4835 u12 12) u76 76)⟩,⟨⟨(R Z515 u12 12),Z5713,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1849,(R (R Z7752 u28 28) u116 116),Z1849,Z1849⟩,Z3211,(R (R Z4901 u12 12) u76 76)⟩,⟨⟨(R u84 Z1004 84),Z5832,(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u57 Z2091 57),Z3644,Z5295⟩,⟨⟨(R u121 Z1279 121),Z6890,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2450 u79 79) u107 107),(R (R Z4748 u12 12) u76 76),(R Z5454 u91 91)⟩⟩,⟨⟨⟨(R Z268 u8 8),Z5648,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1723,(R (R Z7393 u44 44) u116 116),Z1723,Z1723⟩,(R u119 (R (R Z2875 u87 87) u103 103) 119),(R (R Z4851 u12 12) u76 76)⟩,⟨⟨Z653,Z5746,Z653,Z653⟩,⟨Z1914,(R Z7799 u44 44),Z1914,Z1914⟩,Z3326,Z4997⟩,⟨⟨Z1058,Z5866,Z1058,Z1058⟩,(R u110 Z2173 110),Z3868,Z5348⟩,⟨⟨(R (R Z1363 u28 28) u155 155),Z6941,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,(R Z2505 u128 128),(R (R Z4787 u12 12) u76 76),(R (R Z5474 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u72 (R u71 Z368 71) 72),Z5668,(R u72 (R u71 Z368 71) 72),(R u72 (R u71 Z368 71) 72)⟩,⟨Z1758,(R Z7466 u116 116),Z1758,Z1758⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R Z4868 u12 12) u76 76) u107 107)⟩,⟨⟨(R u7 Z716 7),Z5766,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u110 Z1952 110),(R Z7846 u116 116),(R u110 Z1952 110),(R u110 Z1952 110)⟩,Z3422,(R Z5208 u91 91)⟩,⟨⟨(R (R (R Z1127 u82 82) u94 94) u118 118),Z6788,(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,(R Z2294 u76 76),(R Z4327 u91 91),(R Z5382 u107 107)⟩,⟨⟨(R (R Z1496 u94 94) u125 125),(R Z7034 u116 116),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u121 Z2550 121),(R (R (R Z4803 u12 12) u76 76) u91 91),(R Z5497 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5514,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1557,Z7063,Z1557,Z1557⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z4808 u12 12) u76 76) u91 91)⟩,⟨⟨(R u1 Z392 1),(R Z5674 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1763,Z7474,Z1763,Z1763⟩,(R u121 Z2962 121),(R (R (R Z4873 u12 12) u76 76) u107 107)⟩,⟨⟨Z774,Z5782,Z774,Z774⟩,(R u7 Z1981 7),Z3443,(R (R Z5213 u91 91) u107 107)⟩,⟨⟨(R u7 Z1141 7),Z6848,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z4505,Z5391⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5590,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z7145,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,Z2659,(R (R Z4824 u12 12) u76 76)⟩,⟨⟨Z472,Z5697,Z472,Z472⟩,⟨Z1821,Z7636,Z1821,Z1821⟩,(R u121 Z3055 121),(R (R Z4889 u12 12) u76 76)⟩,⟨⟨Z881,(R Z5806 u107 107),Z881,Z881⟩,Z2070,Z3521,Z5270⟩,⟨⟨(R u84 (R u72 Z1227 72) 84),(R Z6874 u44 44),(R u84 (R u72 Z1227 72) 84),(R u84 (R u72 Z1227 72) 84)⟩,(R u110 Z2396 110),(R (R Z4737 u12 12) u76 76),(R Z5441 u91 91)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z5626,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u65 Z1695 65),(R (R Z7270 u75 75) u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z4840 u12 12) u76 76) u107 107)⟩,⟨⟨Z618,(R Z5722 u107 107),Z618,Z618⟩,⟨(R Z1865 u116 116),(R Z7774 u116 116),(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R u119 Z3254 119),(R Z4928 u107 107)⟩,⟨⟨(R (R u84 (R Z1020 u82 82) 84) u116 116),Z5841,(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R u84 (R Z1020 u82 82) 84) u116 116)⟩,(R u121 Z2117 121),Z3663,Z5310⟩,⟨⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6895,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,Z2463,(R (R Z4771 u12 12) u76 76),(R Z5460 u91 91)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z5654 u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1730,Z7418,Z1730,Z1730⟩,(R (R (R (R Z2899 u54 54) u55 55) u64 64) u184 184),(R (R Z4857 u12 12) u76 76)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5753 u107 107),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1923 u69 69) u103 103),Z7809,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,Z3357,(R Z5027 u107 107)⟩,⟨⟨(R (R Z1075 u69 69) u87 87),Z6733,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,Z2207,(R (R Z4019 u12 12) u76 76),Z5357⟩,⟨⟨(R (R Z1443 u76 76) u91 91),(R (R Z6957 u82 82) u116 116),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,(R u57 Z2518 57),(R (R Z4792 u12 12) u76 76),(R (R Z5479 u91 91) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5523 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1566,(R Z7078 u44 44),Z1566,Z1566⟩,(R (R (R Z2610 u82 82) u116 116) u122 122),(R (R (R Z4812 u12 12) u76 76) u91 91)⟩,⟨⟨(R u65 Z422 65),Z5681,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1773,(R (R Z7484 u44 44) u116 116),Z1773,Z1773⟩,(R u57 Z3019 57),(R (R Z4877 u12 12) u76 76)⟩,⟨⟨(R u72 Z804 72),(R Z5789 u107 107),(R u72 Z804 72),(R u72 Z804 72)⟩,(R u7 Z1992 7),Z3471,Z5222⟩,⟨⟨Z1197,(R Z6854 u116 116),Z1197,Z1197⟩,(R u110 Z2330 110),Z4581,Z5401⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5602,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z7150 u116 116),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,Z2669,(R (R Z4828 u12 12) u76 76)⟩,⟨⟨Z486,Z5703,Z486,Z486⟩,⟨Z1828,(R Z7716 u116 116),Z1828,Z1828⟩,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R Z4893 u12 12) u76 76)⟩,⟨⟨(R Z938 u20 20),(R Z5816 u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,(R u72 Z2074 72),Z3550,(R Z5283 u107 107)⟩,⟨⟨(R u57 Z1242 57),(R Z6881 u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2404,(R (R Z4741 u12 12) u76 76),(R Z5446 u91 91)⟩⟩,⟨⟨⟨(R u84 (R u72 Z186 72) 84),Z5631,(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,⟨(R u65 Z1703 65),Z7299,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4844 u12 12) u76 76)⟩,⟨⟨Z635,Z5728,Z635,Z635⟩,⟨(R Z1870 u116 116),(R Z7787 u44 44),(R Z1870 u116 116),(R Z1870 u116 116)⟩,Z3317,Z4949⟩,⟨⟨Z1038,Z5852,Z1038,Z1038⟩,(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),Z3696,(R (R Z5318 u91 91) u107 107)⟩,⟨⟨(R (R Z1337 u94 94) u122 122),(R Z6899 u116 116),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,(R (R (R Z2479 u44 44) u64 64) u176 176),(R (R Z4776 u12 12) u76 76),(R Z5465 u91 91)⟩⟩,⟨⟨⟨(R u72 (R u71 Z361 71) 72),Z5659,(R u72 (R u71 Z361 71) 72),(R u72 (R u71 Z361 71) 72)⟩,⟨Z1740,Z7439,Z1740,Z1740⟩,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R Z4861 u12 12) u76 76)⟩,⟨⟨Z683,(R Z5759 u107 107),Z683,Z683⟩,⟨Z1931,(R Z7823 u44 44),Z1931,Z1931⟩,Z3384,Z5048⟩,⟨⟨Z1082,(R Z6746 u116 116),Z1082,Z1082⟩,Z2282,(R Z4087 u107 107),Z5366⟩,⟨⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6980 u116 116),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R u121 Z2535 121),(R (R Z4796 u12 12) u76 76),(R Z5483 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5528,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1583,Z7107,Z1583,Z1583⟩,Z2623,(R (R Z4816 u12 12) u76 76)⟩,⟨⟨Z440,Z5686,Z440,Z440⟩,⟨Z1791,(R (R Z7510 u82 82) u116 116),Z1791,Z1791⟩,(R u57 Z3029 57),(R (R Z4881 u12 12) u76 76)⟩,⟨⟨(R u1 Z823 1),(R Z5793 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2042,Z3495,Z5247⟩,⟨⟨(R u84 Z1219 84),(R Z6859 u44 44),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u126 (R u110 Z2382 110) 126),Z4665,Z5414⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5609,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1659,(R Z7165 u116 116),Z1659,Z1659⟩,Z2677,(R (R Z4832 u12 12) u76 76)⟩,⟨⟨(R Z490 u76 76),Z5709,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1837,(R Z7738 u28 28),Z1837,Z1837⟩,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R Z4898 u12 12) u76 76)⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u91 91),Z5828,(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,Z2083,Z3632,Z5288⟩,⟨⟨(R u121 Z1268 121),(R Z6887 u82 82),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2426,(R (R Z4745 u12 12) u76 76),(R Z5450 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5641,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1713,Z7372,Z1713,Z1713⟩,(R u119 Z2862 119),(R (R Z4848 u12 12) u76 76)⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5737,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1888,(R (R Z7792 u44 44) u116 116),Z1888,Z1888⟩,Z3322,Z4992⟩,⟨⟨Z1049,Z5860,Z1049,Z1049⟩,(R u110 Z2163 110),Z3823,Z5328⟩,⟨⟨Z1353,Z6927,Z1353,Z1353⟩,Z2487,(R (R Z4783 u12 12) u76 76),(R Z5471 u91 91)⟩⟩,⟨⟨⟨(R u72 (R u71 Z365 71) 72),Z5665,(R u72 (R u71 Z365 71) 72),(R u72 (R u71 Z365 71) 72)⟩,⟨Z1752,Z7461,Z1752,Z1752⟩,(R u57 Z2945 57),(R (R Z4865 u12 12) u76 76)⟩,⟨⟨(R u7 Z710 7),Z5763,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z7835 u116 116),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z3390,Z5197⟩,⟨⟨(R (R (R Z1124 u82 82) u94 94) u118 118),(R Z6777 u116 116),(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,(R (R Z2291 u76 76) u107 107),(R Z4321 u91 91),Z5375⟩,⟨⟨Z1485,(R Z7005 u44 44),Z1485,Z1485⟩,(R u121 Z2544 121),(R (R (R Z4800 u12 12) u76 76) u91 91),(R Z5487 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5543,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R Z7130 u28 28),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,Z2655,(R (R Z4820 u12 12) u76 76)⟩,⟨⟨Z458,Z5693,Z458,Z458⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R Z7535 u44 44) u82 82),(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,(R u57 Z3033 57),(R (R Z4885 u12 12) u76 76)⟩,⟨⟨(R u65 Z854 65),(R Z5799 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z2053 u8 8),Z3503,Z5261⟩,⟨⟨Z1223,(R Z6865 u44 44),Z1223,Z1223⟩,(R u126 (R u110 Z2390 110) 126),Z4701,(R Z5429 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5618 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z1672 1),(R (R (R Z7253 u28 28) u44 44) u75 75),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2719,(R (R Z4836 u12 12) u76 76)⟩,⟨⟨Z519,Z5715,Z519,Z519⟩,⟨Z1853,(R (R Z7761 u28 28) u116 116),Z1853,Z1853⟩,(R (R (R (R Z3232 u55 55) u61 61) u64 64) u191 191),(R (R Z4902 u12 12) u76 76)⟩,⟨⟨(R u84 Z1013 84),Z5833,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u57 Z2093 57),Z3645,Z5296⟩,⟨⟨(R u121 Z1280 121),(R Z6891 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2451 u79 79) u103 103),(R (R Z4749 u12 12) u76 76),(R (R Z5455 u91 91) u107 107)⟩⟩,⟨⟨⟨(R Z270 u8 8),Z5649,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1724,(R Z7404 u82 82),Z1724,Z1724⟩,(R u119 (R (R Z2876 u87 87) u103 103) 119),(R (R Z4852 u12 12) u76 76)⟩,⟨⟨Z654,Z5748,Z654,Z654⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z7801 u116 116),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,Z3351,Z5000⟩,⟨⟨Z1067,Z6713,Z1067,Z1067⟩,(R u110 Z2175 110),(R (R Z3975 u12 12) u76 76),Z5352⟩,⟨⟨(R u84 Z1431 84),Z6943,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2507,(R (R Z4788 u12 12) u76 76),(R (R Z5475 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u72 (R u71 Z369 71) 72),Z5669,(R u72 (R u71 Z369 71) 72),(R u72 (R u71 Z369 71) 72)⟩,⟨Z1759,Z7468,Z1759,Z1759⟩,(R u121 Z2955 121),(R (R (R Z4869 u12 12) u76 76) u107 107)⟩,⟨⟨(R u7 Z719 7),Z5767,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u110 Z1955 110),Z3425,(R Z5209 u91 91)⟩,⟨⟨(R (R (R Z1128 u82 82) u94 94) u118 118),(R Z6791 u116 116),(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,Z2295,(R (R Z4335 u91 91) u107 107),(R Z5383 u107 107)⟩,⟨⟨(R (R Z1497 u94 94) u125 125),(R Z7045 u75 75),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2560,(R (R (R (R Z4804 u12 12) u76 76) u91 91) u107 107),(R Z5504 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17153 ok17153)
