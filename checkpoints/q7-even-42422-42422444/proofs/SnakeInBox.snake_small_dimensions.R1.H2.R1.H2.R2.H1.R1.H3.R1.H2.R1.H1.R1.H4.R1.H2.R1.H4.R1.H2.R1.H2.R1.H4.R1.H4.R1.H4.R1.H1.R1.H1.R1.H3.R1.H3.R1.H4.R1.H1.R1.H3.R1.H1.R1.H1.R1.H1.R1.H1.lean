import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s39809 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1008889888475185176) (lf 855758700152094728) (lf 155653)) (node (lf 15369281669) (lf 8486313007608072929308) (lf 936853188446388286) (lf 15369281669)) (node (lf 127008023044291) (lf 1080963973643714614) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175194321) (lf 1035945568885227606) (lf 16175194321) (lf 16175194321))) (node (node (lf 95118293082253) (lf 136348502523962) (lf 6272568601973985820684) (lf 95118293082253)) (node (lf 8707655931444491223180) (lf 1008892084881145884) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040714439) (lf 9150666024534118629430) (lf 16040714439) (lf 16040714439)) (node (lf 210015244501054) (lf 1117019159881777254) (lf 210015244501054) (lf 210015244501054))) (node (node (lf 99516071190661) (lf 702645108646051864) (lf 891813891221798932) (lf 99516071190661)) (node (lf 828761849185206420) (lf 864785693569187884) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1843401) (lf 900825483691229248) (lf 1843401) (lf 1843401)) (node (lf 3260709) (lf 1130493676758532122) (lf 3260709) (lf 3260709))) (node (node (lf 86322065875085) (lf 900803495471939608) (lf 882796790993436704) (lf 86322065875085)) (node (lf 105565935550638) (lf 963869282075623476) (lf 105565935550638) (lf 105565935550638)) (node (lf 195719848542276) (lf 963880278534307912) (lf 195719848542276) (lf 195719848542276)) (node (lf 3244369) (lf 16846274744) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1204363) (lf 963856091224653852) (lf 6494019600652427411464) (lf 1204363)) (node (lf 11879637157) (lf 864776894657544220) (lf 130856783380574) (lf 11879637157)) (node (lf 13490512069) (lf 8265042165009354391606) (lf 13490512069) (lf 13490512069)) (node (lf 2056439) (lf 1035945570495938646) (lf 2056439) (lf 2056439))) (node (node (lf 1302663) (lf 1008916277022687304) (lf 7674584201973245181964) (lf 1302663)) (node (lf 62126769446957) (lf 1026906485403975708) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353681) (lf 1008916274136809530) (lf 132506252353681) (lf 132506252353681)) (node (lf 3318163) (lf 1130511267736879112) (lf 3318163) (lf 3318163))) (node (node (lf 100615582834835) (lf 7895981166252251250712) (lf 792716001010778134) (lf 100615582834835)) (node (lf 100617327796375) (lf 1026915279751970860) (lf 100617327796375) (lf 100617327796375)) (node (lf 745549) (lf 1080969471202000960) (lf 745549) (lf 745549)) (node (lf 3309873) (lf 138001460477984) (lf 3309873) (lf 3309873))) (node (node (lf 35736342732825) (lf 963853890255241240) (lf 130855037599776) (lf 35736342732825)) (node (lf 141300197695665) (lf 8855301945472603127860) (lf 141300197695665) (lf 141300197695665)) (node (lf 13208400238163494748198) (lf 1008916276150272072) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3457381) (lf 138004682850378) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4630683653) (lf 1035922481355735084) (lf 7674701293364533772296) (lf 4630683653)) (node (lf 12416589961) (lf 8265006121918684200988) (lf 12416589961) (lf 12416589961)) (node (lf 58829979623499) (lf 963870381855916086) (lf 58829979623499) (lf 58829979623499)) (node (lf 8523800679) (lf 125352782102618) (lf 8523800679) (lf 8523800679))) (node (node (lf 1812111379) (lf 136348502523980) (lf 8191291194421656813580) (lf 1812111379)) (node (lf 16174817457) (lf 8264952087519248678956) (lf 16174817457) (lf 16174817457)) (node (lf 14430134419) (lf 117653784674362) (lf 14430134419) (lf 14430134419)) (node (lf 3260685) (lf 1130512367516958732) (lf 3260685) (lf 3260685))) (node (node (lf 1261025489527685140) (lf 819738698957897752) (lf 828755799991205910) (lf 1261025489527685140)) (node (lf 136902151184567) (lf 8412724198492798189612) (lf 136902151184567) (lf 136902151184567)) (node (lf 123710025162959) (lf 105561572720704) (lf 123710025162959) (lf 123710025162959)) (node (lf 3522875) (lf 138004682539044) (lf 3522875) (lf 3522875))) (node (node (lf 11476967587) (lf 9150611964845915668504) (lf 828755801064947750) (lf 11476967587)) (node (lf 14161584323) (lf 98963160662068) (lf 14161584323) (lf 14161584323)) (node (lf 16712081639) (lf 1080981565829988428) (lf 16712081639) (lf 16712081639)) (node (lf 3482023) (lf 6124985639985762959368) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122313) (lf 100064886997046) (lf 5682263784414951669772) (lf 1122313)) (node (lf 94569476931722) (lf 85767947386908) (lf 94569476931722) (lf 94569476931722)) (node (lf 5436448781) (lf 8486511180285328752694) (lf 5436448781) (lf 5436448781)) (node (lf 3080313) (lf 9150621011627589025888) (lf 3080313) (lf 3080313))) (node (node (lf 14161240211) (lf 1026943869403299936) (lf 855765297221861396) (lf 14161240211)) (node (lf 12282388643) (lf 900814488306401324) (lf 12282388643) (lf 12282388643)) (node (lf 14430134423) (lf 123153758814266) (lf 14430134423) (lf 14430134423)) (node (lf 3277079) (lf 1130525562193559572) (lf 3277079) (lf 3277079))) (node (node (lf 1270064574820999186) (lf 83569997725720) (lf 1071964473520586774) (lf 1270064574820999186)) (node (lf 12953559221) (lf 1080958477025542188) (lf 12953559221) (lf 12953559221)) (node (lf 140752589668560) (lf 105561572851776) (lf 140752589668560) (lf 140752589668560)) (node (lf 3342661) (lf 1130517867088445482) (lf 3342661) (lf 3342661))) (node (node (lf 55528894275589) (lf 774704903854850076) (lf 828759099868315690) (lf 55528894275589)) (node (lf 15369543875) (lf 8486511179185817124916) (lf 15369543875) (lf 15369543875)) (node (lf 1630361895557480490) (lf 125351439925324) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3408255) (lf 7010438362724686807048) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 548883) (lf 1035911486239457304) (lf 936823494652723208) (lf 548883)) (node (lf 125906229436549) (lf 7084369465202851627036) (lf 909834889216999492) (lf 125906229436549)) (node (lf 8486466157489772093574) (lf 7896071254737473241142) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16175177905) (lf 117656200626262) (lf 16175177905) (lf 16175177905))) (node (node (lf 774698310208405636) (lf 105562176585792) (lf 7305586270103599759372) (lf 774698310208405636)) (node (lf 11879702699) (lf 1080949679992815644) (lf 11879702699) (lf 11879702699)) (node (lf 62127843434573) (lf 105558217064506) (lf 62127843434573) (lf 62127843434573)) (node (lf 17248952545) (lf 1117024657439916144) (lf 17248952545) (lf 17248952545))) (node (node (lf 10537312389) (lf 702645110793535512) (lf 7674701299961603538964) (lf 10537312389)) (node (lf 34638307680279) (lf 900814488574951468) (lf 34638307680279) (lf 34638307680279)) (node (lf 1646745) (lf 8412616123096857378880) (lf 1646745) (lf 1646745)) (node (lf 3227943) (lf 138001058578458) (lf 3227943) (lf 3227943))) (node (node (lf 86321998758028) (lf 963853888912982040) (lf 101166881308704) (lf 86321998758028)) (node (lf 105015575691422) (lf 1035926877187293236) (lf 105015575691422) (lf 105015575691422)) (node (lf 195719848296484) (lf 1008916274136957000) (lf 195719848296484) (lf 195719848296484)) (node (lf 3359063) (lf 1130517868430622782) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597587) (lf 85771235967004) (lf 7231916385199915925512) (lf 1597587)) (node (lf 12416589991) (lf 85767947239452) (lf 7674737351848366751806) (lf 12416589991)) (node (lf 13490512009) (lf 8855337975369133785142) (lf 13490512009) (lf 13490512009)) (node (lf 2056419) (lf 9150666042126304673878) (lf 2056419) (lf 2056419))) (node (node (lf 1695903) (lf 1080973870792310856) (lf 7453250294686092181516) (lf 1695903)) (node (lf 167133284139057) (lf 1116978477548781596) (lf 167133284139057) (lf 167133284139057)) (node (lf 1080987069898670224) (lf 1080973869248479290) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3514795) (lf 1130525561388253192) (lf 3514795) (lf 3514795))) (node (node (lf 118209782145171) (lf 8486276976612030644248) (lf 936831191234117654) (lf 118209782145171)) (node (lf 135801968320663) (lf 963864884297777196) (lf 135801968320663) (lf 135801968320663)) (node (lf 630813) (lf 8412679173491640680512) (lf 630813) (lf 630813)) (node (lf 3424565) (lf 138003608223776) (lf 3424565) (lf 3424565))) (node (node (lf 1297071879269613592) (lf 83569997987864) (lf 130856782643232) (lf 1297071879269613592)) (node (lf 1153027620231151792) (lf 7896107282434980642868) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16040911047) (lf 1035937872572366920) (lf 16040911047) (lf 16040911047)) (node (lf 3408231) (lf 5460866824533992112136) (lf 3408231) (lf 3408231)))) (node (node (node (lf 11074084997) (lf 1116987274916986924) (lf 7674728314962298044424) (lf 11074084997)) (node (lf 828759099600830600) (lf 8855301932278463594524) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12175328519692063694914) (lf 963870382929657910) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7986798647) (lf 126452293746778) (lf 7986798647) (lf 7986798647))) (node (node (lf 3422740499) (lf 1008923973335646294) (lf 7305586274501646270484) (lf 3422740499)) (node (lf 1466419) (lf 819749694074175532) (lf 1466419) (lf 1466419)) (node (lf 14094467220) (lf 1080981565829988410) (lf 14094467220) (lf 14094467220)) (node (lf 3211535) (lf 138004682342412) (lf 3211535) (lf 3211535))) (node (node (lf 84122774184073) (lf 8412535036313332006936) (lf 7674638250666331865110) (lf 84122774184073)) (node (lf 106115288703129) (lf 1008900882987483180) (lf 106115288703129) (lf 106115288703129)) (node (lf 123160269275294) (lf 9150593972437638709312) (lf 123160269275294) (lf 123160269275294)) (node (lf 3309887) (lf 1130507971215212582) (lf 3309887) (lf 3309887))) (node (node (lf 12013854883) (lf 9150620972045170425880) (lf 882806693175001126) (lf 12013854883)) (node (lf 15235342531) (lf 963869282344288308) (lf 15235342531) (lf 15235342531)) (node (lf 1892553) (lf 125351037190220) (lf 1892553) (lf 1892553)) (node (lf 3375481) (lf 7231790284410349322248) (lf 3375481) (lf 3375481)))) (node (node (node (lf 145140366778372) (lf 1116992772206690358) (lf 6272559594774731063308) (lf 145140366778372)) (node (lf 26941055131661) (lf 85769021128732) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 1008906380545622070) (lf 6376005711) (lf 6376005711)) (node (lf 17249018041) (lf 9150666047623862812768) (lf 17249018041) (lf 17249018041))) (node (node (lf 29138736029701) (lf 123154363039840) (lf 999880487445200916) (lf 29138736029701)) (node (lf 29140480991253) (lf 1035922479140782124) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430036119) (lf 1117018059967332410) (lf 14430036119) (lf 14430036119)) (node (lf 3162395) (lf 1130493676490096662) (lf 3162395) (lf 3162395))) (node (node (lf 711654513434574986) (lf 7379562404179991855128) (lf 101165404782618) (lf 711654513434574986)) (node (lf 12685058205) (lf 7379517383576880857140) (lf 12685058205) (lf 12685058205)) (node (lf 6778806339) (lf 109957203198024) (lf 6778806339) (lf 6778806339)) (node (lf 3260743) (lf 1130507971886301232) (lf 3260743) (lf 3260743))) (node (node (lf 10773348927599370608644) (lf 8855211860285916020764) (lf 7674728333653995716650) (lf 10773348927599370608644)) (node (lf 1630279) (lf 8855473082258443518004) (lf 1630279) (lf 1630279)) (node (lf 131957302001836) (lf 126450951569484) (lf 131957302001836) (lf 131957302001836)) (node (lf 3539327) (lf 8191029983444245594120) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1138821) (lf 774704907143184412) (lf 7231862342004387381256) (lf 1138821)) (node (lf 161631833481250) (lf 819740900128636956) (lf 909835988728627270) (lf 161631833481250)) (node (lf 40136939708425) (lf 8486367065097252634678) (lf 40136939708425) (lf 40136939708425)) (node (lf 141303419117745) (lf 9150593984532266614870) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1187979) (lf 105562445267008) (lf 7010456379322219577356) (lf 1187979)) (node (lf 11745452199) (lf 1008892085552283676) (lf 11745452199) (lf 11745452199)) (node (lf 62127843418185) (lf 1026926274868150330) (lf 62127843418185) (lf 62127843418185)) (node (lf 3162371) (lf 1130488177992351752) (lf 3162371) (lf 3162371))) (node (node (lf 1237015) (lf 702645111867277336) (lf 7674737328758622568468) (lf 1237015)) (node (lf 11437512784544503578662) (lf 8412616112101741101100) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711753881) (lf 9150485886046581620800) (lf 16711753881) (lf 16711753881)) (node (lf 3195179) (lf 1130514567479771162) (lf 3195179) (lf 3195179))) (node (node (lf 103364630315148) (lf 1035911484024651800) (lf 108863999754272) (lf 103364630315148)) (node (lf 175926223028256) (lf 7379562419573154644020) (lf 175926223028256) (lf 175926223028256)) (node (lf 15906676901) (lf 1080973869248626760) (lf 15906676901) (lf 15906676901)) (node (lf 3277151) (lf 1130525565414785092) (lf 3277151) (lf 3277151)))) (node (node (node (lf 872488965) (lf 1116978478823964700) (lf 882806691161735176) (lf 872488965)) (node (lf 1515687) (lf 85769020981276) (lf 7674737355146901635140) (lf 1515687)) (node (lf 13490495625) (lf 100061598548022) (lf 13490495625) (lf 13490495625)) (node (lf 1859763) (lf 1035951066443415642) (lf 1859763) (lf 1859763))) (node (node (lf 11879456909) (lf 117656804573260) (lf 909828289194442764) (lf 11879456909)) (node (lf 16174686383) (lf 1116978477951549468) (lf 16174686383) (lf 16174686383)) (node (lf 6107619411) (lf 6040420410) (lf 6107619411) (lf 6107619411)) (node (lf 3211529) (lf 1130488178260787212) (lf 3211529) (lf 3211529))) (node (node (lf 7896026202252887867526) (lf 774702707247513624) (lf 6493992586751244533782) (lf 7896026202252887867526)) (node (lf 9076626847213796245654) (lf 963864885371519020) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701915) (lf 9150548936441364922432) (lf 69825498701915) (lf 69825498701915)) (node (lf 3408183) (lf 1130500274499485732) (lf 3408183) (lf 3408183))) (node (node (lf 1335331) (lf 8412724187497681911832) (lf 891813892295540772) (lf 1335331)) (node (lf 4765294659) (lf 8486403092794760036404) (lf 4765294659) (lf 4765294659)) (node (lf 131407143526599) (lf 9150666034429723279432) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391851) (lf 6272523563778688778248) (lf 3391851) (lf 3391851)))) (node (node (node (lf 13221601413) (lf 1026919680415924276) (lf 7674737322161552801800) (lf 13221601413)) (node (lf 58827831861283) (lf 900805693421453340) (lf 58827831861283) (lf 58827831861283)) (node (lf 113263322349706) (lf 1008906378532306998) (lf 113263322349706) (lf 113263322349706)) (node (lf 16577781975) (lf 1117024657037197402) (lf 16577781975) (lf 16577781975))) (node (node (lf 10134659219) (lf 1117010364392734806) (lf 6272586620770541846548) (lf 10134659219)) (node (lf 3557187603) (lf 7896026213243641315372) (lf 3557187603) (lf 3557187603)) (node (lf 65427317907527) (lf 7114276922) (lf 65427317907527) (lf 65427317907527)) (node (lf 3326223) (lf 1130493676355878932) (lf 3326223) (lf 3326223))) (node (node (lf 12416393367) (lf 9150404799263056248856) (lf 936849887629803542) (lf 12416393367)) (node (lf 12953526425) (lf 1026915281496997932) (lf 12953526425) (lf 12953526425)) (node (lf 6510338129) (lf 8855464081656258527296) (lf 6510338129) (lf 6510338129)) (node (lf 3440961) (lf 1130525563401519142) (lf 3440961) (lf 3440961))) (node (node (lf 8338730055520019054755) (lf 83571340296216) (lf 999900283486847014) (lf 8338730055520019054755)) (node (lf 1613893) (lf 9150548929844295155764) (lf 1613893) (lf 1613893)) (node (lf 16712081609) (lf 136347495645260) (lf 16712081609) (lf 16712081609)) (node (lf 3473785) (lf 1071938084301602824) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1269899) (lf 9328754746) (lf 7231790286609372577804) (lf 1269899)) (node (lf 97318390292645) (lf 963856088204754972) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448523) (lf 1026920779055136822) (lf 14027448523) (lf 14027448523)) (node (lf 2056381) (lf 1035953267077333092) (lf 2056381) (lf 2056381))) (node (node (lf 99516071190675) (lf 131950724382826) (lf 828753600833699860) (lf 99516071190675)) (node (lf 169328347742228) (lf 94566456180780) (lf 169328347742228) (lf 169328347742228)) (node (lf 1843415) (lf 1117019159478976570) (lf 1843415) (lf 1843415)) (node (lf 3326235) (lf 138001058545686) (lf 3326235) (lf 3326235))) (node (node (lf 1286173) (lf 8486367048604578218008) (lf 828753601236353050) (lf 1286173)) (node (lf 69823350956091) (lf 8412535051706494795828) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504023779) (lf 109958276939848) (lf 15504023779) (lf 15504023779)) (node (lf 3457353) (lf 1130517867491098672) (lf 3457353) (lf 3457353))) (node (node (lf 99517413499043) (lf 810733698726395932) (lf 999900284157935664) (lf 99517413499043)) (node (lf 56630151028807) (lf 900819985864540214) (lf 56630151028807) (lf 56630151028807)) (node (lf 131957436039342) (lf 131948912394316) (lf 131957436039342) (lf 131957436039342)) (node (lf 819738704125280280) (lf 7231817306008113594376) (lf 819738704125280280) (lf 819738704125280280))))) (node (node (node (node (lf 1138823) (lf 900805696441352220) (lf 828753600028393480) (lf 1138823)) (node (lf 12282290339) (lf 819740901202378780) (lf 936859785516154954) (lf 12282290339)) (node (lf 1477224663142154248) (lf 864791192469504054) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 811091) (lf 8855464093750886432854) (lf 811091) (lf 811091))) (node (node (lf 1695889) (lf 963880280480464968) (lf 101164465258508) (lf 1695889)) (node (lf 16040452263) (lf 8486529180390187106332) (lf 16040452263) (lf 16040452263)) (node (lf 12396716465226540220488) (lf 105561572507706) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 3227907) (lf 1130496974085505032) (lf 3227907) (lf 3227907))) (node (node (lf 1252030384833749010) (lf 6641602569237720039448) (lf 828747003898052630) (lf 1252030384833749010)) (node (lf 105015777091735) (lf 900814491930394668) (lf 105015777091735) (lf 105015777091735)) (node (lf 6107586587) (lf 1008911876090331200) (lf 6107586587) (lf 6107586587)) (node (lf 3178801) (lf 137999849668640) (lf 3178801) (lf 3178801))) (node (node (lf 12819095703) (lf 83571340050456) (lf 15973416992) (lf 12819095703)) (node (lf 106115691389105) (lf 8265006135112823734324) (lf 106115691389105) (lf 106115691389105)) (node (lf 56631493189671) (lf 8486511190180933402696) (lf 56631493189671) (lf 56631493189671)) (node (lf 3514795) (lf 1130525565549002822) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409392645) (lf 963864887317676076) (lf 999900281473581064) (lf 1409392645)) (node (lf 1450149) (lf 7379562406379015110684) (lf 8191291228506517274698) (lf 1450149)) (node (lf 14027399305) (lf 100062672289846) (lf 14027399305) (lf 14027399305)) (node (lf 8523817079) (lf 123153758814298) (lf 8523817079) (lf 8523817079))) (node (node (lf 14027202705) (lf 125353654517836) (lf 7305766414088694906892) (lf 14027202705)) (node (lf 106114751766673) (lf 7379508371979579588652) (lf 106114751766673) (lf 106114751766673)) (node (lf 1761491) (lf 7114162234) (lf 1761491) (lf 1761491)) (node (lf 3326217) (lf 1130496974353940492) (lf 3326217) (lf 3326217))) (node (node (lf 18143619768341) (lf 8412526029114077249560) (lf 7231871356900223533078) (lf 18143619768341)) (node (lf 12416639157) (lf 1026915279752085548) (lf 12416639157) (lf 12416639157)) (node (lf 69825364451415) (lf 1035933474257322048) (lf 69825364451415) (lf 69825364451415)) (node (lf 3359035) (lf 1130512369127571492) (lf 3359035) (lf 3359035))) (node (node (lf 2886000675) (lf 1008889887871205400) (lf 1071961175925178404) (lf 2886000675)) (node (lf 5570617411) (lf 98962086920244) (lf 5570617411) (lf 5570617411)) (node (lf 131407143297191) (lf 1008923970718318668) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375473) (lf 5534689829625983565832) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1122439) (lf 900819990092513334) (lf 8191291192222633558024) (lf 1122439)) (node (lf 1342130966965346338) (lf 900805694495195164) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 5167996997) (lf 1080963973643976758) (lf 5167996997) (lf 5167996997)) (node (lf 2039929) (lf 1026943867457142880) (lf 2039929) (lf 2039929))) (node (node (lf 10403111059) (lf 131950724382810) (lf 7674539170375017906196) (lf 10403111059)) (node (lf 3959840787) (lf 8855256905078282829868) (lf 3959840787) (lf 3959840787)) (node (lf 12618104422856248672278) (lf 1026943867054456890) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3277077) (lf 1130507970007253012) (lf 3277077) (lf 3277077))) (node (node (lf 828746454143238280) (lf 83567984459800) (lf 7305766419586253045782) (lf 828746454143238280)) (node (lf 1414164371814629418) (lf 1080958476085968940) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1585320401457250336) (lf 9150620994035402981440) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178821) (lf 1130507971483648042) (lf 3178821) (lf 3178821))) (node (node (lf 55528894275619) (lf 774704901707366428) (lf 7674728331454972461094) (lf 55528894275619)) (node (lf 55530236715013) (lf 98963160776756) (lf 55530236715013) (lf 55530236715013)) (node (lf 1117024664420122824) (lf 123152416637004) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3219847) (lf 6124994647185017716744) (lf 3219847) (lf 3219847)))) (node (node (node (lf 42334217805837) (lf 123154631229498) (lf 8191020978444014092300) (lf 42334217805837)) (node (lf 130304007577741) (lf 963856089278496796) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893198023) (lf 1035927978309894198) (lf 13893198023) (lf 13893198023)) (node (lf 140754267504828) (lf 1080989263351119972) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 12147925139) (lf 1117024658312331376) (lf 828759098391920660) (lf 12147925139)) (node (lf 101716973625493) (lf 864785692495446060) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101255881) (lf 8456585274) (lf 15101255881) (lf 15101255881)) (node (lf 3277089) (lf 1130517865746268182) (lf 3277089) (lf 3277089))) (node (node (lf 15944730714125) (lf 900803493458673688) (lf 936849887898239002) (lf 15944730714125)) (node (lf 1432213954964701238) (lf 819754096684089396) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 15504007331) (lf 963880277460566088) (lf 15504007331) (lf 15504007331)) (node (lf 3244363) (lf 138001998348358) (lf 3244363) (lf 3244363))) (node (node (lf 11611185285) (lf 7896017197248293535772) (lf 7674737344151785357360) (lf 11611185285)) (node (lf 12027736546106405347394) (lf 1008906378532044854) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 24696987728) (lf 131949851967564) (lf 24696987728) (lf 24696987728)) (node (lf 83571944030232) (lf 747672307484590088) (lf 83571944030232) (lf 83571944030232)))))) (node (node (node (node (node (lf 286725) (lf 1008889888743620632) (lf 882780298318970888) (lf 286725)) (node (lf 99517413499013) (lf 8855247889082935050268) (lf 999903583229689918) (lf 99517413499013)) (node (lf 7896134315035445444742) (lf 1116992771199549494) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175194289) (lf 117654858448982) (lf 16175194289) (lf 16175194289))) (node (node (lf 95118293049477) (lf 136348770959418) (lf 6493929530858903093260) (lf 95118293049477)) (node (lf 8707709976289488486540) (lf 1026906483659063324) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040845519) (lf 1080963974583681078) (lf 16040845519) (lf 16040845519)) (node (lf 17249018097) (lf 1117024657037197418) (lf 17249018097) (lf 17249018097))) (node (node (lf 10268876933) (lf 7379400274593406222360) (lf 936849887495585812) (lf 10268876933)) (node (lf 846776247694688404) (lf 8855301941074556616748) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 2040033) (lf 7896107289032050409536) (lf 2040033) (lf 2040033)) (node (lf 3309861) (lf 1130494776270176282) (lf 3309861) (lf 3309861))) (node (node (lf 103914386186389) (lf 8855337958876459368472) (lf 891803990382395424) (lf 103914386186389)) (node (lf 105565935550622) (lf 98962086772788) (lf 105565935550622) (lf 105565935550622)) (node (lf 195719848542244) (lf 8855401035659521736776) (lf 195719848542244) (lf 195719848542244)) (node (lf 3260753) (lf 1130511271360757822) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1335435) (lf 85771235835932) (lf 7231889363602151653384) (lf 1335435)) (node (lf 12416508069) (lf 900805692213379100) (lf 7305793463174249873470) (lf 12416508069)) (node (lf 14027399367) (lf 8412616117599299239990) (lf 14027399367) (lf 14027399367)) (node (lf 2023651) (lf 1080981565830152278) (lf 2023651) (lf 2023651))) (node (node (lf 1433735) (lf 1026930675263766600) (lf 828753600296828940) (lf 1433735)) (node (lf 167130062790700) (lf 1035913683316555804) (lf 167130062790700) (lf 167130062790700)) (node (lf 1080987069898670280) (lf 1026930672914726970) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 3350935) (lf 1130512367248523272) (lf 3350935) (lf 3350935))) (node (node (lf 100615985504407) (lf 774702704831594520) (lf 101165136347158) (lf 100615985504407)) (node (lf 105015642742935) (lf 1035922479140929580) (lf 105015642742935) (lf 105015642742935)) (node (lf 745501) (lf 1116998268757835840) (lf 745501) (lf 745501)) (node (lf 3326257) (lf 138001997414432) (lf 3326257) (lf 3326257))) (node (node (lf 53328528777241) (lf 9150548914451132366872) (lf 936857579513495584) (lf 53328528777241)) (node (lf 869299194305118384) (lf 9150449850652492824628) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040911075) (lf 8855464086054305038408) (lf 16040911075) (lf 16040911075)) (node (lf 3506533) (lf 1130525566220091472) (lf 3506533) (lf 3506533)))) (node (node (node (lf 4630814725) (lf 94567328989228) (lf 8191210127429340741640) (lf 4630814725)) (node (lf 1515697) (lf 8412580074508629049372) (lf 1515697) (lf 1515697)) (node (lf 58829979639883) (lf 8265105215404137693238) (lf 58829979639883) (lf 58829979639883)) (node (lf 8523800663) (lf 126450951569498) (lf 8523800663) (lf 8523800663))) (node (node (lf 3422724115) (lf 136348770959436) (lf 6124994653782087483412) (lf 3422724115)) (node (lf 16174686353) (lf 8486313016404165951532) (lf 16174686353) (lf 16174686353)) (node (lf 1728709) (lf 1008923970718318650) (lf 1728709) (lf 1728709)) (node (lf 3293453) (lf 1130514566540247052) (lf 3293453) (lf 3293453))) (node (node (lf 1261021641035644936) (lf 7084369463003828371480) (lf 7305676347593705472022) (lf 1261021641035644936)) (node (lf 12416639129) (lf 1008900881645305900) (lf 12416639129) (lf 12416639129)) (node (lf 123160269340878) (lf 8412724209487914467392) (lf 123160269340878) (lf 123160269340878)) (node (lf 3211583) (lf 1130496976098770982) (lf 3211583) (lf 3211583))) (node (node (lf 12013838499) (lf 1026904286380720152) (lf 828759099599880230) (lf 12013838499)) (node (lf 15235326147) (lf 1080962874132234292) (lf 15235326147) (lf 15235326147)) (node (lf 16175128777) (lf 1117010363385823308) (lf 16175128777) (lf 16175128777)) (node (lf 3359091) (lf 6493920521460625080328) (lf 3359091) (lf 3359091)))) (node (node (node (lf 40133852209157) (lf 1008906381149601846) (lf 666609712812425228) (lf 40133852209157)) (node (lf 95668988559498) (lf 1008892084881031196) (lf 95668988559498) (lf 95668988559498)) (node (lf 1695823) (lf 1008906379203444790) (lf 1695823) (lf 1695823)) (node (lf 17249018103) (lf 1080987063388291168) (lf 17249018103) (lf 17249018103))) (node (node (lf 1220629) (lf 1035951068658057312) (lf 882786895388737556) (lf 1220629)) (node (lf 12282388627) (lf 94563100737580) (lf 12282388627) (lf 12282388627)) (node (lf 14967038151) (lf 1035953265466703930) (lf 14967038151) (lf 14967038151)) (node (lf 3293463) (lf 138004682407956) (lf 3293463) (lf 3293463))) (node (node (lf 1270064576834273307) (lf 1080947480969297944) (lf 7674737329858134196246) (lf 1270064576834273307)) (node (lf 12953559213) (lf 1116987274044571692) (lf 12953559213) (lf 12953559213)) (node (lf 1859683) (lf 9150666030031676768320) (lf 1859683) (lf 1859683)) (node (lf 3162439) (lf 1130525563669954602) (lf 3162439) (lf 3162439))) (node (node (lf 10773132750418740527108) (lf 8264916049926136627228) (lf 130854233129002) (lf 10773132750418740527108)) (node (lf 13490495621) (lf 1008905281033994292) (lf 13490495621) (lf 13490495621)) (node (lf 16175177957) (lf 1080989262411497548) (lf 16175177957) (lf 16175177957)) (node (lf 3441023) (lf 7231799291609604079624) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 548899) (lf 1080947482513244184) (lf 999873890375434248) (lf 548899)) (node (lf 8412526040113556504708) (lf 7379517370382741323804) (lf 936856486981271620) (lf 8412526040113556504708)) (node (lf 8486466157489704943750) (lf 864791190053584950) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132507057660081) (lf 8412724221582542372950) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 774704907479523466) (lf 105562445021248) (lf 7674521151578461880332) (lf 774704907479523466)) (node (lf 11879702695) (lf 1116978477548650524) (lf 11879702695) (lf 11879702695)) (node (lf 53331750412361) (lf 963875879145439290) (lf 53331750412361) (lf 53331750412361)) (node (lf 17248952513) (lf 1130480481410842632) (lf 17248952513) (lf 17248952513))) (node (node (lf 12147990677) (lf 8264843990133075312664) (lf 7305793440084505690132) (lf 12147990677)) (node (lf 34638307581975) (lf 7896107278036934131756) (lf 34638307581975) (lf 34638307581975)) (node (lf 2039961) (lf 8486403099391829803072) (lf 2039961) (lf 2039961)) (node (lf 3260711) (lf 1130507970409906202) (lf 3260711) (lf 3260711))) (node (node (lf 103364630364308) (lf 83568924131352) (lf 891809487940616224) (lf 103364630364308)) (node (lf 1581121) (lf 1080962874132086836) (lf 1581121) (lf 1581121)) (node (lf 15369789637) (lf 1026930672914874440) (lf 15369789637) (lf 15369789637)) (node (lf 3424599) (lf 1130525565012131902) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597603) (lf 1080949681536499740) (lf 7305703361494888349704) (lf 1597603)) (node (lf 11879637129) (lf 1008892084880883740) (lf 8191246185913173721150) (lf 11879637129)) (node (lf 14027399365) (lf 9150485880549023481910) (lf 14027399365) (lf 14027399365)) (node (lf 2056403) (lf 1080981566769725526) (lf 2056403) (lf 2056403))) (node (node (lf 1695919) (lf 1117002667811340360) (lf 855785093665898508) (lf 1695919)) (node (lf 11879702701) (lf 85770363551772) (lf 11879702701) (lf 11879702701)) (node (lf 8855446076609906933904) (lf 1117002666804314170) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3547567) (lf 138004682309640) (lf 3547567) (lf 3547567))) (node (node (lf 118209782210711) (lf 774702705905336344) (lf 999881586956828694) (lf 118209782210711)) (node (lf 7010591510958326464662) (lf 8265105209906579554348) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1567305452923486236) (lf 8486466149786613104704) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3473717) (lf 16846274592) (lf 3473717) (lf 3473717))) (node (node (lf 1297089471455658008) (lf 1080947480969560088) (lf 828753601907441700) (lf 1297089471455658008)) (node (lf 1153027620231119024) (lf 900818887560986676) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16040911015) (lf 1035937873914544200) (lf 16040911015) (lf 16040911015)) (node (lf 3424615) (lf 5534653800828964536328) (lf 3424615) (lf 3424615)))) (node (node (node (lf 13221568645) (lf 94567329153068) (lf 8191237149027105013768) (lf 13221568645)) (node (lf 1400875) (lf 864776898818342940) (lf 1400875) (lf 1400875)) (node (lf 113263322349706) (lf 8855401025763917086774) (lf 113263322349706) (lf 113263322349706)) (node (lf 7986667575) (lf 131948912394330) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570224147) (lf 1026938372113596502) (lf 7674521155976508391444) (lf 5570224147)) (node (lf 3691421747) (lf 7084369473998944649260) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 123151745499194) (lf 1761367) (lf 1761367)) (node (lf 3244303) (lf 1130485979774369812) (lf 3244303) (lf 3244303))) (node (node (lf 101715094462613) (lf 8486322012608304431128) (lf 855785094336987158) (lf 101715094462613)) (node (lf 136902151184565) (lf 1026915280154820652) (lf 136902151184565) (lf 136902151184565)) (node (lf 1008928926440472734) (lf 1008911878103760960) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3350935) (lf 1130512369261789222) (lf 3350935) (lf 3350935))) (node (node (lf 15235080355) (lf 1035911485635477528) (lf 891813892429758502) (lf 15235080355)) (node (lf 14161633475) (lf 8265105214304626065460) (lf 14161633475) (lf 14161633475)) (node (lf 1974501) (lf 126450683035724) (lf 1974501) (lf 1974501)) (node (lf 3408249) (lf 7305577260705321746440) (lf 3408249) (lf 3408249)))) (node (node (node (lf 145140366901257) (lf 100064887291958) (lf 6493920523659648335884) (lf 145140366901257)) (node (lf 24741897609229) (lf 1080949679992700956) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 8486529194683838267446) (lf 5302214727) (lf 5302214727)) (node (lf 2039993) (lf 1080987064327864416) (lf 2039993) (lf 2039993))) (node (node (lf 83417800140907063963435012) (lf 1117018060974129252) (lf 828752501322055700) (lf 83417800140907063963435012)) (node (lf 169328347856932) (lf 94565114003500) (lf 169328347856932) (lf 169328347856932)) (node (lf 16577650839) (lf 125352782102586) (lf 16577650839) (lf 16577650839)) (node (lf 3195163) (lf 1130494776001740822) (lf 3195163) (lf 3195163))) (node (node (lf 86871888846986) (lf 864774696439644184) (lf 855768595756744730) (lf 86871888846986)) (node (lf 12684992669) (lf 819754093328646196) (lf 12684992669) (lf 12684992669)) (node (lf 6778806307) (lf 1008916274136842312) (lf 6778806307) (lf 6778806307)) (node (lf 3293511) (lf 1130511270421233712) (lf 3293511) (lf 3293511))) (node (node (lf 11611185315) (lf 9150359765465805717532) (lf 882806693846089776) (lf 11611185315)) (node (lf 47833655337027) (lf 1035926878798266420) (lf 47833655337027) (lf 47833655337027)) (node (lf 131957436235982) (lf 1080990361923141708) (lf 131957436235982) (lf 131957436235982)) (node (lf 702645113813434392) (lf 1071939183813246984) (lf 702645113813434392) (lf 702645113813434392))))) (node (node (node (node (lf 1204357) (lf 819740903148535836) (lf 7305649318299359805448) (lf 1204357)) (node (lf 161635054706722) (lf 8264961085922410414108) (lf 936857586492899398) (lf 161635054706722)) (node (lf 44535120453641) (lf 864791191127326774) (lf 44535120453641) (lf 44535120453641)) (node (lf 9445818464107209818288) (lf 1008923972731666518) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1187975) (lf 105562445430848) (lf 7305604284502109274124) (lf 1187975)) (node (lf 12819226795) (lf 8855446047466539712540) (lf 12819226795) (lf 12819226795)) (node (lf 62128917192781) (lf 1035933474257109050) (lf 62128917192781) (lf 62128917192781)) (node (lf 3187075) (lf 137997836353544) (lf 3187075) (lf 3187075))) (node (node (lf 30238247673875) (lf 8855139800492854706200) (lf 8191246162823429537812) (lf 30238247673875)) (node (lf 11437512784544503578646) (lf 8486403088396713525292) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1117015867253129368) (lf 900825487046672448) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 3244331) (lf 1130517866014703642) (lf 3244331) (lf 3244331))) (node (node (lf 10671579287) (lf 83569997873176) (lf 111063023042592) (lf 10671579287)) (node (lf 175926222913568) (lf 864790089602433076) (lf 175926222913568) (lf 175926222913568)) (node (lf 15369543845) (lf 1117002666804461640) (lf 15369543845) (lf 15369543845)) (node (lf 3318163) (lf 138004682801220) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 900814492802809900) (lf 891813890416492552) (lf 1409359877)) (node (lf 1368201) (lf 1080949679992553500) (lf 8191246189211708604484) (lf 1368201)) (node (lf 13490495625) (lf 1008906378532192310) (lf 13490495625) (lf 13490495625)) (node (lf 1728691) (lf 123152416637018) (lf 1728691) (lf 1728691))) (node (node (lf 14026940557) (lf 9328869452) (lf 936849886958714892) (lf 14026940557)) (node (lf 132504104607919) (lf 6715425585324827770924) (lf 132504104607919) (lf 132504104607919)) (node (lf 5839151171) (lf 123151745384506) (lf 5839151171) (lf 5839151171)) (node (lf 3227913) (lf 137998104789004) (lf 3227913) (lf 3227913))) (node (node (lf 7896026205551489900678) (lf 810731499703140376) (lf 828752501456273430) (lf 7896026205551489900678)) (node (lf 9076653869361651826838) (lf 8855401020266358947884) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825498701911) (lf 963875881829974080) (lf 69825498701911) (lf 69825498701911)) (node (lf 3424567) (lf 138001058660388) (lf 3424567) (lf 3424567))) (node (node (lf 2617548835) (lf 1008889886529028120) (lf 936849888569327652) (lf 2617548835)) (node (lf 5033730115) (lf 9150485879449511854132) (lf 5033730115) (lf 5033730115)) (node (lf 131407143526567) (lf 1080973870188331080) (lf 131407143526567) (lf 131407143526567)) (node (lf 3441003) (lf 6493884492663606050824) (lf 3441003) (lf 3441003)))) (node (node (node (lf 11074183301) (lf 1116991672695062580) (lf 8191246156226359771144) (lf 11074183301)) (node (lf 1342104577746755618) (lf 8265042150715703230492) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 44535388921925) (lf 1026920777310224438) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577781943) (lf 131949851967578) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403094675) (lf 117656804900950) (lf 828747003763834900) (lf 10403094675)) (node (lf 3959873587) (lf 8264961094718503436332) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 131948912263226) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178773) (lf 1130494775867523092) (lf 3178773) (lf 3178773))) (node (node (lf 10268876937) (lf 819738703521300504) (lf 999900282413105174) (lf 10268876937)) (node (lf 16711688377) (lf 1035922479409578028) (lf 16711688377) (lf 16711688377)) (node (lf 6510338081) (lf 9150611986836148224064) (lf 6510338081) (lf 6510338081)) (node (lf 3473729) (lf 138004682555430) (lf 3473729) (lf 3473729))) (node (node (lf 1351717) (lf 9150666008041444212760) (lf 130854233096230) (lf 1351717)) (node (lf 55530236715075) (lf 963869284760207412) (lf 55530236715075) (lf 55530236715075)) (node (lf 2040049) (lf 8456454220) (lf 2040049) (lf 2040049)) (node (lf 3506553) (lf 5682272789415183171592) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1400971) (lf 9060433978) (lf 7305577262904345001996) (lf 1400971)) (node (lf 97318390292621) (lf 8265105201110486532124) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448519) (lf 1035927976967716918) (lf 14027448519) (lf 14027448519)) (node (lf 2105581) (lf 1080989262411546724) (lf 2105581) (lf 2105581))) (node (node (lf 10268876947) (lf 136348770959466) (lf 7305658332095684329492) (lf 10268876947)) (node (lf 101716973740181) (lf 7379562415175108132908) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761481) (lf 126452293746746) (lf 1761481) (lf 1761481)) (node (lf 3178785) (lf 1130507970141470742) (lf 3178785) (lf 3178785))) (node (node (lf 18143888236565) (lf 864774698452910104) (lf 828759098794573850) (lf 18143888236565)) (node (lf 69823350956087) (lf 819754095341912116) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369789635) (lf 1080973869248512072) (lf 15369789635) (lf 15369789635)) (node (lf 3490121) (lf 1130525564072607792) (lf 3490121) (lf 3490121))) (node (node (lf 125905692565667) (lf 7084360458003596869660) (lf 130854233178160) (lf 125905692565667)) (node (lf 56630687899719) (lf 100060658876470) (lf 56630687899719) (lf 56630687899719)) (node (lf 1080995317645164718) (lf 136347495776332) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 83571943882776) (lf 7305604282303086018568) (lf 83571943882776) (lf 83571943882776))))) (node (node (node (node (lf 1204359) (lf 900805696709787676) (lf 7231871349203642138632) (lf 1204359)) (node (lf 12282355879) (lf 8855256896282189807644) (lf 130855441203274) (lf 12282355879)) (node (lf 1477224663142137864) (lf 900819986133090358) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 811059) (lf 1026938371241181270) (lf 811059) (lf 811059))) (node (node (lf 1302667) (lf 109960223211592) (lf 855760899175350284) (lf 1302667)) (node (lf 16040583343) (lf 1026906484061798428) (lf 16040583343) (lf 16040583343)) (node (lf 12396716473473078771788) (lf 109956263641146) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 3252619) (lf 1130500272620437512) (lf 3252619) (lf 3252619))) (node (node (lf 1252047977019793426) (lf 6715389545532692463640) (lf 7674539171474529533974) (lf 1252047977019793426)) (node (lf 101717107859607) (lf 963864884029259820) (lf 101717107859607) (lf 101717107859607)) (node (lf 6107521051) (lf 1026926274868248640) (lf 6107521051) (lf 6107521051)) (node (lf 3211569) (lf 138000118136864) (lf 3211569) (lf 3211569))) (node (node (lf 14966579351) (lf 963853889181499416) (lf 891820483057057824) (lf 14966579351)) (node (lf 141300197744825) (lf 8412580087702768582708) (lf 141300197744825) (lf 141300197744825)) (node (lf 65427854647335) (lf 1008916274808094792) (lf 65427854647335) (lf 65427854647335)) (node (lf 3375461) (lf 138004682817606) (lf 3375461) (lf 3375461)))) (node (node (node (lf 2483134469) (lf 94567328858156) (lf 130854232850440) (lf 2483134469)) (node (lf 12416491657) (lf 864776895462899740) (lf 1071978771064275024) (lf 12416491657)) (node (lf 1646729) (lf 1080963973643862070) (lf 1646729) (lf 1646729)) (node (lf 8121147495) (lf 125351439925338) (lf 8121147495) (lf 8121147495))) (node (node (lf 936845489248239752) (lf 9329000524) (lf 7674728317161321299980) (lf 936845489248239752)) (node (lf 132504104607917) (lf 810742496027377708) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728707) (lf 131948912148538) (lf 1728707) (lf 1728707)) (node (lf 3178765) (lf 1130500272888872972) (lf 3178765) (lf 3178765))) (node (node (lf 13745439023113) (lf 8486313005409049673752) (lf 7305658333195195957270) (lf 13745439023113)) (node (lf 101717107974297) (lf 1080958476085837868) (lf 101717107974297) (lf 101717107974297)) (node (lf 69825364451407) (lf 105560230543424) (lf 69825364451407) (lf 69825364451407)) (node (lf 3391803) (lf 1130514568150859812) (lf 3391803) (lf 3391803))) (node (node (lf 3422871587) (lf 8486529178191163850776) (lf 7305793448880598712356) (lf 3422871587)) (node (lf 6644359235) (lf 1008905279020564532) (lf 6644359235) (lf 6644359235)) (node (lf 9076870067985174806694) (lf 1026938369496236108) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408241) (lf 5682263782215928414216) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1237127) (lf 100064618446902) (lf 1071971069650927624) (lf 1237127)) (node (lf 783720904639398026) (lf 9150485866255372320796) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 42336231399437) (lf 1116992771199811638) (lf 42336231399437) (lf 42336231399437)) (node (lf 25233924214) (lf 8855464099248444571744) (lf 25233924214) (lf 25233924214))) (node (node (lf 12013723795) (lf 136348502523994) (lf 747678904554356756) (lf 12013723795)) (node (lf 12282405043) (lf 9150404810258172526636) (lf 12282405043) (lf 12282405043)) (node (lf 12618104419007622332438) (lf 123152416636986) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3162391) (lf 1130512368053829652) (lf 3162391) (lf 3162391))) (node (node (lf 1269787) (lf 963853888912834584) (lf 7305793441184017317910) (lf 1269787)) (node (lf 1414164371814629402) (lf 1116987273641803820) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101321425) (lf 1035933475868033088) (lf 15101321425) (lf 15101321425)) (node (lf 3195205) (lf 1130511270018580522) (lf 3195205) (lf 3195205))) (node (node (lf 29140078338053) (lf 7379472334386467536924) (lf 8191237165519779430438) (lf 29140078338053)) (node (lf 11953832472922519257092) (lf 1080962874132348980) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 58830516477995) (lf 1080987063388209228) (lf 58830516477995) (lf 58830516477995)) (node (lf 3416479) (lf 6272568599774962565128) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1206988891270258692) (lf 125353654517818) (lf 1071938084570038284) (lf 1206988891270258692)) (node (lf 130303739076749) (lf 8855401011470265925660) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972619) (lf 1080963973644107830) (lf 14966972619) (lf 14966972619)) (node (lf 210015244697694) (lf 1117018060370149476) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 86321931657349) (lf 136348502573176) (lf 7674638249566820237332) (lf 86321931657349)) (node (lf 103915996881045) (lf 8265006130714777223212) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711950551) (lf 1117024657037197370) (lf 16711950551) (lf 16711950551)) (node (lf 3178789) (lf 1130525562327777302) (lf 3178789) (lf 3178789))) (node (node (lf 1946378253) (lf 900803494398197784) (lf 8191291202118238208026) (lf 1946378253)) (node (lf 106115691372719) (lf 864790088797077556) (lf 106115691372719) (lf 106115691372719)) (node (lf 1035953273856082082) (lf 8265105225299742343240) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3342667) (lf 138002266783818) (lf 3342667) (lf 3342667))) (node (node (lf 15369347237) (lf 810733700873879580) (lf 882809992917844030) (lf 15369347237)) (node (lf 12027736550504451858498) (lf 1026920777309962294) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 24696987696) (lf 136347898544204) (lf 24696987696) (lf 24696987696)) (node (lf 963853892201398296) (lf 765686706262507528) (lf 963853892201398296) (lf 963853892201398296)))))) (node (node (node (node (node (lf 548869) (lf 1026904286984699928) (lf 891787497707929608) (lf 548869)) (node (lf 125906229502117) (lf 810733703289798684) (lf 130854635896894) (lf 125906229502117)) (node (lf 8486430125394151096454) (lf 7379562420672666271798) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507191877809) (lf 1080981565830021206) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6346382602072256233604) (lf 9329164346) (lf 828744804203675660) (lf 6346382602072256233604)) (node (lf 8707709974640019669132) (lf 1035913683048022044) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781650092566125297862) (lf 1116992771602710582) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17249018081) (lf 131949851967594) (lf 17249018081) (lf 17249018081))) (node (node (lf 12147957909) (lf 702645109854011416) (lf 999900282278887444) (lf 12147957909)) (node (lf 846777897163456660) (lf 9150449846254446313516) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1843353) (lf 900825484630753344) (lf 1843353) (lf 1843353)) (node (lf 3162407) (lf 1130496975293464602) (lf 3162407) (lf 3162407))) (node (node (lf 103914386186381) (lf 9150485864056349065240) (lf 936839987327189024) (lf 103914386186381)) (node (lf 105565935485086) (lf 1008905279020417076) (lf 105565935485086) (lf 105565935485086)) (node (lf 1603336999258325028) (lf 9150548940839411433544) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342673) (lf 1130512370872401982) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597579) (lf 1008892087498440732) (lf 7305676339897124077576) (lf 1597579)) (node (lf 11208532105) (lf 85767007715356) (lf 7674728344649111994430) (lf 11208532105)) (node (lf 14027399367) (lf 8486403093894271664182) (lf 14027399367) (lf 14027399367)) (node (lf 2023635) (lf 1117010363385987158) (lf 2023635) (lf 2023635))) (node (node (lf 1695879) (lf 1035937874518523976) (lf 7305658327697637818380) (lf 1695879)) (node (lf 167133284016172) (lf 9150620974244193681436) (lf 167133284016172) (lf 167133284016172)) (node (lf 1008921229322158224) (lf 1035937872303685690) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3449251) (lf 1130514566271811592) (lf 3449251) (lf 3449251))) (node (node (lf 118208171548823) (lf 8264916047727113371672) (lf 882787994900365334) (lf 118208171548823)) (node (lf 135802505322663) (lf 1116987273641558060) (lf 135802505322663) (lf 135802505322663)) (node (lf 794701) (lf 105561572606016) (lf 794701) (lf 794701)) (node (lf 3375413) (lf 138002265882656) (lf 3375413) (lf 3375413))) (node (node (lf 53330676293661) (lf 963853891597418520) (lf 999907975236206624) (lf 53330676293661)) (node (lf 9445602264933595545776) (lf 864790092957876276) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15504007367) (lf 9150611991234194735176) (lf 15504007367) (lf 15504007367)) (node (lf 3539301) (lf 138004682899536) (lf 3539301) (lf 3539301)))) (node (node (node (lf 9463472261) (lf 1080958477897957420) (lf 1071961174046130184) (lf 9463472261)) (node (lf 1450121) (lf 8486367050803601473564) (lf 1450121) (lf 1450121)) (node (lf 58829979607107) (lf 8412679167994082541622) (lf 58829979607107) (lf 58829979607107)) (node (lf 8523800631) (lf 1080990361923141722) (lf 8523800631) (lf 8523800631))) (node (node (lf 5570207763) (lf 9060728908) (lf 828744804740546580) (lf 5570207763)) (node (lf 132504104607889) (lf 9150395803058917769260) (lf 132504104607889) (lf 132504104607889)) (node (lf 1728661) (lf 1026938369496236090) (lf 1728661) (lf 1728661)) (node (lf 3326221) (lf 1130517865075179532) (lf 3326221) (lf 3326221))) (node (node (lf 1261025489527685128) (lf 7379517368183718068248) (lf 828759098526138390) (lf 1261025489527685128)) (node (lf 16711622839) (lf 8855446056262632734764) (lf 16711622839) (lf 16711622839)) (node (lf 1008928926440472734) (lf 1008911876761583680) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244351) (lf 1130500274633703462) (lf 3244351) (lf 3244351))) (node (node (lf 15235063971) (lf 1035911484293300248) (lf 7305703377987562766374) (lf 15235063971)) (node (lf 13624729795) (lf 1116991671688069172) (lf 13624729795) (lf 13624729795)) (node (lf 1974503) (lf 117656200593484) (lf 1974503) (lf 1974503)) (node (lf 3391859) (lf 828743704423596040) (lf 3391859) (lf 3391859)))) (node (node (node (lf 145137145552900) (lf 1008906381418037302) (lf 6051198665889813790732) (lf 145137145552900)) (node (lf 1417261) (lf 1026906483658948636) (lf 1417261) (lf 1417261)) (node (lf 5436465227) (lf 8855446061760190873654) (lf 5436465227) (lf 5436465227)) (node (lf 2040055) (lf 1117015860944126048) (lf 2040055) (lf 2040055))) (node (node (lf 29138736029715) (lf 1080987064931844192) (lf 891794094777696276) (lf 29138736029715)) (node (lf 819754100241744018) (lf 963864884029112364) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 16577716439) (lf 125351439925306) (lf 16577716439) (lf 16577716439)) (node (lf 3326231) (lf 1130488178931875862) (lf 3326231) (lf 3326231))) (node (node (lf 1270064576834265106) (lf 1116976278525132824) (lf 8191246163922941165590) (lf 1270064576834265106)) (node (lf 12953559197) (lf 819754092120686644) (lf 12953559197) (lf 12953559197)) (node (lf 6913040483) (lf 1116998269160849472) (lf 6913040483) (lf 6913040483)) (node (lf 3211591) (lf 138004682588202) (lf 3211591) (lf 3211591))) (node (node (lf 10773348927599370608674) (lf 8412490002516081475612) (lf 7231979454286396899370) (lf 10773348927599370608674)) (node (lf 15369543813) (lf 8486529193584326639668) (lf 15369543813) (lf 15369543813)) (node (lf 16175177901) (lf 1117018059967332428) (lf 16175177901) (lf 16175177901)) (node (lf 3473791) (lf 7305586267904576503816) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1161964990027153412) (lf 1116976279532273688) (lf 6272631650169745866760) (lf 1161964990027153412)) (node (lf 1368103) (lf 819740899189112860) (lf 999906881764573252) (lf 1368103)) (node (lf 1646665) (lf 8265006136212335362102) (lf 1646665) (lf 1646665)) (node (lf 17248952529) (lf 8486511197877514797142) (lf 17248952529) (lf 17248952529))) (node (node (lf 774704907278172292) (lf 105562176700480) (lf 6272586616372495335436) (lf 774704907278172292)) (node (lf 12819243183) (lf 8412724189696705167388) (lf 12819243183) (lf 12819243183)) (node (lf 62127843434569) (lf 105559156588602) (lf 62127843434569) (lf 62127843434569)) (node (lf 17248821441) (lf 1130484879457419272) (lf 17248821441) (lf 17248821441))) (node (node (lf 12147925125) (lf 8412417942723020161048) (lf 7674728321559367811092) (lf 12147925125)) (node (lf 65425170161687) (lf 900814489514475564) (lf 65425170161687) (lf 65425170161687)) (node (lf 16711950537) (lf 900825485704495168) (lf 16711950537) (lf 16711950537)) (node (lf 3309863) (lf 1130511268944838682) (lf 3309863) (lf 3309863))) (node (node (lf 103364630364300) (lf 1008889885857775640) (lf 104465953177632) (lf 103364630364300)) (node (lf 35738356162593) (lf 1116991671687921716) (lf 35738356162593) (lf 35738356162593)) (node (lf 125909316706469) (lf 1035937872303833160) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490135) (lf 138004682752062) (lf 3490135) (lf 3490135)))) (node (node (node (lf 7158066364012550996100) (lf 1080949681804935196) (lf 7674638242969750470664) (lf 7158066364012550996100)) (node (lf 1450151) (lf 1026906483658801180) (lf 8191291221909447508030) (lf 1450151)) (node (lf 114912455598217) (lf 900819989488533558) (lf 114912455598217) (lf 114912455598217)) (node (lf 2056371) (lf 1117010363788755030) (lf 2056371) (lf 2056371))) (node (node (lf 7600842271574581133446) (lf 1117002668079775816) (lf 882806691430170636) (lf 7600842271574581133446)) (node (lf 132503030849709) (lf 9150666010240467468316) (lf 132503030849709) (lf 132503030849709)) (node (lf 1080987069898621072) (lf 109959619084346) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 3383707) (lf 1130484879725854732) (lf 3383707) (lf 3383707))) (node (node (lf 6715326495144419672198) (lf 8855211858086892765208) (lf 130851950297110) (lf 6715326495144419672198)) (node (lf 9076653869361651925158) (lf 8412679162496524402732) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 963875880487796800) (lf 1826911) (lf 1826911)) (node (lf 3522869) (lf 1130494776941264932) (lf 3522869) (lf 3522869))) (node (node (lf 1297089473536073756) (lf 1116976278525394968) (lf 7305658340891777351716) (lf 1297089473536073756)) (node (lf 1153027620096901296) (lf 8265042163909842763828) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16577781959) (lf 1117002666804592712) (lf 16577781959) (lf 16577781959)) (node (lf 3457383) (lf 630578716770140168) (lf 3457383) (lf 3457383)))) (node (node (node (lf 10000375941) (lf 900818890580885556) (lf 1071964472581062664) (lf 10000375941)) (node (lf 32438613270563) (lf 900805692481929244) (lf 32438613270563) (lf 32438613270563)) (node (lf 13826089098) (lf 9150548930943806783542) (lf 13826089098) (lf 13826089098)) (node (lf 16712130791) (lf 136347495776346) (lf 16712130791) (lf 16712130791))) (node (node (lf 3422773267) (lf 1035945571099918422) (lf 8191029990041315360788) (lf 3422773267)) (node (lf 3959857203) (lf 7379517379178834346028) (lf 3959857203) (lf 3959857203)) (node (lf 52232641470535) (lf 125351037190202) (lf 52232641470535) (lf 52232641470535)) (node (lf 3260687) (lf 1130488178797658132) (lf 3260687) (lf 3260687))) (node (node (lf 10268893333) (lf 819738702179123224) (lf 882806692101259286) (lf 10268893333)) (node (lf 12416622745) (lf 8855464070661142249516) (lf 12416622745) (lf 12416622745)) (node (lf 122609909481630) (lf 8486529200181396406336) (lf 122609909481630) (lf 122609909481630)) (node (lf 3375425) (lf 1130514568285077542) (lf 3375425) (lf 3375425))) (node (node (lf 12013887651) (lf 1080947480969691160) (lf 909828290939273254) (lf 12013887651)) (node (lf 15235375299) (lf 8412679166894570913844) (lf 15235375299) (lf 15235375299)) (node (lf 2040037) (lf 7114276940) (lf 2040037) (lf 2040037)) (node (lf 3424633) (lf 7674512142180183867400) (lf 3424633) (lf 3424633)))) (node (node (node (lf 7379382255801213173892) (lf 109960223064122) (lf 828743704692031500) (lf 7379382255801213173892)) (node (lf 26941055082509) (lf 1116978477548535836) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 1026920777712959542) (lf 6375989323) (lf 6375989323)) (node (lf 2105595) (lf 1117015861346893920) (lf 2105595) (lf 2105595))) (node (node (lf 10182728842672787832836) (lf 1117018061242564708) (lf 7305649324896429572116) (lf 10182728842672787832836)) (node (lf 169328347856916) (lf 1080958476085575724) (lf 169328347856916) (lf 169328347856916)) (node (lf 122609976533143) (lf 126450951569466) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244315) (lf 1130496975025029142) (lf 3244315) (lf 3244315))) (node (node (lf 85772310036618) (lf 7896071238244798824472) (lf 891797393312579610) (lf 85772310036618)) (node (lf 1564735) (lf 7896026217641687826484) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 1026930672914759752) (lf 7181492323) (lf 7181492323)) (node (lf 3342663) (lf 1130512369932877872) (lf 3342663) (lf 3342663))) (node (node (lf 12148056227) (lf 774704906270769180) (lf 891813893100847152) (lf 12148056227)) (node (lf 56629748359235) (lf 1116991672091082804) (lf 56629748359235) (lf 56629748359235)) (node (lf 131957436235950) (lf 1117019159478976588) (lf 131957436235950) (lf 131957436235950)) (node (lf 774702707851493400) (lf 693629111553441800) (lf 774702707851493400) (lf 774702707851493400))))) (node (node (node (node (lf 1335429) (lf 819740903416971292) (lf 7674584199774221926408) (lf 1335429)) (node (lf 161635054829607) (lf 8412535038512355262492) (lf 999907981276201030) (lf 161635054829607)) (node (lf 44535120437257) (lf 8855301946572114755638) (lf 44535120437257) (lf 44535120437257)) (node (lf 974947) (lf 8486529212276024311894) (lf 974947) (lf 974947))) (node (node (lf 1302673) (lf 109960223096904) (lf 7674539165976971395084) (lf 1302673)) (node (lf 16040452267) (lf 9150593952646429409308) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192777) (lf 105560230330426) (lf 62128917192777) (lf 62128917192777)) (node (lf 3195139) (lf 1130493675550572552) (lf 3195139) (lf 3195139))) (node (node (lf 47832447000599) (lf 9150287705672744402968) (lf 8191291198819703324692) (lf 47832447000599)) (node (lf 11437512780695877238806) (lf 900814490588217388) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6376087627) (lf 963875879145537600) (lf 6376087627) (lf 6376087627)) (node (lf 3309867) (lf 1130525562596212762) (lf 3309867) (lf 3309867))) (node (node (lf 12819095707) (lf 1080947480969445400) (lf 114361557975072) (lf 12819095707)) (node (lf 106115691421881) (lf 7896071253637961613364) (lf 106115691421881) (lf 106115691421881)) (node (lf 1062975421309026468) (lf 109959619231816) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3408225) (lf 1130514570432561222) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483101701) (lf 94567060308012) (lf 909828288926007304) (lf 2483101701)) (node (lf 12416589989) (lf 1116978477548388380) (lf 8191291226307494019142) (lf 12416589989)) (node (lf 1712329) (lf 1026920777310109750) (lf 1712329) (lf 1712329)) (node (lf 1126035161941164210) (lf 1080987063388209242) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 11879456905) (lf 123154362794060) (lf 130854232883212) (lf 11879456905)) (node (lf 12953460909) (lf 810742494819418156) (lf 12953460909) (lf 12953460909)) (node (lf 5839151123) (lf 125351037075514) (lf 5839151123) (lf 5839151123)) (node (lf 3260681) (lf 1130493675819008012) (lf 3260681) (lf 3260681))) (node (node (lf 7896026205551422750854) (lf 810731500911099928) (lf 7674584207470803320854) (lf 7896026205551422750854)) (node (lf 9076653868811560468630) (lf 963864886713696300) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701903) (lf 1008911876090445888) (lf 69825498701903) (lf 69825498701903)) (node (lf 3506487) (lf 1130507971080994852) (lf 3506487) (lf 3506487))) (node (node (lf 2885984291) (lf 8855446045267516456984) (lf 130854233079844) (lf 2885984291)) (node (lf 5570601027) (lf 900818889976905780) (lf 5570601027) (lf 5570601027)) (node (lf 135805726941383) (lf 1117002667207360584) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457387) (lf 7231754255613330292744) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13221666949) (lf 100064886734902) (lf 1071965572092706824) (lf 13221666949)) (node (lf 1342130966025822242) (lf 8412616103305648078876) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 5436448843) (lf 1035927976699183158) (lf 5436448843) (lf 5436448843)) (node (lf 16577650871) (lf 136347898544218) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013707411) (lf 123154631229530) (lf 7010456383720266088468) (lf 12013707411)) (node (lf 3691405347) (lf 8412535047308448284716) (lf 3691405347) (lf 3691405347)) (node (lf 65426780905495) (lf 136347495645242) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195157) (lf 1130496974890811412) (lf 3195157) (lf 3195157))) (node (node (lf 12416393365) (lf 864774695634288664) (lf 130854232965142) (lf 12416393365)) (node (lf 9150449853405433594008) (lf 9150620983040286703660) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 53332689952801) (lf 1026926276613275712) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522881) (lf 1130500274902138922) (lf 3522881) (lf 3522881))) (node (node (lf 29140078338083) (lf 1116976278928293912) (lf 1071961176059396134) (lf 29140078338083)) (node (lf 55530505150531) (lf 1008905279020679220) (lf 55530505150531) (lf 55530505150531)) (node (lf 1974473) (lf 1026943867054456908) (lf 1974473) (lf 1974473)) (node (lf 3539321) (lf 675614713043927048) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1663115) (lf 9328869434) (lf 7453151215494289850380) (lf 1663115)) (node (lf 95119232770189) (lf 8412679153700431380508) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966989007) (lf 8855473083357955145782) (lf 14966989007) (lf 14966989007)) (node (lf 2105533) (lf 1117018059967381604) (lf 2105533) (lf 2105533))) (node (node (lf 99516339626131) (lf 9060728938) (lf 7674593213570546450452) (lf 99516339626131)) (node (lf 99517816152213) (lf 864785691555921964) (lf 99517816152213) (lf 99517816152213)) (node (lf 2040023) (lf 131948912394298) (lf 2040023) (lf 2040023)) (node (lf 3211553) (lf 1130512368188047382) (lf 3211553) (lf 3211553))) (node (node (lf 18143888236557) (lf 9150449835259330035736) (lf 855785094605422618) (lf 18143888236557)) (node (lf 69823216705591) (lf 8855256909476329340980) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369789603) (lf 1117002666804346952) (lf 15369789603) (lf 15369789603)) (node (lf 3162443) (lf 138004682637360) (lf 3162443) (lf 3162443))) (node (node (lf 125906229436579) (lf 7379508363183486566428) (lf 7305793455477668479024) (lf 125906229436579)) (node (lf 56630687883331) (lf 963870381587251254) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407076245678) (lf 8456585292) (lf 131407076245678) (lf 131407076245678)) (node (lf 864774700399067160) (lf 7674539163777948139528) (lf 864774700399067160) (lf 864774700399067160))))) (node (node (node (node (lf 1335431) (lf 85770967285788) (lf 7305658325498614562824) (lf 1335431)) (node (lf 15503646887) (lf 9150404801462079504412) (lf 999913478834339920) (lf 15503646887)) (node (lf 114912455614661) (lf 7896107283534492270646) (lf 114912455614661) (lf 114912455614661)) (node (lf 679987) (lf 1035945569153761366) (lf 679987) (lf 679987))) (node (node (lf 1433739) (lf 109960491647048) (lf 891789696731185164) (lf 1433739)) (node (lf 8781505959783715651750) (lf 8855464061865049227292) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396716473473078771784) (lf 963880277192015930) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 3285391) (lf 138001058430984) (lf 3285391) (lf 3285391))) (node (node (lf 1252047979033067543) (lf 7379472332187444281368) (lf 738672804677025814) (lf 1252047979033067543)) (node (lf 105015642841255) (lf 94564040409132) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909840411) (lf 1035933474257207360) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244337) (lf 138000520839200) (lf 3244337) (lf 3244337))) (node (node (lf 14966841503) (lf 8265105198911463276568) (lf 936856480001851424) (lf 14966841503)) (node (lf 141300197744817) (lf 8486367063997741006900) (lf 141300197744817) (lf 141300197744817)) (node (lf 1612353544697692230) (lf 8855446071655795523656) (lf 1612353544697692230) (lf 1612353544697692230)) (node (lf 3391845) (lf 1130517869235929162) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630618117) (lf 1008900883591462956) (lf 7231979435594699227144) (lf 4630618117)) (node (lf 1515685) (lf 7896071240443822080028) (lf 1515685) (lf 1515685)) (node (lf 1663051) (lf 1116992771199696950) (lf 1663051) (lf 1663051)) (node (lf 8121147479) (lf 1080989262411497562) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 131950455947340) (lf 1071964472849498124) (lf 1204243)) (node (lf 132503030833297) (lf 7896017206044386557996) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728659) (lf 136347495530554) (lf 1728659) (lf 1728659)) (node (lf 3195149) (lf 138001058463756) (lf 3195149) (lf 3195149))) (node (node (lf 18143619768329) (lf 810731502924365848) (lf 7674593214670058078230) (lf 18143619768329)) (node (lf 12953526455) (lf 1116987273641672748) (lf 12953526455) (lf 12953526455)) (node (lf 69825364418639) (lf 1080969471202115648) (lf 69825364418639) (lf 69825364418639)) (node (lf 3440955) (lf 1130517866685792292) (lf 3440955) (lf 3440955))) (node (node (lf 6644097059) (lf 1026904285038542872) (lf 7674728330355460833316) (lf 6644097059)) (node (lf 13356277955) (lf 1026919677798481972) (lf 13356277955) (lf 13356277955)) (node (lf 16175128805) (lf 1035945568885194828) (lf 16175128805) (lf 16175128805)) (node (lf 3441009) (lf 666607513789169672) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1368199) (lf 100064886882358) (lf 1071978766232436744) (lf 1368199)) (node (lf 783720904639398026) (lf 900805695837372444) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436448837) (lf 100064014581814) (lf 5436448837) (lf 5436448837)) (node (lf 25233924214) (lf 9150612004428334268512) (lf 25233924214) (lf 25233924214))) (node (node (lf 14161207443) (lf 136348770959450) (lf 765693303332274196) (lf 14161207443)) (node (lf 12148170915) (lf 819749698637578284) (lf 12148170915) (lf 12148170915)) (node (lf 12618104422856248573974) (lf 1080987063388209210) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3211543) (lf 1130514567077117972) (lf 3211543) (lf 3211543))) (node (node (lf 50031738724379) (lf 1026904284635545624) (lf 7674728322658879438870) (lf 50031738724379)) (node (lf 1414164371814563866) (lf 94566456573996) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 17248821471) (lf 1080969471202246720) (lf 17248821471) (lf 17248821471)) (node (lf 3227973) (lf 1130512369530224682) (lf 3227973) (lf 3227973))) (node (node (lf 55528894341157) (lf 774704902915325980) (lf 7674737338654227218470) (lf 55528894341157)) (node (lf 11953940559313576148996) (lf 1116991671688183860) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 199018786078794) (lf 1117015860944044108) (lf 199018786078794) (lf 199018786078794)) (node (lf 3359103) (lf 6493929528659879837704) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1207006483456303108) (lf 9329000506) (lf 675616912067182604) (lf 1207006483456303108)) (node (lf 6936768500368374268044) (lf 9150548916650155622428) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040714443) (lf 1116992771199942710) (lf 16040714443) (lf 16040714443)) (node (lf 210015244697662) (lf 1117019159479009382) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 99516339658901) (lf 6346382606463792283672) (lf 855785094202769428) (lf 99516339658901)) (node (lf 846777897163571364) (lf 8412580083304722071596) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 15101255833) (lf 131949851967546) (lf 15101255833) (lf 15101255833)) (node (lf 3195173) (lf 138004682424342) (lf 3195173) (lf 3195173))) (node (node (lf 18143888187405) (lf 8265042148516679974936) (lf 936838887815544864) (lf 18143888187405)) (node (lf 106115691372703) (lf 900818886352912436) (lf 106115691372703) (lf 106115691372703)) (node (lf 1876069) (lf 8412679177889687191624) (lf 1876069) (lf 1876069)) (node (lf 3178833) (lf 138002669437008) (lf 3178833) (lf 3178833))) (node (node (lf 12148056197) (lf 8264952078723155656732) (lf 891817192172601406) (lf 12148056197)) (node (lf 12027736550504854519879) (lf 1035927976698921014) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 202317723467824) (lf 1008923970718351446) (lf 202317723467824) (lf 202317723467824)) (node (lf 83571944144920) (lf 792708304429383688) (lf 83571944144920) (lf 83571944144920)))))) (node (node (node (node (node (lf 286739) (lf 1026904287253135384) (lf 909801896485847048) (lf 286739)) (node (lf 125905692565637) (lf 819740897981153308) (lf 891820490707484740) (lf 125905692565637)) (node (lf 8486466154191170060422) (lf 864791189114060854) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175177937) (lf 1117010363385856086) (lf 16175177937) (lf 16175177937))) (node (node (lf 702640716170477700) (lf 900825487650652224) (lf 7231799293808627335180) (lf 702640716170477700)) (node (lf 8707709976289488437388) (lf 85769021243420) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712209) (lf 900825483422728250) (lf 1712209) (lf 1712209)) (node (lf 17249018049) (lf 136347898544234) (lf 17249018049) (lf 17249018049))) (node (node (lf 99516339626117) (lf 7895909108658213191704) (lf 7305766418486741418004) (lf 99516339626117)) (node (lf 1499191) (lf 864785694911365164) (lf 1499191) (lf 1499191)) (node (lf 2040009) (lf 8265042170506912530496) (lf 2040009) (lf 2040009)) (node (lf 3211559) (lf 1130500273828397082) (lf 3211559) (lf 3211559))) (node (node (lf 103914386137229) (lf 900803496814116888) (lf 891806189405683744) (lf 103914386137229)) (node (lf 864796144030826654) (lf 1026919677798334516) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1603336999258325028) (lf 963880279876485192) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3162451) (lf 1130514569895690302) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1335443) (lf 1026906486007955484) (lf 828759097586614280) (lf 1335443)) (node (lf 1368229) (lf 963856087936090140) (lf 8191237178713918963774) (lf 1368229)) (node (lf 1646791) (lf 900819988146356278) (lf 1646791) (lf 1646791)) (node (lf 2023603) (lf 117656200757334) (lf 2023603) (lf 2023603))) (node (node (lf 1433759) (lf 109960491778120) (lf 828755799320117260) (lf 1433759)) (node (lf 1369155863667154988) (lf 1080949679992946716) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1080978823360086160) (lf 109958276907066) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3482023) (lf 1130517864806744072) (lf 3482023) (lf 3482023))) (node (node (lf 118209782161559) (lf 8412490000317058220056) (lf 891795194289324054) (lf 118209782161559)) (node (lf 135802505322647) (lf 94566456328236) (lf 135802505322647) (lf 135802505322647)) (node (lf 794653) (lf 963875879414054976) (lf 794653) (lf 794653)) (node (lf 3391797) (lf 138002668584992) (lf 3391797) (lf 3391797))) (node (node (lf 53330676293657) (lf 1008889885857890328) (lf 999913472794427424) (lf 53330676293657)) (node (lf 1153027620231151800) (lf 900818886621462580) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577847527) (lf 1026930674659786824) (lf 16577847527) (lf 16577847527)) (node (lf 3359079) (lf 138004683014238) (lf 3359079) (lf 3359079)))) (node (node (node (lf 10000343173) (lf 1116987274648551468) (lf 7305793433487435923464) (lf 10000343173)) (node (lf 1515657) (lf 864776897476165660) (lf 1515657) (lf 1515657)) (node (lf 12175256455500821782594) (lf 8486466144289054965814) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 7986798679) (lf 1117019159478976602) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812127763) (lf 117656804606038) (lf 7231799298206673846292) (lf 1812127763)) (node (lf 8855301943827497320592) (lf 810742499382820908) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1613973) (lf 117654858416186) (lf 1613973) (lf 1613973)) (node (lf 3162383) (lf 1130525561656688652) (lf 3162383) (lf 3162383))) (node (node (lf 1261025489527668744) (lf 819738700165857304) (lf 7305703369191469744150) (lf 1261025489527668744)) (node (lf 12953526453) (lf 9150593961442522431532) (lf 12953526453) (lf 12953526453)) (node (lf 123160269340830) (lf 8855446067257749012544) (lf 123160269340830) (lf 123160269340830)) (node (lf 3277119) (lf 138001058676774) (lf 3277119) (lf 3277119))) (node (node (lf 11476983971) (lf 8855473066865280729112) (lf 855785095410728998) (lf 11476983971)) (node (lf 14161600707) (lf 98964502839348) (lf 14161600707) (lf 14161600707)) (node (lf 2040039) (lf 123151745499212) (lf 2040039) (lf 2040039)) (node (lf 3252619) (lf 7010429355525432049672) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1188989885655097348) (lf 100064887128118) (lf 6124985642184786214924) (lf 1188989885655097348)) (node (lf 26941055131685) (lf 1035913683047907356) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465223) (lf 9150593966940080570422) (lf 5436465223) (lf 5436465223)) (node (lf 2105593) (lf 123153758896224) (lf 2105593) (lf 2105593))) (node (node (lf 29139004497941) (lf 1117015861950873696) (lf 936830091722489876) (lf 29139004497941)) (node (lf 1482805) (lf 94564040261676) (lf 1482805) (lf 1482805)) (node (lf 14967038103) (lf 1080989262411497530) (lf 14967038103) (lf 14967038103)) (node (lf 3490073) (lf 137998775877654) (lf 3490073) (lf 3490073))) (node (node (lf 87421711769747) (lf 83571339903000) (lf 765696601867157530) (lf 87421711769747)) (node (lf 12685058221) (lf 7084369478396991160372) (lf 12685058221) (lf 12685058221)) (node (lf 7181475939) (lf 963880277192048712) (lf 7181475939) (lf 7181475939)) (node (lf 3227975) (lf 138001058758704) (lf 3227975) (lf 3227975))) (node (node (lf 10773348923200854310916) (lf 8486276978811053899804) (lf 1071961176327831594) (lf 10773348923200854310916)) (node (lf 1026930679425286276) (lf 1026919679543509044) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676909) (lf 125352782102604) (lf 15906676909) (lf 15906676909)) (node (lf 3506559) (lf 7674521149379438624776) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1106053) (lf 83571944439832) (lf 6493992579054663139336) (lf 1106053)) (node (lf 56628540137507) (lf 7896026204447548293148) (lf 130855038550084) (lf 56628540137507)) (node (lf 44535120453701) (lf 8412580088802280210486) (lf 44535120453701) (lf 44535120453701)) (node (lf 16174948529) (lf 1008923971389489238) (lf 16174948529) (lf 16174948529))) (node (node (lf 2211918) (lf 1008911878707740736) (lf 828747003226963980) (lf 2211918)) (node (lf 16040468655) (lf 8486511165991677591580) (lf 16040468655) (lf 16040468655)) (node (lf 53331750395977) (lf 1008911876090232890) (lf 53331750395977) (lf 53331750395977)) (node (lf 1157561459784024256) (lf 1130485978969063432) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 6641530511650192507012) (lf 8486204919017992585240) (lf 8191237155624174780436) (lf 6641530511650192507012)) (node (lf 65424633159703) (lf 8265042159511796252716) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711950489) (lf 8855337980866691924032) (lf 16711950489) (lf 16711950489)) (node (lf 3326247) (lf 1130512368456482842) (lf 3326247) (lf 3326247))) (node (node (lf 846763051944411276) (lf 1026904284635693080) (lf 107764488110112) (lf 846763051944411276)) (node (lf 175926223028272) (lf 98964502691892) (lf 175926223028272) (lf 175926223028272)) (node (lf 15906676933) (lf 109958277054536) (lf 15906676933) (lf 15906676933)) (node (lf 3178845) (lf 1130512371275055172) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1089541) (lf 1116978478555529244) (lf 855785093397463048) (lf 1089541)) (node (lf 12416508041) (lf 1035913683047759900) (lf 1071971073274806334) (lf 12416508041)) (node (lf 1646789) (lf 963870381587398710) (lf 1646789) (lf 1646789)) (node (lf 1859795) (lf 1026943867054456922) (lf 1859795) (lf 1859795))) (node (node (lf 9731940489) (lf 109960223506504) (lf 891813890684928012) (lf 9731940489)) (node (lf 12953460911) (lf 1080949680932519964) (lf 12953460911) (lf 12953460911)) (node (lf 1728595) (lf 117653516156986) (lf 1728595) (lf 1728595)) (node (lf 3178761) (lf 1130485979237498892) (lf 3178761) (lf 3178761))) (node (node (lf 7895918115861830975622) (lf 9150359763266782461976) (lf 6272631657866327261206) (lf 7895918115861830975622)) (node (lf 9076653869361651925142) (lf 8486466138791496826924) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690034775) (lf 8855401031261475225664) (lf 53332690034775) (lf 53332690034775)) (node (lf 3359031) (lf 1130496975964553252) (lf 3359031) (lf 3359031))) (node (node (lf 1297089473536073752) (lf 83571340165144) (lf 828755800930730020) (lf 1297089473536073752)) (node (lf 1597507) (lf 8412616116499787612212) (lf 1597507) (lf 1597507)) (node (lf 15503777959) (lf 109959619362888) (lf 15503777959) (lf 15503777959)) (node (lf 3359083) (lf 6051162634893771505672) (lf 3359083) (lf 3359083)))) (node (node (node (lf 11074117765) (lf 1008905281637974068) (lf 7453376393276635529224) (lf 11074117765)) (node (lf 58827831877675) (lf 7896107269240841109532) (lf 58827831877675) (lf 58827831877675)) (node (lf 13624688778) (lf 963870384271835190) (lf 13624688778) (lf 13624688778)) (node (lf 16712130743) (lf 8456585306) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570256915) (lf 1080981567373705302) (lf 1071939184618553364) (lf 5570256915)) (node (lf 3557187619) (lf 819749695282135084) (lf 3557187619) (lf 3557187619)) (node (lf 47834326425623) (lf 126450683035706) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293455) (lf 137998641659924) (lf 3293455) (lf 3293455))) (node (node (lf 10268893321) (lf 8855256894083166552088) (lf 891813891356016662) (lf 10268893321)) (node (lf 16711622837) (lf 9150611975841031946284) (lf 16711622837) (lf 16711622837)) (node (lf 1843297) (lf 1026926275271098432) (lf 1843297) (lf 1843297)) (node (lf 3408193) (lf 1130517866820010022) (lf 3408193) (lf 3408193))) (node (node (lf 15235113123) (lf 1116976278525526040) (lf 936849888703545382) (lf 15235113123)) (node (lf 8338874188302428700867) (lf 8486466143189543338036) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876169) (lf 131948912263244) (lf 1876169) (lf 1876169)) (node (lf 3449251) (lf 8191020976244990836744) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1155211) (lf 109960491499578) (lf 7010429357724455305228) (lf 1155211)) (node (lf 1351106279510458380) (lf 85770363306012) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6375989319) (lf 8855464076158700388406) (lf 6375989319) (lf 6375989319)) (node (lf 2056429) (lf 9150621013826612281444) (lf 2056429) (lf 2056429))) (node (node (lf 10182836931262867980292) (lf 125353654730852) (lf 7674584206371291693076) (lf 10182836931262867980292)) (node (lf 1387137825643986964) (lf 1116987273641410604) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9076798001593970114710) (lf 1080990361923141690) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3277083) (lf 1130500273559961622) (lf 3277083) (lf 3277083))) (node (node (lf 86871821664394) (lf 8412580072309605793816) (lf 936833390257373210) (lf 86871821664394)) (node (lf 35738356244535) (lf 8264961099116549947444) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181459523) (lf 1035937872303718472) (lf 7181459523) (lf 7181459523)) (node (lf 3408201) (lf 1130514568956166192) (lf 3408201) (lf 3408201))) (node (node (lf 15369281699) (lf 6715425576528734748700) (lf 936849889374634032) (lf 15369281699)) (node (lf 47834058006599) (lf 864791188308705334) (lf 47834058006599) (lf 47834058006599)) (node (lf 1080995317645164718) (lf 126452293746764) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 810731504870522904) (lf 828747002958528520) (lf 810731504870522904) (lf 810731504870522904))))) (node (node (node (node (lf 1597573) (lf 85770967138332) (lf 6494001586253917896712) (lf 1597573)) (node (lf 1324114369164140578) (lf 8486322014807327686684) (lf 130855172767814) (lf 1324114369164140578)) (node (lf 1477224663142154308) (lf 9150449851752004452406) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 974899) (lf 1026938369899003990) (lf 974899) (lf 974899))) (node (node (lf 1433745) (lf 109960491532360) (lf 765688905285763084) (lf 1433745)) (node (lf 12819226791) (lf 1008892086894460956) (lf 12819226791) (lf 12819226791)) (node (lf 12396644407632502292552) (lf 1116998268757737530) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 3219847) (lf 1130494775062216712) (lf 3219847) (lf 3219847))) (node (node (lf 47832446984211) (lf 702645113209454616) (lf 1071971070456234004) (lf 47832446984211)) (node (lf 105015777091751) (lf 9150485875051465343020) (lf 105015777091751) (lf 105015777091751)) (node (lf 6376087579) (lf 105559156686912) (lf 6376087579) (lf 6376087579)) (node (lf 3391789) (lf 138004682457114) (lf 3391789) (lf 3391789))) (node (node (lf 14966579355) (lf 1116976278525280280) (lf 122058139484192) (lf 14966579355)) (node (lf 106115691421873) (lf 864790090541957172) (lf 106115691421873) (lf 106115691421873)) (node (lf 1892455) (lf 8412724213885960978504) (lf 1892455) (lf 1892455)) (node (lf 3440993) (lf 1130517868967493702) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630585349) (lf 94567328743468) (lf 936849886690279432) (lf 4630585349)) (node (lf 11879620745) (lf 85770363158556) (lf 1071971073811677254) (lf 11879620745)) (node (lf 14027399305) (lf 1035927976699068470) (lf 14027399305) (lf 14027399305)) (node (lf 2023543) (lf 1117015860944044122) (lf 2023543) (lf 2023543))) (node (node (lf 14026940553) (lf 123154631229516) (lf 7231979437793722482700) (lf 14026940553)) (node (lf 16174686381) (lf 7084360466799689891884) (lf 16174686381) (lf 16174686381)) (node (lf 12470404365078690807826) (lf 126450682921018) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3293449) (lf 1130494775330652172) (lf 3293449) (lf 3293449))) (node (node (lf 1253401) (lf 810731501850624024) (lf 828753600967917590) (lf 1253401)) (node (lf 106115288719541) (lf 1008900880974168108) (lf 106115288719541) (lf 106115288719541)) (node (lf 52232909938767) (lf 1026926274868363328) (lf 52232909938767) (lf 52232909938767)) (node (lf 3522871) (lf 1130511269615927332) (lf 3522871) (lf 3522871))) (node (node (lf 3422855203) (lf 9150593950447406153752) (lf 7231979450987862016036) (lf 3422855203)) (node (lf 5033746499) (lf 963869282075770932) (lf 5033746499) (lf 5033746499)) (node (lf 135805726941351) (lf 117653784674380) (lf 135805726941351) (lf 135805726941351)) (node (lf 3285391) (lf 7305541231908302716936) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221798021) (lf 864791193341919286) (lf 7674755336560062316552) (lf 13221798021)) (node (lf 1342130966965354539) (lf 8486403079600620503068) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 44535388921869) (lf 100062672404534) (lf 44535388921869) (lf 44535388921869)) (node (lf 1117028512710705334) (lf 8486529217773582450784) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14161191059) (lf 125353654517850) (lf 7305604288900155785236) (lf 14161191059)) (node (lf 3691405331) (lf 819749697295401004) (lf 3691405331) (lf 3691405331)) (node (lf 12618104422856248672326) (lf 8456454202) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3227925) (lf 1130500273425743892) (lf 3227925) (lf 3227925))) (node (node (lf 12416393353) (lf 900803493190123544) (lf 7231979443291280621590) (lf 12416393353)) (node (lf 34638576050203) (lf 1035922480751755308) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510223393) (lf 1035933474525855808) (lf 6510223393) (lf 6510223393)) (node (lf 3547567) (lf 138001058709546) (lf 3547567) (lf 3547567))) (node (node (lf 55528357404707) (lf 6715389547731715719196) (lf 7305793449980110340134) (lf 55528357404707)) (node (lf 55530505183301) (lf 1026919677798596660) (lf 55530505183301) (lf 55530505183301)) (node (lf 2040009) (lf 1035951066443415628) (lf 2040009) (lf 2040009)) (node (lf 3187075) (lf 6051207670890045292552) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1155085) (lf 123154362794042) (lf 7674512144379207122956) (lf 1155085)) (node (lf 97318390243469) (lf 8486466129995403804700) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730831) (lf 9150620988537844842550) (lf 16040730831) (lf 16040730831)) (node (lf 1941693) (lf 125352782151780) (lf 1941693) (lf 1941693))) (node (node (lf 10537312403) (lf 9329164394) (lf 7305676346494193844244) (lf 10537312403)) (node (lf 103916265447573) (lf 7896071249239915102252) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761433) (lf 136347495776314) (lf 1761433) (lf 1761433)) (node (lf 3244321) (lf 1130514567211335702) (lf 3244321) (lf 3244321))) (node (node (lf 2214830107) (lf 864774699795087384) (lf 891813891624452122) (lf 2214830107)) (node (lf 1432179870104240182) (lf 9150404814656219037748) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 15504007363) (lf 109959619117128) (lf 15504007363) (lf 15504007363)) (node (lf 3195211) (lf 138001461477438) (lf 3195211) (lf 3195211))) (node (node (lf 12148121765) (lf 810733699934355484) (lf 7674728336952530599984) (lf 12148121765)) (node (lf 12027664488512367419458) (lf 100061598400566) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1974385) (lf 1117024657037197388) (lf 1974385) (lf 1974385)) (node (lf 900803497418096664) (lf 738665108095631368) (lf 900803497418096664) (lf 900803497418096664))))) (node (node (node (node (lf 1597575) (lf 85771235721244) (lf 7674593206973476683784) (lf 1597575)) (node (lf 8486322024707295297670) (lf 819740902544556060) (lf 130855843856464) (lf 8486322024707295297670)) (node (lf 13490512069) (lf 900819987072614454) (lf 13490512069) (lf 13490512069)) (node (lf 1666396739890462770) (lf 8855473100950141190230) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1695883) (lf 1008916276754251848) (lf 936825693675978764) (lf 1695883)) (node (lf 1450033) (lf 9150611967044938924060) (lf 1450033) (lf 1450033)) (node (lf 132506252353743) (lf 109957203165242) (lf 132506252353743) (lf 132506252353743)) (node (lf 3293443) (lf 1130507969201946632) (lf 3293443) (lf 3293443))) (node (node (lf 1252047979033059346) (lf 774702703892070424) (lf 747680004065984534) (lf 1252047979033059346)) (node (lf 105015642841239) (lf 1008900880974053420) (lf 105015642841239) (lf 105015642841239)) (node (lf 794715) (lf 105560230428736) (lf 794715) (lf 794715)) (node (lf 3260721) (lf 16845832224) (lf 3260721) (lf 3260721))) (node (node (lf 999903581552459926) (lf 8412679151501408124952) (lf 999906875724562464) (lf 999903581552459926)) (node (lf 106115557171377) (lf 864790091615698996) (lf 106115557171377) (lf 106115557171377)) (node (lf 1612353544697692198) (lf 9150593976835685220424) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3424613) (lf 1130525565817438282) (lf 3424613) (lf 3424613)))) (node (node (node (lf 2483200005) (lf 1026915282100977708) (lf 7305766411889671651336) (lf 2483200005)) (node (lf 1351817) (lf 864776896402423836) (lf 1351817) (lf 1351817)) (node (lf 50033081294923) (lf 100064014467126) (lf 50033081294923) (lf 50033081294923)) (node (lf 8121147447) (lf 1117018059967332442) (lf 8121147447) (lf 8121147447))) (node (node (lf 1543675923) (lf 131950724382796) (lf 8191246158425383026700) (lf 1543675923)) (node (lf 12953460881) (lf 810742496966901804) (lf 12953460881) (lf 12953460881)) (node (lf 14430134467) (lf 8456339514) (lf 14430134467) (lf 14430134467)) (node (lf 3244301) (lf 1130507969470382092) (lf 3244301) (lf 3244301))) (node (node (lf 18143619751945) (lf 8855247886883911794712) (lf 6494019608349008805910) (lf 18143619751945)) (node (lf 106115288719513) (lf 94566456442924) (lf 106115288719513) (lf 106115288719513)) (node (lf 12913153249393756520526) (lf 1116998268757950528) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3473723) (lf 1130525563267301412) (lf 3473723) (lf 3473723))) (node (node (lf 11208532131) (lf 8855464059666025971736) (lf 7674737337554715590692) (lf 11208532131)) (node (lf 13624713411) (lf 1035926877187440692) (lf 13624713411) (lf 13624713411)) (node (lf 1892581) (lf 117654858416204) (lf 1892581) (lf 1892581)) (node (lf 3457393) (lf 6051198663690790535176) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1630343) (lf 963870384875814966) (lf 5534689831825006821388) (lf 1630343)) (node (lf 95669055742090) (lf 963856087936237596) (lf 95669055742090) (lf 95669055742090)) (node (lf 44535388872717) (lf 8412724203990356328502) (lf 44535388872717) (lf 44535388872717)) (node (lf 25233924214) (lf 1026943868799320160) (lf 25233924214) (lf 25233924214))) (node (node (lf 12013756563) (lf 9060728922) (lf 101165002129428) (lf 12013756563)) (node (lf 12148170899) (lf 864785690750566444) (lf 12148170899) (lf 12148170899)) (node (lf 14967038163) (lf 1117015860944044090) (lf 14967038163) (lf 14967038163)) (node (lf 3227927) (lf 1130517865612050452) (lf 3227927) (lf 3227927))) (node (node (lf 1270046982634954770) (lf 1035911484024504344) (lf 8191237156723686408214) (lf 1270046982634954770)) (node (lf 1414162721943142426) (lf 9150666019036560490540) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 17248821457) (lf 1116998268758081600) (lf 17248821457) (lf 17248821457)) (node (lf 3293509) (lf 1130514568553513002) (lf 3293509) (lf 3293509))) (node (node (lf 55528357404677) (lf 7895981168451274506268) (lf 8191291208715307974694) (lf 55528357404677)) (node (lf 13490495683) (lf 98964502954036) (lf 13490495683) (lf 13490495683)) (node (lf 199018786078762) (lf 123153758814284) (lf 199018786078762) (lf 199018786078762)) (node (lf 3383707) (lf 828744803935240200) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1207006484530044932) (lf 131950724382778) (lf 6051207673089068548108) (lf 1207006484530044932)) (node (lf 8707709976289488486564) (lf 963856090620674076) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966972615) (lf 100064014712886) (lf 14966972615) (lf 14966972615)) (node (lf 1720444884563509310) (lf 126452293779558) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10537345173) (lf 6641530511643681980440) (lf 882806691967041556) (lf 10537345173)) (node (lf 846777897163571348) (lf 8486367059599694495788) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 16711868617) (lf 136347898544186) (lf 16711868617) (lf 16711868617)) (node (lf 3227941) (lf 137999044313114) (lf 3227941) (lf 3227941))) (node (node (lf 2214830101) (lf 8486403077401597247512) (lf 101166210138144) (lf 2214830101)) (node (lf 864796144030826654) (lf 98961147248692) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 55531981545509) (lf 8486466154184659615816) (lf 55531981545509) (lf 55531981545509)) (node (lf 3211601) (lf 138003608961118) (lf 3211601) (lf 3211601))) (node (node (lf 15369412773) (lf 8412526031313100505116) (lf 909831590682116158) (lf 15369412773)) (node (lf 12027736550504854511682) (lf 100062672142390) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 17248952559) (lf 1026938369496268886) (lf 17248952559) (lf 17248952559)) (node (lf 83572212580376) (lf 101164196823048) (lf 83572212580376) (lf 83572212580376)))))))
set_option maxRecDepth 524288 in
private def p39809 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28c9628eab070a3c5c1cc8f2b25b24c247ba438396563d9479583831eea0e641c0830706320c5c77e8f53037208d412082111e823aac3828035027a4b0e34986af00c90e0e5958f650706099c7a082691d92013c03792db1e5608ec755930902e2021404a87bf02d60c1c18c83171e2e3bf47a980c703724b0a984d309033a06640ca8fa71dfa3c5c968813d261b031c047930b8d8e1b2436586930d2e1a6c37986eb0dbe06ac0b0852f02354c261c4838506320c5c1c58efd1ea604f40dc869ca603065496252db87062cac7b28097013a029c14b828d1ea63dd40dc826704d23d04764804f010a05c496d838107163cac979823b1d554bce34e8137027e04f47718efd01a204b234ec1a90de61bdc37c86930d361a7436387050d661c7c047821300d60194154859707e2123401b8f9b1f4a151c7c952db96563d941c1828d1eea099c7a082971ea606e418383191dfa08ec7558f2b259b084438286930d5e4b0c09e92c780020192961c13d0232084492ac6e10f6e1c2a928c119167f0194425c6db10771f5c35748118dea1a963ec86d487070e0c40886a507024b1c1c18b3f10221a941c2829707022cac7b2862d0c420db477e8331259a0d143218b3d0cfa49449264811907618ac3108095033a06640ca8fa71dfa4b6c7d0928310211a961c5838310761a92408cf9b09de134c594438396563d94408884b25860e0c1c586a5a6024bca1c1c381258e2cac7b2881125860e1414b838116ba2bc435283830c5a188477e8331259a0d1419c84b116c62b1c31e924d059a49543e487df0f854b0e3158621033a06640ca8fa71dfa3c5c28e8fa125064b0c7cd52f3a5e64c1e1cc8f80a5e70e2c7ba92f3033a3e9c96892e8a5e719c433692f187124b7e19e83aca58713bc2698b34965701cc9784811a5e60e2c59592c325be0e2c02d8389060e0c8c7a981b904221c1438486930d361c64365881105463dd2408c2bf10224c160568463011d2046795867100de01c4764818d1e2e05d44085303a5ea084297fc6cb011d4bce9798b2ba5863bf45958fa726060e1405582930a9a3d9426592cda5fe02f406392cca6074b0c1c5930325bf025c04e92dea6074b0c982526d80ea49b2595cefd258614e4595851d1e2e01c40b792f1017a3d9497f838b26064c161c4833d1f014c0e0389301812e4b7e055828d1eea4b7c79552ff87020e141838297023e3d4c97ec6e30372084497dc6a10e192cae29885390a5a4b0c336862b0c423e8403a928309de2cac28b8f1702de00a422884710ac14be628e844d1f414bde3f087b18fb61ec297ac70d011e1a8436752f3a58e0e02978c29304bd4bae03892eaa5df06e410852eda58e3bf2975c0d902dd4ba615192e7811e4b9638c92e38fae1b1a970c2a30e321a4c363808f08ca119c96752df85461c6438f86930d3a1b1c37c808f25a23e9c2a4854f035a05c496c816b1e2d4b7611c83aca5b73c5c79592d90ce214744f0818d0316013404452d982e205cc0ba8ee31d924b5e0268084a5a311bc23692cf9f364a0c7d04b5b8142028c1c447bf812a1ab604b83888d4b17342e786a48d4f1a9c3df46a5a59e2d8c5ad836d162e4b4475585cb0b7e2d7c5aa856d0c8219f43ee87e30d5a1a943dc87ab0bf2104c2ce52d1848e3e02967c36d24a64b4431d92cea5ab025c05a92d3875a0e12968c36d24a64b442e58b60a5a3196c3e686a50f7a0db492985cf163217e42488b26a59f16fc5ab52cda58a3c5a965c1ff25014b16038816e87070db45a88383169e18e433e87dd0d5a1f2496252c9862e3e02963c3191f014b169548b508707140c4f243818706029c1c052c3833a06547d385171e2d1cde14d85f501520e12355c6ab0e6d4a6694c8738839707240e58634a5834a9495fd2b10fb94af631d865aa57718e433f5295a52a1ce295cc2cd256f197c17692b58f961c9e3ed8726a5671f343528751071d1e263c492b18d5a1f2432f52af8c8e0fcc26b52ad85b60bfa955c0e305d94aa631c865ea54f49c4016474d8d5a1d32952c6450cfd4a8e0d38390a5431ab43a68390a53f0e44189929d8e9a1cbe3ef872e8e531ca41c886a50ea14a6e3ee92998fbe1c9294bc2cb05d948de1f992369643045418949e59682149459046e78a4e2792354c6a90dcd4a563ef87c8a5271a943998312a5231f7c3c4528fa51a18d2162c7cf0e510ace16282b301594a3601380290af54a2e08a84d884b70a4c12d5289852209723acc3db001a1d643eb8690a50f19ec2fc87978fba1f7c3dc44ad8f9a1f3c3cb44a389460264256528585ea0354087528380ea11e41e28450a5030d1c93fc36105f949f638287d70e3149ee1b18678a4f31da493bc7b70dc149d62d285ad0c6949ce04f80a5005949c60e181c50c6949be02f8479080549b623d8450a4d710dc0365269890602b2933c76324cb1f5c3be5263851e17ca930cea50a3a3aa2225c075077e112a2a3c47300be10741de84048a87151c0548542885b016405b842d00d9112e238844aa4bf08240fa802ca4bb0dac33c525b86ca19e292cc65d0b06495e3e5879d8fb61e7292ac5670c3d494e31c865d0cfa49463e4924f8fbe1f72926c63d0cbd492e31f865ea49312ec25e802ca48f0a842fe524585a60dbc1ac5243838e0a4410f5241891e48f291fc491092a377291ec3f3082d) (ReplayFast.packedGroup 6 0xd7416c82d3059a05aa369d3d3003105ae0b586d327ca3a4478493eb848208ec78382671e011b4e1328f0b1d3e4bac77993eb1d7e4fb476c8f2102724bac77993ed1db2046436d86e10fae1edc369870b01d64bbc01f8f49044a3cd29f5c26b04d23cd411b8f6882d74fac7858f2125d63bcc09e816aa5d7064c975416ba7de099403286af0d621f5c3ec87050daa4bbc7a480eb1d7e09ac1348f3504423da2075c07127da3b64075817102d605b404a801301094fb603893eca7df01c401880331d7e3b649f6c0d3030205b29f5d3e727ca4fac1c280a9033206747728f151dfe04f408c86e10f6e1b34047846d27163c429f5cf0927d30cf41a38b72a7cb4f9c0ca93e507094f9e14d8018a7cb0654975862d0c424bc416082af07320e2419893e3843a17b400c52f1832a19c4336801905364bc296fc1950ce219b414f801905364b7a9f0c2d306ea0d6a9efc13d02763b3a9eec29b279b11dc9afc6010be11f763ef87dd25754d3636a87d90d614ac6166835b25621ce296ac09525a949869308e90a5a74f3414f86710cda4d7c9e6934d053e006414d86710c5a1884336833103324b4a9edc5a90be94f6623b80aca7af3d0c10881b3047e3cba9eac4830a914d3614f80190ce219b41d693d2a63f3d8c7ae934d263d4f4e1c0821d0e6d4ede237846d276d4f460cc831907114f3e0699300a5af025404d92d6a79b006414d93b1279702a49e4c5f50b8a17c29e2c05b03324f129e3c5ed0bea17dc23182a6a78b0c6409653c39ebe4a0c7ae5339a6724bba9e0c7c70e114efe09d8118a77b1bdc9ddc7c70d654ee675292831d454ede7a692831e954ed6047933b023d4ece26584d30a9a3d429d8c385067a0e229d7c0a907114eb61a8834307014eae17593a9a56a1972966c0730526097c131826503624b329d3d34305494e9601980648d7b1f6435e53a3a6c2184a9d0c2671e7608f47bd539f860e4bba9c8c06f27214e76927879aa7373e5c9aa8fa2a73302cc9cbc04f01094e560dc93652727095438387d90e214ce699c8708a72302cc044538fa6ca3d429aac47f26a94e360278088a71701d4226538982ea023c03e93878d8e1f5c35d538580a202229c1c4c703154e0613682a4a6ff01bc0228084a6fb06cc97ad2f504254dee02d867126f601b40a4818aa6f719c49bcc045008e063a9bbc07508e211329b0c47126c14cd697a93648d471db4350c08f0d461b42349c7050e1a1a4c35086af0ed64cd29bac00304254dce1c4830726e34bd410a5335a66a01a29b7c7c70ecd4db613a825ea5cf4b9c152536b8d261b1c047536984264d9e0d88262a6cb06e4109536384ca02229b0c06f08994d7611d935ca6bf0eb41c0535d84fe02229adc3b709a60ffa9acc5d508094d5e10892ef03623d541498262a6ab13b42a653539ede4a0c7b65351a5063e629a7c6df02314d3605e80c726023c129a5cf0f25063c429a4c06500020462153c2a7011d4d1e03d82a3268b1af49a1c7d90e354d0603a847101594cfe99d808ea66f4cdc047533d8f8e1b7a99dc6df26731f1c36553378d9a49dc08c42a78d9e0a9c390c6a10e414cd600283f8a66701bc04453319e66099c7ab532f8fae1b6a996c06f02e205cc042804d1da14cae01a9329827a4c9e0329325811e4b8e97186aea63f134c08f530d889a3dea983c2311ead1bbe3db86eea5e7095434bc7110d2e4b26364808e9e6f3cdc74a84111e710066338866f00324c3403792c905720a5c979827f260b071c13152f385723e0434dc399062e0e021c1d27d05450ae69648f411ea606cc986806f05724bcc7ba828d0d360e241c283070732084438487c707061b2c982469b80324c341398f65033a3e9c968808f0d961a6c38492ef060e4c1c1c052f3a5923d047a981b300320994338866f053e09fc9668293261a01bc131801d0572118c96880ad033a3e9a966c08f25d21b2c1c5869b07021c241838210a5934c3400c826504ea09dc7b28f75259a06747d392d1011e1b2c34d870925923d4c97492ef07160c1c1c052c9a59a4c3400c82771eea06747d392d1011e1b1c349871904ca0a8c1c592c907014b3698692cd02e2013c15c92ed80de021a41dc83b0e094b3679592cd264a3aaa966d30d003209d47b2931f052e3d4c0dc80a304ee3dd4966838107164bca966d30d003209d47b281b9060e4b34976532584763e02991c7d70e094c7e986801904ee4c66338866d25bf0e2496f8384a61b4c3404d9322a61b3b2400c93191e5619c4337931f050a4c8c0ce8199032a3e9c77e8f1702ea4c3409e9324a61b4b44986532380324c641469322a64b08dc7555323a60e0e12990c7d90dd54c7e764801926323cac146826504e2098c7a08027005600ec9808f1702ea01ec35d86930dd24c7c1c280a9033a06642288fa71dfa3e84063851d02c14c7e00c9307263319c43378283050e01cc149931a85730064338866f0122025404b838505724c64141931d850e4c6e0e08262a633006404a8097070a0ae47ba838b04ca02cc9708fa4a62f1f5c3b15315811e4c4e37593118fb21b2200cc0191f014c3e37981aaa617031c98552d58ce219b496a5309870a02b41c5846303524b6e04792e30de54b66038816a96b74b640ba806f1d910e0e316862100b601741988b5a80332cac7b283830032006c02c80930142)) (q (ReplayFast.packedGroup 6 0x4fa63e687508d431a843c24291838e0a4413153e38f261a7a9d3d2eb01524e4e2f88efca5c7023c9718066a69b1edc36652a18c0a17c2707c3990701210e21284a68e734a8439c47cd8f9e1f32369c6cf011d0d7678592eb1de50ae69758f0882d70b3417640eb81d60ae40b588430da64bac1ae8f691de63c8470780a70152065c7c593931eb2098c01581c108a23cd47c3846d26994e4e7c685f10bea17dc2cb92e7272a11bc7a485b91f09383e975835d108605bc0139393274e3e347908ef30c4219b431593c908ee120c2408f891f1615847c284ef0aaa134c70753a79ed23d6405593e305323d249ca81b90b2e09542f587110bee4e9a9f1c29d27a708c47bb539384c60a547c6534da6563ddc982c2471d3d4b7e1118f769657098c7ac435da5d619c4336835d1656210c338862d0c4219bc19a832f04364c14111833d04fe4d321aec8430ce218b4310866f07164d3449e8335065e086c982835c8da705ac78586d325be24f61c588f5127a33e296fc66d0ce20ae40b58f0b0da62cae1d48b2a8da71b4c075830704363c0c96f82951e2d4d365758b5d06e22c0296fcf0525a706e49c992ee965723d464a48438ce219bc039806f0506210a369c6d31dfd1c6e977821126ce3c12369c16b05723c1c78580eb071a4ba423193c91e2d05ae15c816b25a63c1a1aec22304fd0ae6075862d0c420d749f392df01d60d7415c838107323c2215cc0eb06ba4f9c36982b505822cac782822d1e064e542cb85ed05711b4e075835d27ce18b4310838503321b4c121833086bb0d7431686210e363c2c9a682b511ea090c9fe534d8e363c2c1ae862d0c422d741b8837516022b5c19e93fc91eb23d41b783751ac123d663f837118251c6e121871a8e9b0e3c3a687388e374bac1ae862d0c420cbc38d82b516ba23d456b471b8c5a1884197835d0e36304c6b088f586ea3dda38dc62d0c420cbc1ae8f7706e20dbc63f435d8c5a188467c8aeb056a0aac64a835d27e24bac121832f26990d761c2819511e903ae316862106ba1c6c9f380eb25bf4bac5cf819527620e1419882c127c503ae38d835d01d623d67848eff27ce4eb412093d111ea258238dc35d01d61c6c9f8493d86e62ffa110c22106591c6e67c862d0c424bac121832f17fe4fe496f8c9486bb03ac67c862d0c4224f438d92eb27d24f4c7b493fb06ba32529fdc6710cda0ea29e9c6710cda4f4c1d48c94a7e74ad417553d3a7d24bac67c862d0c424f4c1aec37306ba2ffa9e9c265260e4bac7798f5927a6099c1348f491e6a3afc0dc823b27da096474f8ed90e264fbc09d93eb8f8e1acc03253e9a5d633e4338862d0c4219b41d2832f192a4d365ff92df86e63dda38dcf091e0e03ac43e826525be025c38d8f0104ce09b47828eb104c20054044471b81d624f478392df10fa0994111934d1e0602ac7858f0719f23c1414e81b904b21c4c38887c70fb21c2438d92ef26ca0dcc2cb92f1855217dc2f552df81d621f4132825f1e0a099c11e8f00927b099459593e702d63c1478493ad27a24fac4b08eff11eb3b9409e8e9082d74f9c0ca92df27623d9a075c62d0c4205ac9f380eb11ea4bac5cf819506620e1411692f091eb03ac784453b8c8614cc33f42d98e6e0062075c16b27ce099459580eb05b21ce43ef872527624eb49e88195033a3bfc7728f051e2a4fac748813d13a225344d483390a7624f499588f682d723d40b58f69048623d47bb416b81d623d478592eb1de609949838f5905b21ce43ef872504ce09a475f93ed1db202fc0b588f7859a0baa075c8f505b21ce43ef872505a603ac47b53d3844608a479a82671ed103ae1838b9f04ca4c1c7ac92eb1de63ddc075826704d63da475f82411d3e4f4c05481971f163c84995846d27cb4e2c7c353d381624bac779807102de006c790932b08c602b41478f8ca60f01c498340eb9eee01c41328f3505d608ec11a8e9f1ed203ac75f82691eb24d360e0826081d74fbc9758ef327da3b6405f813b274a4d340754b9fa7ce2dce0ca838891ef0b4c18388f505b21ce43ef872504ca3c2c59593e707020e2478281991dca3bfc78493ad068e0e649f58f071d22099c09e82eb127923d613286710cda0db49f28b73060e0dd41b788f711ea35845cf8f0504c2097c01381c7014e0a2478183a506160d440968ee4973f23dc13292eb173e4c1e130825f004e31f605392c4973f3bb418593071e852dce9f2836d05b21ce43ef87c904ca19c431686210cda2e7c1b88b7327f601c4975832f18260e94157825f1ead2e7e9f2836d27a64bac9fd4b7396e60cf41a28d612552357a5b9cc7f18260d4c9548c7c85b318b431082d906da4f941af82d3059a4fec97593d306e22dcc9f9822327d20cd46094b738c5a18845cf93e925020cbc5b94b9f8ce218b45cf8c1306720bf29fdc2651e0a01cc130825f002a070404b82891e023c1c13680891d614f969f293fb047a3c229fec22d06594fee78082671e0e4fc61218f08a7cb0db49f2837506de35849fc86710cda4fc29fcc6710cda0e9a9fbc72d0eae1f5492553e5a5d60db49e9837127c94fd631c93a8a7e74bac338862d0c4219b49f953e5a5d619c431686210cda4f949f9c32f074e304a9f2d2eb0ce219b49f28c1327e3090c1d453e58c5a18841ae53d38c5a188463f832f06bb08c419a42d986b6) (q (ReplayFast.packedGroup 6 0xea413f82f916f60bb439687570fd219ec64c546f84ca507413a8f451e5a51a601a82a300ca4eec38e5465a8c63adc79b8f03274e04f4053809b0352506c37c83570f6e3d0c38f825f283a09941518f44a8c73cdc78193a7027a029c04d81750352506c37c83570f6e3d0c360825f04ca00c403d54538152029ca0e8f4306ae506c0b98ed325ae0aec2f88f52a837031ca31815e846b3cdc09e80a9014219c4336830b1e163ddc59580c7283605c4a3281a907521bdc37c87c70f6e1a6435986df0d9a046c04784cb046a019c006840d07de0ebc2018f84846b00d411a8f34a8370c2ca0d53a787164e9c183838128a60c2ca32941ba8ce3cdc78580c70222067c09e946900ce1abc3eb86db0236132c2a1854f283551a604a809b005e00c40438ebea8373cdc78580670d661f1c37b941b03552cae053809b036206e4595546782223cdc0cf840d28d2519c7c45469882651a4a36c4e31f09519e79b8f0b018e04440cf813d01520254a33811b0db61f5c379941b0356153c252541b812a026c0b981751db2506c75f54678996156c2a154659e6e0c1c1c0830b1e16031c088819f027a05c4a3381ab0dee1f1c35986df28ca046c265854328d251ae2ad8f88a8d3103405480a1082610547c28f83077a100aa33cf37060e0e041858f0b018e04440cf813d015202542a785430996046c36d87d70d5e519420684e31f0a104c2528f88a8cb04f403554638dda1bac3e387d90dbe1bd408d81ab28c3132c2a78542a8a70e2c9d38307070204f479b86711e920dbc1b98f4712ce514ca2ac1550315514e79b8f03012a026c51b817302ea3b4c75b941b809a021a9d3c13d1e6e3e44781940b0dc21edc36693a7011d4fee01a8064a74f4edc7a8819d1e920e34a0d8f44a69f165c2fa53299eca09c47a04f91827a494279bc197274e3cdc9948f509e6f02a4053809b1f22515ca098f3728a64fec78d813d011e1b2ca2a87c700024d3aa2ad45328263c6c09e92c2a7f7514c975809b28c64fec09e8f1f28c23b3c01880d3011e05b436381710fae1aec03d826928a9518e79b9453264e000499b54619d664fb47675435a70e01ea7c8cf3728a6065c0ca8f8b1e523e4404786c70d961f5c3e386f30dbe50d41c68f7f04523dca7c8d413032e3d8ca298f29027a02a4053809b28c23e7c94184511f3200a41df846702da3e447d18fa702e200dc20893610be23b1c302940f04d23dca79bd453274e065c05480a70142026c1838f371ea23ca4a09813d1ec63dfc1118f3f006a06d499580650d5e1f5c3b1869128c23e7c94184511f3200ac1d783bf043e00347c88597022e10441fd54618152029c2358f991f4e517e2dc85f49e6f3cdc994545d871a4ba2994d3a728b64edca2993291e31516e01880331d6e4fb47694f378152029c04d8f3728af11b423792d10bea16e42268f949e6f1a8c79b545584523c7279cc38d05513cdea29945528ae089c054809b00c23cec94184511e720ebc1df84d31e6e0fdaa2bd453265608c478f5455860e514ca2a94570b2e4d6ca2c85b91e72088c7bc54599e82088c7c054578152029c050821f0bea06fc7a05455a8a602a405394550bea165c9ad85b926563c8aa2ad32b1e55514e97593a71dd6513c77e54518aaa1272a27c0a9014e500e2d585f4a74f065c97593a728063beca1d808f0d961f1c3849367814e026c977821126ce3bb2a01d3a7032e02a404d9251027a3ca4a26870d0f26500aa26c0a701364bbc108944ba6ce3c6a928d3490f261c341088007000649429a4c6b70dc64d22a24d4171e55511e3018f2aa88b31741b88bf6a8833c949418f22a87f05c40d554398d9a1edc3a35435813604f408c81a9017a50e29d3d435032a4baca1f943125d63b9c0ca8ef3071a065c77d943b014e023c36387d70e320aa42fb93a6a87f4bac0cb8efb287602a4053809b011e1b1c3eb86bb287e3abc018944127f63b2c069816d02e201f42268ef708ae510e77c92a11df95106975943f1d5e00c40cb8efb28764c9a961d2c30d8d50fe97581971df650ec773808f0d8e1f5c35793ed1d9650f6019813f00c950ee236846f1dee4a0c77a5435832a0c2c9f78f21027a019435787d70d8e50d2a1cc17102d950de236808ea86b06540cb8f8b0152026c047846d286711347c354319ed20c2c777542fa5b219c4038816f01a6064405880bd02e2046436d86e10fae1edc37986cd0356023c2a7807102de006c23180ad0a920a3ca16d2d11f4d50ae1468b72a623003404793110d291c563c98714a6373cc47aa8073263550a676a8f6301a25092a11d4231e2d09c60e08270a84f02ac255542580b6066c273812ea8470d5c7b2475d8f8e1d72a10c1c10505507e3a5876ca83b01bc139825ea837118c7a99419851e505e30185f0a70f4e1c047531386ae023c989815ea4cb023c24e92650d8d50567aa83571ed1504e0398290a72f4fa41c94ebd82e205d49cb8ebc84e301cc1388260a7f704ec9fd5411a77a06a2768c03100663b4475693971dad503e03d8067281b4eec35f540b818e0462a04c35704a5501e1468384a69b4d34047540586e20e3aa01c6cf011e11b42268f24a8031f8439dc7db0e754ffe0d48119267a1bda9fed2c501a64bac9ef8ecb27f704fc77353f98f0a1d2c36253f18e2a1b0e3c986c2a72f01bc0588277272d) (ReplayFast.packedGroup 6 0x64359838d27a51ace11a819f0152029c2f880190cda19c41d486b328263cdc3378f8d1e2e3d94a118b2b191a325414192e925c2110c7d293611f411ace05480a70be2067ca098f6504ce5162350c13d27fd08d60cf94130ce219b433786a1046a00641d486b3044e09fa766c13d28153ad67cd846b1f411ace79b819f28261acc09b813d027e3ad47748f0104ce3b32774d4291dd93ad67c5819b1de51ace2fb8f37033e504c33886b325be3ad40cd80770062063477482691e023c2c779946702ea503a780cb2b1e2d3ba63388f3700ee06340cd819f28263c147ac8eed02ea0e34063941b27fe0dd452546b3806a019435987c70e3a0a9479c82671eb13ad60cf94131e6e025496f819b26ce3ba479a8f011d6a4cb4797835728354d9e113819e9d9b067c766819b25bf3cfc1118f7e9d9b04f477482231de12cae1c6835715bd1a860cf80a9014e026ca2b85f7033e504c11a8019011e1a8436387d70e323ce496f46a1811e4b9c36387d70e323ce47ac82671e6908d6a27819f8152029c11a819f03323b342f885f70d423c647a48f51276e023c36387d70e322cac79c8f449657512c76646a1814e3b3411a809b16561a84794944b1ee60e34a2281b10372098c7b1534b88da11bc9a546a18152029c76685f50b2e1a849b392f508da11bca205367814e026c0d881b9274d1a8659580a9014e3b342f885f728964d9c35092e5811e0e3497282a8a6cf02a405385f5013611b42379351071a51140d881b904c64f0a9a8c5a91ed91a8676680a9014e17c49b386a126a14d9ea238f1ca6a302a40538ecd0be217dc2fa944b0b5218047b68f710aaa4c36209849ca5f30d5c6654b2b8152029c76685f50b2e067c0cc823516563e2c97a92d788da11bc7c392831f093b360cf8199046a3cdc05480a7013619c43368f531e2e3cac7c68fa725a2023c36386cb0fae1f1c35786fb0e123b347b2826304be00ac0d881c104ca11447a08fa1006a147497a821100d2079c2cb8307081a15f47c08d410cd61a742ec82c107513b3679b8f1725a2023c36487d90e221bac054809501360d5c0dc825304ca2d6c97c81629d7b4d447cf46cf884e10120cfc19f046a3beca1d8eeb0d9e02a40538efd0bea1d162cb92f4846b067c0cd819d1de63b9c11a8ef1071a090c7774235833e066c77586cf0152029c11a82130b2e17d477e46cf814e026c0d881b904c63bb211ac19f033606747798f371dca3bac11a80a9014e1c143eb87190d9e50c415485f727251b3e0cd819f0152029ca0b8efc846b02a4053809b26ce1c3438287090f261f5c3e386cf0e321d14047837706ae3bb4131825f0056099422882a31dee3bbc2329442833f18b43108111046a3af49868ecd06da0cd41b681111e6e067c05480a728920c2ca26836d0ce219b41d4869d25ae304aa1cd439011d4eb69d68214a89b3cdc77f4ecd9d9a08d4790544b8152029ca0b54458152029c2fa85f10b2e17dc10993ada4fa0aa2766c235275a3ca49868ebd1e6e3bfc76680a9014e026c78f83991e3a3cac2fa85f10b2e17dc154871d0f8e1c24109936528954e9e1318f1aa61b08d479b930d275a4e9c77f53ad833a3c829d3c235261a3ca41c58ecd1e414c6e08584c8a5fb1f6c3e2c7c50c3d3b3675e823507020c1c06392fd1e4a11b476652fd8152029c04d928308a23c8c01584d304c6047c97e8f1aa61b3af411a81111e6e18b4310836d06160cd4a22893d1dfe4b5c0cf46c380f61b0c38652d786164b5a985c1b906ae099412952d7818e4b5c791930b1e4e156c2a184cb023e1b843db870b28994c2e2338ecca5af4a0c79284431d9b023c36587c70e12513275ec2351e313506a228c0b86de0dcc66b469d981635041ba8c8c861b1b340474235846a06749d3830d0152029c00c85f50be23d4408886210cda18ac9ee85a90b863d3c2b08f4b09de155426984131af50c360ce813d061a4b5c75e86f70df21f1c3db86b30dbe1c2438f8065027a000408d84cb027a02a405380a100d6103434e931b1ee64d94269859708123db234ec031000600bc05480a726160aa40b885f70be21a7275ec30d027a06a40b88ebd0db61f5c357871900ca00bc0188ecd261702a404a80a701360a8c15482650bee02142f88ec89d9b025404d80871d753af609e81a902e206bc96b866d1f220c1c1c08671061a0eb40ce8f37012a026c76680c702ea046c75e8ec71e7e013c0434ecd9e023c5475e811b017a02fc766805305f2055408752d78cda3e4418383810ce20c341d6813d1e6e029c04d93fb0d5e1acc3eb87c70db61bdc38e81af03524b5c78382a304ca099c12f8f04a5af05c40ce80c702e605d408d8ebd1ee63b1c77082a304ca4b5a75ec52f0a664eb44d7430d9f220c1c0ce813d1e6e02a40508e0f1e123dfc063830d1e6600d40d993fb0d5e1acc3eb87c70d221b6c37b800d023606bc1d784cb09a615547bc8f7d0846100a186cf371e1204f4054809b1d7a4c2c047846d261908d611a8f91046a044479b819f274e04f40538f031e92031ca05946327fe1b7c75b817102e61f1c769874525ae51bc7a1830986ae0dda11ac1111e6e067c29693a7027a029c11a8f031e920c341848f4728c63adca32817102e63b4c96b946f1e860d5ca38945302aa2552a38cf371e063d247a183571da63d1c338866d0cde)))) (q (q (ReplayFast.packedGroup 6 0x50cc265814b28853b46014844e8297029412b815b033e19c43168621267604d4097832d026e052c033818b006a3b42a19c6cb0f8e1d9c04f841308ce51da9d6c6c90d961f643e386eb0ece4c641fb53a188ce023c23e80ab08ce1b2436587d90f8e1bac3b3931928de4d9e2cb86030bd94d46052862d0c424cec09a812f02a20cb299dc0ab013e009c05e80d104c605940b0835726cd4c6612b8009076e05941ab94808edb51d41fdc29b033e4c6212bc25729460feca45947487f70feca524723811e4cec08d43fba94650641fd87230ec7067c14d8385071217c42fa838b060e17dc2cb85a926a24eb47a5472387f651cc0cf94a30a9a095ca3643fb84ae51d4a39819f294615243b6846b07f64e2c9d043fba94652a43b1876d08d651cc0cf854d0996095c1fd809d053650ca1fdc19f0be217d42fb85970c023e247b894ad070a0fec1c587228edb1d8ca549473033e528c2a684cb0a92095ca35829b070a17c42fa838b0bee165c30094ad1ee20ffc391c76d05521d2c39154ad875e0edc2288f9c8ed7023c36386cb0fae1f1c357876704b20fda3b1d473033e528c2a4854f0a9a132c12b84130ec651d41fec29907f91d8ea39819f294615242a7854d0996095ca3a841308ce0ff414d82951eb23d240dc876307ee0ebc1db84511f0d1d8e3b1876b0fae1e4c3be870d093a084c2fb85970bd552ae191838887fb119c2f885f50bee165c1fe54a9a946095c933d41928e9114603a845087fb0ff4933849ca94f1a8c1fb54a584ae51d2a51c25728e65286241947484af51cca498256a8bf522c967443f882a125a12bd473033e095c231854d261a10fc2718f948d430a64a2f443f8d42095c1ab843f088632e2986c19f08c6152423584672619095ea39819f04ae146ca488f94a93f067ca30854d09c63e6aa4ec28b282d526e9cd8ef8a9333e6c9aa8efca8c311fc2418f9aa743104c986c55b1f390966002806884af51cc12c82571e4f3e84241948a84af1a8404786cb0f8e1d9c36487d90e221baca39819f088a095c05582990a9a152426583f70826525a12cd30d0d42023c36487d90e220d5c12c8f4d1ede06e49d0825284b31a8404786cb0f8e1d9c36487d90e221bac36387d70efa1c641ab824b06da51cc0cf844504b25254a4c854d0a920a7426583ff0b2e17ac2fb855b1ee23ce4793530d811e1b1c3eb877d28e6067ca4d828b04ae3e8424185f1279a15242fb8f9d0a9e4c3212bc6a1011e1b2c3e387670d921f6438886eb0d8e1f5c3be86af06ae51cc0cf84452932104ca3083f70882115c26592df10fa095c2a682650132120c0448ec8a93751cca4d947f1f41526e350808f0d961f1c3b386c90fb21c4437586c70fae1df41ab9473033e111412c949529321524147949684b3067c209946107ee110426582590a9a06e42418f52a933067ca4a854d0a92132c1ff85970bea525e2ad8fa4a92b11d42418fa4a8c3104c1fb9461092d1a86a3986a1292701d423d844ca92311fca47c4e30a991a86a39948306da067c31686211eca3e8403982911ea6523c75a844326aa0cd477e893d018e0c2c7958bff02ba1a82a47cf6500e60a447a9819f011e1b1c36587d70f8e1abc3b3936d1f364d5423f8efd0a9a031c18584cb27694db60cf83b726da104c7d28475291b156c2a4536d80e6067c1fb8069099600c401a854d1d923d04055936ca6531b2c3e387090d8e1f5c3578f6500e60a447a9819f26520a240d993fb04c6084409b801d004e0c1c185812d1df9520e241948329170a64a015483833e120c2a6948309c6521aa44c30b24a1521ea428f951eba11949af8f96a90b11ac2338f5f26be3e72a41c19f0906023c36587c70ece1c24a4194851eba4da414a934ea90b120c2a684cb26aa4f6c7a1947d1dd94f6e14a93daa6d33d2c7ae8073052a4da2a41c19f09061534265854929020edc1ff83f70b2e104c2fa82950ab63d82a40cf5f26be5122a3fc483283151f6063947b86164ed2a39d4730a2e3e9aa0ec2892839515e03a84710172515c228547984863e02a3bc3f7075e113aa3ac0191f193cbe7cd8f2f1f2551cea2685170a363e7aa38c465076e51ba9c7c5f50b2e119404786c90d961f643e386eb0e221d9c384844528de3e64a2f938ea8df104c1fc54598fae165c38c94590bd94e161329384a8cf098c0e093a71e7d51963be8498a8a701cc131801d28a53b0e7618283165709a459554538ce219bc039825f04c602b40e09452a8c7132c09b812ea8b317dc1545457803e02b2a29c0b3050d513e039829504c600ac23e8450a8933d7c7ce8073052a51229afc477052a4d7aa26c07508fa1132a24c2630826070479d93a7811e00d49d35445884616bc20446058be2517c7b686051f2d510e7d384d31df951067b18eb91ec214749b08f5ea8773bf47c680c728630d5c0b24b5b9e563e345ad835704ca05940038252a8533bec28e8ef6a8371f1c34c540f9f0a3e2c941851d1f0d4ffe04793a78d8e1f5c9c9c6af00d14d9e78d81731da94cb609d811a846b04f408d419f833e08b411a52df805e01a2932c4d31ded3cde04786c70fae1abc797c037082201a2368c6d1011d3c062aa92649dd34eec3c0444586ae00240058165088a096211ac235033e08c47b34235833e513c11a8f2a8d67134c9da4235833e02a405382350be2) (q (ReplayFast.packedGroup 6 0xfa404786c70d961f5c3e386af0ece113c242936d1f410ff624180ab0296067c1fe8389060e17447a8808f267211322e8c5d1033e02ac1fe8389060e0e141c5847d0826052c04786cb0f8e1d9c384869b08924bbc7a64449811e1b2c3e387670d921f643bb86c70fae1df42098257076e51c422483f70b2e132c2f693c70bee093c24e854f26151a6e0558f6f076e0fdc7b384d327a23bba2e8c3fd02961136055809f0826067c1c2838b089a097c132808f0d961f1c38492e9033e02ac1c48307013e4d5c7a2444d9eaa3d0c047946d28b21b1a1fec4830156027c209825707fa3d447c5946728da3d8c2cb83570bda175464f43fd88fa02ac04f8413089a0ff413181c109a24e9c79a44d18826121c12b9449011e0edc36386c916b64eb43eb87d90b2e13443be87770bda11242fb856d093a177c29987af1b2a1f7c2e887c90cb63952226c47d013202ac04f84130296023c3638b5b0fae165c3be85ed0bee127424c94471f0e3da422b845325ce3afc9c28f8287fb11f412b819f1eb2023c36493ad0fb2132c26986eb26a23bb20a5c19f053e052c14583fd08c6113434d860525a2067c7d3949128591a6e226846305160fa4235869b28ae4a8475a469ba7163e72226c46308ce1194a2f43fd889a0ff40a5828b2826017414f8257033e1a6c30294751e6e3d92933cf8908e63e1234dd47708ee12047cb444d87fa052c226869b25f2499c00c52f9889a052c0cf828b07120c8c18383fd003211dc7908ef91eaf031c359444d82960a2c226941728ea052c14583fd089a505c047805d04ae067c9948f3786ae21d405680b91f493c8624184771f4511361fe814b2826095c2269475011e1b243ec87770dd60ff412b932906ae3cdc0b281631f2600247d2844b26b63e82226c47d08ee3e747c48f61076e0d5c04786c90fb21bac3bb946087fb0ff40a5819f0516502a1fecf5702960ff4226948b293e3e9a226c08f25f23d5ca4e814a87fb3d5c2098f2107fa023ca3a86cb0f8e1d9c36487d90dd6095c0cf8fa70a9a132c1fb9329001250c21fec14b0516504c1fe844d1f150ff6209819f0a9a1524265854f07f9113612b8f63271e0d5c2268f9e9e433c8404792f9a8ea14b497c4f2188263d5c0a5828b0be217dca4b8f011e41528622b88b2a92f052c1458f570bea165c2f885f72826104c12b8f011e36023c1ab8b5b089b21d42264f5782960a2c0cf8f5728170e2434d83070646023c36587c70dbe3bc4a05813d1e3d3de62408f78a9030fdc00483b7023e3bdaa39ce4f1c6614cc701530b99ae332c2998cc09eaf3d5ca3a8f57011e4c2c7ab94751eae023c36487d90dd61b1c3eb86af0826095c99483572633059400080689eaf052ca09825708fa12047ab8f851eba3e541ab808f0d921f6437587110eee51aa7abc08f2632104c23e848302960a2ca0986c716b61f5c2cb877d0bda17dc24e8f7f08fa104c7ab8f77288f095c9d683570a66335a98cc22902952d6e36587c70ece1b243ec86eb28e251bc98c8f868297052c5ad846328320062933d2a11ef92d6e5ad814b051a067c1c2836d28ea0b042f84b5b96b600640a54b5b833e052c1468385073211dc7be814b09020a340cf838507323de40a5828d033e0e141cc8f470906052c146819f070a0e647bf814b0826067c1468389060e023c36386cb0fae1f1c3be87670e122d6ca37800b042d2d6e14685970bda511c2fb94508297052c5ad8f8924ce51d4950c28f2541499e0a58b5b1f1211dca3a4b5b833e2d6c23192670a9a5064271942d88c64e2c75a5267a85a118ca0c4b5b82962d6ca4a9419033e525c2a44b5ba4ce5064047814b0d921f6438886eb04ae3e9499480b906ae2d6c0b152678296499ca3954779f3611cc7d25473811e1b243ec87770e221bac12b8fa5265211c47d0835728d71114a30c16326b714a422352678156052c12b819f08fa11dc2408f9d1f463e5c1db808f0d921b2c3ec87c70dd61d9c9b3935b07fe3be412cc4cb26a1052e12c814b2942499a7c7c7d90eed096612c846308ce1194a0c92ce84b3052c0cf82590a9a138c7c7543380e60a240564f8f833e15342659419011e1b2c3e387671d823d2ca3e84e71de93b06209943284b3052c2418f5304b2104ca304259811e1b243ec87770e221b1c3eb86af090611fc23d80a504ae3b047ca8f8f04b2111a760c08f0d961f1c3b386c90fb21bac36387d70d5e095c0cf8ec106ae059405e80090002031c1fb806728c63bf2760d329011d052e0a58ec11d7a51ac9334ebd88d2119475e546b9d8251aaa36c08f0d8e1f5c357806900064bd215ec07304be0af40564ec182963b047c2848128e93b06231814b04ae3b04047930b8d921f6438886eb259e4ca422286c90fb21ddc37584630132027c12b92cf2652111c1ab845308ae058c7c98ec902e201440434ec188c602ac04f847d09023e547a5808f0d8e1b243eb87d90d761bac38887771f1e111c00284451eba507412f8ec104ca01fa7c7c099013e114c22b8f8f1d8250740288f5d261602220a5c14b283251d40a5846728d7023ca0c92f9890e19b42b082571f4e3cac994855525f150ce1fb83af076e11447d0414b829651d4055846708fa3e1c9d0c6a326ce51c299dcebf283a3d620a5c41308ce0fa4243829f2742121404786c70d921f5c3ec86af0dd6) (ReplayFast.packedGroup 6 0x3040b8825304ca09a413393cd1dbe3b1479e948b00a6026404245c38532504c7b084d188ee500a017c4d1011e1b1c36486cb0fae1f643e386af0dd61c2401794751ea6095c1ab8165000202f4439819f25de01941838137025a50ea017c5db07fa023c36687b70f221b1c3eb86af089a052c12b819f005e3e247c292671e923d6402f9453012e170c2a38f83006e01a42068409094a132c271854f0a7e3e2a2e1c0730b2e4bd421281b104c2099497385f7094d00be2688f530bb6134422682570dca01cc2e1869b014602ac2cb844d011e1b1c3eb86af1f3600bc034840d0f5e1022372c4d11ec91a6e039808f0d8e1f5c38c937125ea0c1c0d88d4104c2099415145c380e6170c22645db87fa134404786c90fb21c4437586c70fae1abc22683e91f4a176c34d825710ea05940b18007018205c41298ee31e5e099413480551d921a8605980848bb71344a3a84d11ea6095c0a583fd09a23e9404786cb0f8e1c2436387d70e3211340cf85db1eca01cca2980970d4217dc97382a904ca3504130830703620842350c3fd1f4a0fa404786c70fae1abc797842b094d176e268844d013e02ac2e18f648ba3023c36587c70e121b1c3eb871925de1d141b992f089a313442e8844d04ae023c36487d90dd61c442ed8f4906ae21d40b28163000e05c4129826504d2099c75b93991e59176e36587c70e1211dc9b285970c0217aa2e8c14b089a0ff412b86710c5a18843368f4f1f1206e41ab86a104ce3cf411e832d074a350464644d1889a174423b935f09a2103430085f1012e129a2e8c44d07fa3d3c7b08f8900e60a542e1c26304be06c413286a0889b113400c844d07fa052c9ee8f70889b052c7ba83fd02963dc423b8f6904ae023c36487d90dd61c443bb844d1eda4d4c9ed8f55282a51aa226c14b07fa3dc412b935f1eaa50542e88165082203047b584c71dad0ff60a58257033e18b431083fd08c6119c2328ebd259e517c3b185c325064d547c38f4d089a520a2e1c46708ca3af4a498f94889b0cd477b844986ae0c2c5fb43fd8892113422494750bb601cc224808f0d8e1f5c35783fd0b863e6c02f86e51ea600bc034840d082a3e4c1de84030f5f132c274947d1df900be04786c90fb21bac12b802f0002000c01881610d423b240b8826501191b9622486e5089b51d404786c90fb21ddc38886eb0d8e1f5c357941308991b9622485c328ea1124055809f0bb6098c12f81b104ca3d4c350c08f0d961f1c384825725d2302c10845db811e1b243ec87770e221bac36387d70d5e1136243814b0cda19bc224861307fa095c0ad92cf1eca508c222844d19a6124422345c382963dd4224c3fd033e112414d83890b86522c18b8f788b87052c2e18763033e0a6c1c4830709023d2c966808f26723d722e1cf6d09021a843b1444987fa095c2249413291611f42408f951f0a3d7404786c90fb21bac3888777088a1154223444987fa11242e185db1f0a3d249ed8f5903721d142fa85eb013a025c2fb92e704ca09a41338ebf271a3cd22edc3fd04ae023c36487d90dd6176c1ab8cd119ae059400380cf019a1b94667856d0c8216743d4d2fd0f511b962d487451e95176e1fe8449011e1b2c3e387090b86176c7ae84d100be16a42068415080a0ef47ad45db852a4f6c2fa859726d1170e12b809f015612047a58f85011e1b1c36587d70f8e1c6438485c30b2e17b42fb92e7055209946a0825f060e4bbc7ae45c39e964d949b444498296095c7b6928309024f6c7b786a11eaa50547a281b919a2335c3a2808f0bb6333c36486410fb2167437587a902ca1f6c06780cd0f890ff6224947508920ff4a09808f0d921f6437586c70fae1abc2098f6506ae11321fec44907fa023c209819f0d8e1b2c3eb87c70d5e1d9c3848ec109961534a21805b0996067c7a9944300d201ac001813704220c1c099444987fa104c12b844906da0a6c2f885f50b8617046ca92531b2511261fe948b07fa104c0cf8449011e1b1c36486cb0fae1f643e386af0dd61d9c384844d06ae3d24a3692ef00d201ac2cb8307000a04dc2fa83f70146132c08a81331de517460a5808f0d961f1c3b386c90fb21bac36387d70d5e092c12b819f282a21cc0b280bd0012000406383f700ce518c777444988920ff4209808f09a2513c14a934f16b5134604786cb0f8e1c2436487d90dd61b1c3eb87190d5e095c7a18f5928da01a42cb8001000617ac0b282110bee0dbc154444982963da47aa944f052a520c2688f7287fb0ff4a0984490ba11a6e1ab9474889b095c98c444988fa120c1fe94130156104c0cf844d070a0e241c58307062e0c8c34d84130296023c36587c70ece1b7ca4086e51efe112493246e59ee6134c777469b87d23d8c7af8eed076e4c7c26986e5283e0fda226c47d09060264055809f0826095c34d808f0d8e1b245ad87d70fb2165c357877d0dd617b496f85f7093a12642268f9f1f16115c1ab8ec702c6021e0b88086889b1b2c3e387670826095ca238f87076e114c1fb844d1f051a6e23e848307fa504c055841304ae3d647b18f5f076e023c36386c916b64eb43eb87d90b2e1df43bb85ed088e17dc229849d1eb61136299842f1b290ff61fe844d04961746209808f0d921f6437586c70fae1abc12b815b00d20004a3a942302c91136055809f090e0ff47b282630056))) (q (ReplayFast.packedGroup 6 0x11341f48eb5011e1b1c3eb86f325d63bf4038819f02de034c96c817127be3cac1c681a88b57134c39142a58b56522c04485ab054a174403892eb033e05bc06980bd0d9e153426586e31dd63b4c7a6813b02361b843db86cd0b86023a371c5ab033e022415285d100e24bac0b7801b01a600a437185eb26b2302a371c5ab033e1b3c2a684cb01120a942e8807125d605bc0698ebd052a02f42cb87c526ca06e438687450f261b8c2e18ef71a830c2c08f45c38c5a188419a8089005e03ac338866d0886170a367c0890b560a942e8807125d6067c0b780d30d9e516c7758ed31ea204ec9db93268d9f02242d582a50ba201c4975819f02de006c0698ebd052a00a43e28c0b0d9e35040dc85970e8a4d94236870d1df63b843c9830b02764d2275ec5f50b523d2c605cef518163b6a3e2ced518163bb22e8c02f033e3c447878f03291e00bc78793db1e0a06e40758f071e2a4d2c3a285d10bd617dc973824f0a2a335a152c5ab291616ac15292eb00e2067c0b780d327920a543e28f4d1a833bdc76e8c0b861604ec92847c5876e11ac038819f02de034c05e92eb011e1b1c36486cb0fae1f643e386af0d2a1b7c38487c518163bac76993b32659302e038819f02de034c05e92eb037200340198ecb06164bba3e2c071033e05bc06992eb1daa333c77642a58b5600bc788948b011200bc783802f1e064f2414a8f05037211ac075808f25ea1b1c36585970fae1f1c2f587190efa1c242fb8601054a0aa41088f13049e0dcc20984990882335a2d5c19f013e118c24087c525d605bc06985ab1dea3b6c019813b264d16ae055809f033e1f140b7802725d6029460585ab0c5a188410f8231065d302e04f819f0f8a05bc06992eb08ee118c04786c70fae1abc6058ef9199e3b7a605c08901561f14975862d0c420cd4338866d1816170a3e2c02f090611dc240846301563c447898f151e1e095c209808f0b2e1b1c2f687d70bee1df4a288efe81130224a3a8089033e1f146a0828b10e611326a0c089089a067c9fe92eb1dfa3d4c795830b285d2d6e3c9870d042521ce3388ebc8f8b0224226822d013e067c0b780d3017a4bac231808f0d961f1c36f8f531dfa3b8c18593be889b00bc78b4089805e067c338828f09a202247858f8900e24b640b7801b01a621cc017835d1e1601c40cf816f01a63b6409d93ef08c611f424184811f0e3e2c7c283b70f890226044941887fb01c403780751d6252847884089889a1344017819f0c4218ac04f8463090612045ad80891e263c84975816f07fa3be25adc48108c6027c04786c70fae1abc6a04089805e120c240847d08c6027c226819f0c4218ac0448f111f3e4bac0b78ef707fb13bc05e84d31c1233041ba93b481132d6c23180a5013e0a3c0cf808925d605bc01383fd0b2e095a1fec62d0c42087c114832e811300bc2318099013e0a3c1fe825708a6115c2cb8f0d1d6217b402882b701112d6e017848308fa118c04f819f16b6118c14793a09d7b01c496c816f0036034c439c87301591136a0c802f0906120423e8463013e1344147819f011e1b1c36587d70f8e1abc36f8d41089a3c4c79092eb02de3be405e80d309a64cb476f4d41805e067c78792eb02de3bd40698edb199f00cc09d8064889b00bc0cf844d1e223e7c975816f1dee02f406984d3265a3b72605c02f090611f4231809f033e11345adcf111f3e3d34975816f1dee02f4359c30b0d6521ce05881908f8b104c26987af80ce1dde1fb86e5a62e1aba268c4772541113601780eb08820ff62098257011e165c36385ed0fae17dca3242578d4651c20a5c5c5094d00be0a58019005e052c231829b2791052e0a582570ce219b422683fd1eea13441ab83a91e5618161c68c8c89a33e341fec3fd09a20a649e644d1805e118c0cf860509a24b5c7c5948f1f09134630284d1089a052c12b819f0ce218b4310866d06ae1b941d4869d191a0cd41c693551e451b963728257089a0d5c439860509a2052c0cf86710cda3d447cc877717ee1a7418583a51df60d4427481328eef0d5c12b862d0c420cb419e8c8d071a3ca2372c02f08c618149c5844d06ae095c66b802f0a7a3304236814b0ce219b47ca85c30c5a188427483348c0b0ff4268844d005e118c23593e5005e11bc235814b04ae0d5c30294932619181612586710cde3e7c9b082831d8e09a457343fd889a00bc23183fd04ae067c31686211f12522c1ab8f4f0c0a3e5c9418f9d08da526c9cd830b066a2fda302c02f07fa11ac2378f9d29263e8a268c02f08c60ff40a584d105321814a26846b1edd13460a58f69005e095c0cf86710c5a188433684d11eda4d4c2368f7326aa0ea419a869d9a821a72268c02f029611ac2378f6f29263dca226c02f08c6113496886e509a11d8e1c6869c8dcb067ca468fa68d370d0c19644d187fa3e92226c02f07f63d6422693c3087a11b4a418f62889b11bca4294931ec50fee231944f27b6521a017c02f003200bc0a583fa805f1344a3a802f09a20ff4226808f0d921f6438886eb04ae0d5c43a816502c6001c060817104a6099413482670d363e92350c4cb0a991a6e7718ec91e82014c35045db80ba51122e1cd4107521a72017c02f28263d94268c3fd089a00bc04786c90fb21c4437582990b86176c2688f888bb70a641fe825706ae21d40b28163000e) (q (ReplayFast.packedGroup 6 0x1b3e23b85490a9e15343368671075200bc74c8f551e360e3409388f510e5049e022805900de18b431486210c561f1434e83350252049c9aa842d079e08ec36748f58c5a18840ae81ad0df21edc366808f0886521c47a935506692156338866f0506063442e8357037221543b68b2b1d6609a4575825308861a5a595c3570eda28861c68873992a21c62208c8890ab0d5c0178e9b1e3a3aec0ba89d904d62154798485d9eaa3ae478d8175071a1d1e0d68a47147e1be4221934c854b19b4338815f07521744302874706ae21c442e851d1e520e3464a8443011e1b243ec86eb0e220a941338f3f04763dfa438cf7310c3147442ec2470f891d1e03b866d0ce20ea42438f551e363d8ca20876308da023c18386cb0f8e1c249eb46058ce219bc141818d0c0a0d5c3a3876d0a3a3ca45958ec68edb3234573838d04d23aca3a3cf1d1d763dcc0ba851d145118167aa8eb91e363d8c0ba838d0a3a28fa2e8c02f1d323a6c749926106ae1812184c76d1e860d5c0af8f4506120164338866d0752174478c80af008a0e34646851d0e8e3d4242ac23b1ecd1f16338862d0c4219b419683a50d391db60af830900b219c433683a90ba202bc022871b0e8f120c2a4854d09f313f427c806c8e371b641ab81b90dc61b243ec871104a6099436d46e38dc250dc7d146e188ca023a36dc045015e4cca36cc66d0ac23d5478d8f631ec21ace1c6851d0aaa34d22e8c66d0ce2057c1d4862d0c42063435984830a9a139c19a85d08d6719c433782830cda158436c83570d6614745148cb1199632345738079034a3aca36cc66d0ac23d5475c8f1b1ec63d8422b838d0aaa3462184c02f1d2e3a9c74c8e9b08ca023c36687b70e8e0d5c0178e930b860e34241854d06120c2c2738e8e8d9f0744016415f82be51e212cc51d04b1057ea25815e8ba319c40c686cf06ae113436c830b1e9e3c642e88eb68db33b9c77c85d11d5d1b3e7b08f1b1e863ae4776845702ea0c2c50646b39d8e3ca47d185d182ea115c51245c38cda158401792611d523a9c7498555199511365ff85d117ed057e0af9478857b02e4144c4750159057e0af80730512098ca0e802f0c5a188431584d1057a120c240844d1e2a3c3c7858f111d223c0c7898eb10b86115c19a8ee509de0c2c2698c2e889b057c15e848109061344039828904c6092c01786210c56113474f8f871f124cec7c58f850b86115c28e8ef309de134c6db42bd80e60a24131801d057a17c2226c4d102be01cc144825f04ca098ca0e8271049651fca43844d0b861acc7a68ef71f2a3e7c1858f568d6751fc310862d066a507426880730512098c0d8825f04ca09c435980c70d9e147415a869c8d9f3e8c7cc8f3f1d8e0edc01d845700fe0034a0d86be8d6750a477c8eaf08ae32c46e9837518611136017844d1d49170e013801d0c5a1884120832d029e04b2226c02f1d4e3a54745803b08ae11269c3807e82bf057ca3c43fd940e0dcc510416f836608420afc62d0c4205bc19a802f051e13440af80eb1e163c447488f031dca3c4c02c80b50616112424080ad0b860ff2224cf031dca0c2c310862b28fe3c3c2778f1509a61454620415f82de11340af805f07d21204a4884d1051e18b43108335089202d4056806f0d663e1ca078f8929423afa359c35710aa21d443e8871285211041858f4c82bf18b4310833528fe11240af82411eed057ea3f941909a20d5c0af45d188822fca0afc62b0c4213bc231866d0ac21744a14815f018e3d347ca86b31f3d17465fb930b1ea20c2c77d415f88c61474a148f511e52031c1858bf9011e1b2436587d90f8e1bac36f815f03460462224c62d0c420cd40178e971d1e3a7c9308448889b0a3c3168621066a00bc74c8f591ebe3d0c7768059016a0c2c2268481015a219c43085c388822172226ceed0c4218aca3f8f5d09de3d8c269851d188105be0b7947884b33e9c336825885730abc05642598ac23e941ab8ccb0aaa3caa0cfc02f1d5505bea0c848308c61344017808f02de09640cf82b91d22090478442b9890600bc15c835d848a3a7a15cc307005e1a7493082411ef614747bf419f88c6023c36587c70e12027c147819f0e363c0a0cfc463011e1b2c3e38709090618b4310819f065a4bbc7a48f4d1ea2147434e42a5854a094a0cfc463011e1b2c3e387090d921f643758483005e067c1ab82a50482084474b42a5800e06e40b28f4d0a3a3d4212cc66d0ce2090c1d3419f805e090474f416f8d9a1edc3c886c90fb21bac2318f591ebe3c147b08f631e3614742aa82590a7d02263db86d8805f02240b7819f052e0e2418b83850ce219b401783ad00e2067c96c817101124f3c14b805d10e64ff404c84632612023c7678033258500be044816f033e0a5c1c48317005e3c220b7c16f01120db43b6416f811200bc0cf862d0c420a341c2838907320ae41984089805e067c0448f0b00e205bc01482a5089e3e1a152c089005e0d747858071033e05bc0698ed902764e9435787d70db61b1c05e808f0236118c23684cb0a9a3e2a044c089289a01d40cf844d1da205ba044c2a5089a01c40cf816f01a64bac04485c31f2a3bdc76e803302764b0c047846325a2523c7cf45c3854a1134038819f02de034c97585c3011e118c75a846d291e3e9a2e1cefd0d8e1f5c3578ccf1dc5022615280891eea) (ReplayFast.packedGroup 6 0x1f043b847678f821e8230fc7df0c3d1d8e3ef87a68e971d2c3c247618e961d82381c7930e051d6e3db87908df31edc37c46958fb21a5237ec7d90eb51a7e3ec86fc8c3f1f0c30f452b8f1e14aa25bc787096d003634f800c8d331a6400646958d2a0032348c6910019176e23985da8e934f9c9d8474780e64a2212dc07304b51c6e0299284811b01bc046444f80ea113a10fc05d043d098e039826284bb01cc12e425f80e6097a130c07304c1101602f8404825b016c096413380b604ca09ac05b026901b602c806c810b01bc042408b80de022a098c05b026104be02d812e82d301c40b4416d80e205b2203c05f080d102602f84088807017c2014719805e4ee2388c3c524dd1c3602e92428e1300bc7544705805e3a9a375c02f1d491ba60178ea28dc700bc75046e1805e3a6a36fc02f1d311b660178e968dab00bc74a46cf805e3a4a366c02f1d1d1b2e0178e8c8d9300bc74846c7805e3a7a361c0330d674e9434ec6b10c0b1f6436a80ec8ba3504403245c3827e05cca0893a48a6f013497644d186c609fa226c38d054511169a187108887011405792ec885b01bc9b1440b8a7214dca1c837887f7017c20543ab8f261d221d1c3ab0cea0e8a115c74b0ef5023e3eb86e8810f023c0438f7a82bf4bbc127838281d74bbc13486c2810f023c7bb80870456023c152815b0c5a1884975832f01d619b433883a50d3a110c0af9413044a3d9c78f838d26624ba20afc08702b618b431092eb011e0cbc075866d045619c41d2815e86bb09b401d807a811f021c115808f005e3a941178f4d04763cec0d98f8725d63bdc18582110e0a1f5c38c862d0c420cd47b7815b01d619c433683a91e4a0e345f782a3049e09949838f5e811f091c0474291801a4f8c386408f82b603ac9758071005e19c431686210cda3a7c74d83a91d26023c1c693070522099419a92e908861d8a047d2eb005e3a6c7478e93071a0d7474680bf02720fec0cb8ea908da023c36386cb0fae1f1c37986df035e046408d83070a5e1a721fdc02f25d63a3c96c817103521bdc37c87c70f6e1b7c366811b011e132c231846d0a9a3aa21aec02f1d323a6c338866f27da034c7458283258a09a457c81970a2a3aa2120c0bf02720462115c02f048208a41158e9c86130914152c02f1d390906017824106b9057e0af869c851701649354241810e0a2c12086710cda0e9c04392eb0c5a188419a8f7b0d3a4bac0ad80eb02bf1104778815f06163d1a0afc15f180d0a2e9758071005e3a5c7528e8f06163aac017828f09a23a9c232808f0d961f1c384828b042e06c40dc82631d310a2e1479366810f00bc043828b1d2208bc784428b85164f4c043428b8cda19c414583a9010e504c01782a51d4a3dbc7928f5f088a0e341ab8045015e3c9c36742a5810e0a2c3368671075208cca09802f1d323a6c1848e9285170a2c1fd80868517021c14582a50906505a152c087005e0a941158e9e854b021c15283fb8456067a152c08728261344115802f1d320d5c2e14087810e3c2401782471d210a76025842c810f021c7bb8259805e4c120afc44d06e230fa093c47f0b75021e0938fa1010e057c12c819b0c5a188419a866d0ce20ea41fd425982be049c1528f74810f049c7d0866d0ce2057c1d4812704b23dd4152829d010e3caa1fdc51b0d39021e7a9838d00e600bc75583fb0a92153426580870dee1be43e387b70dbe1b34047846b2932031c6a040878a9e02bc022808703590fee03980ab292a097c13292e0853b19c40c6829d015615242a78f2b071a1d1c0ba8ec8854b057c093819f07f60a947a943fb90c23ca2152c66d0ce20ea47d392d10a3a023c3e287630d960c1c3e38709047608440d98f40853b01cc338866f263a097a12cc15f024e0a747ba8259033e0164152806f015e02b423a8f6506ae3e9437086c90fb21bac38883fb000e13e628d816487f7094c133823f1e810a960af81270cda19c41d48f75031a0a941ab866f0506146c3b642a59e363ae41c6817510ba147c51f425982be049c3368671075213e415286050ba21c6c12c8f50824f049c14a807304be0994125815f0d663dbc792838d07f64ba2359c15f024e0a549e5866f0ce201cc14a825f04c6070414381b1003a0994125802f07f61acc24180ad015e1d9c74d46b38cda19c41d486d90ece02bc05684770ac21b8c7a78f190d663d42371c6e30d961f1c38486c70fae1c6410985970bda17dc4308f391e511d9e017945d1d251b66017866d1d363c747b980af0a3a02b423b85611ee2155469a8ccb06e238e2093c1270152029c9e444f98cda19c40af83a9054a1b62093c15f024e3d7c1ab802f1d4a3dbc338866d07523c941c68445015e011436784830a92153402c84f88d9f323464c802f1d4a01647cf85390a62322c27c8c8e888b3d7c7b786710cde3b0a093c15f0ce219b41d481271e863d1478c830986ae21c2093c66d0ce2057c1d4830908ee0a942a4854d0a9e132c42a80b30d9e0d5c47a893d024e2884222862d0c4211ac22188731e4511160dc8357011e51f436486cb1dce1f643e393550dd61c443b384451e4524f60178e9310e30e3464a8871191923d60af8309054a19b433883a908ee15242a78855016601bc017866f1d3601149ae8f6690e732549aa833512791116222825307ee0994206937b26fd))))) (q (q (q (ReplayFast.packedGroup 6 0x1647f4900b02723f3a986c05f24294c2e27a854aa6130dcc9529307871e4c163aa87e8a5f3227c3fb81a7110d4bc609e813f21951cd63c28734a5c3017c02d8059229e40cc09e9190a5bf20243fb83f30ff53bc62f382051de20bf296cc05d00b60b6c19852d780b601648a89037027a4652968c0a501263e923b4c6b50ed2104c1fb800500cd1a4e3498212a53b4a741c852cf83264b36274814f025d1de602280af00d91d762328453088e0f6c3ae8778a58749cc20252c189021012958c29729554a8604c80970be94a7e1df845082cb14740b25293818e047a944c3cd0c694a160d38ecf9d9e198293dc1831df149be02d812f004202b2935c7cb0f3a1602934c4b924cf195431a52658d1a49ea930c5670b01495e1eb8580a4a3006414d85ec9d2319dc0c68e910315490e16f80f90605486e2b685dca3cf0dcc1c8516b80a202328b3c3a5053e17ea870d20f2076104490b50dda032472420891caa1ab1dd43de50d38ace160c779cef30f49434603780730bce081414250a783ee09f284dc1f70609425e13690a6a12b12442fc509187120e927d3c5cd0bd13e9630084aa90473e147ce88230a42207a7d1d24f0cf93e8686f90d302ea41b27cfc7cb0e4e05aa7cec5290a4622ca7cdc7670e553e6616580e705d93e5e16593f705dd3e560378071031d3e4e1ba92529f1b1f2c39388f69f17093c435c07310d63e2c0ba817921b93e2e435806f00e641a40b990969f13093c2ef4b218c962c827c3c567049e11042f04f8586ca3da22d1c5a30c693e0e35385f89ef7093c1af85df11271dec39f486b80de01cc038908d22ce05f48684857912621ac1b8885691270dbc1ba88929ecb159c2c14f639ec63d927bcc09b004204d427b812c9ee718fc7b94f639ec643840bc909a9eeb4a4c3f14f659eca45aa7b7cf6f06253dce1898f718cbe3dbe35587d49edb0d940c6479f8c7e0b4c176879f06253dae31f82d306de4a7a7b4c06f00e206327b3c17d02e64252781c3631e053d9686a817d21213d8e0b9817520dd21d629888749ec3185430c84d6839f07340e786349ebf4e441b592ec9ebb06cc3484e97877a3a5a7adc0c70e453d66236936a9eaf06cc0f14f55832a05a27a9c6410cf93d4624084088c1f183c7a7c473094d3d3606392c925fe4ed434a93c107ea085a7a5c04900d91f763ee87c89e93159c92c4f458b123d0e92b865c9e83159c2c34f3f88ae114c8384f3d8bf63cee35387d09e733b3c9254f378aca15b46364f358062115c03e4f318a3a111a797d3eb0d7d2cfe59f811a9e5b01cc14980ac9e5702fc06390609e53037c9624f27881a1292792c6950d613c8e02b802c9e4315dc32986349e3f026404b85f0888b0a8c22282529e3b064c06c81349e37138c78cc47f08113bde23c8ef69e2f433427190c89e2b4cfc08e4f1385b60da417f4f11832a0a4c1bf427984f23c3e0589332858b0b143a84f0d849e479a785c37525813c262b285829e0f167c782c7630f353c0e15a83ac9dff07dc17e4efd820a0d2417f4efb8d0e19e277cc0d302d13bde1e284049deb1a0c33c4ef38e5a0baa778c6310b293bbe3e592a89ddb0d241824eeb8caa13ba773c36103fe0c12772c6890cf13b8e165837306253b861b086789dbf0b6c1804edd86c20bfa76dc73d058a05aa76cc68b05820eb276bc7cb0cbd3b5608484c89da715d42b9802c9da3197c767d3e907213b2e08583029d930b341af4ec78f9a1eca762c2b507493b0e2b385e096e70a4c5b94ec1877a107c20147a98f52167a75fc05125d90de61ab83789d7b1af43b24ebb87f21b9637280689d734cbc35d43ab82fa01ea1bbc38d0da60eac1bb4eb7832603640b446f580f61bd40d54eb581be05a22e8c38d0ba13ace18581189d6300f422f807e9d5f014499945b5833a152a2d8c5b10b6a18d2755c57b0c693aa621d806c9d4f0f241e386349d4b0da417e4ea388461022750c42308053a7e2748130907706cc9fd883b04213a7616d82fc9d3710a40364e9988ce486c90885a91d2f10842024e9582ea06a2749c46926d53a460269332873f0e7c33c4e8f8062105422f8e8d80ce503403e4e8b801e4bb26a0d32f261d18469e0939e8c1718443058678999f00c40324c8f8162013c13b9332851b0a340ce82bc8f3306745f74255836a09543cc81e698170ec41fb4bf7835601f437ac6bd0de92fbe14d926896571b5c35f4a21a77a06aa49ec2cd06b123d622f807c90e711cc201487188e61292430c60d0c0e19e242ec097012a0e121cdc39b0cf1215601583e68fbf104c3b547dba6d64c3a3ecc3bd07f51f5e18393b48f9f49c410547c782e203b234ec0330d391f161da85808f870664140c0d1025909f6140867704f91f060b892ec8f6f0a6c1c247b58efa125a3d6c38b06fd1eae9dd806a8f4f013404643c38eaa0e421e0c3c3078218d213dc04f04f64cca3d0c29b070d1e7e39787248f331bfc3894793807609b49a343338caa0cb2195c32b0c4e0cca3c8c63f2561095e23582568f1f119ca37478d805e49823c5c7cf0f551e1e3e7878a8e671f3c39947758f9e1e7a38bc7db0e2d1a663e386988dff1f1c37f46d78f8e1b5a25bc7d7096d1a463eb86908eaf1f5c3ba47558eae1d523a0c7570e811cb63ab872c8f0b1e643c647738f321dca3bdc7c10f691dc63e087ac8edb) (q (ReplayFast.packedGroup 6 0x1c9c94b40c9a1de103402f801f001e03240ed911126760eec26fc8b507ce12442e588e48777032402f80591f96076c888805b2192439409e933b081a007c00783e70a0a1fe424885cb1015076e02f80c92226156c0ed414780be435c8728189028e41ca0edd0ef0192121c20680a5012612ac2e288e32616239c31d865b0fa21f243b69291082e0f4426484af09724abc46440c9819243bc20681db263e104c02d90cb22060eec400813d21cd0eee1a890fa83b7103406484110826016c27881db0ab6440c33590e725e2141402e90f500b6432c3fd880d07730fcc26784d507de032e32d87c901964bd2187c861094d076e278805b222a43348879319037b0294049801f001e129c1f385bd0a0a4b7a0a3c1750fd50326064814709f64c2a0a3d0ef00b23f3c06484f70996137c27284f100b201747e0805b1f723f14050880111ce3c5c7e684670da63f4439092fb037a166c1f6865b0fa61aa40a382431f8608f47df81db0366223c108838d060e1e847e341db87160cf41a382a310c6213c0ea81db022506f6471805900ba3f0402d8fb90d960c3c7e882c90b45032602c8fcf081a4edc9cd805900ba3f0402d8fb91f8a156c7e6933b08ce103c33580c907e6133c26a92f500b23f14335805d1f8206cc0de80cb1f7e1e6c3e485930b0a196c47540cb837a06ec30f40c980b201747e0805b1f7223449e4830b25fe4ed49b780090192032c1ff859b0b324f2a187d2ff26de0ffc00483bb07724ed418793cb8cb6187c3e453b78a0a4eda9e4d25311a54ede02c935d1f9d43be20680a5012601642a785ff21de4edc2528fcca76f153c87785ff276e016402f854f081a4c7c82853c78036003c34586791dc20d9408753b7a78e17fc87793b7081a016498f823d20294f1e2ff90ef081a016481b92d120754f0e330880ca77f017402c84c720354ede20680a5012643bc25293b6a77b198420d93b98ee61f4a9dbc0590bfe40dc98584c702aa41241d88043228f016c02c8fe700ba407c0d99147269f4b2436992f50d2a4bec2cd85990192032c108861f02261f2432d880ca28f017402c901f00b63f9c050801b07e2084c3838695018e4b147fa50ef8bfe103402e805b21de131c9a79147082248d498f91d922ba06cc09e93fb0d5e4c8c99583f1042548d6263931f2339451e05280a100be4c7c2a49234a287017c02d8f912112451c0759142a69f10349a785ff276e104411e805f263e46fa9dbd0ef081a131c2ff93b7263e46f29dbc23d269d4ec6293882ea21b171425551098e4e0bc2877c5ff081a0294049805f21de129488850efa69e17fc206801f001e104498f910d21de0f9a87dc05d21ea016c86580a121ce4bc47c89489060e44243d09116a1df017487a857d0b2643bc01a81b3276209940f386ff0d3e1c74358824321f60a8c03281a721cd4ec6049800f266641dc9d8826d048643ea9d8c52510694d3e2ff840d014a024c9a784a522054e368a69353827a463a9a7c4c700be10342ff931f22db484c85fc41124153c5e206931e8f83061c04245ff80be01642ff87c120664d349a787c100b2016c07181590bfe016402f87c12066016c8a7813b26a51f062ff805f00b61f048b691648f833c5c2ff93b7014a028402f87c10a8a444a745c0931d151f0624785ff271a4ec409b809300be003c01980bf22da469459590bf0f821b0a595c17d165545b678b935ca127424c8b681792139424e0be817321254ede0aa93b0a767172c1f346178c3a185c26b53b19e2e10349cdd30b0a253c5e9c684150bfe017c02d939b1e2e131c9d6d15b027a466a78bd39b271a17fc02d93a1027e04f478b53a180be016c893939f827643929cdc4f726a54e6631c867aa71f132c2a5538d80be17fc02c855720094e162ec823d0b2e4df480845ff892a17fc24788bc907f007c00785e307cd17fe209883f0bfe4e1295dc37125754e1605280a100b2152482e537b80360284962483f881e104c05280a100b220fc2a4904aa6cf029400f84509083028c0509360907f210441f5361872a0e1a78ac30b1e293fee17b836501fe0d52420c0a5014201642a48708907f10349b39361081e104c247930b0146016400e867926f60dac1b4825d048608f42e285cb270a4e3433087cb0f3a20fc7fd85571ff920fe420936d107d3fee13385571ff54e36423885303ba23aa9c2c0590aae3fda9bfc72705d54dee293881ca6db15942c04f9f9f3e19829b4c1dd0b114d86207841300b240c42639360a6cf007c00793638b1e0f9a9b0c0592072122c986805900b63f7c7e280bf26ba4d7e2658722a6bb0294050854a965701f459580eca6b34d348194ebb8016000c75d53578a96402a9aac36305760eb29a9c48f0ff14cee02f933b08261054885533b80be01647e5840f1f914c3602d805926754c2e335930b014a028427a85070a964c349a8c89f0a3e226a986d30d00b2104c81c534f898e4402089c11326214d362098415240d4d2e75e807ca693104c90a53478bce19e29a1c801092a202a779cef31e114cb637e83daa6170294050930b26594cee99c933b1f8a016c02c933f82723f7a99dc05b267201647ff5339a67204f409f90c4a673437c09d9122a6633f9c09c8fcca65b19ac283931f24394ca609e9196a63f029404984a4a63b21842555319827604f4874530f80b6) (ReplayFast.packedGroup 6 0x3c540498f269e2b0eec27e841500c600bc0a380c90a5a103405180a100be016c909911122c60554335823d1e2a144c26290ef09de165432886550bb24f1c1c391a324523ef61858f909e2b016c02f9163014602848d18561027a3e443469489060e0e1c91447f5827a14d65108064877713f420a8063081a1fd429a805f077644423fac4fd082a051c20680a50126017c1dc916c8a6b19ac0aa84fd082a018c064840d014a024c1dc86730a5a017c02d91632346158409e85131002132c8248535101d01fe136807e89fb018c0a380c900be481c88584fd1e2a466c02f92070cd6442c0aa805b22b614b409e880d0ac21a3412187f5101e47d41c692529e2b017c918815500b6456c2678555027a200227ec14700c6017c02d915b233604f424392072216055420b866b07431db4406814b8fa21982031c4130822051c064840d014a024c02d83a11e2a018c3fd92df09a6052c8ae4063881a051c2088413014a024c02d806322ba129c300916080c7103427e866b08261044064846f028e0174269813d047a3ef48ec91bd0366018a7dec0a50126129c30091a089fb10440a3805b229a4d4c27e4f158192051c2088f15026e055427e4f1580b6431c2698f1489fb10440a380c900b6412c8a643a1882610440a380c9081a0294049805f09963c541d0815509fa12948b64f1588de016c86390bb21c50e8606484cb082610442378147081a017402d83a1241645748ec866b233a04f44068f1524a6203a031c06307da4bd21d0c0a5012613c42524147881a131c0a380c9014a024c02d8059074204dc28284f7094a3f447dc8fbd201a3f327e8c05b0826412c86543a1a1ae19ac206801f001e131c1f380c9028e0294049805b07423f4420985cb094e432c26988d1119e1984810cf830fa13f4686b866b081a0e842898059098e051c064852d00b63ee42698fd10d1240842b04fd191621034052809300b2129c46784911f990e86007840d003e0f9c02c84c70986051c064852d014a028c049805f00b613c427784a50ca2172c2f98fd10826445a031d04925fe04dc031936f269e0ffc003820f27690e7e1d0839e828f032402f8147098e444402f80591f96016c8648469081a007c00783e70b2643b499590e4a1eb093c92250ef80be016c317862309dd18461b98f52828f435c2068f17098e017c02c86e91f9e157c33c854f0142024c02d801b001e3f2c86490e5027a3d7c2828503028e05a402c805f1f96016c864813d00ba43cc051801d02e20dac1b28369035609741aa86f70c2243da86fd3b9082d435e064805f00b6131c88090c508de134c86f805b218a01647e290bb827a412282ecfc52202104c881504b88de134c824d36b0e461abc963502180b218047e8500d8aaa134c4644ff38036003c1b3836b021d3e6e7cd85889f9f0294049883f094d3f1e18593028fbb1f749544fb182d23fca7d7c093001e3d7c9c88f618bca19e23e0c093001e1f020edc0a300b20074132825d03b63ebc1338fb0907b18fc30bd3a9252d076e134826d2019032e13590208193076c20680cb0192156c02c80a50126129c300905c8193032c0648059107a185c82c840f098e412a475c0a300b2006c007801d05ee043c263836b04ba408a3d0c7a10372016c02c801b001e043c26386791fc6060c7fd8ff1060e3d3230bc61703b520f6065805900be076c8298617814a0284303c4f10a9916461c2903e8197076c064840d00be017402d80cb082a104427885050a0616448ee9163234604f440687fb0c7a196c3e4924f101e522433f4591805e017c02d855b0abe48548b291a5027a20343fd863d0cb61f2c3e487272522185c1dd867905ee0bb43f743bb814a024c1dcc607094d032e0ed850503b603241dc855b00be032c263934d2415032e06481db0772156c2ae83bb005e13c428184c70ff6203431e80cb0cf20bdc3f792b90fe5032e406863d00be017402d8591246245748ec83f307de032a2c8c63d0826196c3e587c90f3a4a447b08581100a16440518093001e00742f185e70ff2202c99987ed04ba124485d91e904d646f22cdd19508264642267d19b082646721dcc05f0772131c91943b98776017402d84f10a0a140c26387fb101a457c1dc91da8197133c06543bb898e017c02d83bb08264eb21ddc3bb0ab6457c09e919e89cb482c2ad920c8777457409e919c83b743bc0ed930b11ce238c31d865b0f92493c33d88e883b7032426390ef0192076c1dd840d014a024c02c84e52062103c886903689cb43bc06481db07764c2c206805909ca4efc2cd904908ce17142df93848f430bdc33c459b814a024c88644e5a61603240aa90ef03b60eec2e285bf014a024c20684ab0762103c02c88e107b208f48a390148777131c2088413081a0294049805f00b61714255916d22ba0554400813d2469076e2cd80c9077643bc98588e700be017402d84e502aa13dc08291cb229e4644464884f0c7a196c0ed8f9089cb1e8447085cb100210340528093095620f427288e48f43200420680a50126017c02d87a1095620f420a93ac907b017c02d9163027a468a3d0d30b11ce1714471863b0aca196c3e5879d24ae22d2365c36b1079166e1dd90ef00be0164823859b11c20f5c45a459b80be016420680a50126172c25588e520a2139624888b48777131c06441db8f96))) (q (ReplayFast.packedGroup 6 0x4cbc031841322a202fc467c8cf023523ae20680a501263f3c25286b50df20164152802f00b6153c2af855b0cf223ac89181ab02fa05cc842883f223123ae01786af265e018c05f88eb232e2cae269811a91d700bc05f86af265e018c11a88cf87de4daa272c6af265e018c2098411005e016c8a680bf119e13948c784d30469233e03184110826482c206805f00b24b448704839817e181630286dc8f8f1ac435287c6906b145c0b047c78126003c3e392ec8ffb09b403d46c38fd6148c3fe46b385420e4a0aac093001e4cca031c02f00be1acc03180a100361b0c0b88835005e018c35981550d87017c02d9127017e038c9d086c28d6720e44678063005e04fc019805f00b623ac8b180bf0d6523ae031802f027e00cc29a86ed8a9e1bb234ec0bf027e1a72467c02f02fa05c402f809300b6003c46792ed2111233e0b8802f02fa017c049805d001e233c97690a4919f00bc0b8801b00c6233c0be813f00be3a2ca448f552171233e0b8805f0126003c97690928f131e2426b48bd8dda2092444c6bd00f520fe050801b030a05a241cc40d014a024c2528063005e04fc019883927d61bda41cc54f00c600bc09f80a100be006c0d5817102aa20d60b490928917157c33c415582e23a2a031c05f00b200bc03190050916153c02c805f00b63f9405f813902364cf437b8093001e0552245c05900be016c7f2802f00c6401405f813902364cf437b840d263e414437681ab02e2122a376c5550bfd122e02c805f00b63f9405f813902364cf437b80a100361c8c2458835035516460be807c8abb1b5c376406380b2017c017805b1fca018c09c900480c7222402c805f00c616442ae9053101e14e43fe4591805e016402f903300c6153c802859120a220e4374840d0cf21fe4248880b107e4d9c8238453209d222628280629073016402f805b1fca02fc02e901d0146028441c81ab0dee4cf41208eb3060e4d8481f48398142017c02c801b02e220d60b98fb08f8305f45fb4591881a02940498591094d19a601c8b2a8b2300bc02c805f00b63f9403190050a9e017480e90330dd21644183830b207e2104430459180b2017c02d8fe50126003c09c8241267a1bdc0aac1ab02e205f49768fb6828f18bc26440639e2e016402f9051005e018c80281470aaa017402f8059203a016c7f29033014602841a18351070e218c185903e828f017c02c84cb014a02842a5905280c7132c02c805f00b63f94206851326164c7c828900502721554400402f881a02940498063094a00ba064c4b9099100be017814700be016406490332062103c81b40c9828e00bc41c8063019214b4206805f00b601640aa866b0a26131427786510b2241540a3802f10720554335840d019214b402f805b00c6144c26284ef0ca2164402c8669081e4132334c05920b5164605280a30be90eee02f8059061f400c804840f200903ae207901e819740a4207902c80c700bc0a380c900be01640319033206211bc20783b1206e1b4402c805f2066016c7ef84d308de0294051941f07fe165c187903a80c70eec017814701921034051805f00b2007406590471f96055433585911f6e00f403182f71fe642ec12181711ff640ac12e830701d64092031c05f00b21644374852d00c6016402f8fb7208e158482886730d1a1a2422f823d048622f4444828720560a8441a459182aa016402f805b1fca1ba429680a301421f04334856120a21a34234823d202606cc7e385908cd3157c33486788f833fcc3e046698ce602940498faf094d032e064852d028e00bc33486730ac21e841dd80cb081a018a334c0c90f42051c01783bb019619e42af87ed09a619a23f6c05b00b23f8c2078fe68cd313c40a3802f01921e841dd80cb0cf21a2433488d311a218e432f87d10d4e1fb241cc05926763f323f6c8cf212a22c23d0c52d014a028402f805b00b2007c00d862b0c421b3422892c509de134c3c688c6861f18042f941db881a0294049805b00b21b347f1840f061e3f9a065c0a300b6016400e80cb1fc63ee40aa82f7217619ac11e8ff302e2061c7fd8fd7048609747d5830700863f740758fda819708f4269852d0cea15842378093001e3d7c33581db0486028c02c801d1f86403c7d981551fe613f412e80ca83b719c433a867700b2076c3f68fc91f6a40440aa88eb00761e823f6c0a100b2006c1d884fd06d60d9c85d81691f7e3eec0d980431e9a044c7ad44fd89e220e21ddc02f028e0324206805f00ba016c02c901d20323f647e0901b09a60554207901f07763fcc11e84f10f82090c41c81db202d0eee02c805d0db2018e0528093061d00be20680a50126017c02e805b005e018c27e84150776472c879913b23ba460c09e830f02aa017402f8ff3047a1f0412187ed235a429413691c4877713f401b8063005e028402f805b07763c54793854f0abe3f448069101229e19e484e90bb06ce49ec3e087f522ee05d485750bb8036003c282810ea13b016c02f914f02e21fd2806c55f005e028c050805f00b640348648679027a42741ca8fbd220d42767c89489060e0dfc883500d8cd600bc051801b001e00740aa867905ee3fcc08787c1048605c47fd825d060e450a7e8c02f0146017c00d800f003a43948c881550cd619e417b8ff3021e1f0412181711ff642748c5825d060e03ac8c34f27814a) (q (ReplayFast.packedGroup 6 0xbe02d80590196018c075802f1faa016c20680a50126104c2529128805f03ac065824100c600bc0aa840d027e104c019805b014a024c02e801f001e12941bf913d07ce15f42c98243226a45240d993fb0d621af434f81bd03ce10b4845415580b2032c02d815501d6018c0ed837f1fce1bb4206801f001e137a0edc05900b61b3420680a501264c720aac24101d6016c02c80cb00c600bc20680a50126076c7ea8155094a3f9a0aac0590196016c120802f0dda08f47eb82431fba0e847d5883f02aa3f4c1b5817310490e86376802f02fa09b436588bc83b7016c071803308263c5c11e913522524bc49fd86af0d621af41dd932300b6017489e81b304260fb40de908b107e446c0608f5c837b05f43fe40eb81960904031802f081a0e8407581bd0abe016c02c86cd014a024c1dc8678837b1044019855b00b60164366840d00ba06f4892911f225623ac121846f20fa4484964936b0d7a1a7c3578065047a44740d9826d0ffa039c0f141bd8822103409f81db0126016c0078f5f037a421a0edc13f0066153c0be853481d70e8402d805901961b3403181db091603ac7d5805b00b2032c1d080630482156c7f4846f1faa00bc01c817d00b2016c1218fdd25921af43fe823d1fad076e20686771f9e076a1d0c0cb00c6103400f800f06fe4d8c02d80cb00b20e847f382410d9a018c335802f0a0a01747ec84670142006c11e8fd70366135433c84ad24ca0dac1b3816906aa3f547e984f1060e05cc9b883f3104112b606583a100c6016c02c8fe70482090c7ee805d1fb208f47eb81b308ce05547d5826d095a13f226ac46700b2016c02e8fd90d121d1402c805b014a028c2f98fea895b0fcc97a43a180c6032c02d8241005e038c209866b22524bc428283a110190eee12191488743032c02d80630826017489e802f006609049d286af047a4c8c89a81b31076084c31f83ed0b32196c34887cb018a030c97e437f80b61fb4208841322b9032e031805f06fe0e8420880cb099e018c1d0802f02763d32065c0cb005e0e8409d806306fe038c20683bb019212b21ddc02f074204ec031841106fe156c7a6904b233d0e8601780630482032c1bf83a10272135427883bb014a016400f855b2016134c463937b1fda1474228900689ab19ac20684d50a250e861bf80cb00c600bc20683a1095a135607180c8895b1a7428943a1819609041d0866b10190e86065806309e21fec26984d50cb61f24927867b101d0dfe0658241005e0f441bf866b074204e440693bd048219ac065802f074204e405f840d00661394256851289cb0e840178033048219ac0658139101a0f4405f8063081a13c427292df07d6135432d87cb0f3a01942df86af100a1a442b58580895b132c59f43a1848219ac065802f00c60dfc37f83d1095a0e8420d44ad805e018c120837f0dfe10340198f27095a06f627881bc895b00bc031824101960dfc37f866b0c0a12b49e14605817e20042ac860516551bfe20680bf01c602940498059027640247e784a500b201747fc871d0916156c987846f09a64ed418386fe8e3b016436746ff90820c2c800469d97ee4c2a2ffd2bf0cf50dfe20680cb00c600bc00f800f06fe04e4376880107ce13c43fc92df092216f440545ab80721f021bfc06308261034065802f017e090402c837f1f5a19ac1218ffd00b201747fc8093003e003c1f3933325da15f42c9826502e23fdc01f81b303ce1bec38086ff2646022438e821101de0a8c18382e707160d521bfc063005e02fc1208039081a007c00783e70afa104c02e80591ff2164c1218ff71ffa06cc13681e71e2a1bea065c505019505fe0bf81aa819713dc031802f0d3a4d9c1bf8467026e02fc06587c70b5617fa3e3c69d00c6016405280a11192134c9ab40cb805e018c34e80cb26ce0dfc206801f001e1bb446483f311c61f1c24883e70b7a23923e3c063005e1a749b3837f0dda22d21bfc40d0f8e0dfa467c55b0a890dfe02c905708d604dc05f87230996134c82c850526b9032e7ad80ca81d7024c0078f5e8197018c34e83bb026e00bc05f80cb01d61bb446781ae81d703ac1dd8137017e028402c801b06fe3acc99e86f7035205c40b981691fe90dfe02c83bb026e410405f88cf1eaa06a2065c0590d3a3ebc03180cb04820eec09b802f0142006c1bf840f0dda3ec40d5817102e605a47f846978d2e094a7d8c0bf119d0dfe1dd838d00b20dfc8204f5580b2006c0b881731eaa3fd21bfc38b014602841a1837e919f1bdc379933d119d3ebe121824081d7017402c80eb20351a7634e8f5b881a1f1e282931e8d3b018c0178033048204dc2828f270d3a019401980bf0f8d3d3605f93a50d5e4eec997823507de4bfa34ec23d017e1a7420980a5014242849fd86af265e2cac11a938f21811a76019806502fa1a72793c413006602fc02e9185047a45f40d993fb0d5e3c569918f5d07da084a302c5270c09090601780e3261a0902272c4f10a0a1fea120c4e500b23c5481b806308ce00bc02d8fdf017e017480c80a301423ffc37692ff267a3acc120902f060e0c3437c87ad035d3c5620680a501261294278805900b613947ef8063005e038c0ac87fb09a6156c81c48eb9f9e0294049800f094a129c7af8ee489cb00bc019806511d61392745c20b04912fde26987fa91d723ac017805b0d5e) (ReplayFast.packedGroup 6 0x7b40fe802ca70b0d4476c537f897e3c829bdc5211bc94da69fc8496a6cf1d5c35d414b8ece052a3bac7752655411e31f9046a0034a443e44fa39f461ee23adc373200114fe186875b0a7d4d8e2908db8a60f0a84983536198a20dcc71c530383ba4c0a9aec15b03154d5e3b987a2a6ab4e747b2535382160bfa9a7c52516394cee29885331c09266e2988533133535066a0932b8ace177a869c1dd21a54c7e15092470ea60e3a98ed2a3058a0bb298cc5251ad94c0e1658ef2a5ef3a9c1fd52df8bd219e2968c63d21911d4e3538752a59f02a425252c7897e497a8c4c1a7124537762908ddc9e2f462478b418f80a2063a95fc6411afd4ad615085faa5671d8c3dc52b18ce60eb2389c6450cf51a660da86990e26094a955c2cb0c7e0c4294dc47b0a954a6601787f6a51318e431f863b18f14a1e097832aa4f715d40f78594a4d700bc9a8525988f64a7a91cc56d0bbd48de31f863d16d9442688484c8a34311048d05233a4662f7c2978bd2a46714cc2988bc8a1f748cc87d5235a6660642919c5250a3e2ee2918c5251a45483631f863d18113ede941938b1f6e13ba903c495248d47c6292851f186147a62908e34a3b718f431f8c42902303b440881aaa38b124c2478d90a35b14946db51a1891e48e28cfc0ff0321458e257861d22c546762f18ef49f071f442488f828ae315d42b892c2a33714e49cc518b9e7a4aa28c4d2a90f92493c28a8f0aa30f12042015021a0424aa28bec2670bf545b629c867aa2c74aac2645161892248da8afcb37163f148458f515d98a21484619515ba6d2435492351499bea14a45555147892a19042999286a287077431c911ca27b04541a99152a26b0efc22751218c7218fc63f4fcd9f9a0bc288ed2a924b21f2c30d937ea237446c292851f1b99446e71985211bb141368268a90a227445c88951198a4a35c288bc5272099444e6ec852915210ac61588248a223149428f8dc8a21f149c587510d97ba14845e2510ba216148428f8ddca21738dc2928dd0a21303fc289510798b634fc1b98e54a203194c2bc86349c2314e42988e10a1f72eec2908bd4a1ef43bc28f90f38a4a374a877cddf0a4238e268cd0ef1a32148469a50ef8a3e149468b50ed9baa148471750e587a2132286bc3d11e85434602a83e69e2f3c5c90d50cb8a0a2662864c56d202d431e3288634a1830f4485dc0e30991429685290b994da149454a50a58a52149c6ee50a186e6492c13a87c90aa6427692792a4a117422c292852714c9424e8498d190a522902849c5250a4e28ea845cdd50a522a32844d0891bbe14a454b50898a4a149c53750879cbe14946f3507da0fa2eec29489fca0fb149429389f693ff2ef429489fea0b7015c82bc0530991415690d92f71ea54146959865c9e873d0c930504fa4364bdc785504d8a3e2a1a1e6c3cd089d411e16593caa06714cc33d501787e6405c32f50258ec61f2280bc7d10ee21672807c5650c764962806c2cb0c92187a766c56d1d99401e16083a4a0034c1c7d54ffd8ca60cc27fdc1dd1fa33f449254ff78baa2ed27fac1dd1fe70b2c17543cb87964a227f8c02f10b13fb602792ec9fd70adc13f4fe7853e09fa7eec01725d93f6e05992ec9faf18f46994bef88e211f430943cd879a2fba1e1c3c30fd13f4e0fd827e97df0efc5f74fd185964fca759c3631d653f3e33087cb0e4e05ac17682cb17fd29560ae8a549dfb3bf432f4fcda56a19827e5c65b255218f431f8c4e9f9302a41c34fc7834a24427e1c1a104e93f0619e832a8f670d8c77d47758f661dd49304fbf86de3ce27ddc02f115d22ae01788aa910f00bc4434fb9834a09d61b98f3884e709d413982489f6f02a409646ff814e02a437f4fb3804e4b127d8c6850cf13ebe9cb865e9f5b0adc1434fab8c8a0dcc33e4f618ada18ec9e54f5fa53224f27adc37125524a5449e4f57a7ea05aa37fc6ff04c51a7631d869d24353d567858bf797ee1f8a7a6d29b0cf93c9e9f986609e2f18e434e4f158f7617e2785c6410cf53c1e8f791890aaa47c277ed1090f95130626086349de314e43ee4ee78d12158200ec01d0146098a766c3f30b393aee1b88ce89d670ad41434d418ef61f9433e4bf78f9a4aa25f7c1fb0b292cfe017884c91d718e492c48e5805e206245ec37527c222d6a00867c9097191478548418c8216723aec3b30eb9139603784e480ff00ec03f483f806a3d5a307c0b90c1d0eae01c83aa885b119421643a1832e0e822c8c0390b2120ee3459354900b066495847fd81b24b3a3fcc3611df91fb61b992a48f8f0d1c77347a18146006c05092c500b6016436686c9018e017c374801f014a1144375846b0f421c242a684cb010e1f5c1c447c1832e0eea3a3c36721a11d16027820a8e3b097437fc02b08a11bb623f84e31d811b2e14f83a88d3b3b1c32f46938c660cc2348c84b00cd174609f80330ba11816059808a8bff099c22645ed9d761a4a2f5c4830ad706742a445358c8e18f43218e8089fb3c242c185671bd1139602c80af17dd137e2bc802c89ab18e42ff44ad877a21ca219c68b0c2510b61d98453088d0fb62d492c0851702dc14541c7838e1d1a1ddc0e125890ee609e8d411d990e8623d854886ff0d9c778424186d6076e3448f6082ab17ac05585ec81d715947838f088197012c219806c80c718ec2b2926b0cb9)))) (q (q (ReplayFast.packedGroup 6 0x231c9854881836e2204464888e9103038c98588fb10a6190c440816b0e4a493c33d48e18c863dd429d489f82b6239a288c8e1218606dc9858511113d23860db880d11c24c2a89dc527036d44e698291f8919300bc46450c38a1222aa7ecc36f11cd3cee8a993292071223628f888c9e4b03fc0ac481d8a4e149440e48e98596525a473c2cd06b522c629288b0918b149446248e38a4e204a469c5510bf1231e0db88d30a6614c4463489f805e227a470c80f0a661fea464c507113f226429988ae911f23ec29988d090c70d940b441b7805e227c0db84f31191213e79d865c836f06dc7ec88e29003017402d85858c62188c19841b7836e218ca5a88e70c7a00bc32e889f0f96173c3ce88e11e12074c4008585109d21de166861e9003028c050805d00b60ce416d832b25020e122c2d4b511ce19743e5879d0aca16041e887c910ee083e39382cd22c6187a0dbc1b7022a083c40043f5806e3c92107c02f0a12227a0dbc02f113e142444781b705a621da0dbcfd911c623a41fa81b70b32223c10794b51002239c31e865b0fa61aa43e5879d005e227c97e84af096a430c017889f1eba3c9401b85850b9e23827aec0351eba4e4a861c14301c620927ecc02f0b92227a474d4b511ce18f432d87c925221f443b884db0c321672447c863296a239c4748fd9067a223c929837110ed3f6602e805b28ce0caa7b8c7cb07a2527a0dbc05d00b644dc0db94b511ce18f41a1834d10c63dc442741b780b601740db9136904b10bc26441b780b6017426594b511ce2004289840d00b23f6431e81b7027e447a0dbc05d00b6200402f913b00b23f6486184c722720ec401b81b7109e0d1c085888f104a068488f41b780b6016402e8fd9296a239c77e92b7036e0b44792cf2500d13dc61658f71062952d60178507113d0c46169836f062152ce99581d3049609faa58d2ed050d52be31a84c5060552b614f83a4828f179c0a38594a957073c131429183660a440b740eb8c8203aa0dec03903791da62338768a95304e4a2f542f86d250ba9e5c36127955296346856089cb0674272460f884a183a74cc4651d31528e20a803700cd4dd638586b526ea01923d7c13d0ed2104c93b8235001200043d754a1808e01b2a4fc79d0b113bfe1b38efea93b0d9c33c53a585664e9433b8612a937074c2c45499859a525e07392b6a92b14a461c54918a624a92a47c0a7015217c2090c12106611ca616683710e5152361b28ed8a9170dc45be422984520cd2a44c6310c460cbaa43d3210d6116de2db8634a90b0d940c8548386e22502a1cc19d070950c61f294389c6f0b8c9624e119c2250c471b5267a4ce3592a07d38b010d12fe25f83ce8a6b14d4a07533fa542184a156c285050e0ab413140f5841203d299cc2db1e413d361b88f4d11ed3f1699c8fff267e3f12a40c44120a951fe5f78086a8fb099c1c7547987c212ec2645477a8ee332c2908cb2a8ef147c2928cb0a3c3099c49e4afb95ea149457d51af8cea064284bd1e1212e46baa38c37306e22b22a37c4750a9551ae1b78b78a59f0254967546786da494aa32c193025d23d601e88f4a8c7064c06c812ca8c3113c2b983bf0b29517e05f811aa8b70a4c13141bf899213c43128633097a492428281bf258f0cc41968199025d13068fb84c1258d1ca639482eaa75302549d440f586d203d2a2cc29b0be9059e0b3818aa88f511c5b14ee38c8a3b8a933ccff06de32128fcc371072147de16d9266a05b40b48fb841123f1166e2cd8ffe97df2fbc9c54f6f8c723dbc95440f5a4be510c07a54378ca6510431a5423a84650da07ac0f505fd515e1b88bf0a8a70dbc67c54518066019aa26c3bd2885512e198944981ba18d2a23ce87049e33fa260c6550981511607a802ca8870b7416f802ca8730da41f09438a8830b84a20541580ba028ca0a544185c600b2a1dc47509491cde39b8086a873042c9575437992e0dd460b54318a66381a957d24306060b7401648df82160c12469c8e911be14bc4694e61896214e495746818d023d4c72385311cc150be07e8304a47b124491e542d86e20d62a14c36f12cd266e4cd89a70a7226724d7c9af134b14bc4d2542386e60dc46014eeb82563baa6d9cdb3091e37e2a0ec7330fc5035e327941a81ab035406b8634989b18e4626541b85c60cb2a0ccf8d2551505e1b88f52a82b016c050838506555046040818ca81f18ec710540d892a47146b4540b86e6494aa01c7e10f3a49827cdcf9b05d54ff66098973022a34b29fbcd710a42363a9facbab0a422e9a9f9c56724ad4fbe2908e52a7d718e431e8e2aa7cb18e431f8c82a23b077488e53e38a422f0a5ecc52117b14f7e0598eaea7bb26b42908996870f025c04a83869be739342908df2a7b7074c12453d784320cc29e9c3bd080d4f462b385dca51714e494553cda512196a9e5c3471db14f2634685e91dc11b2e929918b06da1b2a9e3c63f1e854f0e0ee8f279e4e186c0a553bfa71e0bf29dec373071d4a2e258928aa773025c9994f158f3a3c52626c6430c8a31329dbc34b074d4eb6982867c9f1f3e3c3bf53a9813215329a7c51f269d3edea498fb6a74b1a2c15983aca7431494618539ba66606329cbc6510c6a137e2bb84dea2034404016414b8296160a803c68b200d2fde5fb853aa1af435c26453918542491c2ab8392a71f) (q (ReplayFast.packedGroup 6 0x3e862f282b72a253aee8478fa099273aec6a94bfd97fa508c649806324cd324e6498cf306de31e2a11cc711aaa0dbc6754bfda8462ff40319429a852303c1ba8c90a8530dcc1b88bfa97fb324c1b9837117f92b2e8988acb15be0dd45835131a8e22b741b78af0a107250ca1489769287250c4a94925a846499a491c9230a3e249283fd07f04d6099c841507fa0fe09a4898552da71a40c29fcc3c709911c06044870089334fe424c552b8e461a8ca41c00907ed250ea418942aa532dbc56981dd18bd549e05b94a0a8af0dcca2b5525985e14a450752bf9b4214946bb52958c864afa863c9790a4a25f2854cc1b0a52282a846c4b9218d23563aa940490d70cec76f484585421d32416c06f00e20624416884510d522e69259295248921f6127807500de01cc038807921524234220815d10f922de45c852111ad22ce46a88b70a3e22ca46ac5210a4a2352a75c36902163e523f6d4eb0fd9548e01886e4aa43093c3a6551fa31a04f48a5551d827643f2762c09d01360e12478c02500220f9a43fc3631d89211642288f1049e21faa8dc02b00520b92a8cc1f7285d3bd62f28ef4a8670d84921401d850a0a1c00e9432aa2f18f47a14a2b9456332c2938a289457148c28f8a2aaa2b14942948a2aaa270d9c0fb827ea75b0dc49d691f88f0f190c08a8373071e1e1c3a855119e12167c0e9820d0491543e10e85d8837706cc0dd82eaaa1b186c175550b816611c425345e38bc62a5a4d7c467092d1e963d28e5e9337266c4d789b8aa1313bc27992c0aa0f0b34127835ea6ab4d5433e5505868e401aa81c3531d893f9e1b79245071e092c7f354ff8ace53fc32e550189c61c4206ac0d5005953fe3e587c929fb3d0c85dc3d1041d215600a885485df42ec17754fb8a020f9a167c2cf05d953e62aa81ac8f270e343c954f78a42297a408c0bf102153d61ba82d306b153c6a67932aa2d3120ca74508fa9e245a484754f38a5201fa74ec3391d3953c60be908e9ab70bfc33886349927356c6498375182153be14a8262a9db11cc204474da48a0dbc3a647878e661e1c189861d8c3a136aa75d30523cd423e84c8173211d45a60bc9168909f213c2fe42f986c20be41d654e9853617c2a73c6f90e3d5396013810e93c314844f054e38a4226aaa70c0c70235537e0638160a9bb073c12e47f580621fd220ec41d0959536e0188066a9b3025405484a6a99b004ca6654d785a60d6aa6ac2c906b5534e0cd8132a9a30c8c18d83a28b1b163486a54cf836a099c22254cd80520f9aa65c3e7005600a417283c0942328442908a0ca99304e483654c78a0a032a3b0c7610d89531652e8a530a622942a32c0d928c925b60998131012a004c036447988f20f141fd400b80164bd2483c53312da069c0d2890692db25b40d18a3ca987530c6a589770346292aa61d4c3152e06844dc54c3834e069448b4e6793a2141473354c184fa52f63bc824889a3179426854bb9386141472f54ad81a204c29c2c1050609459e1b29384a1ab015c1054fa782163c4a546c63b0cf5290678a8f6493c73c249ce879d06da1eec8b348358bf243542c047a599b20dd462f45e394821e94a5d85e3152a174c54986730cee2a3c41a82b50bee3e9a41ac353074a0db47a987e5106a173454645e3a9762a3c3d285e315262a444f18a629ddf494ca56918a93c74aa43e587d10f621a9c22ad21b08aa17e22f1c5e50bc6278c5468a91297a3bbaa5dc5c5297552fea56867ca97b1ec4995824f145552ee54985c7152a18e42df8a8d25521f2c3e887b10d4e2a4453194b99e864f4422985f8a95b0db4a5654b78a7a0c329edc37d07454c3e1b6820d0659437e86f865aa23b0d8498748358aca1d9c3b886a70b0221042fc840f0bae294a3d2ca410f4a1f2c3e887c90f3a1a9c92788350b8e0d4c3438a8f0b9a2a342e98a931ea63c242fd836d053e0e941b194b6906b20d451549fd8922298a41aca9524a6290488e8a8d0f4a1f2c393837514264f6c4fe88f70b962a4c1668a951eae1f2492787d10d4e4e6441a94b58bf24c2c8c548358e7617e48c5846904ce4b241af9321018220d29edc36103fe4c3a88eca41152a18e43d287c9249e1f4435393db152652d44f1911d13fa0d1c33e85fb06da0a7c1d154b594821e943e88363056a44ac54854b3867a0e8a9edc7a50f961e742ea85c514a62a3c2b2925714c51e969ed8a9325522a542e383530b9a175c5478a8d14a615943d2829f048a17ec3dd87bd0f3a1e2c2c0884107a20fa4208840f21c240dc23b92628f4b4aa454a85c7151e173454685650d0e0d4ca5994b7296a160c1b087a5145627f439688f6a96f278c0ee89fd06c20eb29edc5d327b552d62e383530d0e2a3c1d2836d273b3d4c9ce8f08a9670ad41b192a9152a0d4ca4fc68707594f6e9548a94a7270cfc1d15329866e4ab2987c3371d394c2e23492e8a257159c3b3877b2966160a874c36305761a2c1d44f758c8a3dd49524289816e01640ce8288a19b11ac1db83f6a18703040b04f25886e02dc47dc55b2875231e059847125da005c22848c5853e4f6a458c05b00b23c92440c63d257114464588511036e223c44048b1918a06da447c53309a9220645881b68a23144446388d08a23220428880a50142152c0db88c7111e232602d930f119243a409e90cc919304ec09f912a918f) (ReplayFast.packedGroup 6 0x419c06c905f023e41cc05e801b0042055c1478293015a54f405c8fa920c641dc09e846720da4cdc183830b1c1d0a4e83d80d920be047c839846308fa120c23b86d120ea41e483b941f076e134c2db83f68513036482f947120ce0a24185906f060e41ac15485b0851341ac154947120ce047c83980d920be0a4c83782bd05120dde7d48f9120c50af6835829320de41ec06c905f023e41cc05e801b0042055c9da84cb09a641e43cc95351db602ea149c2a928e2419c15e829307f641a215ec11f20e6036482f801b0042055c2318467015a41dc05b954d1f510aa683d947120ce036482f811f20e6055c14d829520de41a4185829308de119c83c90770ab64f52149c35706ee418a08fc3ff05520af41ff859701b2417c08f830b20de0a4c08f83070b63055c1c4429385264cd483442bdaa96036482f95570b62118c1ff859701b2417c05e802900d6103420184cb023649dc15e45b181b2417c05e86af265e046c26585b12a7241da2d8c02908c602f406c905f0d5e4cbc08d84cb1d4113b68378f2d20d10ffe01483ff084e10121ffc0d920be02f4009809908c60ffc3918137084e01b4aab8fa887ff11cc83b80d920be118c9b586af023e00a42658115080e107c214907129463ea208fc0d920be02f4014811f08c64ed426583ff084e101a1ffc11f08c61b4c97d85970b5e0854833411faa9600a421384030996101406c905f017a047c93b95570b2e0af69ba82a9a0ce16e483d416580d2000c10840db8616084206cc0bd0052036483082a920f60a6c14a906f20d20d5c06d83ff20e60af483c8f2b20ea0594236931487ff0aa483d829920ce0ffc14a9069051e41ac14d906f25de41b418380d920c20d5c11e906504fa099c89894ce87ff0aa40558029278213e497f40db855241ec14c9067052a41a405580dd01b63ab42cb85b10e1641ca154d07b07fe0aa483780dd01b600a475694590b2e16c483984ed02ae0aa4837937d20ce11ac9b943ff87fe1c7e839848120f50ffe23180d920c202f483d848308fa41e483a851d076e0c3436886ef04564d6c0b043fb804e098a154c0d920c202f4013907b05521bbc1ff848308fa0fec83c470b80524cd427cc46b09db114483a43ff80520ffc276926d20e913b606c906105521bbc05e802704c641a41ab84f887ff0364830802905521bbc05e802720f211441fdd07502ca0d5c1ff42bd89da0fea154d07b01ba036c0148ead061a4f6483c82a908ce1194839907509da16c423c42a98052036c06e907b26fa419c18680210036055c23193d920f21c7c385802720ee0af4831906b071a0aa42fb85f30b2e4d941ff53d99d5a11a423790730b62550496043ff84c641a2005c00b07fd4df6a9880dd01b6009c10f8ead0b6641ea08cc1192a8e418a2dbc4132a9516ce2d985b69e5711f422845ed884a21ca215c5a91e3506b614793d882af552c0ab81ad20ee10ac83980a9082a41c474b85a920f5055e0d6907702ae11a483c85ed2a9e3ea22f6c1ad20ee055c232907508d241e42159073085254020abcf2b1f52055c7958fa9085641cc21485ed28e2419c04a8f4b26fa4192a36c01700d93cae2f6947128da419a2f6d54b0b2e10ac83980a91e5610141de85ed20e13cae215842720e517b601b93fe885751c483381ad20ee10ac7d4841308ce17b483d81ad20ee3cac82f9063033641e42158fa908263c042fb80a9014e554e2cb85f2885706b483b8f2b20be119c97f93c126de025421d814f085601b4183804b12da41c4265904b881e302a795c1ad20ee119ca38906720c6412c2699079033a065c8378f2b06164bfc99b93c1026e04f47d4843b085751c483380951e9610aaaa4c2472991412e0d6907720c6119c3d7954a8d2311bc8259072885705bc83241adaa9606b48378199032a0674aa9906320be3cac83c842b0d2241cc825954924ee08d426584ad20e200dc9935549835a41bc0ce90792aa6066482f81951e5610ac3489073061a412e236907b07da41d2348c1ad20de067483c819920be554c825442b881a10ac212907120e600dc3488b2a87db0f141f641adaaaa417c831819320c2066c83c80a9012a41ec21a906d0c0212ac2a7954920e611bc18686f9048641ac1c681acaaaf04f48315555a8e25534833555383325546831813d20bd553ea3890670336067482f906f2a9b3ef4831554b9db63ea20d6c1770359552621384e91d824fe42015547827a550eaa18fa8aa8b551499343fb89020feaaa2c0350445550e117906ca4ab090c8364217842e4954949544981b65122707ce0f20dd51a609b813d025a417a3d6c2670f5a51a209ac4cb09a604d2780c4691e0155062119076844741b41119064aa7f001c10946038b2e180c2f9553d80b202d4056553b82e205a2a9cc4672a6f1194839907520f616a423c553588ee233a791c3c11e4554ce0cd812e9e7f119c04c848308fa41e483a90630aaa4dac97f877d26de3cfc207907102ae032a79fc467092e433479f84d30196053c82f4135826a417a144c46f051241e2a98c31b20d954be0a7829c82af055c836428988d6119c83a907700ea0a2211dcfa9047641b2a84c22320d951c6118906c82a305448364edb848e41b22d3cedb11cd168e2d385a2884310841f64dc98a463722340c67d0c721a02933caa10a463902847c4b92a11))) (q (ReplayFast.packedGroup 6 0x4a3400a810e9d430b347cd4e9b8d0e0d849db4e0f8c764eaa606c05f289901de03b907f225e09b489f49b780ee09a484b49559d4e100a389d4030e25250e65081a7190d233e1b783751a25224e23884508eef11b479842898512119c3bb4835831a01340c547df849e48e23ebc5df11260d623d7c2db26724402102ced3040a09c23d6c367040a4aba3c7c04d1fb51dae75384068e4350348e28dce8e3f30342928c068e17384473646d1a04e47bc20a91ea8d83054ca9346b7869a50ba350c4930bf11a462f281f91f59180e1b781a11e710cee1b08eec82030b6c19d8101060117fe12583588bdf068476745db86d6062a2dbc6390b6d16e633081410d521f4a2dbce390b6718e431e84f11c1116c61b381f71d39151e2488dc684430d8416d911d066e08841d244f9950214a46e344ed8052005c08744ad96be2d1c2498b24884b38d499d8e528843148c2f143ff936e14944cb43fb832e4a6a1bbc19725890c363468365074d0af611683a485532c3c28f8b0c853345a400c42958aca20d2147d3e7070909c62f38594846b0da4765422f86ea0b4c08a8f6e8447093ca7a41b987a2526a0abc4c907a216220a8c203021a0c0a09ad3b1036d047e0598084823b250c841837306ea2552070c17d0f25037e1b283a881b3011c74d400588d2115c28e81610de21bbc11586c1088e001403e4065832a0622005c3612651000609a8edb24aa037c05d806520ea418c0a890730016417c7d4811f20ce0004357932f2646108c3888ef70996165ca9f823480cb11b40704001a0c6047c833800b20be3b6c7d4813d24aa037c05d811d026a0544839806501b2108c00090710a8e12b42cb84cb26ea49dc11a411f8446002c82f8edb1f5204f492a906b023a037c04b815727f61adc390811f20d217fc3d6906e823f047409a815120e616bc386411d826a0c1c08e90670016417c76d8376823b0c1c0a890730016417c76d8fa92a12419408f907720c604f49fd86af265e047426585da823f0544839846920f241ec2dc811e82a3119c23780e120ed04d6005905f1db63ea4aab813520ce3b6caa28fa8826b3b6c7d4800b20be555c005905f01be026476d8fa926d64bfc99390490d5e4f0400184cb00d6084c20683f30b2e102483940d99db63ea401b8edb1f5203640ab827100c9002e0a8813502a2132c00584e720f1002e2378edb1f52002c3ef907682a303640ab81b8826b13a483940df81be41a4039813520e6017c0ab8151015a0a5483d4151826a1c7a06fc15120ee037c09a907328e2419c76d8fa9266a4bfc2cb93bb045e41c41de828f258241ea147cedb1f52054483b93bb045e41c409a841f20e508be01b841500d1054609a907308e6037c02f947120ce055c0a89335045e13b20a8cedb1f52037c09a907302a2165c2a394ed20e200dc2749551264d08be06f947120ce3b6c7d480d902ae4bd49b88003060e0c2c993822f20bd054609a842320e5037e0a8905f026a41cc02f8edb1f52055c83d828f20f211a4236907720ea4d0406f9062851f41ec09a907309c60a3c83b8423052716a47a8428f826a54da0a8c13520e603640ab815109d204ba0dcc151025d04d609a90770017002c83d413587d251c48338edb1f52055c09a841308ce41ec0dc906900e60a54056805b20be4dac97f93ff0ed61abc9e0800300d6045410841b9a8e2419c0dc84671db63ea420980d902ae4dac97f876b0d5e4f04265806b042204dc08a812f20bd0a26209806884e351a4831423b8e061ada117c1370259059634593a4826b41cc833813520ca08bc83d413588c603640ab907b08fa120c83a9079076e16dc369936b25fe4bec357936f07ee04d41838165047508be2db84631e7e4e9c7d4411f884e3c6a005d06d045e08c4833823d016e3ea4832809720c6180423b811f04b6002c839425b8b5217ba005d553036603640ab821326461abc9fd8137027a417c09784cb0015047e08f80e181c241e2117c60108ee10d425341ad877a108208fc46f20e610943484119817206b2070c55b08c6055c2a440df85320a6c8338fbd20dd0366014811f20e6036423184f881b3036482f80bd003600840ab828f20f2038406f907b090602b408c9077016e418c7d4813d0e450466070811f20e6036482f80bd20c61ebc39195491f51037e83d80e101be419c06c905f017a0a6ca3d906e81c3036482f80e1022a0c1c117906f023e41cc97f93bb0232037c833828920c2009c99a92f520d206cc12d8f1120ca09c4132838b25d241aa08cc3f300d6552a070c22f20de036482f84cb051e41e405e801b0042055c070907b090654d43cc93370232418c30194c9048e02ea117c11f20e6036482f80df20ce0c2c97f93bb278204641f9816f02ca08ec832411981be4dc483340e1851e41e40ab80ab0a99037e147907901be036482f92ff267a02ac05e815720c61a843918235299208bc7d440df8512418407080df01b2417c05e80271d5a046483d85b30fae087a08cc0d920be0a4c08a80bd061a49dc08c4293aa86047c83980d920be0a4c05e8027266e1b449938307283e001410f85970f1d0a4e147907901b2417c00d802102ae41dc23a9063015a02dc7d4813d0526132c467429381b2417c05e8722851f552c06c905f023e41cc26980bd2aae1c8a005c6a300150a26144907b28e2) (q (ReplayFast.packedGroup 6 0x427c0bc817521cd427e0008173213d2a5e5408a730a722a5a8b0c5db0db52f56919916117a94d8e0a7896ca64328e40ae8d049bbb18f46ee4743a49213221bcc37906ae1d0c9908162a28b452c1c69144911322243b242998532021a9adc65d0f961ec479e82670bbd486e3ce87b124c2116490d45e38a4a14a42f153598942184a95ed0c3290e50f284dd51d205d3af61b3909a84f709ec0c84a93952629ac2938dda9d63412c75e8eb09413025405484aa87fb0ff45048a36a2c32f8c29c8bca9f1b14c42978d868bbb114c2ee4ec79f1a196a496d2bd1d8e48e206ac059008e0352490c323052d247e49689291242458448f5357833204b29a2c0b909554d0619c8f12a6770d1ca4653378c6612ec25e938f04690f0e1e18f52a54b00a4228523b8a422a2a83ac9550b75330e1f986470f361d8c83a4c4f989e13c46614e6786de1ce462b4e1386de4a8a627ce671c263e7c62751878a4e461a704c5231c11477e03f93452701476ea2b8caca343073c13e4e6789e20dac1b3907c9c2713c41b3836b20fa13dc7098e6706d6461e28f852514c140062928a669ccf149c709c4f106d6384c4d385231215384e1b584f101ce2a04704c52114c5380e51180e712ad313e1b584f1145528fe037827c9477313c51f85211475313e29185291a2d0ff650483fc854707ac0fc802c835f0a8ca7381ae9413313c52583751411377ea8a8a24999751ac5c74cc389ea0dac8524a938a4a14a45494c5786de535a627c37106de287a620c1a523f1223e9f0940125491e26116941304f91c86a6684c881b706cc83580da8347068c6a28a91034226ca2dec17323f114ee1b887dc89bb50a4a11442586e2239a0e4c6270c5a18cca5540f387d2141428484f701e60b740e482e11c1213748ed853b084a314463484d720024aa2212c2c90a0a13dc28480f305ba0b8420381c91c12137429d91db026e109471c8da11cce2f8c67084b10cb61f2c39392fd02d6159c0718ddf2975109628284f70a1203cc16e82e1080e0724704850b09ba14ec8ed83e925521f2494884d717aa332c1ba92b90fba038c21244d7896214e426b453b9bfa384c6618c4317960dd43c885170fb913762038711080611fc43983e9111e16f426e8ddd0cb61f24927853b188230746248c4f185e14c48d0453ba1ee19f41ba8cc1198e327429891a1195d137631e87890cb61c843e4924f252247c487985330a76137418591de911f0fa4701863d0f12196c3e587c9249e315c8c3888f18b9461e8c3888f19ad461e927863d21be2f7c72085672176545a86fc3750a75315ea398e4f18ae33441ba92a49c07377428f865b0f921f2c6608dff1c062f24719c56729f91e2631e84b10a5e1e22704c50b0a0a442a6eec63f0c72313a079c0f30a0a13dc2858ddc9bbf18cc1f485bd1bbe39ac24890de8c9731343258c849bbb147c6ee936307d218f425885211bbe14e43c440f39c6613dc284840308fe101c8c388730a0a03cc6c485c50e4248ea079c50509ee142c28484070806027c02f80f31c66382426a910a9c1318cc1f48e091caa38e431e93371ca6125486f53378c66393c26483d12a2e16f47204e3380be13dc2848403013e03cc203850b0a0a0fa4212d335266e4a6c319933b084a4d047198dd3091e38e2719d29b26ae4d642e58e32a6b316f408153578a66123c6db5341a66e437a99dc54721bd4cde31e86391c11437e87290dea66b384472a4547892a151a081ce2f07ae371a079c0f3020600b2719ce2f0e1637f4a8b8e32a3d7069c8f55329833a54d2819c64320654c561b19502a097119c82540d982a603620a8c36702a116361a69518838b07142c644d18576134297dc03100d1430e0b990c2867f0cfc9ed45358cb214d2360c4370d814bbe171944a855b179415652c18c7a405a74cc4631d314a2e321928a8a6b18e429a45718ae615c2953c3bd27f14a6e6bc8d950a66362292ac053254d3e3e23684530aaa10b47c7843e864300a40158321025a04c40538401043d0c8619083291d4d490602883bf07cd0e761cb839d0cf11a4e3128692a3e74d649094fc7821203dc26f41a39f8e068c0d38a469f8f3f1c4b951eba3f24fa495451c5a6ae49028b4c5e524b944fe1b79096a25f04542dc510f86ca3caa470c11506ea0b4c4704ef586d63bd2880c3410619425e1698b20a107190c1b89405260a19fa79ecf3d0cb9420624185f0a0ff038c9ae4fc1881e41d25ecc21d1f812f065ec8bc0a0f7190483350798aca495a83bc1a1249a4fa48fc50758aca16727e9c5e706c60ad47e950738c76018c1e892bd0f96083c3e44ef383ba3bca838d1e3216a09a48f9506faa3e40ba836d19922aa04f481d506b8e0e1af4a79835c9e2b3c5493050698d1a3b82833cfa30bf101de03b907f21014196a8d8ea6a0c7140c1545061a2fe44dc09e9018a0bf092414bc297043d412688789da9fb71b6c0ac44c185b613022ffc36d0bfd3ef616992fc9f5b15943f087e30f3a1e2ca8845538fba154c7674761807a0f6c3b0807c9f5307747cdc79d0e4e54342c14f9186e24aa43ee87d50aa61d548fc4f6f86e214ea79fc3bb03110ace159868b01bd3cc627394649e570afc1d64edb8536067476d8f2b06ca3cb69e781909e570a6ca1c4eed805e22ac92988ae9db73db41c24ecb89ce534a756c4ed0af6) (ReplayFast.packedGroup 6 0x175c935400f88224762005c00f00be002c1a3854a8017003c2a5800b00be006c1b2810b00b9003e02f801b06ca1e84049805b0d1a19e4007802f021609ec182402f801e016c455802f11022132007c05f068e2cfc017833d10b20b2c455863f00161e8400d836500b61a3433c800f0149016e00d88ab00be0d9400587a1001e016c1a3833d073e00bc59f88590c7e0b2c052d2b701c6028e13c819080b722ac005805f05821fbc14f805b10161fdc9a185fd0f7a1f34954880e80b700bc00580a500be0b049a281b711524b5c24988948037006c27881b709e63dc200dc7ef00b6028c007801b021e4c343f7805b02861442051c7ef01461b0a0a1c5012531028e0a1805f067a209c017805b0a22028c2808858814700bc05188e90a962cfa0a1c00f00361fbc02d810f0126002c02f82b5010a2034423882f10a6039c0a1800080b7002c02f8361068e016c02ec2390609016e02f800b00b608e488e405b8fde003c02f83470126002c15a808500b601744068847105e23444348115210a050e03c88c081430ec41ed405d904e197c3e887c90fa61a9c39786a910261fbc361805f068e0d84050805c8147140440c40a180be1a3401780e325c20e9c28084c706da22644528b21022a0ec416b82d507ea050a02ec1b70a4e002c02f82c1053e17ec41540598d1a0eb2005c0590a02002a02cc00b085e06dc02f8059068e3b3c40e40598a96002e93584ff115613c4282800b00be017402c802f25322cfc44c80a110b20cf412488af10da074ca0c40a1a49a1f24397863d005e017c34682cb11d22c8440c836d01bd002e02f868d014602841b0800b068e424227fc8ab24d613fc0e9805f0d1a006c00787750a0a0be40874775805e038c02f810b06922cfc19e8f9710b113fe071805f00ba0164124833d068e00bc42c8b3f0c7e4ae443643498d1a08561b283ac834b22c4181418f821623920a0cfff2072155481b41358822468a077c24f0ee9030e0ad8c5680bf069427f818f06921fbc02f88090c76197c3e5873b026a030c1b483390fe2042c3f940c38a96226a02fc89b0a02063c0db81a7018604d410a814101de017c02c939f200903be0db818f034e08542888135028203bc06180a1014a134c2a288c881df03bc06184ff034a063c19c8fad10bd166623383f6842b13cc44d40ef818604d4017818f00be017402c8817036e069c8c18ff90276436c0779185098e460401b83b10512132c0a0c10b0a2103be21a889a8187017402d80c3223e063c2cc889a8187063c44d85990fd6030c09a8171005e20843e587d30e4e1aa40a0803300d21abc35893230d4a0854109800703663fcc0774821869213fc44d924d09e6233240bc50111351fae0c7889b0b32016c02c8fd48187226c0c780c30b33069c44640c380be016c89384ff0c76197c3e986a9028205142cc803301c613fc32f87c9026a05c444d802f0a960b9c21784c900d212bc358861f0d4a030c07744ff913613fc28081b70a3e236a27fc89b09fe069209ac89b09e6226c2808507026a226c2a581a5067214040db88e31da2063c44d8501036e1fbc41087eb022a069c7b588169da3226c280913a91cb08d4458c6330991226e01788950a42226a443c5e724b90d260d28887116222ac1a7834889ff0d3c27f48b1911a13cc44381a50a9e1444292834f1181228e0fb8234911b14040db48878b921964017818f110e3bb41b8886c910f1724457485b86de51f4922480186d609fa3fdc63b1e791fbe0178509114514362f38fe6834b069428081a509e620040db850d110e20340c787fb0a22493417387cb0fde1cec3f8885b02160da43f9c18b02b6315c3f9485b8a1a20040db85270fd5204e409852910b5200628481a48fdf016c02e832b06da200434987a10fde47dc3fd8bf7101d143628681a50a9713cc28085108a1b0694443818f014a028402d8059261a4b842798501021606dc0d391230a1a2344269854b1e75143602d81b7034e448c02c805d20c23eb4471832b25b20db431b8ed0834b221c0c7805d00b6016401788ab034a0f44446850d1d9e041447292990342418489188b110b23eb61858f388a1b063c59f8887115600bc44081b71f5a4be4458850d10b13eb644680ff1ee3149c4724881911a038c01784f1113222044364ecf82160da4462c4c90c660bfa458c05d00b60cac1b68ece834b063c44688b10a0a131c07f81b7231e069447248b1911a4a6426388a580b60164a9648a38a0a4d42446c05b00b205647e292988a1b18fc32f87cb0e4e017402c82cb05d623147d744ff89fe14342884887a82a174c2e688870bae063c02c888d0c8a00bc45488a31f561f9435385fb053e171c7d688a4911b175c7dd48878bae3fc23fcc56507e6160478288408693140c27a851086771794a4e418f831e1404443418f911a06da0abc055031d007e1a883610ff20cec41192ad0c660b7c0e985050a1613dc00f938f116206dc09a88270cb6055c1a448278c7a18fc42f41578f961e740ab43498a4e209a00fc3511d7a0d242858505214a0d4475e834909ee0d84956801f0c7a18fca92401f867607f41a88ebd0692007c28281d3104648cc845865b1ee21d0a9b9c52914594d962928c9a86930d840828349255a13dc7edc18b03223c747ed523385ba1fe284fc48d0bf117762ee85f882f3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18fc28289871dae1c9c7cc88c117691cc66568a5d05a6141427889871b0e2c84398873b29ae05746ca48c186c254123a1c2d7215114ee16b88cf2152294429d8742914b05746c44743a5521f743a187cb0faa1cec3aa94d7298a05746828c411b1114ee85488cf25521f2c39d853b29ae502c990453b8a0a14ea423c5271b411d0e6438a231f72328229dcc8714463f0c4ab42d78a76050c16b92bf25521f249278847105e0dd43a188a529222304464c37525521f2c39d8bab28323fec49e81d3167e2c32460c37525521f2492794910f9618e46c7856711823ef2452d2a90c721f2c6cd85671f7a23044528bac918312bc08590d685af14ec0a18c1d05ae1e7e464925285af141465688c106da0d944c3933b176a3bb4169811516421e7c39880e305ad307629d8143185a23041b687dd09e2307429c8c1e967f092c26848c986da23061608da28a77233c29d88c111922cfca058d07109614c46824bafa53614c429c8d7a974f53ac3f94b3f8a76232446788c10a0a502c4b4822f09e2340a464cc9b0a42327a460ccad1b4e344c4608da124963efc3e581a70e76261ca6b80ff02b6062c2ed836916323fec5da48c1995a14144c382d31ee6045477648a58e4e1cec7fa88f729ea2c3c0e9824b0bca0dac7f5453b919e30b45f88c050a7630848f58bf7128a13dc60e453b89e214ea39ac24f1a81050e0a18c2b1b6a364c65582d306ea147c6cf84f10a0a36144c281150a723dd216accab1b6a364c16a851f0a0a367a16acd111856261416a8d8509e2367c0d385310fd90b561ba928b0e6a425a0a1c2d50286229446082d3174e18fc52e8bb5256e149c0738da10a0a261a460c8a5185a2da45058f571192039c2828944914b2fc45be863f05964adc46087918a0a380a16ac14305aa22943c88b3f175e2e9e1ba8d97174d2ebe59f8bb5174e4f0c3e48b190e5e0ad46bb85251b4214146d184f1130e0db484b8d86967f30b459f836d16d2450c56682b51b46211a59fd25318591e461b28da718462ebc1ba879120fe3d5a452cca317e22df4656914315c2367415a836d1b4620ba16ac143119e0b545d387cb0e763b4c45282d329ae056c7c9863f176a4adc9e180e30bb62c62452cba70f961cec6168b6922863d5c4738acd01c609ee0ad85da82872cfc13d8d6f114a050c1ba8a5194ba14a46bb4143803e3bc431f865b0fba1f2c39d94d70a2e050c5284ef194ba261c5d385270f92368439790971ddb13c46c348a5919e2cfc31f827b1ade196c3e58eed28162292776c73b29ae297468981771e712cfe854827b967e35bc776863f02160da432d87cb0f921cec397827b26ba4f8213dc01f130e3bc41b6827b257d3bc684b8d8709e24afa776cb3f1ade042c1b488cf0c7e196c3e5873b26ba535a59fcd6f18523bb459f836d04f6211a59fc84709e22cfa776c8cf185a4aa43ea87550f961cec602810b06d25014150818b159a056ca6a88a29adf22bc5f88cad1da635bc1b6827b105d3b4e6568bf1119e35be6b78c9e9da30ad4a5e8eb29b471a3406f4d9da552365e3e4924f0c7e19f26c5c3471d7935be95487c9249e1f74a488539194213c464e4d6da72a4aaa46ac2a111a9295652a8d8a974f1974954863f18592cfe6168c2b183e3bc460e48cf967e301459f88cf190d14ee6168c2b180a2fc460f8c1d0a7214ea59fd1db06de515c6164b11839e098252dd4cd0015294e2948d66919b050c4664a4d8aca41ca472c9030a5225e2471c52712f9236e127932a91a344fc9228b0b049e360200fc105003d1fbe25c87ee919b29442908a4c89b30e3c49e829f04965302258c4b10a2e1362464ca0b0a4e3082460ca230a4e3282101c2030a52149c6b5420394a6149452641f186ce13240d284bd0976080c0f8802c915f288c455c529193522a652d85231b25229651c889f8a52340244dc19100a209e244cd085226609ac8a04895859a434a440c881111b223422b845321592236904845f21612206859921908b6482a436d30101bd21a69628f6c90bf35d42908d9290b336442908d7290a70f44426d163208d06de0db8d6c908f30842928c1a905f4d94650482b9a021494683482786de069c94e9096904335cc2928d9c8127024c6cc481d9aea14946cf4819975a14945d342d5994636946d18d0918460b545d74817816a01b2409d4650315203ea31818a901b042c9a0480b8c5e18cc83a4809832a062a3a1d3191b2d0ae615f82b88017002c3a147f7801649523f9c00b266d0a8e00582a28fe3002c7e347ad80161eb2102c00b0409137e00584de8fdf002c9cb47af80161eba159c00b05651fae0058f228233002c08c47a1801650da3ccc00b1da50ae600582b882cb002c0b241bf801606fa07ac00b01e9130600584c08eeb002ca214753801650c2361c00b255d152e00594408a23002c9c744ff80161e62146c00b05190fd6005925e815b002c056402d801600b21cfc00b24910586a6c8560811f0b4c62b836f1ee60e44063817702c2023c29542d78e76227c0c542d586de18fc16692b70f224144071815b0542176c588427b868e0c320dbc5211b15050e29485231ad102963288512812714946b7407b80164efa02fc6b30ea64ad201dc03b04d606d403d93f12811017600581072889016e7c1865a805f0344097401ba89204ba005c8170016) (q (ReplayFast.packedGroup 6 0x1f2439791f7160d219695487cb0f6218e4929918b09ba2b2c9958f490542093ca67425189e209422f0cbff166a2b5a21ed2a90f92493c31c940b1155094627b84b90ca209448ec836929d6042c767805d05fe0c141e884010592074c0c5815b28c613bc29684d5210e436c86b8f450c2a3dec89042518b9219640a18597068e10f4a75909304a2219221ec5c90cb2050c1a3868f070212e4328843d06d2042c264880f0bc2021c941925909dd17861b492de887b19843e587b10e761e741c084b90b2e26cc57e8fbb211a021c8899093145610f42b3825113ae17827ddc5630aee15e42c08b3f21c92bf67dd8f7128162bf2926c339020a3b7c0f68101073e1eba924c1fd00aa0c12919c5251a85030e0618faea413346431f865b0f961cec12883690316480e061947684a318fc32d87c90e5e1f443538a2b222622e4188909f04a24bd22b7c2d31f7a12d42b751ff967e144418249d7849e275c2938ad293670bcc4d984c8966b304c1509404960f2c1c5788931227e2cd28fbc2a1071e4ef4a2951eb86e2494a8f0c63f0cb61f2c3d88f490ace494c8c585df06ea533a8edc7bb0fc252fc2fd461d822a187459048ab89ba22aa03dc34706c218cc25e84bb00f5476650990891f2628aa88bcb1724c241364148a870a4229a2414c5230a52373240ac8b71f3a20a49e3881490cb2054293886491fb3dac62b836f1f7e05dc4ef909711f926ce1e886610f961e74509908b2126498488b904d1366180c66d51a3812e02541c480dea33f52140698f6ca30b03fc2ed51839362350c89f8cd8a22331842928c36a1db444487648c9919226c28c0c0e50add4506516852719b115be3978115062a06cc10987070d2a15bc259861ea27712cc97e4ff998b2148461d4f0f8ce619d413f42099ff231920fac10b031e132410481f495b331ec56c824f180109de13b8f0e845f08bc7024dc994362a9c4f48a4921ea28ca58bcb170a52372287ecdf90a522aba7fac51f14c53ee67dc8bbc80b30d8c15a805897f718f431f8c4a8d8731946a3808f19b90f7e08581f107c60f7c0fb86c283d707aca774005a40247fc9019175000a42aa5facbf50e5a1f5432f863f0c7631aa5fac8f71fe62fea5c0d17523fe40bc901918d21fa147495e469186d6020c34841eb802a07aca584b6d998a2b947fa8bf4957b2f045ca8b81157a43d45b64c478c76311a899c347224d3dc67b88c70a24f042c1b48ecf05fe447e1f183df0ee944662928bf2a1b72c9c2928b48a1af33842928cbe933326646e2913f197d017608381fd03da01727eacbc103ba3f4447b8bfe820f0da47528305020e1dd202ec36900ba1dd417f42b3812e025404c83890565284e7ea8a129ddb32241118d1e942728342928a12988f18f431f8c469c6314842928e30921f3bb448750b1942e14a461b42d78b960b5a260c4c104fd07d60fa839ea15b53d487b4fdb86a23f6a854c65905ad3f667df81731fb142466e08df92516373a83ad4e313292a2683a8a6b0a422a2283ac5290a46373a7e1c529132a3f0c6fc4ce79a4214a45244b4d9ce631bc5a68ce71ed63542839d3a90ac1414661d8529143540065e1852914053fee1f082dd167d3fe62928c3a9fe307fc9c24fdb86ca13dc07f8fda86770cec7d0944f010d3fb64fb852113f53fae294852318613f5629385291865287e61f8529143d324657e8d5498a730d42908c5295fb2bf46a7822319213f1e6078c5f18e225248f58bfa9f7728542938c5e9f7314845eb4faf9af233627d6cc5f1f2f149461a4f83942a14a461a4f75a91e0e227b8cd551cee2d446758f6b849e22e25cccb990a4a2e4a7afc0d12a653ce632c85129e4702641634ef1809e014c0c84be197c214945df4a779b7a14a453b4eed8a52264276ac50522113b4e346925a8fcf07fc74e4785856a0d221cdc7850fce19fa1cac3950735380e1b48ee49b4f120c2b04d718a4614a46e54a8f9ae22a3a260cfed05050fd61fa8573098136965008529177d367695487d50eaa1f2c39d837128324784a024d978a4239226bcc52519692a3e6bc8a8e9b1f073c13f4d898a4a36f26bcc5291bad35c629390009adf004c9994d1386ca467a651c4b909dd20d641a8ca1a6663db264fc31906612f8e5e3852517c5326e02384c8952f039c54b431985b60c6409780d105fd2cfe0868b3e9883454409e903681f703ec0ac48ad915a350a611c527149d307e2398954983b14e495d49ab8a4626aa19bc3371f4d2eb61f18ed4967f03e40164b179506148453247af8ca608741a1812102021eba586ca4314bb148c69b412185c60482162c8f7058a501252ac5211bcd29462928de292af03dc01648c98a4a263a460c5251b7522b62928d1a915719f46aa48a981a20cc2452d2ef258d04060fe8100908f35c42948a58902344646cd405986a201623a1c36d1b451cc64ed8529161114ee09c881082870b5c45482d7103a0b541b281430d160b5c6158cab1b6a0dd46d288ad26762ecc6c985051b5a0b046d1853b162e3fd41278f5e8a77179492e8b9f0f7e006441a806d09fe2fbc3c642d585aa0b5e0a182d70a761d0c39892a90f961cec42388ab06ea535c0ae8a551192007c4bd822f1af213c429388a4915722ac423ca23109653142828903045e13c452747318e86050c29d82d714ba211c398836d14ba) (ReplayFast.packedGroup 6 0x25cc609831501ca2d6c00643d387a615a42c0486586d6038c33087cb0e7620b46248c7b187218f402d48538a42393a416c19103161de40ad946318ae3f144b04829978219843e587270f3a20f41768c6d0c36495c61c43198b920c6240ac491248d1ede5b893f316d51e3e33087cb0e4e1e742b3885324c117868f08ba486331e3c18c878f0b7e196416a87b709ba494c2f04319803a0c6440a481f81ce29e4523913f14610c6633087c925220c623c7c01d0b7e196416a878f178120567e78bc08f6f159c33087cb0f3a1c9c9f9926107a2458c8238feb14191e3e91b865b0f961e744ff93f30f1227da18cc31901ce148c4d447898a462ee23a9cb9316d6502c5e3401f868e3fc400f4717a95a04c416f8edc824353ac3a9401d8242007421ec34d06ce07dc9c243199556244450c8a7925162a1a155c1a123cd098e4c9852912210076090801d0b92072615a8d8b068e0d9c08681c928264ac4a8942518ca218c44328774845f0a1c14282ab04c50076090801d0b6207dc0a48815024216c400e8ebd021a07dc0a485c90b8a09440e4829f045d072677f81f704921de403690a7012e0722128c1210b62007475e81f702921e24a09822d0a6e1e3ca89867320e60c6200ec1210b7e16c40fb825100390f6688d926121d9094627883190cc2063c3e583d10f3a346488d926104a105464148a68803b04842d885bf0b8a19642e48143087a228c3db812103ee0d9c2df85b10b8a17241189243087a0c0c32c814311461adc0a8851309be0f6440f8097014e02ac29b801d094e19cc38b43d983a2092c6ee865d0f961ec43ce9117162e0f5c99583d8903f04841b381f70b7e16c42e285c9087a0c0c32c814311461adc289824304c6544c85386730f1e1c5e2b0852d0e2e43f4a058ce68e2f377435b865d0f921cbc26a805b1332349221ec65902861c5c1e8843c845f377432d87d50eaa08bc1af918b19cd20562788318887b19843e5879d087a205493084dd24a639e240ac8df18f510f66ee805b07b249846f3843d18690f666ee8df519720f6461c47b7902a22dc7ce83d7103d1c5e31982f3099104862df81208d8718cc25e84bb0a220c0235bcf83143e1b0c29486b7180d1b0e5078a19141a0f5ca8b46b78a52251c617907717e508be1c9822f071d15be7768af486bf292c2948d2486334224509940b212504862e2812084a3421ca058fc6845f15bc08e41b9a8163dc2090c22f003e06e4117812105b6194c1a6821d06620cb40cc828f020a20b492641b9845e007c117812104a214145fd834d169a196c3e587d50f3a1cec3aa83191b921adc0dc8ece8633149c29185290d85094627b822f845e094416d865306720874196833103320d8418c84f105b6194c19c821d065a20341b6826fa4a64222128c22f05b6194c19c821d065a0cc40cc836d02420a3c1288319025e22941b4802101ba4fac32d87cb0f3a3eec6a889bf0bde2a72128c5c904a108be435871702424f9432c865b0f961cec3db826f01c6042c3f98529197641444d58523045e2d847158cfd1d0a44bc169824f02ef05dc1af426f868e09bc76e47b790461edc29387f32266144a435c717068e04849f284f10cb61f2c39d87b70a4a149c3f98ecf02920f440e98f451bc51fce5198aa7143627a41118aae8e2f04849f2865d0f961e7438b8b4d10d653ac08587f309920f4493088ab18f521ae9f2865d0f961cec6e4886b182a253c6008c8312a70dc42f748dfa7ca22ae74283d919e921ae7e18ce68e2f04849f2865d0f961cec27887b70a3e1c5a3dbcb451cc63194735822319b91c5e7258d3d18b2334c7b58b3a82f753ac893851282930da446f412182f61c5c00f82db0ca60ce410e832d06620664090886b280e052412441218672194c10e82db065a3b1419c82db0ca60874196833103320a3c09081010f5e144426f83c70f6e16ea38bc17b0b921c5a432c4010b751c5e38b82db0ca60ce410e94670659094616d865306720874196833103320a3ca03885d070a094404e84b08e2f0b6c3298339043a0cb419881990e2e0d8418c880d09e2422238bc2db0ca60ce410e832d06620664147836d280e21741c2809d04a2074c258801b0632158c1b4814b0bc3270c6aa85ef154112c616d865306720874198812926fe1442128c3391dbe5284124417b8b92165c32c814304a205ec00f84b110ca14146ee865b0f92493c4d98bff18c6304c7b78c488963007c6ee85050cb61f4435384b1020a4822258cc6915ba481c60c417b84a217242cb89d70cb2050c0bd84b106c20d1c3468eee8963377432d87d50eaa21942f08ddd0cb61f543aa83d9192a47dc57543d98cb61f2494887cb0e76502c9f08d2d27fa12c469d417b9bba0f640bd8c7f18e23d0c1eb8c3e82f70d1c32d87c90e5e05ec67c89d11c4e0b4c590836d061a45220bdc34706c2196c3e5873b0e2e05ec7a481d3250209be31693c882f71a3470d89c316a233ac08a82d3049e3dcc1af836d061a0e94550829f02f609ba1eccddd0cb61f543aa8f7107b231fc4a98add18323d0c7a482a107a2074c1c786b3031e15be0d083fc87b3196c3ea87550f921cbc3e58b0711563d0c7a4856707a20f640e9818f146e25dc64c856f1a6528de7b586b3146e06844b349d784a2172479c49b3a816351469690df192922ae6b087d50eaa))) (q (ReplayFast.packedGroup 6 0x39ca1c9ce1d072627122d0cb95020e2e72185c93b0f1e26ea106c7cb0e4e1f248b1900c82ef3f442ef883c828b03a40a28177188e196c3e88771292a14a460d8c2f020e30da0bbc14501d2283c50b8a1925a2282a0a2c6590a260c2c0bb814501d2311c32d820d0b42227c0748c470cb61f443b885291a3a041c68a45a18fa21a9c29485cb0b422c2495a8d728b431f2c29487c90e5e1f443b8873b11fa16840838cae8b4326440d085a0841b0c2c0a280e9188e196c3e5873b041a28e44ed90f514450c2e32c85130c32153c18585ef1a19186652c8a690616149454845a18faa1d546f586b31645083618580e9188e083452290c9147908360a28177061603a4623865b0b42172c32d820d0fa116863e5873b13ce43d4517430b81d2311c32d87c925221cbc2d0830b1a5a4ff4301c3f309b6186480b430b81d2311c32d87c90616153c2f7c0e9188e196c3ea87550f961cec2948523011e32e22d0ce1d138a355c1c9d13f19d90c2e948872f148e24445518a7907e618741b98aaa84eb3fd4530417782ee1adc8544205a0f230e20bbc14501d2081485482750b422974623865b0f961e749f9896b0cb61f2c3ce926107a24fcc2b3873b19123ef425784c901c60b4c57a8d15049e05dc89742758b4214a4185898f0c06068413a8cea8617311c32d87cb0f921cbc3ea87550b4214a43d8873b0f3a3d9447e8959034217bc1c9830b15951686623865b0f961684854865b0f921cbc3e5879d0d5241e448646a98ada4b0452f45a18f3a295c54c93f314cd0c2e133932a841b08343538771020e4ad44ef420d8cb61f2c39d8dc8840b03a4623865b0f961e741028d0d1aae1eb46a74205988e196c10287cb0f3a0834623865b0f924a4432c86030342050c6768ce5198e018c1f98115225e0f4426d80e3095e1322106c9c513021d4c4de42058f961e7452c8aa3153641e45344145840a172c48780e9188e196c3e5879d0cb2050c0a2820d06161edc29485a112822524526894a8b43311ca4c8bf2861727bc50b8a15149a281a106cbc114322534a4c8bfe828b19641028143121e0d540748c470cb61f24397881f115605140e98f4917ea2e1c5e68b9b227e24e20a2c65b0f961cec0a2883d0bc21e3c4ae8fd912dd051632d8529056e1f4c35487d10ee2237c2b685a1041a0924030877904fa092c5c988b9126606842f7830b028916862d083f3176d244e2f282871dca1de415248df973a237c49d48ab91561e3c486c90d14ea290c89f8a2c915727e44f988ff227e27c240fc65b0f921cbc3e587270f3a2f0448c883d1156207c3a9490f840a1964474c33b0a25228e6a693f31a390cee2f281f7056e0d9c14386891dca0e04043833b2745081632c820506aa23a40fd80e9188e196c3e887711146243c858856d129e30a480b8c4a921f196c3e4872f0f961c9c487893f12263e644d5491394f62924489913f146524fe5d08a03127e180c5c5490f83f6196c3e487d10ee2253c4a38fd1107a29dc2ef890e929f15b449687fb0496167c14f827d041a52f24a3cb9d1276237c50048a3988e196c3e887711782228c6138a1918e6253462483f3292e31fc30d8840914720f407188a31156051c1e88947129e27342f08aa6929f1f443b6923d108d251e4c985e114d1081647481fb040a1c1e1f083e5098e1c1a102c3672486081408681a492332a6c4de8f99178123a632c80e90bb1237e3018b8891572a8c07389c4909b3f441e8857f1099228e53c80e7134121ae6358c6d020e3112432cd4d020e34a2414cfc10bf11eb683c8d1e8ea741e44c947478d124d62325c3632821135e31e864a83eb190c26b401f86c2007a090c12129d607d2240c6872629096e240825a8513104c14447078e8e1eb22f0c63f11d1136614f89b6840b1d1c10241078c8e3b3207ac0f5020d03a62e480e886331e749e1856724c22b4456483d10c7a083a188c6610f921cbc9e188a316010b3ea56880e83ab246487a893281d3171407441bba9b204ca074c5bf0cb2050c07481bb059e0c640ea8c6f188a18f402d8c3483ab00740748659028606ec16783190cc21f242cb863f1fa20c440ea896f0bbe34a20eac59709b2075416587d50eaa1f2439787d10d4e1f2c39d90f50bc225742efc03f0bbd17864cf8e19213e1acc09c92f50629136649385e116590c467e8863f0cb2050c18c8661062225bc2f08d2886233f440e9863f0cb2050c18c86610faa1d543e4872f0f961cec1aa870706220dbc10684d88e0f257466285e1807e1f242efc2cb23010c6633087cb0e4e1e743e4856724c23d949f9878f07a20ba48b1861f0c7a30ba167c1bb0cb2050c07486610fa21a9c3e58727107a3e7c16782ed0c360c646378c0f213e177c95a8ad48bbf19843e587b104ca1a5c2ef43198cc21f2c7cf883d0f3a4fcc5f941bb803a03a40dd8ba1173617845b341bb8cb2050c0dd801d0cc21f243978b7112722f3489f8b86837719843e5879d01d24fcc00e875281d316fc32c8143003a2f0433087c90e5e1f4435387cb0e4e165c41483191a9e385c63689bd1ce618f41658fd1022a03a418a81bb04264bd4383848d0d3e491c0f34319803a0c6432c814310522f0433087c90e5e1f2c3ce83550b2e4f0c79381e103b20ba41e9886b10ca228e4958ad7166244fc575486b8cc21f24397920d27fa) (q (ReplayFast.packedGroup 6 0x19641b58177059e0d545e082cb201a10ec7078315096a12cc7ae8fde818705140b3808901d2311c32d87cb0e761e7410282d704aa030c188842f0ada1f2439787cb0e7608340ea913f08332e1428f8b828187042c1b4860307a24984061818a84ab0954930841907a2180a16bc205028a059c04480e9188e0dac7b48177085e186432d82d70ada083487d42d78cb61f2416b878f17c1186632d87cb0f3a18641e892611b76149470546198cb618642b6820d179614945db4603974e4c6a2f7c3d100c63784292918287bf0dbc9424205828a446a0bbc36b07bd059e04481670a02424a0b3c08901d2059c623865b0f921cbc2808177040a168648585251209136e26d85290a46262a26dc9090a4224120b3c50102ce29cc2928a5e840b14a4293898c82ef44fc51541678a52149c6dc41458a0202260a280e9188e196c3e886a70ee219640448167180a309461390a902420d540bb8acd256a172c614417783f6172c4a78c2882cf02240748c470cb61f443b8820502ee059c0838c0882cf0224102817701d2311c32d87d10ee21964353816706aa136c2d0810715a24ad42e58c4a8b4315b462381fb0b96253c9608c4a89b7311c32d856d0f964b043ce8c4527e630ba1c9c79d0f6d05de1028089028a03a4623865b0fa21a9c3b68c13189205dc1c98ad7256a172c63d439390ce0c2c2e583d118f648f461c4177988e05dc32d4205811203a4623865b0f961e741028c470cb61f4435385cb18ea425461b430b8bce07ec138814724f615cc0848956840b31cc63593f3186d059e0a280e9188e196c3e887710f961e745d3810b024213241e8816702ee498443541778f961e741028c6c82cf31ac9308c72811303a4623865b0f961ec4044816702ee34345798d0b0fbe321a0bbc0e90112059c623865b02ee42a41c985cb0fa21a9c18543938f921cbc3e5873b1ed6234448e430b95c24ad46544177988e196c3e4872f0f961cec4c088d1194d059e044814501d2311c32d87c902ce0c2c0bb84db07260c2c2b68c47202d0e4e3e587b115ee1f7c64541778cb61f2c3ce8ba70216048426483d124c235348648d2882cf0e4c2e5816702ee15b404480e92582311c32d87d10d4e1f2c39d85a100b6177e95a8b1a8b432ccc87a8cc887270e4c0b381770ada02240748c470cb64b043e5873b0e4e10645968bcd21ea2db220cc78f15790e4e0b381770ada02240a280e9188e196c3e5873b0f3a2e9c085812109920f4493092c104ab2cb487a8cc482ef059c044814501d2311c32d82550622172c32d87d10d4e1f241c9841902ee271c49492470922264220cc7d10d4e2fa4561924709222efa1c9c7d10d4e2cbc70f9247092236f2188c65b0f921cbc3e5873b0c320b5c3c781d5227e2e2216bc9bb02ee2f9212ac7c90e5e1f2c3ce8ba70216048426483d124c209520b3c089028a03a4623865b0f921cbc3e5873b0cb20b5c1aa8bc1107a0c44071839302ce172c3e4872f137a385c89f8ce482cf1f4435385d928f2101c20c83f30a26059c08a892b132620544e64167a29e059c09994d30cea058220ccb311c4620546df42d7974e042c1b484c907a20e4c090818b00c6056c62b8ce4824307fc0904089828a03a4623865b0fa21dc432c836b01120b5c6868d0b08320d542d085e5056e172c8958d088b4342a468781fb129d10660fb812121510b5e044814501d2311c32d87c90cb2106416b836b0faa1d543e887710f961cec6238659215207ec2f381211fce0d542d0894f195116865d8897f0bbe35fa20cd24f01d236a43088dae811305140748c470cb61f2c3ce8089061610642d085cb0bde15b480b8d2927e634522f7cc470cb61f2426dc4db1739168632c80e9188e196c0a28089061610641aa87d10ee2168408385ef1a5d16860748c470cb61f443b8814501120c2c20c85a10f92136e4b881771a5510663e887710f961e74a75810b03ee07c409083d124c22192185cc470cb61f2494893fd1a5a180c6ab4089828a0dac0748c470cb61f2439787d10d4e1dc43e5879d0cb2022420c835509b60adc2e5830b0ada1aa4960861c8d531f2c3938ff303a6244c289461d979a4fcc5db430b8b960c2c2e58c470cb61f243978619227e177c5c44619979e1e3c70a44db89b619640748c470cb61f2c3ce87d10ee21a9c3e4872f028a022420c8355188e4b442f7940b1c5517be2b6865b0fa21a9c3b885f9129e167402d81d303f6103c7a28dba89b703a426d940b1395136e26d80e90cb2311c32d87cb0f3a1f443b886a70f921cbc0a2808908320d542ef8be90bde2efa2efc7cb0e4e1f247f985df252d17be623865b0f961e749f9836b0f921cbc3e886a7092217f414f825503f6179c08b44db81d2502c7104419974e042c0fb88e9099204841e8926104aa041c70c90951b7509564dd8e15227e338a044c14506d603a4623865b0f961c9c32c80890bca0adc474835517823fcc0e9811784fe0a1c38694bc811305141b5817101d2311c32d87c90e5e1f443b687cb0e761c9c3ce86590bde0d545e08ff3252e038c01f839304aa0fcc0b38115022e03b44c989cd0112124435a93fb0831059e3e492910f961c9c26d916327a6453c0988167026509561328dbf20f209549228cc68bdf1f2439787d10eda03a45d3810b03ee132409083d10726018c6f08e17247a) (ReplayFast.packedGroup 6 0xb5c0838db887bf0f7c29489e087bf27742918b1c81eb0f7c29480f487bf32c42918a24872718f42d9852329ed0c669b98cb4862b18e49ad43138a561d5c22343099e42137c3d0420d884a16f40b5400d841a0032142c1d31e4d00360068208811f0dd47a9400d801a1414047911a84ab01cc03782848373026429b41a38d323b0a047c00d0a0a023a07ac5211451023e00681b9011e068c07a8255037103d631f865d0f961cec07a8369240651520d1c1b9011e003408281a3061210f48a08f6b0dce2d02184c63f0cba1f2c2b38f4307a2132451584af1f79068e31f81b9011e068c184800d0b1a023a0d1cf4303463d22188c5290a421494540428986223fb2047c20d21f6003428281b90512003409b83150c7e19743e587d50eaa1cec18985270a52148c0478cb2862715f41898dde862b0a240dc800d026e15f40b8947706273f4431f865d0f961c9c94b803f05961f24397873b1ed60dbc62b88b90626031c0da81e70e0203b2188c5290f110a260068505051243b2184cfaf1ed62792144c78f21f50836282800c837300342828d188347074c1e8818e82cf294c52741458a4224d208bc3811eed03d676794eb07c203d2061c10901ee1e62006c00d0186045c0b384f118c5045e0d180c31426003427880c3022e180c1e881210cc21f2c3ce8144822f068c0dc81170186003438f84f30cc21f543aa87d10d4e08345bc8b6f1f222d92106c20d05122b4c5fc8d9d18d10a261448945240e246a144c1a7250a1acc898420d95b230047ad8c82841347c48ae41b9801a13c42e581b8822f045c0d1c4f10019045e0068c4f0186068c33087d10d4e19641aa81b903f6179c2df85cf022e0a7c10487fb0bfa3094630848f186d06e600680c31f5a12e433087cb0e4e1e7493083d1099213cc07190a927e60e4c619816b2231068e27885c50cb2172c33087cb0f3a313c0dc81d31eca3f1a0bbd18b27324c2c2fc40c3801a13c4061831502ee068c7df831082ef0c54061863f0cb61f2c39d879d001a05dc00e830882ef05dc18a80c30c7e196c3ea87550f961cec393800d178208347f9427b87620a220bbc315018618fc32d87cb0e760c6400e8121021605dc13d8c56863300346278315018618fc32d87cb0e4e19641aa8bc1252e038c279863f0cb61f2c39d882c862b030c00684f11a8a149468f43119462149c66d4309824213c418489bd1cb20f7c67243098c06042c1b483d103164db40ad8c5719d90836278820d10b6336c2928cb8841b2d0c4958e1315d505de30183d119ca018c67640c3818600340bb84f104a905de06181770019030e0618121041a003418484f10c7e196c3e5873b2816436c87a90d6841b030c090820c85af12542fc420d801a13c416b83090c7e196c3e5873b001a13cc31f820d0a4a351c02d8d06861319641aa800d189e030c2f381fb0b9e16fc08b830905ae4974278868e85af172c061420d8ade34920dcc3550baa0222061c00d09e2030c10681b904ab502c84441b9841a492c3e5879d04aa180c1e89261037109560068255040a18fc32d87cb0f3a003430184f107a20f6212ac63f0cb61f4435387710f961e74006801d24c20f4430184f109e609548548a9310522a3a12ac00d041a18fc32d87cb0f3a49841e884f10c061f543aa873b03ee0d9c2f28fe71455083631f800d041a13c4456420d8cb61f2c3ce800d24c20f44301817683ab006404340c381860034106863f0cb61f543aa87cb0e7607542788255124e43d44ae425584aa336426e92a284ab3dac1b792a31681075631f865b0f961cec3c781d509e2095456090f51709095694290a11995083631f865b0f961cec648863f0cb61f2c3ce926107a212e439d87270992038c94b8ab716f6093ca7a8ba4840b13c484540c3801a030c102820d04aa263c27885251361095600680c3040a08342788255034e14947df8cb484ab502c72f4253892a3752106c63f0cb61f2c393879d24c2213427890a927e624d45dd81a71f7e2dfa102c4f3001905de27890928187003427980c30c7e196c2e290a902ee2e4c3c78d1a82ef1f4435387cb0f3a4fcc84a8d50818718fc32d87cb0f3a030c4518d0a8187313c31f865b0fa21dc43e5879d0cb20d540618d1b1eca074c4a780891a41030e627863f0cb61f443b887cb0f3a19641aa80c303a618fc7a484f12465030e4a78089215241e46a84089856e179408b400d801a173c044400d81860034044850118c6059e2928c38801b003406180890a02284a074cfeb1421003600680c3011203a4623865b0f961e74280860307a205169308fac801b02242808145018602240748c470cb61f4435387cb0f923eb400683191566175495a8b74801b099406180e9222203a4623865b0f961e7493083d11eca010c2b380c30f621c9c0b381d9149a458c7b082d1223230cc1ea8459001a3b0c38a825282cf030c04480e9188e196c3e886a70f961ec45b585d50bba2dd20a2c0c3011203a46238c1118263cdc32d87cb0f3a303c93087d10d4e1ec460385dd0baa3052061c0890b9e059c0748c470cb61f2c3ce8145018605dc102820d0c0508160618177028a0814456420d87a2498445642058f1e2e620bbc0c3028a059c04480e9188e196c3e4872f0f961c9c6a78d571a5a05dc58085ef0c063f520bbc5651a5a22449fe840d0e5e)))) (q (q (ReplayFast.packedGroup 6 0x7dc2e280888bfb1c5c3bc80b5012e01ea2d7c6e71ffd16867e2808d0b410b1e0538095058d168608e838102da3d8c2d0456b8ba6144a2acc4a30e0d135e6fd852915610d86440834794da148c6e842f9922a14a44cb426f84de140400f426f868e09bc00f836105fe208c319911f099109be00f85d5021609ba11cc239074509be00f8507068e0be41b6826f21490be61d1829f01a909de3e187010ad613ba12dc4d713a508de15286348293384438593350a5e38b207ed1d92149035654990a52316422200fc01f0c5a19b407e8361068e4a0417f823705f1007e1a3801e80f752ac13e401f81fa007c11f911c803f4f2c00f80fd06c2208c96581ff0f8e189c31882dd01aa054c023806d07c20afc9588594803f01ec00f80fd046e012403687bf074501ee03d84f5104649fc07e8361060a011c03d8233048a176412883a305360e2404a815300d903f607e833704b5049603a806f1102225a07ec0fd04b60d1c0fb814881fb096c1b0834726a609dc12d834700f60d842ac80fd285e05641d183ad235e049402793b90711156616f86271046096c1a3807b06c2042c767881b0316518c2a3c3771945108624a855884ef09dc21044ada136452a13bc25b068e0d840858ecf249209dc0c84421868e052412dc25b09e201ea12dc347054a096a12fc5af0491096e03d84f504b60d843f393cb0bb216c41b087e7223a074c03d84b10fa6007447c88f311da48fc520425b84b613d403d425b84be08e403d84b910ca1acc12f82b5057e022c157829f2796128c1a3838b24fe189c12d94dd084220842fd87bd0f9a4f341e7921e8843108490f91b523c642d413584ac88434f343e886a7152617f424a84210a8d1ace1a3825f10ca4f2c03d84b9003e208c1b082390bb20c1493f86b3021a189c3188775097f113c25f486590460d1c03d836110ca10042bb908d05be0b748ff486584be08e41b083472796128c18284c70b7e227a12fd3cb068e01ec43287c70bb20d8418281fd1046089c1b082ff003e0e8c3ba82df26ae097a432d3cb068e219416e82f5049221bc14b83a290df4f2c4328347021a208c3ba807b094616fc2008143098e1c1a433c411237d219607c810d104601ec96587ef0bb120b632884df0b75206e9248c0c8f5b1c1c101478992f6261c298897c8eaf368c304c82d0031113e7db8029089d16d63d68fb4839316d40e48411082a48a22dad225207a104c911443389fe10ca1a5c415082647d212fc62704a210042f58ca2814706740b0407b80f6097c34383610696042c17f862d1dc23b3c92480a310cd097e03d8361068e16d41a4830d02163e9ca15818a83a3097c0e843cf9b6235d42498d9e80f70d1c03d4221930625e4249897c839340fc207904080f7007c1b0807b0e2e0afc2f688670a25021644889b50922263203dc361039208843468899223a49fc18288230c5a0b74834807b1ff6206c2f4407b844201ec042868d29261582042c07b1146226412482af044249fc31690690c120d8434681c9060a0434042863310460b743a98631079e17a412d85bf1e32413490f9221111a21bc3ab853510ca196a03dc8a311320924110927f0c5a41a43048503039244743c494ed003a16fc03d8142914708841b0868d045a0eb2435c86b2031226611083611131227e3838142913b268c4d6853913a9226634692dc8443007c28985d30441072600f81c88443007c11085128ea71dd43a94891891e12544ca486f9aee35a429c8d66907f36ac6bf85391b1908ee11d883e90d7472c20991ce90cf0d841a5949e90370b042e2878e8fa7229c44b886f1066206c43e889c8dcf1b9c8ca400f801e1f4a432c7d10ee20e4a356c6ad094d216e4718902909b16b44aa448b8bd2122a34dc6530d3520f68099015081e40423e9c7d3203d20b614d8f74903f2ebc94d8f8d1b411f4e80d840f2039003e00784150826475a007c00f23b91ede814840f20551eb6811826b20211e3e82f83a48eaf08841a3807a8e2f3d2c036810d060917b63468f2a80f716d4346836100f609141d6407b803e07242da868d06c20a943c784870f5a53b42f6841d0b5216b425d9339254e3a9c03d87570e2e0bd41d3836d0f6e41b426bc9a313aa135c83347b793a638a45af8c81022a22623d6c68d054a3b843c4c68d06c21e241d68239286649fc319863105ba208c8ff87a1a6ee0f3a3c7c5b50d1a0a94770801f03921e2438385e90b7e3d4490f903b082a483a03dc68d06c201bc03d84c9021a021679580848f13163c2f44707a3e61c1c85f9036842706cc83582128eaf01cc03d8b108b6b007c28942218eae140c2e38155003e08842da8c231af516d61a5871722aa3a6c2da87012442102426992168eaf171c0aa801f04423a6c2e3870108120d841a58687075a08e41228305098e43822bbc6310aee15e43a9cb3f05fd1c7e3218ecc8e1b123c6fb4707a69a103c818470181564eba2dac19d0b6a02ac1c446e7882a463a35bd34924391ace2c98ffb24fd1aa655485231c99088632782db223a1a1c1a5836104420df41138c9e8d333c6c1e7437f8e0e0dfa30ec4c50c6918663cc854b24d117be812865c872723341c9856f09ba3b342decdb70a46297a2c6ce311b96147c6eb456f8a4214a45388ecd150913766b88a66896b0c44257c275088f149c2918dc6887b) (q (ReplayFast.packedGroup 6 0x1741a6834f04de090c11e823104a20e0412f89250d8e063c1e884c300ee168ca478f1f05ba3ad4a778ebf214e3d8c3548a35153e03bc4f54077831e0e0449286c709e2130c1e8892505aa533442a88f1026205b408f807b06ce45ac13081e900ee0f7a03dc92507020c0c31386310b760fa47608c0d0156014403d8f63247606e20c7c381124a1b1c27882d50992069425e867502620bcc2d4818e85e718bc312880b0b7611fc239856084bf09bc006425180ba08f4046826f069e0d3417982f709e2131ca56838105aa003449286c705ea063e0e4848704a2063c12f8c4d20cd0bd62d285ad295d097e17e89d284a3455c7f0841122b1087e50e8529187907a61ef93dd01d22a2451d8115263e12442de418f9c5a275408a8c84823f273c4e089d512a22274389408d80ba0d3c04685d881130da408f8088811b01741a7826f0bfa017411e823104de0d3c1a682f5011a042c11a82c9221619843e5873b0316056c1ad925321ad02360858513101e249408582350c4e063ca75808d04a2047e0288190811b06b4651852d09aa12b486b85251a4a0dbc61f405d811a01741b4826f0a0a142c17a408d811a17540f483d1023e097c046826f00ba0e041b383690cea174c2e594cd17fa0bfc278821f053a41cc06542fb8fd60c0210fc4f1026245ac2a7855902da3d8a0f4c08d0ba6047c137805d07020da434c800d00e201bc4928f631061047e26380f905fe13c4098825f00ba140c32b826f0cee0da4046850105f6172c16a810d07020d9c3388675001a24941b084f103d213140e48b11023e41bc10f4361aa4e091499f806c85ff09bc02e808d0ba617f216fc04b00d9097e2e2808c843f24bc4e0899707ae09aa046c08d0a0e09bc1c0821f05fd096e0068b63001a3a1c67f8d6521ea321210fc5c9011907a678d94ed0ac1023625f8503011a09bc1c082fe811b09bc2e3808d0b7e0b52046c08d047e09bc02e84bf0b8e0d9c0f4808d05f607b40ff81fd0a0a002c27894cd00ba0bec0fe81ed00160f440ff81d306d209bc10f41e9801a027404f81e8811b017425f85c70cea09bc046825b009613c4282829d20e601b212dc00d124a0e0426384f10602141416f813104bd023602e84bf0b8e19d413784f10c9a096c0868105011a15dc036425b91620c02046c4f1001a24941b3838106d2043408294ad011a121c837825a811b003404683608c9b12fc278826f0b8e0034492838100ea1c44282864d0cc61a6636184c88cc700344928381021a01b478f92048c9b13c40e4848708e2096c83792a5026112fe25f826f0c9a171c0aa8381240912fe02e826f06d212fa326c26f00ba17f61b482f48be33a9c93992f68b433b9c9d483771d2100168a59175018e00122bbd52720e509ae8f291b704d642da044c2df0aed0176044805d26a5160e4e789651382275439a892e8ab340bc8c6914b0fea42aa02ec0890ab253ac02e41e98be207a22acc0890ab23af416f80170aef062c0c89333012a4b122acc10b011115260558fc883d301cc1c088f31092220c4928f0c83cb15942ce8f050b05000e0f2800303d112b66708d4b06de31a2223c097013217ca07ec6db03210226044850501f910066748d531cf6505c73743fd801a3a046ac8fab18ed01e66fd807915610f3e91f83ce81fb022407e850b214903f60448105270a07fc0e984f71bba23141e88f452115022604485070a0203f217ecc81022a38a20dccdf71b8630f45928dfb1a460a843c3408983721c5c04484f1016e0bf41bfd3a91dcd0bf60dc871704de022404c83870a06025c2f882fc860b129c38342ff82aa0bf600682f9924a48120dcc08904de13c428181b9060a0bfc46281d303fe0b7c1e8821f82620e0410f892504bf12b49ee421f9bba3d1458b41b98112140c278826f001a0e04a56892520de0be208ec11d0ac2524c34c411da9da1e82044c26f0112024476287171ef2027c04d8549023a41bc79d885710f221d4442411d9006147c3ff4089843e3af477f82dd167e18b40fb86330c4e17f4044826f07020b7c1bf84c705fa13d4098825f0802150c0dc899b023a48b49138415208506e675e837f098e0bf427a8eff04de0b7c098825f0e0e0ff42e381b90811100604484a287fb0e0483783fd0e0e0f14440844685fb09bc28982d50bb210042ac423789ea429210fc21f0ba609bc17a421f846e08fc10f42f5801a429211bc21f03da07f43a9802903fe09bc17e85a1043e07fc11b8621014a176433192de814b19340524237898e087c17a826f03fe07b40fe82fd04be1d4c1cf8381046e176427a84bf0d8e41bc7538707141251bc4cd9043244e104491544bf87fa148c2939361212508de2bb823685fb1d4c0148381026204b427a80a90d1e503c96f421f85fa087c38b87790c5a18cc3138b1104de02d41c08f1f240a41c4565421f860a131c17e86330c4e0b7492191ff0c6209bc1c0800d043e16fc2e684a302aa144c25f86b3119e0f3c90046b3870241b408e8085245d12fe27484be843f0c14137800d0d66087c12fc381119e41bc42d421f860a0bf426382dd0dce092412f85d9043e13d404b80ab09561024383425f84be1562373c26f098e128c38386e70bb213d420480ab1e451b9e26387070802171c28946b3898e0e04a56828109ea13a450482d503920ff429191068113) (ReplayFast.packedGroup 6 0x4b1c10c810d0ba63a7433885d70be208cc263850309461eb202fc01d011a09bc00e805f03fe002c082808900ba16c4086825103da0e7c07c851103a60b6c0ae90a500ee1a242638079044e4b1a03cc623023901de03b82210f3a1eec09a405f81e2175400581050a2609bc00e808900ba16c4128800b021a03c42e5815d020204149ee8e9d0cee1e9c02f806d023e086410d80eb0c0201e20aec077119a0f5c1a34079838e0f7c07a8a3b00f209ac490938d0b6901e61b88079217903ae33b867504b603aa08fc00b098a0414086808900ba3a7433b805f00da19d407c82db0b624b1c31181b9023a2cfa080c4c7001503c6044800b003a03c40d0910a81e3017474e8677021a03e400e85b104a21e6411d400b8112017416d826f255a3b7c33881ed03fe07f4005864f044e0cb4762815c8017022402e8edf255a047c00e85b104a207fc0fe81ed0ce20b6c005815d07a218dc2ea8b17119a074c110879b0ec604040788cc30ade37b212dcda70be901de12d8076823f09bc00e808900ba3b7c0ff8a3b02aa176428085090292150c9ee811f2351096e6498e7a84b312544fe425191e620c44418849118621f446e424d803a429211dc4c70b29088e1a38529247508862c38f410aca39f210fd2f1266106962808a5a8203370c2908e0681e339f47128cc326d9007600e85b1000502160428220803b007400187e70cee07fc16d83391dbe09bc10f859524f6188c2b981a5020203c40168ec5029a0cba0d2c01d03fe000c19c87e70cee087c93d85950b9e172c76f82db1d4a15cc08680f90349087e00e81ff00060ce42638ede834b2cfc2b8927301221f4c0368304803b00742e281a483a3217419641b98562074202fc2c300bd06960018089034a13c427b8fa704de13cc844908b2226424c10186391e860f5c51584db12a609d20d2c26f0112000c29a81b9034a196c3e887710f961e747d3801d0baa2c5c1c98263108e088c10f8d1e844714a483c8aa2843f37d46df8a6920ee32e20d2cfa7034906e60018089020a3b7c0e98fa70a0a422c7a49112834b14d432c865b0f92493c51590f714760dc434040eb8cea08b430940d5a73a4c3c075401d803a000c0448fa704de19640d28a8914760f7c15084f101a9069632c85350cb61f445448a3b07be1dc435382a1248e035428088cd072612440a841a18a0217620aec6c30016356c94682fa826b0f7c54492b5147504862e4880a81130ce4001c0030b96022208fc1a703422a52044c26f011201741a7800d12490226090826f00060cec12f826f00ba0d3c0448cff1cf62d8c12d8e871bf61cfc3bd8f871ca90226001805d04de0e040908089023e000c1b481210a0213c40858603032253349ef85a0823f0964701408980ba0d3c12f821f026a047c02e834f04be0484044815d155227ac0dc8a9e82bb06841c88e670ea20574399909709e2381a09ac25f00ba0d341a789510c8a160a08fc121000609bc19d826f00ba0d3c12f8c17192e35941a689750242047c39e8733212e13c4698412184de01741a7800d124a000c1a681a5024239b409a824b1f42511a090c26f00ba0d3c0068925000604847328cdf18ce397432281b9168e3e841258d408373191439a412184de01741a7800d02410696137805d069e00349188d48826b33fc4ea8c85034e1ce492241218a4a147c6e840efa6c234d203bce751bca39bc73d94811c7d017e9508746806b0c3c26784150269000e02e834d069e09bc01a81ff001a000c74189d31ac63204744864519f63eac9d687e10fd2068439d8755155a088c1b4850d16bd000e01a85cf006a0484137805d069e003426b82e7006a15f4137838103fe01741a7800d124a09340aa91b9069a017c13280030df64c8c2f38077034a3d4c3f0873b0f62090c118951323aa092c91c816f248a33da03bc00d182e3444322807680bf003449280ef047606e47a987e90eaa0e3c150805e849b16fc01a423b801a305c08f8645116907de6d68d750882364a0dcc00d18ee0ff45aa8373260d069600683fd260a272463b82ab1549017e5aa805f13d501de83384911a4500d60d2826f001a01741a78381124a05541a68077037207dc8dc8265081a0b9c118824723aa411401a823b00d106e600681b883d3060429b41e3a99e17ea02fc1e312a2017c56d41e386e618441e187e503421a9c95a892e80bf068402f41b9881a0b9c0dc89d31ac6320467d85011cd213cc4138e28837324940dc8cff1d0239ec5b18d65190a1594150931f0c921d341c7824d0e9e1e7439d8fbd1e124db4a6b83b503be11740678758837324940f481b904a209843208f530aca4e743f087e30fca419c3ce878b0d4e4db42cf859d256a010c22e81b30142078c381875e84c331dc5aa82d305425014984874f0e760d6c28b8e4684a333c45778f530f2e4ad20dcc40119d206e45a741e99ab2354c60b8b05192e3d4c9ce82d30fc21f9439d86a722fa0d620dcc8d50fd106962e48076831f39442908df6823f00346af8c17160a088c64b40ef801a2d8c67f8e891aca3214a238844811b14048524089946a14a465e407780ba0d3c2ec805d048e0234044807703ee0da412883030c4e01743188f95046206440418c0d0b76523c794818a8113023403b836900ba08f4085808906050236301807680f74dec71f4077811a))) (q (ReplayFast.packedGroup 6 0x1cc41298b23149a0222129d2a90f961e748a1852920f2279a128c0f9223a13c40928501026a2f4c31e81ed8cb6171411287ca824b0cf441d40f98a0a040458b8125020207b42788501000603e2126c003051107b612693e50cb61f2c3ce872704a24984129850103d9094e4ca8c3b1f3229aa128c9cd154e3e6463d424d800640020f6c3d7215104d695487cb07be3ea414441258b8a04040f684d1251201641b182c10cb604941b690e8824b1f2c39d87270f3a1f4412585e50006494c0928135225624f467c41ff89ee07fa11dc51f1c11088600187ce83ff142c76a40a38ce6028a0f6c10103fe1754110800303d908963ce823a8443422c944865b0f961e74112822083ff04042808003162e4a2432d87cb0f3a07fc11dc23b1f52088211dcbc717d641e45da423790aa0b92112d2890cb61f2c001822484432d5c1108b18844b3ea483e4221a0f22c9a09ac003026a2faa0ffc3df162e450c14441eda1160f7c8a1907c826b000c5e390791fed04964e18aa117ce3e64638408b8c0a06bc045410583da071a080c5bf011903ae3838124811b0414046947703a234641b890f6811b140408085cb020a03ac2f3836b04aa04d41e884f10a6a19743e587d10f921ec43b687710d4e493c94881ff011a088412982368443389c6d78e7f247a37d2046c1050a6a19743e887710f92493c94881ff0a6a19743e4924f0fa21a9c080836b0bce0414110939923160a7c13f824b125a20fc84a808d044a36f2110c65d0f924a443e886a7044107fe29a824d27de08ec0ff85211b2239147668e0483ff388c7258c1d1ab903ae08085cb020a153c0b8800309e214d432e87cb0fa21ec43b886a704a203ac29a865d0f924a443e886a70ee21f2c3d8822109aa17e4234825903fe425441f425988aa15b434e859d076e05ee28a831281d705ec075825388aa365a110d3f7212a0882128c24d0a4236447028e451d9a392a126cdc11be235cc7668dea847733246778ca91cc2334a080c5cf0202172c33087d10d4e1dc411d824d04062a4c889843d151d093633087c9249e1f4435384cb04062a4c8899089151e0b5c785909f1e2e14fa11dc1010b9619843e886a70406425454941018a02040211bcdc51bde041c6bb4225996e30746e542219bd237347308dbe83ff2c8c65b8bbf1b3a3472061c62f018613220dccbc1158e1f7c5c741058b9e0412086d3d3226a1212082c10d056a04142df86610f961ec488d858d28ee15b47c4815c823b04240c841058372172c0868105023a0cf415f830d03fb071c1be81eda60206966b781a4838f0d9441a41b98b7e071a0d7c68d0ac213c49d4410d8b7e04140e38365021a179c13f828728260cf41248779067e03fc9c9818b1f66516a086c1c70cb204140d781b90ce619b4459810d0b2a18bc2b984c92212042407b8618821b043433683e507c2152c2c592690a2504361b280ff03221b6c08641b98372071c08281af06ca0e941b681d1a4a643da0e3c1c7000604042e586610fa21a9c83e8a930406422451586390bf20214a4c8258820313c429a85cb02022a220e3c5cb0716141427b85350cb61f443e487710d4e493c5499113040642242f1843d1b7a40cc6eb40fd82a603f20dcc33d020906be19e8348834b467c434410d867a0924a688158820b0434104810d020a172c006868d06ca3fe40d78521034906be3658c3e834b1b2c62e41a196d614945b7410d821a06840068fd3049618fc32e87cb0e7642b4a3b41a1821a04140068365000618fc87d865d0c2e1f2c88d947701c61cec0ae935d2a0d05769a7915e828f2f1c40a8bb4821b172c08685e7001a51849328609010d04360ae863f028e196c3e886a70f961ec4001850109e205ec0d08d77021a16fc6f741a18fa21a9c3e587b10a4211542df8e4882f7214c6fa415d820a051c006815186ca1a3436541478b9618fc32d85050f924a443e8877120ea13c428090910a42392c7028d910b7e3b34722413584e2030c0a341238d962ed2090c0b5050d047e5da8491178d041600681050b7e3f4c2e5811d0496444c4968a8e823b16fc2f3926528c205540ea41058b9647640018105023a2f0c61d8a6b0bc214144ca411d820a4f9432d87cb0e7614a43f941058b7e041207ccfcb0f92493c08e85bd01f229bc8cd8a6081f3148c28280f8823b3f2c3e886a7212a2332082c5010209043691c92d10bf62edc58d8c2f04ce3f42082d28909e20406466805b02a2137496885bc81f330c45dc85e1131503c61c681ae81d72c9c95a8d24811b345c8cd8d1481132b8c29489d8803b0f04005d2711d55000e04484f500160224328826f00060ce416d821d065a0074762800b05b609bc3288339043a0cb47fe812b051e04a408687ee803b09bc00580890ca2000c16d8339043a0cb47fe812b051e16c400e8f131dbe12c4418884911063e2c47940898016171c044800b04de023400182db0ca608747fe869b02463b1414783850f5e02ac14d8120811b0234044817b049a0236282800304de002c32982db011208741968ffd03320a3c2df88a5258e00bc2bc80210026069202ed02d06961eda005c0890016203402e4079844a07440364077812201b202fc49104a5002e005801d09e208da005c08900ba017c327800b05b603e408292c7044e022402e805f0c9e002c08282db01f2) (q (ReplayFast.packedGroup 6 0x128c10e84c302931c1c1a74141a1a21eb2093c543094602144cd921c821b11dc2f94005843a176432780bb096a049c2f481710946086c10c825d044e08b41198543069e0434084802d098e1c1c368866708f23a9c19085af0cf20c740c38183000a0e3468c410d869e150c2ec81550bd205c4251830709924f4c89a866720ba19e42cd81411d5e061404a885d17020bfc10a810d071a451481383b922e505060c4814128ca3f120a0c4a3010a0c648f784d92165049e171928e821b05042e88f068177022c2e7833d0176022c19c810d0b7e023429a833d03a608042c981bf01c608e432d836d0f961c9c3d882f124a606e45f540bb8176022a086c33d011602ec19c81fd0626022a05dc5cd0a25022e04485010115022604585c90176022c086833d01f22094044837d05f612d2044c33d057e0ad4195946501a202241b28109273502262eb90a5021e014c044410d845a02ea07cc62505e502eea59836d0116175c19e85d5017503769e18be2817707440aa854302924882056c1352149022e05680f9067a022c086821d06fa02ec349834b016e06ba05dc68d025e004c03680b720e502b607c833d0116194c086868d1e06171410e837d015a02ec1cb82b901ba1614093848b0ac1049e241812681bb03e41be812f01ba00bc39040bb867a1a34781865304de08741d683490492074c10587450026014c09788631f8a3aec48a8901122e506447f408b81f20434056808b048a022c19e837d06f60bf42ec832f016e0dfa045c37d06f60cf415e868d1e060bf41a485d9065e128404580ba865304d411140f9821a1a3419e80ad07460b041948653043a03e45ec941b0ac25364097434da39611bc8e84329867a0e8c15ec2c10bb108561948300821b144c056c503067a174c2e3868707160af41bd837d042a0bd425a925b221e02b41a5834d04ca0ad4251815508c604341a792e90da10d3e2a18155103e48821a6c5d30bd10d2e03680cb1935085619e8687045a085425a42bd867a0af425a434788fe15820bcc17922de05e47b390d886771a1c0d043398bce07ec7e994131da104362a1810c865f02b424f84331dcd0c6648f891c8627173411143118bf21544785430f9e7e1322182c64f09ea09bc17a820b21aa415a13ac65304e90c0e27692a68603006c946812e85ff150c25194cd098e04bc7e280851336469c8bd91150b86416215ec68705ee0d9415e80d685fb19cc33b83ac85f70d9415a82bf05f60eec98080d3175a48d20abc10902ae132217dc2b5057e3a441ce40d781ae4a1a17bc36506fa0e9a0fec68d061a443c0fe42f58c9e0bce317863311490b761eb91c520f10aae17180d105550b5e7d192b485ab2c640ee8bb4858746ec8de841310790ac61e78e690e1a36c2155c21d1ff90a6e029820a84eb3ff406892c6823b18e47eb408381060472138d45b28260cb2039c073147d09be01382e104324b1a135c27f28260922131c7270e7605720bdc3b302f50416001810484c3109c2dd425f8d1645a212cd3e70711094e3ae93d083db0eec26441a1856a05861b28351075905760b5907f11cd041608290f702ba058413281a10a4a147c61881ed196105860d0852516d62dfc0b0884a83db4aa43e4872f0f961cec31c837529fe094a0d0c10503424aa43e4924f0fa21a9c0ae8265071605dc0f64253949a35b449e41eda3d2376a0b0c5310a4a2ee20aec10521f64f0c0ae41058a02041415a81a104a2368c38081ed033a181a082c50104a21a340d08105057e071c0d2819702c106960e381a52589041612881a11b4607b40ce8389012e04120f6c7010d1a52940b086ac8343094434582c1034217948b48bef04be021a0d0c1ed0342094c31f8be304b24f0ca7f8af084a7094c5bc41a18baa15f40f690a904c63e4c95487cb0e4e068413088f684c74aa43e5879d0832450c57593f315c509862be81a12a5214948a18ace83db0944160868b1b4607b48b4825f80321c042e2945883db097c28084f11bba07b212fc79f04a1096ea338da284b34f0c5ae4253a7862b72128c003051208161428135800604d40809267026a040410280891a362ef453292a904a60c62102c1350202499c1288101026a08142948a750c7a19743e4924f14ea28b460e8a8284a71f2c3ea87270e761d541064205826a040410242518112040409a8b0c844b08742bd41358006022409a822521124aa43e587d520fa424c51587270e761d541b8820d0aa6298a112c135044a2f1c5378cbf059a094431e84f11b89094695b80e72195089609a808925521f543aa87cb0e761c9c3e4863904a6148c1288225041a32c2112c5050449094e53489f71c662892128cb9319123d5c073850512d508965bf8953126904d6001813483470b440d14135851208949e18f270a52076407a813504a23d0c31e8639211213c453f4251a2262aac2788f5b06e229e43ee853d25e50896044852906be291c31c8f43026b0f5c188850111990226044838b0bc612ba044c5050112040458b40f9867a08745ec941b2a65022604480f90202196409a8501044904d6128813527862c9c29489ec826b03e488e813484a303e488e8288844b0cf43468363056a21fc2f682252a1e0922112c2b5088601b413e801528b502260808b1704a203e488e84f10b8a049428085350112089476b4089a286) (ReplayFast.packedGroup 6 0x472c1b490a3037a02e48e4802f239e119c22f80b506c2470a05cc1bd06ce02e48e541bd86d2428c1b391cb203206f401791cf08ce01fc1b792fa86f7132c825436f80621ac435c86bd0e9601f42938496837b06f41b490a3005e473c22b91cd08be49648e441ad812a16440d6807c86d306f403f80af20320d1c03586af06ce00bc8e791cb08ce4daa1a3d17f068e40621b3c1bd01323d1c2718427109a3c620dec1bd005e473c1acd1d10aaa45fa0ded1d1037a428c01791cf066711a403f80991d261df424b845708be0ccc8e64257898e47220dec1bd23960d648e991d1239a45fc0579019005e473c03f82571e02165c2fb844686b302649c54333a53e47220dec02f239e474423481bd005e473c749877c837b01fc01791cf093a17dc8e985a9088d06b61ac90f080ff06f4206802f239e02648e981ad052616a427183331dee474405a80af111a470c851807f1d261aea1b0d38700fd06f6206802f239e21ac8e580b5015e119c20791c3214645fc8e4938703790d7e0a79136837b012c03f8457239a0efc0de833880ff01fc11f91aa817300bc8e78467017106f61f381bd0b2646aa05cc0af214645fc05a91c3047e46ac136936b0d760eac19c402f816602dc8519019005e333c8e980b908460d848e6835f085647421b0d1d30172108c1f6435f9eb21aba1acc17102ea3be48b840b9a3961ad437c86af265e00bc8e9917f0166428c05c91c3264a11ac1a691cd0ab60d6426584e7226e53841d0917086b3156c99483fb238e45c41c68e94805f02dc80c80b3214600c48bf8095026e418409f90f1005e13a4273834d27fe02dc80c917f20c2025409b813f21e200bc274834f898e43721a3c13720c204fc2738f5f21e10ce626390f0866740648e7886b082a3a5c8e44281a2fe4064830813f050243c2198c24f06b21f5c3a086150fd219f2197c8d327310cae324856706ea476c82a867d20ce1e743f187e50b021e2c35388290eb90c862e385d324a2120218cc2630fc10c4e2a5833286230a1c122824305490c1674987b485ff1bfc96241f1821607c20f1c67d0fca1a9c6a081e326a90bee19e8f0285eb391c2908dec85e7190c8b642bd80062f02146c3b308b61ddc9b3807c84cf02a4252824129b1066e00a94e481fb44b409f90ce81f70ad407d836501f903ee07d835105820afc0cd840d04ce1c1c15a8eaf1a25099e23a8267061a4d120cdc351057e0b040cd847504ce0c3425442679f0a0a3207dcf8501f5066e0cd8351055e0b048408245207506a627f806f1db503ee1a882b5057e11fc07d82b8833704dc0b8838b00d61ad437c81a906a2099c8c9813706a2066c03586b10d7a05c415e8f3505e6120c15c806f21310bce1a89198857b0d448ca419b80c20d4415a82bf01f7065c0cd80fb1941099e1b282b5057e01d423d82b9032e20d2125c02d0a964f5a08cc1191b4d08e61b6848084530b2c1b9931c82cf44e47b740c5818a08e20a1c22d1fa103160628d7d0b9603146be85cd02ce360c6c38d85045235fc95487c9249e1f44353925306da4a540a18d031e7a0c4414f8da31af5050e0a18d86841b07ec0804143993a08a494a80c51afa0b341b88f4d0cfa074c3f087e90e761d54106942d280a293c125829f04ce2c2c2f38800818b08a46bf8d87252a32740a180c5057a360a062c371059a15947a983c320f61f843f485570f3a1c9c39d92fd041a16040b58425018a0ed422e8519096e14aa15ecd87193a050c8f585d31b09050e64e82cd045215f46c392951afe340c15e8d8502861974a0c91430f961f440e98b0b067a1cec353836305e6360c80385ff09a10bcea5a8f54857b0bcc2e98d8306a60af46c042f3993a08a46bf836316160b1e0ee88f70e561d9c78442bd845235fc6c38687252a476c90d8d668473000c5d4422d83a60402114c5c71b0a08a411685bf1af908b66c0856711d6361a114c5c71b0a36040e981011afa159c6c3863925521f2c3e88f430f621a9c2e28d830bba359a03bc01100ed08363aa872d0e82083210cc65d2552086210dcdb51a220dc465542198c7636aa103d48b172107ce10381f3005908563118631045252220fec13d2945074623592fe837f1fc426441b9820a00320c4d035207214747f7404f8b9607040dc801300a6013c0c48c7d04b906e60e08003041506be1a88f02830b1194229843e83074cbc98b84d308de520c595414992aa307c1a34141a1ce402409d9128824f1024203809928d9035e276810f0a9622a2002c5130b8e001428982f50176049c289834b012a217406b41278176001428981830ba6049c0a084c7094605220a0c64f02820dac409832b0662202471b818a8283174c1828184824f02ec00285130306174c3278141098e13b40d7812705461c6c45441278a86092425181270e0e207c9108f3b24c602a401741af8c9e09bc2e9829b030b0924163940701ad050605d80050a2605040c1c409015602a41c280d68283174c0c140058ad6001410c80bb043a08cc0a0818501ee042401684a3024e131c0aa834f0e0e0c84836418586d6204c0c241418466128c10e81af09da101c0a041af8306101c19081859f8a049a0c1c4a30a86049c0c1881f2072441409f91968307150c2cd905d2986060c5ea899b120e2a5a0c1c6b72071001610e85d90c9e08cc00286330ed6))))) (q (q (q (ReplayFast.packedGroup 6 0x182053c04f00c2153c00d80a729463ba421f404f80c2153c00d802f02e245fc26391c9009e473c0d586f72776528c05a9018809f131c8e4804f214645fc0c3806102e2153c00d802f1e8e1b0480c803703561bdc9dd8067081a43744308f4e819b006c51094da809f013c12b40b989e21c42027c17100c2153c017804f0d82036405091cf2396103423381bc809f00f41e881710a9e006c01790191d1e473c8bf81ab0dea1bdc9dd94db21ba11cc421860f009e470a05ac501014102c680c801b0f55029e017845f0a6e428a050c153294101fe04291ce80c301fc03091cf016201848e784c72392029c00d80b509ee054c80c803729461ac437e80a107b6472c1d98711239902d603091cf098e4724053801b005e528480c803729461abc358932f0dfa02841ed91cb00120ecc8e68711099613a408d9136814f00bc20784152396036480c407f80fe131c8e48061239e006c28484f308ba262203fc4c7239201848e7801b099601fc206842723960ec4058843b203200dc05394a28163131c22e91c880ff131c8e48061239e006c017807f239603643889019239a105401b94a308a60ecc053407f898e472403091cf005e103c1d8807f01fe05340a98537226e45fc80c90a3006e07f422f80a7a65a1ac203fc01b005e3d1c4bc8513010a117c851804d0a6e3bd49994061803600bc263806110e250ec8e886c121ba207c27b878880c31424279806080d310d425240618036150c4cd91d0809f0994134826d2382013c8d54053800602ec099403b893201f200dd17f003644dc09b8139007643c200dc01b203204dc0298061239e00bc06591c928ca132c3fe843b047e09148e587792356470c851826d1d610186029801b203204dc21c823f2a4e1de412291ab21e2428c8e1817d06ba1aec3fe8f3100c1014e00d9019026e00bc029806900263aa2035c02f00d2004c0368429239610dc8e78467081a032c8e4917121e205cc8e88555037a428c8b0844280d310eca1290f1005e45c40b98f4b0ef246ac851824523861e4c1ae91c70d7606649668061869a4daa029c1370077006c80c8047005e3aa200dc13700c204fc83090f101a20d1c8e8801b007613a474f812f28ca09d405491710fb211e420491c9239a108c28e8f8f239d00ee00d8061068e474409f90f120c2034409b91cb007645c40358053098e472486e80370762000c08784ed009a428c0ba828d0ec2117c8e68893239d014e0cc8171014e034403084c72392437405c8131060e0cb431b91cb006e05c40cc91c70152029c8b8834d23a2014c851818d00fe0a341b580b50e3a4732029c1710332471c05391cb00c2014c26680b501620ec401b86a307f203343588068819b07048d581b107621bf434a83dd019a15fc3d4405380a6472a05cc06121ba47248e39171069a472c7a384cb09c213ac03f90a3295602e2035c061068e0d348e5813f21e241840688137025e132c26391c921ba014e01b86e5181500ee0308347069a006c8e8813f21e241840688137005e064c0f490a32a76519427084cb28c6064c8e580d100c200c401d91cd00a6131c0b191c9219a116c9a540538996195403891cb1e8e01ac938805307ea1fac11091c921ba09944448c0a8077519427094630caa064c03880d11e8e0f2c3fb803b00d73a940b4403ba8ca132c263816323921a8c605401b80c20d1c8e8813f21e2418409b8f470c66189c318806b214600c40958307063e0b8416d91c7098e47240b1803b23960d3400d80d725d645c206bc17501ad006e053801b25fe132c9b78c0a81af471c01891d101ae06b405ac0b5238106b612e8265286900ee0688f4709d204bca32809b22e205d414691cd078a11e438887f704c246aca77803b2381058e26391c90062018420690dd082a13a438891cf10e651948e684ed22e205c4146412b80d6428c0308347027e43c483080d1026e52b474f84cb23960d341a780d784ae01fe1d8952307ed01ae0308347027e43c483080d1026e00bc026807f0332064c8b8806b295a3a7c976834d2396132c8e3804d00de05c405c81cd005a0ebca53802f1e8e103443590dd04ce4f7a05cd1cb23824c4c97f86d30012001c9b7871528120fdc132886b27be4372035c19322e206648e380a7009a01bc8e880d1060e0b8416d854b0256043c1d78171098e02c48e08357016a330428e91cd078a472c1a6806a816b0d5c205835702c60de437794b6816309cc12e407f809a01bc3188627068e418409b8f470502006c18f8313099613a41d791cb069a131c035d0dd294d00be0488095016a189c8bf827b214602bc80c80b102e200bc09b813f050243c416d804d01ad00be13d90a3015e406405c91d1005e473c234807f264a01aa058c02f239e02e48e8846925b609ec85181ad0162470c05780b923a245fc01791cf0aaa02d404a94f903560e3409b91c7063e0a0213dc0b923a245fc01791cf0aaa0cca0dec45f26d223d20d6c02f239e02e48e8917f0aaa02bc83081ab0dee4eec0de40b9a75209ec05c84e3239502e60d691c9015e428c01e802f239e117c265904b0eca1af405c427b899606b48e4802f239e406427191cb006e09ea0d6c02f239e06b423386ed239506f680c807f00d506b626584e309ce44dc0d691cb00fe54aa0d6d17f02720ce205cc0af214606b48bf40b586ce) (q (ReplayFast.packedGroup 6 0xe485191cb000e21ac0a78778800f001c8e683b727764dbc01991cf006243c400d85990096514480c4041807600cc01c90a30012473c2aa8007239a11b401890f10036114c02790190ef2010420791cb029e44dc05f91d326be0a4a020c4970f061be403e403b801200cc8e78555000e473400d8041239600ec8e4804f08524062020c40d008200ec8e44041800e47341db80090066473c2aa846d0036114c027849720321e04025936f0b3100ee20680330072428c00491cf0aaa006c017843101621bdc01d81aa8067001c8e6803121e2006c01991c9008201142068437084640648e5806727760742022c03121e200cc8e480410012001c8e6801b008a45c406081730a3a0184076404580d2011489b854f000e4734004846d00361f6c0b88eb6808b01a42a7803121e200cc8e48041000e4734004846d003600bc05f853b008a1c8c0b890a30996134c8e58fdd10e501a69678033006207b2030c55d2185012e004852d006202e4269806100d500ce0048033226e012c01890f1017e001c8e6846d00361c8a025c4cb09a6012a019d52f203200c48788033000e4734004846d00364c9a025c41d2395011622d86688013474400391cd008a472c23580090096473c01c886b081e428c8e48245047e470c8d58069238e13948e94069814e1254972404b80d24742004d1d1008a472c00d803121e2002480c803300ce1abc00391cd08d64daa004c07f001200bca63400980d200e4851807f0012012c8b881970a8a120c8e9404b805e012c018815b1d7e176c9994039806243c40be803880d300bc03488fa80ff00242a191c9000e473402291cb08d600c4878801b0a9e156c8e78453009e125c80c877f0f061af437c8591214601f6a1f8442801301148e58007239a00c400490f080d301148e58007239a00c4878840d00d2150c004c4cb09ce4334004913680d310bc8e48007239a006c2a7855b239e013c21d9018808b109c271847f08060f1c01886ed0991002693c94a8800f524c8bf8045239e00c4878801b23a215540bf80072392006c37b86f327760024a51901900d2472c214871080d31bcc00480690036001c8e486f72776528c80c936f23a245fc018904b017201840c1806b80d644da034c007239210342078711239501168bf928300890026265800723924c5c997904b019a472a003c03121e2001c8518009007205f48bf4009800e428c00480d700d1001e01890f1003600bc03f805125da05c403e90190066001c20680670d621a9428480ed017e030489b946522e1001e028802f25da3abc7a39241110e001c8e784710abe1292003c02f1d5e014497683bf248215f401890f100fa4064019817100fe035c8e5826500ea006c20980670d621a9434f80ed017a001c0f981e7235501f60178eaf00fe035c21880cb248245fc282850b0b7e172c0fd8045011a0ac48e7403b82e23afa01cd1cf006243c401c801b0076406403e91cd1e5e3cd203ec03b203201f48e7803121e200e400d800901ae21ac06c403b80fa473c01890f1003600bc21880cb22fe053c89b80d32396119c07091cd01e2002401d40f1807214ea01dc03b239e153c2aa91d107f645c4078848f09262162078c03121e200e49c440e188ae155c2d540d380fa45fc8e7803121e2006c37680f123a2035c2aa91cd08ae16aa03ed1cf006243c401c801b23923a3c47a90190d7e4dbc36b80ed006243c405f80c1226e45c40a787fd28ca0dec8e5403b8bee473c01890f1007200bc06980e1099603c48e5803b2392032c004917f029e473489b845729523ae403e403b88ce00ea078c03121e200e400d84e9226e20e406640e181a617dc8e7803121e200e407091cb08521c448e6845708ca01f4362874b0936153c8e7854306b103862fb91cf006243c401c846701c2472401dc45f081e00ea070d1cf01a600c4878801b005e032c8bf814f226e02fc07091cd08ae19a2070c0d30862012c1df93b281a7473c01890f10072006c80c80d301b3118474640d7883e1c42069d1cf0036406474791c90bee3d1c206886b25060ef48e68e991e6a115c35f86c5267a1d2c24d854f019a4f4c2d685a50b820ef428984c301e618d2066c03121e2006c26584e928be44da03fc01b09e213cc92084f70b96542c03f4009a50600248e78069808a45fa004c02f001201a480c400981a6472c233803121e200e41df84cb0036019c357931707ee002406b913709ce47448bf803121e205f42aa80cc81af006c3b49277165649b48e840d3890e00bc435806989ee032a022d1cb08e200bc7a38069203210dc79284a7094a474406990a3008a4ccc120844280d300c487880d70d6a1be4034817102fa231c851406988e200bc034801b0a9e06aa06bc031287a43c2069c54f22fe11bc01890f1003605f43ed40b98996134c0309465226d02d689b80bf1655029e01890f1003600bc07080f121460994757406189a60d7a027d4a31dd2061201bc003021d00c612b802f00c202d480c80d9214600c405391cf0ab645fc8e88037239a02e48b880d3009e05b205cc175051900de030803701ae02e2053c0d7006e00bc03080b52032029c234846523a254048e640d9805e013c29b4037805e018405a9019239600dc8e78467014e095a01bc25700c2156c01780b520320d348e5801b082200dc97140d78a02) (ReplayFast.packedGroup 6 0xa9201bc035003e00dc026c66d05f500de27b800f00ae015432a84b924d2007475680c8806b003c0fc84b900aa00d47908655001e13dc02b8c4f07ce13240d587f71ed200da01ac00f047e08f4152400f89ee13cc007402da8b63c3a007c02d001e015c62784b9006a19bc2648311060e01349208087051e00642e2948e809b19bc132838b056a09fc14394130ef21b6436a86e1070605ba01ac00f0972132402a802d1e42015c1f38051189e13c427a8191015900b66278055001e015c27a84b90bb2179415b827f050e1de401682a509920cf492080870e6e0062016c655097249a40e7857b07821322007c05709ea003c2f285d9043a00b402b800f097201543378f2109e213d4868803524d217942d1804d008e091c03b82ab10590136251804d02ee090c07587f10405013603987f1015900b602b800f09ea00b201ac4b900aa015c007866f09ea49d4016c5e50bb1003e627800f002a0132007c05700aa195425c803524d2017400781cb0449003e02e800f189e095401680f70379003e037800f0caa015419a803524d2017462784b90af2073c202827f015602a40c3838480df003c32a8055066a00d4934858500ba313c278805709ea12e4651819d0cf20e5434780c7039e01ba063c5c50af5017602a803524d2003c627865500560f24651867900ba161419a8395033a516c037d4071e1d017601a8055001e49a427884f5189e19e4a09806f1e1d00d60078c4f0242131c278830709961b5437186cd008600d401583af045e4fb43649293018e1b7434a81b3036a1b64a0986de806b0a9425c803500ba49b4043819d0e91017632a84b909de423c94181d4806b1b341528655060e132c2cb803509de4a0c0438317279e1b6436481b3042d00d6314865509c649b404383170bd616ea007c4c7189e064c084812100ba090c09484f10326042425c84e909ce313c090805d278a0c6c088825501c6015c27a805504ca003c37487090d8e1b84367846f28b9003e0a7830704ca0c2492e85d90c1a0cf401a910b0cc21f2c393800f00ce250c0b590fa801f003c161883d082a219a01ac03500ce16e40b982f480bb04a4627825500ae13d402a84b9054a0c242ec82b704d5015e02b84f1189e017427a9347067a172c347405d8b9e015402b92690aea179c62784b903f601741f284c9009b0134117405d80aa015c9348573189e179c0fd82550c3213c409484f7024213d49a3805d00df061c0c2405d8bce07ec13540578b7e015c04385cb24a1015e2f383cc80ab13d402a84b90992038c16d84f1059206b2007c03503920174007816f24fa113202ac4f1096a015417082e300ae01bc01683bd189e12e40b68eeb06ee4e0a0b6c2e3258a131c2ed405789e2313c26381910969015617182e1189e13c402a805707c6014415684f50946064409a816d056205e485c41bd89e213d405641b1847a09f20d6d10b0cc21f2c39382ed21f504863bc812100d906ae07b819389e212d20c3c39d0429061615b868e82c7058c87d4183812e509a0bfc303080505de121870682eb000c01841738436012a0b4d125200604ec871416391ee51da0a9cf651781053ea7581f0829b3ea43a787bb272105160018354825f053c4ae81450f92493c3e587b10f3a05344b1812f12b6259c4b289610ace4e647b2932b0a7a0c540da8696829f173c033814d12c605143e886a7212a25620a6c5cb12ba25840a287cb0f3a175403393f312b105164b392a912c904be278947682570d1400184f50a0e001208dc3210f6502d605a8f52821f174c42c40ff8b9a06da033c98100ce140c86340f39f7a1464195406780ce03cc42c85cb11ca26140db898725524f0c3e8891d06d6179415b912a81e7261407981b7130e4aa42b386390f961f447a187b10d4e17744bc40f391ca26142be89872552462c3e887c924a60a7c353924f06da0cbc4be8da312d23eac06940cba5521f4429384d50a521a9c06585f881e3069c0b3408386d6020a03cc36b2821011631d80448093012403c40d781220aca069c1b701a6173406c885f01e2083406b40f190be4aa43e5872701e204040e994190f220bc2078c5cb041a03cc2df85cb10b203c410c40f3841a21641b2868d067a3bbc06b40f18f961c9c0708cad190e2b84076c2a12315038611688f681b320742e5820d01ae16fc95487d10d4e1f2c3d8885909aa17e42a894771b32366c3ef8b0e81af32b458c8daf0b7e093c4968daa81a706dc61680d3185604040e9941917e1034e60d85250a063082066c3651df5032e2348304817f3dfc00240bd867a21fa05ccec728ed02d62b287e10fc61f943ce878b0d4e4db4420840f0bf102c6324837305ad029e1ba8330811b05dc018407fa99a08da03ec501094d01ae2838501221501a60e9813480cf000c02740618ef23db2027c145126d012e6d681f720aa36d2022c6410c8e38b2020caef16c60dc4582403b96e60a0a01cc19d071100ce7a18bc080634f8c5ed402f84c61f2a00dc63b0bde167a00bc02b002e082a004c50903fd001e8bf803121e2006c01780090066473c01c8555214601048e48ebf02e206ac37b933d0076472c00380b48077002401991cf0aaa006c01c90a3008247240178ebf02e206ac37b933d00a24ccc01d803121e20ef41f385db25d644dca5484cb0b7e4f4a003c03b0066))) (q (ReplayFast.packedGroup 6 0x32c324816f014e278c8ed805d1572078407940d98b8e010a065c2d31b56029c5894089811202ba064c5d300850226044816e815b17340214089808603fc01d8089003e0e2c02185c7184a2ec432282cb21a6078c11c8b12811315f42fb838b008602241b684810bd1022632081e2807700ec0218341003e233427a85e70ce619bc0d087851166022201dc043003e19bc27a80ad106600ea056c0ad0086171c1a084f5252a17340db80af003e19dc33980c913c607745e08b7d23b61ec446d40c9808617340db85c7003e36a46528895176102be0878042815b010c07f801f176a36bc65688951631010e42f800301b2032c0db81b90cc21f2c3ce80ad02a62ed45e09261008619843e5879d0f92493c3e886a70f6213c4062817302c22162056c85f019606dc0dc86610f92493c3e886a70f961ec439d87270f3a036479381e102460814064801d06d614140628067015a02bc42c81731a1a05746534173a4c217e417982528193217c06581b7024618e49e186610f961e743e48b1524c2159c1e8820f0191048e0db8f2703a604d40db86610f961e746d7926107a2159c0018f2705aa1c9c3e4801d22c6031431e88771959032e42f80d9019615f40a180d28197172c42c8003024627d40658bb48247000c2e5885902e61a341b2812282e7000c1068ab90b9621645c882a123162ed206cc17301b206da0b9c85f0372000c408881902e621642e28093149a20ba0b9c85f0cc21f2c3ce926107a2159c00188190fa21a9c3e4801702e6003c062863d041e20ba0b9cb0f0d422c220b7cd770a4201ba0b6cd010a4234120b2c779294206420b0c0ad0a0a019a0aec37102b903a61448fd101d10566a3b90971c15055e1b28f2d1ed9052e33087cb0e4e051e03488f6828b041484540fb81f6058209ed05322ca04f48d2414183d61302096c2f111ee28bc073895e825336f42908e00822f140c6c48e0c82230d4c005410b8c8215943b387711e1205bc2cf41098aca0c1c330801b201e1f440b787710d4e4f0442085f908ce4bfa07bc63305920bba06ec147174903265708003195606dc656914316f9012631680491e65031e5da837516f902e67e2815927b902be056885927861a3419e80b9050a02ba05ccb191dde032c1b289da815f1e1409a40ad8b8a08643e4924f000602b45da8bb11e1613c40628539175502b605680af0d1204dc0ee813501722c4c5268ae0817317948b4836b056e1a440908bef054a021c19e82d8815b3c9c0018bb5255202b43e540af8006074c2e280ad0f960862056c79d0e4e054c7b288f7194d026604c92d5281d02ae29885391885029657c9189166d02562e58ccc80f32f6c59d93c31c7901be03c8d950a0201ba03cc06f00f2395400185b30cbe1f2c3938bdf012a390408081d311ee335a04ac0791caa16cc32f87cb0f3a374c83c8e490b8a016c729408d8946454203cc50300df43cc71c404b8006012a030c0b921f5017632288bc80af1f2c330404b801e022a01dc50b0175005e00180dd0006450c87d40138492072c3c7400b80760a942e285cb05821a2c09b8ed91e060e8c1b2800b03363ab414d8249052e0c9418e861c80170a9409b8fc50332004c191831f064e0924180801709c2002a009c199025a009c00988051d1500ee2e981370baa08fc2e282c10076011c3bc9485065100ee03b828b00da025404c83a328b2059201ac193003b0074627818b09e200d408580e309ea003c132803b07020e2c12f804b0bce442c08286610fa21f24353924f00ae3e7ca3b4057811a2f9a01dcc4f0076012c33982b50751012e01a801d189e12e40ab810b01ee015c02e82b50095017641184de80af13cc01a825f098e13d4411805c8097003c62784b90ca2423417281c31b1d00ee26384f1189e13cc27b801d0972055c01d810b01c613d40078145001a24948fd902f00961054208920123fa01e4438404b80ce34446da8d9f185608a45d9403b80da02bc0c6403589ea007427b84f3001e12e427884c7006a05140068925022d00d6310864b00c200d413b844f010d00d637186c902e20fa427484e325061c64366878d29be21c43788705045610b200ec4f5001e007427882b5001a442a00ecc4f001e00d40c0804b003a00ec006838100ae24947bb405780e200d408480f709be19440858181001e12e484682e50386468201dc3a305fa00ea00ec01d00e213cc02b805d8616176202bc4c70069012e27b800f028a00d40c082b5036213dc0078145006a060415a8c4f16e60ea4339823d1d65007615b80350bca060462780f7003a0a0c02e800f1e22012c27b8683028a3c4400694ef05f1012e92e82ff010d00d601a804b0052015c02ec68b057621b202bc4b90992012c1de83e1005213cc27a84f1001e176427b9463014a151a02aca511cb5012e27984b9099213d427884f7001e020c1f385cb03f6128c2f39463189e040409082b107fe00de10f8140806b003c2798c4f09ea003427b814509e2518c0c887791f8a0ffa00ed421050d003e279805709ea00d401b800f009a097c2ec400f801e08f425c865500aa015c007803509ee012400e926909ea002c1e4856303a6313c11f82270bb22184196870706da06dc0a5804b05e900de01a84f7001e015c02a8655097200dc02e9269003a000c75684c880bb195411e80498092) (q (ReplayFast.packedGroup 6 0x1e403380a506d63da4044802f019a032c06780b700de03240d387291981033e05b80950192069c037853302ce023c01d802f019e174c66940cf88423e6c3ca40cd819246b406480b7034e01bc29987ed2741032603c806f016e0e2c6fe80c918a203bc1658b210d561fa47d540c9811201e403380a506d63da401780c90197074c1a2836b0a0e04ac33782a501060482064c02f0c9e01e41c58067014a0dac7b480890a0e0d14024812a814b01e4037838b166e02940638b2902ce2b9a063c4f5005d02de4c5802f0a4a140c4d3409580f20224876408f8a0e00ba044c5cd005d01e6281802e80d7174c017c06f00d602240179143019100be03c85cb0112023c04a824f00d600bc69b80031eb62f5a04ac09500f1022603c85f7016e022405b8067018e0dac03586610f961cec393802f019223dc0e9810102ba34da064c0b7000601e42e58bd6816f000c047806b0cc21f2c3ce80c901962ee49f980b68197023c03586610f961e7493083d10ace1f2431c820e8193023c03586610f961e7465893f300761404a3b40c795ce00bc57c91eb00d5023e04785cb00f1023e71d806b00f2171433087cb0f3a023c6e68e4320f202b2047c08f00d602be8f59476811f00bc69d407980d601e4106808f015e000c5eb40af80d601bc31c808f0cc21f4435387cb0f6202bc0018bdb29722ee2057c2bd011f019c03c836b04ca01ac01786610f961ec439d87270f3a1f240378639011e34f47258e3d1e4e159c93081e107a2373c8b1815d07aa11640d1861e811f023c668808f199a01e4035806f0cc21f2492787d10d4e17e49cc846904ca1f2c3d88f2703b21a5c995408f80d601bc31c802f00ce01e41b586610fa21a9c3e587b10e761c9c0ae8d371a7652e468b407980d600bc03c80c7011e02bc57c806f23d62b9a057c06b005e4f0c0578d36811f0324037807900d6462c03586610f961c9c06388f705ce01e457382a1011d0326116806a818f01e4035802f00062e5c55f80af8542462c037407980f2000c5ed407980d60b9c03c822d00d619843e58727015d02de01d850121f502be47b8cd2811f00bc5cb88f7191900be057808f21da02dc15a80af011e33340018bd700d601bc03383651b460db401792a8816f02bc0478ccd00062f5c035806f00ce0d9459c80b71c75023e035806706ca041419e808f0d1a1e142f682f70349023e00190fb28ee02bc03586610f961e743e4806f0c72446c04783d8818b4e4c02540af815e01ac033820d0afa000c03783650b962f6c59d8e4b011202de95487cb0e763d5c83f9506815f01ac0378003015e04040e99477283243ea057c06b00de054403340a787ae02b2035c06f014e01ac01d80b70ec6031405782f4818b019c00e8e070e3e3932057c06b1ba202bc71f803b07ae171472884911e2a393205bc03b1ba202bc71f879b0f7241e417a85c5212a3942057ce4d015e172c72840af814e16fc17a80671ba2442c00e85011c0e00ec08392b32129029e0338b3d19aa01bc726800317ba0b3419880a706da0dc462d8d3f067a0c348854093892200ea033c067012602bc2828908815f14a404980670a0a262a049c067012602b6280803a8127024c11180ad049a039c033854f0b6e01a477e40ad815a024c545800313f616fc1028a82815b024c0568a7115162a14033854f0b6e197c3e88771020e2a1a056c4f100cd024e2818066811f159c85d4089812a334a033d18709f1017605b84771f4900ee044803a8087000c05d403b8086171c049816f00ce023c02e803b0086000c55c85d3015a21640db811b1722081c063406780ce023c0018b7c811f02bc064806786ea023c3f18733008613d406290970a16019a064c05d0086418c05788af01920c1c2cb882f06d600ec0218fb102aa0c844679474815f02bc02e804301962b8456680d315e603342819048819b00ec02180cf0199034e02e80cb15c20dc406380d2819f17dc2cb80430ce2494415480f322022bca065c5f70b2e00ec02180cb119a0dac33c815528ea3e041a280430642233a065c0430d0a080c02186870d0a19d441780f31055031e2b28f53078641ec3f087e30fca042c2ab879d0f161c3c9b688410e9611744d7405d818e017402180d31de6077416482cd17e2193c1a280d4818f000c9fa40b18a0643ea02ec0b1015a06dc2b280030c82010c06588592606031c5be84f51ea64e7483d82d300ba03143f081df03ae4bf406784b30f3a4db422e87588197000c021850b00ce04449818b908163010c058810e807702240018819007605b433b80430cde03640db8673268e03fc0b0852502462c3c27d850501a603140658066824703fc33b866f01b206dc021919d024621620b0c0ff0cee19cc33780d9036e4d1c021919d10b22c24091c2a10eb6034a07fc677008619bc06c81b7233a21643399347163236bc15080ff2a4232b207fc0d901a503ce1b88319282d036604492bf011203640798d6b008613d406290330a161fa40338755034e47e441740f381b215f404485251142010c33782e709ea03142858067019630841a280048197045406540d9807605b2065cfab283a3b8a01dc03b27ed02262818042807702bc0218353007602b40db403b811200ec00f80cb16d2036444a8acc8197032c06cc6731e05032e04482d30ace007c33b867301b2) (ReplayFast.packedGroup 6 0x1f543aa87c9249e005c01a826500c636fc65c92bb280a14f49734063a5521f2492787cb0e761c9c3ce801724c23d941e881d3026a053c03182410b8a00bc31584c91e2e038c65b816b177d018e65d805b0061015e6e08bf71bb500ce33087cb0e761c9c65c8bc11a3e05746fa401b996e23dc5df40178066041400d801700ae000c19e86610f961c9ca468bc1028e2baa02bc003002e19843e58fa91781005e01981050cc21f2c3ce8f6503a6447400d833d0016015c00b813522ce248a02bc01b00660b04082833d0cc21f2c3ce8f6503a60d2409a401b80ae19843e5879d0f92000c00d803116c218e4031856724c20f441078aec80c7015c5ac801b8cc21f44353801b00c617e200dc03300ae041433087cb0f3a0e2c2be85971e12006c047406380c600cc082833d00ae19843e587270f3a02bc0b580e3014e2d5c5ae821d24c20f4426480a50a0a13c431580f8814f018c01981050cc21f2c39388f703c2015c0b5833d0e761e743e483070afa18e405380b7015a023a05bc6610f961ec405ac4d527a2145401740af8066015c33087cb0f621e741c58af115d63d9499594cf231502b610e800725a63b240608290814b2d242498b2680c700cc082833d0006015c5638109158608740038ab51782041433087cb0f620c1c1c5932b02be462a02bc6610f963ea40ba8033000619843e886a70bf61f2c7d487b10f3a0e2c5e0815311b653c2019c057002e00cc9e180b680b7109405292ba80af015c57d805715ea00cc02b8b0309e2140408e805b0075015e0198057016e00cc33087cb00c62bc402b872702d602bc3ce80ad1e4e07840ec8b610fa21a9c98885f909122c9a056c3d3015902be07285051261029e2b487c510ed018e33087c9249e18e433d80330cb2015c2a781b90cc21f2c3938f2723d62bb40848ae9043a18e40ec81e10fa21a9c3ce83070bf23a4c234877d26e24b240038343025e018c176861b05a2160434a845d07a6125a031c1d903c20ba4072869509e215a489d8ae480af02bc86d40338066018c017403380ae005c7d4803280c702d42908063164e47ac571406380664f0c56f85c5149a2bfa019c0030b8a029c0198b9300c62e72053cbc717d6018e0538062806702f4280863900760f5c01940bda3d62dfa05bc0030cc21f443538031016e2b1c28080dc816f198401887d10d4e18e4280803b016e47ac02d8b92816f2ad45bd881516fd01a600186610f961c9c0348162816b147c58f40a58a2e00ba040c0810cda091c7814081854a0204043938b08fa067a040c66d0cde09941c5815707320204370801903521c2405285f717de0a9c23686ea814b0e2ca74846325d1028e280868d05f60ad46d187010d1a0bec15a8da30f7e0ad46d1868d05f61e14052836502ca028c12085e517de2e7c3a4802f033a1e32051c68d05f60ad46d1801d0eae129c93294a501461532052c68d0341025603c8d14811b2f440738a7c803715b4183892d0ff606d4046801a811f2d4c5ac8b4b02122d72046c15f0889015611f82a4801b000c006808f03a603a2006c055041a000c006808d012a19843e886a7014a047c2fc40a58006462c929829f0e8643ea04ac0550286023c00681d31f9a038c10483651de21a34a429333191e468a046c08d0006023c0e9803127ca19743e5872711ee300404680030062050c02a408f82020152046c5cb00a901e6290802e80df416c110405580aa0032035c539005d0156082802f14aa015402f8105255201ac01787c9252213c42908dbb2516263a035c10518a5017e08290ec80ab01547ed806e80ab01ac0a2806b020a421c03581050c7201548b3802f0cbe1f24948806718be26c4945801d1c150156035810500aa00ec035810500be4082035c06f00d60ad412d406b80de01ac082803b00f239e46f3810518e218fc32e87cb06c61244427829f1b460db41318cea80f339dc120883b21d200bc380938b1bce110412386ea80df01ac082813503a63f447c1406b803e04147dc40678a3e00be035802f09ea019c1b28095016a04dc047802f00f20b3c052801f007601bc6288dfd022a023424881111c69023605a8079005e023c00f835302220232037c06f00f2150c05a80a5011e007c01d802f091e02dc05e853306a60444251921c817b00bc2e68dfe816f0294047803b091e02d4017801f07ae02dc2e38111022e0a5470240b7814a023c01d802f00de01e42a180950a660b7405b85c718a902de0338365012a02d409b802f059e44f205ac02f0a1602da052c02f0a060292058c7070075029601784f50a1602546188cb11b8e262c6db88e100dd025601785c7012a01e42c64095805e01ac1a085d30b9a000c03380951c7a23645ed8cd3014a0c8419d8785025502961638b3a812b00bc27a806b005e1734343808f000600ec0378095179233046ff82cd016a3bcc1b680bd16510256037802f0b9a023c01d9147012a140c08187f8812b00bc03585d30b9a171c001806711ae38bc880850f24a2022a035c06b018e349c01785d31a7a025469c808f0076140c69a914700dd02562e3802e81130f841f2854a80d7000c03580b1005d01ae035850b005d01ae04480b7012a02940d3806f03ba1ca4064806b19a503260528089029a0252052c09500f202240ee806f00d638d415082c528ed02260528067003a)))) (q (q (ReplayFast.packedGroup 6 0x1a3401b85610a06038c1a880730a02000c278800f099218943158633005e307c03f8097048e00e203fc4c90c6613c434685610c4a18ac60f802f0c5e121c2819485010602cc2538477048608c46d185bb06da018c83d80518a4200aa007c33d006e0d4428180730d1a158407184c307a2121c28084f129b2021c00786270cae16fc2d18009001649843d18773019a04ec07e400f8d1a158428094d9010e000c007807f0b1e3b4c06e400f8a06130c1e880730006038c27886350782162c005800929f6498401780510f365214927808905e6003a04bc0890a72003a01cc13d00723fa409c900a8073038c060813f02d100de1a884f1006e0cf4a6940378d1a038c1a8850300e6156c28084f100721324312862b0c6605241238037012e05a405d80c52009025e09f81391fc603147f2403981c60d44281850100721de4a4280608073038c1a8850300e60374a4280390d9e04e4366403980a2028c346925b04f24ccc6d18097067a00e206ec50300c1003e00a80e7001d03668a881392329035690e851d22f1021e2258259010d034e4138cf2819f0e1c2a484aa8077105c01d40cd883600ea065c3eb007503261f7803a818f0fc401d40c5881e00ea061c48d00750306208803a817b104c01d40bb882a00ea05cc495007502de1f9803a815b02a405640b58146071a02ec43900b902be2398ea2815b027c08c40a788760d2a052c24100c1023e1b88048811b000c00a408b87ae00ea02dc2cd0596005a00cc125014e0d8c15d868b0bca016c0ed947f0f7e050400c405b814e016a032c06501bd01ee2df80628013002403d408980120232041c009031d020600480b880e700249ee406980124432020c0090081018e00482f480c30024111405f8012442a02dc009214901660048b2480af00245e240558012370a027c0091a4501360048df6809700245d1404980122e3201ac00916ed00ce0048b62805b0024744402b801237ea013c00919fd008e0048cbc803b0024577401b801233ea00bc009180500560048bec801f0024558400d80122b12005cdf3001300740048135001a074c33087cb0e4e000c27885010a0a16fc01d80170016038409682f105d6039c30d92c1144d002e33087c9249e002400580030055003603480098012172c00e4009805e002400688b7041a148400586610fa21a9c44588bf256a20da006c02f003a009c080820103de0e7c0e9820d002a003433087cb0e4e000c290800f0a0a008c01686530066038400d8cb91e2e32fa019c00b000600c45c98abb01da2f1a016c02d0c69008e08081d3041a005400686610f961c9c0058003011203dc27880311782008c5c9402d83a60034005823d0091009e080820d0006071406140238cc21f443538771007616fc01181070bbd008e33087cb0e4e000c00d4015801619843e4924f0f961cec2e78009000614047d780151a8643ec02d9086802b002c00a401d805e002c33087c9249e1f2c39d80090006148468d8cb5177a016c6f3400b8016007400490ec803b002c007c6610f961c9c001810103a6058a005c01d0006140428284f1001e02ec7c2800a801f0cf43158671054a17b41a5400b89e21414280801d0cc21f2c393833d001e000c09a81d3002e002c01180550175008e09a800300460044048809f00ee082c253817f0b2603aa00ec00d0a0200342e7805e801f0024007800d041a13cc6ee8027005a028c32f87c9249e1cbc4648033003a00d484390df1f2d00d600488c0806700243d2815918bd00b6007800d09e63774001813503a614040304027801e1424006400f805a074c09a82b5005a074c007833f041a009c7d99184805b003c02c86610f961c9c0018162801f08340078003001200b40e9803310f62144a0c88ee8067003c001804d011500b619e8363056a000c039808b0cde1884316827f04de09c2015c02b1b4a14a450289f3282e27c2015cbbf178e2dfca0b8b92803b00246bc40178cb204bc47b804e802b002429290871f5e3e4468d400980f2005c2be801d020a19843e5879d0e4e094419b80810012005401381d30b123d9427e815307a222ec32980f700ad009e15a808100e6012c9c9802d035d00560048251003a19843e5879d002e12ec25e82b5002a01cc041839e802b074c1518f651175002600e810504a2005c2be80090c4a00ac0138023002a0204025833d04964bac8c240098046007400b8251010204142be804b0a122154004401d84a206e400b836b0cc21f2c3ce8727003a18cc16482db006a00cc93083d10992038c0b58b9323d62f1a01acb7f19720bb48609260803b018c00e8661006a000c2a787cb0f621e7400b836b02e200cc930902109aa4f44234817a806b1f2492787cb0f62005c01a80b5011e347a031cdf50cc21f2c3ce8f6503a608d45e386610f961e7493083d10ace32fc33087cb0f92005c01a820f0c7a371202bc1bf0c6900760318017014a007402b85c5014e349468a8d1d25521f24927802f0a722a32053c08104bd015e00b80a5003a018c2be88bf1a4237e408280810146015c1b682b50189029600180f502960a22031c0a500c632fa052c063014a37e42e28a4d1bdd02960318003178d018e95487c9249e1f2c3ce8017006a018c047856724c23d941e881d3026a053ca3b8639041e43ea047cdbf1bb23dbc65c4063a552) (q (ReplayFast.packedGroup 5 0x487c0629216802700242e985070a06128c0048019006e141c009866b0b8e199400b801f016241942034019801219ac00b850b006e3e1402140178012004c283850b0d0e18ac264910f002d004e00483650a0e142c34380131df619ac88782df0549004e00485c7006e1994335866f06ca131c7ca84c30a0e142c343910f00860b7c00c889b0025006600480370a1619bc1b284c71f2a010c2c786650986141c00f806f03f2532a009c0090d0e004a00ac015134a26e200ac5390a622672007c5c7001100362e9800980060022005c0b70a7204f2004c00f009601a401b806b059a01ec027864306e2002c004867d0fc21cec1ad802f0a72146c01a400980be140402f800d0d1200641b680090bca0adca3f80a48013006400a8009001e01040ee800d0b8a011200cc04f006e01ec01f8643005e14e41cd81f4801b000c016800d00360074004802b0066022c750400d80a2003400a8019263e00c200ec02d00a200dc00d807900aa016402682a100b5006e0288009003a008c00d808b0126456a016c00900c200b401d80230036022c0498f15001500ee034803700f20154321805106e2014c3f0867c805b00fc004802b005a022c049803b0ede1e74930800a80a3003c0254045807e002401b8063008a079201fc05f0a0a00fc027c051005d00fe039800f007e012e03c804e807f00bc035804b001200dc290850100aa0dc401f407b80f20152035c079004500fe32180c9019600fc035867e80b701ac841403f8fc21c9c47b816b03b200fc07293108097000c0344033806600240ee808c802b003c0018015011e012a02bc5432439014e1b58262801f003c02f4027804e00ba024c0270073062405e921522ee1474908403789ea13c402f4035a09e01ea013c0d52431003e28280dd004e003c01b8349067a368ca5287bf0e0201f2013c03706920cf46d1800f294a0d9425080b5173e218200bd4a10549003e2818003006e14b4029833d00c2003c6d1836d0f7e02d40ad8017002a00d44478048802f00e42d38725004e427400b4053806e140c1a480608073016c17640378a0600e412182c1055e0afc03080b5061a065c01b8388807313c412182bf0582140c039868d0a02158425394d9013e02b412282a500a641b201bc68d01f63e1419e8349057211ec2a0829900850066018809300ad003e071868d0a06003c00c80dd290a0d940c580371dce4f7c264862b0776182c0ca80de806f003c07180dd0a06140401b83650316521400c87c109920cf406b8eae801f038c281800f0a02018401bc50309e252141b285050ef2062ca328080801f1404278868d06a200dc2b0833d0376) (ReplayFast.packedGroup 4 0x46c422f803d04da477c0618448807f007401b800f1f8a131ca96803f002a02c405d8f51207500fe006800f003a007c0c1810d20d900b600e8041005a003c00f90ef008a069c01f84cb016e010c00690ef190602e400a80af232100fe00f801d001a00dc01f402ba1de128c0158014807f43bc01f8e2a808b007c003c00d000d010e08a912280830104007802313950106016800f003e31e402080370251010606990ee807f02e401f402d803e00b201fc4a3002900b6033802c800f008c00e84a3010a0052000c779000208fc122823321d643e406d8006807714bc29c90ee8027004c06740098c9e002201ac013012900ce0098d4c806319ac004402d8026352a013ce1b0a62382a00ac0090a16002401b8503005e009c00a8056804f465400e802d206e04dc09f8c412206131c06880b1284a13a43889465004d00b60048507001204dc01680d92206011c40b91ef0ef242cc01b9151098e482c01e85c7046608fc09380072366484c0d9821320d60ec40638113042100b600484f5001204dc7be85030a0e01dc4b685cd025500ae05c8db28047142c004401f8a06002200ec5d70011006e29c853114e5004e01780090a06004c11d40198b9a0022009c0090d0e19ac1b285070a16443c0098779014e091403694a100ca0eec9bc4017a41e))) (q (ReplayFast.packedGroup 3 0xdc011800102660074a6c8001026200a409980a9003a100c7658f1d000e1144024802e800f00dc000801d26c5000600f8007003a00dc016801f002e00bc2a18001232e14e4055803506e60034009918c800300dc011801d007e005c360802d003e0a7401785430ef2000484290c522a605f400d800d14120c3a000c01f004600fc00b86c1003a04e4006805d0002004c9024017802a00dc0078023003a00fc0938779001a091411f803d0082005c8c782df088e4662020c023003a453416f844722a9005e01b8023003a049c09c804121fe028422380168083008c00e84c705be000422387bf240900f606290af23da) (q (ReplayFast.packedGroup 2 0x84012807500ee4b0c01c400b8c560a9404c80a6800f006400e8007133e201c4e189b10a6600040018543017d001e003800d0055001e00380010012000c1378543005e002c0028f7f0076009a005c01100420094048809b013a027c03b88cb258649bc00540078252395c0198e71137603c46714001801a) (ReplayFast.packedGroup 1 0x62007c00780370046007400684a300160054003857d00020024001826f0a86001401780710022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39809 : (runProg 6 (evenMask 217) (s39809,get4 s39809 0) p39809).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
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
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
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
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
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
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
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
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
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
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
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
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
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
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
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
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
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
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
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
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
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
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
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
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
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
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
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
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h3 h5 h8 h15 h23 h28 h30 h46 h55 h64 h80 h84 h93 h102 h106 h108 h109 h116 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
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
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s39809 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4022,(R Z6784 u80 80),(R u1 Z5 1)⟩,⟨(R u84 Z906 84),Z4947,(R Z7736 u28 28),(R u84 Z906 84)⟩,⟨Z1805,(R Z5428 u93 93),Z1805,Z1805⟩,⟨(R u116 Z2910 116),(R Z5791 u109 109),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z287,(R Z4414 u93 93),Z6905,Z287⟩,⟨Z1125,(R Z5029 u109 109),Z1125,Z1125⟩,⟨(R u71 Z2022 71),Z5506,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3235 u55 55) u61 61) u64 64),(R Z5868 u127 127),(R (R (R Z3235 u55 55) u61 61) u64 64),(R (R (R Z3235 u55 55) u61 61) u64 64)⟩⟩,⟨⟨Z480,(R Z4737 u93 93),(R Z7130 u28 28),Z480⟩,⟨(R Z1338 u122 122),(R Z5243 u117 117),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z5587 u102 102),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3493,Z6240,Z3493,Z3493⟩⟩,⟨⟨Z683,(R Z4845 u117 117),(R Z7415 u80 80),Z683⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5331 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5676 u117 117),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3691,(R (R Z6568 u28 28) u55 55),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4086,Z6818,(R u65 Z28 65)⟩,⟨(R u84 Z997 84),(R Z4966 u93 93),(R (R Z7767 u28 28) u55 55),(R u84 Z997 84)⟩,⟨(R u116 Z1847 116),Z5447,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z2954 121),(R Z5810 u127 127),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4488,Z6954,(R u71 Z327 71)⟩,⟨Z1197,(R Z5046 u127 127),Z1197,Z1197⟩,⟨Z2076,(R Z5525 u93 93),Z2076,Z2076⟩,⟨Z3326,Z6000,Z3326,Z3326⟩⟩,⟨⟨Z522,Z4775,(R Z7191 u80 80),Z522⟩,⟨Z1381,(R Z5262 u102 102),Z1381,Z1381⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5605 u102 102),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3550,(R Z6316 u80 80),Z3550,Z3550⟩⟩,⟨⟨Z770,(R Z4872 u117 117),(R (R Z7467 u55 55) u80 80),Z770⟩,⟨Z1650,Z5349,Z1650,Z1650⟩,⟨(R Z2637 u52 52),(R Z5692 u127 127),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3780,(R Z6672 u55 55),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4234,Z6851,(R u1 Z44 1)⟩,⟨(R u84 Z1013 84),Z4984,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1879,(R Z5473 u109 109),Z1879,Z1879⟩,⟨(R u57 Z3029 57),(R (R Z5827 u109 109) u127 127),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4546 u102 102),Z7028,(R u1 Z392 1)⟩,⟨(R u84 Z1226 84),Z5201,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 Z2125 121),(R (R Z5551 u93 93) u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3376,Z6076,Z3376,Z3376⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4799 u93 93),(R Z7228 u28 28),(R (R Z569 u28 28) u44 44)⟩,⟨Z1427,Z5292,Z1427,Z1427⟩,⟨Z2432,(R (R Z5631 u109 109) u127 127),Z2432,Z2432⟩,⟨Z3596,(R Z6400 u55 55),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z843 65),Z4892,(R Z7568 u28 28),(R u65 Z843 65)⟩,⟨(R u65 Z1694 65),(R (R Z5369 u102 102) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2697 116),(R Z5722 u102 102),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3830,Z6735,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z141,(R Z4340 u109 109),Z6885,Z141⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5004 u102 102) u109 109),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u46 Z1939 46),Z5489,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z5845,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4650,(R Z7073 u80 80),(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),(R Z5223 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2219 108),(R (R Z5571 u93 93) u127 127),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3427,Z6160,Z3427,Z3427⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R (R Z4822 u93 93) u117 117),(R Z7271 u55 55),(R (R Z621 u5 5) u15 15)⟩,⟨(R u126 Z1539 126),(R Z5311 u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2504 u80 80) u110 110),(R (R Z5649 u117 117) u127 127),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3641,Z6476,Z3641,Z3641⟩⟩,⟨⟨Z884,(R Z4929 u109 109),(R Z7633 u28 28),Z884⟩,⟨(R u106 Z1746 106),Z5398,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z5739 u102 102) u117 117),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3882,Z6755,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4030,(R Z6788 u80 80),(R u1 Z16 1)⟩,⟨Z910,Z4953,(R Z7742 u28 28),Z910⟩,⟨Z1816,Z5434,Z1816,Z1816⟩,⟨(R u116 Z2917 116),(R (R Z5795 u109 109) u127 127),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4426 u102 102),Z6910,(R Z296 u102 102)⟩,⟨(R u71 Z1158 71),(R Z5033 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2033,(R (R Z5510 u93 93) u102 102),Z2033,Z2033⟩,⟨(R u126 Z3304 126),(R Z5872 u127 127),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u106 Z484 106),(R Z4743 u109 109),Z7140,(R u106 Z484 106)⟩,⟨Z1353,(R Z5247 u102 102),Z1353,Z1353⟩,⟨(R u108 (R u106 Z2283 106) 108),Z5592,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3501,(R Z6256 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z4850 u102 102),(R (R Z7434 u28 28) u80 80),(R (R Z700 u80 80) u110 110)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5335 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5680 u109 109),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3716,Z6584,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4108 u117 117),Z6831,(R u65 Z32 65)⟩,⟨(R u84 Z1001 84),(R (R Z4971 u93 93) u109 109),Z7777,(R u84 Z1001 84)⟩,⟨(R u108 Z1853 108),Z5451,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u121 Z2958 121),Z5814,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4502,Z6976,(R u71 Z331 71)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),(R Z5052 u117 117),(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,⟨(R Z2080 u102 102),(R Z5529 u93 93),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3337,Z6020,Z3337,Z3337⟩⟩,⟨⟨Z535,Z4779,(R Z7197 u80 80),Z535⟩,⟨Z1387,(R Z5277 u109 109),Z1387,Z1387⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5619,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3566,(R Z6340 u80 80),Z3566,Z3566⟩⟩,⟨⟨(R (R Z779 u8 8) u15 15),(R (R Z4879 u109 109) u117 117),(R (R Z7487 u55 55) u80 80),(R (R Z779 u8 8) u15 15)⟩,⟨(R Z1656 u80 80),Z5354,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u116 Z2645 116),(R Z5698 u117 117),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3786,Z6713,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4248,Z6858,(R u65 Z64 65)⟩,⟨(R u84 Z1017 84),Z4988,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1897 u5 5),(R Z5477 u117 117),(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R u57 Z3033 57),(R (R Z5831 u109 109) u127 127),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z401 1),Z4594,Z7046,(R u1 Z401 1)⟩,⟨Z1235,(R Z5208 u93 93),Z1235,Z1235⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5556 u93 93),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3384,(R Z6100 u55 55),Z3384,Z3384⟩⟩,⟨⟨Z574,Z4807,Z7243,Z574⟩,⟨Z1432,(R Z5297 u127 127),Z1432,Z1432⟩,⟨(R (R Z2451 u109 109) u127 127),Z5636,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3611,Z6416,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z851 65),Z4896,(R Z7589 u28 28),(R u65 Z851 65)⟩,⟨(R u65 Z1701 65),(R Z5382 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 (R u84 Z2702 84) 116),(R (R Z5726 u102 102) u109 109),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3858,Z6740,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),Z4362,Z6889,(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨Z1079,(R (R Z5008 u102 102) u117 117),Z1079,Z1079⟩,⟨(R u7 Z1986 7),(R Z5493 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u108 Z3116 108),Z5850,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z454,(R Z4670 u127 127),(R Z7079 u80 80),Z454⟩,⟨Z1296,(R Z5230 u93 93),Z1296,Z1296⟩,⟨(R u108 Z2224 108),(R Z5575 u93 93),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3441,Z6180,Z3441,Z3441⟩⟩,⟨⟨(R Z646 u93 93),Z4826,(R (R Z7297 u28 28) u80 80),(R Z646 u93 93)⟩,⟨(R u126 Z1545 126),Z5315,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2515 57),(R (R Z5655 u102 102) u109 109),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3647,Z6500,Z3647,Z3647⟩⟩,⟨⟨(R Z890 u20 20),Z4934,Z7662,(R Z890 u20 20)⟩,⟨Z1765,Z5409,Z1765,Z1765⟩,⟨(R (R Z2821 u102 102) u117 117),(R (R Z5743 u102 102) u117 117),(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,⟨Z3886,Z6761,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4056,Z6798,(R u65 Z20 65)⟩,⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z4958 u109 109),(R Z7748 u28 28),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z1822,Z5438,Z1822,Z1822⟩,⟨Z2924,Z5800,Z2924,Z2924⟩⟩,⟨⟨(R u71 Z318 71),(R Z4456 u117 117),Z6923,(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),(R Z5038 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2042,(R Z5515 u93 93),Z2042,Z2042⟩,⟨Z3317,Z5968,Z3317,Z3317⟩⟩,⟨⟨Z493,(R Z4747 u117 117),Z7153,Z493⟩,⟨(R Z1363 u28 28),Z5252,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2288 108),Z5596,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3519,Z6272,Z3519,Z3519⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z4854 u102 102),(R (R Z7446 u28 28) u80 80),(R (R Z704 u80 80) u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5340,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2599 116),(R Z5684 u109 109),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3754,Z6620,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4116,(R Z6840 u28 28),(R u1 Z36 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z4975 u93 93) u117 117),Z7798,(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u108 Z1859 108),(R (R Z5456 u102 102) u109 109),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2962 121),(R Z5818 u109 109),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4518 u102 102),(R Z6995 u28 28),(R u71 Z363 71)⟩,⟨(R u84 Z1215 84),(R Z5056 u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u57 Z2095 57),(R (R (R Z5534 u93 93) u102 102) u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3352,Z6040,Z3352,Z3352⟩⟩,⟨⟨Z543,(R Z4783 u127 127),Z7204,Z543⟩,⟨Z1391,(R Z5281 u117 117),Z1391,Z1391⟩,⟨Z2404,Z5623,Z2404,Z2404⟩,⟨Z3574,Z6360,Z3574,Z3574⟩⟩,⟨⟨Z811,Z4883,(R Z7524 u28 28),Z811⟩,⟨(R u1 Z1663 1),Z5358,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2651,Z5705,Z2651,Z2651⟩,⟨Z3803,Z6719,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4292,Z6864,(R u65 Z68 65)⟩,⟨Z1041,(R Z4994 u109 109),Z1041,Z1041⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5481 u109 109),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z3058 121),(R Z5835 u109 109),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4614,Z7056,(R u65 Z415 65)⟩,⟨(R u57 Z1245 57),Z5213,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2206,(R (R (R Z5562 u93 93) u109 109) u117 117),Z2206,Z2206⟩,⟨Z3390,Z6116,Z3390,Z3390⟩⟩,⟨⟨(R u108 Z582 108),Z4811,(R Z7252 u28 28),(R u108 Z582 108)⟩,⟨(R u84 Z1437 84),(R Z5302 u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u46 Z2456 46),Z5640,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3616,Z6440,Z3616,Z3616⟩⟩,⟨⟨Z859,(R (R Z4900 u117 117) u127 127),(R Z7594 u28 28),Z859⟩,⟨Z1712,Z5388,Z1712,Z1712⟩,⟨(R u116 Z2709 116),(R (R Z5730 u102 102) u109 109),(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z3862,(R Z6747 u55 55),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4380 u93 93) u102 102),Z6893,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,(R Z5021 u109 109),Z1103,Z1103⟩,⟨(R u71 Z2007 71),(R Z5498 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3199 126),(R Z5856 u127 127),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z469,(R Z4712 u117 117),(R Z7097 u28 28),Z469⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5234 u93 93) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5579 u93 93),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3449,(R Z6196 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z652,Z4833,(R Z7322 u28 28),Z652⟩,⟨Z1557,Z5321,Z1557,Z1557⟩,⟨(R u121 Z2535 121),(R (R Z5659 u102 102) u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3656,Z6516,Z3656,Z3656⟩⟩,⟨⟨Z895,(R Z4938 u93 93),(R Z7694 u28 28),Z895⟩,⟨Z1771,(R Z5419 u93 93),Z1771,Z1771⟩,⟨(R (R Z2875 u117 117) u127 127),(R (R Z5747 u102 102) u117 117),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨Z3990,Z6771,Z3990,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4074,(R Z6808 u28 28),(R u65 Z24 65)⟩,⟨(R u84 Z945 84),(R Z4962 u117 117),(R Z7754 u28 28),(R u84 Z945 84)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5442 u127 127),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u57 Z2945 57),Z5804,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4478,(R (R Z6936 u28 28) u80 80),(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),Z5042,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2053 u8 8),(R (R Z5520 u93 93) u127 127),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z3321,Z5984,Z3321,Z3321⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),Z4768,(R Z7178 u28 28),(R (R Z514 u3 3) u15 15)⟩,⟨Z1373,(R Z5257 u127 127),Z1373,Z1373⟩,⟨(R u46 Z2302 46),(R Z5601 u102 102),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3545,(R Z6300 u80 80),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4858 u102 102) u127 127),(R (R (R Z7452 u28 28) u55 55) u80 80),(R u71 Z748 71)⟩,⟨Z1637,Z5345,Z1637,Z1637⟩,⟨Z2629,Z5688,Z2629,Z2629⟩,⟨Z3763,Z6644,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4218,(R Z6845 u28 28),(R u1 Z40 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z4979,Z7834,(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u116 Z1863 116),(R (R Z5460 u102 102) u117 117),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u57 Z3019 57),(R (R Z5822 u109 109) u127 127),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4532 u102 102),Z7002,(R u71 Z370 71)⟩,⟨Z1222,Z5196,Z1222,Z1222⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R (R Z5538 u93 93) u102 102) u117 117),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3359,Z6056,Z3359,Z3359⟩⟩,⟨⟨Z547,Z4793,Z7219,Z547⟩,⟨(R u84 Z1422 84),(R Z5286 u109 109),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2413,(R Z5627 u109 109),Z2413,Z2413⟩,⟨Z3589,Z6376,Z3589,Z3589⟩⟩,⟨⟨(R u1 Z823 1),(R Z4888 u127 127),(R Z7538 u55 55),(R u1 Z823 1)⟩,⟨(R u1 Z1674 1),(R (R Z5365 u102 102) u109 109),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2658,(R Z5718 u102 102),Z2658,Z2658⟩,⟨Z3826,Z6731,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4322,Z6875,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1049 u5 5) u23 23),(R Z4998 u117 117),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨(R u46 Z1929 46),(R Z5485 u109 109),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z3071,(R Z5839 u117 117),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z424 65),(R Z4640 u109 109),Z7063,(R u65 Z424 65)⟩,⟨(R u57 Z1254 57),Z5219,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2212 u44 44),(R Z5566 u93 93),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3417,Z6136,Z3417,Z3417⟩⟩,⟨⟨(R Z593 u80 80),(R (R Z4815 u93 93) u102 102),Z7258,(R Z593 u80 80)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5307 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2479 u44 44) u64 64),Z5645,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3632,Z6460,Z3632,Z3632⟩⟩,⟨⟨Z873,(R Z4923 u93 93),Z7607,Z873⟩,⟨Z1728,(R (R Z5393 u109 109) u117 117),Z1728,Z1728⟩,⟨(R u116 Z2713 116),(R (R Z5734 u102 102) u117 117),(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3868,Z6751,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z267,(R Z4396 u93 93),Z6898,Z267⟩,⟨Z1118,(R Z5025 u117 117),Z1118,Z1118⟩,⟨(R u71 Z2016 71),(R Z5502 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z5861 u127 127),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u106 Z476 106),Z4724,(R Z7118 u28 28),(R u106 Z476 106)⟩,⟨Z1328,(R Z5239 u109 109),Z1328,Z1328⟩,⟨(R u108 Z2273 108),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3472,Z6216,Z3472,Z3472⟩⟩,⟨⟨Z657,(R Z4838 u102 102),(R Z7357 u28 28),Z657⟩,⟨(R (R Z1579 u15 15) u23 23),(R Z5326 u127 127),(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨(R u121 Z2548 121),(R Z5672 u109 109),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3665,(R Z6544 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u84 Z902 84),Z4943,Z7713,(R u84 Z902 84)⟩,⟨(R Z1788 u3 3),(R Z5424 u93 93),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R (R Z5751 u102 102) u127 127),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64)⟩,⟨(R Z4006 u102 102),(R Z6780 u80 80),(R Z4006 u102 102),(R Z4006 u102 102)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4024,(R Z6785 u80 80),(R u1 Z6 1)⟩,⟨Z907,Z4949,(R Z7738 u28 28),Z907⟩,⟨Z1813,(R Z5429 u93 93),Z1813,Z1813⟩,⟨(R u116 Z2911 116),(R (R Z5792 u109 109) u117 117),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z290,(R Z4416 u93 93),Z6906,Z290⟩,⟨Z1126,(R Z5030 u109 109),Z1126,Z1126⟩,⟨(R u71 Z2023 71),(R Z5507 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3301 126),(R Z5869 u117 117),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u106 Z481 106),Z4739,(R Z7132 u28 28),(R u106 Z481 106)⟩,⟨(R Z1339 u122 122),Z5244,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5589,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3495,Z6244,Z3495,Z3495⟩⟩,⟨⟨Z684,Z4846,(R Z7416 u80 80),Z684⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5332 u93 93) u109 109),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5677,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3692,Z6572,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4092 u109 109),Z6821,(R u65 Z29 65)⟩,⟨(R u84 Z998 84),(R Z4967 u93 93),Z7769,(R u84 Z998 84)⟩,⟨(R u108 Z1849 108),Z5448,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u121 Z2955 121),(R Z5811 u117 117),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4490,(R Z6961 u28 28),(R u71 Z328 71)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R Z5047 u117 117),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨(R Z2077 u102 102),(R Z5526 u93 93),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z3328,Z6004,Z3328,Z3328⟩⟩,⟨⟨Z525,(R Z4776 u109 109),(R (R Z7192 u28 28) u80 80),Z525⟩,⟨Z1384,(R Z5263 u102 102),Z1384,Z1384⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5606 u102 102),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3551,(R Z6324 u80 80),Z3551,Z3551⟩⟩,⟨⟨Z771,Z4874,(R Z7469 u80 80),Z771⟩,⟨(R Z1653 u80 80),Z5350,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u116 Z2640 116),Z5695,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3782,Z6680,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4240 u117 117),Z6853,(R u1 Z45 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z4985,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1885,Z5474,Z1885,Z1885⟩,⟨(R u57 Z3030 57),(R (R Z5828 u109 109) u117 117),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4548 u102 102),Z7040,(R u1 Z395 1)⟩,⟨(R u84 Z1227 84),Z5203,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5552 u93 93),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3378,Z6080,Z3378,Z3378⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4800,Z7231,(R (R Z570 u28 28) u44 44)⟩,⟨(R u84 Z1428 84),(R Z5294 u117 117),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2448 u109 109) u127 127),Z5632,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3608,Z6404,Z3608,Z3608⟩⟩,⟨⟨(R u65 Z845 65),(R Z4893 u127 127),(R Z7578 u28 28),(R u65 Z845 65)⟩,⟨(R u65 Z1695 65),(R Z5370 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2698 116),(R Z5723 u102 102),(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3833,Z6737,Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z156,Z4342,(R Z6886 u80 80),Z156⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5005 u102 102),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1977,(R Z5490 u117 117),Z1977,Z1977⟩,⟨(R u108 Z3103 108),(R Z5847 u117 117),(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨Z440,Z4654,(R Z7074 u80 80),Z440⟩,⟨(R u121 Z1277 121),(R (R Z5224 u93 93) u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2220 108),(R Z5572 u93 93),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3428,(R Z6168 u55 55),Z3428,Z3428⟩⟩,⟨⟨(R (R Z623 u5 5) u15 15),(R Z4823 u93 93),Z7273,(R (R Z623 u5 5) u15 15)⟩,⟨(R u126 Z1541 126),(R Z5312 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2507,Z5650,Z2507,Z2507⟩,⟨Z3642,Z6484,Z3642,Z3642⟩⟩,⟨⟨(R Z885 u20 20),Z4930,(R (R Z7651 u28 28) u55 55),(R Z885 u20 20)⟩,⟨(R u106 Z1753 106),(R Z5402 u127 127),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u126 Z2809 126),(R Z5740 u102 102),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3883,Z6756,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4038,(R Z6790 u80 80),(R u1 Z17 1)⟩,⟨Z915,Z4954,(R Z7743 u28 28),Z915⟩,⟨Z1817,(R Z5435 u109 109),Z1817,Z1817⟩,⟨Z2920,Z5796,Z2920,Z2920⟩⟩,⟨⟨(R Z297 u102 102),(R Z4428 u102 102),Z6912,(R Z297 u102 102)⟩,⟨(R u71 Z1161 71),(R Z5034 u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2035,(R Z5512 u93 93),Z2035,Z2035⟩,⟨(R u126 Z3305 126),Z5956,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u106 Z485 106),Z4744,Z7145,(R u106 Z485 106)⟩,⟨Z1358,Z5249,Z1358,Z1358⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5593,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3503,Z6260,Z3503,Z3503⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R (R Z4851 u102 102) u109 109),(R Z7437 u80 80),(R (R Z701 u80 80) u110 110)⟩,⟨Z1606,(R Z5337 u93 93),Z1606,Z1606⟩,⟨(R u116 Z2589 116),(R Z5681 u109 109),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3719,Z6592,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4110,Z6832,(R u65 Z33 65)⟩,⟨(R u84 Z1002 84),(R Z4972 u93 93),Z7779,(R u84 Z1002 84)⟩,⟨(R u116 Z1856 116),Z5452,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u121 Z2959 121),(R Z5815 u127 127),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4506,(R Z6992 u28 28),(R u71 Z332 71)⟩,⟨(R u84 Z1209 84),(R (R Z5053 u117 117) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2081,(R Z5530 u93 93),Z2081,Z2081⟩,⟨Z3339,(R Z6028 u55 55),Z3339,Z3339⟩⟩,⟨⟨Z538,(R Z4780 u117 117),(R Z7199 u80 80),Z538⟩,⟨Z1388,Z5278,Z1388,Z1388⟩,⟨(R u46 (R Z2370 u42 42) 46),Z5620,(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3568,(R (R Z6348 u55 55) u80 80),Z3568,Z3568⟩⟩,⟨⟨(R (R Z780 u8 8) u15 15),(R Z4880 u109 109),(R Z7491 u28 28),(R (R Z780 u8 8) u15 15)⟩,⟨(R Z1657 u80 80),(R Z5355 u109 109),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u116 Z2646 116),(R Z5701 u127 127),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3787,Z6714,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4252 u127 127),Z6860,(R u65 Z65 65)⟩,⟨Z1023,(R Z4990 u127 127),Z1023,Z1023⟩,⟨(R (R Z1919 u102 102) u109 109),Z5478,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u57 Z3034 57),(R (R Z5832 u109 109) u117 117),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4600,Z7048,(R u1 Z402 1)⟩,⟨(R u57 Z1239 57),Z5209,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2189,(R (R Z5559 u93 93) u109 109),Z2189,Z2189⟩,⟨Z3385,Z6104,Z3385,Z3385⟩⟩,⟨⟨Z575,Z4808,(R Z7248 u28 28),Z575⟩,⟨Z1433,(R Z5299 u117 117),Z1433,Z1433⟩,⟨(R Z2452 u127 127),(R Z5637 u127 127),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3613,Z6424,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z853 65),(R Z4897 u127 127),(R Z7590 u28 28),(R u65 Z853 65)⟩,⟨(R u65 Z1703 65),Z5383,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R (R Z5727 u102 102) u109 109),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3859,Z6741,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),(R Z4368 u127 127),Z6890,(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨Z1082,(R Z5009 u102 102),Z1082,Z1082⟩,⟨(R u7 Z1990 7),Z5494,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z5851 u127 127),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨Z461,Z4686,(R Z7085 u28 28),Z461⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5231 u93 93) u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2225 108),(R (R Z5576 u93 93) u127 127),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3443,Z6184,Z3443,Z3443⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z4827 u102 102),(R Z7298 u80 80),(R (R Z649 u93 93) u109 109)⟩,⟨(R u126 Z1546 126),(R Z5316 u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2516 57),(R Z5656 u102 102),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3649,Z6504,Z3649,Z3649⟩⟩,⟨⟨(R u84 Z891 84),Z4935,(R Z7689 u28 28),(R u84 Z891 84)⟩,⟨Z1767,(R Z5411 u127 127),Z1767,Z1767⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z5744 u102 102),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨Z3974,(R Z6763 u55 55),Z3974,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4062,Z6799,(R u65 Z21 65)⟩,⟨(R (R (R Z940 u3 3) u20 20) u23 23),Z4959,(R Z7749 u28 28),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z1825,(R Z5439 u117 117),Z1825,Z1825⟩,⟨Z2928,(R Z5801 u127 127),Z2928,Z2928⟩⟩,⟨⟨(R u71 Z319 71),(R Z4468 u127 127),Z6925,(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),Z5039,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2044,(R Z5516 u93 93),Z2044,Z2044⟩,⟨Z3318,(R Z5972 u80 80),Z3318,Z3318⟩⟩,⟨⟨Z496,Z4748,Z7155,Z496⟩,⟨(R Z1364 u28 28),Z5253,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2293 108),(R Z5597 u127 127),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3521,Z6276,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4855 u102 102) u117 117),(R (R Z7447 u28 28) u80 80),(R u71 Z742 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5341 u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2602 116),(R Z5685 u109 109),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3756,(R Z6628 u55 55),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4208,(R Z6841 u28 28),(R u1 Z37 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z4976 u93 93),Z7800,(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u116 Z1860 116),(R Z5457 u102 102),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2963 121),(R (R Z5819 u109 109) u117 117),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4524 u102 102) u109 109),(R Z6996 u28 28),(R u71 Z364 71)⟩,⟨Z1217,Z5193,Z1217,Z1217⟩,⟨(R u57 Z2097 57),(R (R Z5535 u93 93) u102 102),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3353,(R Z6044 u80 80),Z3353,Z3353⟩⟩,⟨⟨Z544,(R Z4785 u93 93),(R Z7205 u28 28),Z544⟩,⟨Z1392,Z5282,Z1392,Z1392⟩,⟨Z2407,(R Z5624 u127 127),Z2407,Z2407⟩,⟨Z3575,(R Z6364 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u1 Z814 1),(R Z4885 u117 117),(R Z7526 u28 28),(R u1 Z814 1)⟩,⟨(R u1 Z1666 1),Z5361,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2652,(R Z5706 u127 127),Z2652,Z2652⟩,⟨Z3805,Z6720,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4306,Z6866,(R u65 Z69 65)⟩,⟨(R (R Z1044 u5 5) u23 23),Z4995,(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨Z1925,(R Z5482 u109 109),Z1925,Z1925⟩,⟨(R u121 Z3059 121),(R (R Z5836 u109 109) u127 127),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4618 u127 127),(R Z7058 u28 28),(R u65 Z418 65)⟩,⟨(R u57 Z1248 57),Z5215,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,(R (R Z5563 u93 93) u109 109),Z2207,Z2207⟩,⟨Z3412,Z6120,Z3412,Z3412⟩⟩,⟨⟨(R u108 Z587 108),(R Z4812 u127 127),(R Z7254 u28 28),(R u108 Z587 108)⟩,⟨(R u84 Z1438 84),(R Z5303 u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u46 Z2458 46),Z5641,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3617,(R Z6448 u55 55),Z3617,Z3617⟩⟩,⟨⟨Z864,Z4901,(R (R Z7596 u28 28) u55 55),Z864⟩,⟨Z1715,(R Z5389 u127 127),Z1715,Z1715⟩,⟨(R u116 (R u84 Z2710 84) 116),(R (R (R Z5731 u102 102) u109 109) u127 127),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3863,Z6748,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4390 u93 93) u109 109),Z6894,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,Z5022,Z1105,Z1105⟩,⟨(R u71 Z2010 71),(R Z5499 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3201 126),(R Z5857 u117 117),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4716 u117 117),Z7100,(R u106 Z470 106)⟩,⟨Z1317,Z5235,Z1317,Z1317⟩,⟨(R u108 (R u106 Z2270 106) 108),(R (R Z5580 u93 93) u127 127),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3469,Z6200,Z3469,Z3469⟩⟩,⟨⟨Z653,(R Z4834 u117 117),(R Z7343 u28 28),Z653⟩,⟨Z1560,(R Z5323 u117 117),Z1560,Z1560⟩,⟨(R u121 Z2541 121),(R Z5660 u102 102),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3658,Z6524,Z3658,Z3658⟩⟩,⟨⟨Z897,Z4939,(R (R Z7696 u28 28) u55 55),Z897⟩,⟨Z1773,(R (R Z5420 u93 93) u102 102),Z1773,Z1773⟩,⟨(R Z2876 u127 127),(R (R Z5748 u102 102) u117 117),(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨(R Z3994 u93 93),Z6772,(R Z3994 u93 93),(R Z3994 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4076,Z6810,(R u65 Z25 65)⟩,⟨(R u84 Z948 84),Z4963,(R (R Z7758 u28 28) u55 55),(R u84 Z948 84)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5443 u102 102),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u57 Z2946 57),(R Z5806 u127 127),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4482 u109 109),(R Z6937 u80 80),(R u71 Z324 71)⟩,⟨(R u71 Z1175 71),(R Z5043 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2054 u8 8),(R (R Z5521 u93 93) u102 102),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z3322,Z5988,Z3322,Z3322⟩⟩,⟨⟨(R (R Z515 u3 3) u15 15),Z4769,Z7183,(R (R Z515 u3 3) u15 15)⟩,⟨Z1375,(R Z5259 u102 102),Z1375,Z1375⟩,⟨(R u46 Z2304 46),(R Z5602 u102 102),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3546,(R Z6304 u80 80),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z749 71),(R Z4868 u109 109),(R Z7461 u80 80),(R u71 Z749 71)⟩,⟨Z1639,Z5346,Z1639,Z1639⟩,⟨Z2633,(R Z5689 u117 117),Z2633,Z2633⟩,⟨Z3775,(R Z6652 u55 55),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4224 u109 109),(R (R Z6847 u28 28) u55 55),(R u1 Z41 1)⟩,⟨(R u84 Z1010 84),(R Z4980 u102 102),(R Z7847 u55 55),(R u84 Z1010 84)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z5461 u102 102),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u57 Z3020 57),(R (R Z5824 u109 109) u117 117),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4540 u102 102) u117 117),Z7011,(R Z386 u80 80)⟩,⟨Z1223,(R Z5197 u102 102),Z1223,Z1223⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5539 u93 93) u102 102),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3372,Z6060,Z3372,Z3372⟩⟩,⟨⟨Z548,Z4794,Z7220,Z548⟩,⟨Z1423,(R Z5289 u109 109),Z1423,Z1423⟩,⟨Z2415,(R (R Z5628 u109 109) u117 117),Z2415,Z2415⟩,⟨Z3591,Z6380,Z3591,Z3591⟩⟩,⟨⟨(R u1 Z825 1),Z4889,Z7539,(R u1 Z825 1)⟩,⟨(R u1 Z1675 1),(R Z5366 u102 102),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2665,(R Z5719 u102 102),Z2665,Z2665⟩,⟨Z3827,Z6732,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4326 u102 102),(R Z6877 u55 55),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1070 u93 93),Z5000,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1931,(R Z5486 u109 109),Z1931,Z1931⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z5840,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4642 u109 109),(R Z7069 u80 80),(R u65 Z427 65)⟩,⟨(R u121 Z1265 121),Z5220,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2213 u44 44),(R (R Z5568 u93 93) u117 117),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3422,Z6144,Z3422,Z3422⟩⟩,⟨⟨Z599,(R Z4817 u93 93),Z7265,Z599⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5308 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u108 Z2485 108),(R Z5646 u127 127),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3633,Z6464,Z3633,Z3633⟩⟩,⟨⟨Z881,Z4925,Z7609,Z881⟩,⟨(R Z1734 u42 42),(R Z5394 u109 109),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2738,(R Z5735 u102 102),Z2738,Z2738⟩,⟨Z3875,Z6752,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z4400 u93 93),(R Z6900 u55 55),(R (R Z268 u5 5) u8 8)⟩,⟨Z1121,Z5026,Z1121,Z1121⟩,⟨(R u71 Z2018 71),(R Z5503 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3232 u55 55) u61 61) u64 64),(R Z5862 u127 127),(R (R (R Z3232 u55 55) u61 61) u64 64),(R (R (R Z3232 u55 55) u61 61) u64 64)⟩⟩,⟨⟨Z477,(R Z4730 u127 127),Z7123,Z477⟩,⟨Z1331,Z5240,Z1331,Z1331⟩,⟨(R u108 Z2274 108),(R Z5584 u93 93),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3488,Z6224,Z3488,Z3488⟩⟩,⟨⟨(R u46 Z661 46),(R Z4841 u109 109),Z7389,(R u46 Z661 46)⟩,⟨Z1584,(R Z5327 u93 93),Z1584,Z1584⟩,⟨(R Z2556 u117 117),Z5673,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3670,(R Z6548 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u84 Z903 84),(R Z4944 u109 109),(R Z7733 u28 28),(R u84 Z903 84)⟩,⟨(R Z1789 u3 3),(R Z5425 u93 93),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R (R Z5752 u102 102) u127 127),(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64)⟩,⟨Z4014,(R Z6781 u80 80),Z4014,Z4014⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4026,(R Z6786 u80 80),(R u1 Z7 1)⟩,⟨Z908,(R Z4951 u127 127),(R (R Z7740 u28 28) u55 55),Z908⟩,⟨Z1814,Z5431,Z1814,Z1814⟩,⟨Z2914,(R Z5793 u109 109),Z2914,Z2914⟩⟩,⟨⟨Z294,(R (R Z4420 u93 93) u127 127),(R Z6907 u28 28),Z294⟩,⟨Z1127,(R Z5031 u109 109),Z1127,Z1127⟩,⟨Z2024,(R Z5508 u127 127),Z2024,Z2024⟩,⟨(R u126 Z3302 126),(R (R Z5870 u117 117) u127 127),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4740 u102 102),(R Z7134 u28 28),(R u106 Z482 106)⟩,⟨(R Z1340 u122 122),Z5245,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z5590 u109 109),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3498,Z6248,Z3498,Z3498⟩⟩,⟨⟨Z686,Z4847,(R Z7418 u80 80),Z686⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5333 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R Z2584 u52 52) u58 58),Z5678,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3696,Z6576,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4094,Z6822,(R u65 Z30 65)⟩,⟨(R u84 Z999 84),(R (R Z4968 u93 93) u102 102),Z7771,(R u84 Z999 84)⟩,⟨(R u116 Z1850 116),Z5449,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u121 Z2956 121),(R Z5812 u117 117),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4494,Z6964,(R u71 Z329 71)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),Z5049,(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨(R Z2078 u102 102),(R Z5527 u93 93),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3333,Z6008,Z3333,Z3333⟩⟩,⟨⟨Z526,Z4777,(R Z7194 u80 80),Z526⟩,⟨Z1385,(R Z5266 u102 102),Z1385,Z1385⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R Z5607 u102 102) u127 127),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3563,(R Z6328 u80 80),Z3563,Z3563⟩⟩,⟨⟨Z774,(R Z4875 u127 127),(R Z7471 u80 80),Z774⟩,⟨Z1654,(R Z5351 u127 127),Z1654,Z1654⟩,⟨(R u116 Z2642 116),Z5696,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3783,(R Z6688 u55 55),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4244,(R Z6855 u55 55),(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z4986,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1888,Z5475,Z1888,Z1888⟩,⟨(R u57 Z3031 57),(R Z5829 u109 109),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4550 u102 102) u127 127),(R Z7043 u28 28),(R u1 Z396 1)⟩,⟨Z1228,Z5206,Z1228,Z1228⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5553 u93 93),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3380,Z6084,Z3380,Z3380⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4801,(R Z7238 u28 28),(R (R Z571 u28 28) u44 44)⟩,⟨(R u84 Z1429 84),Z5295,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2449 u109 109),(R Z5634 u117 117),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3609,Z6408,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z847 65),(R Z4894 u117 117),Z7581,(R u65 Z847 65)⟩,⟨(R u65 Z1698 65),(R Z5371 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R (R Z5724 u102 102) u127 127),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3835,(R Z6738 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),Z4344,Z6887,(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨Z1076,(R Z5006 u102 102),Z1076,Z1076⟩,⟨(R u7 Z1981 7),Z5491,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u116 (R u108 Z3105 108) 116),(R Z5848 u117 117),(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨Z443,Z4662,(R Z7075 u80 80),Z443⟩,⟨(R Z1282 u93 93),(R Z5226 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 Z2221 108),(R (R Z5573 u93 93) u117 117),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3430,Z6172,Z3430,Z3430⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R Z4824 u93 93),Z7275,(R (R Z625 u5 5) u15 15)⟩,⟨(R u126 Z1542 126),(R Z5313 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2509 57),(R Z5652 u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3644,(R Z6492 u55 55),Z3644,Z3644⟩⟩,⟨⟨(R Z886 u20 20),Z4931,Z7652,(R Z886 u20 20)⟩,⟨(R u106 Z1758 106),Z5403,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u126 Z2813 126),(R Z5741 u102 102),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3884,Z6757,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4042,Z6794,(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z917,(R Z4955 u102 102),(R Z7745 u28 28),Z917⟩,⟨Z1818,Z5436,Z1818,Z1818⟩,⟨(R u116 Z2921 116),Z5797,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4438 u109 109),Z6920,(R Z298 u102 102)⟩,⟨(R u71 Z1163 71),Z5036,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2036,(R (R Z5513 u93 93) u109 109),Z2036,Z2036⟩,⟨(R u126 Z3306 126),Z5960,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u106 Z486 106),Z4745,Z7147,(R u106 Z486 106)⟩,⟨Z1360,(R Z5250 u109 109),Z1360,Z1360⟩,⟨(R u108 Z2285 108),(R Z5594 u117 117),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3505,Z6264,Z3505,Z3505⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z4852 u102 102),(R (R Z7444 u28 28) u80 80),(R (R Z702 u80 80) u110 110)⟩,⟨Z1614,(R Z5338 u93 93),Z1614,Z1614⟩,⟨Z2596,(R Z5682 u109 109),Z2596,Z2596⟩,⟨Z3722,(R Z6600 u55 55),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4112,Z6834,(R u65 Z34 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z4973 u93 93),Z7788,(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1857,(R Z5453 u127 127),Z1857,Z1857⟩,⟨(R u121 Z2960 121),(R Z5816 u127 127),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4508,(R Z6993 u28 28),(R u71 Z333 71)⟩,⟨Z1212,Z5054,Z1212,Z1212⟩,⟨(R Z2082 u102 102),(R (R Z5531 u93 93) u127 127),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z3341,Z6032,Z3341,Z3341⟩⟩,⟨⟨Z540,Z4781,(R (R Z7201 u55 55) u80 80),Z540⟩,⟨Z1389,Z5279,Z1389,Z1389⟩,⟨Z2401,(R Z5621 u117 117),Z2401,Z2401⟩,⟨Z3570,Z6352,Z3570,Z3570⟩⟩,⟨⟨(R (R Z782 u8 8) u15 15),(R Z4881 u109 109),Z7494,(R (R Z782 u8 8) u15 15)⟩,⟨(R Z1658 u80 80),Z5356,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u116 Z2647 116),(R Z5703 u117 117),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3789,(R Z6716 u80 80),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4266,(R Z6862 u55 55),(R u65 Z66 65)⟩,⟨Z1028,(R Z4991 u102 102),Z1028,Z1028⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),Z5479,(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z3046 121),(R (R Z5833 u109 109) u117 117),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4602,Z7050,(R u1 Z404 1)⟩,⟨(R u57 Z1242 57),Z5210,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2200,(R (R Z5560 u93 93) u109 109),Z2200,Z2200⟩,⟨Z3386,Z6108,Z3386,Z3386⟩⟩,⟨⟨(R u108 Z576 108),(R Z4809 u117 117),(R Z7249 u28 28),(R u108 Z576 108)⟩,⟨(R u84 Z1434 84),Z5300,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2453 u109 109) u127 127),Z5638,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3614,Z6428,Z3614,Z3614⟩⟩,⟨⟨(R u65 Z854 65),(R Z4898 u117 117),(R Z7591 u28 28),(R u65 Z854 65)⟩,⟨(R u65 Z1704 65),Z5384,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R (R (R Z5728 u102 102) u109 109) u117 117),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3860,Z6743,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z189,(R Z4374 u93 93),(R Z6891 u28 28),Z189⟩,⟨Z1088,(R Z5010 u102 102),Z1088,Z1088⟩,⟨(R u7 Z1992 7),(R Z5495 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3195 126),(R Z5852 u127 127),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z462 u42 42),Z4688,Z7088,(R Z462 u42 42)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5232 u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2233,(R (R Z5577 u93 93) u117 117),Z2233,Z2233⟩,⟨Z3445,Z6188,Z3445,Z3445⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4829,(R Z7300 u80 80),(R (R Z650 u93 93) u109 109)⟩,⟨Z1553,Z5318,Z1553,Z1553⟩,⟨(R u57 Z2518 57),(R Z5657 u102 102),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3651,Z6508,Z3651,Z3651⟩⟩,⟨⟨(R u84 Z892 84),(R Z4936 u127 127),(R Z7690 u28 28),(R u84 Z892 84)⟩,⟨Z1768,(R Z5417 u127 127),Z1768,Z1768⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z5745 u102 102),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨Z3982,(R Z6764 u80 80),Z3982,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4064,Z6801,(R u65 Z22 65)⟩,⟨(R (R (R Z942 u3 3) u20 20) u23 23),Z4960,(R Z7751 u28 28),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨Z1831,Z5440,Z1831,Z1831⟩,⟨(R u57 Z2939 57),Z5802,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4470 u102 102),Z6927,(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),Z5040,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2047,(R (R Z5517 u93 93) u117 117),Z2047,Z2047⟩,⟨Z3319,Z5976,Z3319,Z3319⟩⟩,⟨⟨Z503,Z4749,Z7164,Z503⟩,⟨(R Z1365 u28 28),(R Z5254 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u46 Z2297 46),(R Z5599 u102 102),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3524,Z6284,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z745 71),(R Z4856 u102 102),(R (R Z7448 u28 28) u80 80),(R u71 Z745 71)⟩,⟨Z1633,Z5343,Z1633,Z1633⟩,⟨(R Z2611 u122 122),(R (R Z5686 u109 109) u127 127),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3759,Z6632,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4210 u102 102),(R Z6842 u28 28),(R u1 Z38 1)⟩,⟨(R u84 Z1007 84),(R Z4977 u93 93),Z7824,(R u84 Z1007 84)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z5458 u102 102),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z5820 u109 109),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4526 u102 102),(R (R Z7000 u28 28) u55 55),(R u71 Z366 71)⟩,⟨(R u84 Z1219 84),(R Z5194 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2099 57),(R (R Z5536 u93 93) u102 102),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3355,Z6048,Z3355,Z3355⟩⟩,⟨⟨Z545,(R Z4788 u102 102),Z7210,Z545⟩,⟨Z1393,(R Z5284 u127 127),Z1393,Z1393⟩,⟨Z2409,(R Z5625 u109 109),Z2409,Z2409⟩,⟨Z3578,Z6368,Z3578,Z3578⟩⟩,⟨⟨(R u1 Z817 1),Z4886,(R (R Z7530 u28 28) u55 55),(R u1 Z817 1)⟩,⟨(R u1 Z1668 1),(R Z5362 u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2656,(R Z5707 u127 127),Z2656,Z2656⟩,⟨Z3806,Z6723,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4316 u93 93),(R Z6868 u55 55),(R u65 Z70 65)⟩,⟨(R (R Z1046 u5 5) u23 23),Z4996,(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R u46 Z1926 46),(R Z5483 u109 109),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 Z3060 121),(R (R Z5837 u109 109) u127 127),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4624 u109 109),Z7059,(R u65 Z421 65)⟩,⟨(R u57 Z1250 57),Z5216,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2209,(R (R Z5564 u93 93) u109 109),Z2209,Z2209⟩,⟨Z3413,Z6124,Z3413,Z3413⟩⟩,⟨⟨(R u108 Z588 108),(R Z4813 u93 93),(R (R Z7256 u28 28) u55 55),(R u108 Z588 108)⟩,⟨Z1443,Z5305,Z1443,Z1443⟩,⟨Z2463,(R Z5642 u127 127),Z2463,Z2463⟩,⟨Z3619,Z6452,Z3619,Z3619⟩⟩,⟨⟨Z869,(R Z4903 u127 127),(R Z7604 u55 55),Z869⟩,⟨Z1718,(R Z5390 u109 109),Z1718,Z1718⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z5732 u102 102),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z3864,(R Z6749 u80 80),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4392 u93 93) u109 109),Z6895,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,Z5023,Z1108,Z1108⟩,⟨(R u71 Z2012 71),Z5500,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3203 126),(R Z5858 u117 117),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z472,(R (R Z4718 u117 117) u127 127),Z7102,Z472⟩,⟨Z1322,(R Z5236 u102 102),Z1322,Z1322⟩,⟨(R u108 (R u106 Z2271 106) 108),(R (R Z5581 u93 93) u117 117),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3470,Z6208,Z3470,Z3470⟩⟩,⟨⟨Z654,Z4836,(R Z7353 u28 28),Z654⟩,⟨Z1566,Z5324,Z1566,Z1566⟩,⟨(R u121 Z2542 121),(R Z5661 u102 102),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3661,(R Z6532 u55 55),Z3661,Z3661⟩⟩,⟨⟨Z899,Z4940,Z7705,Z899⟩,⟨Z1779,(R Z5422 u93 93),Z1779,Z1779⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R (R Z5749 u102 102) u117 117) u127 127),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z3998,Z6774,Z3998,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4078 u102 102),Z6811,(R u65 Z26 65)⟩,⟨(R u84 Z952 84),Z4964,(R Z7760 u28 28),(R u84 Z952 84)⟩,⟨Z1845,Z5445,Z1845,Z1845⟩,⟨(R u57 Z2947 57),(R Z5807 u117 117),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4484 u109 109),(R Z6939 u80 80),(R u71 Z325 71)⟩,⟨Z1177,Z5044,Z1177,Z1177⟩,⟨(R Z2055 u8 8),(R Z5523 u93 93),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z3324,(R Z5992 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R (R Z518 u3 3) u15 15),Z4772,(R Z7188 u80 80),(R (R Z518 u3 3) u15 15)⟩,⟨Z1378,(R (R Z5260 u102 102) u109 109),Z1378,Z1378⟩,⟨Z2310,(R Z5603 u102 102),Z2310,Z2310⟩,⟨Z3547,(R Z6308 u80 80),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z751 71),Z4869,(R Z7463 u80 80),(R u71 Z751 71)⟩,⟨Z1641,Z5347,Z1641,Z1641⟩,⟨(R (R Z2634 u52 52) u55 55),Z5690,(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩,⟨Z3776,Z6656,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4226,Z6848,(R u1 Z42 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z4982,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1871,(R Z5462 u102 102),Z1871,Z1871⟩,⟨(R u57 Z3021 57),(R Z5825 u109 109),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z387,(R Z4542 u102 102),(R Z7015 u55 55),Z387⟩,⟨Z1224,Z5199,Z1224,Z1224⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5540 u93 93) u102 102),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3373,(R Z6064 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z551,(R Z4795 u117 117),Z7222,Z551⟩,⟨(R u84 Z1425 84),(R Z5290 u109 109),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2418,(R Z5629 u109 109),Z2418,Z2418⟩,⟨Z3593,Z6384,Z3593,Z3593⟩⟩,⟨⟨(R u1 Z827 1),(R Z4890 u117 117),Z7541,(R u1 Z827 1)⟩,⟨(R u65 Z1689 65),(R Z5367 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2693 116),(R Z5720 u102 102),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3828,(R Z6733 u80 80),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4328 u102 102),(R Z6882 u55 55),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1072 u117 117),(R Z5001 u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u46 Z1935 46),(R (R Z5487 u109 109) u127 127),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z5841,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4644 u109 109),(R Z7070 u80 80),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),(R Z5221 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2214 u44 44),(R Z5569 u93 93),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3424,Z6148,Z3424,Z3424⟩⟩,⟨⟨Z609,(R Z4820 u93 93),Z7267,Z609⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5309 u117 117) u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u108 Z2486 108),(R Z5647 u117 117),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3635,Z6468,Z3635,Z3635⟩⟩,⟨⟨Z882,(R Z4926 u102 102),Z7613,Z882⟩,⟨(R Z1736 u42 42),(R Z5395 u109 109),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),(R Z5736 u102 102),(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩,⟨Z3880,Z6753,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R (R Z4408 u93 93) u117 117),(R Z6902 u80 80),(R (R Z269 u5 5) u8 8)⟩,⟨Z1123,Z5027,Z1123,Z1123⟩,⟨(R u71 Z2019 71),(R Z5504 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3233 u55 55) u61 61) u64 64),(R Z5864 u117 117),(R (R (R Z3233 u55 55) u61 61) u64 64),(R (R (R Z3233 u55 55) u61 61) u64 64)⟩⟩,⟨⟨Z478,Z4734,(R Z7128 u28 28),Z478⟩,⟨(R Z1336 u122 122),Z5241,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u108 Z2275 108),(R (R Z5585 u93 93) u127 127),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3489,(R Z6232 u55 55),Z3489,Z3489⟩⟩,⟨⟨Z663,Z4842,(R Z7406 u80 80),Z663⟩,⟨Z1585,(R Z5328 u93 93),Z1585,Z1585⟩,⟨Z2560,Z5674,Z2560,Z2560⟩,⟨Z3689,(R Z6552 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u84 Z904 84),Z4945,(R Z7734 u28 28),(R u84 Z904 84)⟩,⟨(R Z1790 u3 3),(R Z5426 u93 93),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z5789 u109 109),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨(R Z4018 u109 109),(R Z6782 u80 80),(R Z4018 u109 109),(R Z4018 u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4028,(R Z6787 u80 80),(R u1 Z15 1)⟩,⟨Z909,(R Z4952 u93 93),(R Z7741 u28 28),Z909⟩,⟨Z1815,(R Z5432 u102 102),Z1815,Z1815⟩,⟨(R u116 Z2916 116),(R Z5794 u109 109),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R Z295 u102 102),Z4422,Z6909,(R Z295 u102 102)⟩,⟨Z1128,(R (R Z5032 u109 109) u117 117),Z1128,Z1128⟩,⟨Z2030,(R Z5509 u93 93),Z2030,Z2030⟩,⟨(R u126 Z3303 126),(R (R Z5871 u117 117) u127 127),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z483,Z4742,Z7138,Z483⟩,⟨Z1341,(R Z5246 u127 127),Z1341,Z1341⟩,⟨(R u108 (R u106 Z2282 106) 108),Z5591,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3500,Z6252,Z3500,Z3500⟩⟩,⟨⟨Z695,(R Z4848 u127 127),(R Z7427 u80 80),Z695⟩,⟨(R Z1604 u127 127),(R Z5334 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5679 u127 127),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3697,Z6580,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4098,(R Z6829 u28 28),(R u65 Z31 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4970 u93 93),Z7773,(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z5450 u117 117),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u121 Z2957 121),(R (R Z5813 u117 117) u127 127),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4500 u117 117),(R Z6972 u28 28),(R u71 Z330 71)⟩,⟨(R (R Z1206 u8 8) u23 23),(R Z5051 u117 117),(R (R Z1206 u8 8) u23 23),(R (R Z1206 u8 8) u23 23)⟩,⟨(R Z2079 u102 102),(R (R Z5528 u93 93) u117 117),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3335,Z6012,Z3335,Z3335⟩⟩,⟨⟨Z529,Z4778,(R Z7195 u80 80),Z529⟩,⟨Z1386,(R (R Z5267 u102 102) u127 127),Z1386,Z1386⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5617 u109 109),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3564,(R Z6332 u80 80),Z3564,Z3564⟩⟩,⟨⟨Z777,(R Z4876 u109 109),(R Z7480 u80 80),Z777⟩,⟨(R Z1655 u80 80),(R Z5352 u102 102),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u116 Z2644 116),(R Z5697 u127 127),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3784,(R Z6708 u55 55),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4246,Z6856,(R u65 Z63 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z4987 u117 117),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R Z1893 u5 5),Z5476,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R u57 Z3032 57),(R Z5830 u109 109),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4590 u109 109),Z7045,(R u1 Z398 1)⟩,⟨Z1232,(R Z5207 u127 127),Z1232,Z1232⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R Z5555 u93 93) u117 117),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3382,Z6092,Z3382,Z3382⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4802 u102 102),Z7241,(R (R Z572 u28 28) u44 44)⟩,⟨(R u84 Z1431 84),Z5296,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2450 u109 109) u127 127),Z5635,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3610,(R Z6412 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z849 65),Z4895,(R Z7588 u28 28),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),(R (R Z5372 u102 102) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R (R Z5725 u102 102) u109 109),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3854,Z6739,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),(R Z4356 u117 117),Z6888,(R (R Z163 u3 3) u8 8)⟩,⟨Z1077,(R Z5007 u102 102),Z1077,Z1077⟩,⟨(R u7 Z1984 7),Z5492,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u116 (R u108 Z3114 108) 116),(R (R Z5849 u117 117) u127 127),(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩,⟨⟨Z452,Z4666,(R Z7077 u80 80),Z452⟩,⟨Z1288,(R (R Z5227 u93 93) u109 109),Z1288,Z1288⟩,⟨(R u108 Z2222 108),(R Z5574 u93 93),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3437,(R Z6176 u80 80),Z3437,Z3437⟩⟩,⟨⟨Z626,(R (R Z4825 u93 93) u127 127),(R Z7295 u80 80),Z626⟩,⟨(R u126 Z1544 126),Z5314,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2512 57),(R Z5654 u102 102),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3645,(R Z6496 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R Z887 u20 20),Z4932,(R Z7659 u55 55),(R Z887 u20 20)⟩,⟨(R Z1761 u102 102),(R Z5407 u127 127),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u126 Z2816 126),(R (R Z5742 u102 102) u127 127),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3885,Z6759,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4046 u127 127),Z6795,(R u65 Z19 65)⟩,⟨Z932,Z4957,(R (R Z7747 u28 28) u55 55),Z932⟩,⟨Z1819,Z5437,Z1819,Z1819⟩,⟨(R u116 Z2923 116),(R Z5798 u117 117),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u23 23),Z4442,(R Z6922 u28 28),(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u23 23)⟩,⟨(R u71 Z1165 71),Z5037,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2041,(R Z5514 u93 93),Z2041,Z2041⟩,⟨(R Z3315 u127 127),Z5964,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z487,Z4746,Z7149,Z487⟩,⟨Z1361,Z5251,Z1361,Z1361⟩,⟨(R u108 Z2287 108),Z5595,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3506,Z6268,Z3506,Z3506⟩⟩,⟨⟨(R Z703 u110 110),(R Z4853 u102 102),(R (R Z7445 u28 28) u80 80),(R Z703 u110 110)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5339 u93 93) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2598 116),(R (R Z5683 u109 109) u117 117),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3742,Z6604,Z3742,Z3742⟩⟩⟩,⟨⟨⟨Z35,Z4114,(R Z6839 u28 28),Z35⟩,⟨(R u84 Z1004 84),(R Z4974 u93 93),(R Z7790 u55 55),(R u84 Z1004 84)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z5455 u102 102),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u121 Z2961 121),(R Z5817 u109 109),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4510 u127 127),(R Z6994 u28 28),(R u71 Z361 71)⟩,⟨(R u84 Z1213 84),(R Z5055 u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2083,(R (R Z5533 u93 93) u102 102),Z2083,Z2083⟩,⟨Z3351,Z6036,Z3351,Z3351⟩⟩,⟨⟨Z541,Z4782,Z7203,Z541⟩,⟨Z1390,Z5280,Z1390,Z1390⟩,⟨Z2402,Z5622,Z2402,Z2402⟩,⟨Z3572,Z6356,Z3572,Z3572⟩⟩,⟨⟨(R (R Z783 u8 8) u15 15),(R (R Z4882 u109 109) u127 127),(R Z7502 u28 28),(R (R Z783 u8 8) u15 15)⟩,⟨Z1659,Z5357,Z1659,Z1659⟩,⟨(R u116 Z2649 116),(R (R Z5704 u117 117) u127 127),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3801,Z6717,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4286,Z6863,(R u65 Z67 65)⟩,⟨Z1032,Z4993,Z1032,Z1032⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R Z5480 u127 127),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z3048 121),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4610,(R Z7052 u55 55),(R u1 Z405 1)⟩,⟨(R u57 Z1244 57),(R Z5211 u102 102),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2204,(R (R Z5561 u93 93) u109 109),Z2204,Z2204⟩,⟨Z3388,(R Z6112 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u108 Z581 108),Z4810,(R Z7250 u28 28),(R u108 Z581 108)⟩,⟨(R u84 Z1435 84),Z5301,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2454,(R Z5639 u117 117),Z2454,Z2454⟩,⟨Z3615,Z6432,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z856 65),(R Z4899 u117 117),(R Z7592 u28 28),(R u65 Z856 65)⟩,⟨Z1706,Z5385,Z1706,Z1706⟩,⟨(R u116 (R u84 Z2708 84) 116),(R (R Z5729 u102 102) u109 109),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z3861,Z6745,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4376 u93 93),Z6892,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5011 u102 102) u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z5496,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3197 126),Z5855,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z465 u42 42),(R Z4692 u127 127),Z7090,(R Z465 u42 42)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5233 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2241,(R Z5578 u93 93),Z2241,Z2241⟩,⟨Z3446,Z6192,Z3446,Z3446⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z4832,(R Z7302 u80 80),(R (R Z651 u93 93) u109 109)⟩,⟨Z1554,Z5320,Z1554,Z1554⟩,⟨(R u57 Z2524 57),(R Z5658 u102 102),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3653,Z6512,Z3653,Z3653⟩⟩,⟨⟨(R u84 Z894 84),Z4937,(R Z7692 u28 28),(R u84 Z894 84)⟩,⟨Z1770,(R Z5418 u93 93),Z1770,Z1770⟩,⟨(R Z2874 u117 117),(R (R Z5746 u102 102) u127 127),(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨Z3986,(R Z6769 u28 28),Z3986,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4066 u93 93),Z6807,(R u65 Z23 65)⟩,⟨(R (R Z943 u3 3) u23 23),Z4961,(R (R Z7753 u28 28) u55 55),(R (R Z943 u3 3) u23 23)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5441,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u57 Z2941 57),(R Z5803 u117 117),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4472 u102 102),(R Z6934 u80 80),(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),(R Z5041 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2052 u8 8),(R Z5519 u93 93),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z3320,Z5980,Z3320,Z3320⟩⟩,⟨⟨Z509,(R Z4750 u127 127),(R Z7166 u55 55),Z509⟩,⟨Z1372,Z5256,Z1372,Z1372⟩,⟨(R u46 Z2299 46),(R (R Z5600 u102 102) u109 109),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3528,(R Z6292 u55 55),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z746 71),(R Z4857 u102 102),(R (R Z7450 u28 28) u80 80),(R u71 Z746 71)⟩,⟨Z1634,(R Z5344 u109 109),Z1634,Z1634⟩,⟨Z2613,Z5687,Z2613,Z2613⟩,⟨Z3760,Z6636,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4212 u102 102),(R Z6843 u28 28),(R u1 Z39 1)⟩,⟨(R u84 Z1008 84),(R (R Z4978 u93 93) u127 127),(R Z7826 u55 55),(R u84 Z1008 84)⟩,⟨(R u108 Z1862 108),(R Z5459 u102 102),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z3018,(R Z5821 u109 109),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z367 71),(R Z4528 u102 102),Z7001,(R u71 Z367 71)⟩,⟨(R u84 Z1221 84),Z5195,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2105 u42 42),(R (R Z5537 u93 93) u102 102),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3357,Z6052,Z3357,Z3357⟩⟩,⟨⟨Z546,(R Z4791 u109 109),(R Z7217 u28 28),Z546⟩,⟨Z1421,(R Z5285 u109 109),Z1421,Z1421⟩,⟨Z2412,(R Z5626 u109 109),Z2412,Z2412⟩,⟨Z3579,Z6372,Z3579,Z3579⟩⟩,⟨⟨(R u1 Z819 1),Z4887,Z7531,(R u1 Z819 1)⟩,⟨(R u1 Z1672 1),(R Z5364 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2657,(R (R Z5717 u102 102) u109 109),Z2657,Z2657⟩,⟨Z3823,Z6724,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4320,Z6869,(R u65 Z71 65)⟩,⟨(R (R Z1047 u5 5) u23 23),Z4997,(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨Z1928,(R (R Z5484 u109 109) u117 117),Z1928,Z1928⟩,⟨(R Z3069 u127 127),Z5838,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4628 u109 109),Z7061,(R u65 Z422 65)⟩,⟨(R u57 Z1251 57),(R Z5218 u117 117),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2210 u44 44),(R (R (R Z5565 u93 93) u109 109) u127 127),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3415,Z6128,Z3415,Z3415⟩⟩,⟨⟨(R u108 Z592 108),(R Z4814 u93 93),Z7257,(R u108 Z592 108)⟩,⟨Z1461,(R Z5306 u127 127),Z1461,Z1461⟩,⟨(R u46 Z2469 46),(R Z5643 u117 117),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3620,(R Z6456 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z871,Z4922,Z7605,Z871⟩,⟨Z1724,(R Z5391 u109 109),Z1724,Z1724⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z5733 u102 102),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z3866,Z6750,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z247,(R Z4394 u93 93),Z6896,Z247⟩,⟨Z1114,Z5024,Z1114,Z1114⟩,⟨(R u71 Z2013 71),Z5501,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3208 126),(R (R Z5859 u117 117) u127 127),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u106 Z473 106),(R (R Z4720 u117 117) u127 127),Z7111,(R u106 Z473 106)⟩,⟨Z1326,Z5238,Z1326,Z1326⟩,⟨(R u108 (R u106 Z2272 106) 108),(R (R Z5582 u93 93) u117 117),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3471,Z6212,Z3471,Z3471⟩⟩,⟨⟨(R u46 Z656 46),(R Z4837 u127 127),(R Z7355 u28 28),(R u46 Z656 46)⟩,⟨(R (R Z1574 u15 15) u23 23),Z5325,(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨(R u121 Z2547 121),(R (R Z5662 u102 102) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3663,(R Z6536 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u84 Z901 84),(R Z4941 u102 102),Z7707,(R u84 Z901 84)⟩,⟨(R Z1787 u3 3),(R (R Z5423 u93 93) u109 109),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2878,(R Z5750 u102 102),Z2878,Z2878⟩,⟨Z4002,(R Z6779 u80 80),Z4002,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4080 u102 102),Z6813,(R u65 Z27 65)⟩,⟨Z969,(R Z4965 u127 127),(R (R Z7762 u28 28) u55 55),Z969⟩,⟨(R u108 Z1846 108),(R Z5446 u109 109),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z5808,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z326 71),Z4486,(R Z6941 u80 80),(R u71 Z326 71)⟩,⟨Z1182,Z5045,Z1182,Z1182⟩,⟨Z2064,(R (R Z5524 u93 93) u109 109),Z2064,Z2064⟩,⟨Z3325,Z5996,Z3325,Z3325⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R Z4773 u102 102),(R Z7189 u80 80),(R (R Z519 u3 3) u15 15)⟩,⟨Z1379,(R Z5261 u102 102),Z1379,Z1379⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z5604 u102 102) u117 117),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3548,(R (R Z6312 u28 28) u80 80),Z3548,Z3548⟩⟩,⟨⟨(R Z754 u80 80),Z4870,(R Z7465 u80 80),(R Z754 u80 80)⟩,⟨Z1643,(R Z5348 u117 117),Z1643,Z1643⟩,⟨(R (R Z2635 u52 52) u55 55),Z5691,(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩,⟨Z3778,Z6664,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4230,Z6849,(R u1 Z43 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z4983 u109 109),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1873,(R (R Z5463 u102 102) u127 127),Z1873,Z1873⟩,⟨(R u57 Z3022 57),(R Z5826 u109 109),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4544 u102 102),Z7019,(R u1 Z389 1)⟩,⟨(R u84 Z1225 84),(R Z5200 u109 109),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2123 121),(R (R (R Z5541 u93 93) u102 102) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3375,Z6068,Z3375,Z3375⟩⟩,⟨⟨Z557,Z4796,Z7227,Z557⟩,⟨Z1426,(R (R Z5291 u109 109) u127 127),Z1426,Z1426⟩,⟨(R Z2423 u15 15),(R Z5630 u109 109),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3594,Z6392,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z840 65),Z4891,Z7547,(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),(R Z5368 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R (R Z5721 u102 102) u117 117),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3829,Z6734,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4334,Z6884,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5003 u102 102),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1937,Z5488,Z1937,Z1937⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z5842 u127 127),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4646 u109 109) u127 127),(R (R Z7072 u28 28) u80 80),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),(R Z5222 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2216 108),(R Z5570 u93 93),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3425,Z6152,Z3425,Z3425⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R Z4821 u93 93),Z7269,(R (R Z620 u5 5) u15 15)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5310,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u108 Z2497 108),(R Z5648 u117 117),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3639,Z6472,Z3639,Z3639⟩⟩,⟨⟨Z883,Z4928,Z7624,Z883⟩,⟨(R u106 Z1740 106),(R (R Z5396 u109 109) u127 127),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R Z5737 u102 102) u127 127),(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩,⟨Z3881,(R Z6754 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R Z4412 u93 93),Z6903,(R (R Z270 u5 5) u8 8)⟩,⟨Z1124,(R Z5028 u127 127),Z1124,Z1124⟩,⟨(R u71 Z2021 71),(R (R Z5505 u117 117) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z5865 u117 117) u127 127),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u106 Z479 106),Z4735,(R Z7129 u28 28),(R u106 Z479 106)⟩,⟨(R Z1337 u122 122),Z5242,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u108 Z2276 108),(R (R Z5586 u93 93) u127 127),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3491,(R Z6236 u80 80),Z3491,Z3491⟩⟩,⟨⟨(R u46 Z665 46),Z4844,(R (R Z7413 u28 28) u80 80),(R u46 Z665 46)⟩,⟨(R Z1600 u93 93),(R (R Z5329 u93 93) u102 102),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2570,Z5675,Z2570,Z2570⟩,⟨Z3690,(R Z6560 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u84 Z905 84),Z4946,(R Z7735 u28 28),(R u84 Z905 84)⟩,⟨(R Z1791 u3 3),(R (R Z5427 u93 93) u117 117),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u116 Z2909 116),(R Z5790 u109 109),(R u116 Z2909 116),(R u116 Z2909 116)⟩,⟨(R Z4020 u109 109),(R (R Z6783 u28 28) u80 80),(R Z4020 u109 109),(R Z4020 u109 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39809 ok39809)
